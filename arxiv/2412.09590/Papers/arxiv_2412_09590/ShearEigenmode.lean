module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_09590.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dynamic Shear-Eigenmode Solutions of the Euler Alignment System

This module constructs the explicit, time-dependent, spatially non-constant shear-eigenmode family
$(\varrho, \mathbf{u}_\varepsilon)$ on $[0, T] \times \mathbb{T}^d$ ($d \ge 2$), proves its
spatial $C^\infty(\mathbb{T}^d)$ and space-time $C^1([0, T] \times \mathbb{T}^d)$ regularity,
evaluates its partial derivatives, divergence, convective derivative, iterated Laplacian, nonlocal
alignment pairing and dissipation, establishes its continuity, weak momentum, and energy balances,
and verifies Definition 2.1 (`IsViscousDissipativeWeakSol`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».shearDecayRate`, `Papers.«arxiv-2412.09590».shearDensity`,
  `Papers.«arxiv-2412.09590».shearVel`, `Papers.«arxiv-2412.09590».isSmoothTorus_shearVel`,
  `Papers.«arxiv-2412.09590».isC1SpaceTime_shearVel`,
  `Papers.«arxiv-2412.09590».torusPartDeriv_shearVel`,
  `Papers.«arxiv-2412.09590».torusDiv_shearVel`,
  `Papers.«arxiv-2412.09590».torusConvDeriv_shearVel`,
  `Papers.«arxiv-2412.09590».torusLaplacian_shearVel`,
  `Papers.«arxiv-2412.09590».iteratedTorusLaplacian_shearVel`,
  `Papers.«arxiv-2412.09590».torusC2Bound_shearVel_le`.
- `Papers.«arxiv-2412.09590».shear_nonlocal_momentum_pairing`,
  `Papers.«arxiv-2412.09590».shear_nonlocal_diss_eq`,
  `Papers.«arxiv-2412.09590».shear_nonlocal_diss_pos`,
  `Papers.«arxiv-2412.09590».shear_continuity_eq`,
  `Papers.«arxiv-2412.09590».shear_momentum_eq_weak`,
  `Papers.«arxiv-2412.09590».shear_momentum_eq_of_eps_zero`,
  `Papers.«arxiv-2412.09590».shear_energy_eq`,
  `Papers.«arxiv-2412.09590».shear_isViscousDissipativeWeakSol`.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`, `\label{DD1}`, `\label{first result}`,
  `\label{second result}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Exact dynamic shear-eigenmode family on $\mathbb{T}^d$ ($d \ge 2$) -/

/-- Exact exponential decay rate $r_0 c_\lambda + \varepsilon / r_0$ of the sinusoidal shear
eigenmode. -/
noncomputable def shearDecayRate (d : ℕ) [NeZero d] (lam r₀ ε : ℝ) : ℝ :=
  r₀ * alignmentEigenvalue d lam + ε / r₀

lemma shearDecayRate_def (d : ℕ) [NeZero d] (lam r₀ ε : ℝ) :
    shearDecayRate d lam r₀ ε = r₀ * alignmentEigenvalue d lam + ε / r₀ := by rfl

theorem shearDecayRate_pos {d : ℕ} [NeZero d] {lam r₀ ε : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr₀ : 0 < r₀) (hε : 0 ≤ ε) : 0 < shearDecayRate d lam r₀ ε := by
  rw [shearDecayRate_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hr₀ (alignmentEigenvalue_pos hlam0 hlam1))
    (div_nonneg hε hr₀.le)

/-- Constant density profile $\varrho(t, x) \equiv r_0$ for the shear-eigenmode family. -/
def shearDensity {d : ℕ} (r₀ : ℝ) (_t : ℝ) (_x : PeriodicTorus d) : ℝ := r₀

lemma shearDensity_def {d : ℕ} (r₀ t : ℝ) (x : PeriodicTorus d) :
    shearDensity r₀ t x = r₀ := by rfl

/-- Dynamic sinusoidal shear-eigenmode velocity
$\mathbf{u}_\varepsilon(t, x) = e^{-(r_0 c_\lambda + \varepsilon / r_0) t}
\sin(x_{\mathrm{rep}, 0}) \mathbf{e}_1$ on $\mathbb{T}^d$. -/
noncomputable def shearVel (d : ℕ) [NeZero d] (lam r₀ ε : ℝ) (t : ℝ)
    (x : PeriodicTorus d) : EuclideanSpace ℝ (Fin d) :=
  (Real.exp (-(shearDecayRate d lam r₀ ε) * t) * Real.sin (torusCenteredRep x (0 : Fin d))) •
    EuclideanSpace.single (1 : Fin d) (1 : ℝ)

lemma shearVel_def (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) (x : PeriodicTorus d) :
    shearVel d lam r₀ ε t x =
      (Real.exp (-(shearDecayRate d lam r₀ ε) * t) *
          Real.sin (torusCenteredRep x (0 : Fin d))) •
        EuclideanSpace.single (1 : Fin d) (1 : ℝ) := by rfl

lemma shearVel_eq_smul_zero (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) (x : PeriodicTorus d) :
    shearVel d lam r₀ ε t x =
      Real.exp (-(shearDecayRate d lam r₀ ε) * t) • shearVel d lam r₀ ε 0 x := by
  simp [shearVel_def, smul_smul]

private lemma fin_zero_eq_mk {d : ℕ} [NeZero d] :
    (0 : Fin d) = ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ := Fin.ext (Fin.val_zero d)

private lemma exists_int_two_pi_eq_sub {a b : ℝ}
    (h : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi))) :
    ∃ k : ℤ, a = b - (k : ℝ) * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk' : (k : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hk
  linarith

private lemma sin_torusCenteredRep_torusQuot {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Real.sin (torusCenteredRep (torusQuot y) i) = Real.sin (y i) := by
  have hcoe : ((torusCenteredRep (torusQuot y) i : ℝ) : AddCircle (2 * Real.pi)) =
      (y i : AddCircle (2 * Real.pi)) := by
    simpa only [torusQuot_apply] using congrFun (torusQuot_torusCenteredRep (torusQuot y)) i
  obtain ⟨k, hk⟩ := exists_int_two_pi_eq_sub hcoe
  rw [hk, Real.sin_sub_int_mul_two_pi]

private noncomputable def shearLift (d : ℕ) [NeZero d] (lam r₀ ε : ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.exp (-(shearDecayRate d lam r₀ ε) * t) * Real.sin (y (0 : Fin d))) •
    EuclideanSpace.single (1 : Fin d) (1 : ℝ)

private lemma torusLift_shearVel (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) :
    torusLift (shearVel d lam r₀ ε t) = shearLift d lam r₀ ε t := by
  funext y
  rw [torusLift_apply, shearVel_def, shearLift, sin_torusCenteredRep_torusQuot]

private lemma contDiff_uncurry_shearLift (d : ℕ) [NeZero d] (lam r₀ ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry (shearLift d lam r₀ ε)) := by
  have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(shearDecayRate d lam r₀ ε) * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hSin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.sin (p.2 (0 : Fin d))) :=
    Real.contDiff_sin.comp
      ((EuclideanSpace.proj (0 : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd)
  exact (hExp.mul hSin).smul contDiff_const

/-- Spatial $C^\infty(\mathbb{T}^d)$ regularity of `shearVel`. -/
theorem isSmoothTorus_shearVel (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) :
    IsSmoothTorus (shearVel d lam r₀ ε t) := by
  rw [isSmoothTorus_iff, torusLift_shearVel]
  exact (contDiff_uncurry_shearLift d lam r₀ ε).comp (contDiff_const.prodMk contDiff_id)

/-- Space-time $C^1([0, T] \times \mathbb{T}^d)$ regularity of `shearVel`. -/
theorem isC1SpaceTime_shearVel (d : ℕ) [NeZero d] (T lam r₀ ε : ℝ) :
    IsC1SpaceTime T (shearVel d lam r₀ ε) := by
  rw [isC1SpaceTime_iff]
  refine ⟨shearLift d lam r₀ ε,
    (contDiff_uncurry_shearLift d lam r₀ ε).of_le (by norm_cast), ?_, ?_⟩
  · intro t m x
    simp [shearLift, latticePoint_apply, mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]
  · intro t _ x
    rw [shearVel_def, shearLift, sin_torusCenteredRep_torusQuot]

/-- Joint space-time continuity of `uncurry (shearVel d lam r₀ ε)` on
$\mathbb{R} \times \mathbb{T}^d$. -/
theorem continuous_uncurry_shearVel (d : ℕ) [NeZero d] (lam r₀ ε : ℝ) :
    Continuous (uncurry (shearVel d lam r₀ ε)) := by
  have heq : uncurry (shearVel d lam r₀ ε) = fun p : ℝ × PeriodicTorus d ↦
      Real.exp (-(shearDecayRate d lam r₀ ε) * p.1) • shearVel d lam r₀ ε 0 p.2 := by
    funext ⟨t, x⟩; exact shearVel_eq_smul_zero d lam r₀ ε t x
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
    ((isSmoothTorus_shearVel d lam r₀ ε 0).isC2Torus.isC1Torus.continuous.comp continuous_snd)

/-- Spatial partial derivatives of a constant function on $\mathbb{T}^d$ vanish identically. -/
theorem torusPartDeriv_const_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : Fin d) (c : E) (x : PeriodicTorus d) :
    torusPartDeriv j (fun _ : PeriodicTorus d ↦ c) x = 0 := by
  rw [torusPartDeriv_def]
  have hl : torusLift (fun _ : PeriodicTorus d ↦ c) = fun _ ↦ c := by ext y; rw [torusLift_apply]
  rw [hl, fderiv_const_apply]; simp

private lemma torusPartDeriv_periodic_mode {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hf_per : ∀ θ (k : ℤ), f (θ - (k : ℝ) * (2 * Real.pi)) = f θ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ f (torusCenteredRep z (0 : Fin d)) • w) x =
      (if j = (0 : Fin d) then deriv f (torusCenteredRep x (0 : Fin d)) else 0) • w := by
  let p0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
  have hlift : torusLift (fun z ↦ f (torusCenteredRep z (0 : Fin d)) • w) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (f ∘ p0) y • w := by
    funext y
    rw [torusLift_apply]
    have hcoe : ((torusCenteredRep (torusQuot y) (0 : Fin d) : ℝ) : AddCircle (2 * Real.pi)) =
        (y (0 : Fin d) : AddCircle (2 * Real.pi)) := by
      simpa only [torusQuot_apply] using
        congrFun (torusQuot_torusCenteredRep (torusQuot y)) (0 : Fin d)
    obtain ⟨k, hk⟩ := exists_int_two_pi_eq_sub hcoe
    rw [hk, hf_per]; rfl
  set y := torusCenteredRep x
  have hfd := ((hf (y (0 : Fin d))).hasDerivAt.comp_hasFDerivAt y p0.hasFDerivAt).smul_const w
  rw [torusPartDeriv_def, hlift, hfd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    p0, EuclideanSpace.proj, PiLp.proj_apply]
  change (deriv f (y (0 : Fin d)) * (EuclideanSpace.single j (1 : ℝ)) (0 : Fin d)) • w = _
  rw [PiLp.single_apply]
  by_cases hj : j = (0 : Fin d)
  · subst hj; simp [y]
  · simp [hj, Ne.symm hj]

/-- Exact formula for spatial partial derivatives of `shearVel`. -/
theorem torusPartDeriv_shearVel (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) (j : Fin d)
    (x : PeriodicTorus d) :
    torusPartDeriv j (shearVel d lam r₀ ε t) x =
      if j = (0 : Fin d) then
        (Real.exp (-(shearDecayRate d lam r₀ ε) * t) *
            Real.cos (torusCenteredRep x (0 : Fin d))) •
          EuclideanSpace.single (1 : Fin d) (1 : ℝ)
      else 0 := by
  set c := Real.exp (-(shearDecayRate d lam r₀ ε) * t)
  set w : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (1 : Fin d) (1 : ℝ)
  have hf : Differentiable ℝ (fun θ : ℝ ↦ c * Real.sin θ) :=
    (differentiable_const c).mul Real.differentiable_sin
  have hper : ∀ θ (k : ℤ), c * Real.sin (θ - (k : ℝ) * (2 * Real.pi)) = c * Real.sin θ :=
    fun θ k ↦ by rw [Real.sin_sub_int_mul_two_pi]
  have hderiv : ∀ θ, deriv (fun s : ℝ ↦ c * Real.sin s) θ = c * Real.cos θ := fun θ ↦ by simp
  have heq : shearVel d lam r₀ ε t =
      fun z ↦ (c * Real.sin (torusCenteredRep z (0 : Fin d))) • w := rfl
  rw [heq, torusPartDeriv_periodic_mode hf hper w j x, hderiv]
  split_ifs <;> simp [c, w]

private lemma zero_ne_one_fin {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (0 : Fin d) ≠ (1 : Fin d) := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The shear velocity is divergence-free: $\mathrm{div}\,\mathbf{u}_\varepsilon = 0$ for
$d \ge 2$. -/
theorem torusDiv_shearVel {d : ℕ} [NeZero d] (hd : 2 ≤ d) (lam r₀ ε t : ℝ) (x : PeriodicTorus d) :
    torusDiv (shearVel d lam r₀ ε t) x = 0 := by
  rw [torusDiv_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [torusPartDeriv_shearVel d lam r₀ ε t j x]
  split_ifs with hj
  · rw [hj, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (zero_ne_one_fin hd), mul_zero]
  · simp

/-- The convective derivative vanishes identically:
$(\mathbf{u}_\varepsilon \cdot \nabla)\mathbf{u}_\varepsilon = 0$ for $d \ge 2$. -/
theorem torusConvDeriv_shearVel {d : ℕ} [NeZero d] (hd : 2 ≤ d) (lam r₀ ε t : ℝ)
    (x : PeriodicTorus d) :
    torusConvDeriv (shearVel d lam r₀ ε t) x (shearVel d lam r₀ ε t x) = 0 := by
  rw [torusConvDeriv_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [torusPartDeriv_shearVel d lam r₀ ε t j x]
  split_ifs with hj
  · have hcoord : shearVel d lam r₀ ε t x j = 0 := by
      rw [hj, shearVel_def, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (zero_ne_one_fin hd), mul_zero]
    rw [hcoord, zero_smul]
  · simp

private lemma torusPartDeriv_second_shearVel (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) (k j : Fin d)
    (x : PeriodicTorus d) :
    torusPartDeriv k (torusPartDeriv j (shearVel d lam r₀ ε t)) x =
      if j = (0 : Fin d) ∧ k = (0 : Fin d) then -shearVel d lam r₀ ε t x else 0 := by
  set c := Real.exp (-(shearDecayRate d lam r₀ ε) * t)
  set w : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (1 : Fin d) (1 : ℝ)
  by_cases hj : j = 0
  · subst hj
    have hfn : torusPartDeriv (0 : Fin d) (shearVel d lam r₀ ε t) =
        fun z ↦ (c * Real.cos (torusCenteredRep z (0 : Fin d))) • w := by
      funext z; rw [torusPartDeriv_shearVel]; simp [c, w]
    have hf : Differentiable ℝ (fun θ : ℝ ↦ c * Real.cos θ) :=
      (differentiable_const c).mul Real.differentiable_cos
    have hper : ∀ θ (k : ℤ), c * Real.cos (θ - (k : ℝ) * (2 * Real.pi)) = c * Real.cos θ :=
      fun θ k ↦ by rw [Real.cos_sub_int_mul_two_pi]
    have hderiv : ∀ θ, deriv (fun s : ℝ ↦ c * Real.cos s) θ = -(c * Real.sin θ) := fun θ ↦ by
      simp [mul_neg]
    rw [hfn, torusPartDeriv_periodic_mode hf hper w k x, hderiv]
    by_cases hk : k = 0 <;> simp [hk, shearVel_def, c, w]
  · have hfn : torusPartDeriv j (shearVel d lam r₀ ε t) = fun _ ↦ 0 := by
      funext z; rw [torusPartDeriv_shearVel]; simp [hj]
    rw [hfn, torusPartDeriv_const_zero, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj]

/-- Exact spatial Laplacian $\Delta \mathbf{u}_\varepsilon = -\mathbf{u}_\varepsilon$. -/
theorem torusLaplacian_shearVel (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) (x : PeriodicTorus d) :
    torusLaplacian (shearVel d lam r₀ ε t) x = -shearVel d lam r₀ ε t x := by
  rw [torusLaplacian_apply]
  have hterm : ∀ j : Fin d, torusPartDeriv j (torusPartDeriv j (shearVel d lam r₀ ε t)) x =
      if j = (0 : Fin d) then -shearVel d lam r₀ ε t x else 0 := fun j ↦ by
    simp_rw [torusPartDeriv_second_shearVel, and_self]
  simp_rw [hterm]
  simp

private lemma torusLaplacian_smul_smooth {d : ℕ} (a : ℝ)
    {f : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hf : IsSmoothTorus f)
    (x : PeriodicTorus d) :
    torusLaplacian (fun z ↦ a • f z) x = a • torusLaplacian f x := by
  have hc1 := (isSmoothTorus_const (d := d) a).isC2Torus.isC1Torus
  have hf1 := hf.isC2Torus.isC1Torus
  have hpd1 : ∀ j : Fin d, torusPartDeriv j (fun z ↦ a • f z) =
      fun z ↦ a • torusPartDeriv j f z := fun j ↦ by
    funext z; rw [torusPartDeriv_smul j hc1 hf1 z, torusPartDeriv_const_zero j a z, zero_smul,
      zero_add]
  have hpd2 : ∀ j : Fin d, torusPartDeriv j (torusPartDeriv j (fun z ↦ a • f z)) x =
      a • torusPartDeriv j (torusPartDeriv j f) x := fun j ↦ by
    rw [hpd1 j, torusPartDeriv_smul j hc1 (hf.isC2Torus.isC1Torus_torusPartDeriv j) x,
      torusPartDeriv_const_zero j a x, zero_smul, zero_add]
  simp only [torusLaplacian_apply, hpd2, Finset.smul_sum]

/-- Exact iterated spatial Laplacian $\Delta^m \mathbf{u}_\varepsilon = (-1)^m
\mathbf{u}_\varepsilon$. -/
theorem iteratedTorusLaplacian_shearVel (d : ℕ) [NeZero d] (m : ℕ) (lam r₀ ε t : ℝ)
    (x : PeriodicTorus d) :
    iteratedTorusLaplacian m (shearVel d lam r₀ ε t) x =
      (-1 : ℝ) ^ m • shearVel d lam r₀ ε t x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedTorusLaplacian_succ]
    have hfn : iteratedTorusLaplacian m (shearVel d lam r₀ ε t) =
        fun z ↦ (-1 : ℝ) ^ m • shearVel d lam r₀ ε t z := funext ih
    rw [hfn, torusLaplacian_smul_smooth _ (isSmoothTorus_shearVel d lam r₀ ε t),
      torusLaplacian_shearVel, ← neg_one_smul ℝ (shearVel d lam r₀ ε t x), smul_smul, pow_succ]

private lemma sSup_norm_trig_smul_le {d : ℕ} [NeZero d] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {g : ℝ → ℝ} (hg : ∀ θ, |g θ| ≤ 1) :
    sSup (range fun x : PeriodicTorus d ↦
      ‖(c * g (torusCenteredRep x (0 : Fin d))) • EuclideanSpace.single (1 : Fin d) (1 : ℝ)‖) ≤
      1 := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hw : ‖EuclideanSpace.single (1 : Fin d) (1 : ℝ)‖ = 1 := by simp
  dsimp only
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul hc1 (hg _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Uniform $C^1(\mathbb{T}^d)$ bound `torusC1Norm (shearVel ... t) ≤ 2` for $t \ge 0$. -/
theorem torusC1Norm_shearVel_le {d : ℕ} [NeZero d] {lam r₀ ε t : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hr₀ : 0 < r₀) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    torusC1Norm (shearVel d lam r₀ ε t) ≤ 2 := by
  have hα : 0 < shearDecayRate d lam r₀ ε := shearDecayRate_pos hlam0 hlam1 hr₀ hε
  have hexp : Real.exp (-(shearDecayRate d lam r₀ ε) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have he_nn : 0 ≤ Real.exp (-(shearDecayRate d lam r₀ ε) * t) := (Real.exp_pos _).le
  rw [torusC1Norm_def]
  have hs0 : sSup (range fun x ↦ ‖shearVel d lam r₀ ε t x‖) ≤ 1 :=
    sSup_norm_trig_smul_le he_nn hexp Real.abs_sin_le_one
  have hterm : ∀ j : Fin d,
      sSup (range fun x ↦ ‖torusPartDeriv j (shearVel d lam r₀ ε t) x‖) ≤
        if j = (0 : Fin d) then 1 else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      simpa only [torusPartDeriv_shearVel, ite_true] using
        sSup_norm_trig_smul_le he_nn hexp Real.abs_cos_le_one
    · have h0 : ∀ x, ‖torusPartDeriv j (shearVel d lam r₀ ε t) x‖ = 0 := fun x ↦ by
        rw [torusPartDeriv_shearVel, ite_eq_right_iff.mpr fun h ↦ absurd h hj, norm_zero]
      simp [hj, h0]
  have hsj : ∑ j : Fin d, sSup (range fun x ↦ ‖torusPartDeriv j (shearVel d lam r₀ ε t) x‖) ≤ 1 :=
    (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j).trans (by simp)
  linarith

/-- Uniform $C^2(\mathbb{T}^d)$ bound `torusC2Bound (shearVel ... t) ≤ 2` for $t \ge 0$. -/
theorem torusC2Bound_shearVel_le {d : ℕ} [NeZero d] {lam r₀ ε t : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hr₀ : 0 < r₀) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    torusC2Bound (shearVel d lam r₀ ε t) ≤ 2 := by
  have hα : 0 < shearDecayRate d lam r₀ ε := shearDecayRate_pos hlam0 hlam1 hr₀ hε
  have hexp : Real.exp (-(shearDecayRate d lam r₀ ε) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have he_nn : 0 ≤ Real.exp (-(shearDecayRate d lam r₀ ε) * t) := (Real.exp_pos _).le
  rw [torusC2Bound_def]
  have hterm : ∀ j : Fin d, torusC1Norm (torusPartDeriv j (shearVel d lam r₀ ε t)) ≤
      if j = (0 : Fin d) then 2 else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, torusC1Norm_def]
      have hs1 : sSup (range fun x ↦ ‖torusPartDeriv 0 (shearVel d lam r₀ ε t) x‖) ≤ 1 := by
        simpa only [torusPartDeriv_shearVel, ite_true] using
          sSup_norm_trig_smul_le he_nn hexp Real.abs_cos_le_one
      have hk : ∀ k : Fin d, sSup (range fun x ↦
          ‖torusPartDeriv k (torusPartDeriv 0 (shearVel d lam r₀ ε t)) x‖) ≤
            if k = (0 : Fin d) then 1 else 0 := fun k ↦ by
        by_cases hkj : k = 0
        · subst hkj
          have hpd : ∀ x, ‖torusPartDeriv 0 (torusPartDeriv 0 (shearVel d lam r₀ ε t)) x‖ =
              ‖(Real.exp (-(shearDecayRate d lam r₀ ε) * t) *
                  Real.sin (torusCenteredRep x (0 : Fin d))) •
                EuclideanSpace.single (1 : Fin d) (1 : ℝ)‖ := fun x ↦ by
            rw [torusPartDeriv_second_shearVel, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
              norm_neg, shearVel_def]
          simp_rw [hpd, ite_true]
          exact sSup_norm_trig_smul_le he_nn hexp Real.abs_sin_le_one
        · have h0 : ∀ x,
              ‖torusPartDeriv k (torusPartDeriv 0 (shearVel d lam r₀ ε t)) x‖ = 0 := fun x ↦ by
            rw [torusPartDeriv_second_shearVel,
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 hkj, norm_zero]
          simp [hkj, h0]
      have hs2 : ∑ k : Fin d,
          sSup (range fun x ↦ ‖torusPartDeriv k (torusPartDeriv 0 (shearVel d lam r₀ ε t)) x‖) ≤
            1 :=
        (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hk k).trans (by simp)
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, torusC1Norm_def]
      have hfn : torusPartDeriv j (shearVel d lam r₀ ε t) = fun _ ↦ 0 := by
        funext z; rw [torusPartDeriv_shearVel, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      rw [hfn]
      simp_rw [torusPartDeriv_const_zero]
      simp
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j).trans (by simp)

/-- Pointwise time derivative of `shearVel`. -/
theorem hasDerivAt_shearVel (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) (x : PeriodicTorus d) :
    HasDerivAt (fun s ↦ shearVel d lam r₀ ε s x)
      (-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x) t := by
  have heq : (fun s ↦ shearVel d lam r₀ ε s x) =
      fun s ↦ Real.exp (-(shearDecayRate d lam r₀ ε) * s) • shearVel d lam r₀ ε 0 x :=
    funext fun s ↦ shearVel_eq_smul_zero d lam r₀ ε s x
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ -(shearDecayRate d lam r₀ ε) * s)
      (-(shearDecayRate d lam r₀ ε)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(shearDecayRate d lam r₀ ε))
  have hexp := ((Real.hasDerivAt_exp _).comp t hlin).smul_const (shearVel d lam r₀ ε 0 x)
  have hval : (Real.exp (-(shearDecayRate d lam r₀ ε) * t) * -(shearDecayRate d lam r₀ ε)) •
      shearVel d lam r₀ ε 0 x = -(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x := by
    rw [shearVel_eq_smul_zero d lam r₀ ε t x, smul_smul, mul_comm]
  exact hval ▸ hexp

/-- Space-time derivative `spaceTimeDt T (shearVel ...)` on $[0, T]$ for $T > 0$. -/
theorem spaceTimeDt_shearVel {d : ℕ} [NeZero d] {T : ℝ} (hT : 0 < T) (lam r₀ ε : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : PeriodicTorus d) :
    spaceTimeDt T (shearVel d lam r₀ ε) t x =
      -(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x := by
  rw [spaceTimeDt_def]
  exact (hasDerivAt_shearVel d lam r₀ ε t x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- Strict positivity of the kinetic $L^2(\mathbb{T}^d)$ norm $\int_{\mathbb{T}^d}
|\mathbf{u}|^2\,dx$ for the shear eigenmode. -/
theorem integral_norm_sq_shearVel_pos (d : ℕ) [NeZero d] (lam r₀ ε t : ℝ) :
    0 < ∫ x : PeriodicTorus d, ‖shearVel d lam r₀ ε t x‖ ^ 2 := by
  set f : PeriodicTorus d → ℝ := fun x ↦ ‖shearVel d lam r₀ ε t x‖ ^ 2
  have hf_cont : Continuous f :=
    ((isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus.continuous.norm.pow 2)
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ sq_nonneg _
  let x₀ : PeriodicTorus d := torusQuot (EuclideanSpace.single (0 : Fin d) (Real.pi / 2))
  have hpos : 0 < f x₀ := by
    have hs : Real.sin (torusCenteredRep x₀ (0 : Fin d)) = 1 := by
      have hsin := sin_torusCenteredRep_torusQuot
        (EuclideanSpace.single (0 : Fin d) (Real.pi / 2)) (0 : Fin d)
      change Real.sin (torusCenteredRep x₀ (0 : Fin d)) =
        Real.sin ((EuclideanSpace.single (0 : Fin d) (Real.pi / 2)) (0 : Fin d)) at hsin
      rw [hsin]; simp
    have hw : ‖EuclideanSpace.single (1 : Fin d) (1 : ℝ)‖ = 1 := by simp
    have hf_val : f x₀ = (Real.exp (-(shearDecayRate d lam r₀ ε) * t)) ^ 2 := by
      dsimp [f]; rw [shearVel_def, hs, mul_one, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hf_val]; positivity
  have hne : ∫ x : PeriodicTorus d, f x ≠ 0 := by
    intro h0
    have hae : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp h0
    have hU_pos : 0 < volume {x | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measure_pos volume ⟨x₀, hpos⟩
    have hvol0 : volume {x | f x ≠ 0} = 0 := by simpa [EventuallyEq, ae_iff] using hae
    exact hU_pos.ne' (measure_mono_null (fun x (hx : 0 < f x) ↦ hx.ne') hvol0)
  exact lt_of_le_of_ne (integral_nonneg hf_nn) hne.symm

/-- Exact evaluation of `alignmentForcePV` on `shearVel`. -/
theorem alignmentForcePV_shearVel {d : ℕ} [NeZero d] (lam r₀ ε t : ℝ) (x : PeriodicTorus d) :
    alignmentForcePV lam (fun _ ↦ r₀) (shearVel d lam r₀ ε t) x =
      -(r₀ * alignmentEigenvalue d lam) • shearVel d lam r₀ ε t x := by
  have heq : shearVel d lam r₀ ε t = fun y ↦
      (Real.exp (-(shearDecayRate d lam r₀ ε) * t) *
        Real.sin (torusCenteredRep y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)) •
      EuclideanSpace.single (1 : Fin d) (1 : ℝ) := by
    funext y; rw [shearVel_def, fin_zero_eq_mk]
  rw [heq]
  exact alignmentForcePV_const_density_sin_mode r₀ _ _ x

/-! ### 2. Nonlocal alignment pairings, continuity, momentum, energy, and Definition 2.1 -/

private lemma torus_integrable_of_cont {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : PeriodicTorus d → E} (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuousOn_const_mul_inner {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Set X} (c : ℝ) {u v : X → H}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ c * ⟪u t, v t⟫) s :=
  (continuousOn_const (c := c)).mul (hu.inner hv)

private lemma integrableOn_trunc_inner_left {d : ℕ} {lam δ : ℝ} (hlam0 : 0 < lam) (hδ : 0 < δ)
    (r₀ : ℝ) {u φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC1Torus u)
    (hφ : IsC1Torus φ) :
    IntegrableOn (fun p : PeriodicTorus d × PeriodicTorus d ↦
      r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1⟫ * periodicFracKernel lam (p.1 - p.2))
      {p : PeriodicTorus d × PeriodicTorus d | δ ≤ ‖torusCenteredRep (p.1 - p.2)‖} volume := by
  obtain ⟨CK, hCK0, hCK⟩ := exists_periodicFracKernel_le_of_le_norm (d := d) hlam0 hδ
  let S : Set (PeriodicTorus d × PeriodicTorus d) :=
    {p | δ ≤ ‖torusCenteredRep (p.1 - p.2)‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (measurable_torusCenteredRep.comp (measurable_fst.sub measurable_snd)).norm
  have hmeas : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1⟫ * periodicFracKernel lam (p.1 - p.2)) volume :=
    ((continuous_const (y := r₀ * r₀)).mul <| Continuous.inner (𝕜 := ℝ)
      ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd))
      (hφ.continuous.comp continuous_fst)).aestronglyMeasurable.mul
      ((measurable_periodicFracKernel lam).comp (measurable_fst.sub measurable_snd)
        |>.aestronglyMeasurable)
  refine (integrableOn_const (by simp : volume S < ⊤).ne
    (C := r₀ * r₀ * (2 * torusC1Norm u) * torusC1Norm φ * CK)).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (periodicFracKernel_nonneg lam _),
    abs_of_nonneg (mul_self_nonneg r₀)]
  have hsub : ‖u p.1 - u p.2‖ ≤ 2 * torusC1Norm u := by
    have := add_le_add (norm_le_torusC1Norm hu p.1) (norm_le_torusC1Norm hu p.2)
    linarith [norm_sub_le (u p.1) (u p.2)]
  have hcs : |⟪u p.1 - u p.2, φ p.1⟫| ≤ (2 * torusC1Norm u) * torusC1Norm φ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hsub (norm_le_torusC1Norm hφ p.1)
      (norm_nonneg _) (mul_nonneg zero_le_two (torusC1Norm_nonneg hu)))
  calc r₀ * r₀ * |⟪u p.1 - u p.2, φ p.1⟫| * periodicFracKernel lam (p.1 - p.2)
      ≤ r₀ * r₀ * ((2 * torusC1Norm u) * torusC1Norm φ) * CK :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcs (mul_self_nonneg r₀)) (hCK _ hp)
          (periodicFracKernel_nonneg lam _)
          (mul_nonneg (mul_self_nonneg r₀) (mul_nonneg
            (mul_nonneg zero_le_two (torusC1Norm_nonneg hu)) (torusC1Norm_nonneg hφ)))
    _ = r₀ * r₀ * (2 * torusC1Norm u) * torusC1Norm φ * CK := by ring

private lemma setIntegral_sub_diag_eq_alignmentForceTrunc {d : ℕ} {lam δ : ℝ}
    (hlam0 : 0 < lam) (hδ : 0 < δ) (r₀ : ℝ)
    {u φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC2Torus u) (hφ : IsC1Torus φ)
    (hF_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1 - φ p.2⟫ * periodicFracKernel lam (p.1 - p.2)) volume) :
    (1 / 2 : ℝ) * ∫ p in {p : PeriodicTorus d × PeriodicTorus d |
        δ ≤ ‖torusCenteredRep (p.1 - p.2)‖},
        r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1 - φ p.2⟫ * periodicFracKernel lam (p.1 - p.2) =
      -r₀ * ∫ x : PeriodicTorus d,
        ⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫ := by
  let S : Set (PeriodicTorus d × PeriodicTorus d) := {p | δ ≤ ‖torusCenteredRep (p.1 - p.2)‖}
  have hms : MeasurableSet S := measurableSet_le measurable_const
    (measurable_torusCenteredRep.comp (measurable_fst.sub measurable_snd)).norm
  let F : PeriodicTorus d × PeriodicTorus d → ℝ := fun p ↦
    r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1 - φ p.2⟫ * periodicFracKernel lam (p.1 - p.2)
  let G : PeriodicTorus d × PeriodicTorus d → ℝ := fun p ↦
    r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1⟫ * periodicFracKernel lam (p.1 - p.2)
  let H : PeriodicTorus d × PeriodicTorus d → ℝ := fun p ↦
    r₀ * r₀ * ⟪u p.1 - u p.2, φ p.2⟫ * periodicFracKernel lam (p.1 - p.2)
  have hG_int : IntegrableOn G S volume :=
    integrableOn_trunc_inner_left hlam0 hδ r₀ hu.isC1Torus hφ
  have hH_swap : ∫ p in S, H p = -∫ p in S, G p := by
    rw [← integral_indicator hms, ← integral_indicator hms, Measure.volume_eq_prod,
      ← integral_prod_swap (S.indicator G), ← integral_neg]
    congr 1; funext p
    have hmem : (p.2, p.1) ∈ S ↔ p ∈ S := by
      simp only [S, mem_ofPred_eq]; rw [← neg_sub p.1 p.2, norm_torusCenteredRep_neg]
    by_cases hp : p ∈ S
    · have hp' : (p.2, p.1) ∈ S := hmem.mpr hp
      simp only [indicator_of_mem hp, indicator_of_mem hp', Prod.swap, H, G]
      rw [← neg_sub p.1 p.2, periodicFracKernel_neg,
        show u p.2 - u p.1 = -(u p.1 - u p.2) by abel, inner_neg_left]; ring
    · simp [indicator_of_notMem hp, indicator_of_notMem (mt hmem.mp hp), Prod.swap]
  have hF_split : ∫ p in S, F p = 2 * ∫ p in S, G p := by
    have hH_int : IntegrableOn H S volume := by
      have hEq : H = fun p ↦ G p - F p := funext fun p ↦ by
        simp only [F, G, H, inner_sub_right]; ring
      rw [hEq]; exact hG_int.sub hF_int.integrableOn
    have hFG : ∫ p in S, F p = ∫ p in S, (G p - H p) := by
      congr 1; funext p; simp only [F, G, H, inner_sub_right]; ring
    rw [hFG, integral_sub hG_int hH_int, hH_swap]; ring
  have hG_fubini : ∫ p in S, G p =
      -r₀ * ∫ x : PeriodicTorus d, ⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫ := by
    obtain ⟨CK, hCK0, hCK⟩ := exists_periodicFracKernel_le_of_le_norm (d := d) hlam0 hδ
    rw [← integral_indicator hms, Measure.volume_eq_prod,
      integral_prod _ (hG_int.integrable_indicator hms), ← integral_const_mul (-r₀)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    let Sx : Set (PeriodicTorus d) := {y | δ ≤ ‖torusCenteredRep (x - y)‖}
    have hSx : MeasurableSet Sx := measurableSet_le measurable_const
      (measurable_torusCenteredRep.comp (measurable_const.sub measurable_id)).norm
    have hind : (fun y : PeriodicTorus d ↦ S.indicator G (x, y)) =
        Sx.indicator (fun y ↦ G (x, y)) := by
      funext y; by_cases hy : δ ≤ ‖torusCenteredRep (x - y)‖ <;> simp [indicator, hy, S, Sx]
    dsimp only; rw [hind, integral_indicator hSx]
    let K : PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ (periodicFracKernel lam (x - y) * r₀) • (u y - u x)
    have hK_int : IntegrableOn K Sx volume := by
      have hK_meas : AEStronglyMeasurable K (volume.restrict Sx) :=
        ((measurable_periodicFracKernel lam).comp (measurable_const.sub measurable_id)
          |>.mul measurable_const).aestronglyMeasurable.smul
          (hu.isC1Torus.continuous.sub continuous_const).aestronglyMeasurable
      refine (integrableOn_const (by simp : volume Sx < ⊤).ne
        (C := CK * |r₀| * (2 * torusC1Norm u))).mono' hK_meas ?_
      filter_upwards [ae_restrict_mem hSx] with y hy
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (periodicFracKernel_nonneg lam _),
        Real.norm_eq_abs]
      have hu_sub : ‖u y - u x‖ ≤ 2 * torusC1Norm u := by
        have := add_le_add
          (norm_le_torusC1Norm hu.isC1Torus y) (norm_le_torusC1Norm hu.isC1Torus x)
        linarith [norm_sub_le (u y) (u x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hCK _ hy) (abs_nonneg _)) hu_sub
        (norm_nonneg _) (mul_nonneg hCK0 (abs_nonneg _))
    have hcomm := (innerSL ℝ (φ x)).integral_comp_comm hK_int
    have hpt : (fun y ↦ G (x, y)) = fun y ↦ -r₀ * innerSL ℝ (φ x) (K y) := by
      funext y
      simp only [G, K, innerSL_apply_apply]
      rw [real_inner_smul_right, real_inner_comm (u y - u x) (φ x),
        show u y - u x = -(u x - u y) by abel, inner_neg_left]
      ring
    rw [hpt, integral_const_mul]
    change -r₀ * ∫ y in Sx, innerSL ℝ (φ x) (K y) = _
    rw [hcomm, alignmentForceTrunc_def, innerSL_apply_apply, real_inner_comm _ (φ x)]
  rw [hF_split, hG_fubini]; ring

private lemma continuous_inner_alignmentForceTrunc_const {d : ℕ} {lam δ : ℝ} (hlam0 : 0 < lam)
    (hδ : 0 < δ) (r₀ : ℝ) {u φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC2Torus u)
    (hφ : IsC1Torus φ) :
    Continuous (fun x : PeriodicTorus d ↦ ⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫) := by
  have hcon : ∀ x, alignmentForceTrunc lam δ (fun _ ↦ r₀) u x =
      ∫ z in {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖},
        alignmentForceSymIntegrand lam (fun _ ↦ r₀) u x z := fun x ↦
    alignmentForceTrunc_eq_setIntegral_sym hlam0 hδ continuous_const hu.isC1Torus.continuous x
  simp_rw [hcon]
  obtain ⟨CK, hCK0, hCK⟩ := exists_periodicFracKernel_le_of_le_norm (d := d) hlam0 hδ
  set CB := ((1 / 2 : ℝ) * CK) * (|r₀| * (2 * torusC1Norm u) + |r₀| * (2 * torusC1Norm u))
  have hcont_trunc : Continuous (fun x : PeriodicTorus d ↦
      ∫ z in {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖},
        alignmentForceSymIntegrand lam (fun _ ↦ r₀) u x z) := by
    refine continuous_of_dominated (bound := fun _ ↦ CB) (fun x ↦ ?_) (fun x ↦ ?_)
      (integrable_const CB) (Eventually.of_forall fun z ↦ ?_)
    · change AEStronglyMeasurable (fun z ↦ alignmentForceSymIntegrand lam (fun _ ↦ r₀) u x z) _
      simp_rw [alignmentForceSymIntegrand_def]
      have hm : AEStronglyMeasurable
          (fun z : PeriodicTorus d ↦ (1 / 2 : ℝ) * periodicFracKernel lam z) volume :=
        (measurable_const.mul (measurable_periodicFracKernel lam)).aestronglyMeasurable
      have hc1 : Continuous (fun z : PeriodicTorus d ↦ r₀ • (u (x + z) - u x)) :=
        (continuous_const (y := r₀)).smul
          ((hu.isC1Torus.continuous.comp (continuous_const.add continuous_id)).sub
            continuous_const)
      have hc2 : Continuous (fun z : PeriodicTorus d ↦ r₀ • (u (x - z) - u x)) :=
        (continuous_const (y := r₀)).smul
          ((hu.isC1Torus.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const)
      exact (hm.smul (hc1.add hc2).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const
        measurable_torusCenteredRep.norm)] with z hz
      rw [alignmentForceSymIntegrand_def, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (by positivity) (periodicFracKernel_nonneg lam z))]
      have hdiff : ∀ w : PeriodicTorus d, ‖u w - u x‖ ≤ 2 * torusC1Norm u := fun w ↦ by
        have := add_le_add (norm_le_torusC1Norm hu.isC1Torus w) (norm_le_torusC1Norm hu.isC1Torus x)
        linarith [norm_sub_le (u w) (u x)]
      have hnorm : ‖r₀ • (u (x + z) - u x) + r₀ • (u (x - z) - u x)‖ ≤
          |r₀| * (2 * torusC1Norm u) + |r₀| * (2 * torusC1Norm u) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hdiff _) (abs_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCK z hz) (by positivity)) hnorm
        (norm_nonneg _) (mul_nonneg (by positivity) hCK0)
    · simp_rw [alignmentForceSymIntegrand_def]
      have h1 : Continuous (fun x ↦ r₀ • (u (x + z) - u x)) :=
        (continuous_const (y := r₀)).smul
          ((hu.isC1Torus.continuous.comp (continuous_id.add continuous_const)).sub
            hu.isC1Torus.continuous)
      have h2 : Continuous (fun x ↦ r₀ • (u (x - z) - u x)) :=
        (continuous_const (y := r₀)).smul
          ((hu.isC1Torus.continuous.comp (continuous_id.sub continuous_const)).sub
            hu.isC1Torus.continuous)
      exact (continuous_const (y := (1 / 2 : ℝ) * periodicFracKernel lam z)).smul (h1.add h2)
  exact Continuous.inner (𝕜 := ℝ) hcont_trunc hφ.continuous

private lemma integral_prod_inner_sub_periodicFracKernel_eq {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (r₀ : ℝ)
    {u φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC2Torus u) (hφ : IsC1Torus φ) :
    (1 / 2 : ℝ) * ∫ p : PeriodicTorus d × PeriodicTorus d,
        r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1 - φ p.2⟫ * periodicFracKernel lam (p.1 - p.2) =
      -r₀ * ∫ x : PeriodicTorus d, ⟪alignmentForcePV lam (fun _ ↦ r₀) u x, φ x⟫ := by
  let F : PeriodicTorus d × PeriodicTorus d → ℝ := fun p ↦
    r₀ * r₀ * ⟪u p.1 - u p.2, φ p.1 - φ p.2⟫ * periodicFracKernel lam (p.1 - p.2)
  let S : ℝ → Set (PeriodicTorus d × PeriodicTorus d) :=
    fun δ ↦ {p | δ ≤ ‖torusCenteredRep (p.1 - p.2)‖}
  have hF_meas : AEStronglyMeasurable F volume :=
    ((continuous_const (y := r₀ * r₀)).mul <| Continuous.inner (𝕜 := ℝ)
      ((hu.isC1Torus.continuous.comp continuous_fst).sub
        (hu.isC1Torus.continuous.comp continuous_snd))
      ((hφ.continuous.comp continuous_fst).sub
        (hφ.continuous.comp continuous_snd))).aestronglyMeasurable.mul
      ((measurable_periodicFracKernel lam).comp (measurable_fst.sub measurable_snd)
        |>.aestronglyMeasurable)
  have hF_int : Integrable F volume := by
    refine ((integrable_prod_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1).const_mul
      (r₀ * r₀ * torusC1Norm u * torusC1Norm φ)).mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (periodicFracKernel_nonneg lam _),
      abs_of_nonneg (mul_self_nonneg r₀)]
    have hcs := abs_real_inner_le_norm (u p.1 - u p.2) (φ p.1 - φ p.2)
    have hprod := mul_le_mul (norm_sub_le_of_isC1Torus hu.isC1Torus p.1 p.2)
      (norm_sub_le_of_isC1Torus hφ p.1 p.2) (norm_nonneg _)
      (mul_nonneg (torusC1Norm_nonneg hu.isC1Torus) (norm_nonneg _))
    calc r₀ * r₀ * |⟪u p.1 - u p.2, φ p.1 - φ p.2⟫| * periodicFracKernel lam (p.1 - p.2)
        ≤ r₀ * r₀ * ((torusC1Norm u * ‖torusCenteredRep (p.1 - p.2)‖) *
            (torusC1Norm φ * ‖torusCenteredRep (p.1 - p.2)‖)) *
            periodicFracKernel lam (p.1 - p.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcs.trans hprod)
            (mul_self_nonneg r₀)) (periodicFracKernel_nonneg lam _)
      _ = r₀ * r₀ * torusC1Norm u * torusC1Norm φ *
            (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by ring
  have hms : ∀ δ : ℝ, MeasurableSet (S δ) := fun δ ↦
    measurableSet_le measurable_const
      (measurable_torusCenteredRep.comp (measurable_fst.sub measurable_snd)).norm
  have hlimL : Tendsto (fun δ : ℝ ↦ (1 / 2 : ℝ) * ∫ p in S δ, F p) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ p, F p)) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [← integral_indicator (hms _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖F p‖)
      (Eventually.of_forall fun δ ↦ hF_int.aestronglyMeasurable.indicator (hms δ))
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self F p)
      hF_int.norm ?_
    have hae : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume, p.1 ≠ p.2 := by
      rw [ae_iff]; simpa [Classical.not_not] using volume_diag_periodicTorus_eq_zero (d := d)
    filter_upwards [hae] with p hp
    refine tendsto_const_nhds.congr' ?_
    have hpos : 0 < ‖torusCenteredRep (p.1 - p.2)‖ :=
      norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp (sub_ne_zero.mpr hp))
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    simp [S, hδ.2.le]
  have hlimR : Tendsto (fun δ : ℝ ↦ -r₀ * ∫ x : PeriodicTorus d,
      ⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫) (𝓝[>] 0)
      (𝓝 (-r₀ * ∫ x : PeriodicTorus d, ⟪alignmentForcePV lam (fun _ ↦ r₀) u x, φ x⟫)) := by
    refine tendsto_const_nhds.mul ?_
    set C0 := ((1 / 2 : ℝ) * torusC1Norm (fun _ : PeriodicTorus d ↦ r₀) * torusC2Bound u +
      torusC1Norm (fun _ : PeriodicTorus d ↦ r₀) * torusC1Norm u) *
      (∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) *
      torusC1Norm φ
    have hmeas : ∀ᶠ δ : ℝ in 𝓝[>] 0, AEStronglyMeasurable
        (fun x : PeriodicTorus d ↦ ⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫) volume := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (continuous_inner_alignmentForceTrunc_const hlam0 hδ r₀ hu hφ).aestronglyMeasurable
    have hbound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ x : PeriodicTorus d ∂volume,
        ‖⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫‖ ≤ C0 := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul (norm_alignmentForceTrunc_le hlam0 hlam1 hδ
        (isSmoothTorus_const r₀).isC2Torus.isC1Torus hu x) (norm_le_torusC1Norm hφ x)
        (norm_nonneg _) (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (torusC1Norm_nonneg (isSmoothTorus_const r₀).isC2Torus.isC1Torus))
          (torusC2Bound_nonneg hu))
          (mul_nonneg (torusC1Norm_nonneg (isSmoothTorus_const r₀).isC2Torus.isC1Torus)
            (torusC1Norm_nonneg hu.isC1Torus)))
          (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam _)))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C0) hmeas hbound
      (integrable_const C0) (Eventually.of_forall fun x ↦ ?_)
    exact (tendsto_alignmentForceTrunc_alignmentForcePV hlam0 hlam1
      (isSmoothTorus_const r₀).isC2Torus.isC1Torus hu x).inner tendsto_const_nhds
  have hcongr : (fun δ : ℝ ↦ (1 / 2 : ℝ) * ∫ p in S δ, F p) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦ -r₀ * ∫ x : PeriodicTorus d,
        ⟪alignmentForceTrunc lam δ (fun _ ↦ r₀) u x, φ x⟫ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact setIntegral_sub_diag_eq_alignmentForceTrunc hlam0 hδ r₀ hu hφ hF_int
  exact tendsto_nhds_unique (hlimL.congr' hcongr) hlimR

/-- Exact evaluation of the nonlocal alignment bilinear pairing on `shearVel`. -/
theorem shear_nonlocal_momentum_pairing {d : ℕ} [NeZero d] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (r₀ ε t : ℝ) {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsC1Torus φ) :
    (1 / 2 : ℝ) * ∫ p : PeriodicTorus d × PeriodicTorus d,
        r₀ * r₀ * ⟪shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2, φ p.1 - φ p.2⟫ *
          periodicFracKernel lam (p.1 - p.2) =
      (r₀ ^ 2 * alignmentEigenvalue d lam) *
        ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ x⟫ := by
  rw [integral_prod_inner_sub_periodicFracKernel_eq hlam0 hlam1 r₀
    (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus hφ]
  simp_rw [alignmentForcePV_shearVel, real_inner_smul_left]
  rw [integral_const_mul]; ring

/-- Exact nonlocal energy dissipation identity on `shearVel`. -/
theorem shear_nonlocal_diss_eq {d : ℕ} [NeZero d] {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (r₀ ε t : ℝ) :
    (1 / 2 : ℝ) * ∫ p : PeriodicTorus d × PeriodicTorus d,
        r₀ * r₀ * ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2) =
      (r₀ ^ 2 * alignmentEigenvalue d lam) *
        ∫ x : PeriodicTorus d, ‖shearVel d lam r₀ ε t x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    shear_nonlocal_momentum_pairing hlam0 hlam1 r₀ ε t
      (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus

/-- Continuity equation satisfied by `(shearDensity r₀, shearVel d lam r₀ ε)` for every $C^1$
space-time test function. -/
theorem shear_continuity_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T : ℝ} (lam r₀ ε : ℝ)
    (ψ : ℝ → PeriodicTorus d → ℝ) (hψ : IsC1SpaceTime T ψ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    (∫ x : PeriodicTorus d, shearDensity r₀ τ x * ψ τ x) -
        (∫ x : PeriodicTorus d, shearDensity r₀ 0 x * ψ 0 x) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (shearDensity r₀ t x * spaceTimeDt T ψ t x +
          shearDensity r₀ t x * ⟪shearVel d lam r₀ ε t x, torusGrad (ψ t) x⟫) := by
  simp only [shearDensity_def]
  have hIoo_sub : Ioo 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hτ.2⟩
  have hdiv_zero : ∀ t ∈ Ioo 0 τ,
      ∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ ε t x, torusGrad (ψ t) x⟫ = 0 :=
    fun t ht ↦ by
    have hψt := hψ.isC1Torus (hIoo_sub ht)
    have hut := (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus
    have hpt : ∀ x : PeriodicTorus d,
        ⟪shearVel d lam r₀ ε t x, torusGrad (ψ t) x⟫ =
          torusDiv (fun y ↦ ψ t y • shearVel d lam r₀ ε t y) x := fun x ↦ by
      rw [torusDiv_smul hψt hut x, torusDiv_shearVel hd, mul_zero, add_zero, real_inner_comm]
    simp_rw [hpt, integral_const_mul, integral_torusDiv_eq_zero (hψt.smul hut), mul_zero]
  have hinner_eq : ∀ t ∈ Ioo 0 τ,
      ∫ x : PeriodicTorus d,
          (r₀ * spaceTimeDt T ψ t x + r₀ * ⟪shearVel d lam r₀ ε t x, torusGrad (ψ t) x⟫) =
        r₀ * ∫ x : PeriodicTorus d, spaceTimeDt T ψ t x := fun t ht ↦ by
    have htIcc := hIoo_sub ht
    have hdt_cont : Continuous (fun x ↦ r₀ * spaceTimeDt T ψ t x) :=
      (continuous_const (y := r₀)).mul
        (hψ.continuousOn_spaceTimeDt.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨htIcc, mem_univ x⟩)
    have hgr_cont : Continuous (fun x ↦ r₀ * ⟪shearVel d lam r₀ ε t x, torusGrad (ψ t) x⟫) :=
      (continuous_const (y := r₀)).mul <| Continuous.inner (𝕜 := ℝ)
        (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus.continuous
        (hψ.continuousOn_torusGrad.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨htIcc, mem_univ x⟩)
    rw [integral_add (torus_integrable_of_cont hdt_cont) (torus_integrable_of_cont hgr_cont),
      hdiv_zero t ht, add_zero, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq, integral_const_mul]
  have hint_prod : Integrable (uncurry (spaceTimeDt T ψ))
      ((volume.restrict (Ioo 0 τ)).prod volume) := by
    have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
      isCompact_Icc.prod isCompact_univ
    have hon : IntegrableOn (uncurry (spaceTimeDt T ψ)) (Ioo 0 τ ×ˢ univ) volume :=
      (ContinuousOn.integrableOn_compact hcomp hψ.continuousOn_spaceTimeDt).mono_set
        (prod_mono hIoo_sub Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at hon
  rw [integral_const_mul, integral_const_mul, integral_integral_swap hint_prod]
  simp_rw [integral_Ioo_spaceTimeDt hψ hτ.1 hτ.2]
  rw [integral_sub (torus_integrable_of_cont (hψ.isC1Torus hτ).continuous)
    (torus_integrable_of_cont (hψ.isC1Torus ⟨le_rfl, hτ.1.trans hτ.2⟩).continuous)]; ring

private lemma shear_lap_inner_eq {d : ℕ} [NeZero d] (m : ℕ) (lam r₀ ε t : ℝ)
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : MemTorusH2m m φ) :
    ∫ x : PeriodicTorus d,
        ⟪weakIteratedLaplacian m (shearVel d lam r₀ ε t) x, weakIteratedLaplacian m φ x⟫ =
      ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ x⟫ := by
  have hsu := isSmoothTorus_shearVel d lam r₀ ε t
  have hcongr : ∫ x : PeriodicTorus d,
        ⟪weakIteratedLaplacian m (shearVel d lam r₀ ε t) x, weakIteratedLaplacian m φ x⟫ =
      ∫ x : PeriodicTorus d,
        ⟪(-1 : ℝ) ^ m • shearVel d lam r₀ ε t x, weakIteratedLaplacian m φ x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hsu.weakIteratedLaplacian_ae_eq m] with x hx
    rw [hx, iteratedTorusLaplacian_shearVel]
  have hswap1 : ∫ x : PeriodicTorus d,
        ⟪shearVel d lam r₀ ε t x, weakIteratedLaplacian m φ x⟫ =
      ∫ x : PeriodicTorus d, ⟪weakIteratedLaplacian m φ x, shearVel d lam r₀ ε t x⟫ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hswap2 : ∫ x : PeriodicTorus d, ⟪φ x, shearVel d lam r₀ ε t x⟫ =
      ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ x⟫ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [hcongr]
  simp_rw [real_inner_smul_left]
  rw [integral_const_mul, hswap1,
    ← (hasWeakIteratedLaplacian_iff.mp hφ.hasWeakIteratedLaplacian).2.2
      (shearVel d lam r₀ ε t) hsu]
  simp_rw [iteratedTorusLaplacian_shearVel, real_inner_smul_right]
  rw [integral_const_mul, hswap2, ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]

private lemma shear_conv_inner_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) (lam r₀ ε t : ℝ)
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφt : IsC1Torus φ) :
    ∫ x : PeriodicTorus d,
        r₀ * ⟪torusConvDeriv φ x (shearVel d lam r₀ ε t x), shearVel d lam r₀ ε t x⟫ = 0 := by
  have hut := (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus
  set i1 : Fin d := (1 : Fin d)
  have hne : (0 : Fin d) ≠ i1 := zero_ne_one_fin hd
  have hsq_c1 : IsC1Torus (fun y ↦ ‖shearVel d lam r₀ ε t y‖ ^ 2) := by
    have heq : (fun y ↦ ‖shearVel d lam r₀ ε t y‖ ^ 2) =
        fun y ↦ ⟪shearVel d lam r₀ ε t y, shearVel d lam r₀ ε t y⟫ := by
      funext y; rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact hut.inner hut
  have hφi1_c1 : IsC1Torus (fun y ↦ φ y i1) := by
    rw [isC1Torus_iff]
    have hlift : torusLift (fun y ↦ φ y i1) =
        (EuclideanSpace.proj i1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ torusLift φ := by
      ext y; simp_rw [Function.comp_apply, torusLift_apply]; rfl
    rw [hlift]
    exact (EuclideanSpace.proj i1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      (isC1Torus_iff.mp hφt)
  have hpt : ∀ x : PeriodicTorus d,
      ⟪torusConvDeriv φ x (shearVel d lam r₀ ε t x), shearVel d lam r₀ ε t x⟫ =
        torusPartDeriv i1 (fun y ↦ ‖shearVel d lam r₀ ε t y‖ ^ 2 * φ y i1) x := fun x ↦ by
    set c :=
      Real.exp (-(shearDecayRate d lam r₀ ε) * t) * Real.sin (torusCenteredRep x (0 : Fin d))
    have hi1 : shearVel d lam r₀ ε t x i1 = c := by
      rw [shearVel_def, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    have hconv : torusConvDeriv φ x (shearVel d lam r₀ ε t x) = c • torusPartDeriv i1 φ x := by
      rw [torusConvDeriv_def, ← hi1]
      refine Finset.sum_eq_single i1 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hj0 : shearVel d lam r₀ ε t x j = 0 := by
        rw [shearVel_def, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]
      rw [hj0, zero_smul]
    have hlhs : ⟪torusConvDeriv φ x (shearVel d lam r₀ ε t x), shearVel d lam r₀ ε t x⟫ =
        ‖shearVel d lam r₀ ε t x‖ ^ 2 * torusPartDeriv i1 φ x i1 := by
      have hw : ‖EuclideanSpace.single i1 (1 : ℝ)‖ = 1 := by simp
      have hnorm : c ^ 2 = ‖shearVel d lam r₀ ε t x‖ ^ 2 := by
        rw [shearVel_def, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
      conv_lhs => rw [hconv, shearVel_def]
      rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul]
      change c * (c * (torusPartDeriv i1 φ x) i1) = _
      rw [← mul_assoc, ← sq, hnorm]
    have hpd_sq : torusPartDeriv i1 (fun y ↦ ‖shearVel d lam r₀ ε t y‖ ^ 2) x = 0 := by
      have heq : (fun y ↦ ‖shearVel d lam r₀ ε t y‖ ^ 2) =
          fun y ↦ ⟪shearVel d lam r₀ ε t y, shearVel d lam r₀ ε t y⟫ := by
        funext y; rw [real_inner_self_eq_norm_sq]
      have hpd_u : torusPartDeriv i1 (shearVel d lam r₀ ε t) x = 0 := by
        rw [torusPartDeriv_shearVel, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
      rw [heq, torusPartDeriv_inner i1 hut hut x, hpd_u, inner_zero_left, inner_zero_right,
        add_zero]
    rw [hlhs, torusPartDeriv_mul i1 hsq_c1 hφi1_c1 x, hpd_sq, zero_mul, zero_add,
      torusPartDeriv_coord i1 i1 φ hφt.differentiable_torusLift x]
  simp_rw [hpt, integral_const_mul]
  rw [integral_torusPartDeriv_eq_zero (hsq_c1.mul hφi1_c1) i1, mul_zero]

private lemma continuous_sum_univ {X ι E : Type*} [Fintype ι] [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {f : ι → X → E}
    (hf : ∀ i : ι, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have haux : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact haux Finset.univ

private lemma integral_Ioo_exp_neg_mul {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∫ t in Ioo 0 τ, Real.exp (-c * t) = (1 - Real.exp (-c * τ)) / c := by
  have hderiv : ∀ s ∈ uIcc 0 τ,
      HasDerivAt (fun t ↦ (-c⁻¹) * Real.exp (-c * t)) (Real.exp (-c * s)) s := fun s _ ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) s := by
      simpa using (hasDerivAt_id s).const_mul (-c)
    have he := ((Real.hasDerivAt_exp _).comp s hl).const_mul (-c⁻¹)
    have hval : (-c⁻¹) * (Real.exp (-c * s) * -c) = Real.exp (-c * s) := by
      field_simp [hc.ne']
    exact hval ▸ he
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-c * s)) volume 0 τ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hτ, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
  rw [hftc]; simp only [mul_zero, Real.exp_zero]; field_simp [hc.ne']; ring

private lemma shear_momentum_lap_inner_t {d : ℕ} [NeZero d] {T lam r₀ ε τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (m : ℕ) {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ_h2m : ∀ t ∈ Icc 0 T, MemTorusH2m m (φ t)) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    ∫ x : PeriodicTorus d,
        ⟪weakIteratedLaplacian m (shearVel d lam r₀ ε t) x, weakIteratedLaplacian m (φ t) x⟫ =
      ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ t x⟫ :=
  shear_lap_inner_eq m lam r₀ ε t (hφ_h2m t ⟨ht.1.le, ht.2.le.trans hτ.2⟩)

private lemma shear_momentum_rhs_t {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T lam γ r₀ ε τ : ℝ}
    (hτ : τ ∈ Icc 0 T) {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsC1SpaceTime T φ) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    ∫ x : PeriodicTorus d,
        (r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ +
          r₀ * ⟪torusConvDeriv (φ t) x (shearVel d lam r₀ ε t x), shearVel d lam r₀ ε t x⟫ +
          pressure γ r₀ * torusDiv (φ t) x) =
      ∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ := by
  have htIcc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ.2⟩
  have hφt := hφ.isC1Torus htIcc
  have hut := (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus
  have h1 : Integrable (fun x ↦ r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫) volume :=
    torus_integrable_of_cont <| (continuous_const (y := r₀)).mul <| Continuous.inner (𝕜 := ℝ)
      hut.continuous (hφ.continuousOn_spaceTimeDt.comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨htIcc, mem_univ x⟩)
  have h2 : Integrable (fun x ↦
      r₀ * ⟪torusConvDeriv (φ t) x (shearVel d lam r₀ ε t x),
        shearVel d lam r₀ ε t x⟫) volume := by
    have hc : Continuous (fun x ↦ torusConvDeriv (φ t) x (shearVel d lam r₀ ε t x)) := by
      simp_rw [torusConvDeriv_def]
      exact continuous_sum_univ fun j ↦
        ((EuclideanSpace.proj j).continuous.comp hut.continuous).smul
          (hφt.continuous_torusPartDeriv j)
    exact torus_integrable_of_cont ((continuous_const (y := r₀)).mul
      (Continuous.inner (𝕜 := ℝ) hc hut.continuous))
  have h3 : Integrable (fun x ↦ pressure γ r₀ * torusDiv (φ t) x) volume :=
    torus_integrable_of_cont <| (continuous_const (y := pressure γ r₀)).mul
      (hφ.continuousOn_torusDiv.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨htIcc, mem_univ x⟩)
  have h12 : Integrable (fun x ↦
      r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ +
        r₀ * ⟪torusConvDeriv (φ t) x (shearVel d lam r₀ ε t x),
          shearVel d lam r₀ ε t x⟫) volume := h1.add h2
  have hdiv0 : ∫ x : PeriodicTorus d, pressure γ r₀ * torusDiv (φ t) x = 0 := by
    rw [integral_const_mul, integral_torusDiv_eq_zero hφt, mul_zero]
  rw [integral_add h12 h3, integral_add h1 h2, shear_conv_inner_eq_zero hd lam r₀ ε t hφt,
    hdiv0, add_zero, add_zero]

private lemma shear_momentum_nonlocal_t {d : ℕ} [NeZero d] {T lam r₀ ε τ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ : τ ∈ Icc 0 T)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    ∫ p : PeriodicTorus d × PeriodicTorus d,
        r₀ * r₀ * ⟪shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2, φ t p.1 - φ t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2) =
      2 * (r₀ ^ 2 * alignmentEigenvalue d lam) *
        ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ t x⟫ := by
  linarith [shear_nonlocal_momentum_pairing hlam0 hlam1 r₀ ε t
    (hφ.isC1Torus ⟨ht.1.le, ht.2.le.trans hτ.2⟩)]

private lemma shear_momentum_ftc_x {d : ℕ} [NeZero d] {T lam r₀ ε τ : ℝ}
    (hτ : τ ∈ Icc 0 T) {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsC1SpaceTime T φ) (x : PeriodicTorus d) :
    r₀ * ⟪shearVel d lam r₀ ε τ x, φ τ x⟫ - r₀ * ⟪shearVel d lam r₀ ε 0 x, φ 0 x⟫ =
      ∫ t in Ioo 0 τ,
        (r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫ +
          r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫) := by
  have hIoo_open : Ioo 0 τ ⊆ Ioo 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans_le hτ.2⟩
  have hIcc_sub : Icc 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans hτ.2⟩
  have hu_c : ContinuousOn (fun s ↦ shearVel d lam r₀ ε s x) (Icc 0 τ) :=
    (continuous_uncurry_shearVel d lam r₀ ε).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ mem_univ _
  have hφ_c : ContinuousOn (fun s ↦ φ s x) (Icc 0 τ) :=
    hφ.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hIcc_sub hs, mem_univ x⟩
  have hdt_c : ContinuousOn (fun s ↦ spaceTimeDt T φ s x) (Icc 0 τ) :=
    hφ.continuousOn_spaceTimeDt.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hIcc_sub hs, mem_univ x⟩
  have hg_cont : ContinuousOn (fun s ↦ r₀ * ⟪shearVel d lam r₀ ε s x, φ s x⟫) (Icc 0 τ) :=
    continuousOn_const_mul_inner r₀ hu_c hφ_c
  have hg_deriv : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun s ↦ r₀ * ⟪shearVel d lam r₀ ε s x, φ s x⟫)
      (r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε s x, φ s x⟫ +
        r₀ * ⟪shearVel d lam r₀ ε s x, spaceTimeDt T φ s x⟫) s := fun s hs ↦ by
    have hd := (HasDerivAt.inner ℝ (hasDerivAt_shearVel d lam r₀ ε s x)
      (hφ.hasDerivAt (hIoo_open hs) x)).const_mul r₀
    rw [mul_add, add_comm] at hd; exact hd
  have hg'_cont : ContinuousOn (fun s ↦
      r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε s x, φ s x⟫ +
        r₀ * ⟪shearVel d lam r₀ ε s x, spaceTimeDt T φ s x⟫) (Icc 0 τ) :=
    (continuousOn_const_mul_inner r₀
      ((continuousOn_const (c := -(shearDecayRate d lam r₀ ε))).smul hu_c) hφ_c).add
      (continuousOn_const_mul_inner r₀ hu_c hdt_c)
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hg_cont hg_deriv
    (hg'_cont.intervalIntegrable_of_Icc hτ.1)
  rw [intervalIntegral.integral_of_le hτ.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hval
  exact hval.symm

private lemma shear_momentum_lhs_diff {d : ℕ} [NeZero d] {T lam r₀ ε τ : ℝ}
    (hτ : τ ∈ Icc 0 T) {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsC1SpaceTime T φ) :
    (∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ ε τ x, φ τ x⟫) -
        (∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ ε 0 x, φ 0 x⟫) =
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫) +
        ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ := by
  have hIoo_sub : Ioo 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hτ.2⟩
  have hIcc_sub : Icc 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1, ht.2.trans hτ.2⟩
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  have hprod1 : Integrable (uncurry fun t x ↦ r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫)
      ((volume.restrict (Ioo 0 τ)).prod volume) := by
    have hc : ContinuousOn
        (uncurry fun t x ↦ r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫)
        (Icc 0 T ×ˢ univ) :=
      continuousOn_const_mul_inner r₀ (continuous_uncurry_shearVel d lam r₀ ε).continuousOn
        hφ.continuousOn_spaceTimeDt
    have hon : IntegrableOn
        (uncurry fun t x ↦ r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫)
        (Ioo 0 τ ×ˢ univ) volume :=
      (ContinuousOn.integrableOn_compact hcomp hc).mono_set (prod_mono hIoo_sub Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at hon
  have hprod2 : Integrable
      (uncurry fun t x ↦ r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫)
      ((volume.restrict (Ioo 0 τ)).prod volume) := by
    have hc : ContinuousOn
        (uncurry fun t x ↦ r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫)
        (Icc 0 T ×ˢ univ) :=
      continuousOn_const_mul_inner r₀
        ((continuousOn_const (c := -(shearDecayRate d lam r₀ ε))).smul
          (continuous_uncurry_shearVel d lam r₀ ε).continuousOn) hφ.continuousOn
    have hon : IntegrableOn
        (uncurry fun t x ↦ r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫)
        (Ioo 0 τ ×ˢ univ) volume :=
      (ContinuousOn.integrableOn_compact hcomp hc).mono_set (prod_mono hIoo_sub Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at hon
  have hτ_int : Integrable (fun x : PeriodicTorus d ↦ r₀ * ⟪shearVel d lam r₀ ε τ x, φ τ x⟫)
      volume := torus_integrable_of_cont <| (continuous_const (y := r₀)).mul <|
    Continuous.inner (𝕜 := ℝ) (isSmoothTorus_shearVel d lam r₀ ε τ).isC2Torus.isC1Torus.continuous
      (hφ.isC1Torus hτ).continuous
  have h0_int : Integrable (fun x : PeriodicTorus d ↦ r₀ * ⟪shearVel d lam r₀ ε 0 x, φ 0 x⟫)
      volume := torus_integrable_of_cont <| (continuous_const (y := r₀)).mul <|
    Continuous.inner (𝕜 := ℝ) (isSmoothTorus_shearVel d lam r₀ ε 0).isC2Torus.isC1Torus.continuous
      (hφ.isC1Torus ⟨le_rfl, hτ.1.trans hτ.2⟩).continuous
  rw [← integral_sub hτ_int h0_int]
  simp_rw [shear_momentum_ftc_x hτ hφ]
  have hx_eq : ∀ x : PeriodicTorus d,
      (∫ t in Ioo 0 τ, (r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫ +
          r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫)) =
        (∫ t in Ioo 0 τ,
          r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫) +
          ∫ t in Ioo 0 τ, r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ := fun x ↦ by
    have hu_c : ContinuousOn (fun s ↦ shearVel d lam r₀ ε s x) (Icc 0 T) :=
      (continuous_uncurry_shearVel d lam r₀ ε).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ mem_univ _
    have hφ_c : ContinuousOn (fun s ↦ φ s x) (Icc 0 T) :=
      hφ.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, mem_univ x⟩
    have hdt_c : ContinuousOn (fun s ↦ spaceTimeDt T φ s x) (Icc 0 T) :=
      hφ.continuousOn_spaceTimeDt.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, mem_univ x⟩
    have hon1 : IntegrableOn (fun t ↦
        r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫)
        (Ioo 0 τ) volume :=
      (ContinuousOn.integrableOn_compact isCompact_Icc
        (continuousOn_const_mul_inner r₀
          ((continuousOn_const (c := -(shearDecayRate d lam r₀ ε))).smul hu_c) hφ_c)).mono_set
        (Ioo_subset_Icc_self.trans hIcc_sub)
    have hon2 : IntegrableOn (fun t ↦ r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫)
        (Ioo 0 τ) volume :=
      (ContinuousOn.integrableOn_compact isCompact_Icc
        (continuousOn_const_mul_inner r₀ hu_c hdt_c)).mono_set
        (Ioo_subset_Icc_self.trans hIcc_sub)
    exact integral_add hon1 hon2
  simp_rw [hx_eq]
  have hi2 : Integrable (fun a : PeriodicTorus d ↦ ∫ t in Ioo 0 τ,
      r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t a, φ t a⟫) volume :=
    hprod2.integral_prod_right
  have hi1 : Integrable (fun a : PeriodicTorus d ↦ ∫ t in Ioo 0 τ,
      r₀ * ⟪shearVel d lam r₀ ε t a, spaceTimeDt T φ t a⟫) volume :=
    hprod1.integral_prod_right
  have hsw1 : (∫ a : PeriodicTorus d, ∫ t in Ioo 0 τ,
      r₀ * ⟪shearVel d lam r₀ ε t a, spaceTimeDt T φ t a⟫) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ :=
    (integral_integral_swap hprod1).symm
  have hsw2 : (∫ a : PeriodicTorus d, ∫ t in Ioo 0 τ,
      r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t a, φ t a⟫) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫ :=
    (integral_integral_swap hprod2).symm
  rw [integral_add hi2 hi1, hsw1, hsw2]

/-- Weak momentum equation satisfied by `(shearDensity r₀, shearVel d lam r₀ ε)` for every $C^1$
space-time test function $\varphi$ with spatial $H^{2m}$ regularity (when $r_0 \ne 0$ or
$\varepsilon = 0$). -/
theorem shear_momentum_eq_weak {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T lam γ r₀ ε : ℝ} (_hT : 0 < T)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr₀ : r₀ ≠ 0 ∨ ε = 0) (m : ℕ)
    (φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (hφ : IsC1SpaceTime T φ)
    (hφ_h2m : ∀ t ∈ Icc 0 T, MemTorusH2m m (φ t)) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    (∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ ε τ x, φ τ x⟫) -
        (∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ ε 0 x, φ 0 x⟫) +
        ε * ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          ⟪weakIteratedLaplacian m (shearVel d lam r₀ ε t) x,
            weakIteratedLaplacian m (φ t) x⟫ =
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (r₀ * ⟪shearVel d lam r₀ ε t x, spaceTimeDt T φ t x⟫ +
          r₀ * ⟪torusConvDeriv (φ t) x (shearVel d lam r₀ ε t x),
            shearVel d lam r₀ ε t x⟫ +
          pressure γ r₀ * torusDiv (φ t) x)) -
      (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        r₀ * r₀ * ⟪shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2, φ t p.1 - φ t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2) := by
  have hnegα :
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫ =
        -(r₀ * shearDecayRate d lam r₀ ε) *
          ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ t x⟫ := by
    have hpt : ∀ t, ∫ x : PeriodicTorus d,
          r₀ * ⟪-(shearDecayRate d lam r₀ ε) • shearVel d lam r₀ ε t x, φ t x⟫ =
        -(r₀ * shearDecayRate d lam r₀ ε) *
          ∫ x : PeriodicTorus d, ⟪shearVel d lam r₀ ε t x, φ t x⟫ := fun t ↦ by
      simp_rw [real_inner_smul_left, ← integral_const_mul]
      congr 1; funext x; ring
    simp_rw [hpt, integral_const_mul]
  rw [shear_momentum_lhs_diff hτ hφ, hnegα,
    setIntegral_congr_fun measurableSet_Ioo
      (fun t ht ↦ shear_momentum_lap_inner_t hτ m hφ_h2m ht),
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ shear_momentum_rhs_t hd hτ hφ ht),
    setIntegral_congr_fun measurableSet_Ioo
      (fun t ht ↦ shear_momentum_nonlocal_t hlam0 hlam1 hτ hφ ht),
    integral_const_mul]
  rcases hr₀ with hr₀_ne | rfl
  · have hα_mul : r₀ * shearDecayRate d lam r₀ ε = r₀ ^ 2 * alignmentEigenvalue d lam + ε := by
      rw [shearDecayRate_def]; field_simp [hr₀_ne]
    rw [hα_mul]; ring
  · by_cases hr₀0 : r₀ = 0
    · subst hr₀0; simp
    · have hα_mul : r₀ * shearDecayRate d lam r₀ 0 = r₀ ^ 2 * alignmentEigenvalue d lam := by
        rw [shearDecayRate_def]; field_simp [hr₀0]; ring
      rw [hα_mul]; ring

/-- Inviscid ($\varepsilon = 0$) weak momentum equation for
`(shearDensity r₀, shearVel d lam r₀ 0)` requiring only $C^1$ space-time regularity on $\varphi$.
-/
theorem shear_momentum_eq_of_eps_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T lam γ r₀ : ℝ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (hφ : IsC1SpaceTime T φ)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    (∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ 0 τ x, φ τ x⟫) -
        (∫ x : PeriodicTorus d, r₀ * ⟪shearVel d lam r₀ 0 0 x, φ 0 x⟫) =
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (r₀ * ⟪shearVel d lam r₀ 0 t x, spaceTimeDt T φ t x⟫ +
          r₀ * ⟪torusConvDeriv (φ t) x (shearVel d lam r₀ 0 t x),
            shearVel d lam r₀ 0 t x⟫ +
          pressure γ r₀ * torusDiv (φ t) x)) -
      (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        r₀ * r₀ * ⟪shearVel d lam r₀ 0 t p.1 - shearVel d lam r₀ 0 t p.2, φ t p.1 - φ t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2) := by
  have hφ_h2m : ∀ t ∈ Icc 0 T, MemTorusH2m 0 (φ t) := fun t ht ↦ by
    have hc : Continuous (φ t) := (hφ.isC1Torus ht).continuous
    obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
    have hmem : MemLp (φ t) 2 volume :=
      MemLp.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun x ↦ hC ⟨x, rfl⟩)
    exact memTorusH2m_iff.mpr ⟨φ t, hasWeakIteratedLaplacian_iff.mpr
      ⟨hmem, hmem, fun ψ _ ↦ by simp [iteratedTorusLaplacian_zero]⟩⟩
  simpa only [zero_mul, add_zero] using
    shear_momentum_eq_weak hd (γ := γ) (ε := 0) hT hlam0 hlam1 (Or.inr rfl) 0 φ hφ hφ_h2m hτ

/-- Exact energy balance satisfied with equality by `(shearDensity r₀, shearVel d lam r₀ ε)` for
every $\tau \ge 0$, $\varepsilon \ge 0$, and $m \in \mathbb{N}$. -/
theorem shear_energy_eq {d : ℕ} [NeZero d] {lam γ r₀ ε τ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr₀ : 0 < r₀) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (m : ℕ) :
    (∫ x : PeriodicTorus d,
        ((1 / 2 : ℝ) * shearDensity r₀ τ x * ‖shearVel d lam r₀ ε τ x‖ ^ 2 +
          pressurePotential γ (shearDensity r₀ τ x))) +
      ε * (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        ‖weakIteratedLaplacian m (shearVel d lam r₀ ε t) x‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        shearDensity r₀ t p.1 * shearDensity r₀ t p.2 *
          ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2)) =
    ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * shearDensity r₀ 0 x * ‖shearVel d lam r₀ ε 0 x‖ ^ 2 +
        pressurePotential γ (shearDensity r₀ 0 x)) := by
  set α := shearDecayRate d lam r₀ ε
  set b := 2 * α
  have hα : 0 < α := shearDecayRate_pos hlam0 hlam1 hr₀ hε
  have hb : 0 < b := by positivity
  set I₀ : ℝ := ∫ x : PeriodicTorus d, ‖shearVel d lam r₀ ε 0 x‖ ^ 2
  have hu_norm_sq : ∀ t x,
      ‖shearVel d lam r₀ ε t x‖ ^ 2 = Real.exp (-b * t) * ‖shearVel d lam r₀ ε 0 x‖ ^ 2 :=
    fun t x ↦ by
      rw [shearVel_eq_smul_zero d lam r₀ ε t x, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (-α * t) = -b * t by simp [b]; ring]
  have hL2_t : ∀ t : ℝ, ∫ x : PeriodicTorus d, ‖shearVel d lam r₀ ε t x‖ ^ 2 =
      Real.exp (-b * t) * I₀ := fun t ↦ by
    simp_rw [hu_norm_sq t, integral_const_mul]; rfl
  have hlap_t : ∀ t : ℝ,
      ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m (shearVel d lam r₀ ε t) x‖ ^ 2 =
        Real.exp (-b * t) * I₀ := fun t ↦ by
    have hcongr : ∫ x : PeriodicTorus d,
          ‖weakIteratedLaplacian m (shearVel d lam r₀ ε t) x‖ ^ 2 =
        ∫ x : PeriodicTorus d, ‖(-1 : ℝ) ^ m • shearVel d lam r₀ ε t x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(isSmoothTorus_shearVel d lam r₀ ε t).weakIteratedLaplacian_ae_eq m]
        with x hx
      rw [hx, iteratedTorusLaplacian_shearVel]
    rw [hcongr]
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      hL2_t t]
  have hnl_t : ∀ t : ℝ,
      ∫ p : PeriodicTorus d × PeriodicTorus d,
          r₀ * r₀ * ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2) =
        2 * (r₀ ^ 2 * alignmentEigenvalue d lam) * (Real.exp (-b * t) * I₀) := fun t ↦ by
    have h := shear_nonlocal_diss_eq (d := d) hlam0 hlam1 r₀ ε t
    rw [hL2_t t] at h
    linarith
  have hI₀_int := torus_integrable_of_cont
    ((isSmoothTorus_shearVel d lam r₀ ε 0).isC2Torus.isC1Torus.continuous.norm.pow 2)
  have he_int : ∀ t : ℝ,
      ∫ x : PeriodicTorus d, ((1 / 2 : ℝ) * r₀ * ‖shearVel d lam r₀ ε t x‖ ^ 2 +
          pressurePotential γ r₀) =
        (1 / 2 : ℝ) * r₀ * (Real.exp (-b * t) * I₀) +
          (2 * Real.pi) ^ d * pressurePotential γ r₀ := fun t ↦ by
    have heq : (fun x : PeriodicTorus d ↦
          (1 / 2 : ℝ) * r₀ * ‖shearVel d lam r₀ ε t x‖ ^ 2) =
        fun x ↦ ((1 / 2 : ℝ) * r₀ * Real.exp (-b * t)) * ‖shearVel d lam r₀ ε 0 x‖ ^ 2 := by
      funext x; rw [hu_norm_sq t x]; ring
    have hi1 : Integrable (fun x : PeriodicTorus d ↦
        (1 / 2 : ℝ) * r₀ * ‖shearVel d lam r₀ ε t x‖ ^ 2) volume := by
      rw [heq]; exact hI₀_int.const_mul _
    rw [integral_add hi1 (integrable_const _), heq, integral_const_mul,
      integral_const, volume_real_periodicTorus_univ, smul_eq_mul]
    dsimp [I₀]; ring
  simp only [shearDensity_def]
  rw [he_int τ, he_int 0, setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ hlap_t t),
    setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ hnl_t t)]
  have hexp_mul1 : ∀ c : ℝ,
      ∫ t in Ioo 0 τ, Real.exp (-b * t) * c = ((1 - Real.exp (-b * τ)) / b) * c := fun c ↦ by
    rw [integral_mul_const, integral_Ioo_exp_neg_mul hb hτ]
  have hexp_mul2 : ∀ c : ℝ,
      ∫ t in Ioo 0 τ, c * (Real.exp (-b * t) * I₀) =
        c * (((1 - Real.exp (-b * τ)) / b) * I₀) := fun c ↦ by
    simp_rw [← mul_assoc _ (Real.exp (-b * _)) I₀, integral_mul_const, integral_const_mul,
      integral_Ioo_exp_neg_mul hb hτ]; ring
  rw [hexp_mul1, hexp_mul2]
  simp only [mul_zero, Real.exp_zero, one_mul]
  have hα_mul : r₀ * α = r₀ ^ 2 * alignmentEigenvalue d lam + ε := by
    dsimp [α]; rw [shearDecayRate_def]; field_simp [hr₀.ne']
  have hb_ne : b ≠ 0 := hb.ne'
  have hcomb : ε * (((1 - Real.exp (-b * τ)) / b) * I₀) +
      (1 / 2 : ℝ) * (2 * (r₀ ^ 2 * alignmentEigenvalue d lam) *
        (((1 - Real.exp (-b * τ)) / b) * I₀)) =
      (r₀ * α) * (((1 - Real.exp (-b * τ)) / b) * I₀) := by
    rw [hα_mul]; ring
  calc ((1 / 2 : ℝ) * r₀ * (Real.exp (-b * τ) * I₀) +
        (2 * Real.pi) ^ d * pressurePotential γ r₀) +
      ε * (((1 - Real.exp (-b * τ)) / b) * I₀) +
      (1 / 2 : ℝ) * (2 * (r₀ ^ 2 * alignmentEigenvalue d lam) *
        (((1 - Real.exp (-b * τ)) / b) * I₀))
      = (1 / 2 : ℝ) * r₀ * (Real.exp (-b * τ) * I₀) +
          (2 * Real.pi) ^ d * pressurePotential γ r₀ +
          (r₀ * α) * (((1 - Real.exp (-b * τ)) / b) * I₀) := by rw [add_assoc, hcomb]
    _ = (1 / 2 : ℝ) * r₀ * I₀ + (2 * Real.pi) ^ d * pressurePotential γ r₀ := by
          dsimp [b]; field_simp [hb_ne]; ring

/-- Strict positivity of the integrated nonlocal alignment dissipation on `shearVel` for any
$\tau > 0$ and $\varepsilon \ge 0$. -/
theorem shear_nonlocal_diss_pos {d : ℕ} [NeZero d] {lam r₀ ε τ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hr₀ : 0 < r₀) (hε : 0 ≤ ε) (hτ : 0 < τ) :
    0 < (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
      shearDensity r₀ t p.1 * shearDensity r₀ t p.2 *
        ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
        periodicFracKernel lam (p.1 - p.2) := by
  set α := shearDecayRate d lam r₀ ε
  set b := 2 * α
  have hα : 0 < α := shearDecayRate_pos hlam0 hlam1 hr₀ hε
  have hb : 0 < b := by positivity
  set I₀ : ℝ := ∫ x : PeriodicTorus d, ‖shearVel d lam r₀ ε 0 x‖ ^ 2
  have hI₀ : 0 < I₀ := integral_norm_sq_shearVel_pos d lam r₀ ε 0
  have hev_eq : ∀ t, ∫ p : PeriodicTorus d × PeriodicTorus d,
      shearDensity r₀ t p.1 * shearDensity r₀ t p.2 *
        ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
        periodicFracKernel lam (p.1 - p.2) =
      2 * (r₀ ^ 2 * alignmentEigenvalue d lam) * (Real.exp (-b * t) * I₀) := fun t ↦ by
    have hL2 : ∫ x : PeriodicTorus d, ‖shearVel d lam r₀ ε t x‖ ^ 2 = Real.exp (-b * t) * I₀ := by
      have hpt : ∀ x, ‖shearVel d lam r₀ ε t x‖ ^ 2 =
          Real.exp (-b * t) * ‖shearVel d lam r₀ ε 0 x‖ ^ 2 := fun x ↦ by
        rw [shearVel_eq_smul_zero d lam r₀ ε t x, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-α * t) = -b * t by simp [b]; ring]
      simp_rw [hpt, integral_const_mul]; rfl
    simp only [shearDensity_def]
    have h := shear_nonlocal_diss_eq (d := d) hlam0 hlam1 r₀ ε t
    rw [hL2] at h
    linarith
  simp_rw [hev_eq, ← mul_assoc _ (Real.exp (-b * _)) I₀, integral_mul_const, integral_const_mul,
    integral_Ioo_exp_neg_mul hb hτ.le]
  have hexp_lt : Real.exp (-b * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hfac : 0 < (1 - Real.exp (-b * τ)) / b := div_pos (sub_pos.mpr hexp_lt) hb
  have hc_pos := alignmentEigenvalue_pos (d := d) hlam0 hlam1
  calc 0 < (r₀ ^ 2 * alignmentEigenvalue d lam) * (((1 - Real.exp (-b * τ)) / b) * I₀) :=
        mul_pos (mul_pos (sq_pos_of_pos hr₀) hc_pos) (mul_pos hfac hI₀)
    _ = (1 / 2 : ℝ) * (2 * (r₀ ^ 2 * alignmentEigenvalue d lam) *
          ((1 - Real.exp (-b * τ)) / b) * I₀) := by ring

private lemma continuous_weakIteratedLaplacian_shearVel {d : ℕ} [NeZero d] (m : ℕ)
    (lam r₀ ε : ℝ) :
    Continuous (uncurry fun t x ↦ weakIteratedLaplacian m (shearVel d lam r₀ ε t) x) := by
  have heq : (uncurry fun t x ↦ weakIteratedLaplacian m (shearVel d lam r₀ ε t) x) =
      fun q : ℝ × PeriodicTorus d ↦ ((-1 : ℝ) ^ m) • shearVel d lam r₀ ε q.1 q.2 := by
    funext ⟨t, x⟩
    simp only [uncurry_apply_pair]
    rw [(isSmoothTorus_shearVel d lam r₀ ε t).weakIteratedLaplacian_eq m,
      iteratedTorusLaplacian_shearVel]
  rw [heq]
  exact (continuous_const (y := ((-1 : ℝ) ^ m))).smul (continuous_uncurry_shearVel d lam r₀ ε)

/-- **Viscous dissipative weak solution witness (Definition 2.1)**: for $d \ge 2$, $T > 0$,
$\lambda \in (0, 1)$, $\gamma \ge 2$, $\varepsilon \ge 0$, $r_0 > 0$, and $m \in \mathbb{N}$,
`(shearDensity r₀, shearVel d lam r₀ ε)` is a viscous dissipative weak solution of `\eqref{NS1}`
(`IsViscousDissipativeWeakSol`). -/
theorem shear_isViscousDissipativeWeakSol {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T lam γ ε r₀ : ℝ} (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (_hγ : 2 ≤ γ)
    (hε : 0 ≤ ε) (hr₀ : 0 < r₀) (m : ℕ) :
    IsViscousDissipativeWeakSol T lam γ ε m (shearDensity r₀ 0) (shearVel d lam r₀ ε 0)
      (shearDensity r₀) (shearVel d lam r₀ ε) where
  ρ_meas := aestronglyMeasurable_const
  u_meas := (continuous_uncurry_shearVel d lam r₀ ε).aestronglyMeasurable
  ρ_nonneg _ _ _ := hr₀.le
  ρ₀ε_nonneg _ := hr₀.le
  init_energy_integrable := by
    simp only [shearDensity_def]
    exact torus_integrable_of_cont <|
      ((continuous_const (y := (1 / 2 : ℝ) * r₀)).mul
        ((isSmoothTorus_shearVel d lam r₀ ε 0).isC2Torus.isC1Torus.continuous.norm.pow 2)).add
        (continuous_const (y := pressurePotential γ r₀))
  ρ_bdd := ⟨|r₀| ^ γ * (2 * Real.pi) ^ d, by positivity, fun _ _ ↦
    ⟨by simp only [shearDensity_def]; exact integrable_const _, by
      simp [shearDensity_def, integral_const, volume_real_periodicTorus_univ, smul_eq_mul,
        mul_comm]⟩⟩
  u_h2m := Eventually.of_forall fun t ↦ (isSmoothTorus_shearVel d lam r₀ ε t).memTorusH2m m
  lap_meas := (continuous_weakIteratedLaplacian_shearVel m lam r₀ ε).aestronglyMeasurable
  lap_L2 := by
    have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
      isCompact_Icc.prod isCompact_univ
    exact (ContinuousOn.integrableOn_compact hcomp
      ((continuous_weakIteratedLaplacian_shearVel m lam r₀ ε).norm.pow 2).continuousOn).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  nonlocal_diss_integrable := by
    have hkern := integrable_prod_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
    have hdom : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        (r₀ * r₀ * 4) * (‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2))) (volume.restrict (Ioo 0 T ×ˢ univ)) := by
      have h1 : Integrable (fun _ : ℝ ↦ r₀ * r₀ * 4) (volume.restrict (Ioo 0 T)) :=
        integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne
      have hprod := h1.mul_prod hkern
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hmeas : AEStronglyMeasurable
        (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
          shearDensity r₀ t p.1 * shearDensity r₀ t p.2 *
            ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2)) (volume.restrict (Ioo 0 T ×ˢ univ)) := by
      have hc1 : Continuous (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          shearVel d lam r₀ ε q.1 q.2.1) :=
        (continuous_uncurry_shearVel d lam r₀ ε).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hc2 : Continuous (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          shearVel d lam r₀ ε q.1 q.2.2) :=
        (continuous_uncurry_shearVel d lam r₀ ε).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have hm : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          periodicFracKernel lam (q.2.1 - q.2.2)) :=
        (measurable_periodicFracKernel lam).comp
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
      exact (((continuous_const (y := r₀ * r₀)).mul
        ((hc1.sub hc2).norm.pow 2)).aestronglyMeasurable).mul hm.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with ⟨t, p⟩ htp
    simp only [uncurry_apply_pair, shearDensity_def]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
      (periodicFracKernel_nonneg lam _))]
    have hlip : ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ≤
        2 * ‖torusCenteredRep (p.1 - p.2)‖ :=
      (norm_sub_le_of_isC1Torus (isSmoothTorus_shearVel d lam r₀ ε t).isC2Torus.isC1Torus p.1 p.2)
        |>.trans (mul_le_mul_of_nonneg_right
          (torusC1Norm_shearVel_le hlam0 hlam1 hr₀ hε htp.1.1.le) (norm_nonneg _))
    have hsq : ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 ≤
        4 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by
      calc ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2
          ≤ (2 * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = 4 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by ring
    calc r₀ * r₀ * ‖shearVel d lam r₀ ε t p.1 - shearVel d lam r₀ ε t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2)
        ≤ r₀ * r₀ * (4 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (mul_self_nonneg _))
            (periodicFracKernel_nonneg lam _)
      _ = (r₀ * r₀ * 4) *
            (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by ring
  energy_integrable := Eventually.of_forall fun τ ↦ torus_integrable_of_cont <|
    ((continuous_const (y := (1 / 2 : ℝ) * r₀)).mul
      ((isSmoothTorus_shearVel d lam r₀ ε τ).isC2Torus.isC1Torus.continuous.norm.pow 2)).add
      (continuous_const (y := pressurePotential γ r₀))
  continuity_eq ψ hψ τ hτ := shear_continuity_eq hd lam r₀ ε ψ hψ hτ
  momentum_eq φ hφ τ hτ :=
    shear_momentum_eq_weak hd hT hlam0 hlam1 (Or.inl hr₀.ne') m φ
      (isC1TimeH2mSpace_iff.mp hφ).1 (isC1TimeH2mSpace_iff.mp hφ).2.1 hτ
  energy_ineq := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact (shear_energy_eq hlam0 hlam1 hr₀ hε hτ.1.le m).le

end Papers.arxiv_2412_09590
