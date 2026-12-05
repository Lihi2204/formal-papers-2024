/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Fourier.WienerMultiplier
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted Periodic Wiener Spaces and Banach Algebra Structure

This module defines the weighted $2\pi$-periodic Wiener spaces `PeriodicWiener m`
(`m = 0, 1, 2` corresponding to $X, Y, Z$ in `arXiv:2401.14108`), establishes their real Banach
space structures, isometric Fourier coefficient representations, continuous inclusions
$Z \hookrightarrow Y \hookrightarrow X$, shift isometries $U(\cdot + a)$, weighted multiplication,
and the commutative Banach algebra structure on `PeriodicWiener 0` (Lemma 1).

## Main declarations

* `wienerWeight`: frequency weight $1$ at $k = 0$ and $|k|^m$ for $k \ne 0$.
* `PeriodicWiener`: Banach space of $2\pi$-periodic continuous real functions with
  $\sum_{k \in \mathbb{Z}} \omega_m(k) |c_k| < \infty$.
* `PeriodicWiener.coeff`, `PeriodicWiener.ofRealCoeff`,
  `PeriodicWiener.cosMode`, `PeriodicWiener.sinMode`,
  `PeriodicWiener.constMode`: Fourier coefficient extraction and real constructors.
* `PeriodicWiener.inclCLM`, `PeriodicWiener.shiftCLM`,
  `PeriodicWiener.mulBilin`: bounded inclusions, shift isometries, and continuous
  bilinear multiplication in each `PeriodicWiener m`.
* `PeriodicWiener.lemma_one`: Banach algebra norm bound
  `‖U₁ * U₂‖ ≤ ‖U₁‖ * ‖U₂‖` on `PeriodicWiener 0`.

## Source correspondence

* `P3.tex`:
  * Spaces $X, Y, Z$ and embeddings: `PeriodicWiener`,
    `PeriodicWiener.inclCLM`, `PeriodicWiener.norm_inclCLM_le`.
  * Lemma 1: `PeriodicWiener.lemma_one`,
    `PeriodicWiener.instNormedCommRingZero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2401_14108

/-! ### Frequency weights -/

/-- Frequency weight $\omega_m(k)$ equal to $1$ at $k = 0$ and $|k|^m$ for $k \ne 0$. -/
def wienerWeight (m : ℕ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else (k.natAbs : ℝ) ^ m

/-- Definitional equation for `wienerWeight`. -/
theorem wienerWeight_def (m : ℕ) (k : ℤ) :
    wienerWeight m k = if k = 0 then 1 else (k.natAbs : ℝ) ^ m := (rfl)

/-- For weight order `0`, every frequency has weight `1`. -/
@[simp, grind =] theorem wienerWeight_zero_order (k : ℤ) : wienerWeight 0 k = 1 := by
  simp [wienerWeight]

/-- At the zero mode `k = 0`, `wienerWeight m 0 = 1`. -/
@[simp, grind =] theorem wienerWeight_zero_mode (m : ℕ) : wienerWeight m 0 = 1 := by
  simp [wienerWeight]

/-- At nonzero frequencies `k ≠ 0`, `wienerWeight m k = (k.natAbs : ℝ) ^ m`. -/
theorem wienerWeight_of_ne_zero (m : ℕ) {k : ℤ} (hk : k ≠ 0) :
    wienerWeight m k = (k.natAbs : ℝ) ^ m := by
  simp [wienerWeight, hk]

/-- The weight `wienerWeight m` is even in frequency: `wienerWeight m (-k) = wienerWeight m k`. -/
@[simp, grind =] theorem wienerWeight_neg (m : ℕ) (k : ℤ) :
    wienerWeight m (-k) = wienerWeight m k := by
  simp [wienerWeight]

/-- Every frequency weight satisfies `1 ≤ wienerWeight m k`. -/
theorem one_le_wienerWeight (m : ℕ) (k : ℤ) : 1 ≤ wienerWeight m k := by
  rw [wienerWeight_def]
  split_ifs with hk
  · exact le_rfl
  · have hpos : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    exact one_le_pow₀ hpos

/-- Every frequency weight is strictly positive. -/
theorem wienerWeight_pos (m : ℕ) (k : ℤ) : 0 < wienerWeight m k :=
  zero_lt_one.trans_le (one_le_wienerWeight m k)

/-- Every frequency weight is nonnegative. -/
theorem wienerWeight_nonneg (m : ℕ) (k : ℤ) : 0 ≤ wienerWeight m k :=
  (wienerWeight_pos m k).le

/-- Monotonicity of `wienerWeight` in the regularity order `m ≤ n`. -/
theorem wienerWeight_mono {m n : ℕ} (h : m ≤ n) (k : ℤ) :
    wienerWeight m k ≤ wienerWeight n k := by
  rw [wienerWeight_def, wienerWeight_def]
  split_ifs with hk
  · exact le_rfl
  · have hpos : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    exact pow_le_pow_right₀ hpos h

/-- Exponential bound on `wienerWeight` under frequency addition:
$\omega_m(k + l) \le 2^m \omega_m(k) \omega_m(l)$. -/
theorem wienerWeight_add_le (m : ℕ) (k l : ℤ) :
    wienerWeight m (k + l) ≤ 2 ^ m * wienerWeight m k * wienerWeight m l := by
  have hk1 : 1 ≤ wienerWeight m k := one_le_wienerWeight m k
  have hl1 : 1 ≤ wienerWeight m l := one_le_wienerWeight m l
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  by_cases hkl : k + l = 0
  · rw [hkl, wienerWeight_zero_mode]
    calc
      (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 ^ m * wienerWeight m k * wienerWeight m l := by gcongr
  · rw [wienerWeight_of_ne_zero m hkl]
    have hcast : ((k + l).natAbs : ℝ) ≤ (k.natAbs : ℝ) + (l.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_add_le k l
    have ha : (k.natAbs : ℝ) ^ m ≤ wienerWeight m k := by
      by_cases hk : k = 0
      · subst hk; cases m <;> simp [wienerWeight]
      · rw [wienerWeight_of_ne_zero m hk]
    have hb : (l.natAbs : ℝ) ^ m ≤ wienerWeight m l := by
      by_cases hl : l = 0
      · subst hl; cases m <;> simp [wienerWeight]
      · rw [wienerWeight_of_ne_zero m hl]
    have hmax : ((k.natAbs : ℝ) + (l.natAbs : ℝ)) ^ m ≤
        (2 * max (k.natAbs : ℝ) (l.natAbs : ℝ)) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      linarith [le_max_left (k.natAbs : ℝ) (l.natAbs : ℝ),
        le_max_right (k.natAbs : ℝ) (l.natAbs : ℝ)]
    have hpow_max : (max (k.natAbs : ℝ) (l.natAbs : ℝ)) ^ m ≤
        wienerWeight m k * wienerWeight m l := by
      rcases le_total (k.natAbs : ℝ) (l.natAbs : ℝ) with h | h
      · rw [max_eq_right h]
        exact hb.trans (le_mul_of_one_le_left (wienerWeight_nonneg m l) hk1)
      · rw [max_eq_left h]
        exact ha.trans (le_mul_of_one_le_right (wienerWeight_nonneg m k) hl1)
    calc
      ((k + l).natAbs : ℝ) ^ m ≤ ((k.natAbs : ℝ) + (l.natAbs : ℝ)) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcast m
      _ ≤ (2 * max (k.natAbs : ℝ) (l.natAbs : ℝ)) ^ m := hmax
      _ = 2 ^ m * (max (k.natAbs : ℝ) (l.natAbs : ℝ)) ^ m := by rw [mul_pow]
      _ ≤ 2 ^ m * (wienerWeight m k * wienerWeight m l) :=
        mul_le_mul_of_nonneg_left hpow_max (by positivity)
      _ = 2 ^ m * wienerWeight m k * wienerWeight m l := by ring

/-! ### Real periodic Fourier-coefficient helpers -/

/-- The `k`-th complex Fourier coefficient on `AddCircle (2 * π)` of a `2π`-periodic real
function `f`. -/
def periodicRealCoeff {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) : ℂ :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (hper.lift x : ℂ)) k

/-- Definitional equation for `periodicRealCoeff`. -/
theorem periodicRealCoeff_def {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    periodicRealCoeff hper k =
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (hper.lift x : ℂ)) k := (rfl)

private theorem periodic_ofReal {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (fun z : ℝ ↦ (f z : ℂ)) (2 * Real.pi) := fun z ↦ by
  dsimp only; rw [hf z]

private theorem periodic_zero : Function.Periodic (0 : ℝ → ℝ) (2 * Real.pi) := fun _ ↦ rfl

private theorem periodic_add {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (f + g) (2 * Real.pi) := fun z ↦ by
  simp only [Pi.add_apply]; rw [hf z, hg z]

private theorem periodic_neg {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (-f) (2 * Real.pi) := fun z ↦ by
  simp only [Pi.neg_apply]; rw [hf z]

private theorem periodic_sub {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (f - g) (2 * Real.pi) := fun z ↦ by
  simp only [Pi.sub_apply]; rw [hf z, hg z]

private theorem periodic_const_mul (r : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (fun z ↦ r * f z) (2 * Real.pi) := fun z ↦ by
  dsimp only; rw [hf z]

private theorem periodic_mul {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (fun z ↦ f z * g z) (2 * Real.pi) := fun z ↦ by
  dsimp only; rw [hf z, hg z]

private def circleRealLift {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) : C(AddCircle (2 * Real.pi), ℂ) :=
  AddCircle.periodicToContinuousMap (periodic_ofReal hper) (Complex.continuous_ofReal.comp hcont)

private theorem coe_circleRealLift {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) :
    (⇑(circleRealLift hper hcont) : AddCircle (2 * Real.pi) → ℂ) =
      fun x : AddCircle (2 * Real.pi) ↦ (hper.lift x : ℂ) := by
  funext x
  exact QuotientAddGroup.induction_on x fun t ↦ by
    unfold circleRealLift
    rw [AddCircle.periodicToContinuousMap_coe, Function.Periodic.lift_coe]

private theorem periodicRealCoeff_eq_circleRealLift {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (k : ℤ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    fourierCoeff (circleRealLift hper hcont : AddCircle (2 * Real.pi) → ℂ) k =
      periodicRealCoeff hper k := by
  rw [periodicRealCoeff_def, coe_circleRealLift]

private theorem periodicRealCoeff_neg_mode {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    periodicRealCoeff hper (-k) = star (periodicRealCoeff hper k) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [periodicRealCoeff_def, periodicRealCoeff_def, fourierCoeff, fourierCoeff,
    RCLike.star_def, ← integral_conj]
  congr 1; funext x
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [fourier_neg (n := -k)]

private theorem fourier_two_pi_coe (k : ℤ) (z : ℝ) :
    fourier (T := 2 * Real.pi) k (z : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * Complex.I * z) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-! ### Weighted periodic Wiener spaces `PeriodicWiener m` -/

/-- The real Banach space of $2\pi$-periodic continuous functions $U : \mathbb{R} \to \mathbb{R}$
whose Fourier series $U(z) = \sum_{k \in \mathbb{Z}} c_k e^{k i z}$ has finite weighted
$\ell^1$ norm $\sum_{k \in \mathbb{Z}} \omega_m(k) |c_k|$ (with orders $m = 0, 1, 2$ giving the
weighted periodic Wiener spaces of continuous, $C^1$, and $C^2$ profiles). -/
@[ext]
structure PeriodicWiener (m : ℕ) where
  /-- Underlying $2\pi$-periodic real function. -/
  toFun : ℝ → ℝ
  /-- $2\pi$-periodicity witness. -/
  periodic' : Function.Periodic toFun (2 * Real.pi)
  /-- Continuity witness. -/
  continuous' : Continuous toFun
  /-- Weighted $\ell^1$ summability of Fourier coefficients. -/
  summable_weight' : Summable fun k : ℤ ↦ wienerWeight m k * ‖periodicRealCoeff periodic' k‖

namespace PeriodicWiener

section Core
variable {m : ℕ}

/-- Coercion of `PeriodicWiener m` to its underlying real-valued function `ℝ → ℝ`. -/
instance instCoeFun : CoeFun (PeriodicWiener m) (fun _ ↦ ℝ → ℝ) where
  coe := PeriodicWiener.toFun

/-- Pointwise extensionality for `PeriodicWiener m`. -/
theorem ext_apply {U V : PeriodicWiener m} (h : ∀ z : ℝ, U z = V z) : U = V :=
  PeriodicWiener.ext (funext h)

/-- `U.toFun` is `2π`-periodic. -/
theorem periodic (U : PeriodicWiener m) : Function.Periodic U (2 * Real.pi) :=
  U.periodic'

/-- `U.toFun` is continuous. -/
theorem continuous (U : PeriodicWiener m) : Continuous U :=
  U.continuous'

/-- The `k`-th complex Fourier coefficient of `U : PeriodicWiener m`. -/
def coeff (U : PeriodicWiener m) (k : ℤ) : ℂ :=
  periodicRealCoeff U.periodic' k

/-- Definitional equation for `PeriodicWiener.coeff`. -/
theorem coeff_def (U : PeriodicWiener m) (k : ℤ) :
    coeff U k = periodicRealCoeff U.periodic' k := (rfl)

/-- Every `U : PeriodicWiener m` has weighted summable Fourier coefficients. -/
theorem summable_weight_norm_coeff (U : PeriodicWiener m) :
    Summable fun k : ℤ ↦ wienerWeight m k * ‖coeff U k‖ :=
  U.summable_weight'

/-- Every `U : PeriodicWiener m` has absolutely summable Fourier coefficients. -/
theorem summable_norm_coeff (U : PeriodicWiener m) :
    Summable fun k : ℤ ↦ ‖coeff U k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      simpa using mul_le_mul_of_nonneg_right (one_le_wienerWeight m k) (norm_nonneg (coeff U k)))
    U.summable_weight_norm_coeff

/-- Hermitian symmetry of the Fourier coefficients of a real function:
`coeff U (-k) = star (coeff U k)`. -/
@[simp] theorem coeff_neg_mode (U : PeriodicWiener m) (k : ℤ) :
    coeff U (-k) = star (coeff U k) :=
  periodicRealCoeff_neg_mode U.periodic' k

/-- The continuous lift of `U : PeriodicWiener m` to `C(AddCircle (2 * π), ℂ)`. -/
def toCircleMap (U : PeriodicWiener m) : C(AddCircle (2 * Real.pi), ℂ) :=
  circleRealLift U.periodic' U.continuous'

@[simp, grind =] theorem toCircleMap_coe (U : PeriodicWiener m) (z : ℝ) :
    U.toCircleMap (z : AddCircle (2 * Real.pi)) = (U z : ℂ) := by
  unfold toCircleMap circleRealLift
  exact AddCircle.periodicToContinuousMap_coe _ _ z

private theorem fourierCoeff_toCircleMap (U : PeriodicWiener m) (k : ℤ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    fourierCoeff (U.toCircleMap : AddCircle (2 * Real.pi) → ℂ) k = coeff U k :=
  periodicRealCoeff_eq_circleRealLift U.periodic' U.continuous' k

/-- The $\ell^1(\mathbb{Z})$ algebra element corresponding to `U : PeriodicWiener m`. -/
def toAddLpOne (U : PeriodicWiener m) : DiscreteConvolution.AddLpOneAlgebra ℤ :=
  DiscreteConvolution.AddLpOneAlgebra.toConv
    ⟨coeff U, memℓp_gen <| by simpa using U.summable_norm_coeff⟩

@[simp, grind =] theorem ofConv_toAddLpOne (U : PeriodicWiener m) (k : ℤ) :
    U.toAddLpOne.ofConv k = coeff U k := (rfl)

/-- Fourier series reconstruction:
`AddCircle.fourierSynthesis (2 * π) U.toAddLpOne = U.toCircleMap`. -/
theorem fourierSynthesis_toAddLpOne (U : PeriodicWiener m) :
    AddCircle.fourierSynthesis (2 * Real.pi) U.toAddLpOne = U.toCircleMap := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← sub_eq_zero]
  refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun k ↦ ?_
  have h1 : Integrable (AddCircle.fourierSynthesis (2 * Real.pi) U.toAddLpOne)
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (AddCircle.fourierSynthesis (2 * Real.pi) U.toAddLpOne).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable U.toCircleMap (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    U.toCircleMap.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub :
      (⇑(AddCircle.fourierSynthesis (2 * Real.pi) U.toAddLpOne - U.toCircleMap) :
        AddCircle (2 * Real.pi) → ℂ) =
      ⇑(AddCircle.fourierSynthesis (2 * Real.pi) U.toAddLpOne) + -⇑U.toCircleMap := by
    ext x; exact sub_eq_add_neg _ _
  rw [hsub, congrFun (fourierCoeff.add h1 h2.neg) k, Pi.add_apply,
    AddCircle.fourierCoeff_fourierSynthesis, ofConv_toAddLpOne]
  have hneg : fourierCoeff (-⇑U.toCircleMap) k = -fourierCoeff (⇑U.toCircleMap) k := by
    simpa using fourierCoeff.const_smul (⇑U.toCircleMap) (-1 : ℂ) k
  rw [hneg, fourierCoeff_toCircleMap, add_neg_cancel]

/-- Pointwise Fourier series representation `(U z : ℂ) = ∑' k : ℤ, coeff U k * exp (k * i * z)`. -/
theorem hasSum_fourier (U : PeriodicWiener m) (z : ℝ) :
    HasSum (fun k : ℤ ↦ coeff U k * Complex.exp ((k : ℂ) * Complex.I * z)) (U z : ℂ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h := AddCircle.hasSum_fourierSynthesis_apply (T := 2 * Real.pi) U.toAddLpOne
    (z : AddCircle (2 * Real.pi))
  rw [fourierSynthesis_toAddLpOne, toCircleMap_coe] at h
  exact h.congr_fun fun k ↦ by rw [ofConv_toAddLpOne, fourier_two_pi_coe]

/-- Pointwise Fourier series identity `(U z : ℂ) = ∑' k : ℤ, coeff U k * exp (k * i * z)`. -/
theorem ofReal_eq_tsum (U : PeriodicWiener m) (z : ℝ) :
    (U z : ℂ) = ∑' k : ℤ, coeff U k * Complex.exp ((k : ℂ) * Complex.I * z) :=
  (U.hasSum_fourier z).tsum_eq.symm

/-- Real-valued pointwise Fourier series identity
`U z = (∑' k : ℤ, coeff U k * exp (k * i * z)).re`. -/
theorem apply_eq_re_tsum (U : PeriodicWiener m) (z : ℝ) :
    U z = (∑' k : ℤ, coeff U k * Complex.exp ((k : ℂ) * Complex.I * z)).re := by
  rw [← U.ofReal_eq_tsum z, Complex.ofReal_re]

/-- Elements of `PeriodicWiener m` are uniquely determined by their Fourier coefficients. -/
theorem ext_coeff {U V : PeriodicWiener m} (h : ∀ k : ℤ, coeff U k = coeff V k) : U = V := by
  refine ext_apply fun z ↦ Complex.ofReal_injective ?_
  rw [U.ofReal_eq_tsum z, V.ofReal_eq_tsum z]
  exact tsum_congr fun k ↦ by rw [h k]

theorem coeff_injective : Function.Injective (coeff : PeriodicWiener m → ℤ → ℂ) :=
  fun _ _ h ↦ ext_coeff (congrFun h)

end Core

/-! ### Vector space operations -/

section VectorSpace
variable {m : ℕ}

private theorem periodicRealCoeff_zero_fun (k : ℤ) :
    periodicRealCoeff periodic_zero k = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [periodicRealCoeff_def]
  have hfn : (fun x : AddCircle (2 * Real.pi) ↦ (periodic_zero.lift x : ℂ)) = 0 := by
    funext x
    exact QuotientAddGroup.induction_on x fun t ↦ by simp [Function.Periodic.lift_coe]
  rw [hfn]
  simp [fourierCoeff]

private theorem periodicRealCoeff_add_fun {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hadd : Function.Periodic (f + g) (2 * Real.pi))
    (hfc : Continuous f) (hgc : Continuous g) (k : ℤ) :
    periodicRealCoeff hadd k = periodicRealCoeff hf k + periodicRealCoeff hg k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 : Integrable (circleRealLift hf hfc : AddCircle (2 * Real.pi) → ℂ)
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (circleRealLift hf hfc).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (circleRealLift hg hgc : AddCircle (2 * Real.pi) → ℂ)
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (circleRealLift hg hgc).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn : (fun x : AddCircle (2 * Real.pi) ↦ (hadd.lift x : ℂ)) =
      ⇑(circleRealLift hf hfc) + ⇑(circleRealLift hg hgc) := by
    funext x
    exact QuotientAddGroup.induction_on x fun t ↦ by
      simp [coe_circleRealLift, Function.Periodic.lift_coe]
  rw [periodicRealCoeff_def, hfn, congrFun (fourierCoeff.add h1 h2) k, Pi.add_apply,
    periodicRealCoeff_eq_circleRealLift, periodicRealCoeff_eq_circleRealLift]

private theorem periodicRealCoeff_neg_fun {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hneg : Function.Periodic (-f) (2 * Real.pi))
    (k : ℤ) : periodicRealCoeff hneg k = -periodicRealCoeff hf k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hfn : (fun x : AddCircle (2 * Real.pi) ↦ (hneg.lift x : ℂ)) =
      (-1 : ℂ) • (fun x ↦ (hf.lift x : ℂ)) := by
    funext x
    exact QuotientAddGroup.induction_on x fun t ↦ by simp [Function.Periodic.lift_coe]
  rw [periodicRealCoeff_def, hfn, fourierCoeff.const_smul, neg_one_smul]
  rfl

private theorem periodicRealCoeff_smul_fun (r : ℝ) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi))
    (hsmul : Function.Periodic (fun z ↦ r * f z) (2 * Real.pi)) (k : ℤ) :
    periodicRealCoeff hsmul k = (r : ℂ) * periodicRealCoeff hf k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hfn : (fun x : AddCircle (2 * Real.pi) ↦ (hsmul.lift x : ℂ)) =
      (r : ℂ) • (fun x ↦ (hf.lift x : ℂ)) := by
    funext x
    exact QuotientAddGroup.induction_on x fun t ↦ by simp [Function.Periodic.lift_coe]
  rw [periodicRealCoeff_def, hfn, fourierCoeff.const_smul, smul_eq_mul]
  rfl

/-- Zero element (constant zero function) in `PeriodicWiener m`. -/
instance instZero : Zero (PeriodicWiener m) where
  zero :=
    { toFun := 0
      periodic' := by exact periodic_zero
      continuous' := continuous_zero
      summable_weight' := by simp [periodicRealCoeff_zero_fun] }

/-- Pointwise addition on `PeriodicWiener m`. -/
instance instAdd : Add (PeriodicWiener m) where
  add U V :=
    { toFun := U.toFun + V.toFun
      periodic' := by exact periodic_add U.periodic' V.periodic'
      continuous' := U.continuous'.add V.continuous'
      summable_weight' := by
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _)) (fun k ↦ ?_)
          (U.summable_weight'.add V.summable_weight')
        rw [periodicRealCoeff_add_fun U.periodic' V.periodic' _ U.continuous' V.continuous']
        calc
          wienerWeight m k * ‖periodicRealCoeff U.periodic' k + periodicRealCoeff V.periodic' k‖
              ≤ wienerWeight m k *
                  (‖periodicRealCoeff U.periodic' k‖ + ‖periodicRealCoeff V.periodic' k‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (wienerWeight_nonneg m k)
          _ = wienerWeight m k * ‖periodicRealCoeff U.periodic' k‖ +
                wienerWeight m k * ‖periodicRealCoeff V.periodic' k‖ := mul_add _ _ _ }

/-- Pointwise negation on `PeriodicWiener m`. -/
instance instNeg : Neg (PeriodicWiener m) where
  neg U :=
    { toFun := -U.toFun
      periodic' := by exact periodic_neg U.periodic'
      continuous' := U.continuous'.neg
      summable_weight' := by
        have heq (k : ℤ) :
            wienerWeight m k * ‖periodicRealCoeff (periodic_neg U.periodic') k‖ =
              wienerWeight m k * ‖periodicRealCoeff U.periodic' k‖ := by
          rw [periodicRealCoeff_neg_fun U.periodic' _ k, norm_neg]
        simp_rw [heq]
        exact U.summable_weight' }

/-- Pointwise subtraction on `PeriodicWiener m`. -/
instance instSub : Sub (PeriodicWiener m) where
  sub U V :=
    { toFun := U.toFun - V.toFun
      periodic' := by exact periodic_sub U.periodic' V.periodic'
      continuous' := U.continuous'.sub V.continuous'
      summable_weight' := by
        have hlift :
            (fun x : AddCircle (2 * Real.pi) ↦
              ((periodic_sub U.periodic' V.periodic').lift x : ℂ)) =
            fun x ↦ ((periodic_add U.periodic' (periodic_neg V.periodic')).lift x : ℂ) := by
          funext x
          exact QuotientAddGroup.induction_on x fun t ↦ by
            simp [Function.Periodic.lift_coe, sub_eq_add_neg]
        have hper (k : ℤ) :
            periodicRealCoeff (periodic_sub U.periodic' V.periodic') k =
              periodicRealCoeff (periodic_add U.periodic' (periodic_neg V.periodic')) k := by
          simp only [periodicRealCoeff_def, hlift]
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _)) (fun k ↦ ?_)
          (U.summable_weight'.add V.summable_weight')
        rw [hper k, periodicRealCoeff_add_fun U.periodic' (periodic_neg V.periodic') _
          U.continuous' V.continuous'.neg k, periodicRealCoeff_neg_fun V.periodic' _ k]
        calc
          wienerWeight m k *
                ‖periodicRealCoeff U.periodic' k + -periodicRealCoeff V.periodic' k‖
              ≤ wienerWeight m k *
                  (‖periodicRealCoeff U.periodic' k‖ + ‖periodicRealCoeff V.periodic' k‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (wienerWeight_nonneg m k)
                simpa using norm_add_le (periodicRealCoeff U.periodic' k)
                  (-periodicRealCoeff V.periodic' k)
          _ = wienerWeight m k * ‖periodicRealCoeff U.periodic' k‖ +
                wienerWeight m k * ‖periodicRealCoeff V.periodic' k‖ := mul_add _ _ _ }

/-- Pointwise real scalar multiplication on `PeriodicWiener m`. -/
instance instSMulReal : SMul ℝ (PeriodicWiener m) where
  smul r U :=
    { toFun := fun z ↦ r * U z
      periodic' := by exact periodic_const_mul r U.periodic'
      continuous' := continuous_const.mul U.continuous'
      summable_weight' := by
        have heq (k : ℤ) :
            wienerWeight m k * ‖periodicRealCoeff (periodic_const_mul r U.periodic') k‖ =
              |r| * (wienerWeight m k * ‖periodicRealCoeff U.periodic' k‖) := by
          rw [periodicRealCoeff_smul_fun r U.periodic' _ k, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]; ring
        simp_rw [heq]
        exact U.summable_weight'.mul_left |r| }

/-- Natural-number scalar multiplication on `PeriodicWiener m`. -/
instance instSMulNat : SMul ℕ (PeriodicWiener m) := ⟨fun n U ↦ (n : ℝ) • U⟩

/-- Integer scalar multiplication on `PeriodicWiener m`. -/
instance instSMulInt : SMul ℤ (PeriodicWiener m) := ⟨fun n U ↦ (n : ℝ) • U⟩

/-- Coercion to `ℝ → ℝ` sends `0` to `0`. -/
@[simp] theorem coe_zero : ⇑(0 : PeriodicWiener m) = 0 := (rfl)
/-- Pointwise addition law on `PeriodicWiener m`. -/
@[simp] theorem coe_add (U V : PeriodicWiener m) (z : ℝ) : (U + V) z = U z + V z := (rfl)
/-- Pointwise negation law on `PeriodicWiener m`. -/
@[simp] theorem coe_neg (U : PeriodicWiener m) (z : ℝ) : (-U) z = -U z := (rfl)
/-- Pointwise subtraction law on `PeriodicWiener m`. -/
@[simp] theorem coe_sub (U V : PeriodicWiener m) (z : ℝ) : (U - V) z = U z - V z := (rfl)
/-- Pointwise scalar multiplication law on `PeriodicWiener m`. -/
@[simp] theorem coe_smul (r : ℝ) (U : PeriodicWiener m) (z : ℝ) : (r • U) z = r * U z := (rfl)

/-- Additive commutative group structure on `PeriodicWiener m` under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (PeriodicWiener m) :=
  Function.Injective.addCommGroup PeriodicWiener.toFun (fun _ _ ↦ PeriodicWiener.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun U n ↦ funext fun z ↦ (nsmul_eq_mul n (U z)).symm)
    (fun U n ↦ funext fun z ↦ (zsmul_eq_mul (U z) n).symm)

/-- Real vector space structure on `PeriodicWiener m`. -/
instance instModule : Module ℝ (PeriodicWiener m) :=
  Function.Injective.module ℝ
    { toFun := PeriodicWiener.toFun
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ PeriodicWiener.ext) (fun _ _ ↦ rfl)

/-- Every Fourier coefficient of `0` vanishes. -/
@[simp] theorem coeff_zero (k : ℤ) : coeff (0 : PeriodicWiener m) k = 0 :=
  periodicRealCoeff_zero_fun k

/-- Fourier coefficients are additive. -/
@[simp] theorem coeff_add (U V : PeriodicWiener m) (k : ℤ) :
    coeff (U + V) k = coeff U k + coeff V k :=
  periodicRealCoeff_add_fun U.periodic' V.periodic' _ U.continuous' V.continuous' k

/-- Fourier coefficients commute with negation. -/
@[simp] theorem coeff_neg (U : PeriodicWiener m) (k : ℤ) : coeff (-U) k = -coeff U k :=
  periodicRealCoeff_neg_fun U.periodic' _ k

/-- Fourier coefficients commute with subtraction. -/
@[simp] theorem coeff_sub (U V : PeriodicWiener m) (k : ℤ) :
    coeff (U - V) k = coeff U k - coeff V k := by
  have h : U - V = U + (-V) := sub_eq_add_neg U V
  rw [h, coeff_add, coeff_neg, sub_eq_add_neg]

/-- Fourier coefficients are homogeneous under real scalar multiplication. -/
@[simp] theorem coeff_smul (r : ℝ) (U : PeriodicWiener m) (k : ℤ) :
    coeff (r • U) k = (r : ℂ) * coeff U k :=
  periodicRealCoeff_smul_fun r U.periodic' _ k

/-- Fourier coefficients commute with finite sums. -/
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → PeriodicWiener m) (k : ℤ) :
    coeff (∑ i ∈ s, f i) k = ∑ i ∈ s, coeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end VectorSpace

/-! ### Constructors from Hermitian weighted `ℓ¹` coefficient sequences -/

section RealCoeffConstructor

private theorem memℓp_ofRealCoeff {m : ℕ} (c : ℤ → ℂ)
    (hsum : Summable fun k : ℤ ↦ wienerWeight m k * ‖c k‖) : Memℓp c 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      simpa using mul_le_mul_of_nonneg_right (one_le_wienerWeight m k) (norm_nonneg (c k)))
    hsum

private theorem complex_ofReal_fourierSynthesis_eq {c : ℤ → ℂ} (hsym : ∀ k, c (-k) = star (c k))
    (hc : Memℓp c 1) (x : AddCircle (2 * Real.pi)) :
    ((AddCircle.fourierSynthesis (2 * Real.pi)
      (DiscreteConvolution.AddLpOneAlgebra.toConv ⟨c, hc⟩) x).re : ℂ) =
      AddCircle.fourierSynthesis (2 * Real.pi)
        (DiscreteConvolution.AddLpOneAlgebra.toConv ⟨c, hc⟩) x := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set a : DiscreteConvolution.AddLpOneAlgebra ℤ :=
    DiscreteConvolution.AddLpOneAlgebra.toConv ⟨c, hc⟩
  have hstar : star a = a := by
    ext k
    rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_star_apply]
    change star (c (-k)) = c k
    rw [hsym k, star_star]
  have hconj : star (AddCircle.fourierSynthesis (2 * Real.pi) a) =
      AddCircle.fourierSynthesis (2 * Real.pi) a := by
    rw [← AddCircle.fourierSynthesis_star, hstar]
  have hx : starRingEnd ℂ (AddCircle.fourierSynthesis (2 * Real.pi) a x) =
      AddCircle.fourierSynthesis (2 * Real.pi) a x := by
    simpa using DFunLike.congr_fun hconj x
  have him : (AddCircle.fourierSynthesis (2 * Real.pi) a x).im = 0 :=
    Complex.conj_eq_iff_im.mp hx
  exact Complex.ext rfl him.symm

/-- Construct an element of `PeriodicWiener m` from a Hermitian weighted $\ell^1$ sequence
`c : ℤ → ℂ` (`∀ k, c (-k) = star (c k)`). -/
def ofRealCoeff (m : ℕ) (c : ℤ → ℂ) (hsym : ∀ k : ℤ, c (-k) = star (c k))
    (hsum : Summable fun k : ℤ ↦ wienerWeight m k * ‖c k‖) : PeriodicWiener m :=
  let hc : Memℓp c 1 := memℓp_ofRealCoeff c hsum
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.fourierSynthesis (2 * Real.pi) (DiscreteConvolution.AddLpOneAlgebra.toConv ⟨c, hc⟩)
  let hper : Function.Periodic (fun z : ℝ ↦ (F (z : AddCircle (2 * Real.pi))).re) (2 * Real.pi) :=
    fun z ↦ by dsimp only; rw [AddCircle.coe_add_period]
  { toFun := fun z ↦ (F (z : AddCircle (2 * Real.pi))).re
    periodic' := hper
    continuous' :=
      Complex.continuous_re.comp (F.continuous.comp (AddCircle.continuous_mk' _))
    summable_weight' := by
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have hcoeff (k : ℤ) : periodicRealCoeff hper k = c k := by
        have hlift : (fun x : AddCircle (2 * Real.pi) ↦ (hper.lift x : ℂ)) = ⇑F := by
          funext x
          exact QuotientAddGroup.induction_on x fun t ↦ by
            rw [Function.Periodic.lift_coe]
            exact complex_ofReal_fourierSynthesis_eq hsym hc _
        rw [periodicRealCoeff_def, hlift]
        exact AddCircle.fourierCoeff_fourierSynthesis _ k
      simpa [hcoeff] using hsum }

/-- Pointwise evaluation formula for `ofRealCoeff`:
`ofRealCoeff m c hsym hsum z = (∑' k : ℤ, c k * exp (k * i * z)).re`. -/
@[simp, grind =] theorem ofRealCoeff_apply (m : ℕ) (c : ℤ → ℂ)
    (hsym : ∀ k : ℤ, c (-k) = star (c k))
    (hsum : Summable fun k : ℤ ↦ wienerWeight m k * ‖c k‖) (z : ℝ) :
    ofRealCoeff m c hsym hsum z =
      (∑' k : ℤ, c k * Complex.exp ((k : ℂ) * Complex.I * z)).re := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change (AddCircle.fourierSynthesis (2 * Real.pi)
    (DiscreteConvolution.AddLpOneAlgebra.toConv ⟨c, memℓp_ofRealCoeff c hsum⟩)
    (z : AddCircle (2 * Real.pi))).re = _
  rw [AddCircle.fourierSynthesis_apply]
  congr 1
  exact tsum_congr fun k ↦ by
    rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_toConv, fourier_two_pi_coe]

/-- The Fourier coefficients of `ofRealCoeff m c hsym hsum` recover `c`. -/
@[simp] theorem coeff_ofRealCoeff (m : ℕ) (c : ℤ → ℂ)
    (hsym : ∀ k : ℤ, c (-k) = star (c k))
    (hsum : Summable fun k : ℤ ↦ wienerWeight m k * ‖c k‖) (k : ℤ) :
    coeff (ofRealCoeff m c hsym hsum) k = c k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [coeff_def, periodicRealCoeff_def]
  have hlift : (fun x : AddCircle (2 * Real.pi) ↦
      ((ofRealCoeff m c hsym hsum).periodic'.lift x : ℂ)) =
      ⇑(AddCircle.fourierSynthesis (2 * Real.pi)
        (DiscreteConvolution.AddLpOneAlgebra.toConv ⟨c, memℓp_ofRealCoeff c hsum⟩)) := by
    funext x
    exact QuotientAddGroup.induction_on x fun t ↦ by
      rw [Function.Periodic.lift_coe]
      exact complex_ofReal_fourierSynthesis_eq hsym (memℓp_ofRealCoeff c hsum) _
  rw [hlift]
  exact AddCircle.fourierCoeff_fourierSynthesis _ k

end RealCoeffConstructor

/-! ### Banach space structure via isometric identification with weighted Hermitian `ℓ¹` -/

section BanachSpace

private theorem memℓp_weightedCoeff {m : ℕ} (U : PeriodicWiener m) :
    Memℓp (fun k : ℤ ↦ (wienerWeight m k : ℂ) * coeff U k) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine U.summable_weight_norm_coeff.congr fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wienerWeight_nonneg m k)]

/-- Weighted $\ell^1(\mathbb{Z}, \mathbb{C})$ embedding sending `U : PeriodicWiener m` to
`k ↦ wienerWeight m k * coeff U k`. -/
def toWeightedLp (m : ℕ) : PeriodicWiener m →ₗ[ℝ] lp (fun _ : ℤ ↦ ℂ) 1 where
  toFun U := ⟨fun k ↦ (wienerWeight m k : ℂ) * coeff U k, memℓp_weightedCoeff U⟩
  map_add' U V := lp.ext <| funext fun k ↦ by
    change (wienerWeight m k : ℂ) * coeff (U + V) k =
      (wienerWeight m k : ℂ) * coeff U k + (wienerWeight m k : ℂ) * coeff V k
    rw [coeff_add, mul_add]
  map_smul' r U := lp.ext <| funext fun k ↦ by
    change (wienerWeight m k : ℂ) * coeff (r • U) k =
      (r : ℂ) * ((wienerWeight m k : ℂ) * coeff U k)
    rw [coeff_smul]; ring

@[simp] theorem toWeightedLp_apply (m : ℕ) (U : PeriodicWiener m) (k : ℤ) :
    toWeightedLp m U k = (wienerWeight m k : ℂ) * coeff U k := (rfl)

theorem toWeightedLp_injective (m : ℕ) : Function.Injective (toWeightedLp m) := by
  intro U V h
  refine coeff_injective (funext fun k ↦ ?_)
  have hk := congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 1 ↦ f k) h
  simp only [toWeightedLp_apply] at hk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (wienerWeight_pos m k).ne') hk

section NormedInstances
variable {m : ℕ}

/-- Normed additive commutative group structure on `PeriodicWiener m` induced by the weighted
$\ell^1$ Fourier embedding `toWeightedLp m`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicWiener m) :=
  NormedAddCommGroup.induced _ _
    (toWeightedLp m : PeriodicWiener m →ₗ[ℝ] lp (fun _ : ℤ ↦ ℂ) 1)
    (toWeightedLp_injective m)

/-- Real normed space structure on `PeriodicWiener m`. -/
instance instNormedSpace : NormedSpace ℝ (PeriodicWiener m) :=
  NormedSpace.induced ℝ _ _
    (toWeightedLp m : PeriodicWiener m →ₗ[ℝ] lp (fun _ : ℤ ↦ ℂ) 1)

private theorem completeSpace_periodicWiener (m : ℕ) : CompleteSpace (PeriodicWiener m) := by
  let S : Submodule ℝ (lp (fun _ : ℤ ↦ ℂ) 1) :=
    { carrier := {f : lp (fun _ : ℤ ↦ ℂ) 1 | ∀ k : ℤ, f (-k) = star (f k)}
      zero_mem' := fun k ↦ by simp
      add_mem' := fun hf hg k ↦ by simp [hf k, hg k]
      smul_mem' := fun r f hf k ↦ by
        change (r : ℂ) * f (-k) = star ((r : ℂ) * f k)
        rw [hf k, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm] }
  have hS_eq : (S : Set (lp (fun _ : ℤ ↦ ℂ) 1)) =
      ⋂ k : ℤ, {f : lp (fun _ : ℤ ↦ ℂ) 1 | f (-k) - star (f k) = 0} := by
    ext f; simp [S, sub_eq_zero]
  have hS : IsClosed (S : Set (lp (fun _ : ℤ ↦ ℂ) 1)) := by
    rw [hS_eq]
    refine isClosed_iInter fun k ↦ isClosed_eq ?_ continuous_const
    exact ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℂ) 1 (-k)).continuous.sub
      (continuous_star.comp (lp.evalCLM ℝ (fun _ : ℤ ↦ ℂ) 1 k).continuous))
  let _ : CompleteSpace S := hS.completeSpace_coe
  let toS : PeriodicWiener m → S := fun U ↦
    ⟨toWeightedLp m U, fun k ↦ by
      change (wienerWeight m (-k) : ℂ) * coeff U (-k) =
        star ((wienerWeight m k : ℂ) * coeff U k)
      rw [wienerWeight_neg, coeff_neg_mode, star_mul', Complex.star_def, Complex.conj_ofReal,
        mul_comm]⟩
  let ofS : S → PeriodicWiener m := fun f ↦
    ofRealCoeff m (fun k ↦ ((wienerWeight m k)⁻¹ : ℂ) * f.1 k)
      (fun k ↦ by
        rw [wienerWeight_neg, f.2 k, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
          mul_comm])
      (by
        have heq (k : ℤ) :
            wienerWeight m k * ‖((wienerWeight m k)⁻¹ : ℂ) * f.1 k‖ = ‖f.1 k‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (wienerWeight_nonneg m k), ← mul_assoc,
            mul_inv_cancel₀ (wienerWeight_pos m k).ne', one_mul]
        simp_rw [heq]
        simpa using (lp.memℓp f.1).summable (by simp : (0 : ℝ) < (1 : ENNReal).toReal))
  let e : PeriodicWiener m ≃ₗᵢ[ℝ] S :=
    { toFun := toS
      invFun := ofS
      map_add' := fun U V ↦ Subtype.ext <| (toWeightedLp m).map_add U V
      map_smul' := fun r U ↦ Subtype.ext <| (toWeightedLp m).map_smul r U
      left_inv := fun U ↦ by
        refine coeff_injective (funext fun k ↦ ?_)
        unfold ofS
        rw [coeff_ofRealCoeff]
        change ((wienerWeight m k : ℂ))⁻¹ * ((wienerWeight m k : ℂ) * coeff U k) = coeff U k
        have hne : (wienerWeight m k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (wienerWeight_pos m k).ne'
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      right_inv := fun f ↦ Subtype.ext <| lp.ext <| funext fun k ↦ by
        change (wienerWeight m k : ℂ) * coeff (ofS f) k = f.1 k
        unfold ofS
        rw [coeff_ofRealCoeff]
        have hne : (wienerWeight m k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (wienerWeight_pos m k).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      norm_map' := fun _ ↦ rfl }
  exact e.toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Completeness of `PeriodicWiener m` as a real Banach space. -/
instance instCompleteSpace : CompleteSpace (PeriodicWiener m) :=
  completeSpace_periodicWiener m

/-- Exact `tsum` formula for the norm on `PeriodicWiener m`:
`‖U‖ = ∑' k : ℤ, wienerWeight m k * ‖coeff U k‖`. -/
theorem norm_def (U : PeriodicWiener m) :
    ‖U‖ = ∑' k : ℤ, wienerWeight m k * ‖coeff U k‖ := by
  change ‖toWeightedLp m U‖ = _
  rw [← (lp.hasSum_norm_one (toWeightedLp m U)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [toWeightedLp_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (wienerWeight_nonneg m k)]

/-- `HasSum` version of the weighted $\ell^1$ norm identity on `PeriodicWiener m`. -/
theorem hasSum_norm (U : PeriodicWiener m) :
    HasSum (fun k : ℤ ↦ wienerWeight m k * ‖coeff U k‖) ‖U‖ := by
  rw [norm_def]
  exact U.summable_weight_norm_coeff.hasSum

/-- On `PeriodicWiener m`, every weighted Fourier coefficient satisfies
`wienerWeight m k * ‖coeff U k‖ ≤ ‖U‖`. -/
theorem wienerWeight_mul_norm_coeff_le (U : PeriodicWiener m) (k : ℤ) :
    wienerWeight m k * ‖coeff U k‖ ≤ ‖U‖ :=
  ((hasSum_norm U).summable.le_tsum k fun j _ ↦
    mul_nonneg (wienerWeight_nonneg m j) (norm_nonneg _)).trans_eq (norm_def U).symm

/-- Each Fourier coefficient of `U : PeriodicWiener m` has modulus at most `‖U‖`. -/
theorem norm_coeff_le (U : PeriodicWiener m) (k : ℤ) : ‖coeff U k‖ ≤ ‖U‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_wienerWeight m k)).trans
    (wienerWeight_mul_norm_coeff_le U k)

/-- Pointwise evaluation is bounded by the Wiener norm: `|U z| ≤ ‖U‖`. -/
theorem abs_apply_le_norm (U : PeriodicWiener m) (z : ℝ) : |U z| ≤ ‖U‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, U.ofReal_eq_tsum z]
  have hterm (k : ℤ) : ‖coeff U k * Complex.exp ((k : ℂ) * Complex.I * z)‖ ≤
      wienerWeight m k * ‖coeff U k‖ := by
    have hexp : Complex.exp ((k : ℂ) * Complex.I * z) =
        Complex.exp (((k : ℝ) * z : ℝ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_wienerWeight m k)
  have hsum : Summable fun k : ℤ ↦ coeff U k * Complex.exp ((k : ℂ) * Complex.I * z) :=
    (U.hasSum_fourier z).summable
  have htsum : (∑' k : ℤ, ‖coeff U k * Complex.exp ((k : ℂ) * Complex.I * z)‖) ≤
      ∑' k : ℤ, wienerWeight m k * ‖coeff U k‖ :=
    hsum.norm.tsum_le_tsum hterm U.summable_weight_norm_coeff
  exact (norm_tsum_le_tsum_norm hsum.norm).trans (htsum.trans_eq (norm_def U).symm)

/-- Pointwise evaluation at `z : ℝ` as a continuous linear functional `PeriodicWiener m →L[ℝ] ℝ`
of norm at most `1`. -/
def evalCLM (m : ℕ) (z : ℝ) : PeriodicWiener m →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ U z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun U ↦ by simpa using abs_apply_le_norm U z)

@[simp, grind =] theorem evalCLM_apply (m : ℕ) (z : ℝ) (U : PeriodicWiener m) :
    evalCLM m z U = U z := (rfl)

/-- The operator norm of `evalCLM m z` is at most `1`. -/
theorem opNorm_evalCLM_le (m : ℕ) (z : ℝ) : ‖evalCLM m z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun U ↦ by simpa using abs_apply_le_norm U z)

/-- On `PeriodicWiener 0`, `‖U‖ = ∑' k : ℤ, ‖coeff U k‖ = ‖U.toAddLpOne‖`. -/
theorem norm_zero_eq_toAddLpOne (U : PeriodicWiener 0) : ‖U‖ = ‖U.toAddLpOne‖ := by
  rw [norm_def, ← U.toAddLpOne.tsum_norm_ofConv]
  simp [wienerWeight_zero_order]

/-- Continuous Fourier coefficient extraction map `PeriodicWiener m →L[ℝ] ℂ`. -/
def coeffCLM (m : ℕ) (k : ℤ) : PeriodicWiener m →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ coeff U k
      map_add' := fun U V ↦ coeff_add U V k
      map_smul' := fun r U ↦ by simp [coeff_smul, Complex.real_smul] }
    1 (fun U ↦ by simpa using norm_coeff_le U k)

@[simp, grind =] theorem coeffCLM_apply (m : ℕ) (k : ℤ) (U : PeriodicWiener m) :
    coeffCLM m k U = coeff U k := (rfl)

private theorem norm_ofRealCoeff_le {m : ℕ} (c : ℤ → ℂ) (hsym : ∀ k : ℤ, c (-k) = star (c k))
    (hsum : Summable fun k : ℤ ↦ wienerWeight m k * ‖c k‖) {C : ℝ}
    (hC : (∑' k : ℤ, wienerWeight m k * ‖c k‖) ≤ C) :
    ‖ofRealCoeff m c hsym hsum‖ ≤ C := by
  rw [norm_def]
  exact (tsum_congr fun k ↦ by rw [coeff_ofRealCoeff]).trans_le hC

end NormedInstances
end BanachSpace

/-! ### Inclusions and shift operators -/

section InclusionsAndShifts

private theorem summable_of_le_order {m n : ℕ} (h : m ≤ n) (U : PeriodicWiener n) :
    Summable fun k : ℤ ↦ wienerWeight m k * ‖coeff U k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (wienerWeight_mono h k) (norm_nonneg _))
    U.summable_weight_norm_coeff

/-- Continuous linear inclusion `PeriodicWiener n →L[ℝ] PeriodicWiener m` for `m ≤ n`. -/
def inclCLM {m n : ℕ} (h : m ≤ n) : PeriodicWiener n →L[ℝ] PeriodicWiener m :=
  LinearMap.mkContinuous
    { toFun := fun U ↦
        { toFun := U.toFun
          periodic' := U.periodic'
          continuous' := U.continuous'
          summable_weight' := summable_of_le_order h U }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun U ↦ by
      rw [one_mul, norm_def, norm_def]
      exact (summable_of_le_order h U).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (wienerWeight_mono h k) (norm_nonneg _))
        U.summable_weight_norm_coeff)

@[simp, grind =] theorem inclCLM_apply {m n : ℕ} (h : m ≤ n) (U : PeriodicWiener n) (z : ℝ) :
    inclCLM h U z = U z := (rfl)

@[simp] theorem coeff_inclCLM {m n : ℕ} (h : m ≤ n) (U : PeriodicWiener n) (k : ℤ) :
    coeff (inclCLM h U) k = coeff U k := (rfl)

/-- Norm monotonicity under the inclusion `inclCLM h`: `‖inclCLM h U‖ ≤ ‖U‖`. -/
theorem norm_inclCLM_le {m n : ℕ} (h : m ≤ n) (U : PeriodicWiener n) :
    ‖inclCLM h U‖ ≤ ‖U‖ := by
  rw [norm_def, norm_def]
  exact (inclCLM h U).summable_weight_norm_coeff.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (wienerWeight_mono h k) (norm_nonneg _))
    U.summable_weight_norm_coeff

/-- `inclCLM h` is injective for every `m ≤ n`. -/
theorem inclCLM_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (inclCLM h : PeriodicWiener n → PeriodicWiener m) :=
  fun _ _ huv ↦ ext_apply fun z ↦ by
    simpa using congrArg (fun W : PeriodicWiener m ↦ W z) huv

/-- The operator norm of `inclCLM h` is at most `1`. -/
theorem opNorm_inclCLM_le {m n : ℕ} (h : m ≤ n) :
    ‖(inclCLM h : PeriodicWiener n →L[ℝ] PeriodicWiener m)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun U ↦ by
    simpa using norm_inclCLM_le h U)

private theorem norm_shiftPhase (k : ℤ) (a : ℝ) :
    ‖Complex.exp ((k : ℂ) * Complex.I * a)‖ = 1 := by
  rw [show ((k : ℂ) * Complex.I * a) = (((k : ℝ) * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem shift_coeff_symm {m : ℕ} (a : ℝ) (U : PeriodicWiener m) (k : ℤ) :
    Complex.exp (((-k : ℤ) : ℂ) * Complex.I * a) * coeff U (-k) =
      star (Complex.exp ((k : ℂ) * Complex.I * a) * coeff U k) := by
  rw [coeff_neg_mode, star_mul', RCLike.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_intCast, Complex.conj_I, Complex.conj_ofReal]
  rw [Int.cast_neg]
  ring

private theorem shift_coeff_summable {m : ℕ} (a : ℝ) (U : PeriodicWiener m) :
    Summable fun k : ℤ ↦
      wienerWeight m k * ‖Complex.exp ((k : ℂ) * Complex.I * a) * coeff U k‖ := by
  refine U.summable_weight_norm_coeff.congr fun k ↦ ?_
  rw [norm_mul, norm_shiftPhase, one_mul]

/-- Frequency-translation / spatial-shift operator $U \mapsto U(\cdot + a)$ on `PeriodicWiener m`.
-/
def shiftCLM (m : ℕ) (a : ℝ) : PeriodicWiener m →L[ℝ] PeriodicWiener m :=
  LinearMap.mkContinuous
    { toFun := fun U ↦
        ofRealCoeff m (fun k ↦ Complex.exp ((k : ℂ) * Complex.I * a) * coeff U k)
          (shift_coeff_symm a U) (shift_coeff_summable a U)
      map_add' := fun U V ↦ ext_coeff fun k ↦ by simp [mul_add]
      map_smul' := fun r U ↦ ext_coeff fun k ↦ by
        simp only [coeff_ofRealCoeff, RingHom.id_apply, coeff_smul]; ring }
    1
    (fun U ↦ by
      rw [one_mul, norm_def, norm_def]
      refine le_of_eq (tsum_congr fun k ↦ ?_)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [coeff_ofRealCoeff, norm_mul, norm_shiftPhase, one_mul])

/-- Pointwise evaluation formula for `shiftCLM`: `shiftCLM m a U z = U (z + a)`. -/
@[simp, grind =] theorem shiftCLM_apply (m : ℕ) (a : ℝ) (U : PeriodicWiener m) (z : ℝ) :
    shiftCLM m a U z = U (z + a) := by
  change (ofRealCoeff m (fun k ↦ Complex.exp ((k : ℂ) * Complex.I * a) * coeff U k)
    (shift_coeff_symm a U) (shift_coeff_summable a U)) z = U (z + a)
  rw [ofRealCoeff_apply, U.apply_eq_re_tsum (z + a)]
  congr 1
  exact tsum_congr fun k ↦ by
    rw [mul_comm (Complex.exp ((k : ℂ) * Complex.I * a)) (coeff U k), mul_assoc,
      ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Fourier coefficients of the shifted function `shiftCLM m a U`. -/
@[simp] theorem coeff_shiftCLM (m : ℕ) (a : ℝ) (U : PeriodicWiener m) (k : ℤ) :
    coeff (shiftCLM m a U) k = Complex.exp ((k : ℂ) * Complex.I * a) * coeff U k := by
  change coeff (ofRealCoeff m (fun k ↦ Complex.exp ((k : ℂ) * Complex.I * a) * coeff U k)
    (shift_coeff_symm a U) (shift_coeff_summable a U)) k = _
  rw [coeff_ofRealCoeff]

/-- Shifting by `a` is an isometry on `PeriodicWiener m`: `‖shiftCLM m a U‖ = ‖U‖`. -/
@[simp] theorem norm_shiftCLM (m : ℕ) (a : ℝ) (U : PeriodicWiener m) :
    ‖shiftCLM m a U‖ = ‖U‖ := by
  rw [norm_def, norm_def]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_shiftCLM, norm_mul, norm_shiftPhase, one_mul]

/-- Shifting by `0` is the identity operator. -/
@[simp] theorem shiftCLM_zero (m : ℕ) : shiftCLM m 0 = ContinuousLinearMap.id ℝ _ := by
  ext U z; simp

/-- Composition of two shifts adds the shift parameters. -/
theorem shiftCLM_comp (m : ℕ) (a b : ℝ) :
    (shiftCLM m a).comp (shiftCLM m b) = shiftCLM m (a + b) := by
  ext U z
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, shiftCLM_apply]
  congr 1; ring

/-- `shiftCLM` commutes with inclusions `inclCLM`. -/
@[simp] theorem inclCLM_shiftCLM {m n : ℕ} (h : m ≤ n) (a : ℝ) (U : PeriodicWiener n) :
    inclCLM h (shiftCLM n a U) = shiftCLM m a (inclCLM h U) := by
  ext z; simp

end InclusionsAndShifts

/-! ### Real trigonometric constructors -/

section TrigConstructors

/-- Constant function `fun _ ↦ a` as an element of `PeriodicWiener m`. -/
def constMode (m : ℕ) (a : ℝ) : PeriodicWiener m :=
  ofRealCoeff m (fun k ↦ if k = 0 then (a : ℂ) else 0)
    (fun k ↦ by split_ifs with hk1 hk2 <;> simp_all)
    (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [hk])

@[simp, grind =] theorem constMode_apply (m : ℕ) (a z : ℝ) : constMode m a z = a := by
  rw [constMode, ofRealCoeff_apply, tsum_eq_single (0 : ℤ)]
  · simp
  · intro k hk; simp [hk]

@[simp] theorem coeff_constMode (m : ℕ) (a : ℝ) (k : ℤ) :
    coeff (constMode m a) k = if k = 0 then (a : ℂ) else 0 := by
  rw [constMode, coeff_ofRealCoeff]

/-- Pure Hermitian pair $c e^{k_0 i z} + \bar{c} e^{-k_0 i z}$ ($k_0 \ne 0$) as an element of
`PeriodicWiener m`. -/
def pairMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) : PeriodicWiener m :=
  ofRealCoeff m (fun k ↦ if k = k₀ then c else if k = -k₀ then star c else 0)
    (fun k ↦ by
      by_cases h1 : k = k₀
      · have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
        simp [h1, hne]
      · by_cases h2 : k = -k₀
        · have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
          simp [h2, hne]
        · have h3 : -k ≠ k₀ := fun h ↦ h2 (by omega)
          have h4 : -k ≠ -k₀ := fun h ↦ h1 (by omega)
          simp [h1, h2, h3, h4])
    (summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

@[simp, grind =] theorem coeff_pairMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) (k : ℤ) :
    coeff (pairMode m k₀ hk₀ c) k = if k = k₀ then c else if k = -k₀ then star c else 0 := by
  rw [pairMode, coeff_ofRealCoeff]

/-- Pointwise evaluation formula for `pairMode`:
`pairMode m k₀ hk₀ c z = 2 * (c.re * cos(k₀ z) - c.im * sin(k₀ z))`. -/
@[simp, grind =] theorem pairMode_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) (z : ℝ) :
    pairMode m k₀ hk₀ c z =
      2 * (c.re * Real.cos ((k₀ : ℝ) * z) - c.im * Real.sin ((k₀ : ℝ) * z)) := by
  rw [pairMode, ofRealCoeff_apply]
  have hfin : (∑' k : ℤ,
      (if k = k₀ then c else if k = -k₀ then star c else 0) *
        Complex.exp ((k : ℂ) * Complex.I * z)) =
      c * Complex.exp ((k₀ : ℂ) * Complex.I * z) +
        star c * Complex.exp ((-k₀ : ℂ) * Complex.I * z) := by
    rw [tsum_eq_sum (s := {k₀, -k₀})]
    · have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ (by omega)
      rw [Finset.sum_pair hne]; simp [hne.symm]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  rw [hfin]
  have h1 : Complex.exp ((k₀ : ℂ) * Complex.I * z) =
      ↑(Real.cos ((k₀ : ℝ) * z)) + ↑(Real.sin ((k₀ : ℝ) * z)) * Complex.I := by
    rw [show ((k₀ : ℂ) * Complex.I * z) = (((k₀ : ℝ) * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  have h2 : Complex.exp ((-k₀ : ℂ) * Complex.I * z) =
      ↑(Real.cos ((k₀ : ℝ) * z)) - ↑(Real.sin ((k₀ : ℝ) * z)) * Complex.I := by
    rw [show ((-k₀ : ℂ) * Complex.I * z) = (-((k₀ : ℝ) * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, h2]
  simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.sub_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Pure cosine mode $z \mapsto \cos(k_0 z)$ ($k_0 \ne 0$) as an element of `PeriodicWiener m`. -/
def cosMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) : PeriodicWiener m :=
  pairMode m k₀ hk₀ (1 / 2 : ℂ)

@[simp, grind =] theorem cosMode_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (z : ℝ) :
    cosMode m k₀ hk₀ z = Real.cos ((k₀ : ℝ) * z) := by
  simp [cosMode]

@[simp] theorem coeff_cosMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (k : ℤ) :
    coeff (cosMode m k₀ hk₀) k = if k = k₀ then (1 / 2 : ℂ) else if k = -k₀ then 1 / 2 else 0 := by
  simp [cosMode]

/-- Pure sine mode $z \mapsto \sin(k_0 z)$ ($k_0 \ne 0$) as an element of `PeriodicWiener m`. -/
def sinMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) : PeriodicWiener m :=
  pairMode m k₀ hk₀ (-(Complex.I / 2))

@[simp, grind =] theorem sinMode_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (z : ℝ) :
    sinMode m k₀ hk₀ z = Real.sin ((k₀ : ℝ) * z) := by
  simp [sinMode]

@[simp] theorem coeff_sinMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (k : ℤ) :
    coeff (sinMode m k₀ hk₀) k =
      if k = k₀ then -(Complex.I / 2) else if k = -k₀ then Complex.I / 2 else 0 := by
  simp [sinMode, neg_div]

/-- Norm of `cosMode m k₀ hk₀` equals `wienerWeight m k₀`. -/
@[simp] theorem norm_cosMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    ‖cosMode m k₀ hk₀‖ = wienerWeight m k₀ := by
  rw [norm_def, tsum_eq_sum (s := {k₀, -k₀})]
  · have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ (by omega)
    rw [Finset.sum_pair hne, coeff_cosMode, coeff_cosMode, wienerWeight_neg]
    simp only [↓reduceIte, hne.symm]
    norm_num; ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [coeff_cosMode, hk.1, hk.2]

end TrigConstructors

/-! ### Weighted multiplication and Banach algebra on `PeriodicWiener 0` (Lemma 1) -/

section Multiplication

private theorem summable_weighted_norm_real {m : ℕ} (U : PeriodicWiener m) :
    Summable fun j : ℤ ↦ ‖wienerWeight m j * ‖coeff U j‖‖ :=
  U.summable_weight_norm_coeff.congr fun j ↦
    (Real.norm_of_nonneg (mul_nonneg (wienerWeight_nonneg m j) (norm_nonneg _))).symm

private theorem weighted_conv_term_le {m : ℕ} (U V : PeriodicWiener m) (k : ℤ) :
    wienerWeight m k * ‖(U.toAddLpOne * V.toAddLpOne).ofConv k‖ ≤
      2 ^ m * ∑' j : ℤ,
        (wienerWeight m j * ‖coeff U j‖) * (wienerWeight m (k - j) * ‖coeff V (k - j)‖) := by
  rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply]
  have hnorm_sub : Summable fun j : ℤ ↦ ‖U.toAddLpOne.ofConv j * V.toAddLpOne.ofConv (k - j)‖ :=
    (U.toAddLpOne.summable_ofConv_mul_sub V.toAddLpOne k).norm
  have hprod₀ : Summable fun j : ℤ ↦
      (wienerWeight m j * ‖coeff U j‖) * (wienerWeight m (k - j) * ‖coeff V (k - j)‖) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _))
        (mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _)))
      (fun j ↦ ?_) (U.summable_weight_norm_coeff.mul_right ‖V‖)
    exact mul_le_mul_of_nonneg_left (wienerWeight_mul_norm_coeff_le V (k - j))
      (mul_nonneg (wienerWeight_nonneg m j) (norm_nonneg _))
  have hprod : Summable fun j : ℤ ↦
      2 ^ m * ((wienerWeight m j * ‖coeff U j‖) *
        (wienerWeight m (k - j) * ‖coeff V (k - j)‖)) :=
    hprod₀.mul_left (2 ^ m)
  have hmul :
      wienerWeight m k * ‖∑' j : ℤ, U.toAddLpOne.ofConv j * V.toAddLpOne.ofConv (k - j)‖ ≤
      ∑' j : ℤ, wienerWeight m k * ‖U.toAddLpOne.ofConv j * V.toAddLpOne.ofConv (k - j)‖ :=
    (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sub)
      (wienerWeight_nonneg m k)).trans_eq (hnorm_sub.tsum_mul_left (wienerWeight m k)).symm
  have hsum :
      (∑' j : ℤ, wienerWeight m k * ‖U.toAddLpOne.ofConv j * V.toAddLpOne.ofConv (k - j)‖) ≤
      ∑' j : ℤ, 2 ^ m * ((wienerWeight m j * ‖coeff U j‖) *
        (wienerWeight m (k - j) * ‖coeff V (k - j)‖)) := by
    refine (hnorm_sub.mul_left _).tsum_le_tsum (fun j ↦ ?_) hprod
    rw [ofConv_toAddLpOne, ofConv_toAddLpOne, norm_mul]
    have hw := wienerWeight_add_le m j (k - j)
    rw [add_sub_cancel] at hw
    calc
      wienerWeight m k * (‖coeff U j‖ * ‖coeff V (k - j)‖)
          ≤ (2 ^ m * wienerWeight m j * wienerWeight m (k - j)) *
              (‖coeff U j‖ * ‖coeff V (k - j)‖) :=
            mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 ^ m * ((wienerWeight m j * ‖coeff U j‖) *
            (wienerWeight m (k - j) * ‖coeff V (k - j)‖)) := by ring
  exact hmul.trans (hsum.trans_eq (hprod₀.tsum_mul_left (2 ^ m)))

private theorem summable_weighted_conv_norm {m : ℕ} (U V : PeriodicWiener m) :
    Summable fun k : ℤ ↦
      wienerWeight m k * ‖(U.toAddLpOne * V.toAddLpOne).ofConv k‖ := by
  have hconv :=
    (DiscreteConvolution.hasSum_tsum_mul_sub (summable_weighted_norm_real U)
      (summable_weighted_norm_real V)).summable.mul_left (2 ^ m)
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _))
    (weighted_conv_term_le U V) hconv

private theorem norm_weighted_mul_le {m : ℕ} (U V : PeriodicWiener m) :
    (∑' k : ℤ, wienerWeight m k * ‖(U.toAddLpOne * V.toAddLpOne).ofConv k‖) ≤
      2 ^ m * ‖U‖ * ‖V‖ := by
  have hconv := (DiscreteConvolution.hasSum_tsum_mul_sub (summable_weighted_norm_real U)
    (summable_weighted_norm_real V)).mul_left (2 ^ m)
  rw [← norm_def U, ← norm_def V] at hconv
  exact ((summable_weighted_conv_norm U V).tsum_le_tsum (weighted_conv_term_le U V)
    hconv.summable).trans_eq (hconv.tsum_eq.trans (by ring))

private theorem coeff_mul_periodic (U V : PeriodicWiener 0) (k : ℤ) :
    periodicRealCoeff (periodic_mul U.periodic' V.periodic') k =
      (U.toAddLpOne * V.toAddLpOne).ofConv k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcirc : circleRealLift (periodic_mul U.periodic' V.periodic')
      (U.continuous'.mul V.continuous') = U.toCircleMap * V.toCircleMap := by
    ext x
    exact QuotientAddGroup.induction_on x fun z ↦ by simp [circleRealLift]
  have hsynth : AddCircle.fourierSynthesis (2 * Real.pi) (U.toAddLpOne * V.toAddLpOne) =
      circleRealLift (periodic_mul U.periodic' V.periodic') (U.continuous'.mul V.continuous') := by
    rw [hcirc, AddCircle.fourierSynthesis_mul, fourierSynthesis_toAddLpOne,
      fourierSynthesis_toAddLpOne]
  rw [← periodicRealCoeff_eq_circleRealLift _ (U.continuous'.mul V.continuous') k,
    ← hsynth, AddCircle.fourierCoeff_fourierSynthesis]

/-- Pointwise multiplication of elements of `PeriodicWiener m`, yielding an element of
`PeriodicWiener m` via the $2^m$ weight inequality. -/
def mulWeighted {m : ℕ} (U V : PeriodicWiener m) : PeriodicWiener m :=
  { toFun := fun z ↦ U z * V z
    periodic' := by exact periodic_mul U.periodic' V.periodic'
    continuous' := U.continuous'.mul V.continuous'
    summable_weight' := by
      let U₀ := inclCLM (Nat.zero_le m) U
      let V₀ := inclCLM (Nat.zero_le m) V
      have hconv (k : ℤ) : periodicRealCoeff (periodic_mul U.periodic' V.periodic') k =
          (U.toAddLpOne * V.toAddLpOne).ofConv k := by
        have h := coeff_mul_periodic U₀ V₀ k
        have hU : U₀.toAddLpOne = U.toAddLpOne := by
          ext j; rw [ofConv_toAddLpOne, ofConv_toAddLpOne, coeff_inclCLM]
        have hV : V₀.toAddLpOne = V.toAddLpOne := by
          ext j; rw [ofConv_toAddLpOne, ofConv_toAddLpOne, coeff_inclCLM]
        rw [hU, hV] at h
        exact h
      simp_rw [hconv]
      exact summable_weighted_conv_norm U V }

@[simp, grind =] theorem mulWeighted_apply {m : ℕ} (U V : PeriodicWiener m) (z : ℝ) :
    mulWeighted U V z = U z * V z := (rfl)

/-- Fourier coefficients of `mulWeighted U V` are given by discrete convolution. -/
theorem coeff_mulWeighted {m : ℕ} (U V : PeriodicWiener m) (k : ℤ) :
    coeff (mulWeighted U V) k = (U.toAddLpOne * V.toAddLpOne).ofConv k := by
  let U₀ := inclCLM (Nat.zero_le m) U
  let V₀ := inclCLM (Nat.zero_le m) V
  have h := coeff_mul_periodic U₀ V₀ k
  have hU : U₀.toAddLpOne = U.toAddLpOne := by
    ext j; rw [ofConv_toAddLpOne, ofConv_toAddLpOne, coeff_inclCLM]
  have hV : V₀.toAddLpOne = V.toAddLpOne := by
    ext j; rw [ofConv_toAddLpOne, ofConv_toAddLpOne, coeff_inclCLM]
  rw [hU, hV] at h
  exact h

/-- Weighted norm bound on `mulWeighted`: `‖mulWeighted U V‖ ≤ 2 ^ m * ‖U‖ * ‖V‖`. -/
theorem norm_mulWeighted_le {m : ℕ} (U V : PeriodicWiener m) :
    ‖mulWeighted U V‖ ≤ 2 ^ m * ‖U‖ * ‖V‖ := by
  rw [norm_def]
  simp_rw [coeff_mulWeighted]
  exact norm_weighted_mul_le U V

/-- Continuous bilinear multiplication map
`PeriodicWiener m →L[ℝ] PeriodicWiener m →L[ℝ] PeriodicWiener m`. -/
def mulBilin (m : ℕ) : PeriodicWiener m →L[ℝ] PeriodicWiener m →L[ℝ] PeriodicWiener m :=
  LinearMap.mkContinuous₂
    { toFun := fun U ↦
        { toFun := fun V ↦ mulWeighted U V
          map_add' := fun V₁ V₂ ↦ ext_apply fun z ↦ by simp [mul_add]
          map_smul' := fun r V ↦ ext_apply fun z ↦ by simp [mul_left_comm] }
      map_add' := fun U₁ U₂ ↦ by ext V z; simp [add_mul]
      map_smul' := fun r U ↦ by ext V z; simp [mul_assoc] }
    (2 ^ m)
    (fun U V ↦ (norm_mulWeighted_le U V).trans_eq (by ring))

@[simp, grind =] theorem mulBilin_apply (m : ℕ) (U V : PeriodicWiener m) :
    mulBilin m U V = mulWeighted U V := (rfl)

/-- Multiplication on `PeriodicWiener 0` (`X`). -/
instance instMulZero : Mul (PeriodicWiener 0) := ⟨mulWeighted⟩

/-- Unit `1` on `PeriodicWiener 0` (`X`). -/
instance instOneZero : One (PeriodicWiener 0) := ⟨constMode 0 1⟩

@[simp, grind =] theorem coe_mul_zero (U V : PeriodicWiener 0) (z : ℝ) :
    (U * V) z = U z * V z := (rfl)

@[simp, grind =] theorem coe_one_zero (z : ℝ) : (1 : PeriodicWiener 0) z = 1 :=
  constMode_apply 0 1 z

/-- Pointwise multiplication on `PeriodicWiener 0` is submultiplicative:
`‖U₁ * U₂‖ ≤ ‖U₁‖ * ‖U₂‖`. -/
theorem lemma_one (U₁ U₂ : PeriodicWiener 0) : ‖U₁ * U₂‖ ≤ ‖U₁‖ * ‖U₂‖ := by
  change ‖mulWeighted U₁ U₂‖ ≤ ‖U₁‖ * ‖U₂‖
  simpa using norm_mulWeighted_le U₁ U₂

/-- Commutative Banach ring structure on `PeriodicWiener 0` under pointwise multiplication. -/
instance instNormedCommRingZero : NormedCommRing (PeriodicWiener 0) where
  __ := instNormedAddCommGroup
  __ := instMulZero
  __ := instOneZero
  mul_assoc U V W := ext_apply fun z ↦ by simp [mul_assoc]
  one_mul U := ext_apply fun z ↦ by simp
  mul_one U := ext_apply fun z ↦ by simp
  left_distrib U V W := ext_apply fun z ↦ by simp [left_distrib]
  right_distrib U V W := ext_apply fun z ↦ by simp [right_distrib]
  zero_mul U := ext_apply fun z ↦ by simp
  mul_zero U := ext_apply fun z ↦ by simp
  mul_comm U V := ext_apply fun z ↦ by simp [mul_comm]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := lemma_one

/-- Unit-norm property `‖(1 : PeriodicWiener 0)‖ = 1`. -/
instance instNormOneClassZero : NormOneClass (PeriodicWiener 0) where
  norm_one := by
    rw [norm_def, tsum_eq_single (0 : ℤ)]
    · change wienerWeight 0 0 * ‖coeff (constMode 0 1) 0‖ = 1
      simp
    · intro k hk
      change wienerWeight 0 k * ‖coeff (constMode 0 1) k‖ = 0
      simp [coeff_constMode, hk]

/-- Unital real commutative Banach algebra structure on `PeriodicWiener 0`. -/
instance instNormedAlgebraZero : NormedAlgebra ℝ (PeriodicWiener 0) :=
  { Algebra.ofModule
      (fun r U V ↦ ext_apply fun z ↦ by simp [mul_assoc])
      (fun r U V ↦ ext_apply fun z ↦ by simp [mul_left_comm]) with
    norm_smul_le := norm_smul_le }

end Multiplication

end Papers.arxiv_2401_14108.PeriodicWiener
