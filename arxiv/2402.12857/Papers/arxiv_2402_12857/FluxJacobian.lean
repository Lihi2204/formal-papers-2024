module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multi-Dimensional Conserved Variables, Flux Jacobian, and Characteristic Polynomial

This module formalizes the multi-dimensional conserved-to-primitive variable bijection, pressure
gradient, coordinate and directional fluxes, Fréchet flux Jacobian matrix, adapted orthonormal
frames, and characteristic determinant/polynomial from Appendix B of Kunik, Kolb, Müller, and
Thein (`arXiv:2402.12857v1`), under standard Lean axioms.

## Main declarations

* `conservedMomentum`, `conservedEnergy`, `multiDPrimitiveSpace`, `multiDConservedSpace`,
  `primToConserved`, `conservedPressure`, `conservedVelocity`, `multiDStateEquiv`: the
  multi-dimensional conserved state decomposition `w = (w̄, w_{d+1}) ∈ ℝ^{d+1}` and bijection
  between primitive states `{(p, u) : p > 0}` and conserved states `{w : ‖w̄‖ < w_{d+1}}`.
* `urePressureGrad`, `urePressureEnergyDeriv`, `hasFDerivAt_conservedPressure`,
  `deriv_conservedPressure_castSucc`, `deriv_conservedPressure_last`: Fréchet and partial
  derivatives of the ultra-relativistic pressure `p(w)` and primitive-variable identities.
* `coordFlux`, `normalFlux`, `fluxJacobianMatrix`, `ureFluxJacobian`, `hasFDerivAt_normalFlux`,
  `hasFDerivAt_ureNormalFlux`: coordinate and normal fluxes, the `(d + 1) × (d + 1)` flux
  Jacobian `A_{n̄}`, and verification that `fluxJacobianMatrix` is the Fréchet derivative of
  `normalFlux`.
* `IsAdaptedOrthonormalFrame`, `exists_adaptedOrthonormalFrame`, `eigenvalueZero`,
  `charPolyCoeffP`, `charPolyCoeffQ`, `charQuadratic`, `eigenvaluePlus`, `eigenvalueMinus`,
  `det_fluxJacobianMatrix_sub_smul`: adapted orthonormal frames `(t̄₁ = n̄, t̄₂, ..., t̄_d)`,
  frame invariance of `(p̄, q̄)`, and the characteristic determinant factorization
  `det(A_{n̄} - λ I) = (-1)^{d+1} (λ - λ₀)^{d-1} (λ² + p̄ λ + q̄)` for all `d ≥ 1`.

## Source correspondence

* `appendix.tex` `\eqref{eq:cons-var}`, `\eqref{eq:prim-var}` (lines 123–145, 880–912):
  `conservedMomentum`, `conservedEnergy`, `multiDPrimitiveSpace`, `multiDConservedSpace`,
  `primToConserved`, `conservedPressure`, `conservedVelocity`, `multiDStateEquiv`.
* `appendix.tex` `\eqref{eq:aux-pres-der-1}` (lines 913–954): `urePressureGrad`,
  `urePressureEnergyDeriv`, `hasFDerivAt_conservedPressure`, `deriv_conservedPressure_castSucc`,
  `deriv_conservedPressure_last`, `urePressureGrad_primToConserved`,
  `urePressureEnergyDeriv_primToConserved`.
* `appendix.tex` `\eqref{eq:flux-vec}`, `\eqref{eq:flux-normal}`, `\eqref{eq:flux-normal-jac}`
  (lines 125–183): `coordFlux`, `normalFlux`, `fluxJacobianMatrix`, `ureFluxJacobian`,
  `hasFDerivAt_normalFlux`, `deriv_normalFlux`, `hasFDerivAt_ureNormalFlux`.
* `appendix.tex` `\eqref{eq:charpol}` (lines 185–471): `IsAdaptedOrthonormalFrame`,
  `charPolyCoeffP`, `charPolyCoeffQ`, `charQuadratic`, `eigenvalueZero`, `eigenvaluePlus`,
  `eigenvalueMinus`, `det_fluxJacobianMatrix_sub_smul`,
  `det_fluxJacobianMatrix_sub_smul_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2402_12857

open Set
open scoped Matrix

private lemma inner_euclidean_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]

private lemma norm_euclidean_sq_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

private lemma hasDerivAt_update_pi {m : ℕ} (w : Fin m → ℝ) (α : Fin m) (s : ℝ) :
    HasDerivAt (Function.update w α) (Pi.single α 1) s := by
  refine (hasFDerivAt_update (𝕜 := ℝ) w s).hasDerivAt.congr_deriv ?_
  ext β; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]; split_ifs <;> simp

/-! ### 1. Multi-dimensional conserved and primitive state spaces -/

/-- Spatial momentum subvector `w̄ = (w₁, ..., w_d)` of `w = (w̄, w_{d+1}) ∈ ℝ^{d+1}`. -/
noncomputable def conservedMomentum {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ w i.castSucc)

lemma conservedMomentum_def {d : ℕ} :
    conservedMomentum (d := d) = fun w ↦ WithLp.toLp 2 (fun i : Fin d ↦ w i.castSucc) := by rfl

@[simp] lemma conservedMomentum_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (i : Fin d) :
    conservedMomentum w i = w i.castSucc := by rfl

/-- Energy component `w_{d+1}` of `w = (w̄, w_{d+1}) ∈ ℝ^{d+1}`. -/
def conservedEnergy {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ := w (Fin.last d)

lemma conservedEnergy_def {d : ℕ} : conservedEnergy (d := d) = fun w ↦ w (Fin.last d) := by rfl

@[simp] lemma conservedEnergy_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    conservedEnergy w = w (Fin.last d) := by rfl

theorem norm_conservedMomentum_sq {d : ℕ} (w : Fin (d + 1) → ℝ) :
    ‖conservedMomentum w‖ ^ 2 = ∑ i : Fin d, w i.castSucc ^ 2 :=
  norm_euclidean_sq_eq_sum (conservedMomentum w)

/-- Multi-dimensional primitive state space `{(p, u) ∈ ℝ × ℝ^d : p > 0}`. -/
def multiDPrimitiveSpace (d : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {q | 0 < q.1}

lemma multiDPrimitiveSpace_def (d : ℕ) :
    multiDPrimitiveSpace d = {q : ℝ × EuclideanSpace ℝ (Fin d) | 0 < q.1} := by rfl

@[simp] lemma mem_multiDPrimitiveSpace_iff {d : ℕ} {q : ℝ × EuclideanSpace ℝ (Fin d)} :
    q ∈ multiDPrimitiveSpace d ↔ 0 < q.1 := Iff.rfl

/-- Multi-dimensional physical conserved state space `{w ∈ ℝ^{d+1} : ‖w̄‖ < w_{d+1}}`. -/
def multiDConservedSpace (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {w | ‖conservedMomentum w‖ < conservedEnergy w}

lemma multiDConservedSpace_def (d : ℕ) :
    multiDConservedSpace d = {w : Fin (d + 1) → ℝ | ‖conservedMomentum w‖ < conservedEnergy w} :=
  by rfl

@[simp] lemma mem_multiDConservedSpace_iff {d : ℕ} {w : Fin (d + 1) → ℝ} :
    w ∈ multiDConservedSpace d ↔ ‖conservedMomentum w‖ < conservedEnergy w := Iff.rfl

/-- Primitive-to-conserved variable map `(p, u) ↦ (4 p u √(1 + ‖u‖²), p (3 + 4 ‖u‖²))`. -/
noncomputable def primToConserved {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ :=
  Fin.snoc (fun i : Fin d ↦ 4 * p * u i * Real.sqrt (1 + ‖u‖ ^ 2)) (p * (3 + 4 * ‖u‖ ^ 2))

lemma primToConserved_def {d : ℕ} :
    primToConserved (d := d) = fun p u ↦
      Fin.snoc (fun i : Fin d ↦ 4 * p * u i * Real.sqrt (1 + ‖u‖ ^ 2))
        (p * (3 + 4 * ‖u‖ ^ 2)) := by rfl

@[simp] lemma primToConserved_castSucc {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    primToConserved p u i.castSucc = 4 * p * u i * Real.sqrt (1 + ‖u‖ ^ 2) :=
  Fin.snoc_castSucc _ _ i

@[simp] lemma primToConserved_last {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    primToConserved p u (Fin.last d) = p * (3 + 4 * ‖u‖ ^ 2) :=
  Fin.snoc_last _ _

lemma conservedMomentum_primToConserved {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conservedMomentum (primToConserved p u) = (4 * p * Real.sqrt (1 + ‖u‖ ^ 2)) • u := by
  ext i; simp [mul_right_comm (4 * p) (u i)]

lemma conservedEnergy_primToConserved {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    conservedEnergy (primToConserved p u) = p * (3 + 4 * ‖u‖ ^ 2) := by simp

theorem primToConserved_castSucc_eq_momentumDensity {d : ℕ} (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    primToConserved p u i.castSucc = momentumDensity p u i := by simp

theorem conservedEnergy_primToConserved_eq_energyDensity {d : ℕ} (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    conservedEnergy (primToConserved p u) = energyDensity p u := by
  simp [energyDensity_apply]; ring

/-- Ultra-relativistic equation of state `p(w) = (√(4 w_{d+1}² - 3 ‖w̄‖²) - w_{d+1}) / 3`. -/
noncomputable def conservedPressure {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  (Real.sqrt (4 * conservedEnergy w ^ 2 - 3 * ‖conservedMomentum w‖ ^ 2) - conservedEnergy w) / 3

lemma conservedPressure_def {d : ℕ} :
    conservedPressure (d := d) = fun w ↦
      (Real.sqrt (4 * conservedEnergy w ^ 2 - 3 * ‖conservedMomentum w‖ ^ 2) -
        conservedEnergy w) / 3 := by rfl

@[simp] lemma conservedPressure_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    conservedPressure w =
      (Real.sqrt (4 * conservedEnergy w ^ 2 - 3 * ‖conservedMomentum w‖ ^ 2) -
        conservedEnergy w) / 3 := by rfl

theorem conservedPressure_eq_invStatePressure {d : ℕ} (w : Fin (d + 1) → ℝ) :
    conservedPressure w = invStatePressure (conservedEnergy w) ‖conservedMomentum w‖ := by
  rw [conservedPressure_apply, invStatePressure_apply]

/-- Spatial four-velocity `u_i = w_i / √(4 p (w_{d+1} + p))` recovered from `w`. -/
noncomputable def conservedVelocity {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    w i.castSucc / Real.sqrt (4 * conservedPressure w * (conservedEnergy w + conservedPressure w))

lemma conservedVelocity_def {d : ℕ} :
    conservedVelocity (d := d) = fun w ↦ WithLp.toLp 2 fun i : Fin d ↦
      w i.castSucc /
        Real.sqrt (4 * conservedPressure w * (conservedEnergy w + conservedPressure w)) := by rfl

@[simp] lemma conservedVelocity_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (i : Fin d) :
    conservedVelocity w i = w i.castSucc /
      Real.sqrt (4 * conservedPressure w * (conservedEnergy w + conservedPressure w)) := by rfl

/-- Conserved-to-primitive map `w ↦ (p(w), u(w))`. -/
noncomputable def conservedToPrim {d : ℕ} (w : Fin (d + 1) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) := (conservedPressure w, conservedVelocity w)

lemma conservedToPrim_def {d : ℕ} :
    conservedToPrim (d := d) = fun w ↦ (conservedPressure w, conservedVelocity w) := by rfl

@[simp] lemma conservedToPrim_fst {d : ℕ} (w : Fin (d + 1) → ℝ) :
    (conservedToPrim w).1 = conservedPressure w := by rfl

@[simp] lemma conservedToPrim_snd {d : ℕ} (w : Fin (d + 1) → ℝ) :
    (conservedToPrim w).2 = conservedVelocity w := by rfl

private lemma abs_norm_conservedMomentum_lt {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) : |‖conservedMomentum w‖| < conservedEnergy w := by
  rw [abs_of_nonneg (norm_nonneg _)]; exact mem_multiDConservedSpace_iff.mp hw

theorem conservedEnergy_pos {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ multiDConservedSpace d) :
    0 < conservedEnergy w :=
  (norm_nonneg (conservedMomentum w)).trans_lt (mem_multiDConservedSpace_iff.mp hw)

theorem conservedDiscriminant_pos {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ multiDConservedSpace d) :
    0 < 4 * conservedEnergy w ^ 2 - 3 * ‖conservedMomentum w‖ ^ 2 :=
  four_sq_sub_three_sq_pos (abs_norm_conservedMomentum_lt hw)

theorem conservedPressure_pos {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ multiDConservedSpace d) :
    0 < conservedPressure w := by
  rw [conservedPressure_eq_invStatePressure]
  exact invStatePressure_pos (abs_norm_conservedMomentum_lt hw)

theorem conservedEnergy_add_conservedPressure_pos {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) : 0 < conservedEnergy w + conservedPressure w :=
  add_pos (conservedEnergy_pos hw) (conservedPressure_pos hw)

theorem conservedEnergy_add_three_conservedPressure_pos {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) : 0 < conservedEnergy w + 3 * conservedPressure w := by
  linarith [conservedEnergy_pos hw, conservedPressure_pos hw]

theorem sqrt_conservedDiscriminant_eq {d : ℕ} (w : Fin (d + 1) → ℝ) :
    Real.sqrt (4 * conservedEnergy w ^ 2 - 3 * ‖conservedMomentum w‖ ^ 2) =
      conservedEnergy w + 3 * conservedPressure w := by rw [conservedPressure_apply]; ring

theorem primToConserved_mem_multiDConservedSpace {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : primToConserved p u ∈ multiDConservedSpace d := by
  rw [mem_multiDConservedSpace_iff, conservedMomentum_primToConserved,
    conservedEnergy_primToConserved, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hmem := stateTransform_mem_transformedStateSpace (p := p) (u := ‖u‖) hp
  rw [mem_transformedStateSpace_iff, stateTransform_fst, stateTransform_snd,
    abs_of_nonneg (by positivity)] at hmem
  linarith

theorem conservedToPrim_mem_multiDPrimitiveSpace {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) : conservedToPrim w ∈ multiDPrimitiveSpace d :=
  mem_multiDPrimitiveSpace_iff.mpr (conservedPressure_pos hw)

theorem conservedPressure_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : conservedPressure (primToConserved p u) = p := by
  rw [conservedPressure_eq_invStatePressure, conservedEnergy_primToConserved,
    conservedMomentum_primToConserved, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := congrArg Prod.fst (invStateTransform_stateTransform (p := p) (u := ‖u‖) hp)
  rw [invStateTransform_fst, stateTransform_fst, stateTransform_snd] at h
  rwa [show 4 * p * Real.sqrt (1 + ‖u‖ ^ 2) * ‖u‖ = 4 * p * ‖u‖ * Real.sqrt (1 + ‖u‖ ^ 2) by ring]

theorem conservedVelocity_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : conservedVelocity (primToConserved p u) = u := by
  ext i
  rw [conservedVelocity_apply, conservedPressure_primToConserved hp, primToConserved_castSucc,
    conservedEnergy_primToConserved]
  have hden : Real.sqrt (4 * p * (p * (3 + 4 * ‖u‖ ^ 2) + p)) =
      4 * p * Real.sqrt (1 + ‖u‖ ^ 2) := by
    rw [show 4 * p * (p * (3 + 4 * ‖u‖ ^ 2) + p) = (4 * p) ^ 2 * (1 + ‖u‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hne : 4 * p * Real.sqrt (1 + ‖u‖ ^ 2) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hden]; field_simp [hne]

theorem conservedToPrim_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : conservedToPrim (primToConserved p u) = (p, u) :=
  Prod.ext (conservedPressure_primToConserved hp u) (conservedVelocity_primToConserved hp u)

theorem primToConserved_conserved {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) :
    primToConserved (conservedPressure w) (conservedVelocity w) = w := by
  set p := conservedPressure w; set a := conservedEnergy w; set b := ‖conservedMomentum w‖
  have hp : 0 < p := conservedPressure_pos hw
  have hap : 0 < a + p := conservedEnergy_add_conservedPressure_pos hw
  have hsq_disc : (a + 3 * p) ^ 2 = 4 * a ^ 2 - 3 * b ^ 2 := by
    rw [← sqrt_conservedDiscriminant_eq w, Real.sq_sqrt (conservedDiscriminant_pos hw).le]
  have hb2 : b ^ 2 = (a + p) * (a - 3 * p) := by linarith
  have hu2 : ‖conservedVelocity w‖ ^ 2 = b ^ 2 / (4 * p * (a + p)) := by
    have hsmul : conservedVelocity w = (1 / Real.sqrt (4 * p * (a + p))) • conservedMomentum w := by
      ext i; simp [conservedVelocity_apply, p, a, div_eq_inv_mul]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity), one_div_mul_eq_div, mul_comm, div_eq_mul_inv]
  have h1u2 : 1 + ‖conservedVelocity w‖ ^ 2 = (a + p) / (4 * p) := by
    rw [hu2, hb2]; field_simp [hp.ne', hap.ne']; ring
  funext α; refine Fin.lastCases ?_ (fun i ↦ ?_) α
  · rw [primToConserved_last, hu2, hb2]
    change p * (3 + 4 * ((a + p) * (a - 3 * p) / (4 * p * (a + p)))) = a
    field_simp [hp.ne', hap.ne']; ring
  · rw [primToConserved_castSucc, conservedVelocity_apply, h1u2]
    change 4 * p * (w i.castSucc / Real.sqrt (4 * p * (a + p))) *
      Real.sqrt ((a + p) / (4 * p)) = w i.castSucc
    have hs1 : Real.sqrt (4 * p * (a + p)) = 2 * Real.sqrt p * Real.sqrt (a + p) := by
      rw [show (4 * p * (a + p) : ℝ) = (2 ^ 2 * p) * (a + p) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt ((a + p) / (4 * p)) = Real.sqrt (a + p) / (2 * Real.sqrt p) := by
      rw [Real.sqrt_div hap.le, show (4 * p : ℝ) = 2 ^ 2 * p by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hsap : Real.sqrt (a + p) ≠ 0 := (Real.sqrt_pos.mpr hap).ne'
    rw [hs1, hs2]; field_simp [hsp, hsap]; rw [Real.sq_sqrt hp.le]; ring

/-- Bijection between primitive states `{(p, u) : p > 0}` and conserved states
`{w : ‖w̄‖ < w_{d+1}}`. -/
noncomputable def multiDStateEquiv (d : ℕ) :
    multiDPrimitiveSpace d ≃ multiDConservedSpace d where
  toFun q := ⟨primToConserved q.1.1 q.1.2,
    primToConserved_mem_multiDConservedSpace (mem_multiDPrimitiveSpace_iff.mp q.2) q.1.2⟩
  invFun w := ⟨conservedToPrim w.1, conservedToPrim_mem_multiDPrimitiveSpace w.2⟩
  left_inv q := Subtype.ext
    (conservedToPrim_primToConserved (mem_multiDPrimitiveSpace_iff.mp q.2) q.1.2)
  right_inv w := Subtype.ext (primToConserved_conserved w.2)

lemma multiDStateEquiv_def (d : ℕ) :
    (multiDStateEquiv d : multiDPrimitiveSpace d → multiDConservedSpace d) = fun q ↦
      ⟨primToConserved q.1.1 q.1.2,
        primToConserved_mem_multiDConservedSpace (mem_multiDPrimitiveSpace_iff.mp q.2) q.1.2⟩ :=
  by rfl

@[simp] lemma multiDStateEquiv_apply_coe {d : ℕ} (q : multiDPrimitiveSpace d) :
    (multiDStateEquiv d q : Fin (d + 1) → ℝ) = primToConserved q.1.1 q.1.2 := by rfl

@[simp] lemma multiDStateEquiv_symm_apply_coe {d : ℕ} (w : multiDConservedSpace d) :
    ((multiDStateEquiv d).symm w : ℝ × EuclideanSpace ℝ (Fin d)) = conservedToPrim w.1 := by rfl

/-! ### 2. Pressure partial derivatives and Fréchet gradient -/

/-- Momentum gradient `∇_{w̄} p(w) = -w̄ / (w_{d+1} + 3 p(w))` of the ultra-relativistic EOS. -/
noncomputable def urePressureGrad {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ -w j.castSucc / (conservedEnergy w + 3 * conservedPressure w)

lemma urePressureGrad_def {d : ℕ} :
    urePressureGrad (d := d) = fun w ↦ WithLp.toLp 2 fun j : Fin d ↦
      -w j.castSucc / (conservedEnergy w + 3 * conservedPressure w) := by rfl

@[simp] lemma urePressureGrad_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (j : Fin d) :
    urePressureGrad w j = -w j.castSucc / (conservedEnergy w + 3 * conservedPressure w) := by rfl

/-- Energy derivative `∂_{w_{d+1}} p(w) = (w_{d+1} - p(w)) / (w_{d+1} + 3 p(w))` of the EOS. -/
noncomputable def urePressureEnergyDeriv {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  (conservedEnergy w - conservedPressure w) / (conservedEnergy w + 3 * conservedPressure w)

lemma urePressureEnergyDeriv_def {d : ℕ} :
    urePressureEnergyDeriv (d := d) = fun w ↦
      (conservedEnergy w - conservedPressure w) /
        (conservedEnergy w + 3 * conservedPressure w) := by rfl

@[simp] lemma urePressureEnergyDeriv_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    urePressureEnergyDeriv w = (conservedEnergy w - conservedPressure w) /
      (conservedEnergy w + 3 * conservedPressure w) := by rfl

private lemma hasFDerivAt_coord_sq {m : ℕ} (w : Fin m → ℝ) (α : Fin m) :
    HasFDerivAt (fun y : Fin m → ℝ ↦ y α ^ 2)
      ((2 * w α) • ContinuousLinearMap.proj (R := ℝ) α) w := by
  let L : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) α
  have hp : HasFDerivAt (fun y : Fin m → ℝ ↦ y α) L w := L.hasFDerivAt
  refine ((hp.fun_mul hp).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ sq (y α))
  ext δ; simp [L, two_mul]; ring

/-- Fréchet derivative of `conservedPressure` on `multiDConservedSpace d`. -/
theorem hasFDerivAt_conservedPressure {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) :
    HasFDerivAt conservedPressure
      ((∑ j : Fin d, urePressureGrad w j • ContinuousLinearMap.proj (R := ℝ) j.castSucc) +
        urePressureEnergyDeriv w • ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) w := by
  have hdisc_pos := conservedDiscriminant_pos hw
  have hden_pos := conservedEnergy_add_three_conservedPressure_pos hw
  have hsum_sq : HasFDerivAt (fun y : Fin (d + 1) → ℝ ↦ ∑ j : Fin d, y j.castSucc ^ 2)
      (∑ j : Fin d, (2 * w j.castSucc) • ContinuousLinearMap.proj (R := ℝ) j.castSucc) w :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_coord_sq w j.castSucc
  have hdisc := ((hasFDerivAt_coord_sq w (Fin.last d)).const_mul 4).fun_sub (hsum_sq.const_mul 3)
  have hdisc_val : 4 * w (Fin.last d) ^ 2 - 3 * (∑ j : Fin d, w j.castSucc ^ 2) =
      4 * conservedEnergy w ^ 2 - 3 * ‖conservedMomentum w‖ ^ 2 := by
    rw [conservedEnergy_apply, norm_conservedMomentum_sq]
  let Llast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (Fin.last d)
  have hsqrt := hdisc.sqrt (by rw [hdisc_val]; exact hdisc_pos.ne')
  have hp_raw := (hsqrt.fun_sub Llast.hasFDerivAt).const_mul (1 / 3 : ℝ)
  refine (hp_raw.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · ext δ
    simp only [Llast, add_apply, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum, urePressureGrad_apply, urePressureEnergyDeriv_apply]
    rw [← Finset.mul_sum, hdisc_val, sqrt_conservedDiscriminant_eq w, ← conservedEnergy_apply w]
    have hne : conservedEnergy w + 3 * conservedPressure w ≠ 0 := hden_pos.ne'
    have hsum_rew : (∑ j : Fin d, -w j.castSucc / (conservedEnergy w + 3 * conservedPressure w) *
        δ j.castSucc) = -(∑ j : Fin d, 3 * (2 * w j.castSucc * δ j.castSucc)) /
          (6 * (conservedEnergy w + 3 * conservedPressure w)) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hne]; ring
    rw [hsum_rew]; field_simp [hne]; ring
  · dsimp only [Llast, ContinuousLinearMap.proj_apply]
    rw [conservedPressure_apply, conservedEnergy_apply, norm_conservedMomentum_sq]; ring

/-- Partial derivative `∂_{w_j} p(w) = -w_j / (w_{d+1} + 3 p(w))` for `j : Fin d`. -/
theorem deriv_conservedPressure_castSucc {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) (j : Fin d) :
    deriv (fun s ↦ conservedPressure (Function.update w j.castSucc s)) (w j.castSucc) =
      -w j.castSucc / (conservedEnergy w + 3 * conservedPressure w) := by
  have hcomp := HasFDerivAt.comp_hasDerivAt (w j.castSucc)
    (by rw [Function.update_eq_self]; exact hasFDerivAt_conservedPressure hw)
    (hasDerivAt_update_pi w j.castSucc (w j.castSucc))
  change deriv (conservedPressure ∘ Function.update w j.castSucc) (w j.castSucc) = _
  rw [hcomp.deriv]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm, mul_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne (Fin.castSucc_inj.not.mpr hij)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Partial derivative `∂_{w_{d+1}} p(w) = (w_{d+1} - p(w)) / (w_{d+1} + 3 p(w))`. -/
theorem deriv_conservedPressure_last {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ multiDConservedSpace d) :
    deriv (fun s ↦ conservedPressure (Function.update w (Fin.last d) s)) (w (Fin.last d)) =
      (conservedEnergy w - conservedPressure w) /
        (conservedEnergy w + 3 * conservedPressure w) := by
  have hcomp := HasFDerivAt.comp_hasDerivAt (w (Fin.last d))
    (by rw [Function.update_eq_self]; exact hasFDerivAt_conservedPressure hw)
    (hasDerivAt_update_pi w (Fin.last d) (w (Fin.last d)))
  change deriv (conservedPressure ∘ Function.update w (Fin.last d)) (w (Fin.last d)) = _
  rw [hcomp.deriv]; simp

/-- Primitive-variable representation `∇_{w̄} p = -(2 √(1 + ‖u‖²) / (3 + 2 ‖u‖²)) u`. -/
theorem urePressureGrad_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    urePressureGrad (primToConserved p u) =
      -(2 * Real.sqrt (1 + ‖u‖ ^ 2) / (3 + 2 * ‖u‖ ^ 2)) • u := by
  ext j
  rw [urePressureGrad_apply, primToConserved_castSucc, conservedEnergy_primToConserved,
    conservedPressure_primToConserved hp, PiLp.smul_apply, smul_eq_mul]
  have hden : 3 + 2 * ‖u‖ ^ 2 ≠ 0 := by positivity
  have hden2 : p * (3 + 4 * ‖u‖ ^ 2) + 3 * p ≠ 0 := by positivity
  field_simp [hden, hp.ne', hden2]; ring

/-- Primitive-variable representation `∂_{w_{d+1}} p = (1 + 2 ‖u‖²) / (3 + 2 ‖u‖²)`. -/
theorem urePressureEnergyDeriv_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    urePressureEnergyDeriv (primToConserved p u) = (1 + 2 * ‖u‖ ^ 2) / (3 + 2 * ‖u‖ ^ 2) := by
  rw [urePressureEnergyDeriv_apply, conservedEnergy_primToConserved,
    conservedPressure_primToConserved hp]
  have hden : 3 + 2 * ‖u‖ ^ 2 ≠ 0 := by positivity
  have hden2 : p * (3 + 4 * ‖u‖ ^ 2) + 3 * p ≠ 0 := by positivity
  field_simp [hden, hden2]; ring

/-! ### 3. Coordinate flux, normal flux, and Fréchet Jacobian matrix -/

/-- Flux vector `f_k(w) ∈ ℝ^{d+1}` in coordinate direction `k : Fin d` for pressure law `pFn`. -/
noncomputable def coordFlux {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ) (k : Fin d)
    (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun i : Fin d ↦
    (if i = k then pFn w else 0) + w i.castSucc * w k.castSucc / (conservedEnergy w + pFn w))
    (w k.castSucc)

lemma coordFlux_def {d : ℕ} :
    coordFlux (d := d) = fun pFn k w ↦ Fin.snoc (fun i : Fin d ↦
      (if i = k then pFn w else 0) + w i.castSucc * w k.castSucc / (conservedEnergy w + pFn w))
      (w k.castSucc) := by rfl

@[simp] lemma coordFlux_castSucc {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ) (k : Fin d)
    (w : Fin (d + 1) → ℝ) (i : Fin d) :
    coordFlux pFn k w i.castSucc =
      (if i = k then pFn w else 0) + w i.castSucc * w k.castSucc / (conservedEnergy w + pFn w) :=
  Fin.snoc_castSucc _ _ i

@[simp] lemma coordFlux_last {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ) (k : Fin d)
    (w : Fin (d + 1) → ℝ) : coordFlux pFn k w (Fin.last d) = w k.castSucc :=
  Fin.snoc_last _ _

theorem coordFlux_primToConserved_castSucc {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) (k i : Fin d) :
    coordFlux conservedPressure k (primToConserved p u) i.castSucc = momentumFlux p u i k := by
  rw [coordFlux_castSucc, conservedPressure_primToConserved hp, primToConserved_castSucc,
    primToConserved_castSucc, conservedEnergy_primToConserved, momentumFlux_apply]
  congr 1
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2) = 1 + ‖u‖ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hden : p * (3 + 4 * ‖u‖ ^ 2) + p = 4 * p * (1 + ‖u‖ ^ 2) := by ring
  have hnum : (4 * p * u i * Real.sqrt (1 + ‖u‖ ^ 2)) * (4 * p * u k * Real.sqrt (1 + ‖u‖ ^ 2)) =
      (4 * p * u i * u k) * (4 * p * (1 + ‖u‖ ^ 2)) := by
    calc (4 * p * u i * Real.sqrt (1 + ‖u‖ ^ 2)) * (4 * p * u k * Real.sqrt (1 + ‖u‖ ^ 2))
        = 16 * p ^ 2 * u i * u k * (Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2)) := by ring
      _ = 16 * p ^ 2 * u i * u k * (1 + ‖u‖ ^ 2) := by rw [hsq]
      _ = (4 * p * u i * u k) * (4 * p * (1 + ‖u‖ ^ 2)) := by ring
  rw [hden, hnum, mul_div_cancel_right₀ _ (by positivity)]

theorem coordFlux_primToConserved_last {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    coordFlux conservedPressure k (primToConserved p u) (Fin.last d) = energyFlux p u k := by
  simp [energyFlux_apply]

/-- Directional flux `f_{n̄}(w) = ∑_{k=1}^d n_k f_k(w)` along `n ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def normalFlux {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  ∑ k : Fin d, n k • coordFlux pFn k w

lemma normalFlux_def {d : ℕ} :
    normalFlux (d := d) = fun pFn n w ↦ ∑ k : Fin d, n k • coordFlux pFn k w := by rfl

@[simp] lemma normalFlux_apply {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ) (n : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) (α : Fin (d + 1)) :
    normalFlux pFn n w α = ∑ k : Fin d, n k * coordFlux pFn k w α := by simp [normalFlux]

theorem normalFlux_castSucc {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ) (i : Fin d) :
    normalFlux pFn n w i.castSucc = n i * pFn w +
      w i.castSucc * inner ℝ n (conservedMomentum w) / (conservedEnergy w + pFn w) := by
  rw [normalFlux_apply, inner_euclidean_eq_sum]
  simp only [coordFlux_castSucc, conservedMomentum_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem normalFlux_last {d : ℕ} (pFn : (Fin (d + 1) → ℝ) → ℝ) (n : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) :
    normalFlux pFn n w (Fin.last d) = inner ℝ n (conservedMomentum w) := by
  rw [normalFlux_apply, inner_euclidean_eq_sum]; simp

/-- The `(d + 1) × (d + 1)` normal flux Jacobian matrix `A_{n̄} = [[Ā, ā], [n̄^T, 0]]`. -/
noncomputable def fluxJacobianMatrix {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun α β ↦
    Fin.lastCases (Fin.lastCases 0 (fun j ↦ n j) β)
      (fun i ↦ Fin.lastCases
        (dpE * n i - (1 + dpE) / (conservedEnergy w + p) ^ 2 *
          inner ℝ n (conservedMomentum w) * w i.castSucc)
        (fun j ↦ n i * gradP j +
          (if i = j then inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) else 0) +
          w i.castSucc * n j / (conservedEnergy w + p) -
          inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
            w i.castSucc * gradP j) β) α

lemma fluxJacobianMatrix_def {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) :
    fluxJacobianMatrix n gradP dpE w p = Matrix.of fun α β ↦
      Fin.lastCases (Fin.lastCases 0 (fun j ↦ n j) β)
        (fun i ↦ Fin.lastCases
          (dpE * n i - (1 + dpE) / (conservedEnergy w + p) ^ 2 *
            inner ℝ n (conservedMomentum w) * w i.castSucc)
          (fun j ↦ n i * gradP j +
            (if i = j then inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) else 0) +
            w i.castSucc * n j / (conservedEnergy w + p) -
            inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
              w i.castSucc * gradP j) β) α := by rfl

@[simp] lemma fluxJacobianMatrix_castSucc_castSucc {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d))
    (dpE : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) (i j : Fin d) :
    fluxJacobianMatrix n gradP dpE w p i.castSucc j.castSucc =
      n i * gradP j +
        (if i = j then inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) else 0) +
        w i.castSucc * n j / (conservedEnergy w + p) -
        inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
          w i.castSucc * gradP j := by simp [fluxJacobianMatrix]

@[simp] lemma fluxJacobianMatrix_castSucc_last {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d))
    (dpE : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) (i : Fin d) :
    fluxJacobianMatrix n gradP dpE w p i.castSucc (Fin.last d) =
      dpE * n i - (1 + dpE) / (conservedEnergy w + p) ^ 2 *
        inner ℝ n (conservedMomentum w) * w i.castSucc := by simp [fluxJacobianMatrix]

@[simp] lemma fluxJacobianMatrix_last_castSucc {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d))
    (dpE : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) (j : Fin d) :
    fluxJacobianMatrix n gradP dpE w p (Fin.last d) j.castSucc = n j := by
  simp [fluxJacobianMatrix]

@[simp] lemma fluxJacobianMatrix_last_last {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) :
    fluxJacobianMatrix n gradP dpE w p (Fin.last d) (Fin.last d) = 0 := by
  simp [fluxJacobianMatrix]

/-- Normal flux Jacobian specialized to the ultra-relativistic EOS `p(w)`. -/
noncomputable def ureFluxJacobian {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fluxJacobianMatrix n (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w)

lemma ureFluxJacobian_def {d : ℕ} :
    ureFluxJacobian (d := d) = fun n w ↦
      fluxJacobianMatrix n (urePressureGrad w) (urePressureEnergyDeriv w) w
        (conservedPressure w) := by rfl

theorem ureFluxJacobian_eq {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ) :
    ureFluxJacobian n w = fluxJacobianMatrix n (urePressureGrad w) (urePressureEnergyDeriv w) w
      (conservedPressure w) := by rfl

@[simp] lemma ureFluxJacobian_apply {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ)
    (α β : Fin (d + 1)) : ureFluxJacobian n w α β =
      fluxJacobianMatrix n (urePressureGrad w) (urePressureEnergyDeriv w) w
        (conservedPressure w) α β := by rfl

/-- Continuous linear map on `ℝ^m` induced by left multiplication by `M`. -/
noncomputable def matrixCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun α ↦ ∑ β : Fin m, M α β • ContinuousLinearMap.proj (R := ℝ) β

lemma matrixCLM_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixCLM M = ContinuousLinearMap.pi fun α ↦
      ∑ β : Fin m, M α β • ContinuousLinearMap.proj (R := ℝ) β := by rfl

@[simp] lemma matrixCLM_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    matrixCLM M v = M *ᵥ v := by ext α; simp [matrixCLM, Matrix.mulVec, dotProduct]

/-- `fluxJacobianMatrix` represents the Fréchet derivative of `normalFlux pFn n` at `w`. -/
theorem hasFDerivAt_normalFlux {d : ℕ} {pFn : (Fin (d + 1) → ℝ) → ℝ}
    {gradP : EuclideanSpace ℝ (Fin d)} {dpE : ℝ} {w : Fin (d + 1) → ℝ}
    (n : EuclideanSpace ℝ (Fin d))
    (hp : HasFDerivAt pFn
      ((∑ j : Fin d, gradP j • ContinuousLinearMap.proj (R := ℝ) j.castSucc) +
        dpE • ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) w)
    (hden : conservedEnergy w + pFn w ≠ 0) :
    HasFDerivAt (normalFlux pFn n)
      (matrixCLM (fluxJacobianMatrix n gradP dpE w (pFn w))) w := by
  rw [matrixCLM_def, hasFDerivAt_pi]
  have hwn : HasFDerivAt (fun y : Fin (d + 1) → ℝ ↦ inner ℝ n (conservedMomentum y))
      (∑ j : Fin d,
        n j • (ContinuousLinearMap.proj (R := ℝ) j.castSucc : (Fin (d + 1) → ℝ) →L[ℝ] ℝ)) w := by
    have hlin : HasFDerivAt (fun y : Fin (d + 1) → ℝ ↦ ∑ j : Fin d, n j * y j.castSucc)
        (∑ j : Fin d,
          n j • (ContinuousLinearMap.proj (R := ℝ) j.castSucc : (Fin (d + 1) → ℝ) →L[ℝ] ℝ)) w :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        let Lj : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j.castSucc
        exact Lj.hasFDerivAt.const_mul (n j)
    exact hlin.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [inner_euclidean_eq_sum])
  refine Fin.lastCases ?_ (fun i ↦ ?_)
  · have hfun : (fun y : Fin (d + 1) → ℝ ↦ normalFlux pFn n y (Fin.last d)) =
        fun y ↦ inner ℝ n (conservedMomentum y) := funext (normalFlux_last pFn n)
    rw [hfun]; refine hwn.congr_fderiv ?_; ext δ; simp [Fin.sum_univ_castSucc]
  · let Li : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i.castSucc
    let Llast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (Fin.last d)
    have hdenom : HasFDerivAt (fun y : Fin (d + 1) → ℝ ↦ conservedEnergy y + pFn y)
        (Llast + ((∑ j : Fin d, gradP j • ContinuousLinearMap.proj (R := ℝ) j.castSucc) +
          dpE • Llast)) w := Llast.hasFDerivAt.fun_add hp
    have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt w hdenom
    have hquot := (hp.const_mul (n i)).fun_add ((Li.hasFDerivAt.fun_mul hwn).fun_mul hinv)
    refine (hquot.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    · ext δ
      simp only [Li, Llast, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
        Fin.sum_univ_castSucc, fluxJacobianMatrix_castSucc_castSucc,
        fluxJacobianMatrix_castSucc_last, smul_eq_mul, Function.comp_apply]
      set wn := inner ℝ n (conservedMomentum w); set h := conservedEnergy w + pFn w
      have hite : (∑ x : Fin d, (if i = x then wn / h else 0) * δ x.castSucc) =
          δ i.castSucc * (wn / h) := by
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsplit : (∑ x : Fin d, (n i * gradP x + (if i = x then wn / h else 0) +
          w i.castSucc * n x / h - wn / h ^ 2 * w i.castSucc * gradP x) * δ x.castSucc) =
          (∑ x : Fin d, n i * (gradP x * δ x.castSucc)) + δ i.castSucc * (wn / h) +
            (∑ x : Fin d, w i.castSucc * (n x * δ x.castSucc) / h) -
            (∑ x : Fin d, wn / h ^ 2 * w i.castSucc * (gradP x * δ x.castSucc)) := by
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hite]
        congr 1
        · congr 1
          · congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
          · exact Finset.sum_congr rfl fun x _ ↦ by ring
        · exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsplit, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
      field_simp [hden]; ring
    · dsimp only [Li, ContinuousLinearMap.proj_apply, Function.comp_apply]
      rw [normalFlux_castSucc, div_eq_mul_inv]

/-- `DifferentiableAt` formulation of `hasFDerivAt_normalFlux`. -/
theorem hasFDerivAt_normalFlux_of_differentiableAt {d : ℕ} {pFn : (Fin (d + 1) → ℝ) → ℝ}
    {w : Fin (d + 1) → ℝ} (n : EuclideanSpace ℝ (Fin d))
    (hp : DifferentiableAt ℝ pFn w) (hden : conservedEnergy w + pFn w ≠ 0) :
    HasFDerivAt (normalFlux pFn n)
      (matrixCLM (fluxJacobianMatrix n
        (WithLp.toLp 2 fun j : Fin d ↦ fderiv ℝ pFn w (Pi.single j.castSucc 1))
        (fderiv ℝ pFn w (Pi.single (Fin.last d) 1)) w (pFn w))) w := by
  refine hasFDerivAt_normalFlux n (hp.hasFDerivAt.congr_fderiv ?_) hden
  ext δ
  have hδ : δ = ∑ α : Fin (d + 1), δ α • Pi.single α (1 : ℝ) := by
    ext α; rw [Finset.sum_apply, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [Pi.single_eq_of_ne (Ne.symm hβα)]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  conv_lhs => rw [hδ]
  rw [map_sum]; simp [Fin.sum_univ_castSucc, mul_comm]

/-- Coordinate partial derivatives of `normalFlux` equal the entries of `fluxJacobianMatrix`. -/
theorem deriv_normalFlux {d : ℕ} {pFn : (Fin (d + 1) → ℝ) → ℝ}
    {gradP : EuclideanSpace ℝ (Fin d)} {dpE : ℝ} {w : Fin (d + 1) → ℝ}
    (n : EuclideanSpace ℝ (Fin d))
    (hp : HasFDerivAt pFn
      ((∑ j : Fin d, gradP j • ContinuousLinearMap.proj (R := ℝ) j.castSucc) +
        dpE • ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) w)
    (hden : conservedEnergy w + pFn w ≠ 0) (α β : Fin (d + 1)) :
    deriv (fun s ↦ normalFlux pFn n (Function.update w β s) α) (w β) =
      fluxJacobianMatrix n gradP dpE w (pFn w) α β := by
  have hmain := hasFDerivAt_normalFlux n hp hden
  rw [matrixCLM_def, hasFDerivAt_pi] at hmain
  have hcomp := HasFDerivAt.comp_hasDerivAt (w β)
    (by rw [Function.update_eq_self]; exact hmain α) (hasDerivAt_update_pi w β (w β))
  change deriv ((fun x ↦ normalFlux pFn n x α) ∘ Function.update w β) (w β) = _
  rw [hcomp.deriv]; simp [Pi.single_apply]

/-- On `multiDConservedSpace d`, `ureFluxJacobian n w` is the Fréchet derivative of
`normalFlux conservedPressure n`. -/
theorem hasFDerivAt_ureNormalFlux {d : ℕ} {w : Fin (d + 1) → ℝ}
    (n : EuclideanSpace ℝ (Fin d)) (hw : w ∈ multiDConservedSpace d) :
    HasFDerivAt (normalFlux conservedPressure n) (matrixCLM (ureFluxJacobian n w)) w :=
  hasFDerivAt_normalFlux n (hasFDerivAt_conservedPressure hw)
    (conservedEnergy_add_conservedPressure_pos hw).ne'

theorem deriv_ureNormalFlux {d : ℕ} {w : Fin (d + 1) → ℝ} (n : EuclideanSpace ℝ (Fin d))
    (hw : w ∈ multiDConservedSpace d) (α β : Fin (d + 1)) :
    deriv (fun s ↦ normalFlux conservedPressure n (Function.update w β s) α) (w β) =
      ureFluxJacobian n w α β :=
  deriv_normalFlux n (hasFDerivAt_conservedPressure hw)
    (conservedEnergy_add_conservedPressure_pos hw).ne' α β

/-! ### 4. Adapted orthonormal frames and characteristic polynomial -/

/-- Column vector `t̄_j ∈ EuclideanSpace ℝ (Fin d)` of a `d × d` frame matrix `T`. -/
noncomputable def frameVec {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ T i j)

lemma frameVec_def {d : ℕ} :
    frameVec (d := d) = fun T j ↦ WithLp.toLp 2 (fun i : Fin d ↦ T i j) := by rfl

@[simp] lemma frameVec_apply {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j i : Fin d) :
    frameVec T j i = T i j := by rfl

/-- An orthogonal `d × d` matrix `T` (`T * Tᵀ = 1`) whose first column `t̄₁` equals `n`. -/
def IsAdaptedOrthonormalFrame {d : ℕ} [NeZero d] (n : EuclideanSpace ℝ (Fin d))
    (T : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  T * T.transpose = 1 ∧ ∀ i : Fin d, T i 0 = n i

lemma isAdaptedOrthonormalFrame_def {d : ℕ} [NeZero d] (n : EuclideanSpace ℝ (Fin d))
    (T : Matrix (Fin d) (Fin d) ℝ) :
    IsAdaptedOrthonormalFrame n T = (T * T.transpose = 1 ∧ ∀ i : Fin d, T i 0 = n i) := by rfl

@[simp] lemma isAdaptedOrthonormalFrame_iff {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)}
    {T : Matrix (Fin d) (Fin d) ℝ} :
    IsAdaptedOrthonormalFrame n T ↔ T * T.transpose = 1 ∧ ∀ i : Fin d, T i 0 = n i := Iff.rfl

theorem IsAdaptedOrthonormalFrame.mul_transpose_self {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) : T * T.transpose = 1 := hT.1

theorem IsAdaptedOrthonormalFrame.transpose_mul_self {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) : T.transpose * T = 1 := mul_eq_one_comm.mp hT.1

theorem IsAdaptedOrthonormalFrame.frameVec_zero {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) : frameVec T 0 = n := by ext i; exact hT.2 i

theorem IsAdaptedOrthonormalFrame.inner_frameVec {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) (i j : Fin d) :
    inner ℝ (frameVec T i) (frameVec T j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, inner_euclidean_eq_sum, Matrix.one_apply] using
    congrFun (congrFun hT.transpose_mul_self i) j

theorem IsAdaptedOrthonormalFrame.norm_eq_one {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) : ‖n‖ = 1 := by
  have h0 := hT.inner_frameVec 0 0
  simp only [hT.frameVec_zero, ↓reduceIte, real_inner_self_eq_norm_sq] at h0
  nlinarith [norm_nonneg n]

theorem IsAdaptedOrthonormalFrame.parseval {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) (u v : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, inner ℝ (frameVec T j) u * inner ℝ (frameVec T j) v) = inner ℝ u v := by
  simp only [inner_euclidean_eq_sum]
  calc (∑ j : Fin d, (∑ i : Fin d, T i j * u i) * ∑ k : Fin d, T k j * v k)
      = ∑ i : Fin d, ∑ k : Fin d, u i * v k * ∑ j : Fin d, T i j * T k j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, ∑ k : Fin d, u i * v k * (T * T.transpose) i k := by simp [Matrix.mul_apply]
    _ = ∑ i : Fin d, u i * v i := by
          rw [hT.mul_transpose_self]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every unit normal `n` (`‖n‖ = 1`, `d ≥ 1`) extends to an adapted orthonormal frame `T`. -/
theorem exists_adaptedOrthonormalFrame {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) : ∃ T : Matrix (Fin d) (Fin d) ℝ, IsAdaptedOrthonormalFrame n T := by
  rcases d with _ | m
  · exact absurd rfl (NeZero.ne 0)
  have hne : n ≠ 0 := by intro h0; simp [h0] at hn
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton m (𝕜 := ℝ) hne
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases (n i) (fun k ↦ (b k : EuclideanSpace ℝ (Fin (m + 1))) i) j
  refine ⟨T, mul_eq_one_comm.mpr ?_, fun i ↦ rfl⟩
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun k₁ ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) j₂
  · simp only [T, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, ↓reduceIte]
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn]; ring
    rw [← hsq, norm_euclidean_sq_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [T, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      (Fin.succ_ne_zero k₂).symm, ↓reduceIte]
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k₂).2
    rwa [inner_euclidean_eq_sum] at horth
  · simp only [T, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_ne_zero k₁, ↓reduceIte]
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k₁).2
    rw [inner_euclidean_eq_sum] at horth; simpa [mul_comm] using horth
  · simp only [T, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ, Fin.succ_inj]
    have hon := orthonormal_iff_ite.mp b.orthonormal k₁ k₂
    rwa [Submodule.coe_inner, inner_euclidean_eq_sum] at hon

/-- Repeated contact/shear eigenvalue `λ₀ = w_n / (w_{d+1} + p)`. -/
noncomputable def eigenvalueZero {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  inner ℝ n (conservedMomentum w) / (conservedEnergy w + p)

lemma eigenvalueZero_def {d : ℕ} :
    eigenvalueZero (d := d) = fun n w p ↦
      inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) := by rfl

@[simp] lemma eigenvalueZero_apply {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ)
    (p : ℝ) : eigenvalueZero n w p = inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) :=
  by rfl

/-- Linear coefficient `p̄` of the quadratic factor `p₂(λ) = λ² + p̄ λ + q̄`. -/
noncomputable def charPolyCoeffP {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
      inner ℝ (conservedMomentum w) gradP - inner ℝ n gradP -
    2 * inner ℝ n (conservedMomentum w) / (conservedEnergy w + p)

lemma charPolyCoeffP_def {d : ℕ} :
    charPolyCoeffP (d := d) = fun n gradP w p ↦
      inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
          inner ℝ (conservedMomentum w) gradP - inner ℝ n gradP -
        2 * inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) := by rfl

@[simp] lemma charPolyCoeffP_apply {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) (p : ℝ) : charPolyCoeffP n gradP w p =
      inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
          inner ℝ (conservedMomentum w) gradP - inner ℝ n gradP -
        2 * inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) := by rfl

/-- Constant coefficient `q̄` of the quadratic factor `p₂(λ) = λ² + p̄ λ + q̄`. -/
noncomputable def charPolyCoeffQ {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  (1 + dpE) * inner ℝ n (conservedMomentum w) ^ 2 / (conservedEnergy w + p) ^ 2 - dpE -
    (inner ℝ (conservedMomentum w) gradP -
      inner ℝ n (conservedMomentum w) * inner ℝ n gradP) / (conservedEnergy w + p)

lemma charPolyCoeffQ_def {d : ℕ} :
    charPolyCoeffQ (d := d) = fun n gradP dpE w p ↦
      (1 + dpE) * inner ℝ n (conservedMomentum w) ^ 2 / (conservedEnergy w + p) ^ 2 - dpE -
        (inner ℝ (conservedMomentum w) gradP -
          inner ℝ n (conservedMomentum w) * inner ℝ n gradP) / (conservedEnergy w + p) := by rfl

@[simp] lemma charPolyCoeffQ_apply {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : charPolyCoeffQ n gradP dpE w p =
      (1 + dpE) * inner ℝ n (conservedMomentum w) ^ 2 / (conservedEnergy w + p) ^ 2 - dpE -
        (inner ℝ (conservedMomentum w) gradP -
          inner ℝ n (conservedMomentum w) * inner ℝ n gradP) / (conservedEnergy w + p) := by rfl

/-- Frame-indexed formula for `p̄` in terms of an orthonormal frame `T`. -/
noncomputable def frameCharPolyCoeffP {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  inner ℝ (frameVec T 0) (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
      (∑ j : Fin d, inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP) -
    inner ℝ (frameVec T 0) gradP -
    2 * inner ℝ (frameVec T 0) (conservedMomentum w) / (conservedEnergy w + p)

lemma frameCharPolyCoeffP_def {d : ℕ} [NeZero d] :
    frameCharPolyCoeffP (d := d) = fun T gradP w p ↦
      inner ℝ (frameVec T 0) (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
          (∑ j : Fin d,
            inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP) -
        inner ℝ (frameVec T 0) gradP -
        2 * inner ℝ (frameVec T 0) (conservedMomentum w) / (conservedEnergy w + p) := by rfl

@[simp] lemma frameCharPolyCoeffP_apply {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) (w : Fin (d + 1) → ℝ) (p : ℝ) :
    frameCharPolyCoeffP T gradP w p =
      inner ℝ (frameVec T 0) (conservedMomentum w) / (conservedEnergy w + p) ^ 2 *
          (∑ j : Fin d,
            inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP) -
        inner ℝ (frameVec T 0) gradP -
        2 * inner ℝ (frameVec T 0) (conservedMomentum w) / (conservedEnergy w + p) := by rfl

/-- Frame-indexed formula for `q̄` in terms of tangential vectors `t̄₂, ..., t̄_d`. -/
noncomputable def frameCharPolyCoeffQ {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  (1 + dpE) * inner ℝ (frameVec T 0) (conservedMomentum w) ^ 2 / (conservedEnergy w + p) ^ 2 -
    dpE - 1 / (conservedEnergy w + p) *
      ∑ j ∈ Finset.univ.erase (0 : Fin d),
        inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP

lemma frameCharPolyCoeffQ_def {d : ℕ} [NeZero d] :
    frameCharPolyCoeffQ (d := d) = fun T gradP dpE w p ↦
      (1 + dpE) * inner ℝ (frameVec T 0) (conservedMomentum w) ^ 2 /
          (conservedEnergy w + p) ^ 2 - dpE -
        1 / (conservedEnergy w + p) * ∑ j ∈ Finset.univ.erase (0 : Fin d),
          inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP := by rfl

@[simp] lemma frameCharPolyCoeffQ_apply {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) :
    frameCharPolyCoeffQ T gradP dpE w p =
      (1 + dpE) * inner ℝ (frameVec T 0) (conservedMomentum w) ^ 2 /
          (conservedEnergy w + p) ^ 2 - dpE -
        1 / (conservedEnergy w + p) * ∑ j ∈ Finset.univ.erase (0 : Fin d),
          inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP := by rfl

theorem frameCharPolyCoeffP_eq_charPolyCoeffP {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) (gradP : EuclideanSpace ℝ (Fin d))
    (w : Fin (d + 1) → ℝ) (p : ℝ) :
    frameCharPolyCoeffP T gradP w p = charPolyCoeffP n gradP w p := by
  rw [frameCharPolyCoeffP_apply, charPolyCoeffP_apply, hT.frameVec_zero, hT.parseval]

theorem frameCharPolyCoeffQ_eq_charPolyCoeffQ {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) (gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) :
    frameCharPolyCoeffQ T gradP dpE w p = charPolyCoeffQ n gradP dpE w p := by
  rw [frameCharPolyCoeffQ_apply, charPolyCoeffQ_apply, hT.frameVec_zero]
  have hfull := hT.parseval (conservedMomentum w) gradP
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hT.frameVec_zero] at hfull
  have herase : (∑ j ∈ Finset.univ.erase (0 : Fin d),
      inner ℝ (frameVec T j) (conservedMomentum w) * inner ℝ (frameVec T j) gradP) =
      inner ℝ (conservedMomentum w) gradP -
        inner ℝ n (conservedMomentum w) * inner ℝ n gradP := by linarith
  rw [herase]; ring

/-- Quadratic factor `p₂(λ) = λ² + p̄ λ + q̄` of the characteristic polynomial. -/
noncomputable def charQuadratic {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p lam : ℝ) : ℝ :=
  lam ^ 2 + charPolyCoeffP n gradP w p * lam + charPolyCoeffQ n gradP dpE w p

lemma charQuadratic_def {d : ℕ} :
    charQuadratic (d := d) = fun n gradP dpE w p lam ↦
      lam ^ 2 + charPolyCoeffP n gradP w p * lam + charPolyCoeffQ n gradP dpE w p := by rfl

@[simp] lemma charQuadratic_apply {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p lam : ℝ) : charQuadratic n gradP dpE w p lam =
      lam ^ 2 + charPolyCoeffP n gradP w p * lam + charPolyCoeffQ n gradP dpE w p := by rfl

/-- Fast acoustic eigenvalue `λ_+ = -p̄ / 2 + √((p̄ / 2)² - q̄)`. -/
noncomputable def eigenvaluePlus {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  -charPolyCoeffP n gradP w p / 2 +
    Real.sqrt ((charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p)

lemma eigenvaluePlus_def {d : ℕ} :
    eigenvaluePlus (d := d) = fun n gradP dpE w p ↦ -charPolyCoeffP n gradP w p / 2 +
      Real.sqrt ((charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p) := by rfl

@[simp] lemma eigenvaluePlus_apply {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : eigenvaluePlus n gradP dpE w p =
      -charPolyCoeffP n gradP w p / 2 +
        Real.sqrt ((charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p) := by rfl

/-- Slow acoustic eigenvalue `λ_- = -p̄ / 2 - √((p̄ / 2)² - q̄)`. -/
noncomputable def eigenvalueMinus {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : ℝ :=
  -charPolyCoeffP n gradP w p / 2 -
    Real.sqrt ((charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p)

lemma eigenvalueMinus_def {d : ℕ} :
    eigenvalueMinus (d := d) = fun n gradP dpE w p ↦ -charPolyCoeffP n gradP w p / 2 -
      Real.sqrt ((charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p) := by rfl

@[simp] lemma eigenvalueMinus_apply {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) : eigenvalueMinus n gradP dpE w p =
      -charPolyCoeffP n gradP w p / 2 -
        Real.sqrt ((charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p) := by rfl

private def auxMatN (m : ℕ) (c0 μ : ℝ) (z wT : Fin (m + 1 + 1) → ℝ) (g : Fin m → ℝ) :
    Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
  Matrix.of fun i k ↦
    Fin.cases (z i)
      (Fin.lastCases (c0 * z i - μ * wT i)
        (fun j ↦ g j * z i - μ * if i = j.succ.succ then 1 else 0)) k

private lemma det_auxMatN :
    ∀ (m : ℕ) (c0 μ : ℝ) (z wT : Fin (m + 1 + 1) → ℝ) (g : Fin m → ℝ),
      (auxMatN m c0 μ z wT g).det =
        -μ ^ (m + 1) * (z 0 * wT ((0 : Fin (m + 1)).succ) - z ((0 : Fin (m + 1)).succ) * wT 0)
  | 0, c0, μ, z, wT, _ => by
      rw [Matrix.det_fin_two]
      change z 0 * (c0 * z 1 - μ * wT 1) - (c0 * z 0 - μ * wT 0) * z 1 =
        -μ ^ 1 * (z 0 * wT 1 - z 1 * wT 0); ring
  | m + 1, c0, μ, z, wT, g => by
      set M := auxMatN (m + 1) c0 μ z wT g
      let c1 : Fin (m + 1 + 1 + 1) := (0 : Fin (m + 1 + 1)).succ
      let r2 : Fin (m + 1 + 1 + 1) := (0 : Fin (m + 1)).succ.succ
      have hc1 : c1 = (0 : Fin (m + 1)).castSucc.succ := rfl
      have hcol : M = M.updateCol c1 (g 0 • z + (-μ) • Pi.single r2 1) := by
        ext i k; by_cases hk : k = c1
        · subst hk; rw [Matrix.updateCol_self, hc1]
          dsimp only [M, auxMatN, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.cases_succ, Fin.lastCases_castSucc]
          simp only [r2, Pi.single_apply]; split_ifs <;> ring
        · simp [Matrix.updateCol_ne hk]
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      have hzero : (M.updateCol c1 z).det = 0 := by
        refine Matrix.det_zero_of_column_eq (i := 0) (j := c1) (Fin.succ_ne_zero _).symm fun i ↦ ?_
        rw [Matrix.updateCol_self, Matrix.updateCol_ne (Fin.succ_ne_zero _).symm]; simp [M, auxMatN]
      have hone : (M.updateCol c1 (Pi.single r2 1)).det =
          -(auxMatN m c0 μ (z ∘ r2.succAbove) (wT ∘ r2.succAbove) (g ∘ Fin.succ)).det := by
        rw [Matrix.det_succ_column _ c1, Finset.sum_eq_single r2]
        · have hr2v : r2.val = 2 := by
            dsimp only [r2]; rw [Fin.val_succ, Fin.val_succ, Fin.val_zero]
          have hc1v : c1.val = 1 := by dsimp only [c1]; rw [Fin.val_succ, Fin.val_zero]
          have hsign : (-1 : ℝ) ^ (r2.val + c1.val) = -1 := by rw [hr2v, hc1v]; norm_num
          have hentry : M.updateCol c1 (Pi.single r2 1) r2 c1 = 1 := by simp
          have hsub : (M.updateCol c1 (Pi.single r2 1)).submatrix r2.succAbove c1.succAbove =
              auxMatN m c0 μ (z ∘ r2.succAbove) (wT ∘ r2.succAbove) (g ∘ Fin.succ) := by
            ext i k; refine Fin.cases ?_ (fun k' ↦ ?_) k
            · rw [Matrix.submatrix_apply, Fin.succ_succAbove_zero,
                Matrix.updateCol_ne (Fin.succ_ne_zero _).symm]; simp [M, auxMatN]
            · have hcs : ∀ x : Fin (m + 1), c1.succAbove x.succ = x.succ.succ := fun x ↦ by
                dsimp only [c1]; rw [Fin.succ_succAbove_succ, Fin.zero_succAbove]
              have hne : ∀ x : Fin (m + 1), x.succ.succ ≠ c1 := fun x h ↦
                Fin.succ_ne_zero x (Fin.succ_inj.mp h)
              refine Fin.lastCases ?_ (fun j ↦ ?_) k'
              · rw [Matrix.submatrix_apply, hcs, Matrix.updateCol_ne (hne _)]
                have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
                dsimp only [M, auxMatN, Matrix.of_apply, Function.comp_apply]
                rw [Fin.cases_succ, Fin.cases_succ, hl, Fin.lastCases_last, Fin.lastCases_last]
              · rw [Matrix.submatrix_apply, hcs, Matrix.updateCol_ne (hne _)]
                have hc : j.castSucc.succ = j.succ.castSucc := rfl
                have hr2j : r2.succAbove j.succ.succ = j.succ.succ.succ := by
                  dsimp only [r2]
                  rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ, Fin.zero_succAbove]
                have h2 : (r2.succAbove i = j.succ.succ.succ) ↔ i = j.succ.succ := by
                  rw [← hr2j]; exact Fin.succAbove_right_injective.eq_iff
                dsimp only [M, auxMatN, Matrix.of_apply, Function.comp_apply]
                rw [Fin.cases_succ, Fin.cases_succ, hc, Fin.lastCases_castSucc,
                  Fin.lastCases_castSucc]; simp only [h2]
          rw [hsign, hentry, hsub]; ring
        · intro i _ hi; simp [Matrix.updateCol_self, Pi.single_eq_of_ne hi]
        · intro h2; exact absurd (Finset.mem_univ _) h2
      rw [hzero, hone, det_auxMatN m]
      have hz0 : r2.succAbove 0 = 0 := Fin.succ_succAbove_zero _
      have hz1 : r2.succAbove ((0 : Fin (m + 1)).succ) = (0 : Fin (m + 1 + 1)).succ := by
        dsimp only [r2]; rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
      simp only [Function.comp_apply, hz0, hz1]; ring

private def auxMatD (m : ℕ) (c0 μ : ℝ) (z wT : Fin (m + 1) → ℝ) (g : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i k ↦
    Fin.lastCases (c0 * z i - μ * wT i)
      (fun j ↦ g j * z i - μ * if i = j.succ then 1 else 0) k

private lemma det_auxMatD :
    ∀ (m : ℕ) (c0 μ : ℝ) (z wT : Fin (m + 1) → ℝ) (g : Fin m → ℝ),
      (auxMatD m c0 μ z wT g).det =
        μ ^ m * (c0 * z 0 - μ * wT 0 -
          ∑ j : Fin m, g j * (z 0 * wT j.succ - z j.succ * wT 0))
  | 0, c0, μ, z, wT, _ => by
      rw [Matrix.det_fin_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      dsimp only [auxMatD, Matrix.of_apply]; rw [h0, Fin.lastCases_last, ← h0]; simp
  | m + 1, c0, μ, z, wT, g => by
      set D := auxMatD (m + 1) c0 μ z wT g
      let r1 : Fin (m + 1 + 1) := (0 : Fin (m + 1)).succ
      have h0c : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := rfl
      have hcol : D = D.updateCol 0 (g 0 • z + (-μ) • Pi.single r1 1) := by
        ext i k; by_cases hk : k = 0
        · subst hk; rw [Matrix.updateCol_self, h0c]
          dsimp only [D, auxMatD, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.lastCases_castSucc]; simp only [r1, Pi.single_apply]; split_ifs <;> ring
        · simp [Matrix.updateCol_ne hk]
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      have hN : D.updateCol 0 z = auxMatN m c0 μ z wT (g ∘ Fin.succ) := by
        ext i k; refine Fin.cases ?_ (fun k' ↦ ?_) k
        · simp [D, auxMatN]
        · rw [Matrix.updateCol_ne (Fin.succ_ne_zero _)]
          refine Fin.lastCases ?_ (fun j ↦ ?_) k'
          · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
            dsimp only [D, auxMatD, auxMatN, Matrix.of_apply]
            rw [Fin.cases_succ, Fin.lastCases_last, hl, Fin.lastCases_last]
          · have hc : j.castSucc.succ = j.succ.castSucc := rfl
            dsimp only [D, auxMatD, auxMatN, Matrix.of_apply, Function.comp_apply]
            rw [Fin.cases_succ, Fin.lastCases_castSucc, hc, Fin.lastCases_castSucc]
      have hone : (D.updateCol 0 (Pi.single r1 1)).det =
          -(auxMatD m c0 μ (z ∘ r1.succAbove) (wT ∘ r1.succAbove) (g ∘ Fin.succ)).det := by
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single r1]
        · have hsign : (-1 : ℝ) ^ r1.val = -1 := by simp [r1]
          have hentry : D.updateCol 0 (Pi.single r1 1) r1 0 = 1 := by simp
          have hsub : (D.updateCol 0 (Pi.single r1 1)).submatrix r1.succAbove Fin.succ =
              auxMatD m c0 μ (z ∘ r1.succAbove) (wT ∘ r1.succAbove) (g ∘ Fin.succ) := by
            ext i k; rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero _)]
            refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
              dsimp only [D, auxMatD, Matrix.of_apply, Function.comp_apply]
              rw [hl, Fin.lastCases_last, Fin.lastCases_last]
            · have hc : j.castSucc.succ = j.succ.castSucc := rfl
              have hr1j : r1.succAbove j.succ = j.succ.succ := by
                dsimp only [r1]; rw [Fin.succ_succAbove_succ, Fin.zero_succAbove]
              have h2 : (r1.succAbove i = j.succ.succ) ↔ i = j.succ := by
                rw [← hr1j]; exact Fin.succAbove_right_injective.eq_iff
              dsimp only [D, auxMatD, Matrix.of_apply, Function.comp_apply]
              rw [hc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; simp only [h2]
          rw [hsign, hentry, hsub]; ring
        · intro i _ hi; simp [Matrix.updateCol_self, Pi.single_eq_of_ne hi]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      rw [hN, det_auxMatN, hone, det_auxMatD, Fin.sum_univ_succ]
      have hsucc : ∀ j : Fin m, r1.succAbove j.succ = j.succ.succ := fun j ↦ by
        dsimp only [r1]; rw [Fin.succ_succAbove_succ, Fin.zero_succAbove]
      simp only [Function.comp_apply, Fin.succ_succAbove_zero, hsucc, r1]; ring

/-- Characteristic determinant factorization for any adapted orthonormal frame `T`:
`det(A_{n̄} - λ I) = (-1)^{d+1} (λ - λ₀)^{d-1} (λ² + p̄ λ + q̄)`. -/
theorem det_fluxJacobianMatrix_sub_smul_of_frame {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : IsAdaptedOrthonormalFrame n T) (gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) (hw : conservedEnergy w + p ≠ 0) (lam : ℝ) :
    (fluxJacobianMatrix n gradP dpE w p -
        lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).det =
      (-1 : ℝ) ^ (d + 1) * (lam - eigenvalueZero n w p) ^ (d - 1) *
        (lam ^ 2 + charPolyCoeffP n gradP w p * lam + charPolyCoeffQ n gradP dpE w p) := by
  rcases d with _ | m
  · exact absurd rfl (NeZero.ne 0)
  set B := fluxJacobianMatrix n gradP dpE w p -
    lam • (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)
  let Text : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
    Matrix.of fun α β ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) β)
      (fun i ↦ Fin.lastCases 0 (fun j ↦ T i j) β) α
  have hText_orth : Text.transpose * Text = 1 := by
    ext α β; rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) α <;> refine Fin.lastCases ?_ (fun j ↦ ?_) β
    · simp [Text]
    · simp [Text, (Fin.castSucc_ne_last j).symm]
    · simp [Text, Fin.castSucc_ne_last i]
    · simp only [Text, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, mul_zero, add_zero, Fin.castSucc_inj]
      exact congrFun (congrFun hT.transpose_mul_self i) j
  set C := Text.transpose * B * Text
  have hdetC : B.det = C.det := by
    have h1 : C.det = (Text.transpose * Text).det * B.det := by simp only [C, Matrix.det_mul]; ring
    rw [h1, hText_orth, Matrix.det_one, one_mul]
  have hTn : ∀ j : Fin (m + 1), (∑ i : Fin (m + 1), T i j * n i) = if j = 0 then 1 else 0 := by
    intro j; have := hT.inner_frameVec j 0; rwa [hT.frameVec_zero, inner_euclidean_eq_sum] at this
  set wvec : Fin (m + 1) → ℝ := fun j ↦ inner ℝ (frameVec T j) (conservedMomentum w)
  set gvec : Fin (m + 1) → ℝ := fun j ↦ inner ℝ (frameVec T j) gradP
  have hw0 : wvec 0 = inner ℝ n (conservedMomentum w) := by simp [wvec, hT.frameVec_zero]
  have hg0 : gvec 0 = inner ℝ n gradP := by simp [gvec, hT.frameVec_zero]
  set h := conservedEnergy w + p; set lam0 := inner ℝ n (conservedMomentum w) / h
  set μ := lam - lam0
  have hlast_ne : ∀ j : Fin (m + 1), Fin.last (m + 1) ≠ j.castSucc :=
    fun j ↦ (Fin.castSucc_ne_last j).symm
  have hC_last_cast : ∀ j : Fin (m + 1), C (Fin.last (m + 1)) j.castSucc =
      if j = 0 then 1 else 0 := by
    intro j
    have h1 : C (Fin.last (m + 1)) j.castSucc = ∑ i : Fin (m + 1), n i * T i j := by
      dsimp only [C]; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Text, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
        add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [B, hlast_ne]
    rw [h1, ← hTn j]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hC_last_last : C (Fin.last (m + 1)) (Fin.last (m + 1)) = -lam := by
    dsimp only [C]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Text, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      mul_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, zero_mul, Finset.sum_const_zero, zero_add, one_mul, B, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      fluxJacobianMatrix_last_last, zero_sub]
  have hC_cast_last : ∀ i : Fin (m + 1), C i.castSucc (Fin.last (m + 1)) =
      dpE * (if i = 0 then 1 else 0) - (1 + dpE) / h ^ 2 * wvec 0 * wvec i := by
    intro i
    have h1 : C i.castSucc (Fin.last (m + 1)) =
        ∑ k : Fin (m + 1), T k i * B k.castSucc (Fin.last (m + 1)) := by
      dsimp only [C]; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Text, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
        Finset.sum_const_zero, zero_add, mul_one]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp
    rw [h1]; simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.castSucc_ne_last, ↓reduceIte, smul_zero, sub_zero, fluxJacobianMatrix_castSucc_last]
    have hsum : (∑ k : Fin (m + 1), T k i *
        (dpE * n k - (1 + dpE) / h ^ 2 * inner ℝ n (conservedMomentum w) * w k.castSucc)) =
        dpE * (∑ k : Fin (m + 1), T k i * n k) - (1 + dpE) / h ^ 2 *
          inner ℝ n (conservedMomentum w) * ∑ k : Fin (m + 1), T k i * w k.castSucc := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hw_sum : (∑ k : Fin (m + 1), T k i * w k.castSucc) = wvec i := by
      simp [wvec, inner_euclidean_eq_sum]
    change (∑ k : Fin (m + 1), T k i *
      (dpE * n k - (1 + dpE) / h ^ 2 * inner ℝ n (conservedMomentum w) * w k.castSucc)) = _
    rw [hsum, hTn i, hw_sum, hw0]
  have hC_cast_cast : ∀ i j : Fin (m + 1), C i.castSucc j.castSucc =
      (if i = 0 then 1 else 0) * gvec j + wvec i / h * (if j = 0 then 1 else 0) -
        wvec 0 / h ^ 2 * wvec i * gvec j - μ * if i = j then 1 else 0 := by
    intro i j
    have hmul1 : C i.castSucc j.castSucc =
        ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), T y i * B y.castSucc x.castSucc) * T x j := by
      dsimp only [C]; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Text, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
        add_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp
    rw [hmul1]; simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.castSucc_inj, smul_eq_mul, fluxJacobianMatrix_castSucc_castSucc]
    have hTT : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        T y i * (if y = x then lam0 - lam else 0) * T x j) = -μ * if i = j then 1 else 0 := by
      have h1 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
          T y i * (if y = x then lam0 - lam else 0) * T x j) =
          (lam0 - lam) * (T.transpose * T) i j := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_eq_single y]
        · simp; ring
        · intro x _ hxy; simp [Ne.symm hxy]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      rw [h1, hT.transpose_mul_self, Matrix.one_apply]; simp only [μ]; split_ifs <;> ring
    have hterm : ∀ x y : Fin (m + 1),
        T y i * (n y * gradP x + (if y = x then lam0 else 0) + w y.castSucc * n x / h -
          inner ℝ n (conservedMomentum w) / h ^ 2 * w y.castSucc * gradP x -
          lam * if y = x then 1 else 0) * T x j =
        (T y i * n y) * (T x j * gradP x) + (T y i * w y.castSucc) * (T x j * n x) / h -
          wvec 0 / h ^ 2 * (T y i * w y.castSucc) * (T x j * gradP x) +
          T y i * (if y = x then lam0 - lam else 0) * T x j := by
      intro x y; rw [hw0]; split_ifs <;> ring
    change (∑ x : Fin (m + 1), (∑ y : Fin (m + 1), T y i *
      (n y * gradP x + (if y = x then lam0 else 0) + w y.castSucc * n x / h -
        inner ℝ n (conservedMomentum w) / h ^ 2 * w y.castSucc * gradP x -
        lam * if y = x then 1 else 0)) * T x j) = _
    simp_rw [Finset.sum_mul, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hTT]
    have hw_i : (∑ y : Fin (m + 1), T y i * w y.castSucc) = wvec i := by
      simp [wvec, inner_euclidean_eq_sum]
    have hg_j : (∑ x : Fin (m + 1), T x j * gradP x) = gvec j := by
      simp [gvec, inner_euclidean_eq_sum]
    have hp1 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), (T y i * n y) * (T x j * gradP x)) =
        (if i = 0 then 1 else 0) * gvec j := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hTn i, hg_j]
    have hp2 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        (T y i * w y.castSucc) * (T x j * n x) / h) = wvec i / h * (if j = 0 then 1 else 0) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, hw_i, hTn j]; ring
    have hp3 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        wvec 0 / h ^ 2 * (T y i * w y.castSucc) * (T x j * gradP x)) =
        wvec 0 / h ^ 2 * wvec i * gvec j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hg_j, ← Finset.sum_mul, mul_assoc, ← Finset.mul_sum, hw_i]; ring
    rw [hp1, hp2, hp3]; ring
  have hlast_ne0 : Fin.last (m + 1) ≠ (0 : Fin (m + 1 + 1)) := hlast_ne 0
  set C' := C.updateCol (Fin.last (m + 1)) (fun α ↦ C α (Fin.last (m + 1)) + lam * C α 0)
  have hdetC' : C.det = C'.det := (Matrix.det_updateCol_add_smul_self C hlast_ne0 lam).symm
  let z : Fin (m + 1) → ℝ := fun i ↦ (if i = 0 then 1 else 0) - wvec 0 / h ^ 2 * wvec i
  let wT : Fin (m + 1) → ℝ := fun i ↦ lam * (if i = 0 then 1 else 0) - wvec i / h
  have hrow_last : C'.det = (-1 : ℝ) ^ (m + 1) *
      (auxMatD m (dpE + lam * gvec 0) μ z wT (gvec ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_row C' (Fin.last (m + 1)), Finset.sum_eq_single 0]
    · have h0 : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := rfl
      have hentry : C' (Fin.last (m + 1)) 0 = 1 := by
        dsimp only [C']; rw [Matrix.updateCol_ne hlast_ne0.symm, h0, hC_last_cast 0]; simp
      have hsign : (-1 : ℝ) ^ ((Fin.last (m + 1)).val + (0 : Fin (m + 1 + 1)).val) =
          (-1 : ℝ) ^ (m + 1) := by simp
      have hsub : C'.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 1 + 1)).succAbove =
          auxMatD m (dpE + lam * gvec 0) μ z wT (gvec ∘ Fin.succ) := by
        ext i k
        have hrow : (Fin.last (m + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
        have hcol : (0 : Fin (m + 1 + 1)).succAbove k = k.succ := rfl
        simp only [Matrix.submatrix_apply, hrow, hcol, auxMatD, Matrix.of_apply]
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [hl, Fin.lastCases_last]; dsimp only [C']
          simp only [Matrix.updateCol_self, h0, hC_cast_last i, hC_cast_cast i 0, z, wT]
          have hμ : μ = lam - wvec 0 / h := by simp [μ, lam0, hw0]
          rw [hμ]; split_ifs <;> (field_simp [hw]; ring)
        · have hc : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hc, Fin.lastCases_castSucc]; dsimp only [C']
          rw [Matrix.updateCol_ne (Fin.castSucc_ne_last _), hC_cast_cast i j.succ]
          simp only [Function.comp_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero, z]; ring
      rw [hsign, hentry, hsub, mul_one]
    · intro β _ hβ0; obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hβ0
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
        have h0 : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := rfl
        have hentry0 : C' (Fin.last (m + 1)) (Fin.last m).succ = 0 := by
          dsimp only [C']; rw [hl, Matrix.updateCol_self, h0, hC_last_last, hC_last_cast 0]; simp
        rw [hentry0]; ring
      · have hc : j.castSucc.succ = j.succ.castSucc := rfl
        have hentry0 : C' (Fin.last (m + 1)) j.castSucc.succ = 0 := by
          dsimp only [C']
          rw [hc, Matrix.updateCol_ne (Fin.castSucc_ne_last _), hC_last_cast j.succ]
          simp [Fin.succ_ne_zero]
        rw [hentry0]; ring
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hdetC, hdetC', hrow_last, det_auxMatD]
  have htan : (∑ j : Fin m, (gvec ∘ Fin.succ) j * (z 0 * wT j.succ - z j.succ * wT 0)) =
      (lam * wvec 0 / h ^ 2 - 1 / h) *
        (inner ℝ (conservedMomentum w) gradP - wvec 0 * gvec 0) := by
    have hparseval := hT.parseval (conservedMomentum w) gradP
    rw [Fin.sum_univ_succ] at hparseval
    have hsum_eq : ∑ j : Fin m, wvec j.succ * gvec j.succ =
        inner ℝ (conservedMomentum w) gradP - wvec 0 * gvec 0 := by linarith
    rw [← hsum_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, z, wT, ↓reduceIte, Fin.succ_ne_zero j]
    field_simp [hw]; ring
  rw [htan]
  simp only [z, wT, ↓reduceIte, charPolyCoeffP_apply, charPolyCoeffQ_apply, eigenvalueZero_apply,
    ← hw0, ← hg0]
  have hμ : μ = lam - wvec 0 / h := by simp [μ, lam0, hw0]
  have hsign_pow : (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
  rw [Nat.add_sub_cancel, hsign_pow, hμ]
  dsimp only [h] at hw ⊢
  field_simp [hw]; ring

/-- Characteristic determinant factorization for any unit normal `‖n‖ = 1` (`d ≥ 1`). -/
theorem det_fluxJacobianMatrix_sub_smul {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) (hw : conservedEnergy w + p ≠ 0) (lam : ℝ) :
    (fluxJacobianMatrix n gradP dpE w p -
        lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).det =
      (-1 : ℝ) ^ (d + 1) * (lam - eigenvalueZero n w p) ^ (d - 1) *
        (lam ^ 2 + charPolyCoeffP n gradP w p * lam + charPolyCoeffQ n gradP dpE w p) := by
  obtain ⟨T, hT⟩ := exists_adaptedOrthonormalFrame hn
  exact det_fluxJacobianMatrix_sub_smul_of_frame hT gradP dpE w p hw lam

/-- Characteristic determinant factorization for `ureFluxJacobian` on `multiDConservedSpace d`. -/
theorem det_ureFluxJacobian_sub_smul {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) {w : Fin (d + 1) → ℝ} (hw : w ∈ multiDConservedSpace d) (lam : ℝ) :
    (ureFluxJacobian n w - lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).det =
      (-1 : ℝ) ^ (d + 1) * (lam - eigenvalueZero n w (conservedPressure w)) ^ (d - 1) *
        charQuadratic n (urePressureGrad w) (urePressureEnergyDeriv w) w
          (conservedPressure w) lam := by
  rw [ureFluxJacobian_eq, charQuadratic_apply]
  exact det_fluxJacobianMatrix_sub_smul hn _ _ w _
    (conservedEnergy_add_conservedPressure_pos hw).ne' lam

/-- Factorization of `charQuadratic` into `(λ - λ_-)(λ - λ_+)` when `(p̄ / 2)² - q̄ ≥ 0`. -/
theorem charQuadratic_eq_mul_roots {d : ℕ} (n gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p lam : ℝ)
    (hdisc : 0 ≤ (charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p) :
    charQuadratic n gradP dpE w p lam =
      (lam - eigenvalueMinus n gradP dpE w p) * (lam - eigenvaluePlus n gradP dpE w p) := by
  rw [charQuadratic_apply, eigenvalueMinus_apply, eigenvaluePlus_apply]
  set P := charPolyCoeffP n gradP w p; set Q := charPolyCoeffQ n gradP dpE w p
  calc lam ^ 2 + P * lam + Q
      = (lam + P / 2) ^ 2 - ((P / 2) ^ 2 - Q) := by ring
    _ = (lam + P / 2) ^ 2 - Real.sqrt ((P / 2) ^ 2 - Q) ^ 2 := by rw [Real.sq_sqrt hdisc]
    _ = (lam - (-P / 2 - Real.sqrt ((P / 2) ^ 2 - Q))) *
          (lam - (-P / 2 + Real.sqrt ((P / 2) ^ 2 - Q))) := by ring

/-- When `(p̄ / 2)² - q̄ ≥ 0`, the roots of `det(A_{n̄} - λ I) = 0` are `λ₀` (for `d ≥ 2`) and
`λ_-`, `λ_+`. -/
theorem det_fluxJacobianMatrix_sub_smul_eq_zero_iff {d : ℕ} [NeZero d]
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (gradP : EuclideanSpace ℝ (Fin d)) (dpE : ℝ)
    (w : Fin (d + 1) → ℝ) (p : ℝ) (hw : conservedEnergy w + p ≠ 0)
    (hdisc : 0 ≤ (charPolyCoeffP n gradP w p / 2) ^ 2 - charPolyCoeffQ n gradP dpE w p)
    (lam : ℝ) :
    (fluxJacobianMatrix n gradP dpE w p -
        lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).det = 0 ↔
      (2 ≤ d ∧ lam = eigenvalueZero n w p) ∨
        lam = eigenvalueMinus n gradP dpE w p ∨
        lam = eigenvaluePlus n gradP dpE w p := by
  rw [det_fluxJacobianMatrix_sub_smul hn gradP dpE w p hw lam, ← charQuadratic_apply,
    charQuadratic_eq_mul_roots n gradP dpE w p lam hdisc]
  have hsign : (-1 : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_assoc, mul_eq_zero, or_iff_right hsign, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  by_cases hd2 : 2 ≤ d
  · have hne0 : d - 1 ≠ 0 := by omega
    simp [hd2, pow_eq_zero_iff hne0, sub_eq_zero]
  · have hd1 : d = 1 := by omega
    subst hd1; simp

end Papers.arxiv_2402_12857
