/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Anthony Bloch,
   Leonardo Colombo, Efstratios Stratoglou, "Geometric stabilization of virtual linear
   nonholonomic constraints", arXiv:2411.01692, https://arxiv.org/abs/2411.01692. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2411_01692.VirtualConstraints
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Controlled Vertical Rolling Coin Example

Formalizes Example 3 in Section 4 of Simoes, Bloch, Colombo, and
Stratoglou, *Geometric stabilization of virtual linear nonholonomic constraints*
(`arXiv:2411.01692`, Section 4):

* Controlled vertical rolling coin on `ℝ² × 𝕊¹ × 𝕊¹` in coordinates `(x, y, θ, φ) ∈ ℝ⁴` with
  `m > 0`, `I > 0`, `J > 0`,
* Exact `2 × 2` pairing matrix `C^{ab}` and its inverse `C_{ab}`,
* Simplified stabilizing feedback control `(u^*₁, u^*₂)` and coincidence with `(û₁, û₂)` on `D`,
* Closed-loop exponential convergence of both constraint functions `μ̂¹` and `μ̂²`,
* Benchmark parameter evaluation and closed-loop trajectory existence.

## Main declarations

* `Papers.arxiv_2411_01692.coinMetric`, `coinLagrangian`, `coinControlField1`,
  `coinControlField2`, `coinConstraintDist_eq_span`, `coinPairingMatrix`, `coinPairingInvMatrix`,
  `coinStabilizingControl1`, `coinStabilizingControl2`, `coinConstraintAlong1_exp_decay`,
  `coinConstraintAlong2_exp_decay`, `coinBenchmark_eval`, `exists_coinClosedLoopTrajectory`.

## Source correspondence

* `main.tex`, Section 4, Example 3 (`\label{disk:example}`,
  lines 495–590).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Real

noncomputable section

namespace Papers.arxiv_2411_01692

section Helpers

private def linForm4 (a b c d : ℝ) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := a * v.1 + b * v.2.1 + c * v.2.2.1 + d * v.2.2.2
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

private lemma sin_cube_eq (θ : ℝ) : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
  rw [pow_succ, Real.sin_sq]; ring

private lemma const_of_hasDerivAt_zero {h : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt h 0 t) (t t₀ : ℝ) :
    h t = h t₀ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀

private lemma exp_decay_of_hasDerivAt_neg {h : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt h (-h t) t)
    (t t₀ : ℝ) : h t = h t₀ * Real.exp (-(t - t₀)) := by
  have hprod : ∀ s : ℝ, HasDerivAt (fun r ↦ h r * Real.exp r) 0 s := fun s ↦
    ((hd s).mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)
  have hconst := const_of_hasDerivAt_zero hprod t t₀
  calc
    h t = h t * Real.exp t * Real.exp (-t) := by
      rw [Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero t), mul_one]
    _ = h t₀ * Real.exp t₀ * Real.exp (-t) := by rw [hconst]
    _ = h t₀ * Real.exp (-(t - t₀)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Helpers

section Example3RollingCoin

/-- Diagonal mass-inertia metric `g(v, w) = m (v_x w_x + v_y w_y) + I v_θ w_θ + J v_φ w_φ`
of the controlled vertical rolling coin on `ℝ² × 𝕊¹ × 𝕊¹`. -/
def coinMetric (m I J : ℝ) (v w : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  m * (v.1 * w.1 + v.2.1 * w.2.1) + I * (v.2.2.1 * w.2.2.1) + J * (v.2.2.2 * w.2.2.2)

/-- Positive definiteness of `coinMetric` for `m > 0`, `I > 0`, `J > 0`. -/
theorem coinMetric_pos {m I J : ℝ} (hm : 0 < m) (hI : 0 < I) (hJ : 0 < J)
    {v : ℝ × ℝ × ℝ × ℝ} (hv : v ≠ 0) : 0 < coinMetric m I J v v := by
  unfold coinMetric
  have h1 : 0 ≤ m * (v.1 * v.1 + v.2.1 * v.2.1) :=
    mul_nonneg hm.le (add_nonneg (mul_self_nonneg v.1) (mul_self_nonneg v.2.1))
  have h2 : 0 ≤ I * (v.2.2.1 * v.2.2.1) := mul_nonneg hI.le (mul_self_nonneg v.2.2.1)
  have h3 : 0 ≤ J * (v.2.2.2 * v.2.2.2) := mul_nonneg hJ.le (mul_self_nonneg v.2.2.2)
  rcases eq_or_ne v.1 0 with hx | hx
  · rcases eq_or_ne v.2.1 0 with hy | hy
    · rcases eq_or_ne v.2.2.1 0 with hθ | hθ
      · have hφ : v.2.2.2 ≠ 0 := fun h0 ↦ hv (Prod.ext hx (Prod.ext hy (Prod.ext hθ h0)))
        exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) (mul_pos hJ (mul_self_pos.mpr hφ))
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos h1 (mul_pos hI (mul_self_pos.mpr hθ))) h3
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg
          (mul_pos hm (add_pos_of_nonneg_of_pos (mul_self_nonneg v.1) (mul_self_pos.mpr hy))) h2) h3
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg
        (mul_pos hm (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg v.2.1))) h2) h3

/-- Mechanical Lagrangian
`L(x, y, θ, φ, ẋ, ẏ, θ̇, φ̇) = (m / 2)(ẋ² + ẏ²) + (I / 2)θ̇² + (J / 2)φ̇²`. -/
def coinLagrangian (m I J : ℝ) (_q v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (m / 2) * (v.1 ^ 2 + v.2.1 ^ 2) + (I / 2) * v.2.2.1 ^ 2 + (J / 2) * v.2.2.2 ^ 2

/-- `coinLagrangian` equals `(1 / 2) * coinMetric m I J v v`. -/
theorem coinLagrangian_eq_half_metric (m I J : ℝ) (q v : ℝ × ℝ × ℝ × ℝ) :
    coinLagrangian m I J q v = (1 / 2) * coinMetric m I J v v := by
  unfold coinLagrangian coinMetric; ring

/-- First control 1-form `f¹ = dx - cos φ dθ + dφ` of the vertical rolling coin. -/
def coinControlForm1 (q : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm4 1 0 (-Real.cos q.2.2.2) 1

/-- Second control 1-form `f² = dy - sin φ dθ + dφ` of the vertical rolling coin. -/
def coinControlForm2 (q : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm4 0 1 (-Real.sin q.2.2.2) 1

@[simp] theorem coinControlForm1_apply (q v : ℝ × ℝ × ℝ × ℝ) :
    coinControlForm1 q v = v.1 - Real.cos q.2.2.2 * v.2.2.1 + v.2.2.2 := by
  unfold coinControlForm1 linForm4; dsimp; ring

@[simp] theorem coinControlForm2_apply (q v : ℝ × ℝ × ℝ × ℝ) :
    coinControlForm2 q v = v.2.1 - Real.sin q.2.2.2 * v.2.2.1 + v.2.2.2 := by
  unfold coinControlForm2 linForm4; dsimp; ring

/-- First input vector field `Y¹ = (1 / m, 0, -cos φ / I, 1 / J)` in Example 3. -/
def coinControlField1 (m I J : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (1 / m, 0, -Real.cos q.2.2.2 / I, 1 / J)

/-- Second input vector field `Y² = (0, 1 / m, -sin φ / I, 1 / J)` in Example 3. -/
def coinControlField2 (m I J : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (0, 1 / m, -Real.sin q.2.2.2 / I, 1 / J)

/-- Musical sharp identities `g(Y¹, v) = f¹(v)` and `g(Y², v) = f²(v)` for the rolling coin. -/
theorem coinMetric_coinControlFields {m I J : ℝ} (hm : m ≠ 0) (hI : I ≠ 0) (hJ : J ≠ 0)
    (q v : ℝ × ℝ × ℝ × ℝ) :
    coinMetric m I J (coinControlField1 m I J q) v = coinControlForm1 q v ∧
      coinMetric m I J (coinControlField2 m I J q) v = coinControlForm2 q v := by
  refine ⟨?_, ?_⟩
  · unfold coinMetric coinControlField1; simp only [coinControlForm1_apply]
    field_simp [hm, hI, hJ]; ring
  · unfold coinMetric coinControlField2; simp only [coinControlForm2_apply]
    field_simp [hm, hI, hJ]; ring

/-- First constraint 1-form `μ¹ = dx - cos φ dθ` of the rolling coin. -/
def coinConstraintForm1 (q : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm4 1 0 (-Real.cos q.2.2.2) 0

/-- Second constraint 1-form `μ² = dy - sin φ dθ` of the rolling coin. -/
def coinConstraintForm2 (q : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm4 0 1 (-Real.sin q.2.2.2) 0

@[simp] theorem coinConstraintForm1_apply (q v : ℝ × ℝ × ℝ × ℝ) :
    coinConstraintForm1 q v = v.1 - Real.cos q.2.2.2 * v.2.2.1 := by
  unfold coinConstraintForm1 linForm4; dsimp; ring

@[simp] theorem coinConstraintForm2_apply (q v : ℝ × ℝ × ℝ × ℝ) :
    coinConstraintForm2 q v = v.2.1 - Real.sin q.2.2.2 * v.2.2.1 := by
  unfold coinConstraintForm2 linForm4; dsimp; ring

/-- First fiberwise constraint function `μ̂¹ = ẋ - θ̇ cos φ` of the rolling coin. -/
def coinConstraintFun1 (q v : ℝ × ℝ × ℝ × ℝ) : ℝ := v.1 - v.2.2.1 * Real.cos q.2.2.2

/-- Second fiberwise constraint function `μ̂² = ẏ - θ̇ sin φ` of the rolling coin. -/
def coinConstraintFun2 (q v : ℝ × ℝ × ℝ × ℝ) : ℝ := v.2.1 - v.2.2.1 * Real.sin q.2.2.2

/-- Constraint distribution `D_q = ker μ¹_q ⊓ ker μ²_q ⊆ ℝ⁴` of the rolling coin. -/
def coinConstraintDist (q : ℝ × ℝ × ℝ × ℝ) : Submodule ℝ (ℝ × ℝ × ℝ × ℝ) :=
  LinearMap.ker (coinConstraintForm1 q) ⊓ LinearMap.ker (coinConstraintForm2 q)

@[simp] theorem mem_coinConstraintDist_iff (q v : ℝ × ℝ × ℝ × ℝ) :
    v ∈ coinConstraintDist q ↔
      v.1 - v.2.2.1 * Real.cos q.2.2.2 = 0 ∧ v.2.1 - v.2.2.1 * Real.sin q.2.2.2 = 0 := by
  unfold coinConstraintDist
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    coinConstraintForm1_apply, coinConstraintForm2_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- First span generator `X₁ = (cos φ, sin φ, 1, 0)` of `D` for the rolling coin. -/
def coinDistVec1 (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Real.cos q.2.2.2, Real.sin q.2.2.2, 1, 0)

/-- Second span generator `X₂ = (0, 0, 0, 1)` of `D` for the rolling coin. -/
def coinDistVec2 : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)

/-- Span characterization `D_q = span {X₁(q), X₂}` for the vertical rolling coin. -/
theorem coinConstraintDist_eq_span (q : ℝ × ℝ × ℝ × ℝ) :
    coinConstraintDist q =
      Submodule.span ℝ ({coinDistVec1 q, coinDistVec2} : Set (ℝ × ℝ × ℝ × ℝ)) := by
  apply le_antisymm
  · intro v hv
    rw [mem_coinConstraintDist_iff] at hv
    have hdecomp : v = v.2.2.1 • coinDistVec1 q + v.2.2.2 • coinDistVec2 := by
      unfold coinDistVec1 coinDistVec2
      ext
      · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; linarith [hv.1]
      · dsimp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul]
        linarith [hv.2]
      · dsimp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul]; ring
      · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · rw [SetLike.mem_coe, mem_coinConstraintDist_iff]
      unfold coinDistVec1
      exact ⟨by ring, by ring⟩
    · rw [SetLike.mem_coe, mem_coinConstraintDist_iff]
      unfold coinDistVec2
      exact ⟨by ring, by ring⟩

/-- First component `û₁ = -m θ̇ φ̇ sin φ` of the invariant control law for the rolling coin. -/
def coinInvariantControl1 (m : ℝ) (q v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -m * v.2.2.1 * v.2.2.2 * Real.sin q.2.2.2

/-- Second component `û₂ = m θ̇ φ̇ cos φ` of the invariant control law for the rolling coin. -/
def coinInvariantControl2 (m : ℝ) (q v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  m * v.2.2.1 * v.2.2.2 * Real.cos q.2.2.2

/-- Transversality pairing matrix `C^{ab} = μ^b(Y^a)` for the vertical rolling coin. -/
def coinPairingMatrix (m I φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then if b = 0 then 1 / m + Real.cos φ ^ 2 / I else Real.cos φ * Real.sin φ / I
    else if b = 0 then Real.cos φ * Real.sin φ / I else 1 / m + Real.sin φ ^ 2 / I

/-- Exact inverse matrix `C_{ab}` of `coinPairingMatrix m I φ`. -/
def coinPairingInvMatrix (m I φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (m / (I + m)) • Matrix.of fun a b ↦
    if a = 0 then if b = 0 then I + m * Real.sin φ ^ 2 else -m * Real.cos φ * Real.sin φ
    else if b = 0 then -m * Real.cos φ * Real.sin φ else I + m * Real.cos φ ^ 2

/-- Entrywise identification `coinPairingMatrix m I φ a b = μ^b(Y^a)`. -/
theorem coinPairingMatrix_eq_eval (m I J : ℝ) (q : ℝ × ℝ × ℝ × ℝ) (a b : Fin 2) :
    coinPairingMatrix m I q.2.2.2 a b =
      (if b = 0 then coinConstraintForm1 q else coinConstraintForm2 q)
        (if a = 0 then coinControlField1 m I J q else coinControlField2 m I J q) := by
  fin_cases a <;> fin_cases b <;>
    simp [coinPairingMatrix, coinControlField1, coinControlField2] <;> ring

/-- Mutual inverse identities `C * C⁻¹ = 1` and `C⁻¹ * C = 1` for the rolling coin. -/
theorem coinPairingMatrix_inv {m I : ℝ} (hm : m ≠ 0) (hI : I ≠ 0) (hIm : I + m ≠ 0) (φ : ℝ) :
    coinPairingMatrix m I φ * coinPairingInvMatrix m I φ = 1 ∧
      coinPairingInvMatrix m I φ * coinPairingMatrix m I φ = 1 := by
  refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, coinPairingMatrix, coinPairingInvMatrix,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, ↓reduceIte, Matrix.one_apply_eq,
      Matrix.one_apply_ne] <;>
    (field_simp [hm, hI, hIm]; simp (config := { failIfUnchanged := false }) only [Real.sin_sq];
      ring)

/-- First component `u^*₁` of the simplified stabilizing control law for the rolling coin. -/
def coinStabilizingControl1 (m I : ℝ) (q v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (m ^ 2 / (I + m)) *
    ((I / m) * (-v.1 + v.2.2.1 * Real.cos q.2.2.2 - v.2.2.2 * v.2.2.1 * Real.sin q.2.2.2) +
      v.2.1 * Real.cos q.2.2.2 * Real.sin q.2.2.2 - v.2.2.2 * v.2.2.1 * Real.sin q.2.2.2 -
      v.1 * Real.sin q.2.2.2 ^ 2)

/-- Second component `u^*₂` of the simplified stabilizing control law for the rolling coin. -/
def coinStabilizingControl2 (m I : ℝ) (q v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (m ^ 2 / (I + m)) *
    (v.1 * Real.cos q.2.2.2 * Real.sin q.2.2.2 + v.2.2.2 * v.2.2.1 * Real.cos q.2.2.2 -
      v.2.1 * Real.cos q.2.2.2 ^ 2 +
      (I / m) * (-v.2.1 + v.2.2.1 * Real.sin q.2.2.2 + v.2.2.2 * v.2.2.1 * Real.cos q.2.2.2))

/-- Equivalence of `(u^*₁, u^*₂)` with the matrix product `C_{ab} c_b` for the rolling coin. -/
theorem coinStabilizingControl_eq_inv_mulVec {m : ℝ} (hm : m ≠ 0) (I : ℝ)
    (q v : ℝ × ℝ × ℝ × ℝ) :
    ![coinStabilizingControl1 m I q v, coinStabilizingControl2 m I q v] =
      coinPairingInvMatrix m I q.2.2.2 *ᵥ
        ![-v.1 + v.2.2.1 * Real.cos q.2.2.2 - v.2.2.2 * v.2.2.1 * Real.sin q.2.2.2,
          -v.2.1 + v.2.2.1 * Real.sin q.2.2.2 + v.2.2.2 * v.2.2.1 * Real.cos q.2.2.2] := by
  ext a
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coinPairingInvMatrix,
      coinStabilizingControl1, coinStabilizingControl2]
  · field_simp [hm]; ring_nf; simp only [Real.sin_sq, sin_cube_eq]; ring
  · field_simp [hm]; ring_nf; simp only [Real.sin_sq]; ring

/-- Coincidence `(u^*₁, u^*₂) = (û₁, û₂)` on `D_q` for the rolling coin. -/
theorem coinStabilizingControl_eq_invariant_of_mem {m I : ℝ} (hIm : I + m ≠ 0)
    {q v : ℝ × ℝ × ℝ × ℝ} (hv : v ∈ coinConstraintDist q) :
    coinStabilizingControl1 m I q v = coinInvariantControl1 m q v ∧
      coinStabilizingControl2 m I q v = coinInvariantControl2 m q v := by
  rw [mem_coinConstraintDist_iff] at hv
  have hx : v.1 = v.2.2.1 * Real.cos q.2.2.2 := sub_eq_zero.mp hv.1
  have hy : v.2.1 = v.2.2.1 * Real.sin q.2.2.2 := sub_eq_zero.mp hv.2
  refine ⟨?_, ?_⟩
  · unfold coinStabilizingControl1 coinInvariantControl1; rw [hx, hy]
    by_cases hm : m = 0
    · subst hm; simp
    · field_simp [hm, hIm]; ring
  · unfold coinStabilizingControl2 coinInvariantControl2; rw [hx, hy]
    by_cases hm : m = 0
    · subst hm; simp
    · field_simp [hm, hIm]; ring

/-- Controlled Lagrangian trajectory condition for the vertical rolling coin:
`m ẍ = u₁`, `m ÿ = u₂`, `I θ̈ = -u₁ cos φ - u₂ sin φ`, `J φ̈ = u₁ + u₂`. -/
structure IsCoinControlledTrajectory (m I J : ℝ) (u₁ u₂ : ℝ → ℝ)
    (x y θ φ : ℝ → ℝ) : Prop where
  /-- Second-order smoothness of `x`. -/ contDiff_x : ContDiff ℝ 2 x
  /-- Second-order smoothness of `y`. -/ contDiff_y : ContDiff ℝ 2 y
  /-- Second-order smoothness of `θ`. -/ contDiff_θ : ContDiff ℝ 2 θ
  /-- Second-order smoothness of `φ`. -/ contDiff_φ : ContDiff ℝ 2 φ
  /-- Acceleration `m ẍ = u₁`. -/ accel_x : ∀ t : ℝ, m * deriv (deriv x) t = u₁ t
  /-- Acceleration `m ÿ = u₂`. -/ accel_y : ∀ t : ℝ, m * deriv (deriv y) t = u₂ t
  /-- Angular heading `I θ̈ = -u₁ cos φ - u₂ sin φ`. -/
  accel_θ : ∀ t : ℝ, I * deriv (deriv θ) t = -u₁ t * Real.cos (φ t) - u₂ t * Real.sin (φ t)
  /-- Steering angle `J φ̈ = u₁ + u₂`. -/ accel_φ : ∀ t : ℝ, J * deriv (deriv φ) t = u₁ t + u₂ t

/-- First constraint function `μ̂¹` evaluated along `(x(t), y(t), θ(t), φ(t))`. -/
def coinConstraintAlong1 (x y θ φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  coinConstraintFun1 (x t, y t, θ t, φ t) (deriv x t, deriv y t, deriv θ t, deriv φ t)

/-- Second constraint function `μ̂²` evaluated along `(x(t), y(t), θ(t), φ(t))`. -/
def coinConstraintAlong2 (x y θ φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  coinConstraintFun2 (x t, y t, θ t, φ t) (deriv x t, deriv y t, deriv θ t, deriv φ t)

private lemma hasDerivAt_coinConstraintAlong1 {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ) (t : ℝ) :
    HasDerivAt (coinConstraintAlong1 x y θ φ)
      ((1 / m + Real.cos (φ t) ^ 2 / I) * u₁ t + (Real.cos (φ t) * Real.sin (φ t) / I) * u₂ t +
        deriv θ t * deriv φ t * Real.sin (φ t)) t := by
  have hx1 := (htraj.contDiff_x.differentiable_deriv_two t).hasDerivAt
  have hθ1 := (htraj.contDiff_θ.differentiable_deriv_two t).hasDerivAt
  have hφ0 := (htraj.contDiff_φ.differentiable (by decide) t).hasDerivAt
  have hx2 : deriv (deriv x) t = u₁ t / m := (eq_div_iff hm.ne').2 (by linarith [htraj.accel_x t])
  have hθ2 : deriv (deriv θ) t = (-u₁ t * Real.cos (φ t) - u₂ t * Real.sin (φ t)) / I :=
    (eq_div_iff hI.ne').2 (by linarith [htraj.accel_θ t])
  unfold coinConstraintAlong1 coinConstraintFun1
  refine (hx1.sub (hθ1.mul hφ0.cos)).congr_deriv ?_
  rw [hx2, hθ2]; field_simp [hm.ne', hI.ne']; ring

private lemma hasDerivAt_coinConstraintAlong2 {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ) (t : ℝ) :
    HasDerivAt (coinConstraintAlong2 x y θ φ)
      ((Real.cos (φ t) * Real.sin (φ t) / I) * u₁ t + (1 / m + Real.sin (φ t) ^ 2 / I) * u₂ t -
        deriv θ t * deriv φ t * Real.cos (φ t)) t := by
  have hy1 := (htraj.contDiff_y.differentiable_deriv_two t).hasDerivAt
  have hθ1 := (htraj.contDiff_θ.differentiable_deriv_two t).hasDerivAt
  have hφ0 := (htraj.contDiff_φ.differentiable (by decide) t).hasDerivAt
  have hy2 : deriv (deriv y) t = u₂ t / m := (eq_div_iff hm.ne').2 (by linarith [htraj.accel_y t])
  have hθ2 : deriv (deriv θ) t = (-u₁ t * Real.cos (φ t) - u₂ t * Real.sin (φ t)) / I :=
    (eq_div_iff hI.ne').2 (by linarith [htraj.accel_θ t])
  unfold coinConstraintAlong2 coinConstraintFun2
  refine (hy1.sub (hθ1.mul hφ0.sin)).congr_deriv ?_
  rw [hy2, hθ2]; field_simp [hm.ne', hI.ne']; ring

private lemma hasDerivAt_coinConstraintAlong1_stabilizing {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ)
    (hu₁ : ∀ t : ℝ, u₁ t = coinStabilizingControl1 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    (hu₂ : ∀ t : ℝ, u₂ t = coinStabilizingControl2 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t)) (t : ℝ) :
    HasDerivAt (coinConstraintAlong1 x y θ φ) (-coinConstraintAlong1 x y θ φ t) t := by
  have hIm : I + m ≠ 0 := by linarith
  refine (hasDerivAt_coinConstraintAlong1 hm hI htraj t).congr_deriv ?_
  rw [hu₁ t, hu₂ t]
  unfold coinStabilizingControl1 coinStabilizingControl2 coinConstraintAlong1 coinConstraintFun1
  field_simp [hm.ne', hI.ne', hIm]; ring_nf; simp only [Real.sin_sq]; ring

private lemma hasDerivAt_coinConstraintAlong2_stabilizing {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ)
    (hu₁ : ∀ t : ℝ, u₁ t = coinStabilizingControl1 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    (hu₂ : ∀ t : ℝ, u₂ t = coinStabilizingControl2 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t)) (t : ℝ) :
    HasDerivAt (coinConstraintAlong2 x y θ φ) (-coinConstraintAlong2 x y θ φ t) t := by
  have hIm : I + m ≠ 0 := by linarith
  refine (hasDerivAt_coinConstraintAlong2 hm hI htraj t).congr_deriv ?_
  rw [hu₁ t, hu₂ t]
  unfold coinStabilizingControl1 coinStabilizingControl2 coinConstraintAlong2 coinConstraintFun2
  field_simp [hm.ne', hI.ne', hIm]; ring_nf; simp only [Real.sin_sq, sin_cube_eq]; ring

/-- Closed-loop ODE `deriv μ̂¹_traj t = -μ̂¹_traj t` and `deriv μ̂²_traj t = -μ̂²_traj t`
under `(u^*₁, u^*₂)` in Example 3. -/
theorem deriv_coinConstraintAlong_stabilizing {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ)
    (hu₁ : ∀ t : ℝ, u₁ t = coinStabilizingControl1 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    (hu₂ : ∀ t : ℝ, u₂ t = coinStabilizingControl2 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t)) (t : ℝ) :
    deriv (coinConstraintAlong1 x y θ φ) t = -coinConstraintAlong1 x y θ φ t ∧
      deriv (coinConstraintAlong2 x y θ φ) t = -coinConstraintAlong2 x y θ φ t :=
  ⟨(hasDerivAt_coinConstraintAlong1_stabilizing hm hI htraj hu₁ hu₂ t).deriv,
   (hasDerivAt_coinConstraintAlong2_stabilizing hm hI htraj hu₁ hu₂ t).deriv⟩

/-- Exponential convergence `μ̂¹_traj t = μ̂¹_traj t₀ * exp(-(t - t₀))` in Example 3. -/
theorem coinConstraintAlong1_exp_decay {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ)
    (hu₁ : ∀ t : ℝ, u₁ t = coinStabilizingControl1 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    (hu₂ : ∀ t : ℝ, u₂ t = coinStabilizingControl2 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t)) (t t₀ : ℝ) :
    coinConstraintAlong1 x y θ φ t = coinConstraintAlong1 x y θ φ t₀ * Real.exp (-(t - t₀)) :=
  exp_decay_of_hasDerivAt_neg
    (hasDerivAt_coinConstraintAlong1_stabilizing hm hI htraj hu₁ hu₂) t t₀

/-- Exponential convergence `μ̂²_traj t = μ̂²_traj t₀ * exp(-(t - t₀))` in Example 3. -/
theorem coinConstraintAlong2_exp_decay {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ)
    (hu₁ : ∀ t : ℝ, u₁ t = coinStabilizingControl1 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    (hu₂ : ∀ t : ℝ, u₂ t = coinStabilizingControl2 m I (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t)) (t t₀ : ℝ) :
    coinConstraintAlong2 x y θ φ t = coinConstraintAlong2 x y θ φ t₀ * Real.exp (-(t - t₀)) :=
  exp_decay_of_hasDerivAt_neg
    (hasDerivAt_coinConstraintAlong2_stabilizing hm hI htraj hu₁ hu₂) t t₀

/-- Controlled invariance of `D` under `(û₁, û₂)` for the vertical rolling coin. -/
theorem coinConstraintDist_invariant {m I J : ℝ} (hm : 0 < m) (hI : 0 < I)
    {u₁ u₂ x y θ φ : ℝ → ℝ} (htraj : IsCoinControlledTrajectory m I J u₁ u₂ x y θ φ)
    (hu₁ : ∀ t : ℝ, u₁ t = coinInvariantControl1 m (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    (hu₂ : ∀ t : ℝ, u₂ t = coinInvariantControl2 m (x t, y t, θ t, φ t)
      (deriv x t, deriv y t, deriv θ t, deriv φ t))
    {t₀ : ℝ}
    (h₀ : (deriv x t₀, deriv y t₀, deriv θ t₀, deriv φ t₀) ∈
      coinConstraintDist (x t₀, y t₀, θ t₀, φ t₀))
    (t : ℝ) :
    (deriv x t, deriv y t, deriv θ t, deriv φ t) ∈ coinConstraintDist (x t, y t, θ t, φ t) := by
  have hd1 : ∀ s : ℝ, HasDerivAt (coinConstraintAlong1 x y θ φ) 0 s := fun s ↦ by
    refine (hasDerivAt_coinConstraintAlong1 hm hI htraj s).congr_deriv ?_
    rw [hu₁ s, hu₂ s]; unfold coinInvariantControl1 coinInvariantControl2
    field_simp [hm.ne', hI.ne']; ring
  have hd2 : ∀ s : ℝ, HasDerivAt (coinConstraintAlong2 x y θ φ) 0 s := fun s ↦ by
    refine (hasDerivAt_coinConstraintAlong2 hm hI htraj s).congr_deriv ?_
    rw [hu₁ s, hu₂ s]; unfold coinInvariantControl1 coinInvariantControl2
    field_simp [hm.ne', hI.ne']; ring
  rw [mem_coinConstraintDist_iff] at h₀ ⊢
  refine ⟨?_, ?_⟩
  · change coinConstraintAlong1 x y θ φ t = 0
    rw [const_of_hasDerivAt_zero hd1 t t₀]; exact h₀.1
  · change coinConstraintAlong2 x y θ φ t = 0
    rw [const_of_hasDerivAt_zero hd2 t t₀]; exact h₀.2

/-- Benchmark evaluation for Example 3 at `m = 2`, `I = 1.5`, `J = 1.1`,
`q₀ = (1, 1, π, π / 2)`, `v₀ = (0.5, 8, 0.1, -0.1)`. -/
theorem coinBenchmark_eval :
    coinConstraintFun1 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = 0.5 ∧
    coinConstraintFun2 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = 7.9 ∧
    coinInvariantControl1 2 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = 0.02 ∧
    coinInvariantControl2 2 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = 0 ∧
    coinStabilizingControl1 2 1.5 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = -0.98 ∧
    coinStabilizingControl2 2 1.5 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = -237 / 35 ∧
    coinLagrangian 2 1.5 1.1 (1, 1, Real.pi, Real.pi / 2) (0.5, 8, 0.1, -0.1) = 64.263 := by
  unfold coinConstraintFun1 coinConstraintFun2 coinInvariantControl1 coinInvariantControl2
    coinStabilizingControl1 coinStabilizingControl2 coinLagrangian
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num

/-- Non-vacuity witness for Example 3: steady rolling motion at `φ₀ = π / 2` with `m = 2`,
`I = 1.5`, `J = 1.1`. -/
theorem exists_coinClosedLoopTrajectory :
    ∃ (u₁ u₂ x y θ φ : ℝ → ℝ),
      IsCoinControlledTrajectory 2 1.5 1.1 u₁ u₂ x y θ φ ∧
      (∀ t : ℝ, u₁ t = coinStabilizingControl1 2 1.5 (x t, y t, θ t, φ t)
        (deriv x t, deriv y t, deriv θ t, deriv φ t)) ∧
      (∀ t : ℝ, u₂ t = coinStabilizingControl2 2 1.5 (x t, y t, θ t, φ t)
        (deriv x t, deriv y t, deriv θ t, deriv φ t)) := by
  let x : ℝ → ℝ := fun _ ↦ 1
  let y : ℝ → ℝ := fun t ↦ 1 + t
  let θ : ℝ → ℝ := fun t ↦ Real.pi + t
  let φ : ℝ → ℝ := fun _ ↦ Real.pi / 2
  have hdx : ∀ t : ℝ, deriv x t = 0 := fun _ ↦ deriv_const _ _
  have hdy : ∀ t : ℝ, deriv y t = 1 := fun t ↦
    (HasDerivAt.const_add (1 : ℝ) (hasDerivAt_id t)).deriv
  have hdθ : ∀ t : ℝ, deriv θ t = 1 := fun t ↦
    (HasDerivAt.const_add Real.pi (hasDerivAt_id t)).deriv
  have hdφ : ∀ t : ℝ, deriv φ t = 0 := fun _ ↦ deriv_const _ _
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, x, y, θ, φ, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, contDiff_const.add contDiff_id, contDiff_const.add contDiff_id,
      contDiff_const, ?_, ?_, ?_, ?_⟩
    · intro t; rw [show deriv x = fun _ ↦ (0 : ℝ) from funext hdx, deriv_const, mul_zero]
    · intro t; rw [show deriv y = fun _ ↦ (1 : ℝ) from funext hdy, deriv_const, mul_zero]
    · intro t; rw [show deriv θ = fun _ ↦ (1 : ℝ) from funext hdθ, deriv_const, mul_zero]; ring
    · intro t; rw [show deriv φ = fun _ ↦ (0 : ℝ) from funext hdφ, deriv_const, mul_zero, add_zero]
  · intro t; unfold coinStabilizingControl1; rw [hdx t, hdy t, hdθ t, hdφ t]; simp [φ]
  · intro t; unfold coinStabilizingControl2; rw [hdx t, hdy t, hdθ t, hdφ t]; simp [φ]

end Example3RollingCoin

end Papers.arxiv_2411_01692
