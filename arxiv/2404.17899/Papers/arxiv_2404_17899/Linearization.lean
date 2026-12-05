module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna-Monika Muscas, Daniel Pasca, Cristina
   Stoica, "Stability of the regular $n$-gon rotating equilibria with logarithm interaction",
   arXiv:2404.17899, https://arxiv.org/abs/2404.17899. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17899.RelativeEquilibrium
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Analysis.Fourier.CosecantSum
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Co-Rotating Linearization and Fourier Block-Diagonalization

This module formalizes the co-rotating frame transformation, Fréchet linearization around the
regular $n$-gon relative equilibrium, center-of-mass momentum elimination, and discrete Fourier
block-diagonalization of the $4n \times 4n$ linearization matrix into $n$ mode-wise quartic
characteristic polynomials.

## Main declarations

- **Co-rotating frame transformation**: `toCorotating`, `fromCorotating`,
  `toCorotating_fromCorotating`, `fromCorotating_toCorotating`, `corotatingEquilibrium`,
  `toCorotating_ngonRelativeEquilibrium`, `deriv_deriv_toCorotating`, `corotatingRelDisp`,
  `corotatingMass`, `corotatingAccel`, `corotatingAccel_fromCorotating`.
- **Fréchet derivative and linearized force terms**: `logForceMap`, `logForceDeriv`,
  `hasFDerivAt_logForceMap`, `logForceDeriv_equilibrium_outer`,
  `logForceDeriv_equilibrium_central`.
- **Center-of-mass elimination and reduced linearized system**: `HasFixedCenterOfMass`,
  `hasFixedCenterOfMass_corotating_iff`, `sum_ngonRoot_div_sin_sq`, `centralLinCoeffA`,
  `centralLinCoeffA_eq_of_angVelSq`, `linearizedCorotatingAccel`,
  `linearizedCorotatingAccel_reduced`, `star_linearizedCorotatingAccel_reduced`.
- **Block-circulant linearization matrix and Fourier factorization**: `blockD`, `blockN`,
  `blockOmega`, `stiffnessBlockCirculant`, `blockCompanionMatrix`,
  `centralLinearizationMatrix`, `det_sub_blockCompanionMatrix`,
  `charpoly_blockCompanionMatrix`, `modeCoeffC`, `modeStiffnessBlock`, `modeCharPoly`,
  `charpoly_centralLinearizationMatrix`, `counterexample_eq_main_lin_delta_typo`.

## Source correspondence

Anchored to `main.tex` (Section 3):

- `\label{st2}`: `toCorotating`, `fromCorotating`.
- `\label{st7}`: `corotatingEquilibrium`, `toCorotating_ngonRelativeEquilibrium`.
- `\label{st3}`: `deriv_deriv_toCorotating`.
- `\label{st4}`, `\label{st6}`: `corotatingRelDisp`, `corotatingMass`,
  `corotatingAccel`, `corotatingAccel_fromCorotating`.
- `\label{st8}`, `\label{st9}`: `logForceMap`, `logForceDeriv`, `hasFDerivAt_logForceMap`,
  `linearizedCorotatingAccel`.
- `\label{st10}`, `\label{st11}`: `logForceDeriv_equilibrium_outer`,
  `logForceDeriv_equilibrium_central`.
- `\label{st12}`, `\label{st14}`: `HasFixedCenterOfMass`,
  `hasFixedCenterOfMass_corotating_iff`.
- `\label{st15}`, `\label{st20}`:
  `sum_ngonRoot_div_sin_sq`, `centralLinCoeffA`, `centralLinCoeffA_eq_of_angVelSq`,
  `linearizedCorotatingAccel_reduced`, `star_linearizedCorotatingAccel_reduced`.
- `\label{cm1}`–`\label{cm10}`: `blockD`, `blockN`, `blockOmega`, `stiffnessBlockCirculant`,
  `blockCompanionMatrix`, `centralLinearizationMatrix`, `det_sub_blockCompanionMatrix`,
  `charpoly_blockCompanionMatrix`.
- `\label{ee1}`, `\label{eq: main_lin}`: `modeCoeffC`,
  `modeStiffnessBlock`, `modeCharPoly`, `charpoly_centralLinearizationMatrix`,
  `counterexample_eq_main_lin_delta_typo`.

## Formalization Notes

- In `\label{st10}` (`main.tex:387`), the phase factor multiplying `\delta \overline{w}_j` has sign
  `e^{+i\theta_{k-j}}` rather than `e^{-i\theta_{k-j}}` (as subsequently used in `\label{st15}`).
- In `\label{st19}`–`\label{st20}` (`main.tex:466,472`), the summand carries `\delta\overline{w}_k`
  (respectively `\delta w_k`) rather than `\delta\overline{w}_j` (respectively `\delta w_j`).
- In `\label{cm1}` (`main.tex:518`), the `(1, 0)` block is `N_{n-1}` (as in `\label{cm5}` and
  `\label{cm7}`), not `N_1`.
- In `\label{s1}` and `\label{eq: main_lin}` (`main.tex:790,796,807`), the second factor carries
  `n \delta_{j=n-1}` (matching `\label{ee1}` and `\label{s14}`) rather than a duplicate
  `n \delta_{j=1}`.
-/

namespace Papers.arxiv_2404_17899

open scoped Kronecker Matrix

public section

/-! ### Co-rotating frame transformation -/

/-- Transformation into the co-rotating frame `w_j(t) = exp(-I * (ω * t + 2 * π * j / n)) * z_j(t)`
repositioning each outer equilibrium vertex onto the positive real axis. -/
@[expose] noncomputable def toCorotating (ω : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ → ℂ)
    (j : Fin (n + 1)) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * z j t

/-- Inverse transformation from the co-rotating frame back to inertial coordinates:
`z_j(t) = exp(I * (ω * t + 2 * π * j / n)) * w_j(t)`. -/
@[expose] noncomputable def fromCorotating (ω : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ → ℂ)
    (j : Fin (n + 1)) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * w j t

/-- Definitional unfolding of `toCorotating`. -/
theorem toCorotating_def (ω : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ → ℂ) :
    toCorotating ω n z = fun (j : Fin (n + 1)) (t : ℝ) ↦
      Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * z j t :=
  rfl

/-- Definitional unfolding of `fromCorotating`. -/
theorem fromCorotating_def (ω : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ → ℂ) :
    fromCorotating ω n w = fun (j : Fin (n + 1)) (t : ℝ) ↦
      Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * w j t :=
  rfl

@[simp, grind =]
theorem toCorotating_apply (ω : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ → ℂ)
    (j : Fin (n + 1)) (t : ℝ) :
    toCorotating ω n z j t =
      Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * z j t :=
  rfl

@[simp, grind =]
theorem fromCorotating_apply (ω : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ → ℂ)
    (j : Fin (n + 1)) (t : ℝ) :
    fromCorotating ω n w j t =
      Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * w j t :=
  rfl

@[simp, grind =]
theorem toCorotating_fromCorotating (ω : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ → ℂ) :
    toCorotating ω n (fromCorotating ω n w) = w := by
  ext j t
  simp only [toCorotating_apply, fromCorotating_apply, ← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * ((ω : ℂ) * t + ngonAngle n j) +
      Complex.I * ((ω : ℂ) * t + ngonAngle n j) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

@[simp, grind =]
theorem fromCorotating_toCorotating (ω : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ → ℂ) :
    fromCorotating ω n (toCorotating ω n z) = z := by
  ext j t
  simp only [toCorotating_apply, fromCorotating_apply, ← mul_assoc, ← Complex.exp_add]
  have h0 : Complex.I * ((ω : ℂ) * t + ngonAngle n j) +
      -Complex.I * ((ω : ℂ) * t + ngonAngle n j) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Stationary configuration of the regular $n$-gon relative equilibrium in the co-rotating
frame: `w_{j,e} = r` for `0 ≤ j < n` and `w_{n,e} = 0`. -/
noncomputable def corotatingEquilibrium (r : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℂ :=
  Fin.lastCases 0 (fun _ ↦ (r : ℂ)) i

@[simp, grind =]
theorem corotatingEquilibrium_castSucc (r : ℝ) (n : ℕ) (j : Fin n) :
    corotatingEquilibrium r n j.castSucc = (r : ℂ) := by
  simp [corotatingEquilibrium]

@[simp, grind =]
theorem corotatingEquilibrium_last (r : ℝ) (n : ℕ) :
    corotatingEquilibrium r n (Fin.last n) = 0 := by
  simp [corotatingEquilibrium]

/-- Co-rotating coordinates send `ngonRelativeEquilibrium` to `corotatingEquilibrium`. -/
theorem toCorotating_ngonRelativeEquilibrium (r ω : ℝ) (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    toCorotating ω n (ngonRelativeEquilibrium r ω n) i t = corotatingEquilibrium r n i := by
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp only [toCorotating_apply, ngonRelativeEquilibrium_castSucc,
      corotatingEquilibrium_castSucc, Fin.val_castSucc]
    calc
      Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j)) *
          ((r : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j)))
        = (r : ℂ) * (Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j)) *
            Complex.exp (Complex.I * ((ω : ℂ) * t + ngonAngle n j))) := by ring
      _ = (r : ℂ) * Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j) +
            Complex.I * ((ω : ℂ) * t + ngonAngle n j)) := by rw [Complex.exp_add]
      _ = (r : ℂ) := by
            have h0 : -Complex.I * ((ω : ℂ) * t + ngonAngle n j) +
                Complex.I * ((ω : ℂ) * t + ngonAngle n j) = 0 := by ring
            rw [h0, Complex.exp_zero, mul_one]

private lemma deriv_neg_phase_exp (ω : ℝ) (θ : ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * ((ω : ℂ) * u + θ)))
      (Complex.exp (-Complex.I * ((ω : ℂ) * t + θ)) * (-Complex.I * ω)) t := by
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun u : ℝ ↦ -Complex.I * ((ω : ℂ) * u + θ)) (-Complex.I * ω) t := by
    simpa using ((hid.const_mul (ω : ℂ)).add_const (θ : ℂ)).const_mul (-Complex.I)
  exact hlin.cexp

/-- Second time derivative in the co-rotating frame: for twice-differentiable `z j`,
`ddot w_j = ω^2 * w_j - 2 * I * ω * dot w_j + exp(-I * (ω * t + θ_j)) * ddot z_j`. -/
theorem deriv_deriv_toCorotating (ω : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ → ℂ)
    (j : Fin (n + 1)) (hz1 : Differentiable ℝ (z j))
    (hz2 : Differentiable ℝ (deriv (z j))) (t : ℝ) :
    deriv (deriv (toCorotating ω n z j)) t =
      (ω : ℂ) ^ 2 * toCorotating ω n z j t -
        2 * Complex.I * ω * deriv (toCorotating ω n z j) t +
        Complex.exp (-Complex.I * ((ω : ℂ) * t + ngonAngle n j)) * deriv (deriv (z j)) t := by
  set φ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * ((ω : ℂ) * u + ngonAngle n j))
  have hφ : ∀ u : ℝ, HasDerivAt φ (φ u * (-Complex.I * ω)) u := fun u ↦
    deriv_neg_phase_exp ω (ngonAngle n j) u
  have hd1_fn : deriv (toCorotating ω n z j) =
      fun u ↦ φ u * (-Complex.I * ω) * z j u + φ u * deriv (z j) u := by
    ext u
    have hmul : HasDerivAt (fun s ↦ φ s * z j s)
        (φ u * (-Complex.I * ω) * z j u + φ u * deriv (z j) u) u :=
      (hφ u).mul (hz1 u).hasDerivAt
    exact hmul.deriv
  have hd1_t : deriv (toCorotating ω n z j) t =
      φ t * (-Complex.I * ω) * z j t + φ t * deriv (z j) t :=
    congrFun hd1_fn t
  have ht1 : HasDerivAt (fun u ↦ φ u * (-Complex.I * ω) * z j u)
      ((φ t * (-Complex.I * ω) * (-Complex.I * ω)) * z j t +
        (φ t * (-Complex.I * ω)) * deriv (z j) t) t :=
    ((hφ t).mul_const (-Complex.I * ω)).mul (hz1 t).hasDerivAt
  have ht2 : HasDerivAt (fun u ↦ φ u * deriv (z j) u)
      ((φ t * (-Complex.I * ω)) * deriv (z j) t + φ t * deriv (deriv (z j)) t) t :=
    (hφ t).mul (hz2 t).hasDerivAt
  have hd2 : deriv (deriv (toCorotating ω n z j)) t =
      (φ t * (-Complex.I * ω) * (-Complex.I * ω)) * z j t +
        2 * ((φ t * (-Complex.I * ω)) * deriv (z j) t) +
        φ t * deriv (deriv (z j)) t := by
    have hsum_deriv :
        deriv (fun u ↦ φ u * (-Complex.I * ω) * z j u + φ u * deriv (z j) u) t =
          (φ t * (-Complex.I * ω) * (-Complex.I * ω)) * z j t +
            (φ t * (-Complex.I * ω)) * deriv (z j) t +
            ((φ t * (-Complex.I * ω)) * deriv (z j) t + φ t * deriv (deriv (z j)) t) :=
      (ht1.add ht2).deriv
    rw [hd1_fn, hsum_deriv]
    ring
  rw [hd2, hd1_t]
  change (φ t * (-Complex.I * ω) * (-Complex.I * ω)) * z j t +
      2 * ((φ t * (-Complex.I * ω)) * deriv (z j) t) +
      φ t * deriv (deriv (z j)) t =
    (ω : ℂ) ^ 2 * (φ t * z j t) -
      2 * Complex.I * ω * (φ t * (-Complex.I * ω) * z j t + φ t * deriv (z j) t) +
      φ t * deriv (deriv (z j)) t
  linear_combination -φ t * (ω : ℂ) ^ 2 * z j t * Complex.I_sq

/-- Co-rotating relative displacement `ε_{k, j} = w_k * exp(I * (θ_k - θ_j)) - w_j`. -/
@[expose] noncomputable def corotatingRelDisp (n : ℕ) (w : Fin (n + 1) → ℂ)
    (k j : Fin (n + 1)) : ℂ :=
  w k * Complex.exp (Complex.I * ((ngonAngle n k : ℂ) - ngonAngle n j)) - w j

/-- Definitional unfolding of `corotatingRelDisp`. -/
theorem corotatingRelDisp_def (n : ℕ) (w : Fin (n + 1) → ℂ) (k j : Fin (n + 1)) :
    corotatingRelDisp n w k j =
      w k * Complex.exp (Complex.I * ((ngonAngle n k : ℂ) - ngonAngle n j)) - w j :=
  rfl

@[simp, grind =]
theorem corotatingRelDisp_apply (n : ℕ) (w : Fin (n + 1) → ℂ) (k j : Fin (n + 1)) :
    corotatingRelDisp n w k j =
      w k * Complex.exp (Complex.I * ((ngonAngle n k : ℂ) - ngonAngle n j)) - w j :=
  rfl

private lemma exp_I_ngonAngle_sub_castSucc (n : ℕ) (k j : Fin n) :
    Complex.exp (Complex.I * ((ngonAngle n k.castSucc : ℂ) - ngonAngle n j.castSucc)) =
      ngonRoot n (k - j).val := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmod : (k.val : ℤ) - (j.val : ℤ) ≡ ((k - j).val : ℤ) [ZMOD (n : ℤ)] := by
    rw [Fin.val_sub]
    have h1 : (((n - j.val) + k.val) % n : ℕ) ≡ (n - j.val + k.val : ℕ) [ZMOD (n : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ n)
    have hjle : j.val ≤ n := j.isLt.le
    have h2 : ((n - j.val + k.val : ℕ) : ℤ) = (n : ℤ) + ((k.val : ℤ) - (j.val : ℤ)) := by
      omega
    have h3 : (n : ℤ) + ((k.val : ℤ) - (j.val : ℤ)) ≡ (k.val : ℤ) - (j.val : ℤ) [ZMOD (n : ℤ)] := by
      simp
    exact (h1.trans (h2 ▸ h3)).symm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hdiff_eq : ((k.val : ℂ) - (j.val : ℂ)) = ((k - j).val : ℂ) + (n : ℂ) * (q : ℂ) := by
    have hq' : (k.val : ℤ) - (j.val : ℤ) = ((k - j).val : ℤ) + (n : ℤ) * q := by linarith
    exact_mod_cast hq'
  have hang : Complex.I * ((ngonAngle n k.castSucc : ℂ) - ngonAngle n j.castSucc) =
      Complex.I * (ngonAngle n (k - j).val : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [ngonAngle_def, Fin.val_castSucc]
    push_cast
    have h1 : (2 * Real.pi * (k.val : ℂ) / (n : ℂ)) - (2 * Real.pi * (j.val : ℂ) / (n : ℂ)) =
        2 * Real.pi * ((k.val : ℂ) - (j.val : ℂ)) / (n : ℂ) := by ring
    rw [h1, hdiff_eq]
    field_simp [hn0]
  rw [hang, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ngonRoot_def]

private lemma exp_I_ngonAngle_last_sub_castSucc (n : ℕ) (j : Fin n) :
    Complex.exp (Complex.I * ((ngonAngle n (Fin.last n) : ℂ) - ngonAngle n j.castSucc)) =
      star (ngonRoot n j.val) := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hang : Complex.I * ((ngonAngle n (Fin.last n) : ℂ) - ngonAngle n j.castSucc) =
      (-Complex.I * (ngonAngle n j.val : ℂ)) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    simp only [ngonAngle_def, Fin.val_last, Fin.val_castSucc]
    push_cast
    have hcancel : (2 * Real.pi * (n : ℂ) / (n : ℂ)) = 2 * Real.pi :=
      mul_div_cancel_right₀ _ hn0
    rw [hcancel]
    ring
  rw [hang, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ngonRoot_def,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Outer-to-outer co-rotating relative displacement:
`ε_{k, j} = w_k * exp(2 * π * I * (k - j) / n) - w_j`. -/
theorem corotatingRelDisp_castSucc (n : ℕ) (w : Fin (n + 1) → ℂ) (k j : Fin n) :
    corotatingRelDisp n w k.castSucc j.castSucc =
      w k.castSucc * ngonRoot n (k - j).val - w j.castSucc := by
  rw [corotatingRelDisp_apply, exp_I_ngonAngle_sub_castSucc]

/-- Central-to-outer co-rotating relative displacement:
`ε_{n, j} = w_n * exp(-2 * π * I * j / n) - w_j`. -/
theorem corotatingRelDisp_last_castSucc (n : ℕ) (w : Fin (n + 1) → ℂ) (j : Fin n) :
    corotatingRelDisp n w (Fin.last n) j.castSucc =
      w (Fin.last n) * star (ngonRoot n j.val) - w j.castSucc := by
  rw [corotatingRelDisp_apply, exp_I_ngonAngle_last_sub_castSucc]

/-- Dimensionless mass weights `m_k`: `μ` for outer bodies `k < n` and `1` for the central body
`k = n`. -/
def corotatingMass (μ : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  Fin.lastCases 1 (fun _ ↦ μ) k

@[simp, grind =]
theorem corotatingMass_castSucc (μ : ℝ) (n : ℕ) (j : Fin n) :
    corotatingMass μ n j.castSucc = μ := by
  simp [corotatingMass]

@[simp, grind =]
theorem corotatingMass_last (μ : ℝ) (n : ℕ) :
    corotatingMass μ n (Fin.last n) = 1 := by
  simp [corotatingMass]

/-- Co-rotating interaction acceleration sum `∑_{k ≠ j} m_k * ε_{k, j} / |ε_{k, j}|^2`. -/
noncomputable def corotatingAccel (μ : ℝ) (n : ℕ) (w : Fin (n + 1) → ℂ) (j : Fin n) : ℂ :=
  ∑ k ∈ Finset.univ.erase j.castSucc,
    (corotatingMass μ n k : ℂ) * corotatingRelDisp n w k j.castSucc /
      (Complex.normSq (corotatingRelDisp n w k j.castSucc) : ℂ)

/-- Transformation of the inertial logarithmic $(n + 1)$-body acceleration into co-rotating
coordinates. -/
theorem corotatingAccel_fromCorotating (ω μ : ℝ) (n : ℕ) (w : Fin (n + 1) → ℂ) (j : Fin n) :
    Complex.exp (-Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc)) *
        logAccel n μ (fun i ↦ fromCorotating ω n (fun m _ ↦ w m) i 0) j =
      corotatingAccel μ n w j := by
  set φj : ℂ := Complex.exp (-Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc))
  set w_t : Fin (n + 1) → ℝ → ℂ := fun m _ ↦ w m
  have hphase : ∀ i : Fin (n + 1),
      φj * fromCorotating ω n w_t i 0 =
        w i * Complex.exp (Complex.I * ((ngonAngle n i : ℂ) - ngonAngle n j.castSucc)) := by
    intro i
    simp only [φj, fromCorotating_apply, w_t]
    calc
      Complex.exp (-Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc)) *
          (Complex.exp (Complex.I * ((ω : ℂ) * 0 + ngonAngle n i)) * w i)
        = w i * (Complex.exp (-Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc)) *
            Complex.exp (Complex.I * ((ω : ℂ) * 0 + ngonAngle n i))) := by ring
      _ = w i * Complex.exp (-Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc) +
            Complex.I * ((ω : ℂ) * 0 + ngonAngle n i)) := by rw [Complex.exp_add]
      _ = w i * Complex.exp (Complex.I * ((ngonAngle n i : ℂ) - ngonAngle n j.castSucc)) := by
            congr 2; ring
  have hdisp : ∀ i : Fin (n + 1),
      φj * (fromCorotating ω n w_t i 0 - fromCorotating ω n w_t j.castSucc 0) =
        corotatingRelDisp n w i j.castSucc := by
    intro i
    rw [mul_sub, hphase i, hphase j.castSucc, corotatingRelDisp_apply]
    have h0 : Complex.I * ((ngonAngle n j.castSucc : ℂ) - ngonAngle n j.castSucc) = 0 := by ring
    rw [h0, Complex.exp_zero, mul_one]
  have hnormSq : ∀ i : Fin (n + 1),
      Complex.normSq (fromCorotating ω n w_t i 0 - fromCorotating ω n w_t j.castSucc 0) =
        Complex.normSq (corotatingRelDisp n w i j.castSucc) := by
    intro i
    rw [← hdisp i, Complex.normSq_mul]
    have hφ1 : Complex.normSq φj = 1 := by
      have hang : -Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc) =
          ((-(ω * 0 + ngonAngle n j.castSucc) : ℝ) : ℂ) * Complex.I := by
        simp [mul_comm]
      rw [show φj = Complex.exp (-Complex.I * ((ω : ℂ) * 0 + ngonAngle n j.castSucc)) from rfl,
        hang, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [hφ1, one_mul]
  rw [logAccel_def, corotatingAccel, mul_add]
  have hcentral :
      φj * (-(fromCorotating ω n w_t j.castSucc 0 - fromCorotating ω n w_t (Fin.last n) 0) /
          (Complex.normSq (fromCorotating ω n w_t j.castSucc 0 -
            fromCorotating ω n w_t (Fin.last n) 0) : ℂ)) =
        (corotatingMass μ n (Fin.last n) : ℂ) * corotatingRelDisp n w (Fin.last n) j.castSucc /
          (Complex.normSq (corotatingRelDisp n w (Fin.last n) j.castSucc) : ℂ) := by
    have hsub : -(fromCorotating ω n w_t j.castSucc 0 - fromCorotating ω n w_t (Fin.last n) 0) =
        fromCorotating ω n w_t (Fin.last n) 0 - fromCorotating ω n w_t j.castSucc 0 := by ring
    rw [hsub, ← mul_div_assoc, hdisp (Fin.last n), corotatingMass_last, Complex.ofReal_one, one_mul]
    congr 1
    have hn : Complex.normSq (fromCorotating ω n w_t j.castSucc 0 -
        fromCorotating ω n w_t (Fin.last n) 0) =
        Complex.normSq (corotatingRelDisp n w (Fin.last n) j.castSucc) := by
      rw [← hnormSq (Fin.last n), ← Complex.normSq_neg, neg_sub]
    exact congrArg Complex.ofReal hn
  have houter :
      φj * ∑ k ∈ Finset.univ.erase j,
          (μ : ℂ) * (fromCorotating ω n w_t k.castSucc 0 - fromCorotating ω n w_t j.castSucc 0) /
            (Complex.normSq (fromCorotating ω n w_t k.castSucc 0 -
              fromCorotating ω n w_t j.castSucc 0) : ℂ) =
        ∑ k ∈ Finset.univ.erase j,
          (corotatingMass μ n k.castSucc : ℂ) * corotatingRelDisp n w k.castSucc j.castSucc /
            (Complex.normSq (corotatingRelDisp n w k.castSucc j.castSucc) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [corotatingMass_castSucc, ← hnormSq k.castSucc, ← hdisp k.castSucc]
    ring
  rw [hcentral, houter]
  have hsplit : Finset.univ.erase j.castSucc =
      insert (Fin.last n) ((Finset.univ.erase j).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_insert, true_or,
        iff_true]
      exact (Fin.castSucc_ne_last j).symm
    · intro k
      simp [Fin.castSucc_inj]
  rw [hsplit, Finset.sum_insert (Finset.mem_map.not.mpr (by
    rintro ⟨k, _, hk⟩
    exact Fin.castSucc_ne_last k hk)), Finset.sum_map]
  rfl

/-! ### Fréchet differential and linearized pairwise force terms -/

/-- Logarithmic interaction force map `ε ↦ ε / |ε|^2` on `ℂ`. -/
noncomputable def logForceMap (ε : ℂ) : ℂ :=
  ε / (Complex.normSq ε : ℂ)

/-- Real-linear Fréchet differential `δ(ε / |ε|^2) = -ε^2 * conj(δε) / |ε|^4` at `ε ≠ 0`. -/
noncomputable def logForceDeriv (ε δε : ℂ) : ℂ :=
  -(ε ^ 2 * star δε) / ((Complex.normSq ε : ℝ) ^ 2 : ℂ)

/-- Algebraic identity `logForceDeriv ε δε = -star δε / (star ε)^2` for `ε ≠ 0`. -/
theorem logForceDeriv_eq_neg_div_star_sq {ε : ℂ} (hε : ε ≠ 0) (δε : ℂ) :
    logForceDeriv ε δε = -(star δε) / (star ε) ^ 2 := by
  have hns : (Complex.normSq ε : ℂ) = ε * star ε := (Complex.mul_conj ε).symm
  have hεs : star ε ≠ 0 := star_ne_zero.mpr hε
  rw [logForceDeriv, hns]
  field_simp [hε, hεs]

/-- Real Fréchet differentiability of `logForceMap` at `ε ≠ 0` with differential
`δε ↦ logForceDeriv ε δε`. -/
theorem hasFDerivAt_logForceMap {ε : ℂ} (hε : ε ≠ 0) :
    HasFDerivAt logForceMap
      ({ toLinearMap :=
          ({ toFun := fun δε ↦ logForceDeriv ε δε
             map_add' := fun x y ↦ by simp [logForceDeriv]; ring
             map_smul' := fun r x ↦ by
               dsimp only [logForceDeriv, RingHom.id_apply]
               rw [Complex.real_smul, Complex.real_smul, star_mul', Complex.star_def,
                 Complex.conj_ofReal]
               ring } : ℂ →ₗ[ℝ] ℂ)
         cont := by
           unfold logForceDeriv
           exact ((continuous_const.mul continuous_star).neg).div_const _ } : ℂ →L[ℝ] ℂ) ε := by
  have hεs : star ε ≠ 0 := star_ne_zero.mpr hε
  have hmap : logForceMap = fun z : ℂ ↦ (star z)⁻¹ := by
    ext z
    by_cases hz : z = 0
    · simp [hz, logForceMap]
    · have hns : (Complex.normSq z : ℂ) = z * star z := (Complex.mul_conj z).symm
      rw [logForceMap, hns]
      field_simp [hz, star_ne_zero.mpr hz]
  rw [hmap]
  have hstar : HasFDerivAt (star : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ε :=
    Complex.conjCLE.hasFDerivAt
  have hinv : HasFDerivAt (fun w : ℂ ↦ w⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(star ε ^ 2)⁻¹)).restrictScalars ℝ) (star ε) :=
    (hasFDerivAt_inv hεs).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun z : ℂ ↦ (star z)⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(star ε ^ 2)⁻¹)).restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ε :=
    HasFDerivAt.comp ε hinv hstar
  convert hcomp using 1
  ext δε
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, Complex.star_def, smul_eq_mul,
    logForceDeriv_eq_neg_div_star_sq hε]
  dsimp
  ring

private lemma star_ngonRoot_eq_inv (n m : ℕ) : star (ngonRoot n m) = (ngonRoot n m)⁻¹ := by
  rw [ngonRoot_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Linearized outer-to-outer force term at the regular $n$-gon relative equilibrium: for `r ≠
0` and `k ≠ j`,
`logForceDeriv ε_{k,j,e} δε_{k,j} =`
`(conj(δw_k) - exp(I * θ_{k-j}) * conj(δw_j)) / (4 r^2 sin^2(π (k-j)/n))`. -/
theorem logForceDeriv_equilibrium_outer {r : ℝ} (hr : r ≠ 0) (n : ℕ) {j k : Fin n} (hkj : k ≠ j)
    (δw : Fin (n + 1) → ℂ) :
    logForceDeriv (corotatingRelDisp n (corotatingEquilibrium r n) k.castSucc j.castSucc)
        (corotatingRelDisp n δw k.castSucc j.castSucc) =
      (star (δw k.castSucc) - ngonRoot n (k - j).val * star (δw j.castSucc)) /
        ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) := by
  have hm₁ : 1 ≤ (k - j).val := by
    have hne : NeZero n := ⟨j.pos.ne'⟩
    refine Nat.one_le_iff_ne_zero.mpr fun h ↦ hkj ?_
    exact sub_eq_zero.mp (Fin.ext h)
  have hmn : (k - j).val < n := (k - j).isLt
  have hsin_ne : Real.sin (Real.pi * ((k - j).val : ℕ) / n) ≠ 0 :=
    PaperLib.Real.sin_pi_mul_div_ne_zero hm₁ hmn
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hroot_ne : ngonRoot n (k - j).val ≠ 0 := ngonRoot_ne_zero n _
  have hsub_ne : ngonRoot n (k - j).val - 1 ≠ 0 := by
    intro h0
    have h1 : ngonRoot n (k - j).val = 1 := sub_eq_zero.mp h0
    have hns : Complex.normSq (ngonRoot n (k - j).val - 1) = 0 := by simp [h1]
    have hroot : ngonRoot n (k - j).val =
        Complex.exp (2 * Real.pi * Complex.I * (((k - j).val : ℤ)) / n) := by
      rw [ngonRoot_def, ngonAngle_def]
      congr 1; push_cast; ring
    rw [hroot, PaperLib.Complex.normSq_exp_two_pi_I_mul_div_sub_one] at hns
    simp only [Int.cast_natCast] at hns
    exact hsin_ne (by nlinarith)
  have heq_disp :
      corotatingRelDisp n (corotatingEquilibrium r n) k.castSucc j.castSucc =
        (r : ℂ) * (ngonRoot n (k - j).val - 1) := by
    rw [corotatingRelDisp_castSucc, corotatingEquilibrium_castSucc,
      corotatingEquilibrium_castSucc]
    ring
  have heq_ne : corotatingRelDisp n (corotatingEquilibrium r n) k.castSucc j.castSucc ≠ 0 := by
    rw [heq_disp]
    exact mul_ne_zero hr_c hsub_ne
  rw [logForceDeriv_eq_neg_div_star_sq heq_ne, heq_disp, corotatingRelDisp_castSucc]
  simp only [star_sub, star_mul', star_ngonRoot_eq_inv, star_one, Complex.star_def,
    Complex.conj_ofReal]
  have hsin_sq : ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) =
      -((r : ℂ) ^ 2 * ((ngonRoot n (k - j).val - 1) ^ 2 / ngonRoot n (k - j).val)) := by
    have hnorm : ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) =
        Complex.normSq (ngonRoot n (k - j).val - 1) := by
      have hroot : ngonRoot n (k - j).val =
          Complex.exp (2 * Real.pi * Complex.I * (((k - j).val : ℤ)) / n) := by
        rw [ngonRoot_def, ngonAngle_def]
        congr 1; push_cast; ring
      rw [hroot, PaperLib.Complex.normSq_exp_two_pi_I_mul_div_sub_one]
      simp only [Int.cast_natCast]
    have hns : (Complex.normSq (ngonRoot n (k - j).val - 1) : ℂ) =
        (ngonRoot n (k - j).val - 1) * star (ngonRoot n (k - j).val - 1) :=
      (Complex.mul_conj (ngonRoot n (k - j).val - 1)).symm
    rw [show ((4 * r ^ 2 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) =
        (r : ℂ) ^ 2 * ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, hnorm, hns]
    simp only [star_sub, star_ngonRoot_eq_inv, star_one]
    field_simp [hroot_ne]
    ring
  rw [hsin_sq]
  have hinv : (ngonRoot n (k - j).val)⁻¹ - 1 =
      -(ngonRoot n (k - j).val - 1) / ngonRoot n (k - j).val := by
    field_simp [hroot_ne]
    ring
  rw [hinv]
  field_simp [hr_c, hroot_ne, hsub_ne]

/-- Linearized central-to-outer force term at the regular $n$-gon relative equilibrium: for `r ≠ 0`,
`logForceDeriv ε_{n,j,e} δε_{n,j} =`
`-(1 / r^2) * (exp(2 * π * I * j / n) * conj(δw_n) - conj(δw_j))`. -/
theorem logForceDeriv_equilibrium_central {r : ℝ} (hr : r ≠ 0) (n : ℕ) (j : Fin n)
    (δw : Fin (n + 1) → ℂ) :
    logForceDeriv (corotatingRelDisp n (corotatingEquilibrium r n) (Fin.last n) j.castSucc)
        (corotatingRelDisp n δw (Fin.last n) j.castSucc) =
      -((1 / r ^ 2 : ℝ) : ℂ) *
        (ngonRoot n j.val * star (δw (Fin.last n)) - star (δw j.castSucc)) := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq_disp :
      corotatingRelDisp n (corotatingEquilibrium r n) (Fin.last n) j.castSucc = -(r : ℂ) := by
    rw [corotatingRelDisp_last_castSucc, corotatingEquilibrium_last,
      corotatingEquilibrium_castSucc]
    ring
  have heq_ne : corotatingRelDisp n (corotatingEquilibrium r n) (Fin.last n) j.castSucc ≠ 0 := by
    rw [heq_disp]
    exact neg_ne_zero.mpr hr_c
  rw [logForceDeriv_eq_neg_div_star_sq heq_ne, heq_disp, corotatingRelDisp_last_castSucc]
  simp only [star_neg, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  push_cast
  field_simp [hr_c]

/-! ### Center-of-mass momentum elimination and reduced linearized equations -/

/-- Center-of-mass conservation condition `μ * ∑_{k < n} δz_k + δz_n = 0`. -/
def HasFixedCenterOfMass (μ : ℝ) (n : ℕ) (δz : Fin (n + 1) → ℂ) : Prop :=
  (μ : ℂ) * ∑ k : Fin n, δz k.castSucc + δz (Fin.last n) = 0

/-- Co-rotating center-of-mass elimination identity (`\label{st14}`, conjugate form): for any
`j : Fin n`, `HasFixedCenterOfMass μ n (fun i ↦ ngonRoot n i.val * δw i)` holds iff
`exp(2 * π * I * j / n) * conj(δw_n) =`
`-μ * ∑_{k < n} exp(-2 * π * I * (k - j) / n) * conj(δw_k)`. -/
theorem hasFixedCenterOfMass_corotating_iff (μ : ℝ) (n : ℕ)
    (δw : Fin (n + 1) → ℂ) (j : Fin n) :
    HasFixedCenterOfMass μ n (fun i ↦ ngonRoot n i.val * δw i) ↔
      ngonRoot n j.val * star (δw (Fin.last n)) =
        -(μ : ℂ) * ∑ k : Fin n, star (ngonRoot n (k - j).val) * star (δw k.castSucc) := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  have hroot_ne : ngonRoot n j.val ≠ 0 := ngonRoot_ne_zero n j.val
  have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ Complex.conj_ofReal x
  have hroot_mul : ∀ k : Fin n,
      ngonRoot n k.val = ngonRoot n j.val * ngonRoot n (k - j).val := by
    intro k
    have hval : ((k - j).val + j.val) % n = k.val := by rw [← Fin.val_add, sub_add_cancel]
    have hmod : ∀ q : ℕ, ngonRoot n (((k - j).val + j.val) % n + n * q) =
        ngonRoot n (((k - j).val + j.val) % n) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, ngonRoot_add, ngonRoot_natCast, mul_one, ih]
    have hmod' : ngonRoot n (((k - j).val + j.val) % n) = ngonRoot n ((k - j).val + j.val) := by
      conv_rhs => rw [← Nat.mod_add_div ((k - j).val + j.val) n, hmod]
    rw [← ngonRoot_add, Nat.add_comm j.val, ← hmod', hval]
  have hstep :
      -(μ : ℂ) * ∑ k : Fin n, star (ngonRoot n (k - j).val) * star (δw k.castSucc) =
        ngonRoot n j.val *
          (-(μ : ℂ) * ∑ k : Fin n, (ngonRoot n k.val)⁻¹ * star (δw k.castSucc)) := by
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hroot_mul k, star_ngonRoot_eq_inv]
    field_simp [hroot_ne, ngonRoot_ne_zero n (k - j).val]
  simp only [HasFixedCenterOfMass, Fin.val_last, ngonRoot_natCast, one_mul, Fin.val_castSucc]
  constructor
  · intro hcm
    have hconj := congrArg star hcm
    simp only [star_add, star_mul, star_sum, star_zero, star_ngonRoot_eq_inv, hstar_real] at hconj
    have hwn : star (δw (Fin.last n)) =
        -(μ : ℂ) * ∑ k : Fin n, (ngonRoot n k.val)⁻¹ * star (δw k.castSucc) := by
      rw [eq_neg_of_add_eq_zero_right hconj, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hwn, hstep]
  · intro hrel
    rw [hstep] at hrel
    have hwn : star (δw (Fin.last n)) =
        -(μ : ℂ) * ∑ k : Fin n, (ngonRoot n k.val)⁻¹ * star (δw k.castSucc) :=
      mul_left_cancel₀ hroot_ne hrel
    have hwn' := congrArg star hwn
    simp only [star_star, star_mul, star_neg, star_sum, star_inv₀, star_ngonRoot_eq_inv, inv_inv,
      hstar_real] at hwn'
    rw [hwn']
    simp only [mul_comm (δw _)]
    ring

/-- Evaluation of the diagonal sum `∑_{k ≠ j} exp(2 * π * I * (k - j) / n) / sin^2(π (k - j)/n)
= (n - 1)(n - 5) / 3` for `2 ≤ n`. -/
theorem sum_ngonRoot_div_sin_sq {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ∑ k ∈ Finset.univ.erase j,
        ngonRoot n (k - j).val /
          ((Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ) =
      ((((n : ℝ) - 1) * ((n : ℝ) - 5) / 3 : ℝ) : ℂ) := by
  rw [PaperLib.Fin.sum_univ_erase_sub_val j
    (fun m ↦ ngonRoot n m / ((Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ))]
  have h1 :
      ∑ m ∈ Finset.Ico 1 n,
          ngonRoot n m / ((Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ) =
        PaperLib.Complex.fourierCosecantSqSum n 1 := by
    rw [PaperLib.Complex.fourierCosecantSqSum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ngonRoot_def, ngonAngle_def]
    simp only [Complex.ofReal_pow]
    congr 2
    push_cast; ring
  rw [h1, PaperLib.Complex.fourierCosecantSqSum_one (by omega : 1 ≤ n)]
  push_cast
  ring

/-- Linearization diagonal coefficient `a = μ * ω^2 * (n - 1) * (n - 5) / (6 * (2 + μ * (n -
1)))`. -/
noncomputable def centralLinCoeffA (ω μ : ℝ) (n : ℕ) : ℝ :=
  μ * ω ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 5) / (6 * (2 + μ * ((n : ℝ) - 1)))

/-- Definitional unfolding of `centralLinCoeffA`. -/
theorem centralLinCoeffA_def (ω μ : ℝ) (n : ℕ) :
    centralLinCoeffA ω μ n =
      μ * ω ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 5) / (6 * (2 + μ * ((n : ℝ) - 1))) := by
  rfl

/-- Under the relative-equilibrium angular velocity relation `r^2 * ω^2 = 1 + μ * (n - 1) / 2`
(`r ≠ 0`, `2 + μ * (n - 1) ≠ 0`), `(μ / (4 * r^2)) * ((n - 1)(n - 5) / 3) = centralLinCoeffA ω μ
n`. -/
theorem centralLinCoeffA_eq_of_angVelSq {n : ℕ} {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (μ / (4 * r ^ 2)) * (((n : ℝ) - 1) * ((n : ℝ) - 5) / 3) = centralLinCoeffA ω μ n := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hinv : 1 / r ^ 2 = 2 * ω ^ 2 / (2 + μ * ((n : ℝ) - 1)) := by
    field_simp [hr2, hden]
    linarith
  calc
    (μ / (4 * r ^ 2)) * (((n : ℝ) - 1) * ((n : ℝ) - 5) / 3)
      = (μ / 4) * (1 / r ^ 2) * (((n : ℝ) - 1) * ((n : ℝ) - 5) / 3) := by ring
    _ = (μ / 4) * (2 * ω ^ 2 / (2 + μ * ((n : ℝ) - 1))) *
          (((n : ℝ) - 1) * ((n : ℝ) - 5) / 3) := by rw [hinv]
    _ = centralLinCoeffA ω μ n := by
          rw [centralLinCoeffA]
          field_simp [hden]
          ring

/-- Linearized co-rotating acceleration operator before center-of-mass elimination:
`ω^2 * δw_j + ∑_{k ≠ j} m_k * logForceDeriv ε_{k,j,e} δε_{k,j}` (excluding the Coriolis term
`-2 i ω δ\dot{w}_j`). -/
noncomputable def linearizedCorotatingAccel (r ω μ : ℝ) (n : ℕ)
    (δw : Fin (n + 1) → ℂ) (j : Fin n) : ℂ :=
  (ω : ℂ) ^ 2 * δw j.castSucc +
    ∑ k ∈ Finset.univ.erase j.castSucc,
      (corotatingMass μ n k : ℂ) *
        logForceDeriv (corotatingRelDisp n (corotatingEquilibrium r n) k j.castSucc)
          (corotatingRelDisp n δw k j.castSucc)

/-- Reduced linearized co-rotating acceleration after eliminating
`δw_n` via center-of-mass conservation and evaluating the diagonal sum `a`. -/
theorem linearizedCorotatingAccel_reduced {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    {δw : Fin (n + 1) → ℂ}
    (hcm : HasFixedCenterOfMass μ n (fun i ↦ ngonRoot n i.val * δw i))
    (j : Fin n) :
    linearizedCorotatingAccel r ω μ n δw j =
      (ω : ℂ) ^ 2 * δw j.castSucc +
        ((((μ + 1) / r ^ 2 - centralLinCoeffA ω μ n : ℝ)) : ℂ) * star (δw j.castSucc) +
        ∑ k ∈ Finset.univ.erase j,
          ((μ / r ^ 2 : ℝ) : ℂ) *
            (star (ngonRoot n (k - j).val) +
              1 / ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw k.castSucc) := by
  have hne : NeZero n := ⟨by omega⟩
  have hsplit : Finset.univ.erase j.castSucc =
      insert (Fin.last n) ((Finset.univ.erase j).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_insert, true_or,
        iff_true]
      exact (Fin.castSucc_ne_last j).symm
    · intro k
      simp [Fin.castSucc_inj]
  rw [linearizedCorotatingAccel, hsplit, Finset.sum_insert (Finset.mem_map.not.mpr (by
    rintro ⟨k, _, hk⟩
    exact Fin.castSucc_ne_last k hk)), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, corotatingMass_last, Complex.ofReal_one, one_mul,
    corotatingMass_castSucc, logForceDeriv_equilibrium_central hr]
  have hcm_j := (hasFixedCenterOfMass_corotating_iff μ n δw j).mp hcm
  rw [hcm_j]
  have hcm_split :
      ∑ k : Fin n, star (ngonRoot n (k - j).val) * star (δw k.castSucc) =
        star (δw j.castSucc) +
          ∑ k ∈ Finset.univ.erase j, star (ngonRoot n (k - j).val) * star (δw k.castSucc) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Fin.sub_self, Fin.val_zero,
      ngonRoot_zero, star_one, one_mul]
  rw [hcm_split]
  have houter :
      ∑ k ∈ Finset.univ.erase j,
        (μ : ℂ) *
          logForceDeriv (corotatingRelDisp n (corotatingEquilibrium r n) k.castSucc j.castSucc)
            (corotatingRelDisp n δw k.castSucc j.castSucc) =
      -((μ / (4 * r ^ 2) : ℝ) : ℂ) *
          (∑ k ∈ Finset.univ.erase j,
            ngonRoot n (k - j).val /
              ((Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
          star (δw j.castSucc) +
        ∑ k ∈ Finset.univ.erase j,
          ((μ / r ^ 2 : ℝ) : ℂ) *
            (1 / ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw k.castSucc) := by
    have hterm : ∀ k ∈ Finset.univ.erase j,
        (μ : ℂ) *
          logForceDeriv (corotatingRelDisp n (corotatingEquilibrium r n) k.castSucc j.castSucc)
            (corotatingRelDisp n δw k.castSucc j.castSucc) =
        (-((μ / (4 * r ^ 2) : ℝ) : ℂ) *
            (ngonRoot n (k - j).val /
              ((Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw j.castSucc)) +
          ((μ / r ^ 2 : ℝ) : ℂ) *
            (1 / ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw k.castSucc) := by
      intro k hk
      rw [logForceDeriv_equilibrium_outer hr n (Finset.ne_of_mem_erase hk)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [houter, sum_ngonRoot_div_sin_sq hn j]
  have ha : (((μ / (4 * r ^ 2) : ℝ) : ℂ) *
      ((((n : ℝ) - 1) * ((n : ℝ) - 5) / 3 : ℝ) : ℂ)) =
      (centralLinCoeffA ω μ n : ℂ) := by
    rw [← Complex.ofReal_mul, centralLinCoeffA_eq_of_angVelSq hr hden hrel]
  have hdiag :
      -((1 / r ^ 2 : ℝ) : ℂ) * (-((μ : ℂ) * star (δw j.castSucc)) - star (δw j.castSucc)) -
        ((μ / (4 * r ^ 2) : ℝ) : ℂ) *
          ((((n : ℝ) - 1) * ((n : ℝ) - 5) / 3 : ℝ) : ℂ) * star (δw j.castSucc) =
      ((((μ + 1) / r ^ 2 - centralLinCoeffA ω μ n : ℝ)) : ℂ) * star (δw j.castSucc) := by
    calc
      -((1 / r ^ 2 : ℝ) : ℂ) * (-((μ : ℂ) * star (δw j.castSucc)) - star (δw j.castSucc)) -
          ((μ / (4 * r ^ 2) : ℝ) : ℂ) *
            ((((n : ℝ) - 1) * ((n : ℝ) - 5) / 3 : ℝ) : ℂ) * star (δw j.castSucc)
        = ((((μ + 1) / r ^ 2 : ℝ) : ℂ) -
            (((μ / (4 * r ^ 2) : ℝ) : ℂ) *
              ((((n : ℝ) - 1) * ((n : ℝ) - 5) / 3 : ℝ) : ℂ))) * star (δw j.castSucc) := by
          push_cast; ring
      _ = ((((μ + 1) / r ^ 2 - centralLinCoeffA ω μ n : ℝ)) : ℂ) * star (δw j.castSucc) := by
          rw [ha]
          push_cast; ring
  have hoff :
      -((1 / r ^ 2 : ℝ) : ℂ) *
          (-((μ : ℂ) * ∑ k ∈ Finset.univ.erase j,
            star (ngonRoot n (k - j).val) * star (δw k.castSucc))) +
        ∑ k ∈ Finset.univ.erase j,
          ((μ / r ^ 2 : ℝ) : ℂ) *
            (1 / ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            star (δw k.castSucc) =
      ∑ k ∈ Finset.univ.erase j,
        ((μ / r ^ 2 : ℝ) : ℂ) *
          (star (ngonRoot n (k - j).val) +
            1 / ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
          star (δw k.castSucc) := by
    simp only [mul_neg, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  linear_combination hdiag + hoff

/-- Complex-conjugate reduced linearized equation. -/
theorem star_linearizedCorotatingAccel_reduced {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    {δw : Fin (n + 1) → ℂ}
    (hcm : HasFixedCenterOfMass μ n (fun i ↦ ngonRoot n i.val * δw i))
    (j : Fin n) :
    star (linearizedCorotatingAccel r ω μ n δw j) =
      (ω : ℂ) ^ 2 * star (δw j.castSucc) +
        ((((μ + 1) / r ^ 2 - centralLinCoeffA ω μ n : ℝ)) : ℂ) * δw j.castSucc +
        ∑ k ∈ Finset.univ.erase j,
          ((μ / r ^ 2 : ℝ) : ℂ) *
            (ngonRoot n (k - j).val +
              1 / ((4 * Real.sin (Real.pi * ((k - j).val : ℕ) / n) ^ 2 : ℝ) : ℂ)) *
            δw k.castSucc := by
  have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ Complex.conj_ofReal x
  rw [linearizedCorotatingAccel_reduced hn hr hden hrel hcm j]
  simp only [star_add, star_mul, star_pow, star_sum, star_div₀, star_one, star_star, hstar_real]
  refine congr_arg₂ _ (by ring) (Finset.sum_congr rfl fun k _ ↦ ?_)
  push_cast
  ring

/-! ### Block-circulant matrix and Fourier block-diagonalization -/

/-- Diagonal `2 × 2` stiffness block `D` in `\label{cm2}`. -/
noncomputable def blockD (r ω μ : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then (ω : ℂ) ^ 2
    else (((μ + 1) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ)

/-- Off-diagonal `2 × 2` circulant stiffness block `N_k` in `\label{cm3}`. -/
noncomputable def blockN (r μ : ℝ) (n : ℕ) (k : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then 0
    else if a = 0 then
      ((μ / r ^ 2 : ℝ) : ℂ) *
        (star (ngonRoot n k.val) + 1 / ((4 * Real.sin (Real.pi * k.val / n) ^ 2 : ℝ) : ℂ))
    else
      ((μ / r ^ 2 : ℝ) : ℂ) *
        (ngonRoot n k.val + 1 / ((4 * Real.sin (Real.pi * k.val / n) ^ 2 : ℝ) : ℂ))

/-- Coriolis `2 × 2` block `Ω = diag(-2 i ω, 2 i ω)` in `\label{cm4}`. -/
noncomputable def blockOmega (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then (if a = 0 then -2 * Complex.I * ω else 2 * Complex.I * ω)
    else 0

@[simp]
theorem blockOmega_apply (ω : ℝ) (a b : Fin 2) :
    blockOmega ω a b =
      if a = b then (if a = 0 then -2 * Complex.I * ω else 2 * Complex.I * ω) else 0 := by
  rfl

/-- Generating sequence `m ↦ B m` for `Matrix.blockCirculant`: `B 0 = D` and `B (-k) = N_k` for
`k ≠ 0`, so row `0` of `blockCirculant B` is `[D, N_1, ..., N_{n-1}]`. -/
noncomputable def stiffnessBlockSeq (r ω μ : ℝ) (n : ℕ) (m : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if m.val = 0 then blockD r ω μ n else blockN r μ n (-m)

/-- Lower-left `2n × 2n` block-circulant stiffness matrix
`blockCirculant (stiffnessBlockSeq r ω μ n)` in `\label{cm1}` and `\label{cm5}`. -/
noncomputable def stiffnessBlockCirculant (r ω μ : ℝ) (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.blockCirculant (stiffnessBlockSeq r ω μ n)

/-- First-order companion block matrix `fromBlocks 0 1 K Ω` for a second-order system
`W'' = K W + Ω W'`. -/
def blockCompanionMatrix {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (K Ω : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 K Ω

/-- Full `4n × 4n` first-order linearization matrix for the regular $n$-gon with central mass. -/
noncomputable def centralLinearizationMatrix (r ω μ : ℝ) (n : ℕ) :
    Matrix ((Fin n × Fin 2) ⊕ (Fin n × Fin 2)) ((Fin n × Fin 2) ⊕ (Fin n × Fin 2)) ℂ :=
  blockCompanionMatrix (stiffnessBlockCirculant r ω μ n)
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω)

private def swapPairs {ι : Type*} [Fintype ι] [DecidableEq ι] : List ι → Equiv.Perm (ι ⊕ ι)
  | [] => 1
  | a :: t => Equiv.swap (Sum.inl a) (Sum.inr a) * swapPairs t

private lemma sign_swapPairs {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    (Equiv.Perm.sign (swapPairs l) : ℤ) = (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [swapPairs]
  | cons a t ih =>
    simp only [swapPairs, List.length_cons, map_mul, Units.val_mul, ih, pow_succ']
    have hsw : (Equiv.Perm.sign (Equiv.swap (Sum.inl a) (Sum.inr a)) : ℤ) = -1 := by
      rw [Equiv.Perm.sign_swap Sum.inl_ne_inr]
      rfl
    rw [hsw]

private lemma swapPairs_apply_inl_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    ∀ {l : List ι}, a ∉ l → swapPairs l (Sum.inl a) = Sum.inl a
  | [], _ => rfl
  | b :: t, hmem => by
    have hab : a ≠ b := fun h ↦ hmem (h ▸ List.mem_cons_self)
    have hat : a ∉ t := fun h ↦ hmem (List.mem_cons_of_mem b h)
    simp only [swapPairs, Equiv.Perm.mul_apply, swapPairs_apply_inl_of_notMem a hat]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [hab]) (by simp)

private lemma swapPairs_apply_inr_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    ∀ {l : List ι}, a ∉ l → swapPairs l (Sum.inr a) = Sum.inr a
  | [], _ => rfl
  | b :: t, hmem => by
    have hab : a ≠ b := fun h ↦ hmem (h ▸ List.mem_cons_self)
    have hat : a ∉ t := fun h ↦ hmem (List.mem_cons_of_mem b h)
    simp only [swapPairs, Equiv.Perm.mul_apply, swapPairs_apply_inr_of_notMem a hat]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hab])

private lemma swapPairs_apply_inl_of_nodup {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    ∀ {l : List ι}, l.Nodup → a ∈ l → swapPairs l (Sum.inl a) = Sum.inr a
  | [], _, hmem => absurd hmem (List.not_mem_nil)
  | b :: t, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [swapPairs, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hmem with rfl | hat
    · rw [swapPairs_apply_inl_of_notMem a hnd.1, Equiv.swap_apply_left]
    · have hab : a ≠ b := fun h ↦ hnd.1 (h ▸ hat)
      rw [swapPairs_apply_inl_of_nodup a hnd.2 hat,
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hab])]

private lemma swapPairs_apply_inr_of_nodup {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    ∀ {l : List ι}, l.Nodup → a ∈ l → swapPairs l (Sum.inr a) = Sum.inl a
  | [], _, hmem => absurd hmem (List.not_mem_nil)
  | b :: t, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [swapPairs, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hmem with rfl | hat
    · rw [swapPairs_apply_inr_of_notMem a hnd.1, Equiv.swap_apply_right]
    · have hab : a ≠ b := fun h ↦ hnd.1 (h ▸ hat)
      rw [swapPairs_apply_inr_of_nodup a hnd.2 hat,
        Equiv.swap_apply_of_ne_of_ne (by simp [hab]) (by simp)]

private lemma perm_sign_sumComm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Equiv.Perm.sign (Equiv.sumComm ι ι) : ℤ) = (-1 : ℤ) ^ Fintype.card ι := by
  have heq : swapPairs (Finset.univ : Finset ι).toList = Equiv.sumComm ι ι := by
    ext x
    rcases x with i | i
    · exact swapPairs_apply_inl_of_nodup i (Finset.nodup_toList _)
        (Finset.mem_toList.mpr (Finset.mem_univ i))
    · exact swapPairs_apply_inr_of_nodup i (Finset.nodup_toList _)
        (Finset.mem_toList.mpr (Finset.mem_univ i))
  rw [← heq, sign_swapPairs, Finset.length_toList, Finset.card_univ]

/-- Determinant reduction for a block companion matrix: over any commutative ring,
`det (λ • 1 - fromBlocks 0 1 K Ω) = det (λ^2 • 1 - λ • Ω - K)`. -/
theorem det_sub_blockCompanionMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (lam : R) (K Ω : Matrix ι ι R) :
    (lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - blockCompanionMatrix K Ω).det =
      (lam ^ 2 • (1 : Matrix ι ι R) - lam • Ω - K).det := by
  have hsub :
      lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - blockCompanionMatrix K Ω =
        Matrix.fromBlocks (lam • (1 : Matrix ι ι R)) (-1) (-K) (lam • 1 - Ω) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blockCompanionMatrix, Matrix.one_apply, sub_eq_add_neg]
  set L : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 1 0 (lam • 1 - Ω) 1
  set U : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 1 0 (lam • 1) 1
  have hprod :
      L * (lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - blockCompanionMatrix K Ω) * U =
        Matrix.fromBlocks 0 (-1) (lam ^ 2 • 1 - lam • Ω - K) 0 := by
    rw [hsub]
    simp only [L, U, Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [sq, sub_eq_add_neg, mul_add, mul_assoc]
  have hL : L.det = 1 := by
    simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hU : U.det = 1 := by
    simp [U, Matrix.det_fromBlocks_zero₁₂]
  have hdet_prod :
      (L * (lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - blockCompanionMatrix K Ω) * U).det =
        (lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - blockCompanionMatrix K Ω).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one]
  rw [← hdet_prod, hprod]
  set M : Matrix ι ι R := lam ^ 2 • 1 - lam • Ω - K
  have hsubmat :
      (Matrix.fromBlocks (0 : Matrix ι ι R) (-1) M 0).submatrix (Equiv.sumComm ι ι) id =
        Matrix.fromBlocks M 0 0 (-1 : Matrix ι ι R) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  have hperm := Matrix.det_permute (Equiv.sumComm ι ι)
    (Matrix.fromBlocks (0 : Matrix ι ι R) (-1) M 0)
  rw [hsubmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_one] at hperm
  have hsign : (Equiv.Perm.sign (Equiv.sumComm ι ι) : R) = (-1 : R) ^ Fintype.card ι := by
    have hs := congrArg (Int.cast : ℤ → R) (perm_sign_sumComm (ι := ι))
    simpa using hs
  have hsign_sq : ((-1 : R) ^ Fintype.card ι) * ((-1 : R) ^ Fintype.card ι) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hperm' :
      ((-1 : R) ^ Fintype.card ι) * (Matrix.fromBlocks (0 : Matrix ι ι R) (-1) M 0).det =
        M.det * ((-1 : R) ^ Fintype.card ι) := by
    simpa [hsign, Units.smul_def, zsmul_eq_mul] using hperm.symm
  calc
    (Matrix.fromBlocks (0 : Matrix ι ι R) (-1) M 0).det
      = (((-1 : R) ^ Fintype.card ι) * ((-1 : R) ^ Fintype.card ι)) *
          (Matrix.fromBlocks (0 : Matrix ι ι R) (-1) M 0).det := by rw [hsign_sq, one_mul]
    _ = ((-1 : R) ^ Fintype.card ι) *
          (((-1 : R) ^ Fintype.card ι) *
            (Matrix.fromBlocks (0 : Matrix ι ι R) (-1) M 0).det) := by ring
    _ = ((-1 : R) ^ Fintype.card ι) * (M.det * ((-1 : R) ^ Fintype.card ι)) := by rw [hperm']
    _ = (((-1 : R) ^ Fintype.card ι) * ((-1 : R) ^ Fintype.card ι)) * M.det := by ring
    _ = M.det := by rw [hsign_sq, one_mul]

/-- Characteristic polynomial of a block companion matrix `fromBlocks 0 1 K Ω` over any
commutative ring: `(fromBlocks 0 1 K Ω).charpoly = (X^2 • 1 - X • Ω.map C - K.map C).det`. -/
theorem charpoly_blockCompanionMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (K Ω : Matrix ι ι R) :
    (blockCompanionMatrix K Ω).charpoly =
      ((Polynomial.X : Polynomial R) ^ 2 • (1 : Matrix ι ι (Polynomial R)) -
        (Polynomial.X : Polynomial R) • Ω.map Polynomial.C - K.map Polynomial.C).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hmap :
      Polynomial.C.mapMatrix (blockCompanionMatrix K Ω) =
        blockCompanionMatrix (K.map Polynomial.C) (Ω.map Polynomial.C) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blockCompanionMatrix, RingHom.mapMatrix_apply, Matrix.one_apply]
  have hsc :
      Matrix.scalar (ι ⊕ ι) (Polynomial.X : Polynomial R) =
        (Polynomial.X : Polynomial R) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) (Polynomial R)) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_ite]
  rw [hmap, hsc, det_sub_blockCompanionMatrix]

/-- Mode-`j` Fourier cosecant-squared sum
`C_j = (1 / 4) * ∑_{k=1}^{n-1} cos(2π k j / n) / sin^2(π k / n)`. -/
noncomputable def modeCoeffC (n j : ℕ) : ℝ :=
  (1 / 4 : ℝ) * PaperLib.Real.fourierCosecantSqSum n j

/-- Definitional unfolding of `modeCoeffC`. -/
theorem modeCoeffC_def (n j : ℕ) :
    modeCoeffC n j = (1 / 4 : ℝ) * PaperLib.Real.fourierCosecantSqSum n j := by
  rw [modeCoeffC]

/-- Explicit `2 × 2` mode-`j` stiffness block `D + ∑_{k=1}^{n-1} ρ_j^k N_k`:
diagonal entries `ω^2` and off-diagonal entries
`(1 / r^2 - a) + (μ / r^2) * (n * δ_{j=1} + C_j)` in `(0, 1)` and
`(1 / r^2 - a) + (μ / r^2) * (n * δ_{j=n-1} + C_j)` in `(1, 0)`. -/
noncomputable def modeStiffnessBlock (r ω μ : ℝ) (n : ℕ) (j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = b then (ω : ℂ) ^ 2
    else if a = 0 then
      ((((1 : ℝ) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ) +
        ((μ / r ^ 2 : ℝ) : ℂ) * ((if j.val = 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ)))
    else
      ((((1 : ℝ) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ) +
        ((μ / r ^ 2 : ℝ) : ℂ) *
          ((if j.val = n - 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ)))

/-- Fourier block evaluation: at dual mode `-j`, the block-circulant Fourier
transform `Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n) (-j)` equals
`modeStiffnessBlock r ω μ n j` for every `2 ≤ n` and `j : Fin n`. -/
theorem blockCirculantFreq_stiffnessBlockSeq_neg {n : ℕ} (hn : 2 ≤ n) (r ω μ : ℝ) (j : Fin n) :
    Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n) (-j) = modeStiffnessBlock r ω μ n j := by
  have hne : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.blockCirculantFreq_def]
  have hreindex :
      ∑ d : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * (d : ℂ) / (n : ℂ)) •
            stiffnessBlockSeq r ω μ n d =
        blockD r ω μ n +
          ∑ k ∈ Finset.univ.erase (0 : Fin n), ngonRoot n (j.val * k.val) • blockN r μ n k := by
    rw [← Equiv.sum_comp (Equiv.neg (Fin n))
      (fun d ↦ Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * (d : ℂ) /
        (n : ℂ)) • stiffnessBlockSeq r ω μ n d)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    simp only [Equiv.neg_apply]
    have h0 :
        Complex.exp (2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-0 : Fin n) : ℂ) /
          (n : ℂ)) • stiffnessBlockSeq r ω μ n (-0) = blockD r ω μ n := by
      simp [stiffnessBlockSeq]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hneg_k0 : (-k).val ≠ 0 := by
      intro hval
      exact hk0 (neg_eq_zero.mp (Fin.ext hval))
    simp only [stiffnessBlockSeq, hneg_k0, ↓reduceIte, neg_neg]
    congr 1
    have hj_mod : ((-j : Fin n).val : ℤ) ≡ -(j.val : ℤ) [ZMOD (n : ℤ)] := by
      rw [Fin.val_neg]
      split_ifs with hj0
      · simp [hj0]
      · have hjle : j.val ≤ n := j.isLt.le
        have hdiff : ((n - j.val : ℕ) : ℤ) = (n : ℤ) + (-(j.val : ℤ)) := by omega
        rw [hdiff]
        simp
    have hk_mod : ((-k : Fin n).val : ℤ) ≡ -(k.val : ℤ) [ZMOD (n : ℤ)] := by
      rw [Fin.val_neg]
      split_ifs with hk0'
      · simp [hk0']
      · have hkle : k.val ≤ n := k.isLt.le
        have hdiff : ((n - k.val : ℕ) : ℤ) = (n : ℤ) + (-(k.val : ℤ)) := by omega
        rw [hdiff]
        simp
    have hprod_mod :
        ((-j : Fin n).val : ℤ) * ((-k : Fin n).val : ℤ) ≡ (j.val : ℤ) * (k.val : ℤ)
          [ZMOD (n : ℤ)] := by
      simpa [neg_mul_neg] using hj_mod.mul hk_mod
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hprod_mod.symm
    have hq_c : (((-j : Fin n).val : ℂ) * ((-k : Fin n).val : ℂ)) =
        (j.val : ℂ) * (k.val : ℂ) + (n : ℂ) * (q : ℂ) := by
      have hq' : ((-j : Fin n).val : ℤ) * ((-k : Fin n).val : ℤ) =
          (j.val : ℤ) * (k.val : ℤ) + (n : ℤ) * q := by linarith
      exact_mod_cast hq'
    rw [ngonRoot_def, ngonAngle_def]
    have harg : 2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) / (n : ℂ) =
        Complex.I * ((2 * Real.pi * ((j.val * k.val : ℕ) : ℝ) / n : ℝ) : ℂ) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmul : 2 * Real.pi * Complex.I * ((-j : Fin n) : ℂ) * ((-k : Fin n) : ℂ) =
          2 * Real.pi * Complex.I * (((-j : Fin n).val : ℂ) * ((-k : Fin n).val : ℂ)) := by ring
      rw [hmul, hq_c]
      push_cast
      field_simp [hn0]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hreindex]
  have hsum_Ico :
      ∑ k ∈ Finset.univ.erase (0 : Fin n), ngonRoot n (j.val * k.val) • blockN r μ n k =
        ∑ m ∈ Finset.Ico 1 n,
          ngonRoot n (j.val * m) •
            Matrix.of fun a b : Fin 2 ↦
              if a = b then 0
              else if a = 0 then
                ((μ / r ^ 2 : ℝ) : ℂ) *
                  (star (ngonRoot n m) + 1 / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ))
              else
                ((μ / r ^ 2 : ℝ) : ℂ) *
                  (ngonRoot n m + 1 / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ)) := by
    have hblockN : ∀ k : Fin n, blockN r μ n k =
        Matrix.of fun a b : Fin 2 ↦
          if a = b then 0
          else if a = 0 then
            ((μ / r ^ 2 : ℝ) : ℂ) *
              (star (ngonRoot n k.val) + 1 / ((4 * Real.sin (Real.pi * k.val / n) ^ 2 : ℝ) : ℂ))
          else
            ((μ / r ^ 2 : ℝ) : ℂ) *
              (ngonRoot n k.val + 1 / ((4 * Real.sin (Real.pi * k.val / n) ^ 2 : ℝ) : ℂ)) :=
      fun _ ↦ rfl
    simp_rw [hblockN]
    exact PaperLib.Fin.sum_univ_erase_zero_eq_sum_Ico (fun m : ℕ ↦
      ngonRoot n (j.val * m) •
        Matrix.of fun a b : Fin 2 ↦
          if a = b then 0
          else if a = 0 then
            ((μ / r ^ 2 : ℝ) : ℂ) *
              (star (ngonRoot n m) + 1 / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ))
          else
            ((μ / r ^ 2 : ℝ) : ℂ) *
              (ngonRoot n m + 1 / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ)))
  rw [hsum_Ico]
  have hc_sum :
      ∑ m ∈ Finset.Ico 1 n,
          ngonRoot n (j.val * m) / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ) =
        (modeCoeffC n j.val : ℂ) := by
    have h1 :
        ∑ m ∈ Finset.Ico 1 n,
            ngonRoot n (j.val * m) / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ) =
          ((1 / 4 : ℝ) : ℂ) * PaperLib.Complex.fourierCosecantSqSum n j.val := by
      rw [PaperLib.Complex.fourierCosecantSqSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ngonRoot_def, ngonAngle_def]
      have harg : Complex.I * ((2 * Real.pi * ((j.val * m : ℕ) : ℝ) / n : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (m : ℂ) * (j.val : ℂ) / (n : ℂ) := by
        push_cast; ring
      rw [harg]
      push_cast; ring
    rw [h1, PaperLib.Complex.fourierCosecantSqSum_eq_ofReal, modeCoeffC_def]
    push_cast; ring
  have hstar_sum :
      ∑ m ∈ Finset.Ico 1 n, ngonRoot n (j.val * m) * star (ngonRoot n m) =
        -1 + if j.val = 1 then (n : ℂ) else 0 := by
    have hterm : ∀ m ∈ Finset.Ico 1 n,
        ngonRoot n (j.val * m) * star (ngonRoot n m) =
          Complex.exp
            (2 * Real.pi * Complex.I * (((j.val : ℤ) - 1 : ℤ) : ℂ) * (m : ℂ) / (n : ℂ)) := by
      intro m _
      rw [star_ngonRoot_eq_inv, ngonRoot_def, ngonRoot_def, ngonAngle_def, ngonAngle_def,
        ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hn0]; ring
    rw [Finset.sum_congr rfl hterm,
      PaperLib.Complex.sum_Ico_exp_two_pi_I_mul_div hn ((j.val : ℤ) - 1)]
    have hdvd : (n : ℤ) ∣ (j.val : ℤ) - 1 ↔ j.val = 1 := by
      constructor
      · rintro ⟨q, hq⟩
        have hjlt : (j.val : ℤ) < n := Int.ofNat_lt.mpr j.isLt
        have hq0 : q = 0 := by nlinarith
        subst hq0
        simp at hq
        omega
      · intro hj
        refine ⟨0, ?_⟩
        omega
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (hdvd.mp h1) h2
    · exact absurd (hdvd.mpr h2) h1
    · ring
  have hplus_sum :
      ∑ m ∈ Finset.Ico 1 n, ngonRoot n (j.val * m) * ngonRoot n m =
        -1 + if j.val = n - 1 then (n : ℂ) else 0 := by
    have hterm : ∀ m ∈ Finset.Ico 1 n,
        ngonRoot n (j.val * m) * ngonRoot n m =
          Complex.exp
            (2 * Real.pi * Complex.I * (((j.val : ℤ) + 1 : ℤ) : ℂ) * (m : ℂ) / (n : ℂ)) := by
      intro m _
      rw [ngonRoot_def, ngonRoot_def, ngonAngle_def, ngonAngle_def, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm,
      PaperLib.Complex.sum_Ico_exp_two_pi_I_mul_div hn ((j.val : ℤ) + 1)]
    have hdvd : (n : ℤ) ∣ (j.val : ℤ) + 1 ↔ j.val = n - 1 := by
      constructor
      · rintro ⟨q, hq⟩
        have hjlt : (j.val : ℤ) < n := Int.ofNat_lt.mpr j.isLt
        have hq1 : q = 1 := by nlinarith
        subst hq1
        simp at hq
        omega
      · intro hj; refine ⟨1, ?_⟩; omega
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (hdvd.mp h1) h2
    · exact absurd (hdvd.mpr h2) h1
    · ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      blockD, modeStiffnessBlock, smul_eq_mul, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
  · -- (0, 1) entry
    have h01 :
        ∑ m ∈ Finset.Ico 1 n,
            ngonRoot n (j.val * m) *
              (((μ / r ^ 2 : ℝ) : ℂ) *
                (star (ngonRoot n m) + 1 / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ))) =
          ((μ / r ^ 2 : ℝ) : ℂ) *
            ((-1 + if j.val = 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ)) := by
      rw [← hstar_sum, ← hc_sum, ← Finset.sum_add_distrib]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h01]
    push_cast
    ring
  · -- (1, 0) entry
    have h10 :
        ∑ m ∈ Finset.Ico 1 n,
            ngonRoot n (j.val * m) *
              (((μ / r ^ 2 : ℝ) : ℂ) *
                (ngonRoot n m + 1 / ((4 * Real.sin (Real.pi * m / n) ^ 2 : ℝ) : ℂ))) =
          ((μ / r ^ 2 : ℝ) : ℂ) *
            ((-1 + if j.val = n - 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ)) := by
      rw [← hplus_sum, ← hc_sum, ← Finset.sum_add_distrib]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h10]
    push_cast
    ring

/-- Mode-`j` quartic characteristic polynomial:
`λ^4 + 2 ω^2 λ^2 + ω^4` minus the product of the two off-diagonal mode entries. -/
noncomputable def modeCharPoly (r ω μ : ℝ) (n : ℕ) (j : Fin n) : Polynomial ℂ :=
  Polynomial.X ^ 4 + Polynomial.C ((2 * ω ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C
      (((ω ^ 4 : ℝ) : ℂ) -
        ((((1 : ℝ) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ) +
          ((μ / r ^ 2 : ℝ) : ℂ) *
            ((if j.val = 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ))) *
        ((((1 : ℝ) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ) +
          ((μ / r ^ 2 : ℝ) : ℂ) *
            ((if j.val = n - 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ))))

/-- Definitional unfolding of `modeCharPoly`. -/
theorem modeCharPoly_def (r ω μ : ℝ) (n : ℕ) (j : Fin n) :
    modeCharPoly r ω μ n j =
      Polynomial.X ^ 4 + Polynomial.C ((2 * ω ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C
          (((ω ^ 4 : ℝ) : ℂ) -
            ((((1 : ℝ) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ) +
              ((μ / r ^ 2 : ℝ) : ℂ) *
                ((if j.val = 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ))) *
            ((((1 : ℝ) / r ^ 2 - centralLinCoeffA ω μ n : ℝ) : ℂ) +
              ((μ / r ^ 2 : ℝ) : ℂ) *
                ((if j.val = n - 1 then (n : ℂ) else 0) + (modeCoeffC n j.val : ℂ)))) := by
  rfl

/-- Determinant of the `2 × 2` mode-`j` characteristic matrix `X^2 I - X Ω - modeStiffnessBlock`
equals `modeCharPoly r ω μ n j`. -/
theorem det_modeCharMatrix (r ω μ : ℝ) (n : ℕ) (j : Fin n) :
    ((Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) -
      (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C -
      (modeStiffnessBlock r ω μ n j).map Polynomial.C).det = modeCharPoly r ω μ n j := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    Matrix.of_apply, blockOmega, modeStiffnessBlock, smul_eq_mul,
    zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
    map_zero, zero_sub]
  have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [sq, ← Polynomial.C_mul, Complex.I_mul_I, Polynomial.C_neg, Polynomial.C_1]
  simp only [Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
  have hexp :
      ((Polynomial.X : Polynomial ℂ) ^ 2 -
          (Polynomial.X : Polynomial ℂ) * (-2 * Polynomial.C Complex.I * Polynomial.C (ω : ℂ)) -
          Polynomial.C (ω : ℂ) ^ 2) *
        ((Polynomial.X : Polynomial ℂ) ^ 2 -
          (Polynomial.X : Polynomial ℂ) * (2 * Polynomial.C Complex.I * Polynomial.C (ω : ℂ)) -
          Polynomial.C (ω : ℂ) ^ 2) =
      (Polynomial.X : Polynomial ℂ) ^ 4 -
        4 * (Polynomial.C Complex.I) ^ 2 *
          Polynomial.C (ω : ℂ) ^ 2 * (Polynomial.X : Polynomial ℂ) ^ 2 -
        2 * Polynomial.C (ω : ℂ) ^ 2 * (Polynomial.X : Polynomial ℂ) ^ 2 +
        Polynomial.C (ω : ℂ) ^ 4 := by
    ring
  rw [hexp, hI2]
  have hC2 : (Polynomial.C ((2 * ω ^ 2 : ℝ) : ℂ) : Polynomial ℂ) =
      2 * Polynomial.C (ω : ℂ) ^ 2 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Polynomial.C_mul,
      map_ofNat, Polynomial.C_pow]
  have hC4 : (Polynomial.C ((ω ^ 4 : ℝ) : ℂ) : Polynomial ℂ) =
      Polynomial.C (ω : ℂ) ^ 4 := by
    rw [Complex.ofReal_pow, Polynomial.C_pow]
  simp only [modeCharPoly, Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, hC2, hC4]
  ring

/-- Complete Fourier characteristic polynomial factorization of the `4n × 4n` linearization matrix
for `2 ≤ n`:
`(centralLinearizationMatrix r ω μ n).charpoly = ∏ j : Fin n, modeCharPoly r ω μ n j`. -/
theorem charpoly_centralLinearizationMatrix {n : ℕ} (hn : 2 ≤ n) (r ω μ : ℝ) :
    (centralLinearizationMatrix r ω μ n).charpoly = ∏ j : Fin n, modeCharPoly r ω μ n j := by
  have hne : NeZero n := ⟨by omega⟩
  rw [centralLinearizationMatrix, charpoly_blockCompanionMatrix]
  set U : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_unit : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hU_det : (U.map Polynomial.C).det * (Uᴴ.map Polynomial.C).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.map_mul, hU_unit]
    simp
  set P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) ^ 2 •
        (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (Polynomial ℂ)) -
      (Polynomial.X : Polynomial ℂ) •
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω).map Polynomial.C) -
      (stiffnessBlockCirculant r ω μ n).map Polynomial.C
  have hconj :
      (U.map Polynomial.C) * P * (Uᴴ.map Polynomial.C) =
        Matrix.blockDiagRect fun k : Fin n ↦
          (Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) -
            (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C -
            (Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n) k).map Polynomial.C := by
    have h1 :
        (U.map Polynomial.C) *
            ((Polynomial.X : Polynomial ℂ) ^ 2 •
              (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) (Polynomial ℂ))) *
            (Uᴴ.map Polynomial.C) =
          Matrix.blockDiagRect fun _ : Fin n ↦
            (Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.map_mul, hU_unit]
      ext ⟨k, a⟩ ⟨l, b⟩
      rw [Matrix.blockDiagRect_apply]
      by_cases hkl : k = l <;> by_cases hab : a = b <;> simp [hkl, hab]
    have h2 :
        (U.map Polynomial.C) *
            ((Polynomial.X : Polynomial ℂ) •
              (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω).map Polynomial.C)) *
            (Uᴴ.map Polynomial.C) =
          Matrix.blockDiagRect fun _ : Fin n ↦
            (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
      have hcomm :
          U * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω) * Uᴴ =
            Matrix.blockDiagRect fun _ : Fin n ↦ blockOmega ω := by
        have hmul :
            U * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ blockOmega ω) * Uᴴ =
              (Matrix.posDFTMatrix n * 1 * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ
                ((1 : Matrix (Fin 2) (Fin 2) ℂ) * blockOmega ω * 1) := by
          simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul]
        rw [hmul, Matrix.mul_one, Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul,
          Matrix.mul_one]
        ext ⟨k, a⟩ ⟨l, b⟩
        rw [Matrix.blockDiagRect_apply, Matrix.kroneckerMap_apply]
        by_cases hkl : k = l <;> simp [hkl, Matrix.one_apply]
      rw [hcomm, Matrix.blockDiagRect_map _ Polynomial.C_0, Matrix.blockDiagRect_smul]
    have h3 :
        (U.map Polynomial.C) * ((stiffnessBlockCirculant r ω μ n).map Polynomial.C) *
            (Uᴴ.map Polynomial.C) =
          Matrix.blockDiagRect fun k : Fin n ↦
            (Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n) k).map Polynomial.C := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]
      have hcirc :
          U * stiffnessBlockCirculant r ω μ n * Uᴴ =
            Matrix.blockDiagRect (Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n)) := by
        simp only [U, stiffnessBlockCirculant, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one]
        exact Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose
          (stiffnessBlockSeq r ω μ n)
      rw [hcirc, Matrix.blockDiagRect_map _ Polynomial.C_0]
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, h1, h2, h3, Matrix.blockDiagRect_sub]
  have hdet_blockDiagRect :
      ∀ B : Fin n → Matrix (Fin 2) (Fin 2) (Polynomial ℂ),
        (Matrix.blockDiagRect B).det = ∏ k : Fin n, (B k).det := by
    intro B
    have heq : Matrix.blockDiagRect B =
        (Matrix.blockDiagonal B).submatrix (Equiv.prodComm (Fin n) (Fin 2))
          (Equiv.prodComm (Fin n) (Fin 2)) := by
      ext ⟨k, a⟩ ⟨l, b⟩
      simp [Matrix.blockDiagRect_apply, Matrix.blockDiagonal_apply]
    rw [heq, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  have hdet_P :
      P.det =
        ∏ k : Fin n,
          ((Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) -
            (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C -
            (Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n) k).map Polynomial.C).det := by
    have hdet_conj := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hU_det, one_mul,
      hdet_blockDiagRect] at hdet_conj
    exact hdet_conj
  rw [hdet_P, ← Equiv.prod_comp (Equiv.neg (Fin n)) (fun k : Fin n ↦
    ((Polynomial.X : Polynomial ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) -
      (Polynomial.X : Polynomial ℂ) • (blockOmega ω).map Polynomial.C -
      (Matrix.blockCirculantFreq (stiffnessBlockSeq r ω μ n) k).map Polynomial.C).det)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Equiv.neg_apply, blockCirculantFreq_stiffnessBlockSeq_neg hn, det_modeCharMatrix]

/-- Counterexample demonstrating that replacing `δ_{j = n - 1}` by `δ_{j = 1}` in the second factor
of `\label{eq: main_lin}` (`main.tex:807`) disagrees with `modeCharPoly` at `n = 3`, `j = 2`:
for `r = 1`, `ω = 1`, `μ = 1 / 2`, `modeCharPoly 1 1 (1 / 2) 3 ⟨2, by decide⟩` has nonzero
constant term `(-7 / 36 : ℂ)`, whereas substituting `δ_{j = 1}` in both factors yields constant
term `0`. -/
theorem counterexample_eq_main_lin_delta_typo :
    let j : Fin 3 := ⟨2, by decide⟩
    let typoConst : ℂ :=
      1 - (((1 - centralLinCoeffA 1 (1 / 2) 3 : ℝ) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) *
          ((if j.val = 1 then (3 : ℂ) else 0) + (modeCoeffC 3 j.val : ℂ))) *
      (((1 - centralLinCoeffA 1 (1 / 2) 3 : ℝ) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) *
          ((if j.val = 1 then (3 : ℂ) else 0) + (modeCoeffC 3 j.val : ℂ)))
    (modeCharPoly 1 1 (1 / 2) 3 j).coeff 0 ≠ typoConst := by
  intro j typoConst
  have hc2 : modeCoeffC 3 2 = -1 / 3 := by
    rw [modeCoeffC_def, PaperLib.Real.fourierCosecantSqSum_three_two]; norm_num
  have ha : centralLinCoeffA 1 (1 / 2) 3 = -1 / 9 := by rw [centralLinCoeffA]; norm_num
  simp only [modeCharPoly, typoConst, j, hc2, ha, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_C]
  norm_num

end

end Papers.arxiv_2404_17899
