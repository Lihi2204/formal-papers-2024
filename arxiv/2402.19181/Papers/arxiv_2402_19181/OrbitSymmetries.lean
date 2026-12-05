module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.VariationalEquations

/-!
# Periodicity and Reflection Symmetries of the HR4BP

This module proves the `π`-periodicity of the HR4BP potential, acceleration, and variational
matrices in `τ`, together with the time-reversing planar reflections `S₁` (about the `xz`-plane),
`S₂` (about the `yz`-plane), and the spatial `z`-reflection symmetry (`arXiv:2402.19181`).

## Main declarations

- **Forcing `π`-periodicity**: `hr4bpPotential_periodic`, `hr4bpGradPotential_periodic`,
  `hr4bpAccel_periodic`, `hr4bpHessianPotential_periodic`, `hr4bpJacobianA_periodic`,
  `hr4bpParamMatrixC_periodic`, `IsHr4bpSolution.comp_add_int_mul_pi`.
- **Planar and out-of-plane reflection symmetries**: `planarReflectPos`, `planarReflectVel`,
  `zReflectVec`, `IsHr4bpSolution.planarReflect_int_mul_pi_sub`, `IsHr4bpSolution.symS1`,
  `IsHr4bpSolution.symS2`, `IsHr4bpSolution.periodic_planarReflect_neg`,
  `IsHr4bpSolution.periodic_planarReflect_neg_planar`, `IsHr4bpSolution.zReflect`,
  `IsHr4bpSolution.periodic_zReflect`.

## Source correspondence

- `2_1_H4EM.tex`: `π`-periodicity (line 27), and periodic-orbit
  reflection (lines 109-110).
- `3_3_GHPO.tex`: northern/southern `z`-reflection symmetry
  (line 18).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 5. Periodicity and Reflection Symmetries -/

private lemma cos_two_mul_add_pi (τ : ℝ) :
    Real.cos (2 * (τ + Real.pi)) = Real.cos (2 * τ) := by
  rw [show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma sin_two_mul_add_pi (τ : ℝ) :
    Real.sin (2 * (τ + Real.pi)) = Real.sin (2 * τ) := by
  rw [show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma hillVariationOrbitDerivM_periodic (m : ℝ) :
    Function.Periodic (fun τ ↦ hillVariationOrbitDerivM τ m) Real.pi := by
  intro τ
  have hcos (n : ℕ) : Real.cos (2 * (n : ℝ) * (τ + Real.pi)) = Real.cos (2 * (n : ℝ) * τ) := by
    rw [show 2 * (n : ℝ) * (τ + Real.pi) = 2 * (n : ℝ) * τ + (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_nat_mul_two_pi (2 * (n : ℝ) * τ) n
  have hsin (n : ℕ) : Real.sin (2 * (n : ℝ) * (τ + Real.pi)) = Real.sin (2 * (n : ℝ) * τ) := by
    rw [show 2 * (n : ℝ) * (τ + Real.pi) = 2 * (n : ℝ) * τ + (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi (2 * (n : ℝ) * τ) n
  ext i; fin_cases i <;> simp [hcos, hsin]

/-- $\pi$-periodicity of `hr4bpPrimaryVec1` in scaled time $\tau$. -/
theorem hr4bpPrimaryVec1_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpPrimaryVec1 μ m τ r) Real.pi := fun τ ↦ by
  simp only [hr4bpPrimaryVec1_def, hillVariationOrbit_periodic m τ]
theorem hr4bpPrimaryVec1_add_int_mul_pi (μ m τ : ℝ) (k : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m (τ + (k : ℝ) * Real.pi) r = hr4bpPrimaryVec1 μ m τ r :=
  (hr4bpPrimaryVec1_periodic μ m r).int_mul k τ

/-- $\pi$-periodicity of `hr4bpPrimaryVec2` in scaled time $\tau$. -/
theorem hr4bpPrimaryVec2_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpPrimaryVec2 μ m τ r) Real.pi := fun τ ↦ by
  simp only [hr4bpPrimaryVec2_def, hillVariationOrbit_periodic m τ]
theorem hr4bpPrimaryVec2_add_int_mul_pi (μ m τ : ℝ) (k : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m (τ + (k : ℝ) * Real.pi) r = hr4bpPrimaryVec2 μ m τ r :=
  (hr4bpPrimaryVec2_periodic μ m r).int_mul k τ

/-- $\pi$-periodicity of `hr4bpPotential` in scaled time $\tau$. -/
theorem hr4bpPotential_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpPotential μ m τ r) Real.pi := fun τ ↦ by
  simp only [hr4bpPotential_def, cos_two_mul_add_pi, sin_two_mul_add_pi,
    hr4bpPrimaryVec1_periodic μ m r τ, hr4bpPrimaryVec2_periodic μ m r τ]
theorem hr4bpPotential_add_int_mul_pi (μ m τ : ℝ) (k : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPotential μ m (τ + (k : ℝ) * Real.pi) r = hr4bpPotential μ m τ r :=
  (hr4bpPotential_periodic μ m r).int_mul k τ

/-- $\pi$-periodicity of `hr4bpGradPotential` in scaled time $\tau$. -/
theorem hr4bpGradPotential_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpGradPotential μ m τ r) Real.pi := fun τ ↦ by
  simp only [hr4bpGradPotential_def, cos_two_mul_add_pi, sin_two_mul_add_pi,
    hr4bpPrimaryVec1_periodic μ m r τ, hr4bpPrimaryVec2_periodic μ m r τ]
theorem hr4bpGradPotential_add_int_mul_pi (μ m τ : ℝ) (k : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m (τ + (k : ℝ) * Real.pi) r = hr4bpGradPotential μ m τ r :=
  (hr4bpGradPotential_periodic μ m r).int_mul k τ

/-- $\pi$-periodicity of `hr4bpAccel` in scaled time $\tau$. -/
theorem hr4bpAccel_periodic (μ m : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpAccel μ m τ X) Real.pi := fun τ ↦ by
  simp only [hr4bpAccel_def, hr4bpGradPotential_periodic μ m X.1 τ]
theorem hr4bpAccel_add_int_mul_pi (μ m τ : ℝ) (k : ℤ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m (τ + (k : ℝ) * Real.pi) X = hr4bpAccel μ m τ X :=
  (hr4bpAccel_periodic μ m X).int_mul k τ

/-- $\pi$-periodicity of `hr4bpVectorField` in scaled time $\tau$. -/
theorem hr4bpVectorField_periodic (μ m : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpVectorField μ m τ X) Real.pi := fun τ ↦ by
  simp only [hr4bpVectorField_def, hr4bpAccel_periodic μ m X τ]
theorem hr4bpVectorField_add_int_mul_pi (μ m τ : ℝ) (k : ℤ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpVectorField μ m (τ + (k : ℝ) * Real.pi) X = hr4bpVectorField μ m τ X :=
  (hr4bpVectorField_periodic μ m X).int_mul k τ

/-- $\pi$-periodicity of `hr4bpHessianPotential` in scaled time $\tau$. -/
theorem hr4bpHessianPotential_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpHessianPotential μ m τ r) Real.pi := fun τ ↦ by
  simp only [hr4bpHessianPotential_def, cos_two_mul_add_pi, sin_two_mul_add_pi,
    hr4bpPrimaryVec1_periodic μ m r τ, hr4bpPrimaryVec2_periodic μ m r τ]
theorem hr4bpHessianPotential_add_int_mul_pi (μ m τ : ℝ) (k : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpHessianPotential μ m (τ + (k : ℝ) * Real.pi) r = hr4bpHessianPotential μ m τ r :=
  (hr4bpHessianPotential_periodic μ m r).int_mul k τ

/-- $\pi$-periodicity of `hr4bpJacobianA` in scaled time $\tau$. -/
theorem hr4bpJacobianA_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpJacobianA μ m τ r) Real.pi := fun τ ↦ by
  simp only [hr4bpJacobianA_def, hr4bpHessianPotential_periodic μ m r τ]
theorem hr4bpJacobianA_add_int_mul_pi (μ m τ : ℝ) (k : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpJacobianA μ m (τ + (k : ℝ) * Real.pi) r = hr4bpJacobianA μ m τ r :=
  (hr4bpJacobianA_periodic μ m r).int_mul k τ

private lemma hr4bpGradPotentialDerivM_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpGradPotentialDerivM μ m τ r) Real.pi := by
  intro τ
  have hn1 : hr4bpPrimaryNorm1DerivM μ m (τ + Real.pi) r = hr4bpPrimaryNorm1DerivM μ m τ r := by
    simp only [hr4bpPrimaryNorm1DerivM_def, hr4bpPrimaryVec1_periodic μ m r τ,
      hillVariationOrbitDerivM_periodic m τ]
  have hn2 : hr4bpPrimaryNorm2DerivM μ m (τ + Real.pi) r = hr4bpPrimaryNorm2DerivM μ m τ r := by
    simp only [hr4bpPrimaryNorm2DerivM_def, hr4bpPrimaryVec2_periodic μ m r τ,
      hillVariationOrbitDerivM_periodic m τ]
  simp only [hr4bpGradPotentialDerivM_def, cos_two_mul_add_pi, sin_two_mul_add_pi,
    hr4bpPrimaryVec1_periodic μ m r τ, hr4bpPrimaryVec2_periodic μ m r τ,
    hillVariationOrbitDerivM_periodic m τ, hn1, hn2]

private lemma hr4bpGradPotentialDerivMu_periodic (μ m : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpGradPotentialDerivMu μ m τ r) Real.pi := by
  intro τ
  have hn1 : hr4bpPrimaryNorm1DerivMu μ m (τ + Real.pi) r = hr4bpPrimaryNorm1DerivMu μ m τ r := by
    simp only [hr4bpPrimaryNorm1DerivMu_def, hr4bpPrimaryVec1_periodic μ m r τ,
      hillVariationOrbit_periodic m τ]
  have hn2 : hr4bpPrimaryNorm2DerivMu μ m (τ + Real.pi) r = hr4bpPrimaryNorm2DerivMu μ m τ r := by
    simp only [hr4bpPrimaryNorm2DerivMu_def, hr4bpPrimaryVec2_periodic μ m r τ,
      hillVariationOrbit_periodic m τ]
  simp only [hr4bpGradPotentialDerivMu_def, hr4bpPrimaryVec1_periodic μ m r τ,
    hr4bpPrimaryVec2_periodic μ m r τ, hillVariationOrbit_periodic m τ, hn1, hn2]

/-- $\pi$-periodicity of `hr4bpParamMatrixC` in scaled time $\tau$. -/
theorem hr4bpParamMatrixC_periodic (μ m : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun τ ↦ hr4bpParamMatrixC μ m τ X) Real.pi := by
  intro τ; simp only [hr4bpParamMatrixC_def, hr4bpGradPotentialDerivM_periodic μ m X.1 τ,
    hr4bpGradPotentialDerivMu_periodic μ m X.1 τ]
theorem hr4bpParamMatrixC_add_int_mul_pi (μ m τ : ℝ) (k : ℤ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpParamMatrixC μ m (τ + (k : ℝ) * Real.pi) X = hr4bpParamMatrixC μ m τ X :=
  (hr4bpParamMatrixC_periodic μ m X).int_mul k τ

/-- Shifting time by any integer multiple $k \pi$ preserves HR4BP trajectories. -/
theorem IsHr4bpSolution.comp_add_int_mul_pi {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (k : ℤ) :
    IsHr4bpSolution μ m (fun τ ↦ r (τ + (k : ℝ) * Real.pi))
      (fun τ ↦ v (τ + (k : ℝ) * Real.pi)) := by
  rw [isHr4bpSolution_def]
  intro τ
  let s := τ + (k : ℝ) * Real.pi
  have ht : HasDerivAt (fun t : ℝ ↦ t + (k : ℝ) * Real.pi) 1 τ := (hasDerivAt_id' τ).add_const _
  have hv1 := (hr4bpPrimaryVec1_add_int_mul_pi μ m τ k (r s)).symm
  have hv2 := (hr4bpPrimaryVec2_add_int_mul_pi μ m τ k (r s)).symm
  have hacc := (hr4bpAccel_add_int_mul_pi μ m τ k (r s, v s)).symm
  refine ⟨hv1 ▸ hsol.primaryVec1_ne_zero s, hv2 ▸ hsol.primaryVec2_ne_zero s, ?_, ?_⟩
  · have h1 := (hsol.hasDerivAt_pos s).scomp τ ht; rwa [one_smul] at h1
  · have h2 := (hsol.hasDerivAt_vel s).scomp τ ht; rwa [one_smul, ← hacc] at h2

/-- Planar $xz$-plane position reflection $(x, y, z) \mapsto (x, -y, z)$. -/
def planarReflectPos (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r 0, -r 1, r 2]

lemma planarReflectPos_def (r : EuclideanSpace ℝ (Fin 3)) :
    planarReflectPos r = !₂[r 0, -r 1, r 2] := by rfl
@[simp] lemma planarReflectPos_apply_zero (r : EuclideanSpace ℝ (Fin 3)) :
    planarReflectPos r 0 = r 0 := by rfl
@[simp] lemma planarReflectPos_apply_one (r : EuclideanSpace ℝ (Fin 3)) :
    planarReflectPos r 1 = -r 1 := by rfl
@[simp] lemma planarReflectPos_apply_two (r : EuclideanSpace ℝ (Fin 3)) :
    planarReflectPos r 2 = r 2 := by rfl
@[simp] lemma planarReflectPos_planarReflectPos (r : EuclideanSpace ℝ (Fin 3)) :
    planarReflectPos (planarReflectPos r) = r := by ext i; fin_cases i <;> simp
@[simp] lemma norm_planarReflectPos (r : EuclideanSpace ℝ (Fin 3)) :
    ‖planarReflectPos r‖ = ‖r‖ := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
@[simp] lemma planarReflectPos_eq_zero_iff (r : EuclideanSpace ℝ (Fin 3)) :
    planarReflectPos r = 0 ↔ r = 0 := by rw [← norm_eq_zero, norm_planarReflectPos, norm_eq_zero]

/-- Time-reversed $xz$-plane velocity reflection $(x', y', z') \mapsto (-x', y', -z')$. -/
def planarReflectVel (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-v 0, v 1, -v 2]

lemma planarReflectVel_def (v : EuclideanSpace ℝ (Fin 3)) :
    planarReflectVel v = !₂[-v 0, v 1, -v 2] := by rfl
@[simp] lemma planarReflectVel_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    planarReflectVel v 0 = -v 0 := by rfl
@[simp] lemma planarReflectVel_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    planarReflectVel v 1 = v 1 := by rfl
@[simp] lemma planarReflectVel_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    planarReflectVel v 2 = -v 2 := by rfl
@[simp] lemma planarReflectVel_planarReflectVel (v : EuclideanSpace ℝ (Fin 3)) :
    planarReflectVel (planarReflectVel v) = v := by ext i; fin_cases i <;> simp
@[simp] lemma norm_planarReflectVel (v : EuclideanSpace ℝ (Fin 3)) :
    ‖planarReflectVel v‖ = ‖v‖ := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Out-of-plane northern/southern $xy$-plane reflection $(w_0, w_1, w_2) \mapsto (w_0, w_1, -w_2)$.
-/
def zReflectVec (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[w 0, w 1, -w 2]

lemma zReflectVec_def (w : EuclideanSpace ℝ (Fin 3)) : zReflectVec w = !₂[w 0, w 1, -w 2] := by rfl
@[simp] lemma zReflectVec_apply_zero (w : EuclideanSpace ℝ (Fin 3)) :
    zReflectVec w 0 = w 0 := by rfl
@[simp] lemma zReflectVec_apply_one (w : EuclideanSpace ℝ (Fin 3)) :
    zReflectVec w 1 = w 1 := by rfl
@[simp] lemma zReflectVec_apply_two (w : EuclideanSpace ℝ (Fin 3)) :
    zReflectVec w 2 = -w 2 := by rfl
@[simp] lemma zReflectVec_zReflectVec (w : EuclideanSpace ℝ (Fin 3)) :
    zReflectVec (zReflectVec w) = w := by ext i; fin_cases i <;> simp
@[simp] lemma norm_zReflectVec (w : EuclideanSpace ℝ (Fin 3)) :
    ‖zReflectVec w‖ = ‖w‖ := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
@[simp] lemma zReflectVec_eq_zero_iff (w : EuclideanSpace ℝ (Fin 3)) :
    zReflectVec w = 0 ↔ w = 0 := by rw [← norm_eq_zero, norm_zReflectVec, norm_eq_zero]

private lemma hasDerivAt_diag3 (c₀ c₁ c₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ u, f u = !₂[c₀ * u 0, c₁ * u 1, c₂ * u 2])
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hγ : HasDerivAt γ w t₀) :
    HasDerivAt (fun t ↦ f (γ t)) (f w) t₀ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![c₀, 0, 0], ![0, c₁, 0], ![0, 0, c₂]]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hL : ∀ u, L u = f u := fun u ↦ by
    rw [hf u]; ext i; fin_cases i <;>
      simp [L, M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
        PiLp.toLp_apply]
  exact ((L.hasFDerivAt.comp_hasDerivAt t₀ hγ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (hL (γ t)).symm)).congr_deriv (hL w)

private lemma hasDerivAt_planarReflectPos {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hγ : HasDerivAt γ w t₀) :
    HasDerivAt (fun t ↦ planarReflectPos (γ t)) (planarReflectPos w) t₀ :=
  hasDerivAt_diag3 1 (-1) 1 (fun u ↦ by ext i; fin_cases i <;> simp) hγ

private lemma hasDerivAt_planarReflectVel {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hγ : HasDerivAt γ w t₀) :
    HasDerivAt (fun t ↦ planarReflectVel (γ t)) (planarReflectVel w) t₀ :=
  hasDerivAt_diag3 (-1) 1 (-1) (fun u ↦ by ext i; fin_cases i <;> simp) hγ

private lemma hasDerivAt_zReflectVec {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hγ : HasDerivAt γ w t₀) :
    HasDerivAt (fun t ↦ zReflectVec (γ t)) (zReflectVec w) t₀ :=
  hasDerivAt_diag3 1 1 (-1) (fun u ↦ by ext i; fin_cases i <;> simp) hγ

private lemma hr4bpPrimaryVec1_planarReflect (μ m τ : ℝ) (n : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ (planarReflectPos r) =
      planarReflectPos (hr4bpPrimaryVec1 μ m ((n : ℝ) * Real.pi - τ) r) := by
  have hρ := hillVariationOrbit_int_mul_pi_sub n ((n : ℝ) * Real.pi - τ) m
  rw [show (n : ℝ) * Real.pi - ((n : ℝ) * Real.pi - τ) = τ by ring] at hρ
  ext i; fin_cases i
  · simp [hρ]
  · simp only [Fin.mk_one, hr4bpPrimaryVec1_apply_one, planarReflectPos_apply_one, hρ,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp

private lemma hr4bpPrimaryVec2_planarReflect (μ m τ : ℝ) (n : ℤ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m τ (planarReflectPos r) =
      planarReflectPos (hr4bpPrimaryVec2 μ m ((n : ℝ) * Real.pi - τ) r) := by
  have hρ := hillVariationOrbit_int_mul_pi_sub n ((n : ℝ) * Real.pi - τ) m
  rw [show (n : ℝ) * Real.pi - ((n : ℝ) * Real.pi - τ) = τ by ring] at hρ
  ext i; fin_cases i
  · simp [hρ]
  · simp only [Fin.mk_one, hr4bpPrimaryVec2_apply_one, planarReflectPos_apply_one, hρ,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp

private lemma hr4bpGradPotential_planarReflect (μ m τ : ℝ) (n : ℤ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpGradPotential μ m τ (planarReflectPos r) =
      planarReflectPos (hr4bpGradPotential μ m ((n : ℝ) * Real.pi - τ) r) := by
  have h1 := hr4bpPrimaryVec1_planarReflect μ m τ n r
  have h2 := hr4bpPrimaryVec2_planarReflect μ m τ n r
  have hcos : Real.cos (2 * τ) = Real.cos (2 * ((n : ℝ) * Real.pi - τ)) := by
    rw [show 2 * τ = -(2 * ((n : ℝ) * Real.pi - τ)) + (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hsin : Real.sin (2 * τ) = -Real.sin (2 * ((n : ℝ) * Real.pi - τ)) := by
    rw [show 2 * τ = -(2 * ((n : ℝ) * Real.pi - τ)) + (n : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, planarReflectPos_apply_zero, planarReflectPos_apply_one,
      hr4bpGradPotential_apply_zero, h1, h2, norm_planarReflectPos, hcos, hsin]; ring
  · simp only [Fin.mk_one, planarReflectPos_apply_zero, planarReflectPos_apply_one,
      hr4bpGradPotential_apply_one, h1, h2, norm_planarReflectPos, hcos, hsin]; ring
  · simp only [Fin.reduceFinMk, planarReflectPos_apply_two, hr4bpGradPotential_apply_two,
      h1, h2, norm_planarReflectPos]

private lemma hr4bpAccel_planarReflect (μ m τ : ℝ) (n : ℤ) (r v : EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m τ (planarReflectPos r, planarReflectVel v) =
      planarReflectVel (-hr4bpAccel μ m ((n : ℝ) * Real.pi - τ) (r, v)) := by
  have hg := hr4bpGradPotential_planarReflect μ m τ n r
  ext i; fin_cases i
  · simp only [Fin.zero_eta, hr4bpAccel_apply_zero, planarReflectVel_apply_zero,
      planarReflectVel_apply_one, PiLp.neg_apply, hg, planarReflectPos_apply_zero]; ring
  · simp only [Fin.mk_one, hr4bpAccel_apply_one, planarReflectVel_apply_zero,
      planarReflectVel_apply_one, PiLp.neg_apply, hg, planarReflectPos_apply_one]; ring
  · simp only [Fin.reduceFinMk, hr4bpAccel_apply_two, planarReflectVel_apply_two,
      PiLp.neg_apply, hg, planarReflectPos_apply_two]; ring

/-- Master time-reversal reflection theorem: for every integer $n \in \mathbb{Z}$, reflecting an
HR4BP solution across $\tau = n \pi / 2$ via $(r'(\tau), v'(\tau)) =
(\mathrm{planarReflectPos}(r(n\pi - \tau)), \mathrm{planarReflectVel}(v(n\pi - \tau)))$ produces an
HR4BP solution. -/
theorem IsHr4bpSolution.planarReflect_int_mul_pi_sub {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) (n : ℤ) :
    IsHr4bpSolution μ m (fun τ ↦ planarReflectPos (r ((n : ℝ) * Real.pi - τ)))
      (fun τ ↦ planarReflectVel (v ((n : ℝ) * Real.pi - τ))) := by
  rw [isHr4bpSolution_def]
  intro τ
  let s := (n : ℝ) * Real.pi - τ
  have ht : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi - t) (-1) τ := by
    simpa using (hasDerivAt_const τ ((n : ℝ) * Real.pi)).fun_sub (hasDerivAt_id' τ)
  have h1 : hr4bpPrimaryVec1 μ m τ (planarReflectPos (r s)) ≠ 0 := by
    rw [hr4bpPrimaryVec1_planarReflect μ m τ n (r s), ne_eq, planarReflectPos_eq_zero_iff]
    exact hsol.primaryVec1_ne_zero s
  have h2 : hr4bpPrimaryVec2 μ m τ (planarReflectPos (r s)) ≠ 0 := by
    rw [hr4bpPrimaryVec2_planarReflect μ m τ n (r s), ne_eq, planarReflectPos_eq_zero_iff]
    exact hsol.primaryVec2_ne_zero s
  have hr_comp : HasDerivAt (fun t ↦ r ((n : ℝ) * Real.pi - t)) (-v s) τ := by
    have h := (hsol.hasDerivAt_pos s).scomp τ ht; rwa [neg_one_smul] at h
  have hv_comp : HasDerivAt (fun t ↦ v ((n : ℝ) * Real.pi - t))
      (-hr4bpAccel μ m s (r s, v s)) τ := by
    have h := (hsol.hasDerivAt_vel s).scomp τ ht; rwa [neg_one_smul] at h
  refine ⟨h1, h2, ?_, ?_⟩
  · refine (hasDerivAt_planarReflectPos hr_comp).congr_deriv ?_; ext i; fin_cases i <;> simp [s]
  · exact (hasDerivAt_planarReflectVel hv_comp).congr_deriv
      (hr4bpAccel_planarReflect μ m τ n (r s) (v s)).symm

/-- Reflection symmetry $S_1$: for any HR4BP solution `(r, v)` and integer $k \in \mathbb{Z}$, the
reflected trajectory `(r', v')` defined via $n = 2 k$ is an HR4BP solution satisfying
$(r'(k\pi - \tau), v'(k\pi - \tau)) =
(\mathrm{planarReflectPos}(r(k\pi + \tau)), \mathrm{planarReflectVel}(v(k\pi + \tau)))$. -/
theorem IsHr4bpSolution.symS1 {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (k : ℤ) :
    let r' := fun t ↦ planarReflectPos (r (((2 * k : ℤ) : ℝ) * Real.pi - t))
    let v' := fun t ↦ planarReflectVel (v (((2 * k : ℤ) : ℝ) * Real.pi - t))
    IsHr4bpSolution μ m r' v' ∧
      ∀ τ, (r' ((k : ℝ) * Real.pi - τ), v' ((k : ℝ) * Real.pi - τ)) =
        (planarReflectPos (r ((k : ℝ) * Real.pi + τ)),
          planarReflectVel (v ((k : ℝ) * Real.pi + τ))) := by
  refine ⟨hsol.planarReflect_int_mul_pi_sub (2 * k), fun τ ↦ ?_⟩
  simp only [show ((2 * k : ℤ) : ℝ) * Real.pi - ((k : ℝ) * Real.pi - τ) = (k : ℝ) * Real.pi + τ
    by push_cast; ring]

/-- Reflection symmetry $S_2$: for any HR4BP solution `(r, v)` and integer $k \in \mathbb{Z}$, the
reflected trajectory `(r', v')` defined via $n = 2 k + 1$ is an HR4BP solution satisfying
$(r'(k\pi + \pi / 2 - \tau), v'(k\pi + \pi / 2 - \tau)) =
(\mathrm{planarReflectPos}(r(k\pi + \pi / 2 + \tau)),
  \mathrm{planarReflectVel}(v(k\pi + \pi / 2 + \tau)))$. -/
theorem IsHr4bpSolution.symS2 {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (k : ℤ) :
    let r' := fun t ↦ planarReflectPos (r (((2 * k + 1 : ℤ) : ℝ) * Real.pi - t))
    let v' := fun t ↦ planarReflectVel (v (((2 * k + 1 : ℤ) : ℝ) * Real.pi - t))
    IsHr4bpSolution μ m r' v' ∧
      ∀ τ, (r' ((k : ℝ) * Real.pi + Real.pi / 2 - τ),
          v' ((k : ℝ) * Real.pi + Real.pi / 2 - τ)) =
        (planarReflectPos (r ((k : ℝ) * Real.pi + Real.pi / 2 + τ)),
          planarReflectVel (v ((k : ℝ) * Real.pi + Real.pi / 2 + τ))) := by
  refine ⟨hsol.planarReflect_int_mul_pi_sub (2 * k + 1), fun τ ↦ ?_⟩
  simp only [show ((2 * k + 1 : ℤ) : ℝ) * Real.pi - ((k : ℝ) * Real.pi + Real.pi / 2 - τ) =
    (k : ℝ) * Real.pi + Real.pi / 2 + τ by push_cast; ring]

/-- Periodic-orbit reflection symmetry: if `(r, v)` is a `T`-periodic HR4BP solution, then
`r' τ := planarReflectPos (r (-τ))` and `v' τ := planarReflectVel (v (-τ))` form a `T`-periodic
HR4BP solution with state `(planarReflectPos (r τ₀), planarReflectVel (v τ₀))` at `-τ₀`. -/
theorem IsHr4bpSolution.periodic_planarReflect_neg {μ m T : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v)
    (hr : Function.Periodic r T) (τ₀ : ℝ) :
    let r' := fun τ ↦ planarReflectPos (r (-τ))
    let v' := fun τ ↦ planarReflectVel (v (-τ))
    IsHr4bpSolution μ m r' v' ∧ Function.Periodic r' T ∧ Function.Periodic v' T ∧
      (r' (-τ₀), v' (-τ₀)) = (planarReflectPos (r τ₀), planarReflectVel (v τ₀)) := by
  have hv : Function.Periodic v T := hsol.periodic_vel hr
  have hsol' : IsHr4bpSolution μ m (fun τ ↦ planarReflectPos (r (-τ)))
      (fun τ ↦ planarReflectVel (v (-τ))) := by simpa using hsol.planarReflect_int_mul_pi_sub 0
  refine ⟨hsol', fun τ ↦ ?_, fun τ ↦ ?_, by simp⟩
  · dsimp; rw [show -(τ + T) = -τ - T by ring, hr.sub_eq]
  · dsimp; rw [show -(τ + T) = -τ - T by ring, hv.sub_eq]

/-- Planar periodic-orbit reflection specialization for period $k\pi$: if a planar initial state
`r τ₀ 2 = 0`, `v τ₀ 2 = 0` generates a $k\pi$-periodic HR4BP orbit, then the reflected orbit has
the same period $k\pi$ and state `(!₂[r τ₀ 0, -r τ₀ 1, 0], !₂[-v τ₀ 0, v τ₀ 1, 0])` at `-τ₀`. -/
theorem IsHr4bpSolution.periodic_planarReflect_neg_planar {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) (k : ℤ)
    (hr : Function.Periodic r ((k : ℝ) * Real.pi)) (τ₀ : ℝ)
    (hz_pos : r τ₀ 2 = 0) (hz_vel : v τ₀ 2 = 0) :
    let r' := fun τ ↦ planarReflectPos (r (-τ))
    let v' := fun τ ↦ planarReflectVel (v (-τ))
    IsHr4bpSolution μ m r' v' ∧
      Function.Periodic r' ((k : ℝ) * Real.pi) ∧
      Function.Periodic v' ((k : ℝ) * Real.pi) ∧
      (r' (-τ₀), v' (-τ₀)) = (!₂[r τ₀ 0, -r τ₀ 1, 0], !₂[-v τ₀ 0, v τ₀ 1, 0]) := by
  obtain ⟨hsol', hr', hv', hinit⟩ := hsol.periodic_planarReflect_neg hr τ₀
  refine ⟨hsol', hr', hv', hinit.trans ?_⟩
  ext i <;> fin_cases i <;> simp [hz_pos, hz_vel]

private lemma hr4bpPrimaryVec1_zReflect (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec1 μ m τ (zReflectVec r) = zReflectVec (hr4bpPrimaryVec1 μ m τ r) := by
  ext i; fin_cases i <;> simp
private lemma hr4bpPrimaryVec2_zReflect (μ m τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPrimaryVec2 μ m τ (zReflectVec r) = zReflectVec (hr4bpPrimaryVec2 μ m τ r) := by
  ext i; fin_cases i <;> simp

private lemma hr4bpAccel_zReflect (μ m τ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    hr4bpAccel μ m τ (zReflectVec r, zReflectVec v) = zReflectVec (hr4bpAccel μ m τ (r, v)) := by
  have h1 := hr4bpPrimaryVec1_zReflect μ m τ r
  have h2 := hr4bpPrimaryVec2_zReflect μ m τ r
  ext i; fin_cases i
  · simp only [Fin.zero_eta, hr4bpAccel_apply_zero, hr4bpGradPotential_apply_zero,
      zReflectVec_apply_zero, zReflectVec_apply_one, h1, h2, norm_zReflectVec]
  · simp only [Fin.mk_one, hr4bpAccel_apply_one, hr4bpGradPotential_apply_one,
      zReflectVec_apply_zero, zReflectVec_apply_one, h1, h2, norm_zReflectVec]
  · simp only [Fin.reduceFinMk, hr4bpAccel_apply_two, hr4bpGradPotential_apply_two,
      zReflectVec_apply_two, h1, h2, norm_zReflectVec]; ring

/-- Out-of-plane northern/southern reflection symmetry: reflecting both position and velocity across
the $xy$-plane via `zReflectVec` maps any HR4BP solution to an HR4BP solution. -/
theorem IsHr4bpSolution.zReflect {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) :
    IsHr4bpSolution μ m (fun τ ↦ zReflectVec (r τ)) (fun τ ↦ zReflectVec (v τ)) := by
  rw [isHr4bpSolution_def]
  intro τ
  have h1 : hr4bpPrimaryVec1 μ m τ (zReflectVec (r τ)) ≠ 0 := by
    rw [hr4bpPrimaryVec1_zReflect, ne_eq, zReflectVec_eq_zero_iff]; exact hsol.primaryVec1_ne_zero τ
  have h2 : hr4bpPrimaryVec2 μ m τ (zReflectVec (r τ)) ≠ 0 := by
    rw [hr4bpPrimaryVec2_zReflect, ne_eq, zReflectVec_eq_zero_iff]; exact hsol.primaryVec2_ne_zero τ
  refine ⟨h1, h2, hasDerivAt_zReflectVec (hsol.hasDerivAt_pos τ), ?_⟩
  rw [hr4bpAccel_zReflect]; exact hasDerivAt_zReflectVec (hsol.hasDerivAt_vel τ)

/-- Northern/southern reflection preserves `T`-periodicity of HR4BP periodic orbits. -/
theorem IsHr4bpSolution.periodic_zReflect {μ m T : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (hr : Function.Periodic r T) :
    IsHr4bpSolution μ m (fun τ ↦ zReflectVec (r τ)) (fun τ ↦ zReflectVec (v τ)) ∧
      Function.Periodic (fun τ ↦ zReflectVec (r τ)) T ∧
      Function.Periodic (fun τ ↦ zReflectVec (v τ)) T :=
  ⟨hsol.zReflect, fun τ ↦ congr_arg zReflectVec (hr τ),
    fun τ ↦ congr_arg zReflectVec (hsol.periodic_vel hr τ)⟩

end Papers.arxiv_2402_19181

end

end
