module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo and Paolo Salani,
   "Positive solutions of a critical equation in sub-Finsler geometry", arXiv:2401.09319 (v1),
   https://arxiv.org/abs/2401.09319v1, DOI: https://doi.org/10.1090/proc/17072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Laplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sub-Finsler Baouendi--Grushin Operators, Anisotropic Gauges, and Yamabe Profiles

Defines the anisotropic dilations, homogeneous dimension, anisotropic Minkowski gauges,
partial Finsler Laplacians, sub-Finsler Baouendi--Grushin operators $\mathscr{L}_{\Phi,\Psi,\alpha}$
and $\mathscr{L}_{\Phi,\Psi}$, anisotropic gradient energy density, auxiliary kernel $K$, and
two-parameter Yamabe solution family on $\mathbb{R}^m \times \mathbb{R}^k$, together with their
basic scaling, translation, Euclidean specialization, and Appendix Minkowski-norm properties.

## Main declarations

- **Dilations & gauges**: `anisotropicDilation`, `homogeneousDim`, `anisotropicGauge`,
  `anisotropicDualGauge`, `anisotropicGauge_anisotropicDilation`,
  `anisotropicDualGauge_anisotropicDilation`, `anisotropicDualGauge_eq_anisotropicGauge_dualNorm`,
  `anisotropicDualGauge_rpow_eq_sSup`.
- **Sub-Finsler operators**: `partialFinslerLaplacianZ`, `partialFinslerLaplacianSigma`,
  `baouendiGrushinFinslerAlpha`, `baouendiGrushinFinsler`, `baouendiGrushinFinslerAlpha_one`,
  `baouendiGrushinGradSq`, `baouendiGrushinFinsler_const_mul_nonneg`,
  `baouendiGrushinFinsler_comp_add_sigma`, `baouendiGrushinFinsler_norm_eq_euclidean`.
- **Yamabe kernel & solution profiles**: `yamabeKernel`, `yamabeKernel_pos`,
  `yamabeSolution`, `yamabeSolution_pos`, `yamabeSolution_eq_const_mul_yamabeKernel_rpow`,
  `yamabeSolutionUnscaled`, `yamabeSolution_eq_rpow_mul_yamabeSolutionUnscaled`.
- **Appendix Minkowski-norm bridges**: `minkowskiNorm_equiv_bounds`,
  `minkowski_cauchy_schwarz`, `minkowski_gradient_dualNorm_unit`,
  `minkowski_dualNorm_gradient_unit`, `minkowski_euler_gradient`,
  `bellettini_paolini_inversion_one`, `bellettini_paolini_inversion_two`,
  `minkowski_euler_sq_gradient`, `minkowski_ellipticity_bounds`, `ferone_kawohl_radial`.

## Source correspondence (`main.tex`, `arXiv:2401.09319v1`)

- `\label{dil}`, `\label{Q}`: `anisotropicDilation`, `homogeneousDim`.
- `\label{theta}`, `\label{R:ag}`: `anisotropicGauge`, `anisotropicDualGauge`,
  `anisotropicGauge_anisotropicDilation`, `anisotropicDualGauge_anisotropicDilation`,
  `anisotropicDualGauge_eq_anisotropicGauge_dualNorm`, `anisotropicDualGauge_rpow_eq_sSup`.
- `\label{Fel2}`, `\label{bg}`: `partialFinslerLaplacianZ`,
  `partialFinslerLaplacianSigma`, `baouendiGrushinFinsler`,
  `baouendiGrushinFinsler_norm_eq_euclidean`.
- `\label{rho}`, `\label{yam}`: `yamabeKernel`, `yamabeSolution`, `yamabeSolutionUnscaled`.
- `\label{S:app}`, `\label{P:fin}`: Appendix Minkowski-norm bridges.

## Formalization Notes

- In `\eqref{yam}` (line 434), the numerator is written as `(m + 2(k - 1)) ε²` rather than
  `m (m + 2(k - 1)) ε²`; `yamabeSolution` formalizes the corrected normalization while
  `yamabeSolutionUnscaled` records the unscaled formula for comparison.
- In Section `\ref{S:app}` (lines 732 and 736), Euler's identity for `M²` and the resulting
  ellipticity bounds carry a factor of `2` (`⟪∇(M²)(ξ), ξ⟫ = 2 M(ξ)²`).
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2401_09319

/-! ### 1. Anisotropic Dilations, Homogeneous Dimension, and Gauges -/

section DilationsAndGauges

variable {m k : ℕ}

/-- Anisotropic Carnot-type dilations `δ_t(z, σ) = (t z, t^{α + 1} σ)` on `ℝ^m × ℝ^k`. -/
noncomputable def anisotropicDilation (α t : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
  (t • p.1, (t ^ (α + 1)) • p.2)

/-- Definitional formula for `anisotropicDilation`. -/
theorem anisotropicDilation_def (α t : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDilation α t p = (t • p.1, (t ^ (α + 1)) • p.2) := rfl

/-- Pointwise evaluation of `anisotropicDilation`. -/
@[simp, grind =]
theorem anisotropicDilation_apply (α t : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    anisotropicDilation α t (z, σ) = (t • z, (t ^ (α + 1)) • σ) := rfl

/-- Identity dilation `δ_1(z, σ) = (z, σ)`. -/
@[simp]
theorem anisotropicDilation_one (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDilation α 1 p = p := by
  ext <;> simp [anisotropicDilation]

/-- Composition law `δ_s(δ_t(z, σ)) = δ_{s t}(z, σ)` for positive scaling factors. -/
theorem anisotropicDilation_mul (α : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDilation α s (anisotropicDilation α t p) = anisotropicDilation α (s * t) p := by
  ext <;> simp [anisotropicDilation, mul_smul, Real.mul_rpow hs.le ht.le]

/-- Homogeneous dimension `Q_α = m + (α + 1) k` associated with `anisotropicDilation`. -/
def homogeneousDim (m k : ℕ) (α : ℝ) : ℝ :=
  (m : ℝ) + (α + 1) * (k : ℝ)

/-- Definitional formula for `homogeneousDim`. -/
theorem homogeneousDim_def (m k : ℕ) (α : ℝ) :
    homogeneousDim m k α = (m : ℝ) + (α + 1) * (k : ℝ) := rfl

/-- Pointwise evaluation of `homogeneousDim`. -/
@[simp, grind =]
theorem homogeneousDim_apply (m k : ℕ) (α : ℝ) :
    homogeneousDim m k α = (m : ℝ) + (α + 1) * (k : ℝ) := rfl

/-- For `α = 1`, the homogeneous dimension reduces to `m + 2 k`. -/
theorem homogeneousDim_one (m k : ℕ) :
    homogeneousDim m k 1 = (m : ℝ) + 2 * (k : ℝ) := by
  rw [homogeneousDim_apply]; ring

/-- When `m ≥ 1`, `k ≥ 1`, and `α > 0`, `homogeneousDim m k α > 2`. -/
theorem two_lt_homogeneousDim (hm : 1 ≤ m) (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    2 < homogeneousDim m k α := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [homogeneousDim_apply]
  nlinarith

/-- Anisotropic Minkowski gauge `Θ(z, σ) = (Φ(z)^{2(α + 1)} + 4(α + 1)² Ψ(σ)²)^{1 / (2(α + 1))}`
on `ℝ^m × ℝ^k`. -/
noncomputable def anisotropicGauge
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  (Φ p.1 ^ (2 * (α + 1)) + 4 * (α + 1) ^ 2 * Ψ p.2 ^ 2) ^ (1 / (2 * (α + 1)))

/-- Definitional formula for `anisotropicGauge`. -/
theorem anisotropicGauge_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicGauge Φ Ψ α p =
      (Φ p.1 ^ (2 * (α + 1)) + 4 * (α + 1) ^ 2 * Ψ p.2 ^ 2) ^ (1 / (2 * (α + 1))) := rfl

/-- Dual anisotropic Minkowski gauge
`Θ⁰(z, σ) = (Φ⁰(z)^{2(α + 1)} + 4(α + 1)² Ψ⁰(σ)²)^{1 / (2(α + 1))}` on `ℝ^m × ℝ^k`. -/
noncomputable def anisotropicDualGauge
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  (FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
    4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2) ^ (1 / (2 * (α + 1)))

/-- Definitional formula for `anisotropicDualGauge`. -/
theorem anisotropicDualGauge_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDualGauge Φ Ψ α p =
      (FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
        4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2) ^ (1 / (2 * (α + 1))) := rfl

/-- Primal-dual structural symmetry: `Θ⁰(Φ, Ψ) = Θ(Φ⁰, Ψ⁰)`. -/
theorem anisotropicDualGauge_eq_anisotropicGauge_dualNorm
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDualGauge Φ Ψ α p =
      anisotropicGauge (FinslerGeometry.dualNorm Φ) (FinslerGeometry.dualNorm Ψ) α p := rfl

/-- Nonnegativity of `anisotropicGauge` for nonnegative norms. -/
theorem anisotropicGauge_nonneg
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : ∀ z, 0 ≤ Φ z) (hΨ : ∀ σ, 0 ≤ Ψ σ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    0 ≤ anisotropicGauge Φ Ψ α p := by
  rw [anisotropicGauge_def]
  exact Real.rpow_nonneg (by positivity [hΦ p.1, hΨ p.2]) _

/-- Nonnegativity of `anisotropicDualGauge` for $C^2$ strictly convex Minkowski norms. -/
theorem anisotropicDualGauge_nonneg
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (α : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    0 ≤ anisotropicDualGauge Φ Ψ α p :=
  anisotropicGauge_nonneg hΦ.dualNorm_nonneg hΨ.dualNorm_nonneg α p

/-- Dilation homogeneity `Θ(δ_t(z, σ)) = t Θ(z, σ)` for `t > 0` and `α + 1 > 0`. -/
theorem anisotropicGauge_anisotropicDilation
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    {α t : ℝ} (hα : 0 < α + 1) (ht : 0 < t)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicGauge Φ Ψ α (anisotropicDilation α t p) = t * anisotropicGauge Φ Ψ α p := by
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  rw [anisotropicGauge_def, anisotropicGauge_def, anisotropicDilation_apply,
    hΦ.smul_pos ht, hΨ.smul_pos (Real.rpow_pos_of_pos ht _),
    Real.mul_rpow ht.le (hΦ.nonneg p.1), mul_pow,
    ← Real.rpow_natCast (t ^ (α + 1)) 2, ← Real.rpow_mul ht.le]
  have hexp : (α + 1) * (2 : ℕ) = 2 * (α + 1) := by push_cast; ring
  rw [hexp]
  have hfac : t ^ (2 * (α + 1)) * Φ p.1 ^ (2 * (α + 1)) +
      4 * (α + 1) ^ 2 * (t ^ (2 * (α + 1)) * Ψ p.2 ^ 2) =
      t ^ (2 * (α + 1)) * (Φ p.1 ^ (2 * (α + 1)) + 4 * (α + 1) ^ 2 * Ψ p.2 ^ 2) := by ring
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg ht.le _)
    (by positivity [hΦ.nonneg p.1, hΨ.nonneg p.2]), ← Real.rpow_mul ht.le,
    mul_one_div_cancel h2α, Real.rpow_one]

/-- Dilation homogeneity `Θ⁰(δ_t(z, σ)) = t Θ⁰(z, σ)` for `t > 0` and `α + 1 > 0`. -/
theorem anisotropicDualGauge_anisotropicDilation
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    {α t : ℝ} (hα : 0 < α + 1) (ht : 0 < t)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDualGauge Φ Ψ α (anisotropicDilation α t p) =
      t * anisotropicDualGauge Φ Ψ α p := by
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  rw [anisotropicDualGauge_def, anisotropicDualGauge_def, anisotropicDilation_apply,
    hΦ.dualNorm_pos_smul ht, hΨ.dualNorm_pos_smul (Real.rpow_pos_of_pos ht _),
    Real.mul_rpow ht.le (hΦ.dualNorm_nonneg p.1), mul_pow,
    ← Real.rpow_natCast (t ^ (α + 1)) 2, ← Real.rpow_mul ht.le]
  have hexp : (α + 1) * (2 : ℕ) = 2 * (α + 1) := by push_cast; ring
  rw [hexp]
  have hfac : t ^ (2 * (α + 1)) * FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
      4 * (α + 1) ^ 2 * (t ^ (2 * (α + 1)) * FinslerGeometry.dualNorm Ψ p.2 ^ 2) =
      t ^ (2 * (α + 1)) * (FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
        4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2) := by ring
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg ht.le _)
    (by positivity [hΦ.dualNorm_nonneg p.1, hΨ.dualNorm_nonneg p.2]), ← Real.rpow_mul ht.le,
    mul_one_div_cancel h2α, Real.rpow_one]

private lemma exists_unit_minkowski {n : ℕ} (hn : 1 ≤ n)
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : FinslerGeometry.IsC2MinkowskiNorm M) :
    ∃ x : EuclideanSpace ℝ (Fin n), M x = 1 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : e ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
    simp [e, EuclideanSpace.single] at h
  have hpos := hM.pos_of_ne_zero he
  exact ⟨(M e)⁻¹ • e, by rw [hM.smul_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩

/-- Anisotropic Legendre representation of `Θ⁰`: for `m ≥ 1`, `α + 1 > 0`, and reversible
$C^2$ strictly convex Minkowski norms `Φ, Ψ`,
`Θ⁰(z, σ)^{α + 1} = sup_{Θ(ξ, τ) = 1} (|⟪z, ξ⟫|^{α + 1} + 4(α + 1)² ⟪σ, τ⟫)`. -/
theorem anisotropicDualGauge_rpow_eq_sSup (hm : 1 ≤ m)
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {α : ℝ} (hα : 0 < α + 1)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    anisotropicDualGauge Φ Ψ α p ^ (α + 1) =
      sSup ((fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
        |⟪p.1, q.1⟫| ^ (α + 1) + 4 * (α + 1) ^ 2 * ⟪p.2, q.2⟫) ''
          {q | anisotropicGauge Φ Ψ α q = 1}) := by
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  have hbase_nn : 0 ≤ FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
      4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2 := by
    positivity [hΦ.dualNorm_nonneg p.1, hΨ.dualNorm_nonneg p.2]
  have hθ0_pow : anisotropicDualGauge Φ Ψ α p ^ (α + 1) =
      Real.sqrt (FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
        4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2) := by
    rw [anisotropicDualGauge_def, ← Real.rpow_mul hbase_nn,
      show 1 / (2 * (α + 1)) * (α + 1) = 1 / 2 by field_simp, Real.sqrt_eq_rpow]
  set X : ℝ := FinslerGeometry.dualNorm Φ p.1 ^ (α + 1)
  set Y : ℝ := 2 * (α + 1) * FinslerGeometry.dualNorm Ψ p.2
  have hX_nn : 0 ≤ X := Real.rpow_nonneg (hΦ.dualNorm_nonneg p.1) _
  have hY_nn : 0 ≤ Y := by positivity [hΨ.dualNorm_nonneg p.2]
  have hXY_sq : X ^ 2 + Y ^ 2 =
      FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) +
        4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2 := by
    have h1 : X ^ 2 = FinslerGeometry.dualNorm Φ p.1 ^ (2 * (α + 1)) := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_mul (hΦ.dualNorm_nonneg p.1)]
      congr 1; push_cast; ring
    have h2 : Y ^ 2 = 4 * (α + 1) ^ 2 * FinslerGeometry.dualNorm Ψ p.2 ^ 2 := by
      dsimp only [Y]; ring
    rw [h1, h2]
  set R : ℝ := Real.sqrt (X ^ 2 + Y ^ 2)
  have hR_eq : anisotropicDualGauge Φ Ψ α p ^ (α + 1) = R := by rw [hθ0_pow, ← hXY_sq]
  rw [hR_eq]
  obtain ⟨ξ₀, hξ₀⟩ := exists_unit_minkowski hm hΦ
  have hne : ((fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
      |⟪p.1, q.1⟫| ^ (α + 1) + 4 * (α + 1) ^ 2 * ⟪p.2, q.2⟫) ''
        {q | anisotropicGauge Φ Ψ α q = 1}).Nonempty := by
    refine ⟨_, ⟨(ξ₀, 0), ?_, rfl⟩⟩
    change anisotropicGauge Φ Ψ α (ξ₀, 0) = 1
    rw [anisotropicGauge_def, hξ₀, hΨ.map_zero]
    simp
  have hbd : ∀ r ∈ (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) ↦
      |⟪p.1, q.1⟫| ^ (α + 1) + 4 * (α + 1) ^ 2 * ⟪p.2, q.2⟫) ''
        {q | anisotropicGauge Φ Ψ α q = 1}, r ≤ R := by
    rintro _ ⟨⟨ξ, τ⟩, hunit, rfl⟩
    change anisotropicGauge Φ Ψ α (ξ, τ) = 1 at hunit
    have hq_nn : 0 ≤ Φ ξ ^ (2 * (α + 1)) + 4 * (α + 1) ^ 2 * Ψ τ ^ 2 := by
      positivity [hΦ.nonneg ξ, hΨ.nonneg τ]
    have hab_sum : (Φ ξ ^ (α + 1)) ^ 2 + (2 * (α + 1) * Ψ τ) ^ 2 = 1 := by
      have hpow := congrArg (fun t : ℝ ↦ t ^ (2 * (α + 1))) hunit
      rw [anisotropicGauge_def, ← Real.rpow_mul hq_nn, one_div_mul_cancel h2α,
        Real.rpow_one, Real.one_rpow] at hpow
      have h1 : (Φ ξ ^ (α + 1)) ^ 2 = Φ ξ ^ (2 * (α + 1)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hΦ.nonneg ξ)]
        congr 1; push_cast; ring
      have h2 : (2 * (α + 1) * Ψ τ) ^ 2 = 4 * (α + 1) ^ 2 * Ψ τ ^ 2 := by ring
      linarith
    have hcs1 : |⟪p.1, ξ⟫| ^ (α + 1) ≤ X * (Φ ξ ^ (α + 1)) := by
      have h1 : |⟪p.1, ξ⟫| ≤ FinslerGeometry.dualNorm Φ p.1 * Φ ξ := by
        rw [real_inner_comm, mul_comm]
        exact hΦ.abs_inner_le_mul_dualNorm hΦ_rev ξ p.1
      calc |⟪p.1, ξ⟫| ^ (α + 1)
          ≤ (FinslerGeometry.dualNorm Φ p.1 * Φ ξ) ^ (α + 1) :=
            Real.rpow_le_rpow (abs_nonneg _) h1 hα.le
        _ = X * (Φ ξ ^ (α + 1)) :=
            Real.mul_rpow (hΦ.dualNorm_nonneg p.1) (hΦ.nonneg ξ)
    have hcs2 : 4 * (α + 1) ^ 2 * ⟪p.2, τ⟫ ≤ Y * (2 * (α + 1) * Ψ τ) := by
      have h2_abs : |⟪p.2, τ⟫| ≤ FinslerGeometry.dualNorm Ψ p.2 * Ψ τ := by
        rw [real_inner_comm, mul_comm]
        exact hΨ.abs_inner_le_mul_dualNorm hΨ_rev τ p.2
      have h2 : ⟪p.2, τ⟫ ≤ FinslerGeometry.dualNorm Ψ p.2 * Ψ τ :=
        (le_abs_self _).trans h2_abs
      have h4 : 0 ≤ 4 * (α + 1) ^ 2 := by positivity
      calc 4 * (α + 1) ^ 2 * ⟪p.2, τ⟫
          ≤ 4 * (α + 1) ^ 2 * (FinslerGeometry.dualNorm Ψ p.2 * Ψ τ) :=
            mul_le_mul_of_nonneg_left h2 h4
        _ = Y * (2 * (α + 1) * Ψ τ) := by dsimp only [Y]; ring
    set a := Φ ξ ^ (α + 1)
    set b := 2 * (α + 1) * Ψ τ
    have ha : 0 ≤ a := Real.rpow_nonneg (hΦ.nonneg ξ) _
    have hb : 0 ≤ b := by positivity [hΨ.nonneg τ]
    have hsq_le : (a * X + b * Y) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hdiff : (a ^ 2 + b ^ 2) * (X ^ 2 + Y ^ 2) - (a * X + b * Y) ^ 2 =
          (a * Y - b * X) ^ 2 := by ring
      have hnn : 0 ≤ (a * Y - b * X) ^ 2 := sq_nonneg _
      rw [hab_sum, one_mul] at hdiff
      linarith
    have hlin : a * X + b * Y ≤ R := by
      nlinarith [Real.sqrt_nonneg (X ^ 2 + Y ^ 2), add_nonneg (mul_nonneg ha hX_nn)
        (mul_nonneg hb hY_nn)]
    linarith [hcs1, hcs2, show X * a + Y * b = a * X + b * Y by ring]
  refine le_antisymm ?_ (csSup_le hne hbd)
  by_cases hR0 : R = 0
  · rw [hR0]
    have hX0 : X = 0 := by
      have hsq : X ^ 2 + Y ^ 2 = 0 := by
        have := congrArg (· ^ 2) hR0
        rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
      nlinarith [sq_nonneg X, sq_nonneg Y]
    have hY0 : Y = 0 := by
      have hsq : X ^ 2 + Y ^ 2 = 0 := by
        have := congrArg (· ^ 2) hR0
        rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
      nlinarith [sq_nonneg X, sq_nonneg Y]
    have hp1 : p.1 = 0 := by
      by_contra hne1
      have hpos := Real.rpow_pos_of_pos (hΦ.dualNorm_pos_of_ne_zero hne1) (α + 1)
      exact hpos.ne' hX0
    have hp2 : p.2 = 0 := by
      by_contra hne2
      have hpos : 0 < Y := mul_pos (by linarith) (hΨ.dualNorm_pos_of_ne_zero hne2)
      exact hpos.ne' hY0
    refine le_csSup ⟨R, hbd⟩ ⟨(ξ₀, 0), ?_, ?_⟩
    · change anisotropicGauge Φ Ψ α (ξ₀, 0) = 1
      rw [anisotropicGauge_def, hξ₀, hΨ.map_zero]; simp
    · simp [hp1, hp2, Real.zero_rpow hα.ne']
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hXY_ne : X ^ 2 + Y ^ 2 ≠ 0 := by
      intro h0
      have hR_zero : R = 0 := by dsimp only [R]; rw [h0, Real.sqrt_zero]
      exact hR0 hR_zero
    let a : ℝ := X / R
    let b : ℝ := Y / R
    have ha : 0 ≤ a := div_nonneg hX_nn hR_pos.le
    have hb : 0 ≤ b := div_nonneg hY_nn hR_pos.le
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self hXY_ne]
    let ξ : EuclideanSpace ℝ (Fin m) :=
      if h : p.1 = 0 then 0 else (a ^ (1 / (α + 1)) * (FinslerGeometry.dualNorm Φ p.1)⁻¹) •
        FinslerGeometry.legendreInv Φ p.1
    let τ : EuclideanSpace ℝ (Fin k) :=
      if h : p.2 = 0 then 0 else (b / (2 * (α + 1)) * (FinslerGeometry.dualNorm Ψ p.2)⁻¹) •
        FinslerGeometry.legendreInv Ψ p.2
    have hΦξ : Φ ξ ^ (α + 1) = a := by
      by_cases hp1 : p.1 = 0
      · have hX0 : X = 0 := by simp [X, hp1, Real.zero_rpow hα.ne']
        simp [ξ, hp1, a, hX0, hΦ.map_zero, Real.zero_rpow hα.ne']
      · have hdn := hΦ.dualNorm_pos_of_ne_zero hp1
        have hsc : 0 ≤ a ^ (1 / (α + 1)) * (FinslerGeometry.dualNorm Φ p.1)⁻¹ :=
          mul_nonneg (Real.rpow_nonneg ha _) (inv_nonneg.mpr hdn.le)
        simp only [ξ, hp1, ↓reduceDIte]
        rw [hΦ.smul_nonneg hsc, hΦ.apply_legendreInv_eq_dualNorm, mul_assoc,
          inv_mul_cancel₀ hdn.ne', mul_one, ← Real.rpow_mul ha,
          one_div_mul_cancel hα.ne', Real.rpow_one]
    have hΨτ : 2 * (α + 1) * Ψ τ = b := by
      by_cases hp2 : p.2 = 0
      · have hY0 : Y = 0 := by simp [Y, hp2]
        simp [τ, hp2, b, hY0, hΨ.map_zero]
      · have hdn := hΨ.dualNorm_pos_of_ne_zero hp2
        have hsc : 0 ≤ b / (2 * (α + 1)) * (FinslerGeometry.dualNorm Ψ p.2)⁻¹ :=
          mul_nonneg (div_nonneg hb (by linarith)) (inv_nonneg.mpr hdn.le)
        simp only [τ, hp2, ↓reduceDIte]
        rw [hΨ.smul_nonneg hsc, hΨ.apply_legendreInv_eq_dualNorm]
        field_simp [hα.ne', hdn.ne']
    have hunit : anisotropicGauge Φ Ψ α (ξ, τ) = 1 := by
      rw [anisotropicGauge_def]
      have h1 : Φ ξ ^ (2 * (α + 1)) = a ^ 2 := by
        rw [← hΦξ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hΦ.nonneg ξ)]
        congr 1; push_cast; ring
      have h2 : 4 * (α + 1) ^ 2 * Ψ τ ^ 2 = b ^ 2 := by
        rw [← hΨτ]; ring
      dsimp only
      rw [h1, h2, hab, Real.one_rpow]
    have hval1 : |⟪p.1, ξ⟫| ^ (α + 1) = a * X := by
      by_cases hp1 : p.1 = 0
      · have hX0 : X = 0 := by simp [X, hp1, Real.zero_rpow hα.ne']
        simp [hp1, a, hX0, Real.zero_rpow hα.ne']
      · have hdn := hΦ.dualNorm_pos_of_ne_zero hp1
        have hsc : 0 ≤ a ^ (1 / (α + 1)) * (FinslerGeometry.dualNorm Φ p.1)⁻¹ :=
          mul_nonneg (Real.rpow_nonneg ha _) (inv_nonneg.mpr hdn.le)
        simp only [ξ, hp1, ↓reduceDIte]
        rw [real_inner_smul_right, hΦ.inner_legendreInv_self,
          abs_of_nonneg (mul_nonneg hsc (sq_nonneg _)),
          show a ^ (1 / (α + 1)) * (FinslerGeometry.dualNorm Φ p.1)⁻¹ *
            FinslerGeometry.dualNorm Φ p.1 ^ 2 =
            a ^ (1 / (α + 1)) * FinslerGeometry.dualNorm Φ p.1 by field_simp [hdn.ne'],
          Real.mul_rpow (Real.rpow_nonneg ha _) (hΦ.dualNorm_nonneg p.1),
          ← Real.rpow_mul ha, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hval2 : 4 * (α + 1) ^ 2 * ⟪p.2, τ⟫ = b * Y := by
      by_cases hp2 : p.2 = 0
      · have hY0 : Y = 0 := by simp [Y, hp2]
        simp [hp2, b, hY0]
      · have hdn := hΨ.dualNorm_pos_of_ne_zero hp2
        simp only [τ, hp2, ↓reduceDIte]
        rw [real_inner_smul_right, hΨ.inner_legendreInv_self]
        dsimp only [Y]; field_simp [hα.ne', hdn.ne']; ring
    refine le_csSup ⟨R, hbd⟩ ⟨(ξ, τ), hunit, ?_⟩
    dsimp only
    rw [hval1, hval2]
    dsimp only [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq,
      ← Real.sq_sqrt (by positivity : 0 ≤ X ^ 2 + Y ^ 2), sq, mul_div_cancel_right₀ _ hR_pos.ne']

end DilationsAndGauges

/-! ### 2. Partial Finsler Laplacians and Sub-Finsler Baouendi--Grushin Operators -/

section SubFinslerOperators

variable {m k : ℕ}

/-- Partial Finsler Laplacian `Δ_Φ(u)(z, σ) = div_z(Φ(∇_z u) ∇Φ(∇_z u))` in the `z`-layer. -/
noncomputable def partialFinslerLaplacianZ
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  FinslerGeometry.finslerLaplacian Φ (fun z' ↦ u (z', σ)) z

/-- Definitional formula for `partialFinslerLaplacianZ`. -/
theorem partialFinslerLaplacianZ_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    partialFinslerLaplacianZ Φ u z σ =
      FinslerGeometry.finslerLaplacian Φ (fun z' ↦ u (z', σ)) z := rfl

/-- Pointwise evaluation of `partialFinslerLaplacianZ`. -/
@[grind =]
theorem partialFinslerLaplacianZ_apply
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    partialFinslerLaplacianZ Φ u z σ =
      FinslerGeometry.finslerLaplacian Φ (fun z' ↦ u (z', σ)) z := rfl

/-- Partial Finsler Laplacian `Δ_Ψ(u)(z, σ) = div_σ(Ψ(∇_σ u) ∇Ψ(∇_σ u))` in the `σ`-layer. -/
noncomputable def partialFinslerLaplacianSigma
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  FinslerGeometry.finslerLaplacian Ψ (fun σ' ↦ u (z, σ')) σ

/-- Definitional formula for `partialFinslerLaplacianSigma`. -/
theorem partialFinslerLaplacianSigma_def
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    partialFinslerLaplacianSigma Ψ u z σ =
      FinslerGeometry.finslerLaplacian Ψ (fun σ' ↦ u (z, σ')) σ := rfl

/-- Pointwise evaluation of `partialFinslerLaplacianSigma`. -/
@[grind =]
theorem partialFinslerLaplacianSigma_apply
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    partialFinslerLaplacianSigma Ψ u z σ =
      FinslerGeometry.finslerLaplacian Ψ (fun σ' ↦ u (z, σ')) σ := rfl

/-- The `α`-generalized sub-Finsler Baouendi--Grushin operator
`mathscr{L}_{Φ, Ψ, α}(u)(z, σ) = Δ_Φ(u)(z, σ) + (Φ⁰(z)^{2α} / 4) Δ_Ψ(u)(z, σ)`. -/
noncomputable def baouendiGrushinFinslerAlpha
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  partialFinslerLaplacianZ Φ u p.1 p.2 +
    (FinslerGeometry.dualNorm Φ p.1 ^ (2 * α) / 4) * partialFinslerLaplacianSigma Ψ u p.1 p.2

/-- Definitional formula for `baouendiGrushinFinslerAlpha`. -/
theorem baouendiGrushinFinslerAlpha_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinslerAlpha Φ Ψ α u p =
      partialFinslerLaplacianZ Φ u p.1 p.2 +
        (FinslerGeometry.dualNorm Φ p.1 ^ (2 * α) / 4) *
          partialFinslerLaplacianSigma Ψ u p.1 p.2 := rfl

/-- Pointwise evaluation of `baouendiGrushinFinslerAlpha`. -/
@[grind =]
theorem baouendiGrushinFinslerAlpha_apply
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinslerAlpha Φ Ψ α u (z, σ) =
      partialFinslerLaplacianZ Φ u z σ +
        (FinslerGeometry.dualNorm Φ z ^ (2 * α) / 4) *
          partialFinslerLaplacianSigma Ψ u z σ := rfl

/-- The sub-Finsler Baouendi--Grushin operator (`α = 1`)
`mathscr{L}_{Φ, Ψ}(u)(z, σ) = Δ_Φ(u)(z, σ) + (Φ⁰(z)² / 4) Δ_Ψ(u)(z, σ)`. -/
noncomputable def baouendiGrushinFinsler
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  partialFinslerLaplacianZ Φ u p.1 p.2 +
    (FinslerGeometry.dualNorm Φ p.1 ^ 2 / 4) * partialFinslerLaplacianSigma Ψ u p.1 p.2

/-- Definitional formula for `baouendiGrushinFinsler`. -/
theorem baouendiGrushinFinsler_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ u p =
      partialFinslerLaplacianZ Φ u p.1 p.2 +
        (FinslerGeometry.dualNorm Φ p.1 ^ 2 / 4) *
          partialFinslerLaplacianSigma Ψ u p.1 p.2 := rfl

/-- Pointwise evaluation of `baouendiGrushinFinsler`. -/
@[grind =]
theorem baouendiGrushinFinsler_apply
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ u (z, σ) =
      partialFinslerLaplacianZ Φ u z σ +
        (FinslerGeometry.dualNorm Φ z ^ 2 / 4) *
          partialFinslerLaplacianSigma Ψ u z σ := rfl

/-- For `α = 1`, `baouendiGrushinFinslerAlpha` agrees with `baouendiGrushinFinsler`. -/
@[simp]
theorem baouendiGrushinFinslerAlpha_one
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinslerAlpha Φ Ψ 1 u p = baouendiGrushinFinsler Φ Ψ u p := by
  rw [baouendiGrushinFinslerAlpha_def, baouendiGrushinFinsler_def]
  norm_num

/-- The anisotropic horizontal-vertical gradient energy density
`Φ(∇_z u)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ u)²`. -/
noncomputable def baouendiGrushinGradSq
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  Φ (gradient (fun z' ↦ u (z', p.2)) p.1) ^ 2 +
    (FinslerGeometry.dualNorm Φ p.1 ^ (2 * α) / 4) *
      Ψ (gradient (fun σ' ↦ u (p.1, σ')) p.2) ^ 2

/-- Definitional formula for `baouendiGrushinGradSq`. -/
theorem baouendiGrushinGradSq_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinGradSq Φ Ψ α u p =
      Φ (gradient (fun z' ↦ u (z', p.2)) p.1) ^ 2 +
        (FinslerGeometry.dualNorm Φ p.1 ^ (2 * α) / 4) *
          Ψ (gradient (fun σ' ↦ u (p.1, σ')) p.2) ^ 2 := rfl

/-- Pointwise evaluation of `baouendiGrushinGradSq`. -/
@[grind =]
theorem baouendiGrushinGradSq_apply
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinGradSq Φ Ψ α u (z, σ) =
      Φ (gradient (fun z' ↦ u (z', σ)) z) ^ 2 +
        (FinslerGeometry.dualNorm Φ z ^ (2 * α) / 4) *
          Ψ (gradient (fun σ' ↦ u (z, σ')) σ) ^ 2 := rfl

/-- Nonnegativity of `baouendiGrushinGradSq` when `Φ⁰(z) ≥ 0`. -/
theorem baouendiGrushinGradSq_nonneg
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    0 ≤ baouendiGrushinGradSq Φ Ψ α u p := by
  rw [baouendiGrushinGradSq_def]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (Real.rpow_nonneg (hΦ.dualNorm_nonneg p.1) _) (by norm_num))
      (sq_nonneg _))

/-- Positive `1`-homogeneity of `baouendiGrushinFinslerAlpha` under nonnegative scalar
multiplication of `u`. -/
theorem baouendiGrushinFinslerAlpha_const_mul_nonneg
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (α : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinslerAlpha Φ Ψ α (fun q ↦ c * u q) p =
      c * baouendiGrushinFinslerAlpha Φ Ψ α u p := by
  rw [baouendiGrushinFinslerAlpha_def, baouendiGrushinFinslerAlpha_def,
    partialFinslerLaplacianZ_def, partialFinslerLaplacianZ_def,
    partialFinslerLaplacianSigma_def, partialFinslerLaplacianSigma_def,
    hΦ.finslerLaplacian_const_mul_nonneg hc, hΨ.finslerLaplacian_const_mul_nonneg hc]
  ring

/-- Positive `1`-homogeneity of `baouendiGrushinFinsler` under nonnegative scalar multiplication. -/
theorem baouendiGrushinFinsler_const_mul_nonneg
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ (fun q ↦ c * u q) p =
      c * baouendiGrushinFinsler Φ Ψ u p := by
  rw [← baouendiGrushinFinslerAlpha_one, ← baouendiGrushinFinslerAlpha_one]
  exact baouendiGrushinFinslerAlpha_const_mul_nonneg hΦ hΨ 1 hc u p

/-- Translation invariance of `baouendiGrushinFinsler` along the vertical center `{0} × ℝ^k`. -/
theorem baouendiGrushinFinsler_comp_add_sigma
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ σ₀ : EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ (fun q ↦ u (q.1, q.2 + σ₀)) (z, σ) =
      baouendiGrushinFinsler Φ Ψ u (z, σ + σ₀) := by
  rw [baouendiGrushinFinsler_apply, baouendiGrushinFinsler_apply,
    partialFinslerLaplacianZ_apply, partialFinslerLaplacianZ_apply,
    partialFinslerLaplacianSigma_apply, partialFinslerLaplacianSigma_apply]
  dsimp only
  rw [FinslerGeometry.finslerLaplacian_comp_add_right Ψ (fun τ ↦ u (z, τ)) σ₀ σ]

/-- Euclidean specialization: when `Φ(z) = ‖z‖` and `Ψ(σ) = ‖σ‖`, `baouendiGrushinFinsler`
coincides with the classical linear Baouendi--Grushin operator `Δ_z u + (‖z‖² / 4) Δ_σ u`. -/
theorem baouendiGrushinFinsler_norm_eq_euclidean
    (u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖)
        (fun τ : EuclideanSpace ℝ (Fin k) ↦ ‖τ‖) u (z, σ) =
      Laplacian.laplacian (fun z' ↦ u (z', σ)) z +
        (‖z‖ ^ 2 / 4) * Laplacian.laplacian (fun σ' ↦ u (z, σ')) σ := by
  rw [baouendiGrushinFinsler_apply, partialFinslerLaplacianZ_apply,
    partialFinslerLaplacianSigma_apply, FinslerGeometry.finslerLaplacian_norm_eq_laplacian,
    FinslerGeometry.finslerLaplacian_norm_eq_laplacian, FinslerGeometry.dualNorm_norm]

end SubFinslerOperators

/-! ### 3. Yamabe Kernel and Two-Parameter Solution Profiles -/

section YamabeProfiles

variable {m k : ℕ}

/-- The auxiliary polynomial-gauge function `K(z, σ) = (ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ)²`. -/
noncomputable def yamabeKernel
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 + 16 * FinslerGeometry.dualNorm Ψ p.2 ^ 2

/-- Definitional formula for `yamabeKernel`. -/
theorem yamabeKernel_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    yamabeKernel Φ Ψ ε p =
      (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
        16 * FinslerGeometry.dualNorm Ψ p.2 ^ 2 := rfl

/-- Pointwise evaluation of `yamabeKernel`. -/
@[grind =]
theorem yamabeKernel_apply
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    yamabeKernel Φ Ψ ε (z, σ) =
      (ε ^ 2 + FinslerGeometry.dualNorm Φ z ^ 2) ^ 2 +
        16 * FinslerGeometry.dualNorm Ψ σ ^ 2 := rfl

/-- Lower bound `ε⁴ ≤ K(z, σ)` everywhere on `ℝ^m × ℝ^k`. -/
theorem pow_four_le_yamabeKernel
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    ε ^ 4 ≤ yamabeKernel Φ Ψ ε p := by
  rw [yamabeKernel_def]
  have h1 : ε ^ 4 ≤ (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 := by
    have hnn : 0 ≤ FinslerGeometry.dualNorm Φ p.1 ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ε]
  have h2 : 0 ≤ 16 * FinslerGeometry.dualNorm Ψ p.2 ^ 2 := by positivity
  linarith

/-- Strict positivity `0 < K(z, σ)` for every `ε ≠ 0`. -/
theorem yamabeKernel_pos
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    0 < yamabeKernel Φ Ψ ε p :=
  lt_of_lt_of_le (pow_pos (sq_pos_of_ne_zero hε) 2 |> fun h ↦ by
    linarith [show (ε ^ 2) ^ 2 = ε ^ 4 by ring]) (pow_four_le_yamabeKernel Φ Ψ ε p)

/-- The two-parameter family of positive entire Yamabe solutions
`((m (m + 2(k - 1)) ε²) / ((ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ + σ₀)²))^{(m + 2(k - 1)) / 4}`. -/
noncomputable def yamabeSolution
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  (((m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
    ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
      16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2)) ^
    (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4)

/-- Definitional formula for `yamabeSolution`. -/
theorem yamabeSolution_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    yamabeSolution Φ Ψ ε σ₀ p =
      (((m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
        ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
          16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2)) ^
        (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4) := rfl

/-- Pointwise evaluation of `yamabeSolution`. -/
@[grind =]
theorem yamabeSolution_apply
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (σ₀ : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    yamabeSolution Φ Ψ ε σ₀ (z, σ) =
      (((m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
        ((ε ^ 2 + FinslerGeometry.dualNorm Φ z ^ 2) ^ 2 +
          16 * FinslerGeometry.dualNorm Ψ (σ + σ₀) ^ 2)) ^
        (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4) := rfl

/-- Vertical translation relation `K_{ε, σ₀}(z, σ) = K_{ε, 0}(z, σ + σ₀)`. -/
theorem yamabeSolution_eq_zero_shift
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (σ₀ : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    yamabeSolution Φ Ψ ε σ₀ (z, σ) = yamabeSolution Φ Ψ ε 0 (z, σ + σ₀) := by
  simp [yamabeSolution_def]

/-- Strict positivity `0 < K_{ε, σ₀}(z, σ)` for `m ≥ 1`, `k ≥ 1`, and `ε > 0`. -/
theorem yamabeSolution_pos (hm : 1 ≤ m) (hk : 1 ≤ k)
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    0 < yamabeSolution Φ Ψ ε σ₀ p := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hnum : 0 < (m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2 := by
    have : 0 < (m : ℝ) + 2 * ((k : ℝ) - 1) := by linarith
    positivity
  have hden : 0 < (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
      16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2 :=
    yamabeKernel_pos Φ Ψ hε.ne' (p.1, p.2 + σ₀)
  rw [yamabeSolution_def]
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

/-- Decomposition
`K_{ε, 0}(p) = (m (m + 2(k - 1)) ε²)^{(m + 2(k - 1)) / 4} * K(p)^{-(m + 2(k - 1)) / 4}`
for `m ≥ 1`, `k ≥ 1`, and `ε > 0`. -/
theorem yamabeSolution_zero_eq_const_mul_yamabeKernel_rpow (hm : 1 ≤ m) (hk : 1 ≤ k)
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    yamabeSolution Φ Ψ ε 0 p =
      ((m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) ^
          (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4) *
        yamabeKernel Φ Ψ ε p ^ (-(((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4)) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hnum : 0 ≤ (m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2 := by
    have : 0 < (m : ℝ) + 2 * ((k : ℝ) - 1) := by linarith
    positivity
  have hK : 0 < yamabeKernel Φ Ψ ε p := yamabeKernel_pos Φ Ψ hε.ne' p
  rw [yamabeSolution_def, add_zero, ← yamabeKernel_def,
    Real.div_rpow hnum hK.le, div_eq_mul_inv, Real.rpow_neg hK.le]

/-- The unscaled two-parameter formula from the source display, omitting the factor `m` in the
numerator:
`(((m + 2(k - 1)) ε²) / ((ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ + σ₀)²))^{(m + 2(k - 1)) / 4}`. -/
noncomputable def yamabeSolutionUnscaled
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  ((((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
    ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
      16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2)) ^
    (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4)

/-- Definitional formula for `yamabeSolutionUnscaled`. -/
theorem yamabeSolutionUnscaled_def
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (ε : ℝ) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    yamabeSolutionUnscaled Φ Ψ ε σ₀ p =
      ((((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
        ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
          16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2)) ^
        (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4) := rfl

/-- Exact scaling relation between the repaired solution `yamabeSolution` and the unscaled
formula `yamabeSolutionUnscaled`:
`yamabeSolution = m^{(m + 2(k - 1)) / 4} * yamabeSolutionUnscaled`. -/
theorem yamabeSolution_eq_rpow_mul_yamabeSolutionUnscaled (hm : 1 ≤ m) (hk : 1 ≤ k)
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (Ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    yamabeSolution Φ Ψ ε σ₀ p =
      (m : ℝ) ^ (((m : ℝ) + 2 * ((k : ℝ) - 1)) / 4) *
        yamabeSolutionUnscaled Φ Ψ ε σ₀ p := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h1 : 0 ≤ (m : ℝ) := by positivity
  have h2 : 0 ≤ (((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
      ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
        16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2) := by
    have : 0 < (m : ℝ) + 2 * ((k : ℝ) - 1) := by linarith
    have hden : 0 < (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
        16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2 :=
      yamabeKernel_pos Φ Ψ hε.ne' (p.1, p.2 + σ₀)
    positivity
  rw [yamabeSolution_def, yamabeSolutionUnscaled_def,
    show ((m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
        ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
          16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2) =
      (m : ℝ) * ((((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) /
        ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 +
          16 * FinslerGeometry.dualNorm Ψ (p.2 + σ₀) ^ 2)) by ring,
    Real.mul_rpow h1 h2]

end YamabeProfiles

/-! ### 4. Appendix Minkowski-Norm Bridges -/

section AppendixBridges

variable {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Two-sided Euclidean norm equivalence `α ‖ξ‖ ≤ M(ξ) ≤ β ‖ξ‖` (`0 < α ≤ β`). -/
theorem minkowskiNorm_equiv_bounds (hM : FinslerGeometry.IsC2MinkowskiNorm M) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), α * ‖ξ‖ ≤ M ξ ∧ M ξ ≤ β * ‖ξ‖ :=
  hM.exists_norm_bounds

/-- Two-sided Finsler Cauchy--Schwarz inequality `|⟪x, y⟫| ≤ M(x) M⁰(y)`. -/
theorem minkowski_cauchy_schwarz (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    (hrev : FinslerGeometry.IsReversible M) (x y : EuclideanSpace ℝ (Fin n)) :
    |⟪x, y⟫| ≤ M x * FinslerGeometry.dualNorm M y :=
  hM.abs_inner_le_mul_dualNorm hrev x y

/-- Unit-norm gradient identity `M(∇M⁰(x)) = 1` for `x ≠ 0`. -/
theorem minkowski_gradient_dualNorm_unit (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    M (gradient (FinslerGeometry.dualNorm M) x) = 1 :=
  hM.apply_gradient_dualNorm hx

/-- Unit-dual-norm gradient identity `M⁰(∇M(x)) = 1` for `x ≠ 0`. -/
theorem minkowski_dualNorm_gradient_unit (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    FinslerGeometry.dualNorm M (gradient M x) = 1 :=
  hM.dualNorm_gradient hx

/-- Euler homogeneity identity `⟪∇M(∇u(x)), ∇u(x)⟫ = M(∇u(x))`. -/
theorem minkowski_euler_gradient (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient M (gradient u x), gradient u x⟫ = M (gradient u x) :=
  hM.inner_gradient_self (gradient u x)

/-- Bellettini--Paolini inversion identity I: `M⁰(x) ∇M(∇M⁰(x)) = x` for `x ≠ 0`. -/
theorem bellettini_paolini_inversion_one (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    FinslerGeometry.dualNorm M x • gradient M (gradient (FinslerGeometry.dualNorm M) x) = x :=
  hM.dualNorm_smul_gradient_gradient_dualNorm hx

/-- Bellettini--Paolini inversion identity II: `M(x) ∇M⁰(∇M(x)) = x` for `x ≠ 0`. -/
theorem bellettini_paolini_inversion_two (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    M x • gradient (FinslerGeometry.dualNorm M) (gradient M x) = x :=
  hM.smul_gradient_dualNorm_gradient hx

/-- Corrected Euler identity for `M²`: `⟪∇(M²)(ξ), ξ⟫ = 2 M(ξ)²`. -/
theorem minkowski_euler_sq_gradient (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (fun z ↦ M z ^ 2) ξ, ξ⟫ = 2 * M ξ ^ 2 :=
  hM.inner_gradient_sq_self ξ

/-- Corrected two-sided ellipticity bounds for `M²`:
`2 α² ‖ξ‖² ≤ ⟪∇(M²)(ξ), ξ⟫ ≤ 2 β² ‖ξ‖²` whenever `α ‖ξ‖ ≤ M(ξ) ≤ β ‖ξ‖`. -/
theorem minkowski_ellipticity_bounds (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    {α β : ℝ} (hα : 0 ≤ α)
    (hbounds : ∀ ξ, α * ‖ξ‖ ≤ M ξ ∧ M ξ ≤ β * ‖ξ‖)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    2 * α ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪gradient (fun z ↦ M z ^ 2) ξ, ξ⟫ ∧
      ⟪gradient (fun z ↦ M z ^ 2) ξ, ξ⟫ ≤ 2 * β ^ 2 * ‖ξ‖ ^ 2 :=
  hM.inner_gradient_sq_bounds hα hbounds ξ

/-- Ferone--Kawohl / Cianchi--Salani radial Finsler Laplacian formula: for `x ≠ 0` and `k ∈ C²(ℝ)`,
`Δ_M(k ∘ M⁰)(x) = k''(M⁰(x)) + ((n - 1) / M⁰(x)) k'(M⁰(x))`. -/
theorem ferone_kawohl_radial (hM : FinslerGeometry.IsC2MinkowskiNorm M)
    (hrev : FinslerGeometry.IsReversible M) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hg : ContDiffAt ℝ 2 g (FinslerGeometry.dualNorm M x)) :
    FinslerGeometry.finslerLaplacian M (g ∘ FinslerGeometry.dualNorm M) x =
      deriv (deriv g) (FinslerGeometry.dualNorm M x) +
        ((n : ℝ) - 1) / FinslerGeometry.dualNorm M x *
          deriv g (FinslerGeometry.dualNorm M x) :=
  hM.finslerLaplacian_comp_dualNorm hrev hx hg

end AppendixBridges

end Papers.arxiv_2401_09319
