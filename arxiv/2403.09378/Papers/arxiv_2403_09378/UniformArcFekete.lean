module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoFekete
public import Papers.arxiv_2403_09378.FeketeLagrangeBounds

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Fekete Problem for Segments with Uniform Arc-Length and Free Arc-Radius

Formalizes the class `(C2)` of segments with uniform arc-length `s_i = [\cos(\tau_i + \rho),
\cos(\tau_i - \rho)]`, the explicit Chebyshev-II Vandermonde entry formula and matrix
factorization `V^{\mathfrak{U}}(\mathcal{S}) = V^{\mathfrak{U}}(\mathcal{T}) \mathbf{D}_\rho`,
the characterization and uniqueness of Fekete segments in `(C2)` via Gauss–Lobatto–Legendre (GLL)
nodes scaled to `[-\cos\rho, \cos\rho]`, and the monotonicity of the maximal Vandermonde
determinant in the free arc-radius `\rho \in [0, \pi / r)` from Ludovico Bruni Bruno and Wolfgang
Erb, *The Fekete problem in segmental polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.arcSupports`, `Papers.arxiv_2403_09378.IsArcSupports`:
  class `(C2)` segments `s_i = [\cos(\tau_i + \rho), \cos(\tau_i - \rho)]` with uniform arc-radius
  `0 < \rho < \pi / 2` and `\rho \le \tau_0 < \dots < \tau_{r-1} \le \pi - \rho`.
* `Papers.arxiv_2403_09378.vandermondeSupport_chebyshevUBasis_arcSupports_apply`,
  `Papers.arxiv_2403_09378.vandermondeSupport_chebyshevUBasis_arcSupports_eq_mul_diagonal`:
  explicit entry formula and factorization `V^{\mathfrak{U}}(\mathcal{S}) =
  V^{\mathfrak{U}}(\mathcal{T}) \mathbf{D}_\rho`.
* `Papers.arxiv_2403_09378.arcFeketeAngles`, `Papers.arxiv_2403_09378.arcFeketeSupports`:
  canonical GLL arc-midpoints `\cos \tau_i^{\mathrm{Fek}} = \xi_i^{(LL)} \cos \rho` and
  resulting `(C2)` Fekete segments.
* `Papers.arxiv_2403_09378.abs_det_vandermondeSupport_arcSupports_le`,
  `Papers.arxiv_2403_09378.abs_det_vandermondeSupport_arcSupports_eq_iff`,
  `Papers.arxiv_2403_09378.isUnisolvent_arcFeketeSupports`: Fekete optimality, uniqueness, and
  automatic unisolvence of `arcFeketeSupports` for all `2 \le r` and `0 < \rho < \pi / r`.
* `Papers.arxiv_2403_09378.strictAntiOn_chebyshevAvgEig`,
  `Papers.arxiv_2403_09378.abs_det_vandermondeSupport_arcFekete_strictAnti`,
  `Papers.arxiv_2403_09378.abs_det_vandermondeSupport_arcFekete_lt_nodal`,
  `Papers.arxiv_2403_09378.tendsto_abs_det_vandermondeSupport_arcFekete`: monotonicity of
  `|\det V^B(\mathcal{S}^{\mathrm{Fek}}(\rho))|` in `\rho \in [0, \pi / r)`, strict optimality at
  the nodal GLL limit `\rho = 0`, and convergence as `\rho \to 0^+`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Class `(C2)` and segment lengths (`\eqref{eq:C2}`, `main.tex:675-685`):
  `arcSupports`, `arcSupports_length`, `cos_mem_Icc_neg_cos_cos_iff`.
* Chebyshev Vandermonde entries and factorization (`\eqref{eq:VandermMatrixChebyshev}`,
  `\eqref{eq:decompositionVMU}`, `\eqref{eq:diagmatrixD}`, `main.tex:689-711`):
  `vandermondeSupport_chebyshevUBasis_arcSupports_apply`,
  `vandermondeSupport_chebyshevUBasis_arcSupports_eq_mul_diagonal`.
* Uniform-arc Fekete characterization (`\label{prop-feketeC2}`, `main.tex:695-714`):
  `arcFeketeAngles`, `arcFeketeSupports`, `abs_det_vandermondeSupport_arcSupports_le`,
  `abs_det_vandermondeSupport_arcSupports_eq_iff`, `isUnisolvent_arcFeketeSupports`.
* Free arc-radius monotonicity (`main.tex:828-850`):
  `strictAntiOn_chebyshevAvgEig`, `abs_det_vandermondeSupport_arcFekete_strictAnti`,
  `abs_det_vandermondeSupport_arcFekete_lt_nodal`, `tendsto_abs_det_vandermondeSupport_arcFekete`.

## Formalization Notes

See `README.md#formalization-notes` for the `U_j` vs. `U_{j-1}` indexing discrepancy in
`\eqref{eq:VandermMatrixChebyshev}` (`main.tex:690`), formalized with a concrete counterexample in
`Papers/arxiv_2403_09378/UniformArcLebesgue.lean`.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-! ### 1. Class `(C2)` Segments with Uniform Arc-Length -/

/-- Auxiliary angle-to-endpoint ordering: for `0 < \rho < \pi / 2` and
`\rho \le \tau \le \pi - \rho`, we have `-1 \le \cos(\tau + \rho) < \cos(\tau - \rho) \le 1`. -/
lemma arc_cos_endpoints {ρ τ : ℝ} (hρ0 : 0 < ρ) (_hρpi : ρ < Real.pi / 2)
    (hτ_lo : ρ ≤ τ) (hτ_hi : τ ≤ Real.pi - ρ) :
    -1 ≤ Real.cos (τ + ρ) ∧ Real.cos (τ + ρ) < Real.cos (τ - ρ) ∧ Real.cos (τ - ρ) ≤ 1 := by
  have h1 : 0 ≤ τ - ρ := sub_nonneg.mpr hτ_lo
  have h2 : τ - ρ < τ + ρ := by linarith
  have h3 : τ + ρ ≤ Real.pi := by linarith
  have hlt := Real.strictAntiOn_cos ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ h2
  exact ⟨(Real.cos_mem_Icc _).1, hlt, (Real.cos_mem_Icc _).2⟩

/-- Family of `r` segments in class `(C2)` with uniform arc-radius `0 < \rho < \pi / 2` and
arc-angles `\rho \le \tau_0 < \dots < \tau_{r-1} \le \pi - \rho`:
`s_i = [\cos(\tau_i + \rho), \cos(\tau_i - \rho)]`. -/
def arcSupports {r : ℕ} (ρ : ℝ) (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) :
    Fin r → Support :=
  fun i ↦ Support.seg (Real.cos (τ i + ρ)) (Real.cos (τ i - ρ))
    (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).1
    (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).2.1.le
    (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).2.2

theorem arcSupports_def {r : ℕ} (ρ : ℝ) (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) :
    arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi = fun i ↦
      Support.seg (Real.cos (τ i + ρ)) (Real.cos (τ i - ρ))
        (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).1
        (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).2.1.le
        (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).2.2 := by rfl

@[simp]
theorem arcSupports_left {r : ℕ} (ρ : ℝ) (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) (i : Fin r) :
    (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi i).left = Real.cos (τ i + ρ) := by
  rw [arcSupports_def, Support.seg_left]

@[simp]
theorem arcSupports_right {r : ℕ} (ρ : ℝ) (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) (i : Fin r) :
    (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi i).right = Real.cos (τ i - ρ) := by
  rw [arcSupports_def, Support.seg_right]

/-- Predicate expressing that `τ : Fin r → ℝ` is a valid strictly increasing class `(C2)` angle
configuration for uniform arc-radius `ρ`. -/
def IsArcSupports {r : ℕ} (ρ : ℝ) (τ : Fin r → ℝ) : Prop :=
  StrictMono τ ∧ (∀ i, ρ ≤ τ i) ∧ (∀ i, τ i ≤ Real.pi - ρ)

theorem isArcSupports_def {r : ℕ} (ρ : ℝ) (τ : Fin r → ℝ) :
    IsArcSupports ρ τ = (StrictMono τ ∧ (∀ i, ρ ≤ τ i) ∧ (∀ i, τ i ≤ Real.pi - ρ)) := by rfl

@[simp]
theorem isArcSupports_iff {r : ℕ} (ρ : ℝ) (τ : Fin r → ℝ) :
    IsArcSupports ρ τ ↔ StrictMono τ ∧ (∀ i, ρ ≤ τ i) ∧ (∀ i, τ i ≤ Real.pi - ρ) := by rfl

/-- Every support in class `(C2)` has strictly positive length `2 \sin(\tau_i) \sin(\rho)`. -/
theorem arcSupports_length {r : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) (i : Fin r) :
    (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi i).length = 2 * Real.sin (τ i) * Real.sin ρ := by
  rw [Support.length_def, arcSupports_left, arcSupports_right, Real.cos_sub, Real.cos_add]
  ring

theorem isPureSegmental_arcSupports {r : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) :
    IsPureSegmental (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi) := by
  rw [isPureSegmental_iff]
  intro i
  rw [Support.isSegment_iff, arcSupports_left, arcSupports_right]
  exact (arc_cos_endpoints hρ0 hρpi (hτ_lo i) (hτ_hi i)).2.1

/-- An angle `\tau \in [0, \pi]` satisfies `\rho \le \tau \le \pi - \rho` if and only if
`\cos \tau \in [-\cos \rho, \cos \rho]` (for `0 < \rho < \pi / 2`). -/
theorem cos_mem_Icc_neg_cos_cos_iff {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (hτ0 : 0 ≤ τ) (hτpi : τ ≤ Real.pi) :
    Real.cos τ ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ) ↔ ρ ≤ τ ∧ τ ≤ Real.pi - ρ := by
  have hpi_sub : Real.cos (Real.pi - ρ) = -Real.cos ρ := Real.cos_pi_sub ρ
  have hρ_mem : ρ ∈ Set.Icc 0 Real.pi := ⟨hρ0.le, by linarith [Real.pi_pos]⟩
  have hpir_mem : Real.pi - ρ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hτ_mem : τ ∈ Set.Icc 0 Real.pi := ⟨hτ0, hτpi⟩
  rw [Set.mem_Icc, ← hpi_sub]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      exact not_lt_of_ge h2 (Real.strictAntiOn_cos hτ_mem hρ_mem hlt)
    · by_contra! hlt
      exact not_lt_of_ge h1 (Real.strictAntiOn_cos hpir_mem hτ_mem hlt)
  · rintro ⟨h1, h2⟩
    exact ⟨Real.strictAntiOn_cos.antitoneOn hτ_mem hpir_mem h2,
      Real.strictAntiOn_cos.antitoneOn hρ_mem hτ_mem h1⟩

/-! ### 2. Chebyshev-II Vandermonde Matrix Factorization in Class `(C2)` -/

/-- Exact integral of `U_j` over `[\cos(\tau + \rho), \cos(\tau - \rho)]`. -/
private lemma integral_chebyshevU_arc {ρ τ : ℝ} (j : ℕ) :
    ∫ x in Real.cos (τ + ρ)..Real.cos (τ - ρ), (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x =
      (Real.cos (((j : ℝ) + 1) * (τ - ρ)) - Real.cos (((j : ℝ) + 1) * (τ + ρ))) /
        ((j : ℝ) + 1) := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hftc : ∀ u : ℝ,
      HasDerivAt (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ ((j : ℤ) + 1)).eval y / ((j : ℝ) + 1))
        ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval u) u := fun u ↦ by
    have hd := (Polynomial.Chebyshev.T ℝ ((j : ℤ) + 1)).hasDerivAt u
    have hTder : Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((j : ℤ) + 1)) =
        Polynomial.C ((j : ℝ) + 1) * Polynomial.Chebyshev.U ℝ (j : ℤ) := by
      rw [Polynomial.Chebyshev.T_derivative_eq_U]
      simp [Polynomial.C_add]
    rw [hTder, Polynomial.eval_mul, Polynomial.eval_C] at hd
    convert hd.div_const ((j : ℝ) + 1) using 1
    field_simp [hj1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hftc u)
    ((Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous.intervalIntegrable _ _)]
  have hT1 : (Polynomial.Chebyshev.T ℝ ((j : ℤ) + 1)).eval (Real.cos (τ - ρ)) =
      Real.cos (((j : ℝ) + 1) * (τ - ρ)) := by
    simp [Polynomial.Chebyshev.T_real_cos]
  have hT2 : (Polynomial.Chebyshev.T ℝ ((j : ℤ) + 1)).eval (Real.cos (τ + ρ)) =
      Real.cos (((j : ℝ) + 1) * (τ + ρ)) := by
    simp [Polynomial.Chebyshev.T_real_cos]
  rw [hT1, hT2]
  ring

/-- Explicit entry formula for the Chebyshev-II normalized Vandermonde matrix of class `(C2)`
segments: `V^{\mathfrak{U}}_{i,j}(\mathcal{S}) = (\sin((j+1)\tau_i) / \sin \tau_i) \cdot
(\sin((j+1)\rho) / ((j+1) \sin \rho))`. -/
theorem vandermondeSupport_chebyshevUBasis_arcSupports_apply {r : ℕ} (hr : 1 ≤ r)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) (i j : Fin r) :
    vandermondeSupport (chebyshevUBasis hr) (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi) i j =
      (Real.sin (((j.1 : ℝ) + 1) * τ i) / Real.sin (τ i)) *
        (Real.sin (((j.1 : ℝ) + 1) * ρ) / (((j.1 : ℝ) + 1) * Real.sin ρ)) := by
  let S := arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi
  have hseg : (S i).IsSegment :=
    (isPureSegmental_iff _).mp (isPureSegmental_arcSupports hρ0 hρpi τ hτ_lo hτ_hi) i
  have hτ_pos : 0 < τ i := hρ0.trans_le (hτ_lo i)
  have hτ_lt : τ i < Real.pi := lt_of_le_of_lt (hτ_hi i) (by linarith)
  have hsin_τ : 0 < Real.sin (τ i) := Real.sin_pos_of_pos_of_lt_pi hτ_pos hτ_lt
  have hsin_ρ : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ0 (by linarith [Real.pi_pos])
  have hj1 : ((j.1 : ℝ) + 1) ≠ 0 := by positivity
  rw [vandermondeSupport_apply, chebyshevUBasis_coe_apply, (S i).avg_poly_of_isSegment hseg,
    arcSupports_length hρ0 hρpi τ hτ_lo hτ_hi i, arcSupports_left, arcSupports_right,
    integral_chebyshevU_arc j.1]
  have hdiff : Real.cos (((j.1 : ℝ) + 1) * (τ i - ρ)) - Real.cos (((j.1 : ℝ) + 1) * (τ i + ρ)) =
      2 * Real.sin (((j.1 : ℝ) + 1) * τ i) * Real.sin (((j.1 : ℝ) + 1) * ρ) := by
    have h1 : ((j.1 : ℝ) + 1) * (τ i - ρ) = ((j.1 : ℝ) + 1) * τ i - ((j.1 : ℝ) + 1) * ρ := by ring
    have h2 : ((j.1 : ℝ) + 1) * (τ i + ρ) = ((j.1 : ℝ) + 1) * τ i + ((j.1 : ℝ) + 1) * ρ := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [hdiff]
  field_simp [hsin_τ.ne', hsin_ρ.ne', hj1]

/-- Matrix factorization for class `(C2)` segments in the Chebyshev-II basis:
`V^{\mathfrak{U}}(\mathcal{S}) = V^{\mathfrak{U}}(\mathcal{T}) \cdot \mathbf{D}_\rho`, where
`\mathcal{T} = \{\cos \tau_i\}` are the arc-midpoints and `\mathbf{D}_\rho` has diagonal entries
`Approximation.chebyshevAvgEig ρ j`. -/
theorem vandermondeSupport_chebyshevUBasis_arcSupports_eq_mul_diagonal {r : ℕ} (hr : 1 ≤ r)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) :
    vandermondeSupport (chebyshevUBasis hr) (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi) =
      vandermondeSupport (chebyshevUBasis hr)
          (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i))) *
        Matrix.diagonal (fun j : Fin r ↦ Approximation.chebyshevAvgEig ρ j.1) := by
  have hρ_lt_pi : ρ < Real.pi := hρpi.trans (by linarith [Real.pi_pos])
  ext i j
  rw [vandermondeSupport_chebyshevUBasis_arcSupports_apply hr hρ0 hρpi τ hτ_lo hτ_hi i j,
    Matrix.mul_diagonal, vandermondeSupport_apply, nodeSupports_apply, Support.avg_node,
    chebyshevUBasis_coe_apply]
  have hτ_pos : 0 < τ i := hρ0.trans_le (hτ_lo i)
  have hτ_lt : τ i < Real.pi := lt_of_le_of_lt (hτ_hi i) (by linarith)
  have hsin_τ : Real.sin (τ i) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hτ_pos hτ_lt).ne'
  have hU := PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin_τ j.1
  have heig := Approximation.chebyshevAvgEig_eq_div hρ0 hρ_lt_pi j.1
  simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  rw [hU, heig]

/-! ### 3. Fekete Segments in Class `(C2)` via Scaled Gauss–Lobatto–Legendre Nodes -/

/-- Canonical Fekete arc-angles `\tau_i^{\mathrm{Fek}}` for `2 \le r` and `0 < \rho < \pi / 2`,
ordered strictly increasing so that `\cos \tau_i^{\mathrm{Fek}}` reverses the scaled GLL nodes on
`[-\cos\rho, \cos\rho]`:
`\tau_i^{\mathrm{Fek}} = \arccos(\xi_{r - 1 - i}^{(LL)} \cos \rho)`. -/
def arcFeketeAngles {r : ℕ} (_hr : 2 ≤ r) (ρ : ℝ) (i : Fin r) : ℝ :=
  let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
  Real.arccos (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
    (Fin.rev (e i)))

theorem arcFeketeAngles_def {r : ℕ} (hr : 2 ≤ r) (ρ : ℝ) (i : Fin r) :
    arcFeketeAngles hr ρ i =
      let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
      Real.arccos (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
        (Fin.rev (e i))) := by rfl

/-- Cosine midpoint identity `\cos \tau_i^{\mathrm{Fek}} = \xi_{r - 1 - i}^{(LL)} \cos \rho`. -/
theorem cos_arcFeketeAngles {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) (i : Fin r) :
    Real.cos (arcFeketeAngles hr ρ i) =
      Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
        (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i)) := by
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  have hmem := Quadrature.scaledGaussLobattoNodes_mem_Icc (by linarith : -Real.cos ρ ≤ Real.cos ρ)
    (r - 1) (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i))
  have hIcc : Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
      (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i)) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hmem.1, Real.cos_le_one ρ], by linarith [hmem.2, Real.cos_le_one ρ]⟩
  rw [arcFeketeAngles_def]
  exact Real.cos_arccos hIcc.1 hIcc.2

/-- Alternative midpoint formula `\cos \tau_i^{\mathrm{Fek}} = -\xi_i^{(LL)} \cos \rho` using
symmetry `\xi_{r-1-i}^{(LL)} = -\xi_i^{(LL)}` or direct scaled expression in `[-cos ρ, cos ρ]`. -/
theorem cos_arcFeketeAngles_eq_mul_cos {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) (i : Fin r) :
    Real.cos (arcFeketeAngles hr ρ i) =
      Quadrature.gaussLobattoNodes (r - 1)
        (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i)) * Real.cos ρ := by
  rw [cos_arcFeketeAngles hr hρ0 hρpi i, Quadrature.scaledGaussLobattoNodes_apply]
  ring

theorem arcFeketeAngles_isArcSupports {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) :
    IsArcSupports ρ (arcFeketeAngles hr ρ) := by
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  have hr1 : 1 ≤ r - 1 := by omega
  have hsm_gll := Quadrature.strictMono_scaledGaussLobattoNodes
    (by linarith : -Real.cos ρ < Real.cos ρ) hr1
  have hbound : ∀ i : Fin r, ρ ≤ arcFeketeAngles hr ρ i ∧
      arcFeketeAngles hr ρ i ≤ Real.pi - ρ := fun i ↦ by
    have hmem := Quadrature.scaledGaussLobattoNodes_mem_Icc
      (by linarith : -Real.cos ρ ≤ Real.cos ρ) (r - 1)
      (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i))
    rw [← cos_arcFeketeAngles hr hρ0 hρpi i] at hmem
    exact (cos_mem_Icc_neg_cos_cos_iff hρ0 hρpi (Real.arccos_nonneg _) (Real.arccos_le_pi _)).mp
      hmem
  rw [isArcSupports_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ (hbound i).1, fun i ↦ (hbound i).2⟩
  simp only [arcFeketeAngles_def]
  have hm_lt :
      Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
          (Fin.rev (finCongr (by omega : r = (r - 1) + 1) j)) <
        Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
          (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i)) :=
    hsm_gll (Fin.rev_lt_rev.mpr hij)
  have hmem_j := Quadrature.scaledGaussLobattoNodes_mem_Icc
    (by linarith : -Real.cos ρ ≤ Real.cos ρ) (r - 1)
    (Fin.rev (finCongr (by omega : r = (r - 1) + 1) j))
  have hmem_i := Quadrature.scaledGaussLobattoNodes_mem_Icc
    (by linarith : -Real.cos ρ ≤ Real.cos ρ) (r - 1)
    (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i))
  have hIcc_j : Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
      (Fin.rev (finCongr (by omega : r = (r - 1) + 1) j)) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hmem_j.1, Real.cos_le_one ρ], by linarith [hmem_j.2, Real.cos_le_one ρ]⟩
  have hIcc_i : Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
      (Fin.rev (finCongr (by omega : r = (r - 1) + 1) i)) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hmem_i.1, Real.cos_le_one ρ], by linarith [hmem_i.2, Real.cos_le_one ρ]⟩
  exact Real.strictAntiOn_arccos hIcc_j hIcc_i hm_lt

/-- Canonical Fekete segments `arcFeketeSupports` in class `(C2)`. -/
def arcFeketeSupports {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) : Fin r → Support :=
  arcSupports ρ hρ0 hρpi (arcFeketeAngles hr ρ)
    ((isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)).2.1
    ((isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)).2.2

theorem arcFeketeSupports_def {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) :
    arcFeketeSupports hr hρ0 hρpi =
      arcSupports ρ hρ0 hρpi (arcFeketeAngles hr ρ)
        ((isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)).2.1
        ((isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)).2.2 := by rfl

private lemma det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints {r : ℕ} (hr : 2 ≤ r)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) :
    let hr1 : 1 ≤ r := by omega
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    |(vandermondeSupport (chebyshevUBasis hr1)
        (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi)).det| =
      |(Matrix.vandermonde (fun j ↦ Real.cos (τ (e.symm (Fin.rev j))))).det| *
        |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| *
          ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1| := by
  intro hr1 e
  have hfac := vandermondeSupport_chebyshevUBasis_arcSupports_eq_mul_diagonal hr1 hρ0 hρpi
    τ hτ_lo hτ_hi
  have hbasis := vandermondeSupport_basis_change (monomialBasis hr1) (chebyshevUBasis hr1)
    (nodeSupports (fun i ↦ Real.cos (τ i)) (fun i ↦ Real.cos_mem_Icc (τ i)))
  rw [hfac, Matrix.det_mul, hbasis, Matrix.det_mul, vandermondeSupport_monomial_nodeSupports,
    Matrix.det_diagonal, abs_mul, abs_mul, Finset.abs_prod]
  let σ : Equiv.Perm (Fin ((r - 1) + 1)) := Fin.revPerm
  let x₁ : Fin r → ℝ := fun i ↦ Real.cos (τ i)
  let x₂ : Fin ((r - 1) + 1) → ℝ := fun j ↦ Real.cos (τ (e.symm (Fin.rev j)))
  have hperm_mat : Matrix.vandermonde x₂ =
      (Matrix.vandermonde (x₁ ∘ e.symm)).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply, x₁, x₂, σ]
  have hsub_eq : |(Matrix.vandermonde (x₁ ∘ e.symm)).det| =
      |(Matrix.vandermonde x₁).det| := by
    have hsub : Matrix.vandermonde (x₁ ∘ e.symm) =
        (Matrix.vandermonde x₁).reindex e e := by
      ext i j
      simp [Matrix.vandermonde_apply, Matrix.reindex_apply, e]
    rw [hsub, Matrix.det_reindex_self]
  have hdet_eq : |(Matrix.vandermonde x₁).det| = |(Matrix.vandermonde x₂).det| := by
    rw [hperm_mat, Matrix.det_permute σ, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, one_mul, hsub_eq]
  rw [hdet_eq]

private lemma prod_abs_chebyshevAvgEig_pos {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) :
    0 < ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1| := by
  have hρ_lt_pi : ρ < Real.pi := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    exact lt_of_lt_of_le hρr (div_le_self Real.pi_pos.le hr1)
  refine Finset.prod_pos fun j _ ↦ abs_pos.mpr ?_
  have hlt : ((j.1 : ℝ) + 1) * ρ < Real.pi := by
    have hj_le : (j.1 : ℝ) + 1 ≤ (r : ℝ) := by
      have : j.1 + 1 ≤ r := j.2
      exact_mod_cast this
    calc ((j.1 : ℝ) + 1) * ρ ≤ (r : ℝ) * ρ := mul_le_mul_of_nonneg_right hj_le hρ0.le
      _ < (r : ℝ) * (Real.pi / r) :=
          mul_lt_mul_of_pos_left hρr (by exact_mod_cast (by omega : 0 < r))
      _ = Real.pi := mul_div_cancel₀ _ (by exact_mod_cast (by omega : r ≠ 0))
  exact (Approximation.chebyshevAvgEig_pos hρ0.le hρ_lt_pi hlt).ne'

private lemma cos_arcFeketeAngles_comp_rev {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρpi : ρ < Real.pi / 2) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    (fun j : Fin ((r - 1) + 1) ↦ Real.cos (arcFeketeAngles hr ρ (e.symm (Fin.rev j)))) =
      Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1) := by
  intro e
  funext j
  rw [cos_arcFeketeAngles hr hρ0 hρpi]
  simp only [e, Equiv.apply_symm_apply, Fin.rev_rev]

/-- Optimality of class `(C2)` Fekete segments: for `2 \le r`, `0 < \rho < \pi / r` (which holds
with `0 < \rho < \pi / 2`), and any basis `B` of `\mathbb{P}_{r-1}`, every class `(C2)` angle
configuration `\tau` has `|\det V^B(\mathcal{S})| \le |\det V^B(\mathcal{S}^{\mathrm{Fek}})|`.
-/
theorem abs_det_vandermondeSupport_arcSupports_le {r : ℕ} (hr : 2 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi / 2)
    (τ : Fin r → ℝ) (hτ_lo : ∀ i, ρ ≤ τ i) (hτ_hi : ∀ i, τ i ≤ Real.pi - ρ) :
    |(vandermondeSupport B (arcSupports ρ hρ0 hρpi τ hτ_lo hτ_hi)).det| ≤
      |(vandermondeSupport B (arcFeketeSupports hr hρ0 hρpi)).det| := by
  have hr1 : 1 ≤ r := by omega
  have hFek' := (isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)
  rw [← abs_det_vandermondeSupport_le_iff_of_basis (chebyshevUBasis hr1) B]
  rw [arcFeketeSupports_def,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ0 hρpi τ hτ_lo hτ_hi,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ0 hρpi
      (arcFeketeAngles hr ρ) hFek'.2.1 hFek'.2.2]
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
  have hmem_τ : ∀ j : Fin ((r - 1) + 1),
      Real.cos (τ (e.symm (Fin.rev j))) ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ) := fun j ↦ by
    let k := e.symm (Fin.rev j)
    have hτ0 : 0 ≤ τ k := hρ0.le.trans (hτ_lo k)
    have hτpi : τ k ≤ Real.pi := (hτ_hi k).trans (by linarith)
    exact (cos_mem_Icc_neg_cos_cos_iff hρ0 hρpi hτ0 hτpi).mpr ⟨hτ_lo k, hτ_hi k⟩
  have hFek_eq := cos_arcFeketeAngles_comp_rev hr hρ0 hρpi
  dsimp only at hFek_eq
  rw [hFek_eq]
  have hmax_vdm := Quadrature.abs_det_vandermonde_le_scaledGaussLobattoNodes
    (by linarith : -Real.cos ρ < Real.cos ρ) (by omega : 1 ≤ r - 1) hmem_τ
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmax_vdm (abs_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)

/-- Uniqueness of class `(C2)` Fekete segments: for `2 \le r`, `0 < \rho < \pi / r`, and any
strictly increasing class `(C2)` angle tuple `\tau`, `|\det V^B(\mathcal{S})|` attains the global
class `(C2)` maximum if and only if `\tau = arcFeketeAngles hr ρ`. -/
theorem abs_det_vandermondeSupport_arcSupports_eq_iff {r : ℕ} (hr : 2 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ < Real.pi / r)
    (τ : Fin r → ℝ) (hτ : IsArcSupports ρ τ) :
    let hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    |(vandermondeSupport B
        (arcSupports ρ hρ0 hρpi τ ((isArcSupports_iff _ _).mp hτ).2.1
          ((isArcSupports_iff _ _).mp hτ).2.2)).det| =
        |(vandermondeSupport B (arcFeketeSupports hr hρ0 hρpi)).det| ↔
      τ = arcFeketeAngles hr ρ := by
  intro hρpi
  have hr1 : 1 ≤ r := by omega
  have hτ' := (isArcSupports_iff _ _).mp hτ
  have hFek' := (isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)
  have hBpos : 0 < |((chebyshevUBasis hr1).toMatrix B).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((chebyshevUBasis hr1).isUnit_det B))
  have hMBpos : 0 < |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((monomialBasis hr1).isUnit_det (chebyshevUBasis hr1)))
  have hDpos : 0 < ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1| :=
    prod_abs_chebyshevAvgEig_pos hr hρ0 hρr
  rw [vandermondeSupport_basis_change (chebyshevUBasis hr1) B,
    vandermondeSupport_basis_change (chebyshevUBasis hr1) B,
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, mul_left_inj' hBpos.ne',
    arcFeketeSupports_def,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ0 hρpi τ hτ'.2.1 hτ'.2.2,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ0 hρpi
      (arcFeketeAngles hr ρ) hFek'.2.1 hFek'.2.2,
    mul_left_inj' hDpos.ne', mul_left_inj' hMBpos.ne']
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
  let y : Fin ((r - 1) + 1) → ℝ := fun j ↦ Real.cos (τ (e.symm (Fin.rev j)))
  have hy_mem : ∀ j, y j ∈ Set.Icc (-Real.cos ρ) (Real.cos ρ) := fun j ↦ by
    let k := e.symm (Fin.rev j)
    exact (cos_mem_Icc_neg_cos_cos_iff hρ0 hρpi (hρ0.le.trans (hτ'.2.1 k))
      ((hτ'.2.2 k).trans (by linarith))).mpr ⟨hτ'.2.1 k, hτ'.2.2 k⟩
  have hy_sm : StrictMono y := fun i j hij ↦ by
    have hij_rev : e.symm (Fin.rev j) < e.symm (Fin.rev i) := by
      simpa [e, Fin.lt_def] using Fin.rev_lt_rev.mpr hij
    have hτ_lt : τ (e.symm (Fin.rev j)) < τ (e.symm (Fin.rev i)) := hτ'.1 hij_rev
    have hmj : τ (e.symm (Fin.rev j)) ∈ Set.Icc 0 Real.pi :=
      ⟨hρ0.le.trans (hτ'.2.1 _), (hτ'.2.2 _).trans (by linarith)⟩
    have hmi : τ (e.symm (Fin.rev i)) ∈ Set.Icc 0 Real.pi :=
      ⟨hρ0.le.trans (hτ'.2.1 _), (hτ'.2.2 _).trans (by linarith)⟩
    exact Real.strictAntiOn_cos hmj hmi hτ_lt
  have hFek_eq := cos_arcFeketeAngles_comp_rev hr hρ0 hρpi
  dsimp only at hFek_eq
  rw [hFek_eq, Quadrature.abs_det_vandermonde_eq_scaledGaussLobattoNodes_iff_of_strictMono
    (by linarith : -Real.cos ρ < Real.cos ρ) (by omega : 1 ≤ r - 1) hy_sm hy_mem]
  constructor
  · intro heq
    ext k
    have hj := congrFun heq (Fin.rev (e k))
    change Real.cos (τ (e.symm (Fin.rev (Fin.rev (e k))))) =
        Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1)
          (Fin.rev (e k)) at hj
    rw [Fin.rev_rev, Equiv.symm_apply_apply, ← cos_arcFeketeAngles hr hρ0 hρpi k] at hj
    have hk_mem : τ k ∈ Set.Icc 0 Real.pi :=
      ⟨hρ0.le.trans (hτ'.2.1 k), (hτ'.2.2 k).trans (by linarith)⟩
    have hfk_mem : arcFeketeAngles hr ρ k ∈ Set.Icc 0 Real.pi :=
      ⟨hρ0.le.trans (hFek'.2.1 k), (hFek'.2.2 k).trans (by linarith)⟩
    exact Real.injOn_cos hk_mem hfk_mem hj
  · rintro rfl
    dsimp only [y]
    exact hFek_eq

/-- For every `2 \le r` and `0 < \rho < \pi / r`, the class `(C2)` Fekete segments
`arcFeketeSupports` are unisolvent (even when `\rho > \pi / (2r)` causes segments to overlap). -/
theorem isUnisolvent_arcFeketeSupports {r : ℕ} (hr : 2 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < Real.pi / r) :
    let hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    IsUnisolvent (arcFeketeSupports hr hρ0 hρpi) := by
  intro hρpi
  have hr1 : 1 ≤ r := by omega
  have hFek' := (isArcSupports_iff _ _).mp (arcFeketeAngles_isArcSupports hr hρ0 hρpi)
  rw [isUnisolvent_iff_det_vandermondeSupport_ne_zero (chebyshevUBasis hr1)]
  intro h0
  have habs0 : |(vandermondeSupport (chebyshevUBasis hr1) (arcFeketeSupports hr hρ0 hρpi)).det| =
      0 := by
    rw [h0, abs_zero]
  rw [arcFeketeSupports_def,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ0 hρpi
      (arcFeketeAngles hr ρ) hFek'.2.1 hFek'.2.2] at habs0
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  have hFek_eq := cos_arcFeketeAngles_comp_rev hr hρ0 hρpi
  dsimp only at hFek_eq
  rw [hFek_eq] at habs0
  have hvdm_ne :
      (Matrix.vandermonde
        (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact Quadrature.injective_scaledGaussLobattoNodes (by linarith) (r - 1)
  have hMB_ne : ((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((monomialBasis hr1).isUnit_det (chebyshevUBasis hr1))
  have hDpos := prod_abs_chebyshevAvgEig_pos hr hρ0 hρr
  have hpos :
      0 < |(Matrix.vandermonde
        (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1))).det| *
        |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| *
        ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1| :=
    mul_pos (mul_pos (abs_pos.mpr hvdm_ne) (abs_pos.mpr hMB_ne)) hDpos
  linarith

/-! ### 4. Monotonicity in the Free Arc-Radius Parameter `\rho \in [0, \pi / r)` -/

/-- Trigonometric derivative inequality `k \cos(kx) \sin x < \sin(kx) \cos x` for `k \ge 2` and
`x \in (0, \pi / k]`, proved by induction on `k`. -/
private lemma mul_cos_mul_sin_lt_sin_mul_cos :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {x : ℝ}, 0 < x → x ≤ Real.pi / k →
      (k : ℝ) * Real.cos ((k : ℝ) * x) * Real.sin x <
        Real.sin ((k : ℝ) * x) * Real.cos x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x hx0 hx_le
    have hx_lt_pi : x < Real.pi := by
      have hpi2 : Real.pi / ((2 : ℕ) : ℝ) < Real.pi := by
        push_cast
        exact half_lt_self Real.pi_pos
      exact lt_of_le_of_lt hx_le hpi2
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx_lt_pi
    have hid1 : ((2 : ℕ) : ℝ) * Real.cos (((2 : ℕ) : ℝ) * x) * Real.sin x =
        2 * (2 * Real.cos x ^ 2 - 1) * Real.sin x := by
      push_cast; rw [Real.cos_two_mul]
    have hid2 : Real.sin (((2 : ℕ) : ℝ) * x) * Real.cos x =
        2 * Real.sin x * Real.cos x ^ 2 := by
      push_cast; rw [Real.sin_two_mul]; ring
    rw [hid1, hid2]
    have hdiff : 2 * Real.sin x * Real.cos x ^ 2 - 2 * (2 * Real.cos x ^ 2 - 1) * Real.sin x =
        2 * Real.sin x * Real.sin x ^ 2 := by
      linear_combination -2 * Real.sin x * Real.sin_sq_add_cos_sq x
    have hpos : 0 < 2 * Real.sin x * Real.sin x ^ 2 := by positivity
    linarith
  | succ k hk ih =>
    intro x hx0 hx_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkx_le : x ≤ Real.pi / k :=
      hx_le.trans
        (div_le_div_of_nonneg_left Real.pi_pos.le hk_pos (by exact_mod_cast Nat.le_succ k))
    have ihx := ih hx0 hkx_le
    have hsin_x : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx0
        (lt_of_le_of_lt hx_le (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < k + 1))))
    have hkx_pos : 0 < (k : ℝ) * x := mul_pos hk_pos hx0
    have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hkx_lt_pi : (k : ℝ) * x < Real.pi := by
      calc (k : ℝ) * x ≤ (k : ℝ) * (Real.pi / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hx_le hk_pos.le
        _ < ((k + 1 : ℕ) : ℝ) * (Real.pi / ((k + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_right hk_lt (by positivity)
        _ = Real.pi := mul_div_cancel₀ _ (by positivity)
    have hsin_kx : 0 < Real.sin ((k : ℝ) * x) := Real.sin_pos_of_pos_of_lt_pi hkx_pos hkx_lt_pi
    have hcos_x_pos : 0 < Real.cos x := by
      have hlt : x < Real.pi / 2 :=
        lt_of_le_of_lt hx_le (div_lt_div_of_pos_left Real.pi_pos (by norm_num)
          (by exact_mod_cast (by omega : 2 < k + 1)))
      exact Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hx0, hlt⟩
    have hid : Real.sin (((k + 1 : ℕ) : ℝ) * x) * Real.cos x -
        ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.sin x =
        Real.cos x * (Real.sin ((k : ℝ) * x) * Real.cos x -
            (k : ℝ) * Real.cos ((k : ℝ) * x) * Real.sin x) +
          ((k + 1 : ℕ) : ℝ) * Real.sin ((k : ℝ) * x) * Real.sin x ^ 2 := by
      have harg : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      rw [harg, Real.sin_add, Real.cos_add]
      push_cast
      ring
    have h1 : 0 < Real.cos x * (Real.sin ((k : ℝ) * x) * Real.cos x -
        (k : ℝ) * Real.cos ((k : ℝ) * x) * Real.sin x) :=
      mul_pos hcos_x_pos (sub_pos.mpr ihx)
    have h2 : 0 < ((k + 1 : ℕ) : ℝ) * Real.sin ((k : ℝ) * x) * Real.sin x ^ 2 := by positivity
    linarith

/-- For `1 \le m`, the Chebyshev averaging eigenvalue `\rho \mapsto \mathrm{sinc}((m+1)\rho) /
\mathrm{sinc}\,\rho` is strictly decreasing on `[0, \pi / (m + 1)]`. -/
theorem strictAntiOn_chebyshevAvgEig {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (fun ρ ↦ Approximation.chebyshevAvgEig ρ m)
      (Set.Icc 0 (Real.pi / ((m : ℝ) + 1))) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ m + 1)
  have hpi_le : Real.pi / ((m : ℝ) + 1) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2
  have hcont : ContinuousOn (fun ρ ↦ Approximation.chebyshevAvgEig ρ m)
      (Set.Icc 0 (Real.pi / ((m : ℝ) + 1))) := by
    refine ContinuousOn.div
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
      Real.continuous_sinc.continuousOn fun ρ hρ ↦ ?_
    have hρ_abs : |ρ| < Real.pi := abs_lt.mpr
      ⟨by linarith [hρ.1, Real.pi_pos],
        lt_of_le_of_lt (hρ.2.trans hpi_le) (half_lt_self Real.pi_pos)⟩
    exact (Real.sinc_pos hρ_abs).ne'
  let f' : ℝ → ℝ := fun x ↦
    ((m : ℝ) + 1) * (((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * x) * Real.sin x -
      Real.sin (((m : ℝ) + 1) * x) * Real.cos x) /
      (((m : ℝ) + 1) * Real.sin x) ^ 2
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (Real.pi / ((m : ℝ) + 1))),
      HasDerivWithinAt (fun ρ ↦ Approximation.chebyshevAvgEig ρ m) (f' x)
        (interior (Set.Icc (0 : ℝ) (Real.pi / ((m : ℝ) + 1)))) x := by
    rw [interior_Icc]
    intro x hx
    have hx_lt_pi : x < Real.pi :=
      (hx.2.trans_le hpi_le).trans (half_lt_self Real.pi_pos)
    have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx_lt_pi).ne'
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hden_ne : ((m : ℝ) + 1) * Real.sin x ≠ 0 := mul_ne_zero hm1_ne hsin_ne
    have hnum_d : HasDerivAt (fun ρ : ℝ ↦ Real.sin (((m : ℝ) + 1) * ρ))
        (Real.cos (((m : ℝ) + 1) * x) * ((m : ℝ) + 1)) x := by
      simpa [mul_comm] using
        ((hasDerivAt_id x).const_mul ((m : ℝ) + 1)).sin
    have hden_d : HasDerivAt (fun ρ : ℝ ↦ ((m : ℝ) + 1) * Real.sin ρ)
        (((m : ℝ) + 1) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul ((m : ℝ) + 1)
    have hdiv_d : HasDerivAt
        (fun ρ ↦ Real.sin (((m : ℝ) + 1) * ρ) / (((m : ℝ) + 1) * Real.sin ρ)) (f' x) x := by
      convert hnum_d.div hden_d hden_ne using 1
      dsimp only [f']
      ring
    have heq_on : Set.EqOn (fun ρ ↦ Approximation.chebyshevAvgEig ρ m)
        (fun ρ ↦ Real.sin (((m : ℝ) + 1) * ρ) / (((m : ℝ) + 1) * Real.sin ρ))
        (Set.Ioo 0 (Real.pi / ((m : ℝ) + 1))) := fun ρ hρ ↦
      Approximation.chebyshevAvgEig_eq_div hρ.1
        ((hρ.2.trans_le hpi_le).trans (half_lt_self Real.pi_pos)) m
    exact (hdiv_d.hasDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo 0 (Real.pi / ((m : ℝ) + 1)), mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
          heq_on⟩)
      (heq_on hx)
  have hneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) (Real.pi / ((m : ℝ) + 1))), f' x < 0 := by
    rw [interior_Icc]
    intro x hx
    have hx_lt_pi : x < Real.pi :=
      (hx.2.trans_le hpi_le).trans (half_lt_self Real.pi_pos)
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx_lt_pi
    have hlt_trig : ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * x) * Real.sin x <
        Real.sin (((m + 1 : ℕ) : ℝ) * x) * Real.cos x :=
      mul_cos_mul_sin_lt_sin_mul_cos (by omega : 2 ≤ m + 1) hx.1 (by push_cast; exact hx.2.le)
    push_cast at hlt_trig
    have hnum_neg : ((m : ℝ) + 1) * (((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * x) * Real.sin x -
        Real.sin (((m : ℝ) + 1) * x) * Real.cos x) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt_trig)
    have hden_pos : 0 < (((m : ℝ) + 1) * Real.sin x) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont hderiv hneg

private lemma prod_lt_prod_pos {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf_pos : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i₀, hi₀, hi₀_lt⟩ := hlt
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, f i :=
    Finset.prod_pos fun i hi ↦ hf_pos i (Finset.mem_of_mem_erase hi)
  have hrest_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hf_pos i (Finset.mem_of_mem_erase hi)).le)
      (fun i hi ↦ hle i (Finset.mem_of_mem_erase hi))
  calc f i₀ * ∏ i ∈ s.erase i₀, f i
      < g i₀ * ∏ i ∈ s.erase i₀, f i := mul_lt_mul_of_pos_right hi₀_lt hrest_pos
    _ ≤ g i₀ * ∏ i ∈ s.erase i₀, g i :=
        mul_le_mul_of_nonneg_left hrest_le ((hf_pos i₀ hi₀).trans hi₀_lt).le

private lemma abs_det_vandermonde_scaledGaussLobatto_lt {r : ℕ} (hr : 2 ≤ r)
    {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    |(Matrix.vandermonde (Quadrature.scaledGaussLobattoNodes (-c₂) c₂ (r - 1))).det| <
      |(Matrix.vandermonde (Quadrature.scaledGaussLobattoNodes (-c₁) c₁ (r - 1))).det| := by
  have hscale : ∀ c : ℝ,
      Quadrature.scaledGaussLobattoNodes (-c) c (r - 1) =
        fun j ↦ c * Quadrature.gaussLobattoNodes (r - 1) j := fun c ↦ by
    funext j
    rw [Quadrature.scaledGaussLobattoNodes_apply]
    ring
  rw [hscale c₂, hscale c₁, Quadrature.abs_det_vandermonde_eq_prod_abs_sub,
    Quadrature.abs_det_vandermonde_eq_prod_abs_sub]
  have hr1 : 1 ≤ r - 1 := by omega
  have hsm := Quadrature.strictMono_gaussLobattoNodes (p := r - 1) hr1
  have hterm : ∀ i : Fin ((r - 1) + 1), ∀ j ∈ Finset.Ioi i,
      0 < c₂ * |Quadrature.gaussLobattoNodes (r - 1) j -
          Quadrature.gaussLobattoNodes (r - 1) i| ∧
      c₂ * |Quadrature.gaussLobattoNodes (r - 1) j - Quadrature.gaussLobattoNodes (r - 1) i| <
        c₁ * |Quadrature.gaussLobattoNodes (r - 1) j -
          Quadrature.gaussLobattoNodes (r - 1) i| := by
    intro i j hij
    have hdiff : 0 < Quadrature.gaussLobattoNodes (r - 1) j -
        Quadrature.gaussLobattoNodes (r - 1) i :=
      sub_pos.mpr (hsm (Finset.mem_Ioi.mp hij))
    have habs : 0 < |Quadrature.gaussLobattoNodes (r - 1) j -
        Quadrature.gaussLobattoNodes (r - 1) i| := abs_pos.mpr hdiff.ne'
    exact ⟨mul_pos hc₂ habs, mul_lt_mul_of_pos_right hc habs⟩
  have hrewrite : ∀ c : ℝ, 0 ≤ c →
      (∏ i : Fin ((r - 1) + 1), ∏ j ∈ Finset.Ioi i,
        |c * Quadrature.gaussLobattoNodes (r - 1) j -
          c * Quadrature.gaussLobattoNodes (r - 1) i|) =
      ∏ i : Fin ((r - 1) + 1), ∏ j ∈ Finset.Ioi i,
        c * |Quadrature.gaussLobattoNodes (r - 1) j - Quadrature.gaussLobattoNodes (r - 1) i| := by
    intro c hc0
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
  rw [hrewrite c₂ hc₂.le, hrewrite c₁ (hc₂.trans hc).le]
  let i₀ : Fin ((r - 1) + 1) := ⟨0, by omega⟩
  let j₀ : Fin ((r - 1) + 1) := ⟨1, by omega⟩
  have hj₀ : j₀ ∈ Finset.Ioi i₀ := Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by omega))
  refine prod_lt_prod_pos (fun i _ ↦ Finset.prod_pos fun j hij ↦ (hterm i j hij).1)
    (fun i _ ↦ Finset.prod_le_prod₀ (fun j hij ↦ (hterm i j hij).1.le)
      (fun j hij ↦ (hterm i j hij).2.le))
    ⟨i₀, Finset.mem_univ _, prod_lt_prod_pos (fun j hij ↦ (hterm i₀ j hij).1)
      (fun j hij ↦ (hterm i₀ j hij).2.le) ⟨j₀, hj₀, (hterm i₀ j₀ hj₀).2⟩⟩

/-- Strict monotonicity in the free arc-radius `\rho \in (0, \pi / r)`: for `2 \le r`,
`0 < \rho_1 < \rho_2 < \pi / r`, and any basis `B`,
`|\det V^B(\mathcal{S}^{\mathrm{Fek}}(\rho_2))| < |\det V^B(\mathcal{S}^{\mathrm{Fek}}(\rho_1))|`.
-/
theorem abs_det_vandermondeSupport_arcFekete_strictAnti {r : ℕ} (hr : 2 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂r : ρ₂ < Real.pi / r) :
    let hρ₁r : ρ₁ < Real.pi / r := hρ₁₂.trans hρ₂r
    let hρ₁pi : ρ₁ < Real.pi / 2 := lt_of_lt_of_le hρ₁r
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    let hρ₂pi : ρ₂ < Real.pi / 2 := lt_of_lt_of_le hρ₂r
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    |(vandermondeSupport B (arcFeketeSupports hr (hρ₁0.trans hρ₁₂) hρ₂pi)).det| <
      |(vandermondeSupport B (arcFeketeSupports hr hρ₁0 hρ₁pi)).det| := by
  intro hρ₁r hρ₁pi hρ₂pi
  have hr1 : 1 ≤ r := by omega
  have hBpos : 0 < |((chebyshevUBasis hr1).toMatrix B).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((chebyshevUBasis hr1).isUnit_det B))
  have hMBpos : 0 < |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((monomialBasis hr1).isUnit_det (chebyshevUBasis hr1)))
  rw [vandermondeSupport_basis_change (chebyshevUBasis hr1) B,
    vandermondeSupport_basis_change (chebyshevUBasis hr1) B,
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, mul_lt_mul_iff_left₀ hBpos,
    arcFeketeSupports_def, arcFeketeSupports_def,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr (hρ₁0.trans hρ₁₂) hρ₂pi
      (arcFeketeAngles hr ρ₂) _ _,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ₁0 hρ₁pi
      (arcFeketeAngles hr ρ₁) _ _]
  have hcos_pos₂ : 0 < Real.cos ρ₂ := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans (hρ₁0.trans hρ₁₂), hρ₂pi⟩
  have hcos_lt : Real.cos ρ₂ < Real.cos ρ₁ :=
    Real.strictAntiOn_cos ⟨hρ₁0.le, hρ₁pi.le.trans (by linarith [Real.pi_pos])⟩
      ⟨(hρ₁0.trans hρ₁₂).le, hρ₂pi.le.trans (by linarith [Real.pi_pos])⟩ hρ₁₂
  have hFek₂ := cos_arcFeketeAngles_comp_rev hr (hρ₁0.trans hρ₁₂) hρ₂pi
  have hFek₁ := cos_arcFeketeAngles_comp_rev hr hρ₁0 hρ₁pi
  dsimp only at hFek₂ hFek₁
  rw [hFek₂, hFek₁]
  have hV_lt := abs_det_vandermonde_scaledGaussLobatto_lt hr hcos_pos₂ hcos_lt
  have hD_le : ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ₂ j.1| ≤
      ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ₁ j.1| := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
    have hj_le : ((j.1 : ℝ) + 1) ≤ r := by
      have : j.1 + 1 ≤ r := j.2
      exact_mod_cast this
    have hρ₂_lt : ρ₂ < Real.pi / ((j.1 : ℝ) + 1) :=
      lt_of_lt_of_le hρ₂r (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hj_le)
    have hρ₁_lt_pi : ρ₁ < Real.pi := hρ₁pi.trans (half_lt_self Real.pi_pos)
    have hρ₂_lt_pi : ρ₂ < Real.pi := hρ₂pi.trans (half_lt_self Real.pi_pos)
    have hm₂ : ((j.1 : ℝ) + 1) * ρ₂ < Real.pi := by
      calc ((j.1 : ℝ) + 1) * ρ₂ < ((j.1 : ℝ) + 1) * (Real.pi / ((j.1 : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hρ₂_lt (by positivity)
        _ = Real.pi := mul_div_cancel₀ _ (by positivity)
    have hpos₂ := Approximation.chebyshevAvgEig_pos (hρ₁0.trans hρ₁₂).le hρ₂_lt_pi hm₂
    have hpos₁ := Approximation.chebyshevAvgEig_pos hρ₁0.le hρ₁_lt_pi
      (lt_trans (mul_lt_mul_of_pos_left hρ₁₂ (by positivity)) hm₂)
    rw [abs_of_pos hpos₂, abs_of_pos hpos₁]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
    · have hsinc₁ : Real.sinc ρ₁ ≠ 0 :=
        (Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos], hρ₁_lt_pi⟩)).ne'
      have hsinc₂ : Real.sinc ρ₂ ≠ 0 :=
        (Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos], hρ₂_lt_pi⟩)).ne'
      simp [hj0, Approximation.chebyshevAvgEig_def, div_self hsinc₁, div_self hsinc₂]
    · exact (strictAntiOn_chebyshevAvgEig hj1
        ⟨hρ₁0.le, (hρ₁₂.trans hρ₂_lt).le⟩ ⟨(hρ₁0.trans hρ₁₂).le, hρ₂_lt.le⟩ hρ₁₂).le
  have hDpos₂ := prod_abs_chebyshevAvgEig_pos hr (hρ₁0.trans hρ₁₂) hρ₂r
  have hVpos₂ : 0 < |(Matrix.vandermonde
      (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ₂) (Real.cos ρ₂) (r - 1))).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
      (Quadrature.injective_scaledGaussLobattoNodes (by linarith) (r - 1)))
  have hmul₁ : |(Matrix.vandermonde
        (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ₂) (Real.cos ρ₂) (r - 1))).det| *
        |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| <
      |(Matrix.vandermonde
        (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ₁) (Real.cos ρ₁) (r - 1))).det| *
        |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| :=
    mul_lt_mul_of_pos_right hV_lt hMBpos
  calc |(Matrix.vandermonde
        (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ₂) (Real.cos ρ₂) (r - 1))).det| *
        |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| *
        ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ₂ j.1|
      < (|(Matrix.vandermonde
          (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ₁) (Real.cos ρ₁) (r - 1))).det| *
          |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det|) *
          ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ₂ j.1| :=
        mul_lt_mul_of_pos_right hmul₁ hDpos₂
    _ ≤ (|(Matrix.vandermonde
          (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ₁) (Real.cos ρ₁) (r - 1))).det| *
          |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det|) *
          ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ₁ j.1| :=
        mul_le_mul_of_nonneg_left hD_le (mul_pos (hVpos₂.trans hV_lt) hMBpos).le

/-- Strict optimality of the nodal GLL limit `\rho = 0`: for every `2 \le r`, `0 < \rho < \pi / r`,
and any basis `B`, the Vandermonde determinant of `arcFeketeSupports` is strictly smaller than the
nodal GLL Vandermonde determinant. -/
theorem abs_det_vandermondeSupport_arcFekete_lt_nodal {r : ℕ} (hr : 2 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ < Real.pi / r) :
    let hρpi : ρ < Real.pi / 2 := lt_of_lt_of_le hρr
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr))
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    let gll : Fin r → ℝ := fun i ↦ Quadrature.gaussLobattoNodes (r - 1) (Fin.rev (e i))
    let hgll : ∀ i, gll i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ Quadrature.gaussLobattoNodes_mem_Icc _ _
    |(vandermondeSupport B (arcFeketeSupports hr hρ0 hρpi)).det| <
      |(vandermondeSupport B (nodeSupports gll hgll)).det| := by
  intro hρpi e gll hgll
  have hr1 : 1 ≤ r := by omega
  have hBpos : 0 < |((chebyshevUBasis hr1).toMatrix B).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((chebyshevUBasis hr1).isUnit_det B))
  have hMBpos : 0 < |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((monomialBasis hr1).isUnit_det (chebyshevUBasis hr1)))
  rw [vandermondeSupport_basis_change (chebyshevUBasis hr1) B,
    vandermondeSupport_basis_change (chebyshevUBasis hr1) B,
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, mul_lt_mul_iff_left₀ hBpos,
    arcFeketeSupports_def,
    det_chebyshevUBasis_arcSupports_eq_det_vandermonde_midpoints hr hρ0 hρpi
      (arcFeketeAngles hr ρ) _ _]
  have hFek_eq := cos_arcFeketeAngles_comp_rev hr hρ0 hρpi
  dsimp only at hFek_eq
  rw [hFek_eq]
  have hnodal_det :
      |(vandermondeSupport (chebyshevUBasis hr1) (nodeSupports gll hgll)).det| =
        |(Matrix.vandermonde (Quadrature.gaussLobattoNodes (r - 1))).det| *
          |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| := by
    rw [vandermondeSupport_basis_change (monomialBasis hr1) (chebyshevUBasis hr1),
      Matrix.det_mul, vandermondeSupport_monomial_nodeSupports, abs_mul]
    congr 1
    let σ : Equiv.Perm (Fin ((r - 1) + 1)) := Fin.revPerm
    have hperm : Matrix.vandermonde (Quadrature.gaussLobattoNodes (r - 1)) =
        (Matrix.vandermonde (gll ∘ e.symm)).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde_apply, gll, σ]
    have hreidx : Matrix.vandermonde (gll ∘ e.symm) =
        (Matrix.vandermonde gll).reindex e e := by
      ext i j
      simp [Matrix.vandermonde_apply, Matrix.reindex_apply, e]
    rw [hperm, Matrix.det_permute σ, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, one_mul, hreidx, Matrix.det_reindex_self]
  rw [hnodal_det]
  have hcos_pos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans hρ0, hρpi⟩
  have hcos_lt_one : Real.cos ρ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hρ0.le, hρpi.le.trans (by linarith [Real.pi_pos])⟩ hρ0
  have hV_lt : |(Matrix.vandermonde
      (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1))).det| <
      |(Matrix.vandermonde (Quadrature.gaussLobattoNodes (r - 1))).det| := by
    have h1 : Quadrature.scaledGaussLobattoNodes (-1) 1 (r - 1) =
        Quadrature.gaussLobattoNodes (r - 1) := by
      funext j
      rw [Quadrature.scaledGaussLobattoNodes_apply]
      ring
    rw [← h1]
    exact abs_det_vandermonde_scaledGaussLobatto_lt hr hcos_pos hcos_lt_one
  have hD_le : ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1| ≤ 1 := by
    calc ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1|
        ≤ ∏ _j : Fin r, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
          have hj_le : ((j.1 : ℝ) + 1) ≤ r := by
            have : j.1 + 1 ≤ r := j.2
            exact_mod_cast this
          have hρ_lt : ρ < Real.pi / ((j.1 : ℝ) + 1) :=
            lt_of_lt_of_le hρr (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hj_le)
          have hρ_lt_pi : ρ < Real.pi := hρpi.trans (half_lt_self Real.pi_pos)
          have hm : ((j.1 : ℝ) + 1) * ρ < Real.pi := by
            calc ((j.1 : ℝ) + 1) * ρ < ((j.1 : ℝ) + 1) * (Real.pi / ((j.1 : ℝ) + 1)) :=
                  mul_lt_mul_of_pos_left hρ_lt (by positivity)
              _ = Real.pi := mul_div_cancel₀ _ (by positivity)
          have hpos := Approximation.chebyshevAvgEig_pos hρ0.le hρ_lt_pi hm
          rw [abs_of_pos hpos]
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
          · have hsinc : Real.sinc ρ ≠ 0 :=
              (Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos], hρ_lt_pi⟩)).ne'
            simp [hj0, Approximation.chebyshevAvgEig_def, div_self hsinc]
          · have hlt := strictAntiOn_chebyshevAvgEig hj1
              ⟨le_rfl, (hρ0.trans hρ_lt).le⟩ ⟨hρ0.le, hρ_lt.le⟩ hρ0
            dsimp only at hlt
            rw [Approximation.chebyshevAvgEig_zero] at hlt
            exact hlt.le
      _ = 1 := by simp
  have hVpos : 0 < |(Matrix.vandermonde
      (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1))).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
      (Quadrature.injective_scaledGaussLobattoNodes (by linarith) (r - 1)))
  calc |(Matrix.vandermonde
        (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1))).det| *
        |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| *
        ∏ j : Fin r, |Approximation.chebyshevAvgEig ρ j.1|
      ≤ (|(Matrix.vandermonde
          (Quadrature.scaledGaussLobattoNodes (-Real.cos ρ) (Real.cos ρ) (r - 1))).det| *
          |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det|) * 1 :=
        mul_le_mul_of_nonneg_left hD_le (mul_pos hVpos hMBpos).le
    _ < |(Matrix.vandermonde (Quadrature.gaussLobattoNodes (r - 1))).det| *
          |((monomialBasis hr1).toMatrix (chebyshevUBasis hr1)).det| := by
        rw [mul_one]
        exact mul_lt_mul_of_pos_right hV_lt hMBpos

/-- Endpoint convergence of class `(C2)` Fekete segments to the nodal GLL points as `\rho \to 0^+`.
-/
theorem tendsto_arcFeketeSupports_endpoints {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    let gll := Quadrature.gaussLobattoNodes (r - 1) (Fin.rev (e i))
    let l : Filter {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} :=
      Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))
    Filter.Tendsto (fun ρ ↦ (arcFeketeSupports hr ρ.2.1 ρ.2.2 i).left) l (nhds gll) ∧
      Filter.Tendsto (fun ρ ↦ (arcFeketeSupports hr ρ.2.1 ρ.2.2 i).right) l (nhds gll) := by
  intro e gll l
  have hval : Filter.Tendsto (Subtype.val : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} → ℝ) l (nhds 0) :=
    (Filter.tendsto_comap).mono_right nhdsWithin_le_nhds
  have hcos : Filter.Tendsto (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦ Real.cos ρ.1)
      l (nhds 1) := by
    simpa [Function.comp_def, Real.cos_zero] using
      Real.continuous_cos.continuousAt.tendsto.comp hval
  have harg : Filter.Tendsto
      (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦
        Quadrature.scaledGaussLobattoNodes (-Real.cos ρ.1) (Real.cos ρ.1) (r - 1) (Fin.rev (e i)))
      l (nhds gll) := by
    have hfun : (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦
        Quadrature.scaledGaussLobattoNodes (-Real.cos ρ.1) (Real.cos ρ.1) (r - 1) (Fin.rev (e i))) =
        fun ρ ↦ Real.cos ρ.1 * gll := by
      funext ρ
      rw [Quadrature.scaledGaussLobattoNodes_apply]
      ring
    rw [hfun]
    simpa [one_mul] using hcos.mul_const gll
  have hang : Filter.Tendsto
      (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦ arcFeketeAngles hr ρ.1 i)
      l (nhds (Real.arccos gll)) :=
    Real.continuous_arccos.continuousAt.tendsto.comp harg
  have hgll_mem : gll ∈ Set.Icc (-1 : ℝ) 1 := Quadrature.gaussLobattoNodes_mem_Icc _ _
  have hcos_arccos : Real.cos (Real.arccos gll) = gll :=
    Real.cos_arccos hgll_mem.1 hgll_mem.2
  refine ⟨?_, ?_⟩
  · have hleft : (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦
        (arcFeketeSupports hr ρ.2.1 ρ.2.2 i).left) =
        fun ρ ↦ Real.cos (arcFeketeAngles hr ρ.1 i + ρ.1) := by
      funext ρ
      rw [arcFeketeSupports_def, arcSupports_left]
    rw [hleft]
    simpa [Function.comp_def, add_zero, hcos_arccos] using
      Real.continuous_cos.continuousAt.tendsto.comp (hang.add hval)
  · have hright : (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦
        (arcFeketeSupports hr ρ.2.1 ρ.2.2 i).right) =
        fun ρ ↦ Real.cos (arcFeketeAngles hr ρ.1 i - ρ.1) := by
      funext ρ
      rw [arcFeketeSupports_def, arcSupports_right]
    rw [hright]
    simpa [Function.comp_def, sub_zero, hcos_arccos] using
      Real.continuous_cos.continuousAt.tendsto.comp (hang.sub hval)

/-- Convergence of the class `(C2)` Fekete Vandermonde determinant to the nodal GLL Vandermonde
determinant as `\rho \to 0^+`. -/
theorem tendsto_abs_det_vandermondeSupport_arcFekete {r : ℕ} (hr : 2 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    let gll : Fin r → ℝ := fun i ↦ Quadrature.gaussLobattoNodes (r - 1) (Fin.rev (e i))
    let hgll : ∀ i, gll i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ Quadrature.gaussLobattoNodes_mem_Icc _ _
    let l : Filter {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} :=
      Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))
    Filter.Tendsto
      (fun ρ ↦ |(vandermondeSupport B (arcFeketeSupports hr ρ.2.1 ρ.2.2)).det|) l
      (nhds |(vandermondeSupport B (nodeSupports gll hgll)).det|) := by
  intro e gll hgll l
  have hleft : ∀ i : Fin r,
      Filter.Tendsto (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦
        (arcFeketeSupports hr ρ.2.1 ρ.2.2 i).left) l (nhds (nodeSupports gll hgll i).left) :=
    fun i ↦ by
      simpa [nodeSupports_apply, Support.node_left, gll, e] using
        (tendsto_arcFeketeSupports_endpoints hr i).1
  have hright : ∀ i : Fin r,
      Filter.Tendsto (fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ < Real.pi / 2} ↦
        (arcFeketeSupports hr ρ.2.1 ρ.2.2 i).right) l (nhds (nodeSupports gll hgll i).right) :=
    fun i ↦ by
      simpa [nodeSupports_apply, Support.node_right, gll, e] using
        (tendsto_arcFeketeSupports_endpoints hr i).2
  have hvdm := tendsto_vandermondeSupport B hleft hright
  exact continuous_abs.continuousAt.tendsto.comp
    ((continuous_id.matrix_det.tendsto _).comp hvdm)

end Papers.arxiv_2403_09378
