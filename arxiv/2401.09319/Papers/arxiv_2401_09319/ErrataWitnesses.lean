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

public import Papers.arxiv_2401_09319.YamabeSolution

/-!
# Counterexamples for Source Statement Discrepancies

Provides compiling Lean counterexamples on genuine intended-domain Minkowski norms and Euclidean
spaces for the two mathematical discrepancies documented in `README.md#formalization-notes`:

1. **Missing dimension factor `m` in the critical Yamabe solution amplitude**: For `m = 2`, `k = 1`,
   `ε = 1`, `σ₀ = 0`, and standard Euclidean norms `Φ(z) = ‖z‖`, `Ψ(σ) = ‖σ‖` on `ℝ² × ℝ¹`, the
   unscaled formula `yamabeSolutionUnscaled` satisfies `mathscr{L}_{Φ, Ψ}(u)(0, 0) = -4√2` while
   `-u(0, 0)^3 = -2√2`.
2. **Missing factor `2` in Euler's identity for `M²` and the resulting ellipticity bounds**: For
   the standard Euclidean Minkowski norm `M(ξ) = ‖ξ‖` on `ℝ¹` (with `α = β = 1`) at `ξ = e₀`,
   `⟪∇(M²)(ξ), ξ⟫ = 2` whereas `M(ξ)² = 1` and `β² ‖ξ‖² = 1`.

## Main declarations

- `yamabeSolutionUnscaled_origin_eval`, `baouendiGrushinFinsler_yamabeSolutionUnscaled_origin`,
  `not_yamabe_unscaled_formula`.
- `inner_gradient_sq_norm_unit`, `not_inner_gradient_sq_eq_sq`, `not_ellipticity_without_two`.

## Source correspondence (`main.tex`, `arXiv:2401.09319v1`)

- `\label{T:yam}`, `\label{yam}` (lines 431--437, 677): `yamabeSolutionUnscaled_origin_eval`,
  `baouendiGrushinFinsler_yamabeSolutionUnscaled_origin`, `not_yamabe_unscaled_formula`.
- `\label{S:app}` (lines 732 and 736): `inner_gradient_sq_norm_unit`,
  `not_inner_gradient_sq_eq_sq`, `not_ellipticity_without_two`.

## Formalization Notes

- Documents compiling counterexamples on genuine carriers for the two discrepancies listed above;
  the corresponding repaired statements are proved in `YamabeSolution.lean` and `Operators.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2401_09319

/-! ### 1. Counterexample for the Unscaled Yamabe Formula -/

section YamabeCounterexample

/-- Evaluation of the unscaled formula `yamabeSolutionUnscaled` at `(0, 0) ∈ ℝ² × ℝ¹` for
`ε = 1`, `σ₀ = 0`, and standard Euclidean norms: its value is `√2`. -/
theorem yamabeSolutionUnscaled_origin_eval :
    yamabeSolutionUnscaled (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
      (fun σ : EuclideanSpace ℝ (Fin 1) ↦ ‖σ‖) 1 0 (0, 0) = Real.sqrt 2 := by
  rw [yamabeSolutionUnscaled_def, FinslerGeometry.dualNorm_norm, FinslerGeometry.dualNorm_norm]
  norm_num [Real.sqrt_eq_rpow]

/-- Evaluation of `baouendiGrushinFinsler` on `yamabeSolutionUnscaled` at `(0, 0) ∈ ℝ² × ℝ¹` for
`ε = 1`, `σ₀ = 0`, and standard Euclidean norms: its value is `-4 √2`. -/
theorem baouendiGrushinFinsler_yamabeSolutionUnscaled_origin :
    baouendiGrushinFinsler (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
        (fun σ : EuclideanSpace ℝ (Fin 1) ↦ ‖σ‖)
        (yamabeSolutionUnscaled (fun z ↦ ‖z‖) (fun σ ↦ ‖σ‖) 1 0) (0, 0) =
      -4 * Real.sqrt 2 := by
  rw [baouendiGrushinFinsler_yamabeSolutionUnscaled (by omega) (by omega)
    FinslerGeometry.isC2MinkowskiNorm_norm FinslerGeometry.isReversible_norm
    FinslerGeometry.isC2MinkowskiNorm_norm FinslerGeometry.isReversible_norm zero_lt_one 0 (0, 0),
    yamabeSolutionUnscaled_origin_eval]
  have hexp : (((2 : ℕ) : ℝ) + 2 * (((1 : ℕ) : ℝ) + 1)) /
      (((2 : ℕ) : ℝ) + 2 * (((1 : ℕ) : ℝ) - 1)) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  have hsq : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hsq]
  ring

/-- **Counterexample to the Unscaled Yamabe Formula.** On `ℝ² × ℝ¹` equipped with the standard
Euclidean Minkowski norms `Φ(z) = ‖z‖` and `Ψ(σ) = ‖σ‖` and parameters `ε = 1`, `σ₀ = 0`, the
unscaled function `yamabeSolutionUnscaled` fails the critical Yamabe PDE at `(0, 0)`:
`mathscr{L}_{Φ, Ψ}(u)(0, 0) = -4√2 ≠ -2√2 = -u(0, 0)^3`. -/
theorem not_yamabe_unscaled_formula :
    baouendiGrushinFinsler (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
        (fun σ : EuclideanSpace ℝ (Fin 1) ↦ ‖σ‖)
        (yamabeSolutionUnscaled (fun z ↦ ‖z‖) (fun σ ↦ ‖σ‖) 1 0) (0, 0) ≠
      -(yamabeSolutionUnscaled (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
        (fun σ : EuclideanSpace ℝ (Fin 1) ↦ ‖σ‖) 1 0 (0, 0) ^
          ((((2 : ℕ) : ℝ) + 2 * (((1 : ℕ) : ℝ) + 1)) /
            (((2 : ℕ) : ℝ) + 2 * (((1 : ℕ) : ℝ) - 1)))) := by
  rw [baouendiGrushinFinsler_yamabeSolutionUnscaled_origin, yamabeSolutionUnscaled_origin_eval]
  have hexp : (((2 : ℕ) : ℝ) + 2 * (((1 : ℕ) : ℝ) + 1)) /
      (((2 : ℕ) : ℝ) + 2 * (((1 : ℕ) : ℝ) - 1)) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  have hsq : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hsq]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end YamabeCounterexample

/-! ### 2. Counterexample for the Unscaled Euler Identity and Ellipticity Bound -/

section EulerCounterexample

/-- On `ℝ¹` with the standard Euclidean Minkowski norm `M(x) = ‖x‖` at the unit basis vector `e₀`,
`⟪∇(M²)(e₀), e₀⟫ = 2`. -/
theorem inner_gradient_sq_norm_unit :
    ⟪gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) (EuclideanSpace.single 0 1),
      EuclideanSpace.single 0 1⟫ = 2 := by
  rw [FinslerGeometry.isC2MinkowskiNorm_norm.inner_gradient_sq_self]
  simp [PiLp.norm_single]

/-- **Counterexample to `⟪∇(M²)(ξ), ξ⟫ = M(ξ)²`.** For the Euclidean Minkowski norm `M(x) = ‖x‖`
on `ℝ¹` at `ξ = e₀`, `⟪∇(M²)(ξ), ξ⟫ = 2 ≠ 1 = M(ξ)²`. -/
theorem not_inner_gradient_sq_eq_sq :
    ⟪gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) (EuclideanSpace.single 0 1),
      EuclideanSpace.single 0 1⟫ ≠
      ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := by
  rw [inner_gradient_sq_norm_unit]
  simp [PiLp.norm_single]

/-- **Counterexample to `⟪∇(M²)(ξ), ξ⟫ ≤ β² ‖ξ‖²` without the factor of `2`.** For `M(x) = ‖x‖`
on `ℝ¹` (which satisfies `1 * ‖ξ‖ ≤ M(ξ) ≤ 1 * ‖ξ‖`) at `ξ = e₀`, `⟪∇(M²)(ξ), ξ⟫ = 2 > 1`. -/
theorem not_ellipticity_without_two :
    ¬ (⟪gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫ ≤
      (1 : ℝ) ^ 2 * ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2) := by
  rw [inner_gradient_sq_norm_unit]
  simp [PiLp.norm_single]

end EulerCounterexample

end Papers.arxiv_2401_09319
