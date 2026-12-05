module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. G. Edge, E. Paul, K. H. Madine, D. J.
   Colquitt, T. A. Starkey, G. J. Chaplain, "Discrete Euler-Bernoulli Beam Lattices with Beyond
   Nearest Connections", arXiv:2409.07173 (v1), https://arxiv.org/abs/2409.07173. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2409_07173.BandGapAndGreen

/-!
# Formula Discrepancy Counterexamples (`arXiv:2409.07173v1`)

This module constructs concrete counterexamples on the canonical lattice carriers showing why two
printed intermediate formulas in `ArXiv.tex` (`arXiv:2409.07173v1`)
require the coefficient and exponent repairs documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2409.07173».printedHermiteCoeff0Plus`,
  `Papers.«arxiv-2409.07173».printedHermiteCoeff1Plus`: printed expressions from Eq. (5)
  (`\label{Eq: Coefficients}`, `ArXiv.tex:125–126`).
- `Papers.«arxiv-2409.07173».erratum_eq5_counterexample`: proof that the printed Eq. (5)
  coefficients violate the boundary condition `w(n + p) = W_p` at `p = 1, W₀ = 0, W₁ = 1,
  Θ₀ = Θ₁ = 0`, whereas `beamProfilePlus` satisfies it.
- `Papers.«arxiv-2409.07173».printedCriticalInertia`: printed expression from Eq. (16)
  (`\label{Eq: Band gap}`, `ArXiv.tex:280`).
- `Papers.«arxiv-2409.07173».erratum_eq16_counterexample`: proof that for `P = {1, 3}` and
  physical rotational inertia `μ = 9 / 100 ∈ (0, 1)`, `printedCriticalInertia {1, 3} < μ`
  holds even though `ω₁² < ω₂²`, whereas `μ < criticalRotationalInertia {1, 3}`.

## Source correspondence

- `ArXiv.tex` (`arXiv:2409.07173v1`), Eq. (5)
  (`\label{Eq: Coefficients}`, lines 125–126) and Eq. (16) (`\label{Eq: Band gap}`, line 280).

## Formalization notes

- Both items are documented with full analysis in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_07173

open Polynomial

/-- Printed formula for `C₀,+p` in Eq. (5) (`ArXiv.tex:125`), carrying an extra factor of `6`. -/
noncomputable def printedHermiteCoeff0Plus (p : ℕ) (w0 wp θ0 θp : ℝ) : ℝ :=
  12 * (p : ℝ)⁻¹ ^ 3 * (w0 - wp) + 6 * (p : ℝ)⁻¹ ^ 2 * (θ0 + θp)

theorem printedHermiteCoeff0Plus_def (p : ℕ) (w0 wp θ0 θp : ℝ) :
    printedHermiteCoeff0Plus p w0 wp θ0 θp =
      12 * (p : ℝ)⁻¹ ^ 3 * (w0 - wp) + 6 * (p : ℝ)⁻¹ ^ 2 * (θ0 + θp) := by
  rw [printedHermiteCoeff0Plus]

/-- Printed formula for `C₁,+p` in Eq. (5) (`ArXiv.tex:126`), carrying an extra factor of `2`. -/
noncomputable def printedHermiteCoeff1Plus (p : ℕ) (w0 wp θ0 θp : ℝ) : ℝ :=
  6 * (p : ℝ)⁻¹ ^ 2 * (wp - w0) - 2 * (p : ℝ)⁻¹ * (2 * θ0 + θp)

theorem printedHermiteCoeff1Plus_def (p : ℕ) (w0 wp θ0 θp : ℝ) :
    printedHermiteCoeff1Plus p w0 wp θ0 θp =
      6 * (p : ℝ)⁻¹ ^ 2 * (wp - w0) - 2 * (p : ℝ)⁻¹ * (2 * θ0 + θp) := by
  rw [printedHermiteCoeff1Plus]

/-- Counterexample to Eq. (5) (`\label{Eq: Coefficients}`): for `p = 1` and boundary data
`(W₀, W₁, Θ₀, Θ₁) = (0, 1, 0, 0)`, the printed cubic polynomial evaluates to `-6 ≠ 1` at
`x = 1`, whereas the repaired cubic Hermite interpolant `beamProfilePlus` evaluates to `1`. -/
theorem erratum_eq5_counterexample :
    (beamProfile (printedHermiteCoeff0Plus 1 0 1 0 0)
        (printedHermiteCoeff1Plus 1 0 1 0 0) 0 0).eval (1 : ℝ) ≠ 1 ∧
      (beamProfilePlus 1 0 1 0 0).eval (1 : ℝ) = 1 := by
  constructor
  · simp only [beamProfile_eval, printedHermiteCoeff0Plus_def, printedHermiteCoeff1Plus_def,
      Nat.cast_one]
    norm_num
  · simpa using beamProfilePlus_eval_pos Nat.one_pos 0 1 0 0

/-- Printed band-gap threshold from Eq. (16) (`ArXiv.tex:280`), with `p⁻¹` instead of `p⁻³` in
the denominator. -/
noncomputable def printedCriticalInertia (P : Finset ℕ) : ℝ :=
  (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
      ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹) /
    (12 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹))

theorem printedCriticalInertia_def (P : Finset ℕ) :
    printedCriticalInertia P =
      (1 + (∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹) +
          ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Even p), 3 * (p : ℝ)⁻¹) /
        (12 * (1 + ∑ p ∈ P.filter (fun p ↦ 1 < p ∧ Odd p), (p : ℝ)⁻¹)) := by
  rw [printedCriticalInertia]

/-- Counterexample to Eq. (16) (`\label{Eq: Band gap}`): for `P = {1, 3}` and physical rotational
inertia `μ = 9 / 100 ∈ (0, 1)`, `μ` exceeds `printedCriticalInertia {1, 3} = 1 / 12`, yet
`ω₁² < ω₂²` still holds because `μ < criticalRotationalInertia {1, 3} = 3 / 28`. -/
theorem erratum_eq16_counterexample :
    let P : Finset ℕ := {1, 3}
    let μ : ℝ := 9 / 100
    0 < μ ∧ μ < 1 ∧
      printedCriticalInertia P < μ ∧
      bandEdgeFreqSqOne P < bandEdgeFreqSqTwo P μ ∧
      μ < criticalRotationalInertia P := by
  intro P μ
  have hodd : P.filter (fun p ↦ 1 < p ∧ Odd p) = {3} := by decide
  have heven : P.filter (fun p ↦ 1 < p ∧ Even p) = ∅ := by decide
  rw [printedCriticalInertia_def, bandEdgeFreqSqOne_def, bandEdgeFreqSqTwo_def,
    criticalRotationalInertia_def, hodd, heven]
  simp only [Finset.sum_singleton, Finset.sum_empty, Nat.cast_ofNat]
  norm_num

end Papers.arxiv_2409_07173
