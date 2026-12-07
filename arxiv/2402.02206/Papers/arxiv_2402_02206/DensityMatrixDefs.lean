module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v3, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02206.BesselMoments
public import Papers.arxiv_2402_02206.CausalInvLaplace
public import Papers.arxiv_2402_02206.PotentialExpansions

import TauCeti.Analysis.Calculus.Gradient

/-!
# Canonical Semiclassical One-Body Density Matrix and Bloch Definitions

This module defines the shared semiclassical objects of `arXiv:2402.02206v3` across non-symmetric
Cartesian coordinates $(\mathbf{r}, \mathbf{r}')$ and symmetric center-of-mass/relative coordinates
$(\mathbf{R}, \mathbf{s})$ in arbitrary spatial dimension $d$ under standard Lean axioms:

1. **Classical Hamiltonian and Wigner--Kirkwood phase-space weights**: `classicalHamiltonian`,
   `wkWeight1`, `wkWeight2`, and the $d$-dimensional momentum-space Bloch expansion integrals
   `blochC0`, `blochC1`, `blochC2` together with their Cartesian (`blochC0NonSymm`,
   `blochC1NonSymm`, `blochC2NonSymm`) and symmetric (`wkBlochC0Symm`, `wkBlochC1Symm`,
   `wkBlochC2Symm`) specializations.
2. **Non-symmetric Kirzhnits and Wigner--Kirkwood one-body density matrices**: `kodmA0`, `kodmA1`,
   `kodmA2`, `kodmNonSymm`, and the inverse-Laplace terms `wkodmA0NonSymm`, `wkodmA1NonSymm`,
   `wkodmA2NonSymm`, `wkodmNonSymm`.
3. **Symmetrized Kirzhnits terms and the $d$-dimensional Grammaticos--Voros ODM**: `kodmA0Symm`,
   `kodmA1Symm`, `kodmA2Symm`, `kodmSymm`, `gvodm`, and `gvodmCartesian`.

## Main declarations

* `classicalHamiltonian`, `wkWeight1`, `wkWeight2`, `blochC0`, `blochC1`, `blochC2`,
  `blochC0NonSymm`, `blochC1NonSymm`, `blochC2NonSymm`, `wkBlochC0Symm`, `wkBlochC1Symm`,
  `wkBlochC2Symm`.
* `besselPrefactor`, `kodmA0`, `kodmA1`, `kodmA2`, `kodmNonSymm`, `wkodmA0NonSymm`,
  `wkodmA1NonSymm`, `wkodmA2NonSymm`, `wkodmNonSymm`.
* `kodmA0Symm`, `kodmA1Symm`, `kodmA2Symm`, `kodmSymm`, `gvodm`, `gvodmCartesian`,
  `kodmSymm_eq_gvodm`, `gvodm_neg_rel`.

## Source correspondence

* `section_KODM.tex`:
  - `\label{KODM}`, `\label{A2term}`: `kodmNonSymm`, `kodmA0`,
    `kodmA1`, `kodmA2`.
  - `\label{A0term2}`, `\label{A2term2}`: `wkodmA0NonSymm`, `wkodmA1NonSymm`,
    `wkodmA2NonSymm`, `wkodmNonSymm`.
  - `\label{Bloch0term}`, `\label{Bloch2term}`: `blochC0NonSymm`,
    `blochC1NonSymm`, `blochC2NonSymm`.
  - `\label{A0term4}`, `\label{A2term3}`: `kodmA0Symm`, `kodmA1Symm`,
    `kodmA2Symm`, `kodmSymm`.
  - `\label{GVODM}`: `gvodm`, `gvodmCartesian`, `kodmSymm_eq_gvodm`.
* `section_WKODM.tex` & `section_AppendixA.tex`:
  - `\label{wr1}`, `\label{w2}`: `wkWeight1`, `wkWeight2`.
  - `\label{Cr0}`--`\label{Cr2}`, `\label{BC0}`--`\label{BC2}`: `blochC0NonSymm`--`blochC2NonSymm`,
    `wkBlochC0Symm`--`wkBlochC2Symm`.

## Formalization Notes

* Statement discrepancy on `\label{GVODM}` (`section_KODM.tex:145-147`): the boxed formula prints
  $\nabla_{\mathbf{R}}^2 k_F$, $(\nabla_{\mathbf{R}} k_F)^2$, and
  $\nabla_{\mathbf{R}}(\nabla_{\mathbf{R}} k_F \cdot \mathbf{s}/s) \cdot \mathbf{s}/s$ instead of
  the squared-wavenumber derivatives $\nabla_{\mathbf{R}}^2 (k_F^2)$,
  $(\nabla_{\mathbf{R}} k_F^2)^2$, and
  $\nabla_{\mathbf{R}}(\nabla_{\mathbf{R}} k_F^2 \cdot \mathbf{s}/s) \cdot \mathbf{s}/s$ summed
  from `\label{A0term4}`, and `\label{A2term3}`; `gvodm` uses $k_F^2$.
* Statement discrepancy on `\label{Bloch2term}`, `\label{wr2}`:
  the first term of $w_2$ prints $-\frac{\beta^3}{4m}\nabla^2 V$ instead of
  $-\frac{\beta^2}{4m}\nabla^2 V$; `wkWeight2` uses the dimensionally and PDE-consistent exponent
  $\beta^2$.
* Statement discrepancy on `\label{Cr1}`, `\label{BC1}`: the printed prefactor repeats
  $-\frac{\mathrm{i}\beta^2}{2m}$ outside the integral in addition to inside $w_1$; `blochC1` uses
  the true prefactor $\frac{g\hbar}{(2\pi\hbar)^d}$ matching `\label{Bloch1term}` and
  `\label{blochMat5}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open InnerProductSpace Laplacian MeasureTheory
open scoped Gradient RealInnerProductSpace

/-! ### 1. Classical Hamiltonian, Wigner--Kirkwood Weights, and Bloch Integrals -/

/-- One-body classical Hamiltonian $H_{\mathrm{cl}}(\mathbf{x}, \mathbf{p}) =
\frac{\|\mathbf{p}\|^2}{2m} + V(\mathbf{x})$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
def classicalHamiltonian {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p‖ ^ 2 / (2 * m) + V x

theorem classicalHamiltonian_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    classicalHamiltonian m V = fun x p ↦ ‖p‖ ^ 2 / (2 * m) + V x := by rfl

@[simp, grind =]
theorem classicalHamiltonian_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) :
    classicalHamiltonian m V x p = ‖p‖ ^ 2 / (2 * m) + V x := by rfl

/-- Evenness of `classicalHamiltonian` under momentum reflection $\mathbf{p} \mapsto -\mathbf{p}$.
-/
theorem classicalHamiltonian_neg_momentum {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) :
    classicalHamiltonian m V x (-p) = classicalHamiltonian m V x p := by
  simp [classicalHamiltonian_apply]

/-- First-order Wigner--Kirkwood phase-space weight
$w_1(\mathbf{x}, \mathbf{p}; \beta) = -\frac{\mathrm{i}\beta^2}{2m}
\langle \mathbf{p}, \nabla V(\mathbf{x}) \rangle$. -/
def wkWeight1 {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  -(Complex.I * β ^ 2 / (2 * m)) * (⟪p, ∇ V x⟫_ℝ : ℂ)

theorem wkWeight1_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkWeight1 m V = fun x p β ↦ -(Complex.I * β ^ 2 / (2 * m)) * (⟪p, ∇ V x⟫_ℝ : ℂ) := by rfl

@[simp, grind =]
theorem wkWeight1_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkWeight1 m V x p β = -(Complex.I * β ^ 2 / (2 * m)) * (⟪p, ∇ V x⟫_ℝ : ℂ) := by rfl

/-- Second-order Wigner--Kirkwood phase-space weight
$w_2(\mathbf{x}, \mathbf{p}; \beta) = -\frac{\beta^2}{4m}\Delta V(\mathbf{x}) +
\frac{\beta^3}{6m}\|\nabla V(\mathbf{x})\|^2 +
\frac{\beta^3}{6m^2} D^2 V(\mathbf{x})(\mathbf{p}, \mathbf{p}) -
\frac{\beta^4}{8m^2}\langle \mathbf{p}, \nabla V(\mathbf{x})\rangle^2$. -/
def wkWeight2 {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  -(β ^ 2 / (4 * m)) * (Δ V x : ℂ) +
    (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
    (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
    (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2

theorem wkWeight2_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkWeight2 m V = fun x p β ↦
      -(β ^ 2 / (4 * m)) * (Δ V x : ℂ) +
        (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
        (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 := by rfl

@[simp, grind =]
theorem wkWeight2_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkWeight2 m V x p β =
      -(β ^ 2 / (4 * m)) * (Δ V x : ℂ) +
        (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
        (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 := by rfl

/-- Zeroth-order (Thomas--Fermi) Bloch momentum integral
$C_0 = \frac{g}{(2\pi\hbar)^d} \int_{\mathbb{R}^d}
\mathrm{e}^{-\beta H_{\mathrm{cl}}(\mathbf{x}, \mathbf{p}) +
\frac{\mathrm{i}}{\hbar}\langle \mathbf{p}, \mathbf{s}\rangle}\,\mathrm{d}\mathbf{p}$. -/
def blochC0 {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
    ∫ p : EuclideanSpace ℝ (Fin d),
      Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ))

theorem blochC0_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC0 g m ħ V = fun x s β ↦
      ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
            (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem blochC0_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC0 g m ħ V x s β =
      ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
            (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) := by rfl

/-- First-order ($\hbar^1$) Bloch momentum integral
$C_1 = \frac{g\hbar}{(2\pi\hbar)^d} \int_{\mathbb{R}^d}
\mathrm{e}^{-\beta H_{\mathrm{cl}}(\mathbf{x}, \mathbf{p}) +
\frac{\mathrm{i}}{\hbar}\langle \mathbf{p}, \mathbf{s}\rangle}
w_1(\mathbf{x}, \mathbf{p}; \beta)\,\mathrm{d}\mathbf{p}$. -/
def blochC1 {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  ((g * ħ / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
    ∫ p : EuclideanSpace ℝ (Fin d),
      Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
        wkWeight1 m V x p β

theorem blochC1_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC1 g m ħ V = fun x s β ↦
      ((g * ħ / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
              (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
            wkWeight1 m V x p β := by rfl

@[simp, grind =]
theorem blochC1_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC1 g m ħ V x s β =
      ((g * ħ / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
              (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
            wkWeight1 m V x p β := by rfl

/-- Second-order ($\hbar^2$) Bloch momentum integral
$C_2 = \frac{g\hbar^2}{(2\pi\hbar)^d} \int_{\mathbb{R}^d}
\mathrm{e}^{-\beta H_{\mathrm{cl}}(\mathbf{x}, \mathbf{p}) +
\frac{\mathrm{i}}{\hbar}\langle \mathbf{p}, \mathbf{s}\rangle}
w_2(\mathbf{x}, \mathbf{p}; \beta)\,\mathrm{d}\mathbf{p}$. -/
def blochC2 {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
    ∫ p : EuclideanSpace ℝ (Fin d),
      Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
        wkWeight2 m V x p β

theorem blochC2_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC2 g m ħ V = fun x s β ↦
      ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
              (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
            wkWeight2 m V x p β := by rfl

@[simp, grind =]
theorem blochC2_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC2 g m ħ V x s β =
      ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
              (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
            wkWeight2 m V x p β := by rfl

/-- Non-symmetric zeroth-order Bloch matrix $C_0(\mathbf{r}, \mathbf{r}'; \beta)$. -/
def blochC0NonSymm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  blochC0 g m ħ V r (symmRel r r') β

theorem blochC0NonSymm_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC0NonSymm g m ħ V = fun r r' β ↦ blochC0 g m ħ V r (symmRel r r') β := by rfl

@[simp, grind =]
theorem blochC0NonSymm_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC0NonSymm g m ħ V r r' β = blochC0 g m ħ V r (symmRel r r') β := by rfl

/-- Non-symmetric first-order Bloch matrix $C_1(\mathbf{r}, \mathbf{r}'; \beta)$. -/
def blochC1NonSymm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  blochC1 g m ħ V r (symmRel r r') β

theorem blochC1NonSymm_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC1NonSymm g m ħ V = fun r r' β ↦ blochC1 g m ħ V r (symmRel r r') β := by rfl

@[simp, grind =]
theorem blochC1NonSymm_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC1NonSymm g m ħ V r r' β = blochC1 g m ħ V r (symmRel r r') β := by rfl

/-- Non-symmetric second-order Bloch matrix $C_2(\mathbf{r}, \mathbf{r}'; \beta)$. -/
def blochC2NonSymm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  blochC2 g m ħ V r (symmRel r r') β

theorem blochC2NonSymm_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC2NonSymm g m ħ V = fun r r' β ↦ blochC2 g m ħ V r (symmRel r r') β := by rfl

@[simp, grind =]
theorem blochC2NonSymm_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC2NonSymm g m ħ V r r' β = blochC2 g m ħ V r (symmRel r r') β := by rfl

/-- Symmetric-coordinate zeroth-order Bloch matrix $C_0(\mathbf{R}, \mathbf{s}; \beta)$. -/
def wkBlochC0Symm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  blochC0 g m ħ V (leftEndpoint R s) s β

theorem wkBlochC0Symm_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkBlochC0Symm g m ħ V = fun R s β ↦ blochC0 g m ħ V (leftEndpoint R s) s β := by rfl

@[simp, grind =]
theorem wkBlochC0Symm_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkBlochC0Symm g m ħ V R s β = blochC0 g m ħ V (leftEndpoint R s) s β := by rfl

/-- Symmetric-coordinate first-order Bloch matrix $C_1(\mathbf{R}, \mathbf{s}; \beta)$. -/
def wkBlochC1Symm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  blochC1 g m ħ V (leftEndpoint R s) s β

theorem wkBlochC1Symm_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkBlochC1Symm g m ħ V = fun R s β ↦ blochC1 g m ħ V (leftEndpoint R s) s β := by rfl

@[simp, grind =]
theorem wkBlochC1Symm_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkBlochC1Symm g m ħ V R s β = blochC1 g m ħ V (leftEndpoint R s) s β := by rfl

/-- Symmetric-coordinate second-order Bloch matrix $C_2(\mathbf{R}, \mathbf{s}; \beta)$. -/
def wkBlochC2Symm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  blochC2 g m ħ V (leftEndpoint R s) s β

theorem wkBlochC2Symm_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkBlochC2Symm g m ħ V = fun R s β ↦ blochC2 g m ħ V (leftEndpoint R s) s β := by rfl

@[simp, grind =]
theorem wkBlochC2Symm_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkBlochC2Symm g m ħ V R s β = blochC2 g m ħ V (leftEndpoint R s) s β := by rfl

/-! ### 2. Non-Symmetric Kirzhnits and Wigner--Kirkwood One-Body Density Matrices -/

/-- Radial Bessel mode prefactor
$\frac{g k_F^{d - p} z^q}{c (2\pi z)^{d / 2}} J_\nu(z)$ at $z = k_F \|\mathbf{s}\|$ appearing
across the $d$-dimensional Kirzhnits and Grammaticos--Voros expansions. -/
def besselPrefactor (d : ℕ) (p : ℤ) (q : ℕ) (c ν g kF sNorm : ℝ) : ℝ :=
  (g * kF ^ ((d : ℤ) - p) * (kF * sNorm) ^ q /
      (c * (2 * Real.pi * (kF * sNorm)) ^ ((d : ℝ) / 2))) *
    Real.besselJ ν (kF * sNorm)

theorem besselPrefactor_def (d : ℕ) (p : ℤ) (q : ℕ) (c ν g : ℝ) :
    besselPrefactor d p q c ν g = fun kF sNorm ↦
      (g * kF ^ ((d : ℤ) - p) * (kF * sNorm) ^ q /
          (c * (2 * Real.pi * (kF * sNorm)) ^ ((d : ℝ) / 2))) *
        Real.besselJ ν (kF * sNorm) := by rfl

@[simp, grind =]
theorem besselPrefactor_apply (d : ℕ) (p : ℤ) (q : ℕ) (c ν g kF sNorm : ℝ) :
    besselPrefactor d p q c ν g kF sNorm =
      (g * kF ^ ((d : ℤ) - p) * (kF * sNorm) ^ q /
          (c * (2 * Real.pi * (kF * sNorm)) ^ ((d : ℝ) / 2))) *
        Real.besselJ ν (kF * sNorm) := by rfl

/-- Zeroth-order (Thomas--Fermi) term $A_0(\mathbf{r}, \mathbf{r}')$ of the $d$-dimensional
Kirzhnits one-body density matrix in non-symmetric coordinates. -/
def kodmA0 (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g * fermiWavenumber m ħ μ V r ^ d /
      (2 * Real.pi * (fermiWavenumber m ħ μ V r * ‖symmRel r r'‖)) ^ ((d : ℝ) / 2)) *
    Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V r * ‖symmRel r r'‖)

theorem kodmA0_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA0 d g m ħ μ V = fun r r' ↦
      (g * fermiWavenumber m ħ μ V r ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V r * ‖symmRel r r'‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V r * ‖symmRel r r'‖) := by rfl

@[simp, grind =]
theorem kodmA0_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmA0 d g m ħ μ V r r' =
      (g * fermiWavenumber m ħ μ V r ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V r * ‖symmRel r r'‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V r * ‖symmRel r r'‖) := by rfl

/-- First-order ($\hbar^1$) gradient term $A_1(\mathbf{r}, \mathbf{r}')$ of the $d$-dimensional
Kirzhnits one-body density matrix in non-symmetric coordinates. -/
def kodmA1 (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
    ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ

theorem kodmA1_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA1 d g m ħ μ V = fun r r' ↦
      -besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
        ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ := by rfl

@[simp, grind =]
theorem kodmA1_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmA1 d g m ħ μ V r r' =
      -besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
        ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ := by rfl

/-- Second-order ($\hbar^2$) gradient term $A_2(\mathbf{r}, \mathbf{r}')$ of the $d$-dimensional
Kirzhnits one-body density matrix in non-symmetric coordinates. -/
def kodmA2 (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
      Δ (fermiWavenumberSq m ħ μ V) r +
    besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
      ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
    besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
      ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
    besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
      ⟪∇ (fun y ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) y, ‖symmRel y r'‖⁻¹ • symmRel y r'⟫_ℝ) r,
        ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ

theorem kodmA2_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA2 d g m ħ μ V = fun r r' ↦
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          Δ (fermiWavenumberSq m ħ μ V) r +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ⟪∇ (fun y ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) y, ‖symmRel y r'‖⁻¹ • symmRel y r'⟫_ℝ) r,
            ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ := by rfl

@[simp, grind =]
theorem kodmA2_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmA2 d g m ħ μ V r r' =
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          Δ (fermiWavenumberSq m ħ μ V) r +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ⟪∇ (fun y ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) y, ‖symmRel y r'‖⁻¹ • symmRel y r'⟫_ℝ) r,
            ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ := by rfl

/-- Non-symmetric $d$-dimensional Kirzhnits one-body density matrix
$\rho_K(\mathbf{r}, \mathbf{r}') = A_0 + A_1 + A_2$ up to second order in $\hbar$. -/
def kodmNonSymm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  kodmA0 d g m ħ μ V r r' + kodmA1 d g m ħ μ V r r' + kodmA2 d g m ħ μ V r r'

theorem kodmNonSymm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmNonSymm d g m ħ μ V = fun r r' ↦
      kodmA0 d g m ħ μ V r r' + kodmA1 d g m ħ μ V r r' + kodmA2 d g m ħ μ V r r' := by rfl

@[simp, grind =]
theorem kodmNonSymm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmNonSymm d g m ħ μ V r r' =
      kodmA0 d g m ħ μ V r r' + kodmA1 d g m ħ μ V r r' + kodmA2 d g m ħ μ V r r' := by rfl

/-- Zeroth-order non-symmetric Wigner--Kirkwood ODM term
$\mathcal{L}_\mu^{-1}\{C_0(\mathbf{r}, \mathbf{r}'; \beta) / \beta\}$. -/
def wkodmA0NonSymm {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  causalInvLaplace (V r) (fun β ↦ blochC0NonSymm g m ħ V r r' β / β) μ

theorem wkodmA0NonSymm_def {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmA0NonSymm g m ħ μ V = fun r r' ↦
      causalInvLaplace (V r) (fun β ↦ blochC0NonSymm g m ħ V r r' β / β) μ := by rfl

@[simp, grind =]
theorem wkodmA0NonSymm_apply {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    wkodmA0NonSymm g m ħ μ V r r' =
      causalInvLaplace (V r) (fun β ↦ blochC0NonSymm g m ħ V r r' β / β) μ := by rfl

/-- First-order non-symmetric Wigner--Kirkwood ODM term
$\mathcal{L}_\mu^{-1}\{C_1(\mathbf{r}, \mathbf{r}'; \beta) / \beta\}$. -/
def wkodmA1NonSymm {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  causalInvLaplace (V r) (fun β ↦ blochC1NonSymm g m ħ V r r' β / β) μ

theorem wkodmA1NonSymm_def {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmA1NonSymm g m ħ μ V = fun r r' ↦
      causalInvLaplace (V r) (fun β ↦ blochC1NonSymm g m ħ V r r' β / β) μ := by rfl

@[simp, grind =]
theorem wkodmA1NonSymm_apply {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    wkodmA1NonSymm g m ħ μ V r r' =
      causalInvLaplace (V r) (fun β ↦ blochC1NonSymm g m ħ V r r' β / β) μ := by rfl

/-- Second-order non-symmetric Wigner--Kirkwood ODM term
$\mathcal{L}_\mu^{-1}\{C_2(\mathbf{r}, \mathbf{r}'; \beta) / \beta\}$. -/
def wkodmA2NonSymm {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  causalInvLaplace (V r) (fun β ↦ blochC2NonSymm g m ħ V r r' β / β) μ

theorem wkodmA2NonSymm_def {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmA2NonSymm g m ħ μ V = fun r r' ↦
      causalInvLaplace (V r) (fun β ↦ blochC2NonSymm g m ħ V r r' β / β) μ := by rfl

@[simp, grind =]
theorem wkodmA2NonSymm_apply {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    wkodmA2NonSymm g m ħ μ V r r' =
      causalInvLaplace (V r) (fun β ↦ blochC2NonSymm g m ħ V r r' β / β) μ := by rfl

/-- Non-symmetric $d$-dimensional Wigner--Kirkwood one-body density matrix
$\rho_{WK}(\mathbf{r}, \mathbf{r}')$ up to second order in $\hbar$. -/
def wkodmNonSymm {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  wkodmA0NonSymm g m ħ μ V r r' + wkodmA1NonSymm g m ħ μ V r r' + wkodmA2NonSymm g m ħ μ V r r'

theorem wkodmNonSymm_def {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmNonSymm g m ħ μ V = fun r r' ↦
      wkodmA0NonSymm g m ħ μ V r r' + wkodmA1NonSymm g m ħ μ V r r' +
        wkodmA2NonSymm g m ħ μ V r r' := by rfl

@[simp, grind =]
theorem wkodmNonSymm_apply {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    wkodmNonSymm g m ħ μ V r r' =
      wkodmA0NonSymm g m ħ μ V r r' + wkodmA1NonSymm g m ħ μ V r r' +
        wkodmA2NonSymm g m ħ μ V r r' := by rfl

/-! ### 3. Symmetrized Kirzhnits Terms and the $d$-Dimensional Grammaticos--Voros ODM -/

/-- Symmetrized $A_0$ contribution $A_0^{\mathrm{sym}}(\mathbf{R}, \mathbf{s})$ in $(\mathbf{R},
\mathbf{s})$ coordinates up to second order in $\nabla_{\mathbf{R}}$. -/
def kodmA0Symm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g * fermiWavenumber m ħ μ V R ^ d /
      (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
    Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
    besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ +
    besselPrefactor d 4 3 16 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ +
    besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2

theorem kodmA0Symm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA0Symm d g m ħ μ V = fun R s ↦
      (g * fermiWavenumber m ħ μ V R ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
        besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ +
        besselPrefactor d 4 3 16 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 := by rfl

@[simp, grind =]
theorem kodmA0Symm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    kodmA0Symm d g m ħ μ V R s =
      (g * fermiWavenumber m ħ μ V R ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
        besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ +
        besselPrefactor d 4 3 16 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 := by rfl

/-- Symmetrized $A_1$ contribution $A_1^{\mathrm{sym}}(\mathbf{R}, \mathbf{s})$ in $(\mathbf{R},
\mathbf{s})$ coordinates up to second order in $\nabla_{\mathbf{R}}$. -/
def kodmA1Symm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ -
    besselPrefactor d 6 4 16 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 -
    besselPrefactor d 4 3 8 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ

theorem kodmA1Symm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA1Symm d g m ħ μ V = fun R s ↦
      -besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ -
        besselPrefactor d 6 4 16 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 -
        besselPrefactor d 4 3 8 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

@[simp, grind =]
theorem kodmA1Symm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    kodmA1Symm d g m ħ μ V R s =
      -besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ -
        besselPrefactor d 6 4 16 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 -
        besselPrefactor d 4 3 8 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

/-- Symmetrized $A_2$ contribution $A_2^{\mathrm{sym}}(\mathbf{R}, \mathbf{s})$ in $(\mathbf{R},
\mathbf{s})$ coordinates up to second order in $\nabla_{\mathbf{R}}$. -/
def kodmA2Symm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      Δ (fermiWavenumberSq m ħ μ V) R +
    besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
    besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 +
    besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ

theorem kodmA2Symm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA2Symm d g m ħ μ V = fun R s ↦
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          Δ (fermiWavenumberSq m ħ μ V) R +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

@[simp, grind =]
theorem kodmA2Symm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    kodmA2Symm d g m ħ μ V R s =
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          Δ (fermiWavenumberSq m ħ μ V) R +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

/-- Total symmetrized $d$-dimensional Kirzhnits one-body density matrix
$\rho_K^{\mathrm{sym}}(\mathbf{R}, \mathbf{s}) = A_0^{\mathrm{sym}} + A_1^{\mathrm{sym}} +
A_2^{\mathrm{sym}}$. -/
def kodmSymm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  kodmA0Symm d g m ħ μ V R s + kodmA1Symm d g m ħ μ V R s + kodmA2Symm d g m ħ μ V R s

theorem kodmSymm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmSymm d g m ħ μ V = fun R s ↦
      kodmA0Symm d g m ħ μ V R s + kodmA1Symm d g m ħ μ V R s + kodmA2Symm d g m ħ μ V R s := by rfl

@[simp, grind =]
theorem kodmSymm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    kodmSymm d g m ħ μ V R s =
      kodmA0Symm d g m ħ μ V R s + kodmA1Symm d g m ħ μ V R s + kodmA2Symm d g m ħ μ V R s := by rfl

/-- $d$-dimensional Grammaticos--Voros one-body density matrix $\rho_{GV}(\mathbf{R}, \mathbf{s})$
up to second order in $\hbar$ in symmetric coordinates $(\mathbf{R}, \mathbf{s})$. -/
def gvodm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g * fermiWavenumber m ħ μ V R ^ d /
      (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
    Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
    besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      Δ (fermiWavenumberSq m ħ μ V) R +
    besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
    besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ

theorem gvodm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gvodm d g m ħ μ V = fun R s ↦
      (g * fermiWavenumber m ħ μ V R ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
        besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          Δ (fermiWavenumberSq m ħ μ V) R +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

@[simp, grind =]
theorem gvodm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    gvodm d g m ħ μ V R s =
      (g * fermiWavenumber m ħ μ V R ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
        besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          Δ (fermiWavenumberSq m ħ μ V) R +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

/-- Cartesian two-point kernel $\rho_{GV}^{\mathrm{cart}}(\mathbf{r}, \mathbf{r}') =
\rho_{GV}\bigl(\frac{\mathbf{r} + \mathbf{r}'}{2}, \mathbf{r} - \mathbf{r}'\bigr)$ associated with
`gvodm`. -/
def gvodmCartesian (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (gvodm d g m ħ μ V (symmCenter r r') (symmRel r r') : ℂ)

theorem gvodmCartesian_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gvodmCartesian d g m ħ μ V = fun r r' ↦
      (gvodm d g m ħ μ V (symmCenter r r') (symmRel r r') : ℂ) := by rfl

@[simp, grind =]
theorem gvodmCartesian_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    gvodmCartesian d g m ħ μ V r r' =
      (gvodm d g m ħ μ V (symmCenter r r') (symmRel r r') : ℂ) := by rfl

/-- Exact algebraic cancellation $A_0^{\mathrm{sym}} + A_1^{\mathrm{sym}} + A_2^{\mathrm{sym}} =
\rho_{GV}$ in symmetric coordinates $(\mathbf{R}, \mathbf{s})$: the odd-in-$\mathbf{s}$ first-order
terms ($\frac{1}{4} - \frac{1}{4} = 0$) and squared directional-gradient terms
($\frac{1}{32} - \frac{1}{16} + \frac{1}{32} = 0$) cancel identically, while the directional
second-derivative coefficients combine as $\frac{1}{16} - \frac{1}{8} + \frac{1}{12} =
\frac{1}{48}$. -/
theorem kodmSymm_eq_gvodm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    kodmSymm d g m ħ μ V R s = gvodm d g m ħ μ V R s := by
  simp only [kodmSymm_apply, kodmA0Symm_apply, kodmA1Symm_apply, kodmA2Symm_apply, gvodm_apply,
    besselPrefactor_apply]
  ring

/-- Evenness of `gvodm` in the relative coordinate $\mathbf{s} \mapsto -\mathbf{s}$. -/
theorem gvodm_neg_rel (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    gvodm d g m ħ μ V R (-s) = gvodm d g m ħ μ V R s := by
  simp only [gvodm_apply, besselPrefactor_apply, norm_neg, smul_neg]
  congr 2
  have hneg : (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', -(‖s‖⁻¹ • s)⟫_ℝ) =
      -(fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) := by
    funext R'; simp
  rw [hneg, TauCeti.gradient_neg]; simp

/-- Coordinate-change bridge identifying the symmetric Bloch integrals `wkBlochC0Symm`,
`wkBlochC1Symm`, `wkBlochC2Symm` at $(\mathbf{R}, \mathbf{s})$ with the non-symmetric Bloch
integrals evaluated at $(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s})$.
-/
theorem wkBlochCSymm_eq_blochCNonSymm {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkBlochC0Symm g m ħ V R s β = blochC0NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β ∧
      wkBlochC1Symm g m ħ V R s β =
        blochC1NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β ∧
      wkBlochC2Symm g m ħ V R s β =
        blochC2NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β := by
  simp

end Papers.arxiv_2402_02206

end
