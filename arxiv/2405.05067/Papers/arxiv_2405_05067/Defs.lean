module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic
public import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
public import PaperLib.Analysis.Complex.LogarithmicCapacity.WidomFactor
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import PaperLib.Topology.SurfaceMappingClass.CommPolygon
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for `arXiv:2405.05067v1`

Core objects from Hübner and Rubin, *Computing Chebyshev polynomials using the complex Remez
algorithm* (`arXiv:2405.05067v1`), built on canonical carriers under standard Lean axioms:

1. Chebyshev polynomials, Widom factors, Faber polynomials, and coefficient norms:
   `chebyshevPoly`, `chebyshevNorm`, `paperWidomFactor`, `faberPolyOfCoeffs`, `polyCoeffSupNorm`.
2. Geometric compact sets: regular `m`-gons (`regularPolygonVertices`, `regularPolygon`),
   `m`-cusped hypocycloids (`hypocycloid`), circular lunes (`circularLune`, `circularLuneHalf`,
   `circularLuneTwo`), and lemniscates (`lemniscate`, `bernoulliLemniscate`,
   `criticalBernoulliLemniscate`, `criticalLemniscateA`, `criticalRadiusA`,
   `criticalLemniscateB`, `criticalRadiusB`, `polySublevelLemniscate`).
3. Tang's complex Remez algorithm: `tangFunctional`, `tangMatrix`, `tangRhs`,
   `tangTrialApprox`, and `IsAdmissibleTangParams`.
-/

@[expose] public section

namespace Papers.arxiv_2405_05067

open scoped Polynomial

section PolynomialsAndNorms

/-- Unweighted complex Chebyshev polynomial `T_n^E` on `E : Set ℂ`. -/
noncomputable def chebyshevPoly (E : Set ℂ) (n : ℕ) : ℂ[X] :=
  Polynomial.complexWeightedChebyshev (fun _ ↦ 1) E n
@[simp] theorem chebyshevPoly_def (E : Set ℂ) (n : ℕ) :
    chebyshevPoly E n = Polynomial.complexWeightedChebyshev (fun _ ↦ 1) E n := rfl

/-- Unweighted complex Chebyshev constant `‖T_n^E‖_E` on `E : Set ℂ`. -/
noncomputable def chebyshevNorm (E : Set ℂ) (n : ℕ) : ℝ :=
  Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n
@[simp] theorem chebyshevNorm_def (E : Set ℂ) (n : ℕ) :
    chebyshevNorm E n = Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n := rfl

/-- Widom factor `W_n(E) = ‖T_n^E‖_E / Cap(E)^n` of degree `n` on `E : Set ℂ`. -/
noncomputable def paperWidomFactor (n : ℕ) (E : Set ℂ) : ℝ :=
  Complex.widomFactor n E
@[simp] theorem paperWidomFactor_def (n : ℕ) (E : Set ℂ) :
    paperWidomFactor n E = chebyshevNorm E n / (Complex.logCapacity E) ^ n := rfl

/-- Normalized degree-`n` Faber polynomial associated with Laurent coefficients `c`. -/
noncomputable def faberPolyOfCoeffs (c : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  Polynomial.faberPoly c n
@[simp] theorem faberPolyOfCoeffs_def (c : ℕ → ℂ) (n : ℕ) :
    faberPolyOfCoeffs c n = Polynomial.faberPoly c n := rfl

/-- Maximum coefficient modulus `‖P‖_∞ = max_{0 ≤ k ≤ deg P} |a_k|` of `P : ℂ[X]`. -/
noncomputable def polyCoeffSupNorm (P : ℂ[X]) : ℝ :=
  (Finset.range (P.natDegree + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ‖P.coeff k‖
@[simp] theorem polyCoeffSupNorm_def (P : ℂ[X]) :
    polyCoeffSupNorm P =
      (Finset.range (P.natDegree + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ‖P.coeff k‖ := rfl

end PolynomialsAndNorms

section GeometricSets

/-- Vertices `{exp(2π i k / m) | 0 ≤ k < m}` of the regular `m`-gon, reusing
`TopologicalSpace.regularPolyVertex`. -/
noncomputable def regularPolygonVertices (m : ℕ) : Set ℂ :=
  Set.range (TopologicalSpace.regularPolyVertex m)
@[simp] theorem regularPolygonVertices_def (m : ℕ) :
    regularPolygonVertices m =
      Set.range fun k : Fin m ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) :=
  rfl

/-- Filled regular `m`-gon defined as `TopologicalSpace.regularPolygon m`. -/
noncomputable def regularPolygon (m : ℕ) : Set ℂ :=
  TopologicalSpace.regularPolygon m
@[simp] theorem regularPolygon_def (m : ℕ) :
    regularPolygon m = convexHull ℝ (regularPolygonVertices m) := rfl

/-- The `m`-cusped hypocycloid `H_m = {e^{iθ} + e^{-i(m - 1)θ} / (m - 1) : θ ∈ ℝ}`. -/
noncomputable def hypocycloid (m : ℕ) : Set ℂ :=
  Set.range fun θ : ℝ ↦
    Complex.exp (Complex.I * (θ : ℂ)) +
      Complex.exp (-Complex.I * ((m : ℂ) - 1) * (θ : ℂ)) / ((m : ℂ) - 1)
@[simp] theorem hypocycloid_def (m : ℕ) :
    hypocycloid m =
      Set.range fun θ : ℝ ↦
        Complex.exp (Complex.I * (θ : ℂ)) +
          Complex.exp (-Complex.I * ((m : ℂ) - 1) * (θ : ℂ)) / ((m : ℂ) - 1) := rfl

/-- Circular lune `C_α` with vertices `±α` and exterior angle `απ`. -/
noncomputable def circularLune (α : ℝ) : Set ℂ :=
  {z : ℂ | ∃ w : ℂ, ‖w‖ = 1 ∧
    z = (α : ℂ) * ((1 + ((w - 1) / (w + 1)) ^ (α : ℂ)) / (1 - ((w - 1) / (w + 1)) ^ (α : ℂ)))}
@[simp] theorem circularLune_def (α : ℝ) :
    circularLune α =
      {z : ℂ | ∃ w : ℂ, ‖w‖ = 1 ∧
        z = (α : ℂ) *
          ((1 + ((w - 1) / (w + 1)) ^ (α : ℂ)) / (1 - ((w - 1) / (w + 1)) ^ (α : ℂ)))} := rfl

/-- Non-convex circular lune `C_{1/2}` with exterior angle `π / 2`. -/
noncomputable def circularLuneHalf : Set ℂ := circularLune (1 / 2)
@[simp] theorem circularLuneHalf_def : circularLuneHalf = circularLune (1 / 2) := rfl

/-- Degenerate slit limit `C_2 = [-2, 2] ⊂ ℂ` of the circular lune family. -/
def circularLuneTwo : Set ℂ := Complex.ofReal '' Set.Icc (-2 : ℝ) 2
@[simp] theorem circularLuneTwo_def : circularLuneTwo = Complex.ofReal '' Set.Icc (-2 : ℝ) 2 := rfl

/-- Symmetric `m`-fold lemniscate `L_m^r = {z ∈ ℂ : |z^m - 1| = r^m}`. -/
def lemniscate (m : ℕ) (r : ℝ) : Set ℂ := {z : ℂ | ‖z ^ m - 1‖ = r ^ m}
@[simp] theorem lemniscate_def (m : ℕ) (r : ℝ) : lemniscate m r = {z : ℂ | ‖z ^ m - 1‖ = r ^ m} :=
  rfl

/-- Bernoulli-type lemniscate `L^r = L_2^r = {z ∈ ℂ : |z^2 - 1| = r^2}`. -/
def bernoulliLemniscate (r : ℝ) : Set ℂ := lemniscate 2 r
@[simp] theorem bernoulliLemniscate_def (r : ℝ) : bernoulliLemniscate r = lemniscate 2 r := rfl

/-- Critical classical Bernoulli lemniscate `L = L_2^1 = {z ∈ ℂ : |z^2 - 1| = 1}`. -/
def criticalBernoulliLemniscate : Set ℂ := bernoulliLemniscate 1
@[simp] theorem criticalBernoulliLemniscate_def :
    criticalBernoulliLemniscate = bernoulliLemniscate 1 := rfl

/-- Cubic lemniscate family `A^r = {z ∈ ℂ : |z^3 + z + 1| = r}`. -/
def criticalLemniscateA (r : ℝ) : Set ℂ := {z : ℂ | ‖z ^ 3 + z + 1‖ = r}
@[simp] theorem criticalLemniscateA_def (r : ℝ) :
    criticalLemniscateA r = {z : ℂ | ‖z ^ 3 + z + 1‖ = r} := rfl

/-- Critical self-intersection radius `r_3 = √(31 / 27)` for `A^r`. -/
noncomputable def criticalRadiusA : ℝ := Real.sqrt (31 / 27)
@[simp] theorem criticalRadiusA_def : criticalRadiusA = Real.sqrt (31 / 27) := rfl

/-- Quartic lemniscate family `B^r = {z ∈ ℂ : |z^4 - z^2| = r}`. -/
def criticalLemniscateB (r : ℝ) : Set ℂ := {z : ℂ | ‖z ^ 4 - z ^ 2‖ = r}
@[simp] theorem criticalLemniscateB_def (r : ℝ) :
    criticalLemniscateB r = {z : ℂ | ‖z ^ 4 - z ^ 2‖ = r} := rfl

/-- Critical self-intersection radius `r_4 = 1 / 4` for `B^r`. -/
noncomputable def criticalRadiusB : ℝ := 1 / 4
@[simp] theorem criticalRadiusB_def : criticalRadiusB = 1 / 4 := rfl

/-- Filled polynomial sublevel lemniscate `E_P = {z ∈ ℂ : |P(z)| ≤ r}`. -/
def polySublevelLemniscate (P : ℂ[X]) (r : ℝ) : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ r}
@[simp] theorem polySublevelLemniscate_def (P : ℂ[X]) (r : ℝ) :
    polySublevelLemniscate P r = {z : ℂ | ‖P.eval z‖ ≤ r} := rfl

end GeometricSets

section TangRemez

/-- Tang's discrete linear functional `L_{r, α, z}(g) = ∑_{j=0}^n r_j Re(e^{-i α_j} g(z_j))`. -/
noncomputable def tangFunctional {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (g : ℂ → ℂ) : ℝ :=
  ∑ j : Fin (n + 1), r j * (Complex.exp (-Complex.I * (α j : ℂ)) * g (z j)).re
@[simp] theorem tangFunctional_def {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (g : ℂ → ℂ) :
    tangFunctional r α z g =
      ∑ j : Fin (n + 1), r j * (Complex.exp (-Complex.I * (α j : ℂ)) * g (z j)).re := rfl

/-- Tang's `(n + 1) × (n + 1)` linear system matrix `A(z, α)`. -/
noncomputable def tangMatrix {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 = 0 then 1
    else (Complex.exp (-Complex.I * (α j : ℂ)) * φ ⟨i.1 - 1, by omega⟩ (z j)).re
@[simp] theorem tangMatrix_def {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) :
    tangMatrix φ z α =
      Matrix.of fun i j ↦
        if h : i.1 = 0 then 1
        else (Complex.exp (-Complex.I * (α j : ℂ)) * φ ⟨i.1 - 1, by omega⟩ (z j)).re := rfl
@[simp] theorem tangMatrix_apply {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    tangMatrix φ z α i j =
      if h : i.1 = 0 then 1
      else (Complex.exp (-Complex.I * (α j : ℂ)) * φ ⟨i.1 - 1, by omega⟩ (z j)).re := rfl

/-- Tang's right-hand side vector `c_f(z, α)_j = Re(e^{-i α_j} f(z_j))`. -/
noncomputable def tangRhs {n : ℕ} (f : ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ (Complex.exp (-Complex.I * (α j : ℂ)) * f (z j)).re
theorem tangRhs_def {n : ℕ} (f : ℂ → ℂ) (z : Fin (n + 1) → ℂ) (α : Fin (n + 1) → ℝ) :
    tangRhs f z α = fun j ↦ (Complex.exp (-Complex.I * (α j : ℂ)) * f (z j)).re := rfl
@[simp] theorem tangRhs_apply {n : ℕ} (f : ℂ → ℂ) (z : Fin (n + 1) → ℂ) (α : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    tangRhs f z α j = (Complex.exp (-Complex.I * (α j : ℂ)) * f (z j)).re := rfl

/-- Real-linear trial approximant `∑_{k=0}^{n-1} λ_k φ_k(z)` in Tang's algorithm. -/
noncomputable def tangTrialApprox {n : ℕ} (φ : Fin n → ℂ → ℂ) (lam : Fin n → ℝ)
    (z : ℂ) : ℂ :=
  ∑ k : Fin n, (lam k : ℂ) * φ k z
@[simp] theorem tangTrialApprox_def {n : ℕ} (φ : Fin n → ℂ → ℂ) (lam : Fin n → ℝ) (z : ℂ) :
    tangTrialApprox φ lam z = ∑ k : Fin n, (lam k : ℂ) * φ k z := rfl

/-- Admissibility conditions on `(r, α, z)` in Tang's complex Remez algorithm. -/
def IsAdmissibleTangParams {n : ℕ} (E : Set ℂ) (φ : Fin n → ℂ → ℂ)
    (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ) : Prop :=
  (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧ (∀ j, z j ∈ E) ∧
    (∀ k : Fin n, tangFunctional r α z (φ k) = 0)
@[simp] theorem isAdmissibleTangParams_def {n : ℕ} (E : Set ℂ) (φ : Fin n → ℂ → ℂ)
    (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ) :
    IsAdmissibleTangParams E φ r α z ↔
      (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧ (∀ j, z j ∈ E) ∧
        (∀ k : Fin n, tangFunctional r α z (φ k) = 0) := Iff.rfl

end TangRemez

end Papers.arxiv_2405_05067
