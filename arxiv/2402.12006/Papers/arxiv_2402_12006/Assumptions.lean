module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Function Spaces, Exponents, and Standing Assumptions for `arXiv:2402.12006`

This module sets up the canonical spatial carrier `ℝ³ = EuclideanSpace ℝ (Fin 3)`, the fractional
Sobolev Hilbert spaces `H^s(ℝ³)` and Bessel potential spaces `L^{t,2}(ℝ³)` built on
`TauCeti.RealFracSobolev`, the critical fractional Sobolev exponent `2^*_s = 6 / (3 - 2s)`,
Hölder conjugate exponent relations for `(H₂)`–`(H₅)`, and the standing potential/nonlinearity
assumptions `(H₁)`–`(H₅)` of Shen, Squassina, and Zeng (`arXiv:2402.12006`, Section 1.2).

## Main declarations

* `Papers.arxiv_2402_12006.R3`: canonical 3-dimensional Euclidean space
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2402_12006.Hs`: real fractional Sobolev Hilbert space `H^s(ℝ³)`.
* `Papers.arxiv_2402_12006.Lt2`: real Bessel function space `L^{t,2}(ℝ³)`.
* `Papers.arxiv_2402_12006.critExp`: critical fractional Sobolev exponent `2^*_s = 6 / (3 - 2s)`.
* `Papers.arxiv_2402_12006.weightExp`, `Papers.arxiv_2402_12006.nonlinExp`: Lebesgue
  integrability exponents `3 / (4s - 3)` and `q₀ = 6 / (6 - q(3 - 2s))`.
* `Papers.arxiv_2402_12006.HasPotentialBounds`, `Papers.arxiv_2402_12006.HasCouplingWeight`,
  `Papers.arxiv_2402_12006.HasSublinearNonlinearity`,
  `Papers.arxiv_2402_12006.HasSubquadraticNegNonlinearity`,
  `Papers.arxiv_2402_12006.HasSuperquadraticPosNonlinearity`: standing assumptions `(H₁)`–`(H₅)`.

## Source correspondence

* `LMX24.tex` (`\subsection{Assumptions and main results}`,
  lines 363–415, and `\subsection*{Notations}`, lines 454–471):
  * Critical exponent `2^*_s := 6 / (3 - 2s)` (line 175): `critExp`.
  * Assumption `(H₁)` (lines 366–367): `HasPotentialBounds` (paired with the spectral-gap predicate
    `HasSpectralGapPotential` in `SpectralSplitting.lean`).
  * Assumption `(H₂)` (lines 368–369): `HasCouplingWeight`.
  * Assumption `(H₃)` (lines 379–380): `HasSublinearNonlinearity`.
  * Assumption `(H₄)` (lines 393–394): `HasSubquadraticNegNonlinearity`.
  * Assumption `(H₅)` (lines 407–409): `HasSuperquadraticPosNonlinearity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Real

namespace TauCeti

/-- Compatibility alias for `PaperLib.RealFracSobolev`. -/
abbrev RealFracSobolev (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) : Type _ :=
  PaperLib.RealFracSobolev E s

/-- Compatibility alias for `PaperLib.RealFracSobolev.critExp`. -/
abbrev RealFracSobolev.critExp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) : ℝ :=
  PaperLib.RealFracSobolev.critExp E s

end TauCeti

namespace Papers.arxiv_2402_12006

/-! ### Spatial Carrier and Function Spaces -/

/-- The 3-dimensional Euclidean space `ℝ³` represented canonically via `EuclideanSpace`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The real fractional Sobolev Hilbert space `H^s(ℝ³)` of order `s : ℝ`. -/
abbrev Hs (s : ℝ) : Type := TauCeti.RealFracSobolev R3 s

/-- The real Bessel function space `L^{t,2}(ℝ³)` of order `t : ℝ`, sharing the underlying
carrier `TauCeti.RealFracSobolev R3 t` and equipped with the Bessel potential inner product
`⟪u.toBessel, v.toBessel⟫_ℂ.re` whose norm is `‖(I - Δ)^{t/2} u‖_{L²(ℝ³)}`. -/
abbrev Lt2 (t : ℝ) : Type := TauCeti.RealFracSobolev R3 t

/-- The Bessel potential inner product `(f, g)_{L^{t,2}} = ((I - Δ)^{t/2} f, (I - Δ)^{t/2} g)_{L²}`
on `Lt2 t`. -/
def besselInner {t : ℝ} (u v : Lt2 t) : ℝ :=
  (⟪u.toBessel, v.toBessel⟫_ℂ).re

/-- Definitional formula for `besselInner`. -/
theorem besselInner_def {t : ℝ} (u v : Lt2 t) :
    besselInner u v = (⟪u.toBessel, v.toBessel⟫_ℂ).re := rfl

/-- The Bessel potential norm `‖u‖_{L^{t,2}(ℝ³)} = ‖(I - Δ)^{t/2} u‖_{L²(ℝ³)}`. -/
def besselNorm {t : ℝ} (u : Lt2 t) : ℝ :=
  ‖u.toBessel‖

/-- Definitional formula for `besselNorm`. -/
theorem besselNorm_def {t : ℝ} (u : Lt2 t) :
    besselNorm u = ‖u.toBessel‖ := rfl

@[simp]
theorem besselInner_self {t : ℝ} (u : Lt2 t) :
    besselInner u u = besselNorm u ^ 2 := by
  rw [besselInner_def, besselNorm_def, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    RCLike.re_to_complex]

@[simp]
theorem besselNorm_nonneg {t : ℝ} (u : Lt2 t) : 0 ≤ besselNorm u :=
  norm_nonneg _

@[simp]
theorem besselNorm_zero {t : ℝ} : besselNorm (0 : Lt2 t) = 0 := by
  rw [besselNorm_def, PaperLib.RealFracSobolev.toBessel_zero, norm_zero]

@[simp]
theorem besselNorm_neg {t : ℝ} (u : Lt2 t) : besselNorm (-u) = besselNorm u := by
  rw [besselNorm_def, PaperLib.RealFracSobolev.toBessel_neg, norm_neg, besselNorm_def]

@[simp]
theorem besselNorm_smul {t : ℝ} (c : ℝ) (u : Lt2 t) : besselNorm (c • u) = |c| * besselNorm u := by
  rw [besselNorm_def, PaperLib.RealFracSobolev.toBessel_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, besselNorm_def]

theorem besselInner_comm {t : ℝ} (u v : Lt2 t) : besselInner u v = besselInner v u := by
  rw [besselInner_def, besselInner_def, ← inner_conj_symm, Complex.conj_re]

theorem besselInner_add_left {t : ℝ} (u₁ u₂ v : Lt2 t) :
    besselInner (u₁ + u₂) v = besselInner u₁ v + besselInner u₂ v := by
  rw [besselInner_def, PaperLib.RealFracSobolev.toBessel_add, inner_add_left, Complex.add_re,
    besselInner_def, besselInner_def]

theorem besselInner_add_right {t : ℝ} (u v₁ v₂ : Lt2 t) :
    besselInner u (v₁ + v₂) = besselInner u v₁ + besselInner u v₂ := by
  rw [besselInner_comm, besselInner_add_left, besselInner_comm u v₁, besselInner_comm u v₂]

theorem besselInner_smul_left {t : ℝ} (c : ℝ) (u v : Lt2 t) :
    besselInner (c • u) v = c * besselInner u v := by
  rw [besselInner_def, PaperLib.RealFracSobolev.toBessel_smul, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul, besselInner_def]

theorem besselInner_smul_right {t : ℝ} (c : ℝ) (u v : Lt2 t) :
    besselInner u (c • v) = c * besselInner u v := by
  rw [besselInner_comm, besselInner_smul_left, besselInner_comm]

theorem abs_besselInner_le {t : ℝ} (u v : Lt2 t) :
    |besselInner u v| ≤ besselNorm u * besselNorm v := by
  rw [besselInner_def, besselNorm_def, besselNorm_def]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-! ### Critical Sobolev Exponent and Hölder Exponents -/

/-- The critical fractional Sobolev exponent `2^*_s = 6 / (3 - 2s)` in `ℝ³`. -/
def critExp (s : ℝ) : ℝ :=
  TauCeti.RealFracSobolev.critExp R3 s

/-- Unfolding lemma for `critExp` in terms of `TauCeti.RealFracSobolev.critExp`. -/
theorem critExp_eq (s : ℝ) :
    critExp s = TauCeti.RealFracSobolev.critExp R3 s := rfl

/-- Definitional formula for `critExp`. -/
theorem critExp_def (s : ℝ) :
    critExp s = 6 / (3 - 2 * s) := by
  rw [critExp, TauCeti.RealFracSobolev.critExp, PaperLib.RealFracSobolev.critExp_def,
    finrank_euclideanSpace_fin]
  norm_num

/-- For `3/4 < s < 1`, `4 < 2^*_s`. -/
theorem four_lt_critExp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) : 4 < critExp s := by
  rw [critExp_def, lt_div_iff₀ (by linarith)]
  linarith

/-- For `3/4 < s < 1`, `2^*_s < 6`. -/
theorem critExp_lt_six {s : ℝ} (hs₁ : s < 1) : critExp s < 6 := by
  rw [critExp_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For `3/4 < s < 1`, `2 < 2^*_s`. -/
theorem two_lt_critExp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) : 2 < critExp s :=
  by linarith [four_lt_critExp hs₀ hs₁]

/-- The integrability exponent `3 / (4s - 3)` for the coupling weight `K` in `(H₂)`. -/
def weightExp (s : ℝ) : ℝ :=
  3 / (4 * s - 3)

/-- Definitional formula for `weightExp`. -/
theorem weightExp_def (s : ℝ) : weightExp s = 3 / (4 * s - 3) := rfl

/-- For `3/4 < s < 1`, `3 < weightExp s`. -/
theorem three_lt_weightExp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) : 3 < weightExp s := by
  rw [weightExp_def, lt_div_iff₀ (by linarith)]
  linarith

/-- Hölder exponent identity `(weightExp s)⁻¹ + 4 * (critExp s)⁻¹ = 1` used in the nonlocal
coupling estimates. -/
theorem inv_weightExp_add_four_inv_critExp (s : ℝ) :
    (weightExp s)⁻¹ + 4 * (critExp s)⁻¹ = 1 := by
  rw [weightExp_def, critExp_def, inv_div, inv_div]
  have h1 : (3 : ℝ) ≠ 0 := by norm_num
  have h2 : (6 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

/-- The integrability exponent `q₀ = 6 / (6 - q(3 - 2s))` for the nonlinearity weight `g` in
`(H₃)`–`(H₅)`. -/
def nonlinExp (s q : ℝ) : ℝ :=
  6 / (6 - q * (3 - 2 * s))

/-- Definitional formula for `nonlinExp`. -/
theorem nonlinExp_def (s q : ℝ) : nonlinExp s q = 6 / (6 - q * (3 - 2 * s)) := rfl

/-- For `3/4 < s < 1` and `1 < q < 2^*_s`, `1 < nonlinExp s q`. -/
theorem one_lt_nonlinExp {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) (hqs : q < critExp s) : 1 < nonlinExp s q := by
  have h32s : 0 < 3 - 2 * s := by linarith
  have hq_bound : q * (3 - 2 * s) < 6 := (lt_div_iff₀ h32s).mp (critExp_def s ▸ hqs)
  rw [nonlinExp_def, lt_div_iff₀ (by linarith)]
  nlinarith

/-- Hölder exponent identity `(nonlinExp s q)⁻¹ + q * (critExp s)⁻¹ = 1` for `∫ g |u|^q`. -/
theorem inv_nonlinExp_add_mul_inv_critExp (s q : ℝ) :
    (nonlinExp s q)⁻¹ + q * (critExp s)⁻¹ = 1 := by
  rw [nonlinExp_def, critExp_def, inv_div, inv_div]
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

/-! ### Standing Assumptions `(H₁)`–`(H₅)` -/

/-- Continuity and boundedness part `V ∈ C⁰(ℝ³) ∩ L^∞(ℝ³)` of assumption `(H₁)`. -/
def HasPotentialBounds (V : R3 → ℝ) : Prop :=
  Continuous V ∧ MemLp V ⊤ volume

/-- Definitional unfolding of `HasPotentialBounds`. -/
theorem hasPotentialBounds_def (V : R3 → ℝ) :
    HasPotentialBounds V ↔ Continuous V ∧ MemLp V ⊤ volume := Iff.rfl

/-- Assumption `(H₂)`: `K ∈ L^{3/(4s-3)}(ℝ³) ∩ L^∞(ℝ³)` and `K(x) > 0` a.e. on `ℝ³`. -/
def HasCouplingWeight (s : ℝ) (K : R3 → ℝ) : Prop :=
  MemLp K (ENNReal.ofReal (weightExp s)) volume ∧ MemLp K ⊤ volume ∧ ∀ᵐ x ∂volume, 0 < K x

/-- Definitional unfolding of `HasCouplingWeight`. -/
theorem hasCouplingWeight_def (s : ℝ) (K : R3 → ℝ) :
    HasCouplingWeight s K ↔
      MemLp K (ENNReal.ofReal (weightExp s)) volume ∧ MemLp K ⊤ volume ∧
        ∀ᵐ x ∂volume, 0 < K x := Iff.rfl

/-- Assumption `(H₃)`: `g ∈ L^{q₀}(ℝ³)` with `q₀ = 6 / (6 - q(3 - 2s))` and `1 < q < 4/3`. -/
def HasSublinearNonlinearity (s q : ℝ) (g : R3 → ℝ) : Prop :=
  1 < q ∧ q < 4 / 3 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume

/-- Definitional unfolding of `HasSublinearNonlinearity`. -/
theorem hasSublinearNonlinearity_def (s q : ℝ) (g : R3 → ℝ) :
    HasSublinearNonlinearity s q g ↔
      1 < q ∧ q < 4 / 3 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume := Iff.rfl

/-- Assumption `(H₄)`: `g ∈ L^{q₀}(ℝ³)` with `g(x) < 0` a.e. on `ℝ³`, `q₀ = 6 / (6 - q(3 - 2s))`,
and `4/3 ≤ q < 2`. -/
def HasSubquadraticNegNonlinearity (s q : ℝ) (g : R3 → ℝ) : Prop :=
  4 / 3 ≤ q ∧ q < 2 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧ ∀ᵐ x ∂volume, g x < 0

/-- Definitional unfolding of `HasSubquadraticNegNonlinearity`. -/
theorem hasSubquadraticNegNonlinearity_def (s q : ℝ) (g : R3 → ℝ) :
    HasSubquadraticNegNonlinearity s q g ↔
      4 / 3 ≤ q ∧ q < 2 ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧
        ∀ᵐ x ∂volume, g x < 0 := Iff.rfl

/-- Assumption `(H₅)`: `g ∈ L^{q₀}(ℝ³)` with `g(x) > 0` a.e. on `ℝ³`, `q₀ = 6 / (6 - q(3 - 2s))`,
and `2 < q < 2^*_s`. -/
def HasSuperquadraticPosNonlinearity (s q : ℝ) (g : R3 → ℝ) : Prop :=
  2 < q ∧ q < critExp s ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧
    ∀ᵐ x ∂volume, 0 < g x

/-- Definitional unfolding of `HasSuperquadraticPosNonlinearity`. -/
theorem hasSuperquadraticPosNonlinearity_def (s q : ℝ) (g : R3 → ℝ) :
    HasSuperquadraticPosNonlinearity s q g ↔
      2 < q ∧ q < critExp s ∧ MemLp g (ENNReal.ofReal (nonlinExp s q)) volume ∧
        ∀ᵐ x ∂volume, 0 < g x := Iff.rfl

/-- Disjunction of the three nonlinearity hypotheses `(H₃)`, `(H₄)`, or `(H₅)`. -/
def HasNonlinearityAssumption (s q : ℝ) (g : R3 → ℝ) : Prop :=
  HasSublinearNonlinearity s q g ∨ HasSubquadraticNegNonlinearity s q g ∨
    HasSuperquadraticPosNonlinearity s q g

/-- Definitional unfolding of `HasNonlinearityAssumption`. -/
theorem hasNonlinearityAssumption_def (s q : ℝ) (g : R3 → ℝ) :
    HasNonlinearityAssumption s q g ↔
      HasSublinearNonlinearity s q g ∨ HasSubquadraticNegNonlinearity s q g ∨
        HasSuperquadraticPosNonlinearity s q g := Iff.rfl

end Papers.arxiv_2402_12006
