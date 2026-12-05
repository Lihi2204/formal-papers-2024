module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_00724.FourierCosine

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Fourier–Galerkin System and Mode Specialization (`arXiv:2411.00724`)

This module formalizes the pointwise substitution of truncated Fourier cosine expansions into
the stationary competition-chemotaxis PDE, the chemical mode reduction, the `M = 0` algebraic
system, and the Galerkin simultaneous residual equations from Section 4 of Bucur–Vasiev
(`arXiv:2411.00724v1`):

1. **Analytical Fourier series system and `M = 0` / chemical reduction**:
   - `chemotaxisSpatial₁_cosineSeries`, `chemotaxisSpatial₂_cosineSeries`,
     `chemotaxisSpatial₃_cosineSeries`: exact trigonometric evaluation of the stationary PDE
     operators Eq. `\eqref{Fseriessystem}` on the `M`-term cosine ansatz (`k = π / L`).
   - `chemicalFourierCoeff` and `chemotaxisSpatial₃_cosineSeries_eq_zero_iff`: reduction of the
     chemical PDE `c'' + v - c = 0` to `βᵢ = γᵢ / (1 + (i * k) ^ 2)` (`\eqref{bigi}`) on `(0, L)`.
   - `zeroModeStationaryCond` (`M = 0` system `\eqref{a0b0g0system}`): equivalence with the
     spatially constant stationary PDE and exhaustive classification of its four roots
     (`zeroModeStationaryCond_iff_steadyState`).

2. **Cosine Galerkin residual equations `\eqref{Fsimeqs_twosp}` (`M > 0`)**:
   - `galerkinMode₀₁`, `galerkinMode₀₂`: `cos(0)` mode balance equations (`m = 0`).
   - `galerkinMode₁`, `galerkinMode₂`: general mode-`m` (`1 ≤ m ≤ M`) balance equations after
     substituting `βᵢ = γᵢ / (1 + (i * k) ^ 2)`, together with explicit `m = 1` and `m = 2`
     specializations matching Eq. `\eqref{Fsimeqs_twosp}` (`galerkinMode₁_one`,
     `galerkinMode₂_one`, `galerkinMode₁_two`, `galerkinMode₂_two`).

## Main declarations

* `Papers.arxiv_2411_00724.chemicalFourierCoeff`,
  `Papers.arxiv_2411_00724.chemicalFourierCoeff_def`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₃_cosineSeries`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₃_cosineSeries_eq_zero_iff`,
  `Papers.arxiv_2411_00724.zeroModeStationaryCond`,
  `Papers.arxiv_2411_00724.zeroModeStationaryCond_def`,
  `Papers.arxiv_2411_00724.zeroModeStationaryCond_iff_steadyState`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₂_cosineSeries`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₁_cosineSeries`.
* `Papers.arxiv_2411_00724.galerkinMode₀₁`, `Papers.arxiv_2411_00724.galerkinMode₀₁_def`,
  `Papers.arxiv_2411_00724.galerkinMode₀₂`, `Papers.arxiv_2411_00724.galerkinMode₀₂_def`,
  `Papers.arxiv_2411_00724.galerkinMode₁`, `Papers.arxiv_2411_00724.galerkinMode₁_def`,
  `Papers.arxiv_2411_00724.galerkinMode₂`, `Papers.arxiv_2411_00724.galerkinMode₂_def`,
  `Papers.arxiv_2411_00724.galerkinMode₁_one`, `Papers.arxiv_2411_00724.galerkinMode₂_one`,
  `Papers.arxiv_2411_00724.galerkinMode₁_two`, `Papers.arxiv_2411_00724.galerkinMode₂_two`.

## Source correspondence

Read against `manuscript_arxiv.tex` (`arXiv:2411.00724v1`):
- Section 4, Eqs. `\eqref{Fseriessystem}`, `\eqref{a0b0g0system}`, `\eqref{bigi}`,
  `\eqref{Fsimeqs_twosp}` (lines 400–445): `chemotaxisSpatial₁_cosineSeries`,
  `chemotaxisSpatial₂_cosineSeries`, `chemotaxisSpatial₃_cosineSeries`, `chemicalFourierCoeff`,
  `chemotaxisSpatial₃_cosineSeries_eq_zero_iff`, `zeroModeStationaryCond`,
  `zeroModeStationaryCond_iff_steadyState`, `galerkinMode₀₁`, `galerkinMode₀₂`, `galerkinMode₁`,
  `galerkinMode₂`, `galerkinMode₁_one`, `galerkinMode₂_one`, `galerkinMode₁_two`,
  `galerkinMode₂_two`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2411_00724/GalerkinErrata.lean` for
compiling counterexamples separating the exact PDE-projected modes from printed typographical
discrepancies in Eq. `\eqref{Fsimeqs_twosp}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open MeasureTheory intervalIntegral

/-! ### 1. PDE Evaluation on Cosine Expansions and `M = 0` / Chemical Reduction -/

/-- Chemical Fourier coefficient formula Eq. `\eqref{bigi}`:
`β_i = γ_i / (1 + (i * (π / L)) ^ 2)`. -/
def chemicalFourierCoeff (L : ℝ) (γ : ℕ → ℝ) (i : ℕ) : ℝ :=
  γ i / (1 + ((i : ℝ) * (Real.pi / L)) ^ 2)

/-- Definitional unfolding of `chemicalFourierCoeff`. -/
theorem chemicalFourierCoeff_def (L : ℝ) (γ : ℕ → ℝ) (i : ℕ) :
    chemicalFourierCoeff L γ i = γ i / (1 + ((i : ℝ) * (Real.pi / L)) ^ 2) :=
  rfl

/-- Exact evaluation of `chemotaxisSpatial₃` on truncated cosine expansions Eq.
`\eqref{Fseriessystem}` (third equation). -/
theorem chemotaxisSpatial₃_cosineSeries (L : ℝ) (M : ℕ) (γ β : ℕ → ℝ) (x : ℝ) :
    chemotaxisSpatial₃ (cosineSeries L M γ) (cosineSeries L M β) x =
      ∑ i ∈ Finset.range (M + 1),
        (γ i - (1 + ((i : ℝ) * (Real.pi / L)) ^ 2) * β i) *
          Real.cos ((i : ℝ) * (Real.pi / L) * x) := by
  rw [chemotaxisSpatial₃_def, deriv_deriv_cosineSeries, cosineSeries_def, cosineSeries_def]
  rw [neg_eq_neg_one_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Chemical mode reduction `\eqref{bigi}`**: for `0 < L`, `chemotaxisSpatial₃` vanishes on
`(0, L)` for the `M`-term cosine series `(v, c)` if and only if
`β i = chemicalFourierCoeff L γ i` for every `0 ≤ i ≤ M`. -/
theorem chemotaxisSpatial₃_cosineSeries_eq_zero_iff {L : ℝ} (hL : 0 < L) (M : ℕ)
    (γ β : ℕ → ℝ) :
    (∀ x ∈ Set.Ioo 0 L, chemotaxisSpatial₃ (cosineSeries L M γ) (cosineSeries L M β) x = 0) ↔
      ∀ i ≤ M, β i = chemicalFourierCoeff L γ i := by
  constructor
  · intro hzero i hi
    let res : ℕ → ℝ := fun j ↦ γ j - (1 + ((j : ℝ) * (Real.pi / L)) ^ 2) * β j
    have hvanish_Ioo : ∀ x ∈ Set.Ioo 0 L, cosineSeries L M res x = 0 := by
      intro x hx
      simpa [cosineSeries_def, res, chemotaxisSpatial₃_cosineSeries] using hzero x hx
    have hint_eq : ∀ g : ℝ → ℝ, (∀ x ∈ Set.Ioo 0 L, g x = 0) →
        ∫ x in (0 : ℝ)..L, g x = 0 := by
      intro g hg
      rw [intervalIntegral.integral_of_le hL.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero hg
    have hres_zero : res i = 0 := by
      by_cases hi0 : i = 0
      · subst hi0
        have hrec := cosineCoeff₀_cosineSeries hL.ne' M res
        rw [cosineCoeff₀_def, hint_eq _ hvanish_Ioo, mul_zero] at hrec
        exact hrec.symm
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        have hrec := cosineCoeff_cosineSeries hL.ne' M i hipos res
        simp only [hi, ↓reduceIte] at hrec
        rw [cosineCoeff_def] at hrec
        have hint0 : ∫ x in (0 : ℝ)..L,
            cosineSeries L M res x * Real.cos ((i : ℝ) * Real.pi * x / L) = 0 :=
          hint_eq _ fun x hx ↦ by rw [hvanish_Ioo x hx, zero_mul]
        rw [hint0, mul_zero] at hrec
        exact hrec.symm
    have hpos : 0 < 1 + ((i : ℝ) * (Real.pi / L)) ^ 2 := by positivity
    rw [chemicalFourierCoeff_def]
    dsimp [res] at hres_zero
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  · intro hbeta x _
    rw [chemotaxisSpatial₃_cosineSeries]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : 0 < 1 + ((i : ℝ) * (Real.pi / L)) ^ 2 := by positivity
    rw [hbeta i hiM, chemicalFourierCoeff_def, mul_div_cancel₀ _ hpos.ne', sub_self, zero_mul]

/-- The `M = 0` algebraic truncation system Eq. `\eqref{a0b0g0system}` of the stationary PDE. -/
def zeroModeStationaryCond (r₁ r₂ b₁ b₂ α₀ γ₀ β₀ : ℝ) : Prop :=
  r₁ * α₀ * (1 - α₀ - b₁ * γ₀) = 0 ∧
  r₂ * γ₀ * (1 - γ₀ - b₂ * α₀) = 0 ∧
  γ₀ - β₀ = 0

/-- Definitional unfolding of `zeroModeStationaryCond`. -/
theorem zeroModeStationaryCond_def (r₁ r₂ b₁ b₂ α₀ γ₀ β₀ : ℝ) :
    zeroModeStationaryCond r₁ r₂ b₁ b₂ α₀ γ₀ β₀ =
      (r₁ * α₀ * (1 - α₀ - b₁ * γ₀) = 0 ∧
       r₂ * γ₀ * (1 - γ₀ - b₂ * α₀) = 0 ∧
       γ₀ - β₀ = 0) :=
  rfl

/-- Characterization of solutions to `zeroModeStationaryCond` (`\eqref{a0b0g0system}`):
for `r₁ ≠ 0`, `r₂ ≠ 0`, and `b₁ * b₂ ≠ 1`, the solutions are precisely the four homogeneous
steady states `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 1)`, and
`(coexU b₁ b₂, coexV b₁ b₂, coexV b₁ b₂)`. -/
theorem zeroModeStationaryCond_iff_steadyState {r₁ r₂ b₁ b₂ α₀ γ₀ β₀ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hb : b₁ * b₂ ≠ 1) :
    zeroModeStationaryCond r₁ r₂ b₁ b₂ α₀ γ₀ β₀ ↔
      (α₀, γ₀, β₀) = (0, 0, 0) ∨ (α₀, γ₀, β₀) = (1, 0, 0) ∨
        (α₀, γ₀, β₀) = (0, 1, 1) ∨
        (α₀, γ₀, β₀) = (coexU b₁ b₂, coexV b₁ b₂, coexV b₁ b₂) := by
  rw [← isStationaryChemotaxis_const_iff (D₁ := 1) (D₂ := 1) (χ := 0) one_pos hr₁ hr₂ hb,
    isStationaryChemotaxis_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨one_pos, ⟨contDiff_const, contDiff_const, contDiff_const⟩,
      fun _ _ ↦ ?_, ⟨hasNeumannBC_const 1 α₀, hasNeumannBC_const 1 γ₀, hasNeumannBC_const 1 β₀⟩⟩
    rw [chemotaxisSpatial₁_const, chemotaxisSpatial₂_const, chemotaxisSpatial₃_const]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨_, _, hpde, _⟩
    obtain ⟨h1, h2, h3⟩ := hpde (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [chemotaxisSpatial₁_const] at h1
    rw [chemotaxisSpatial₂_const] at h2
    rw [chemotaxisSpatial₃_const] at h3
    exact ⟨h1, h2, h3⟩

/-- Pointwise evaluation of the stationary reaction-diffusion operator `chemotaxisSpatial₂` on
`cosineSeries` expansions Eq. `\eqref{Fseriessystem}` (second equation). -/
theorem chemotaxisSpatial₂_cosineSeries (D₂ r₂ b₂ L : ℝ) (M : ℕ) (α γ : ℕ → ℝ) (x : ℝ) :
    chemotaxisSpatial₂ D₂ r₂ b₂ (cosineSeries L M α) (cosineSeries L M γ) x =
      -D₂ * (∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * (Real.pi / L)) ^ 2 * γ i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) +
        r₂ * (cosineSeries L M γ x) *
          (1 - cosineSeries L M γ x - b₂ * cosineSeries L M α x) := by
  rw [chemotaxisSpatial₂_def, deriv_deriv_cosineSeries]
  ring

/-- Pointwise evaluation of the stationary chemotaxis-diffusion-reaction operator
`chemotaxisSpatial₁` on `cosineSeries` expansions Eq. `\eqref{Fseriessystem}` (first equation). -/
theorem chemotaxisSpatial₁_cosineSeries (D₁ χ r₁ b₁ L : ℝ) (M : ℕ) (α γ β : ℕ → ℝ) (x : ℝ) :
    chemotaxisSpatial₁ D₁ χ r₁ b₁
        (cosineSeries L M α) (cosineSeries L M γ) (cosineSeries L M β) x =
      -D₁ * (∑ i ∈ Finset.range (M + 1),
          ((i : ℝ) * (Real.pi / L)) ^ 2 * α i * Real.cos ((i : ℝ) * (Real.pi / L) * x)) +
        χ * deriv (fun y ↦ cosineSeries L M α y *
          (∑ i ∈ Finset.range (M + 1),
            (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y))) x +
        r₁ * (cosineSeries L M α x) *
          (1 - cosineSeries L M α x - b₁ * cosineSeries L M γ x) := by
  rw [chemotaxisSpatial₁_def, deriv_deriv_cosineSeries]
  have hderiv : (fun y ↦ cosineSeries L M α y * deriv (cosineSeries L M β) y) =
      fun y ↦ -(cosineSeries L M α y * ∑ i ∈ Finset.range (M + 1),
        (i : ℝ) * (Real.pi / L) * β i * Real.sin ((i : ℝ) * (Real.pi / L) * y)) := by
    funext y
    rw [deriv_cosineSeries]
    ring
  rw [hderiv]
  change D₁ * -∑ i ∈ Finset.range (M + 1),
      (↑i * (Real.pi / L)) ^ 2 * α i * Real.cos (↑i * (Real.pi / L) * x) -
    χ * deriv (-fun y ↦ cosineSeries L M α y *
      ∑ i ∈ Finset.range (M + 1), ↑i * (Real.pi / L) * β i * Real.sin (↑i * (Real.pi / L) * y)) x +
    r₁ * cosineSeries L M α x * (1 - cosineSeries L M α x - b₁ * cosineSeries L M γ x) = _
  rw [deriv.neg]
  ring

/-! ### 2. Exact Cosine Galerkin Residual Equations (`\eqref{Fsimeqs_twosp}`) -/

/-- Zero-mode (`cos(0)`) residual for the first species Eq. `\eqref{Fsimeqs_twosp}`:
`α₀ - α₀^2 - ∑_{i=1}^M αᵢ^2 / 2 - b₁ (α₀ γ₀ + ∑_{i=1}^M αᵢ γᵢ / 2)`. -/
def galerkinMode₀₁ (b₁ : ℝ) (M : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  α 0 - α 0 ^ 2 - (∑ i ∈ Finset.Ico 1 (M + 1), α i ^ 2 / 2) -
    b₁ * (α 0 * γ 0 + ∑ i ∈ Finset.Ico 1 (M + 1), α i * γ i / 2)

/-- Definitional unfolding of `galerkinMode₀₁`. -/
theorem galerkinMode₀₁_def (b₁ : ℝ) (M : ℕ) (α γ : ℕ → ℝ) :
    galerkinMode₀₁ b₁ M α γ =
      α 0 - α 0 ^ 2 - (∑ i ∈ Finset.Ico 1 (M + 1), α i ^ 2 / 2) -
        b₁ * (α 0 * γ 0 + ∑ i ∈ Finset.Ico 1 (M + 1), α i * γ i / 2) :=
  rfl

/-- Zero-mode (`cos(0)`) residual for the second species Eq. `\eqref{Fsimeqs_twosp}`:
`γ₀ - γ₀^2 - ∑_{i=1}^M γᵢ^2 / 2 - b₂ (α₀ γ₀ + ∑_{i=1}^M αᵢ γᵢ / 2)`. -/
def galerkinMode₀₂ (b₂ : ℝ) (M : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  γ 0 - γ 0 ^ 2 - (∑ i ∈ Finset.Ico 1 (M + 1), γ i ^ 2 / 2) -
    b₂ * (α 0 * γ 0 + ∑ i ∈ Finset.Ico 1 (M + 1), α i * γ i / 2)

/-- Definitional unfolding of `galerkinMode₀₂`. -/
theorem galerkinMode₀₂_def (b₂ : ℝ) (M : ℕ) (α γ : ℕ → ℝ) :
    galerkinMode₀₂ b₂ M α γ =
      γ 0 - γ 0 ^ 2 - (∑ i ∈ Finset.Ico 1 (M + 1), γ i ^ 2 / 2) -
        b₂ * (α 0 * γ 0 + ∑ i ∈ Finset.Ico 1 (M + 1), α i * γ i / 2) :=
  rfl

/-- Positive-mode (`cos(m * k * x)`, `1 ≤ m ≤ M`) Galerkin residual for the first species
after substituting `βᵢ = chemicalFourierCoeff L γ i` (`k = π / L`). For `m = 1` and `m = 2`,
this specializes to the first-species equations of `\eqref{Fsimeqs_twosp}` (with the exact
product-to-sum chemotaxis and `r₁` coefficients). -/
def galerkinMode₁ (D₁ χ r₁ b₁ L : ℝ) (M m : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  -((m : ℝ) ^ 2) * D₁ * α m * (Real.pi / L) ^ 2 +
    χ * (Real.pi / L) ^ 2 *
      ((m : ℝ) ^ 2 * α 0 * chemicalFourierCoeff L γ m +
        ((m : ℝ) / 2) *
          ∑ i ∈ Finset.Ico 1 m, (m - i : ℕ) * α i * chemicalFourierCoeff L γ (m - i) +
        ((m : ℝ) / 2) *
          ∑ i ∈ Finset.Ico 1 (M + 1 - m), (i + m : ℕ) * α i * chemicalFourierCoeff L γ (i + m) -
        ((m : ℝ) / 2) *
          ∑ i ∈ Finset.Ico (m + 1) (M + 1), (i - m : ℕ) * α i * chemicalFourierCoeff L γ (i - m)) -
    r₁ * b₁ *
      (α 0 * γ m + α m * γ 0 +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i)) +
    r₁ *
      (α m - 2 * α 0 * α m -
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * α (m - i) -
        ∑ i ∈ Finset.Ico 1 (M + 1 - m), α i * α (i + m))

/-- Definitional unfolding of `galerkinMode₁`. -/
theorem galerkinMode₁_def (D₁ χ r₁ b₁ L : ℝ) (M m : ℕ) (α γ : ℕ → ℝ) :
    galerkinMode₁ D₁ χ r₁ b₁ L M m α γ =
      -((m : ℝ) ^ 2) * D₁ * α m * (Real.pi / L) ^ 2 +
        χ * (Real.pi / L) ^ 2 *
          ((m : ℝ) ^ 2 * α 0 * chemicalFourierCoeff L γ m +
            ((m : ℝ) / 2) *
              ∑ i ∈ Finset.Ico 1 m, (m - i : ℕ) * α i * chemicalFourierCoeff L γ (m - i) +
            ((m : ℝ) / 2) *
              ∑ i ∈ Finset.Ico 1 (M + 1 - m), (i + m : ℕ) * α i * chemicalFourierCoeff L γ (i + m) -
            ((m : ℝ) / 2) *
              ∑ i ∈ Finset.Ico (m + 1) (M + 1),
                (i - m : ℕ) * α i * chemicalFourierCoeff L γ (i - m)) -
        r₁ * b₁ *
          (α 0 * γ m + α m * γ 0 +
            (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) +
            (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i)) +
        r₁ *
          (α m - 2 * α 0 * α m -
            (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * α (m - i) -
            ∑ i ∈ Finset.Ico 1 (M + 1 - m), α i * α (i + m)) :=
  rfl

/-- Positive-mode (`cos(m * k * x)`, `1 ≤ m ≤ M`) Galerkin residual for the second species
(`k = π / L`). For `m = 1` and `m = 2`, this specializes to the second-species equations of
`\eqref{Fsimeqs_twosp}`. -/
def galerkinMode₂ (D₂ r₂ b₂ L : ℝ) (M m : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  -((m : ℝ) ^ 2) * D₂ * γ m * (Real.pi / L) ^ 2 -
    r₂ * b₂ *
      (α 0 * γ m + α m * γ 0 +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) +
        (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i)) +
    r₂ *
      (γ m - 2 * γ 0 * γ m -
        (1 / 2) * ∑ i ∈ Finset.Ico 1 m, γ i * γ (m - i) -
        ∑ i ∈ Finset.Ico 1 (M + 1 - m), γ i * γ (i + m))

/-- Definitional unfolding of `galerkinMode₂`. -/
theorem galerkinMode₂_def (D₂ r₂ b₂ L : ℝ) (M m : ℕ) (α γ : ℕ → ℝ) :
    galerkinMode₂ D₂ r₂ b₂ L M m α γ =
      -((m : ℝ) ^ 2) * D₂ * γ m * (Real.pi / L) ^ 2 -
        r₂ * b₂ *
          (α 0 * γ m + α m * γ 0 +
            (1 / 2) * ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) +
            (1 / 2) * ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i)) +
        r₂ *
          (γ m - 2 * γ 0 * γ m -
            (1 / 2) * ∑ i ∈ Finset.Ico 1 m, γ i * γ (m - i) -
            ∑ i ∈ Finset.Ico 1 (M + 1 - m), γ i * γ (i + m)) :=
  rfl

/-- Specialization of `galerkinMode₁` to `m = 1` (`1 ≤ M`), matching lines 429–433 of
`\eqref{Fsimeqs_twosp}`. -/
theorem galerkinMode₁_one (D₁ χ r₁ b₁ L : ℝ) {M : ℕ} (hM : 1 ≤ M) (α γ : ℕ → ℝ) :
    galerkinMode₁ D₁ χ r₁ b₁ L M 1 α γ =
      -D₁ * α 1 * (Real.pi / L) ^ 2 +
        χ * (Real.pi / L) ^ 2 *
          (α 0 * chemicalFourierCoeff L γ 1 +
            ∑ i ∈ Finset.Ico 1 M, ((i + 1 : ℕ) : ℝ) / 2 * α i * chemicalFourierCoeff L γ (i + 1) -
            ∑ i ∈ Finset.Ico 2 (M + 1),
              ((i - 1 : ℕ) : ℝ) / 2 * α i * chemicalFourierCoeff L γ (i - 1)) -
        r₁ * b₁ *
          (α 0 * γ 1 + α 1 * γ 0 +
            ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) / 2 + α (i + 1) * γ i / 2)) +
        r₁ * (α 1 - 2 * α 0 * α 1 - ∑ i ∈ Finset.Ico 1 M, α i * α (i + 1)) := by
  have hM' : M + 1 - 1 = M := by omega
  have hs1 :
      ((1 : ℝ) / 2) *
          ∑ i ∈ Finset.Ico 1 M, ((i + 1 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i + 1) =
        ∑ i ∈ Finset.Ico 1 M, ((i + 1 : ℕ) : ℝ) / 2 * α i * chemicalFourierCoeff L γ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs2 :
      ((1 : ℝ) / 2) *
          ∑ i ∈ Finset.Ico 2 (M + 1), ((i - 1 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 1) =
        ∑ i ∈ Finset.Ico 2 (M + 1),
          ((i - 1 : ℕ) : ℝ) / 2 * α i * chemicalFourierCoeff L γ (i - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs3 :
      ((1 : ℝ) / 2) * ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) + α (i + 1) * γ i) =
        ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) / 2 + α (i + 1) * γ i / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [galerkinMode₁_def]
  simp only [Nat.cast_one, one_pow, Finset.Ico_self, Finset.sum_empty, mul_zero,
    add_zero, sub_zero, hM', Nat.reduceAdd]
  rw [hs1, hs2, hs3]
  ring

/-- Specialization of `galerkinMode₂` to `m = 1` (`1 ≤ M`), matching the corrected `γ₁` term of
lines 434–435 of `\eqref{Fsimeqs_twosp}`. -/
theorem galerkinMode₂_one (D₂ r₂ b₂ L : ℝ) {M : ℕ} (hM : 1 ≤ M) (α γ : ℕ → ℝ) :
    galerkinMode₂ D₂ r₂ b₂ L M 1 α γ =
      -D₂ * γ 1 * (Real.pi / L) ^ 2 -
        r₂ * b₂ *
          (α 0 * γ 1 + α 1 * γ 0 +
            ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) / 2 + α (i + 1) * γ i / 2)) +
        r₂ * (γ 1 - 2 * γ 0 * γ 1 - ∑ i ∈ Finset.Ico 1 M, γ i * γ (i + 1)) := by
  have hM' : M + 1 - 1 = M := by omega
  have hs :
      ((1 : ℝ) / 2) * ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) + α (i + 1) * γ i) =
        ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) / 2 + α (i + 1) * γ i / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [galerkinMode₂_def]
  simp only [Nat.cast_one, one_pow, Finset.Ico_self, Finset.sum_empty, mul_zero,
    add_zero, sub_zero, hM']
  rw [hs]
  ring

/-- Specialization of `galerkinMode₁` to `m = 2` (`2 ≤ M`), showing the exact `1` factor for the
`(1, 1)` cross-term, `(i + 2)` / `(i - 2)` chemotaxis sums, and `r₁` logistic coefficient. -/
theorem galerkinMode₁_two (D₁ χ r₁ b₁ L : ℝ) {M : ℕ} (hM : 2 ≤ M) (α γ : ℕ → ℝ) :
    galerkinMode₁ D₁ χ r₁ b₁ L M 2 α γ =
      -4 * D₁ * α 2 * (Real.pi / L) ^ 2 +
        χ * (Real.pi / L) ^ 2 *
          (4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
            ∑ i ∈ Finset.Ico 1 (M - 1),
              ((i + 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i + 2) -
            ∑ i ∈ Finset.Ico 3 (M + 1),
              ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 2)) -
        r₁ * b₁ *
          (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 +
            ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2)) +
        r₁ * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 - ∑ i ∈ Finset.Ico 1 (M - 1), α i * α (i + 2)) := by
  have hM' : M + 1 - 2 = M - 1 := by omega
  have hIco12 : Finset.Ico 1 2 = {1} := by decide
  rw [galerkinMode₁_def]
  simp only [Nat.cast_ofNat, hM', hIco12, Finset.sum_singleton, Nat.reduceSub, Nat.cast_one,
    Finset.mul_sum]
  norm_num
  have hc1 :
      4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
        (∑ x ∈ Finset.Ico 1 (M - 1),
          ((x : ℝ) + 2) * α x * chemicalFourierCoeff L γ (x + 2)) -
        ∑ x ∈ Finset.Ico 3 (M + 1),
          ((x - 2 : ℕ) : ℝ) * α x * chemicalFourierCoeff L γ (x - 2) =
      4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
        (∑ i ∈ Finset.Ico 1 (M - 1),
          ((i + 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i + 2)) -
        ∑ i ∈ Finset.Ico 3 (M + 1),
          ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 2) := by
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have hc2 :
      (1 / 2) * (α 1 * γ 1) = α 1 * γ 1 / 2 := by ring
  have hc3 :
      ∑ x ∈ Finset.Ico 1 (M - 1), (1 / 2) * (α x * γ (x + 2) + α (x + 2) * γ x) =
        ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hc4 : (1 / 2) * (α 1 * α 1) = α 1 ^ 2 / 2 := by ring
  rw [hc1, hc2, hc3, hc4]
  ring

/-- Specialization of `galerkinMode₂` to `m = 2` (`2 ≤ M`), matching lines 439–440 of
`\eqref{Fsimeqs_twosp}`. -/
theorem galerkinMode₂_two (D₂ r₂ b₂ L : ℝ) {M : ℕ} (hM : 2 ≤ M) (α γ : ℕ → ℝ) :
    galerkinMode₂ D₂ r₂ b₂ L M 2 α γ =
      -4 * D₂ * γ 2 * (Real.pi / L) ^ 2 -
        r₂ * b₂ *
          (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 +
            ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2)) +
        r₂ * (γ 2 - γ 1 ^ 2 / 2 - 2 * γ 0 * γ 2 - ∑ i ∈ Finset.Ico 1 (M - 1), γ i * γ (i + 2)) := by
  have hM' : M + 1 - 2 = M - 1 := by omega
  have hIco12 : Finset.Ico 1 2 = {1} := by decide
  rw [galerkinMode₂_def]
  simp only [Nat.cast_ofNat, hM', hIco12, Finset.sum_singleton, Nat.reduceSub,
    Finset.mul_sum]
  norm_num
  have hc1 : (1 / 2) * (α 1 * γ 1) = α 1 * γ 1 / 2 := by ring
  have hc2 :
      ∑ x ∈ Finset.Ico 1 (M - 1), (1 / 2) * (α x * γ (x + 2) + α (x + 2) * γ x) =
        ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hc3 : (1 / 2) * (γ 1 * γ 1) = γ 1 ^ 2 / 2 := by ring
  rw [hc1, hc2, hc3]
  ring

end Papers.arxiv_2411_00724
