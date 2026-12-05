module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12653.Operators
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.GeneralizedHermite

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Cartesian Separation and Exact Spectrum of the `d`-Dimensional Dunkl Harmonic Oscillator

Formalizes Section 2.1 of `arXiv:2409.12653v1` (`main.tex`,
lines 113-209):
* Separation of the `d`-dimensional isotropic Dunkl harmonic oscillator Schrödinger operator into
  `d` one-dimensional sub-Hamiltonians `dunklOscillator1D` on product wavefunctions
  (`main.tex:124-140`, Eq. `en`), and the expanded second-order ODE away from `x = 0`
  (`main.tex:144-149`, Eq. `e4`).
* Exact one-dimensional even- and odd-parity eigenfunctions `cartesianFactorPos`,
  `cartesianFactorNeg`, `cartesianFactor1D` via `Polynomial.genLaguerre`, their eigenvalues
  `cartesianEnergy1D` for all `n : ℕ` (starting at `0`) and all `x : ℝ` including `0`
  (`main.tex:151-202`), and bridges to `Polynomial.genHermite` when `-1/2 < μ`.
* Total `d`-dimensional Cartesian product eigenfunctions `cartesianWavefun`, total energy
  `cartesianTotalEnergy` (`main.tex:204-206`), reflection eigenvalues, parity extremality
  (`s ≡ +1` minimal, `s ≡ -1` maximal; `main.tex:208`), and a 3D non-vacuity witness.

## Main declarations

* `Papers.arxiv_2409_12653.harmonicPotential_eq_sum_sq`,
  `Papers.arxiv_2409_12653.dunklDeriv_prod`, `Papers.arxiv_2409_12653.dunklDerivSq_prod`,
  `Papers.arxiv_2409_12653.dunklSchrodingerOp_harmonicPotential_prod`,
  `Papers.arxiv_2409_12653.dunklSchrodingerOp_harmonicPotential_prod_eigen`.
* `Papers.arxiv_2409_12653.dunklOscillator1D_of_ne_zero`,
  `Papers.arxiv_2409_12653.dunklOscillator1D_of_even_ne_zero`,
  `Papers.arxiv_2409_12653.dunklOscillator1D_of_odd_ne_zero`.
* `Papers.arxiv_2409_12653.cartesianFactorPos`, `Papers.arxiv_2409_12653.cartesianFactorNeg`,
  `Papers.arxiv_2409_12653.cartesianFactor1D`, `Papers.arxiv_2409_12653.cartesianEnergy1D`,
  `Papers.arxiv_2409_12653.dunklOscillator1D_cartesianFactorPos`,
  `Papers.arxiv_2409_12653.dunklOscillator1D_cartesianFactorNeg`,
  `Papers.arxiv_2409_12653.dunklOscillator1D_cartesianFactor1D`.
* `Papers.arxiv_2409_12653.cartesianFactorPos_eq_genHermite`,
  `Papers.arxiv_2409_12653.cartesianFactorNeg_eq_genHermite`.
* `Papers.arxiv_2409_12653.cartesianWavefun`,
  `Papers.arxiv_2409_12653.cartesianTotalEnergy`,
  `Papers.arxiv_2409_12653.reflectOp_cartesianWavefun`,
  `Papers.arxiv_2409_12653.dunklSchrodingerOp_harmonicPotential_cartesianWavefun`,
  `Papers.arxiv_2409_12653.cartesianTotalEnergy_all_pos_le`,
  `Papers.arxiv_2409_12653.cartesianTotalEnergy_le_all_neg`,
  `Papers.arxiv_2409_12653.cartesian_3d_ground_witness`.

## Source correspondence

`main.tex` (arXiv:2409.12653v1), Section 2.1, `main.tex:113-209`,
Eqs. (`e2`--`12`).

## Formalization notes

The 1D radial quantum numbers are indexed by `n_j : ℕ` so that ground states correspond to
`n_j = 0` (`main.tex:174, 195`).
-/

public section

noncomputable section

open Finset Filter
open scoped Polynomial Topology

namespace Papers.arxiv_2409_12653

section Separation

/-- Coordinate-sum formula for `harmonicPotential`: `V(x) = (m ω² / 2) ∑ x_j²` (`main.tex:92`). -/
theorem harmonicPotential_eq_sum_sq (m ω : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    harmonicPotential m ω x = (m * ω ^ 2 / 2) * ∑ j : Fin d, (x j) ^ 2 := by
  rw [harmonicPotential_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma dunklAnalyticOp_mul_const (μ : ℝ) (g : ℝ → ℝ) (c x : ℝ) :
    Polynomial.dunklAnalyticOp μ (fun t ↦ g t * c) x =
      Polynomial.dunklAnalyticOp μ g x * c := by
  rw [Polynomial.dunklAnalyticOp_def, Polynomial.dunklAnalyticOp_def,
    deriv_mul_const_field, deriv_mul_const_field]
  split_ifs <;> ring

private lemma prod_coordSlice {d : ℕ} (φ : Fin d → ℝ → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (∏ k : Fin d, φ k (coordSlice x j t k)) =
      φ j t * ∏ k ∈ Finset.univ.erase j, φ k (x k) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (coordSlice x j t k))
    (Finset.mem_univ j)]
  simp only [coordSlice_apply, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (fun h ↦ absurd h (Finset.ne_of_mem_erase hk))]

/-- First Dunkl derivative `D_j` acting on a product wavefunction `∏ k, φ k (y k)`. -/
theorem dunklDeriv_prod {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) (φ : Fin d → ℝ → ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ y, ψ y = ∏ k : Fin d, φ k (y k)) (x : EuclideanSpace ℝ (Fin d)) :
    dunklDeriv μ j ψ x =
      Polynomial.dunklAnalyticOp (μ j) (φ j) (x j) *
        ∏ k ∈ Finset.univ.erase j, φ k (x k) := by
  rw [dunklDeriv_def]
  simp_rw [hψ, prod_coordSlice]
  exact dunklAnalyticOp_mul_const (μ j) (φ j) _ (x j)

/-- Second Dunkl derivative `D_j^2` acting on a product wavefunction `∏ k, φ k (y k)`. -/
theorem dunklDerivSq_prod {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) (φ : Fin d → ℝ → ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ y, ψ y = ∏ k : Fin d, φ k (y k)) (x : EuclideanSpace ℝ (Fin d)) :
    dunklDerivSq μ j ψ x =
      Polynomial.dunklAnalyticOp (μ j) (Polynomial.dunklAnalyticOp (μ j) (φ j)) (x j) *
        ∏ k ∈ Finset.univ.erase j, φ k (x k) := by
  rw [dunklDerivSq_def, dunklDeriv_def]
  have heq : (fun t ↦ dunklDeriv μ j ψ (coordSlice x j t)) =
      fun t ↦ Polynomial.dunklAnalyticOp (μ j) (φ j) t *
        ∏ k ∈ Finset.univ.erase j, φ k (x k) := by
    ext t
    rw [dunklDeriv_prod μ j φ hψ (coordSlice x j t), coordSlice_apply, ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [coordSlice_apply, ite_eq_right (fun h ↦ absurd h (Finset.ne_of_mem_erase hk))]
  rw [heq]
  exact dunklAnalyticOp_mul_const (μ j) _ _ (x j)

/-- Separation of variables for the `d`-dimensional Dunkl harmonic oscillator Hamiltonian on a
product wavefunction (`main.tex:124-137`): `H ψ = ∑ j, (H_j φ_j) ∏_{k ≠ j} φ_k`. -/
theorem dunklSchrodingerOp_harmonicPotential_prod {d : ℕ} (ħ m ω : ℝ) (μ : Fin d → ℝ)
    (φ : Fin d → ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ y, ψ y = ∏ k : Fin d, φ k (y k)) (x : EuclideanSpace ℝ (Fin d)) :
    dunklSchrodingerOp ħ m μ (harmonicPotential m ω) ψ x =
      ∑ j : Fin d, dunklOscillator1D ħ m ω (μ j) (φ j) (x j) *
        ∏ k ∈ Finset.univ.erase j, φ k (x k) := by
  rw [dunklSchrodingerOp_def, dunklLaplacian_def, harmonicPotential_eq_sum_sq, hψ x]
  simp_rw [dunklDerivSq_prod μ _ φ hψ x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod := Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (x k)) (Finset.mem_univ j)
  rw [dunklOscillator1D_def, ← hprod]
  ring

/-- Separated eigenvalue sum rule (`main.tex:140`, Eq. `en`): if each 1D factor `φ j` is an
eigenfunction of `dunklOscillator1D` with eigenvalue `ε j`, then the product wavefunction has total
eigenvalue `∑ j, ε j`. -/
theorem dunklSchrodingerOp_harmonicPotential_prod_eigen {d : ℕ} (ħ m ω : ℝ) (μ : Fin d → ℝ)
    (φ : Fin d → ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ y, ψ y = ∏ k : Fin d, φ k (y k)) (ε : Fin d → ℝ)
    (hφ : ∀ j y, dunklOscillator1D ħ m ω (μ j) (φ j) y = ε j * φ j y)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklSchrodingerOp ħ m μ (harmonicPotential m ω) ψ x = (∑ j : Fin d, ε j) * ψ x := by
  rw [dunklSchrodingerOp_harmonicPotential_prod ħ m ω μ φ hψ x, Finset.sum_mul, hψ x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hφ j (x j), mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (x k)) (Finset.mem_univ j)]

end Separation

section Oscillator1DODE

private lemma dunklAnalyticOp_sq_of_ne_zero_1d (μ : ℝ) {g : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hg_pos : ContDiffAt ℝ 2 g x) (hg_neg : ContDiffAt ℝ 2 g (-x)) :
    Polynomial.dunklAnalyticOp μ (Polynomial.dunklAnalyticOp μ g) x =
      deriv (deriv g) x + (2 * μ / x) * deriv g x - (μ / x ^ 2) * (g x - g (-x)) := by
  have hd_pos : DifferentiableAt ℝ g x := hg_pos.differentiableAt (by simp)
  have hd_neg : DifferentiableAt ℝ g (-x) := hg_neg.differentiableAt (by simp)
  have hd2_pos : DifferentiableAt ℝ (deriv g) x :=
    (hg_pos.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : Polynomial.dunklAnalyticOp μ g (-x) =
      deriv g (-x) + μ * ((g (-x) - g x) / (-x)) := by
    rw [Polynomial.dunklAnalyticOp_of_ne_zero _ _ (neg_ne_zero.mpr hx), neg_neg]
  have hev : Polynomial.dunklAnalyticOp μ g =ᶠ[𝓝 x]
      fun t ↦ deriv g t + μ * ((g t - g (-t)) / t) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact Polynomial.dunklAnalyticOp_of_ne_zero μ g ht
  have hdg_neg : HasDerivAt (fun t ↦ g (-t)) (-deriv g (-x)) x :=
    (hd_neg.hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun t ↦ (g t - g (-t)) / t)
      (((deriv g x - (-deriv g (-x))) * x - (g x - g (-x)) * 1) / x ^ 2) x :=
    (hd_pos.hasDerivAt.sub hdg_neg).div (hasDerivAt_id x) hx
  have hdop : HasDerivAt (fun t ↦ deriv g t + μ * ((g t - g (-t)) / t))
      (deriv (deriv g) x +
        μ * (((deriv g x + deriv g (-x)) * x - (g x - g (-x))) / x ^ 2)) x :=
    hd2_pos.hasDerivAt.add ((hquot.const_mul μ).congr_deriv (by ring))
  rw [Polynomial.dunklAnalyticOp_of_ne_zero _ _ hx, hev.deriv_eq, hdop.deriv,
    Polynomial.dunklAnalyticOp_of_ne_zero _ _ hx, h1]
  field_simp [hx]
  ring

/-- Expanded 1D Dunkl harmonic oscillator differential-difference operator away from `x = 0`
(`main.tex:144-149`, Eq. `e4`). -/
theorem dunklOscillator1D_of_ne_zero (ħ m ω μ : ℝ) {g : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hg_pos : ContDiffAt ℝ 2 g x) (hg_neg : ContDiffAt ℝ 2 g (-x)) :
    dunklOscillator1D ħ m ω μ g x =
      -(ħ ^ 2 / (2 * m)) *
          (deriv (deriv g) x + (2 * μ / x) * deriv g x - (μ / x ^ 2) * (g x - g (-x))) +
        (m * ω ^ 2 / 2) * x ^ 2 * g x := by
  rw [dunklOscillator1D_def, dunklAnalyticOp_sq_of_ne_zero_1d μ hx hg_pos hg_neg]

/-- Even-parity specialization of `dunklOscillator1D` away from `x = 0` (`main.tex:162-165`,
Eq. `18`). -/
theorem dunklOscillator1D_of_even_ne_zero (ħ m ω μ : ℝ) {g : ℝ → ℝ}
    (hg_even : ∀ t, g (-t) = g t) {x : ℝ} (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g x) :
    dunklOscillator1D ħ m ω μ g x =
      -(ħ ^ 2 / (2 * m)) * (deriv (deriv g) x + (2 * μ / x) * deriv g x) +
        (m * ω ^ 2 / 2) * x ^ 2 * g x := by
  have hg_neg : ContDiffAt ℝ 2 g (-x) :=
    (ContDiffAt.comp (-x) (by simpa only [neg_neg] using hg)
      contDiff_neg.contDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ (hg_even t).symm)
  rw [dunklOscillator1D_of_ne_zero ħ m ω μ hx hg hg_neg, hg_even x, sub_self, mul_zero, sub_zero]

/-- Odd-parity specialization of `dunklOscillator1D` away from `x = 0` (`main.tex:184-187`,
Eq. `12`). -/
theorem dunklOscillator1D_of_odd_ne_zero (ħ m ω μ : ℝ) {g : ℝ → ℝ}
    (hg_odd : ∀ t, g (-t) = -g t) {x : ℝ} (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g x) :
    dunklOscillator1D ħ m ω μ g x =
      -(ħ ^ 2 / (2 * m)) *
          (deriv (deriv g) x + (2 * μ / x) * deriv g x - (2 * μ / x ^ 2) * g x) +
        (m * ω ^ 2 / 2) * x ^ 2 * g x := by
  have hg_neg : ContDiffAt ℝ 2 g (-x) :=
    ((ContDiffAt.comp (-x) (by simpa only [neg_neg] using hg)
      contDiff_neg.contDiffAt).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [Function.comp_def]; rw [hg_odd t]; ring)
  rw [dunklOscillator1D_of_ne_zero ħ m ω μ hx hg hg_neg, hg_odd x, sub_neg_eq_add, ← two_mul]
  ring

end Oscillator1DODE

section Eigenfunctions1D

/-- Even-parity (`s = +1`) 1D Dunkl harmonic oscillator eigenfunction (`main.tex:170`):
`ψ⁺(x) = exp(-(m ω / (2 ħ)) x^2) L_n^{(μ - 1/2)}((m ω / ħ) x^2)`. -/
def cartesianFactorPos (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
    (Polynomial.genLaguerre ℝ (μ - 1 / 2) n).eval ((m * ω / ħ) * x ^ 2)

/-- Definitional expansion of `cartesianFactorPos`. -/
theorem cartesianFactorPos_def (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactorPos ħ m ω μ n x =
      Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
        (Polynomial.genLaguerre ℝ (μ - 1 / 2) n).eval ((m * ω / ħ) * x ^ 2) := by rfl

/-- Odd-parity (`s = -1`) 1D Dunkl harmonic oscillator eigenfunction (`main.tex:191`):
`ψ⁻(x) = exp(-(m ω / (2 ħ)) x^2) x L_n^{(μ + 1/2)}((m ω / ħ) x^2)`. -/
def cartesianFactorNeg (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) * x *
    (Polynomial.genLaguerre ℝ (μ + 1 / 2) n).eval ((m * ω / ħ) * x ^ 2)

/-- Definitional expansion of `cartesianFactorNeg`. -/
theorem cartesianFactorNeg_def (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactorNeg ħ m ω μ n x =
      Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) * x *
        (Polynomial.genLaguerre ℝ (μ + 1 / 2) n).eval ((m * ω / ħ) * x ^ 2) := by rfl

/-- Unified parity-dependent 1D Dunkl harmonic oscillator eigenfunction (`main.tex:200`) for
`s ∈ {+1, -1}` (`cartesianFactorPos` for `s = 1`, `cartesianFactorNeg` for `s = -1`). -/
def cartesianFactor1D (ħ m ω μ s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if s = 1 then cartesianFactorPos ħ m ω μ n x
  else cartesianFactorNeg ħ m ω μ n x

/-- Definitional expansion of `cartesianFactor1D`. -/
theorem cartesianFactor1D_def (ħ m ω μ s : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactor1D ħ m ω μ s n x =
      if s = 1 then cartesianFactorPos ħ m ω μ n x
      else cartesianFactorNeg ħ m ω μ n x := by rfl

@[simp]
theorem cartesianFactor1D_pos_one (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactor1D ħ m ω μ 1 n x = cartesianFactorPos ħ m ω μ n x := by
  simp [cartesianFactor1D_def]

@[simp]
theorem cartesianFactor1D_neg_one (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactor1D ħ m ω μ (-1) n x = cartesianFactorNeg ħ m ω μ n x := by
  rw [cartesianFactor1D_def, ite_eq_right (by norm_num)]

/-- Explicit `x ^ ((1 - s) / 2)` expression for `cartesianFactor1D` when `s = 1 ∨ s = -1`
(`main.tex:200`). -/
theorem cartesianFactor1D_eq_rpow (ħ m ω μ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) (x : ℝ) :
    cartesianFactor1D ħ m ω μ s n x =
      Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) * x ^ ((1 - s) / 2) *
        (Polynomial.genLaguerre ℝ (μ - s / 2) n).eval ((m * ω / ħ) * x ^ 2) := by
  rcases hs with rfl | rfl
  · simp [cartesianFactorPos_def]
  · rw [cartesianFactor1D_neg_one, cartesianFactorNeg_def,
      show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, Real.rpow_one,
      show μ - (-1 : ℝ) / 2 = μ + 1 / 2 by ring]

/-- One-dimensional Dunkl harmonic oscillator energy eigenvalue (`main.tex:201`):
`ε_n^s = ħ ω (2 n + μ + 1 - s / 2)`. -/
def cartesianEnergy1D (ħ ω μ s : ℝ) (n : ℕ) : ℝ :=
  ħ * ω * (2 * (n : ℝ) + μ + 1 - s / 2)

/-- Definitional expansion of `cartesianEnergy1D`. -/
theorem cartesianEnergy1D_def (ħ ω μ s : ℝ) (n : ℕ) :
    cartesianEnergy1D ħ ω μ s n = ħ * ω * (2 * (n : ℝ) + μ + 1 - s / 2) := by rfl

theorem cartesianEnergy1D_pos_one (ħ ω μ : ℝ) (n : ℕ) :
    cartesianEnergy1D ħ ω μ 1 n = ħ * ω * (2 * (n : ℝ) + μ + 1 / 2) := by
  rw [cartesianEnergy1D_def]; ring

theorem cartesianEnergy1D_neg_one (ħ ω μ : ℝ) (n : ℕ) :
    cartesianEnergy1D ħ ω μ (-1) n = ħ * ω * (2 * (n : ℝ) + μ + 3 / 2) := by
  rw [cartesianEnergy1D_def]; ring

/-- Even parity of `cartesianFactorPos` (`main.tex:158`). -/
@[simp]
theorem cartesianFactorPos_neg (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactorPos ħ m ω μ n (-x) = cartesianFactorPos ħ m ω μ n x := by
  simp only [cartesianFactorPos_def, neg_sq]

/-- Odd parity of `cartesianFactorNeg` (`main.tex:179`). -/
@[simp]
theorem cartesianFactorNeg_neg (ħ m ω μ : ℝ) (n : ℕ) (x : ℝ) :
    cartesianFactorNeg ħ m ω μ n (-x) = -cartesianFactorNeg ħ m ω μ n x := by
  simp only [cartesianFactorNeg_def, neg_sq]; ring

/-- Unified parity identity for `cartesianFactor1D` when `s = 1 ∨ s = -1` (`main.tex:152`). -/
theorem cartesianFactor1D_neg (ħ m ω μ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) (x : ℝ) :
    cartesianFactor1D ħ m ω μ s n (-x) = s * cartesianFactor1D ħ m ω μ s n x := by
  rcases hs with rfl | rfl <;> simp

private lemma contDiff_poly_eval (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  have heq : (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ ∑ k ∈ range (p.natDegree + 1), p.coeff k * t ^ k :=
    funext fun t ↦ p.eval_eq_sum_range t
  rw [heq]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)

/-- Smoothness (`C^∞`) of `cartesianFactorPos`. -/
theorem contDiff_cartesianFactorPos (ħ m ω μ : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (cartesianFactorPos ħ m ω μ n) := by
  rw [show cartesianFactorPos ħ m ω μ n = fun x : ℝ ↦
      Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
        (Polynomial.genLaguerre ℝ (μ - 1 / 2) n).eval ((m * ω / ħ) * x ^ 2) from
      funext (cartesianFactorPos_def ħ m ω μ n)]
  have hsq : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  exact (contDiff_const.mul hsq).exp.mul ((contDiff_poly_eval _).comp (contDiff_const.mul hsq))

/-- Smoothness (`C^∞`) of `cartesianFactorNeg`. -/
theorem contDiff_cartesianFactorNeg (ħ m ω μ : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (cartesianFactorNeg ħ m ω μ n) := by
  rw [show cartesianFactorNeg ħ m ω μ n = fun x : ℝ ↦
      Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) * x *
        (Polynomial.genLaguerre ℝ (μ + 1 / 2) n).eval ((m * ω / ħ) * x ^ 2) from
      funext (cartesianFactorNeg_def ħ m ω μ n)]
  have hsq : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  exact ((contDiff_const.mul hsq).exp.mul contDiff_id).mul
    ((contDiff_poly_eval _).comp (contDiff_const.mul hsq))

/-- Smoothness (`C^∞`) of `cartesianFactor1D`. -/
theorem contDiff_cartesianFactor1D (ħ m ω μ s : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (cartesianFactor1D ħ m ω μ s n) := by
  by_cases hs : s = 1
  · rw [show cartesianFactor1D ħ m ω μ s n = cartesianFactorPos ħ m ω μ n from
      funext fun x ↦ by simp [cartesianFactor1D_def, hs]]
    exact contDiff_cartesianFactorPos ħ m ω μ n
  · rw [show cartesianFactor1D ħ m ω μ s n = cartesianFactorNeg ħ m ω μ n from
      funext fun x ↦ by simp [cartesianFactor1D_def, hs]]
    exact contDiff_cartesianFactorNeg ħ m ω μ n

private lemma hasDerivAt_gaussian (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2))
      (-(a * x) * Real.exp (-(a / 2) * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(a / 2) * t ^ 2) (-(a / 2) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (-(a / 2))
  exact h1.exp.congr_deriv (by ring)

private lemma dunklAnalyticOp_gaussian_mul_poly (μ a : ℝ) (p : ℝ[X]) (x : ℝ) :
    Polynomial.dunklAnalyticOp μ
        (fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2) * p.eval t) x =
      Real.exp (-(a / 2) * x ^ 2) *
        (Polynomial.dunklOp μ p - Polynomial.C a * Polynomial.X * p).eval x := by
  have hev : ∀ t : ℝ, Real.exp (-(a / 2) * (-t) ^ 2) = Real.exp (-(a / 2) * t ^ 2) := fun t ↦ by
    rw [neg_sq]
  rw [Polynomial.dunklAnalyticOp_mul_even μ hev (hasDerivAt_gaussian a x).differentiableAt
    (p.hasDerivAt x).differentiableAt, (hasDerivAt_gaussian a x).deriv,
    ← Polynomial.eval_dunklOp_eq_dunklAnalyticOp]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma dunklAnalyticOp_sq_gaussian_mul_poly (μ a : ℝ) (p : ℝ[X]) (x : ℝ) :
    Polynomial.dunklAnalyticOp μ
        (Polynomial.dunklAnalyticOp μ
          (fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2) * p.eval t)) x =
      Real.exp (-(a / 2) * x ^ 2) *
        (Polynomial.dunklOp μ (Polynomial.dunklOp μ p) -
          2 * Polynomial.C a * Polynomial.X * Polynomial.dunklOp μ p -
          Polynomial.C a * (p + Polynomial.C (2 * μ) * p.comp (-Polynomial.X)) +
          Polynomial.C (a ^ 2) * Polynomial.X ^ 2 * p).eval x := by
  have h1 : Polynomial.dunklAnalyticOp μ
        (fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2) * p.eval t) =
      fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2) *
        (Polynomial.dunklOp μ p - Polynomial.C a * Polynomial.X * p).eval t :=
    funext (dunklAnalyticOp_gaussian_mul_poly μ a p)
  rw [h1, dunklAnalyticOp_gaussian_mul_poly]
  congr 2
  rw [Polynomial.dunklOp_sub, mul_assoc (Polynomial.C a) Polynomial.X p,
    Polynomial.dunklOp_C_mul, Polynomial.dunklOp_X_mul,
    show Polynomial.C (a ^ 2) = Polynomial.C a * Polynomial.C a by rw [← Polynomial.C_mul, sq]]
  ring

private lemma scaled_genLaguerre_ode_sq (α a : ℝ) (n : ℕ) :
    let q := (Polynomial.genLaguerre ℝ α n).comp (Polynomial.C a * Polynomial.X)
    Polynomial.X ^ 2 * q.derivative.derivative.comp (Polynomial.X ^ 2) +
      (Polynomial.C (α + 1) - Polynomial.C a * Polynomial.X ^ 2) *
        q.derivative.comp (Polynomial.X ^ 2) +
      Polynomial.C (a * (n : ℝ)) * q.comp (Polynomial.X ^ 2) = 0 := by
  intro q
  let L := Polynomial.genLaguerre ℝ α n
  have hcaX : (Polynomial.C a * Polynomial.X).derivative = Polynomial.C a := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
  have hq1 : q.derivative = Polynomial.C a * L.derivative.comp (Polynomial.C a * Polynomial.X) := by
    rw [show q = L.comp (Polynomial.C a * Polynomial.X) from rfl, Polynomial.derivative_comp, hcaX]
  have hq2 : q.derivative.derivative =
      Polynomial.C a * Polynomial.C a *
        L.derivative.derivative.comp (Polynomial.C a * Polynomial.X) := by
    rw [hq1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_comp, hcaX]
    ring
  have hode := congrArg (·.comp (Polynomial.C a * Polynomial.X)) (Polynomial.genLaguerre_ode ℝ α n)
  rw [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
    Polynomial.C_comp, Polynomial.X_comp] at hode
  have hscaled := congrArg (Polynomial.C a * ·) hode
  rw [mul_zero] at hscaled
  have hqode : Polynomial.X * q.derivative.derivative +
      (Polynomial.C (α + 1) - Polynomial.C a * Polynomial.X) * q.derivative +
      Polynomial.C (a * (n : ℝ)) * q = 0 := by
    rw [hq2, hq1, ← hscaled, Polynomial.C_mul]; ring
  have hsq := congrArg (·.comp (Polynomial.X ^ 2)) hqode
  simpa only [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.C_comp, Polynomial.X_comp] using hsq

/-- Exact 1D Dunkl oscillator eigenvalue equation for `cartesianFactorPos` (`main.tex:162-175`)
for all `n : ℕ`, `ħ ≠ 0`, `m ≠ 0`, and all `x : ℝ` (including `x = 0`). -/
theorem dunklOscillator1D_cartesianFactorPos {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω μ : ℝ) (n : ℕ) (x : ℝ) :
    dunklOscillator1D ħ m ω μ (cartesianFactorPos ħ m ω μ n) x =
      ħ * ω * (2 * (n : ℝ) + μ + 1 / 2) * cartesianFactorPos ħ m ω μ n x := by
  let a : ℝ := m * ω / ħ
  let q : ℝ[X] := (Polynomial.genLaguerre ℝ (μ - 1 / 2) n).comp (Polynomial.C a * Polynomial.X)
  let p : ℝ[X] := q.comp (Polynomial.X ^ 2)
  have hf_eq : cartesianFactorPos ħ m ω μ n =
      fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2) * p.eval t := by
    ext t
    rw [cartesianFactorPos_def, show -(a / 2) * t ^ 2 = -(m * ω / (2 * ħ)) * t ^ 2 by
      dsimp only [a]; ring]
    simp only [p, q, a, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have h4 := congrArg (4 * ·) (scaled_genLaguerre_ode_sq (μ - 1 / 2) a n)
  rw [mul_zero] at h4
  have hpoly :
      Polynomial.dunklOp μ (Polynomial.dunklOp μ p) -
        2 * Polynomial.C a * Polynomial.X * Polynomial.dunklOp μ p -
        Polynomial.C a * (p + Polynomial.C (2 * μ) * p.comp (-Polynomial.X)) +
        Polynomial.C (a ^ 2) * Polynomial.X ^ 2 * p =
      -Polynomial.C (2 * a * (2 * (n : ℝ) + μ + 1 / 2)) * p +
        Polynomial.C (a ^ 2) * Polynomial.X ^ 2 * p := by
    rw [show p = q.comp (Polynomial.X ^ 2) from rfl, Polynomial.dunklOp_sq_comp_X_sq,
      Polynomial.dunklOp_comp_X_sq, Polynomial.comp_X_sq_comp_neg_X]
    have hC1 : Polynomial.C (2 + 4 * μ) = 4 * Polynomial.C (μ - 1 / 2 + 1) := by
      rw [← Polynomial.C_ofNat 4, ← Polynomial.C_mul]; congr 1; ring
    have hC3 : Polynomial.C (2 * a * (2 * (n : ℝ) + μ + 1 / 2)) =
        Polynomial.C a * (1 + Polynomial.C (2 * μ)) + 4 * Polynomial.C (a * (n : ℝ)) := by
      rw [← Polynomial.C_1, ← Polynomial.C_ofNat 4, ← Polynomial.C_add, ← Polynomial.C_mul,
        ← Polynomial.C_mul, ← Polynomial.C_add]
      congr 1; ring
    rw [hC3, hC1]
    linear_combination h4
  rw [hf_eq, dunklOscillator1D_def, dunklAnalyticOp_sq_gaussian_mul_poly, hpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, a]
  field_simp [hħ, hm]
  ring

/-- Exact 1D Dunkl oscillator eigenvalue equation for `cartesianFactorNeg` (`main.tex:184-196`)
for all `n : ℕ`, `ħ ≠ 0`, `m ≠ 0`, and all `x : ℝ` (including `x = 0`). -/
theorem dunklOscillator1D_cartesianFactorNeg {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω μ : ℝ) (n : ℕ) (x : ℝ) :
    dunklOscillator1D ħ m ω μ (cartesianFactorNeg ħ m ω μ n) x =
      ħ * ω * (2 * (n : ℝ) + μ + 3 / 2) * cartesianFactorNeg ħ m ω μ n x := by
  let a : ℝ := m * ω / ħ
  let q : ℝ[X] := (Polynomial.genLaguerre ℝ (μ + 1 / 2) n).comp (Polynomial.C a * Polynomial.X)
  let p : ℝ[X] := Polynomial.X * q.comp (Polynomial.X ^ 2)
  have hf_eq : cartesianFactorNeg ħ m ω μ n =
      fun t : ℝ ↦ Real.exp (-(a / 2) * t ^ 2) * p.eval t := by
    ext t
    rw [cartesianFactorNeg_def, show -(a / 2) * t ^ 2 = -(m * ω / (2 * ħ)) * t ^ 2 by
      dsimp only [a]; ring]
    simp only [p, q, a, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
  have h4X := congrArg (4 * Polynomial.X * ·) (scaled_genLaguerre_ode_sq (μ + 1 / 2) a n)
  rw [mul_zero] at h4X
  have hpoly :
      Polynomial.dunklOp μ (Polynomial.dunklOp μ p) -
        2 * Polynomial.C a * Polynomial.X * Polynomial.dunklOp μ p -
        Polynomial.C a * (p + Polynomial.C (2 * μ) * p.comp (-Polynomial.X)) +
        Polynomial.C (a ^ 2) * Polynomial.X ^ 2 * p =
      -Polynomial.C (2 * a * (2 * (n : ℝ) + μ + 3 / 2)) * p +
        Polynomial.C (a ^ 2) * Polynomial.X ^ 2 * p := by
    rw [show p = Polynomial.X * q.comp (Polynomial.X ^ 2) from rfl,
      Polynomial.dunklOp_sq_X_mul_comp_X_sq, Polynomial.dunklOp_X_mul_comp_X_sq,
      Polynomial.X_mul_comp_X_sq_comp_neg_X]
    have hC1 : Polynomial.C (6 + 4 * μ) = 4 * Polynomial.C (μ + 1 / 2 + 1) := by
      rw [← Polynomial.C_ofNat 4, ← Polynomial.C_mul]; congr 1; ring
    have hC2 : Polynomial.C (2 * a * (2 * (n : ℝ) + μ + 3 / 2)) =
        2 * Polynomial.C a * Polynomial.C (1 + 2 * μ) +
          Polynomial.C a * (1 - Polynomial.C (2 * μ)) + 4 * Polynomial.C (a * (n : ℝ)) := by
      rw [← Polynomial.C_1, ← Polynomial.C_ofNat 2, ← Polynomial.C_ofNat 4, ← Polynomial.C_mul,
        ← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add, ← Polynomial.C_add]
      congr 1; ring
    rw [hC2, hC1]
    linear_combination h4X
  rw [hf_eq, dunklOscillator1D_def, dunklAnalyticOp_sq_gaussian_mul_poly, hpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, a]
  field_simp [hħ, hm]
  ring

/-- Unified 1D Dunkl oscillator eigenvalue equation (`main.tex:200-202`) for `s = 1 ∨ s = -1`:
`H_1 ψ^s = cartesianEnergy1D ħ ω μ s n * ψ^s`. -/
theorem dunklOscillator1D_cartesianFactor1D {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω μ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (n : ℕ) (x : ℝ) :
    dunklOscillator1D ħ m ω μ (cartesianFactor1D ħ m ω μ s n) x =
      cartesianEnergy1D ħ ω μ s n * cartesianFactor1D ħ m ω μ s n x := by
  rcases hs with rfl | rfl
  · have hfn : cartesianFactor1D ħ m ω μ 1 n = cartesianFactorPos ħ m ω μ n := by ext t; simp
    rw [hfn, cartesianEnergy1D_pos_one]
    exact dunklOscillator1D_cartesianFactorPos hħ hm ω μ n x
  · have hfn : cartesianFactor1D ħ m ω μ (-1) n = cartesianFactorNeg ħ m ω μ n := by ext t; simp
    rw [hfn, cartesianEnergy1D_neg_one]
    exact dunklOscillator1D_cartesianFactorNeg hħ hm ω μ n x

end Eigenfunctions1D

section GeneralizedHermiteBridge

private lemma genHermite_no_pole {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    μ + 2⁻¹ + (k : ℝ) ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ascPochhammer_half_ne_zero {μ : ℝ} (hμ : -1 / 2 < μ) (m : ℕ) :
    (ascPochhammer ℝ m).eval ((μ * 2 + 1) / 2) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  exact genHermite_no_pole hμ k (by linear_combination hk)

/-- Expressing the Gaussian-damped even-index generalized Hermite polynomial in terms of
`cartesianFactorPos` when `-1/2 < μ` and `0 < ħ, 0 < m, 0 < ω`. -/
theorem exp_mul_genHermite_two_mul_eq_cartesianFactorPos {ħ m ω μ : ℝ} (hμ : -1 / 2 < μ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
        (Polynomial.genHermite ℝ μ (2 * n)).eval (Real.sqrt (m * ω / ħ) * x) =
      ((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / (ascPochhammer ℝ n).eval (μ + 1 / 2)) *
        cartesianFactorPos ħ m ω μ n x := by
  have hlag := Polynomial.genHermite_two_mul_eq_genLaguerre ℝ (μ := μ) (m := n)
    fun k _ ↦ genHermite_no_pole hμ k
  have ha : 0 ≤ m * ω / ħ := by positivity
  rw [hlag, cartesianFactorPos_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, mul_pow, Real.sq_sqrt ha]
  norm_num [one_div]; ring

/-- Expressing `cartesianFactorPos` in terms of `Polynomial.genHermite ℝ μ (2 * n)` for
`-1/2 < μ` and `0 < ħ, 0 < m, 0 < ω`. -/
theorem cartesianFactorPos_eq_genHermite {ħ m ω μ : ℝ} (hμ : -1 / 2 < μ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    cartesianFactorPos ħ m ω μ n x =
      ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (μ + 1 / 2) / ((2 * n).factorial : ℝ)) *
        Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
        (Polynomial.genHermite ℝ μ (2 * n)).eval (Real.sqrt (m * ω / ħ) * x) := by
  rw [mul_assoc, exp_mul_genHermite_two_mul_eq_cartesianFactorPos hμ hħ hm hω n x, ← mul_assoc]
  have hfac : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
  have hpoch := ascPochhammer_half_ne_zero hμ n
  have hc : (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (μ + 1 / 2) / ((2 * n).factorial : ℝ) *
      ((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / (ascPochhammer ℝ n).eval (μ + 1 / 2)) = 1 := by
    field_simp [hfac, hpoch]; rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
  rw [hc, one_mul]

/-- Expressing the Gaussian-damped odd-index generalized Hermite polynomial in terms of
`cartesianFactorNeg` when `-1/2 < μ` and `0 < ħ, 0 < m, 0 < ω`. -/
theorem exp_mul_genHermite_two_mul_add_one_eq_cartesianFactorNeg {ħ m ω μ : ℝ} (hμ : -1 / 2 < μ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
        (Polynomial.genHermite ℝ μ (2 * n + 1)).eval (Real.sqrt (m * ω / ħ) * x) =
      ((-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) /
          (ascPochhammer ℝ (n + 1)).eval (μ + 1 / 2) * Real.sqrt (m * ω / ħ)) *
        cartesianFactorNeg ħ m ω μ n x := by
  have hlag := Polynomial.genHermite_two_mul_add_one_eq_genLaguerre ℝ (μ := μ) (m := n)
    fun k _ ↦ genHermite_no_pole hμ k
  have ha : 0 ≤ m * ω / ħ := by positivity
  rw [hlag, cartesianFactorNeg_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, mul_pow, Real.sq_sqrt ha]
  norm_num [one_div]; ring

/-- Expressing `cartesianFactorNeg` in terms of `Polynomial.genHermite ℝ μ (2 * n + 1)` for
`-1/2 < μ` and `0 < ħ, 0 < m, 0 < ω`. -/
theorem cartesianFactorNeg_eq_genHermite {ħ m ω μ : ℝ} (hμ : -1 / 2 < μ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    cartesianFactorNeg ħ m ω μ n x =
      ((-1 : ℝ) ^ n * (ascPochhammer ℝ (n + 1)).eval (μ + 1 / 2) /
          (((2 * n + 1).factorial : ℝ) * Real.sqrt (m * ω / ħ))) *
        Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) *
        (Polynomial.genHermite ℝ μ (2 * n + 1)).eval (Real.sqrt (m * ω / ħ) * x) := by
  rw [mul_assoc, exp_mul_genHermite_two_mul_add_one_eq_cartesianFactorNeg hμ hħ hm hω n x,
    ← mul_assoc]
  have hfac : ((2 * n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
  have hpoch := ascPochhammer_half_ne_zero hμ (n + 1)
  have hsq : Real.sqrt (m * ω / ħ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : (-1 : ℝ) ^ n * (ascPochhammer ℝ (n + 1)).eval (μ + 1 / 2) /
        (((2 * n + 1).factorial : ℝ) * Real.sqrt (m * ω / ħ)) *
      ((-1 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) /
        (ascPochhammer ℝ (n + 1)).eval (μ + 1 / 2) * Real.sqrt (m * ω / ħ)) = 1 := by
    field_simp [hfac, hpoch, hsq]; rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
  rw [hc, one_mul]

end GeneralizedHermiteBridge

section TotalCartesian

/-- Total `d`-dimensional Cartesian product eigenfunction (`main.tex:136, 200`):
`ψ(x) = ∏ j, ψ^{s_j}(x_j)`. -/
def cartesianWavefun {d : ℕ} (ħ m ω : ℝ) (μ s : Fin d → ℝ) (n : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, cartesianFactor1D ħ m ω (μ j) (s j) (n j) (x j)

/-- Definitional expansion of `cartesianWavefun`. -/
theorem cartesianWavefun_def {d : ℕ} (ħ m ω : ℝ) (μ s : Fin d → ℝ) (n : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cartesianWavefun ħ m ω μ s n x =
      ∏ j : Fin d, cartesianFactor1D ħ m ω (μ j) (s j) (n j) (x j) := by rfl

/-- Total `d`-dimensional Cartesian energy eigenvalue (`main.tex:205-206`):
`ℰ_n = ħ ω (2 ∑ n_j + d + ∑ μ_j - (∑ s_j) / 2)`. -/
def cartesianTotalEnergy {d : ℕ} (ħ ω : ℝ) (μ s : Fin d → ℝ) (n : Fin d → ℕ) : ℝ :=
  ħ * ω * (2 * ((∑ j : Fin d, n j : ℕ) : ℝ) + (d : ℝ) + (∑ j : Fin d, μ j) -
    (∑ j : Fin d, s j) / 2)

/-- Definitional expansion of `cartesianTotalEnergy`. -/
theorem cartesianTotalEnergy_def {d : ℕ} (ħ ω : ℝ) (μ s : Fin d → ℝ) (n : Fin d → ℕ) :
    cartesianTotalEnergy ħ ω μ s n =
      ħ * ω * (2 * ((∑ j : Fin d, n j : ℕ) : ℝ) + (d : ℝ) + (∑ j : Fin d, μ j) -
        (∑ j : Fin d, s j) / 2) := by rfl

/-- `cartesianTotalEnergy` equals the sum of the 1D energy eigenvalues `cartesianEnergy1D`
(`main.tex:140, 203`). -/
theorem cartesianTotalEnergy_eq_sum {d : ℕ} (ħ ω : ℝ) (μ s : Fin d → ℝ) (n : Fin d → ℕ) :
    cartesianTotalEnergy ħ ω μ s n = ∑ j : Fin d, cartesianEnergy1D ħ ω (μ j) (s j) (n j) := by
  simp only [cartesianEnergy1D_def, cartesianTotalEnergy_def, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, Nat.cast_sum]
  ring

/-- Reflection action on `cartesianWavefun`: `R_j ψ = s_j ψ` when `s_j ∈ {+1, -1}`
(`main.tex:152`). -/
theorem reflectOp_cartesianWavefun {d : ℕ} (ħ m ω : ℝ) (μ s : Fin d → ℝ) (n : Fin d → ℕ)
    (j : Fin d) (hs : s j = 1 ∨ s j = -1) (x : EuclideanSpace ℝ (Fin d)) :
    reflectOp j (cartesianWavefun ħ m ω μ s n) x =
      s j * cartesianWavefun ħ m ω μ s n x := by
  rw [reflectOp_apply, cartesianWavefun_def, cartesianWavefun_def,
    ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ cartesianFactor1D ħ m ω (μ k) (s k) (n k) (coordReflect j x k))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ cartesianFactor1D ħ m ω (μ k) (s k) (n k) (x k)) (Finset.mem_univ j),
    coordReflect_self, cartesianFactor1D_neg ħ m ω (μ j) hs (n j) (x j), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [coordReflect_of_ne (Finset.ne_of_mem_erase hk)]

/-- Full `d`-dimensional Cartesian Schrödinger eigenvalue equation (`main.tex:120, 205`):
`H ψ = ℰ_n ψ` for `ħ ≠ 0`, `m ≠ 0`, and `∀ j, s j = 1 ∨ s j = -1`. -/
theorem dunklSchrodingerOp_harmonicPotential_cartesianWavefun {d : ℕ} {ħ m : ℝ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (ω : ℝ) (μ s : Fin d → ℝ)
    (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1) (n : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklSchrodingerOp ħ m μ (harmonicPotential m ω) (cartesianWavefun ħ m ω μ s n) x =
      cartesianTotalEnergy ħ ω μ s n * cartesianWavefun ħ m ω μ s n x := by
  rw [cartesianTotalEnergy_eq_sum]
  exact dunklSchrodingerOp_harmonicPotential_prod_eigen ħ m ω μ
    (fun j ↦ cartesianFactor1D ħ m ω (μ j) (s j) (n j)) (cartesianWavefun_def ħ m ω μ s n)
    (fun j ↦ cartesianEnergy1D ħ ω (μ j) (s j) (n j))
    (fun j y ↦ dunklOscillator1D_cartesianFactor1D hħ hm ω (μ j) (hs j) (n j) y) x

/-- Full `d`-dimensional Cartesian eigenvalue equation stated directly for
`dunklHarmonicHamiltonian` (`main.tex:120, 205`). -/
theorem dunklHarmonicHamiltonian_cartesianWavefun {d : ℕ} {ħ m : ℝ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (ω : ℝ) (μ s : Fin d → ℝ)
    (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1) (n : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklHarmonicHamiltonian ħ m ω μ (cartesianWavefun ħ m ω μ s n) x =
      cartesianTotalEnergy ħ ω μ s n * cartesianWavefun ħ m ω μ s n x := by
  rw [dunklHarmonicHamiltonian_def]
  exact dunklSchrodingerOp_harmonicPotential_cartesianWavefun hħ hm ω μ s hs n x

/-- All-even parity (`s ≡ +1`) minimizes `cartesianTotalEnergy` (`main.tex:208`). -/
theorem cartesianTotalEnergy_all_pos_le {d : ℕ} {ħ ω : ℝ} (hħ : 0 ≤ ħ) (hω : 0 ≤ ω)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1) (n : Fin d → ℕ) :
    cartesianTotalEnergy ħ ω μ (fun _ ↦ 1) n ≤ cartesianTotalEnergy ħ ω μ s n := by
  rw [cartesianTotalEnergy_def, cartesianTotalEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hħ hω)
  linarith [Finset.sum_le_sum (s := Finset.univ) (f := s) (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
    rcases hs j with h | h <;> linarith]

/-- All-odd parity (`s ≡ -1`) maximizes `cartesianTotalEnergy` (`main.tex:208`). -/
theorem cartesianTotalEnergy_le_all_neg {d : ℕ} {ħ ω : ℝ} (hħ : 0 ≤ ħ) (hω : 0 ≤ ω)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1) (n : Fin d → ℕ) :
    cartesianTotalEnergy ħ ω μ s n ≤ cartesianTotalEnergy ħ ω μ (fun _ ↦ -1) n := by
  rw [cartesianTotalEnergy_def, cartesianTotalEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hħ hω)
  linarith [Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ (-1 : ℝ)) (g := s) fun j _ ↦ by
    rcases hs j with h | h <;> linarith]

/-- Strict energy gap whenever at least one parity differs from `+1` (`0 < ħ`, `0 < ω`). -/
theorem cartesianTotalEnergy_all_pos_lt {d : ℕ} {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1)
    (hne : ∃ j : Fin d, s j = -1) (n : Fin d → ℕ) :
    cartesianTotalEnergy ħ ω μ (fun _ ↦ 1) n < cartesianTotalEnergy ħ ω μ s n := by
  rw [cartesianTotalEnergy_def, cartesianTotalEnergy_def]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hħ hω)
  obtain ⟨j₀, hj₀⟩ := hne
  linarith [Finset.sum_lt_sum (s := Finset.univ) (f := s) (g := fun _ ↦ (1 : ℝ))
    (fun j _ ↦ by rcases hs j with h | h <;> linarith) ⟨j₀, Finset.mem_univ j₀, by linarith⟩]

/-- Strict energy gap whenever at least one parity differs from `-1` (`0 < ħ`, `0 < ω`). -/
theorem cartesianTotalEnergy_lt_all_neg {d : ℕ} {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1)
    (hne : ∃ j : Fin d, s j = 1) (n : Fin d → ℕ) :
    cartesianTotalEnergy ħ ω μ s n < cartesianTotalEnergy ħ ω μ (fun _ ↦ -1) n := by
  rw [cartesianTotalEnergy_def, cartesianTotalEnergy_def]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hħ hω)
  obtain ⟨j₀, hj₀⟩ := hne
  linarith [Finset.sum_lt_sum (s := Finset.univ) (f := fun _ ↦ (-1 : ℝ)) (g := s)
    (fun j _ ↦ by rcases hs j with h | h <;> linarith) ⟨j₀, Finset.mem_univ j₀, by linarith⟩]

end TotalCartesian

section NonVacuityWitness

/-- Concrete 3D non-vacuity witness at `d = 3`, `ħ = m = ω = 1`, `μ ≡ 1 / 2`, `n ≡ 0`:
for `s ≡ +1` at `x = (1, 1, 1)`, `ψ(x) = exp (-3 / 2) ≠ 0`, `R_j ψ = ψ`, and `H ψ = 3 ψ`,
whereas `s ≡ -1` has strictly higher ground-state energy `6`. -/
theorem cartesian_3d_ground_witness :
    let μ : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let sPos : Fin 3 → ℝ := fun _ ↦ 1
    let sNeg : Fin 3 → ℝ := fun _ ↦ -1
    let n : Fin 3 → ℕ := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    cartesianWavefun 1 1 1 μ sPos n x ≠ 0 ∧ cartesianTotalEnergy 1 1 μ sPos n = 3 ∧
      cartesianTotalEnergy 1 1 μ sNeg n = 6 ∧
      (∀ j : Fin 3, reflectOp j (cartesianWavefun 1 1 1 μ sPos n) x =
        cartesianWavefun 1 1 1 μ sPos n x) ∧
      dunklSchrodingerOp 1 1 μ (harmonicPotential 1 1)
          (cartesianWavefun 1 1 1 μ sPos n) x =
        3 * cartesianWavefun 1 1 1 μ sPos n x := by
  intro μ sPos sNeg n x
  have hpos_E : cartesianTotalEnergy 1 1 μ sPos n = 3 := by
    simp [cartesianTotalEnergy_def, μ, sPos, n]; norm_num
  have hneg_E : cartesianTotalEnergy 1 1 μ sNeg n = 6 := by
    simp [cartesianTotalEnergy_def, μ, sNeg, n]; norm_num
  have hne : cartesianWavefun 1 1 1 μ sPos n x ≠ 0 := by
    simp only [cartesianWavefun_def, sPos, cartesianFactor1D_pos_one, cartesianFactorPos_def, n,
      Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Real.exp_pos _).ne'
  refine ⟨hne, hpos_E, hneg_E, fun j ↦ ?_, ?_⟩
  · simpa [sPos] using reflectOp_cartesianWavefun 1 1 1 μ sPos n j (Or.inl rfl) x
  · rw [← hpos_E]
    exact dunklSchrodingerOp_harmonicPotential_cartesianWavefun one_ne_zero one_ne_zero 1 μ sPos
      (fun _ ↦ Or.inl rfl) n x

end NonVacuityWitness

end Papers.arxiv_2409_12653
