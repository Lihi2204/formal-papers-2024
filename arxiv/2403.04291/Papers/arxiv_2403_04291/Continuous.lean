module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Continuous 2D Poisson–Nernst–Planck System and Periodic Regularity

Continuous spatial and temporal differential operators on `ℝ × ℝ`, the periodic time-space
regularity class `C^{kt}([0, T]; C^{ks}_p(Ω))`, the 2D periodic Poisson–Nernst–Planck (PNP)
solution predicate, electric potential energy, and continuous mass conservation.

## Main declarations

* `partialX`, `partialY`, `partialT`, `laplacian2D`, `divGrad2D`: 2D coordinate, time, Laplacian,
  and divergence-gradient operators.
* `squareIntegral`, `electricEnergy`: square integral on `[aₗ, aₗ + L] × [bₗ, bₗ + L]` and
  continuous electric potential energy `(1 / 2) ∫ |∇ φ|²`.
* `IsBiPeriodic`, `IsPeriodicTimeSpaceSmooth`: bi-periodicity and `C^{kt}([0, T]; C^{ks}_p(Ω))`
  regularity with global derivative bounds, time-space commutation, and separable smoothness.
* `IsPeriodicPNPSolution`, `IsPeriodicPNPSolution.mass_conservation_p`,
  `IsPeriodicPNPSolution.mass_conservation_n`: 2D periodic PNP system and mass conservation.

## Source correspondence

Formalized from `arXiv:2403.04291` (`PNP_mp_arxiv.tex`):
* Section 1 (Eqs. (1.1)–(1.5), (1.7)): continuous PNP system, electric energy, mass law.
* Section 3.1 (Assumption (A)) and Section 4:
  regularity classes `C^3([0, T]; C^4_p(Ω))` and `C^3([0, T]; C^5_p(Ω))`.
-/

@[expose] public section

namespace Papers.arxiv_2403_04291

open MeasureTheory

/-! ### Continuous Differential Operators and Square Integral -/

/-- `k`-th partial derivative in `x` of `f : ℝ × ℝ → ℝ`. -/
noncomputable def partialX (k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedDeriv k (fun x ↦ f (x, q.2)) q.1

/-- `k`-th partial derivative in `y` of `f : ℝ × ℝ → ℝ`. -/
noncomputable def partialY (k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ f (q.1, y)) q.2

/-- `m`-th time derivative within `[0, T]` of `u : ℝ → ℝ × ℝ → ℝ`. -/
noncomputable def partialT (T : ℝ) (m : ℕ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedDerivWithin m (fun s ↦ u s q) (Set.Icc 0 T) t

/-- Two-dimensional spatial Laplacian `Δ f = ∂_x² f + ∂_y² f`. -/
noncomputable def laplacian2D (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialX 2 f q + partialY 2 f q

/-- Two-dimensional divergence-gradient operator `∇ · (w ∇ v)`. -/
noncomputable def divGrad2D (w v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ w (x, q.2) * partialX 1 v (x, q.2)) q.1 +
    deriv (fun y ↦ w (q.1, y) * partialY 1 v (q.1, y)) q.2

/-- Iterated integral over the square `[aₗ, aₗ + L] × [bₗ, bₗ + L]`. -/
noncomputable def squareIntegral (aₗ bₗ L : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in bₗ..(bₗ + L), ∫ x in aₗ..(aₗ + L), f (x, y)

/-- Continuous electric potential energy `(1 / 2) ∫_Ω |∇ φ|²` over `[aₗ, aₗ + L] × [bₗ, bₗ + L]`. -/
noncomputable def electricEnergy (aₗ bₗ L : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2) * squareIntegral aₗ bₗ L (fun q ↦ partialX 1 φ q ^ 2 + partialY 1 φ q ^ 2)

theorem partialX_def (k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialX k f q = iteratedDeriv k (fun x ↦ f (x, q.2)) q.1 := rfl
theorem partialY_def (k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialY k f q = iteratedDeriv k (fun y ↦ f (q.1, y)) q.2 := rfl
theorem partialT_def (T : ℝ) (m : ℕ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    partialT T m u t q = iteratedDerivWithin m (fun s ↦ u s q) (Set.Icc 0 T) t := rfl
theorem laplacian2D_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    laplacian2D f q = partialX 2 f q + partialY 2 f q := rfl
theorem divGrad2D_def (w v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    divGrad2D w v q = deriv (fun x ↦ w (x, q.2) * partialX 1 v (x, q.2)) q.1 +
      deriv (fun y ↦ w (q.1, y) * partialY 1 v (q.1, y)) q.2 := rfl
theorem squareIntegral_def (aₗ bₗ L : ℝ) (f : ℝ × ℝ → ℝ) :
    squareIntegral aₗ bₗ L f = ∫ y in bₗ..(bₗ + L), ∫ x in aₗ..(aₗ + L), f (x, y) := rfl
theorem electricEnergy_def (aₗ bₗ L : ℝ) (φ : ℝ × ℝ → ℝ) :
    electricEnergy aₗ bₗ L φ =
      (1 / 2) * squareIntegral aₗ bₗ L (fun q ↦ partialX 1 φ q ^ 2 + partialY 1 φ q ^ 2) := rfl

@[simp] theorem partialX_zero (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : partialX 0 f q = f q := by
  simp [partialX]
@[simp] theorem partialY_zero (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : partialY 0 f q = f q := by
  simp [partialY]
@[simp] theorem partialT_zero (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    partialT T 0 u t q = u t q := by simp [partialT]

/-- First `x`-partial derivative as a one-variable derivative. -/
theorem partialX_one (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialX 1 f q = deriv (fun x ↦ f (x, q.2)) q.1 := by simp [partialX, iteratedDeriv_one]
/-- First `y`-partial derivative as a one-variable derivative. -/
theorem partialY_one (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialY 1 f q = deriv (fun y ↦ f (q.1, y)) q.2 := by simp [partialY, iteratedDeriv_one]
/-- First time derivative within `[0, T]` as `derivWithin`. -/
theorem partialT_one (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    partialT T 1 u t q = derivWithin (fun s ↦ u s q) (Set.Icc 0 T) t := by
  simp [partialT, iteratedDerivWithin_one]
/-- Successor identity `∂_x^{k+1} f = ∂_x (∂_x^k f)`. -/
theorem partialX_succ (k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialX (k + 1) f q = partialX 1 (partialX k f) q := by simp [partialX, iteratedDeriv_succ]
/-- Successor identity `∂_y^{k+1} f = ∂_y (∂_y^k f)`. -/
theorem partialY_succ (k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialY (k + 1) f q = partialY 1 (partialY k f) q := by simp [partialY, iteratedDeriv_succ]
/-- Successor identity `∂_t^{m+1} u = ∂_t (∂_t^m u)`. -/
theorem partialT_succ (T : ℝ) (m : ℕ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    partialT T (m + 1) u t q = derivWithin (fun s ↦ partialT T m u s q) (Set.Icc 0 T) t := by
  simp [partialT, iteratedDerivWithin_succ]

/-- The square integral of the zero function is `0`. -/
@[simp] theorem squareIntegral_zero (aₗ bₗ L : ℝ) :
    squareIntegral aₗ bₗ L (fun _ ↦ (0 : ℝ)) = 0 := by simp [squareIntegral]
/-- The square integral of a constant `c` over a square of side length `L` is `L ^ 2 * c`. -/
theorem squareIntegral_const (aₗ bₗ L c : ℝ) : squareIntegral aₗ bₗ L (fun _ ↦ c) = L ^ 2 * c := by
  simp only [squareIntegral, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  ring
/-- Scalar linearity of `squareIntegral`. -/
theorem squareIntegral_smul (aₗ bₗ L c : ℝ) (f : ℝ × ℝ → ℝ) :
    squareIntegral aₗ bₗ L (fun q ↦ c * f q) = c * squareIntegral aₗ bₗ L f := by
  simp only [squareIntegral, intervalIntegral.integral_const_mul]
/-- Negation property of `squareIntegral`. -/
theorem squareIntegral_neg (aₗ bₗ L : ℝ) (f : ℝ × ℝ → ℝ) :
    squareIntegral aₗ bₗ L (fun q ↦ -f q) = -squareIntegral aₗ bₗ L f := by
  simp only [squareIntegral, intervalIntegral.integral_neg]

private lemma continuous_innerIntegral_x (aₗ L : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun y ↦ ∫ x in aₗ..(aₗ + L), f (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x ↦ f (x, y)) (hf.comp (continuous_snd.prodMk continuous_fst)) aₗ (aₗ + L)

/-- Additivity of `squareIntegral` for continuous integrands. -/
theorem squareIntegral_add (aₗ bₗ L : ℝ) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    squareIntegral aₗ bₗ L (fun q ↦ f q + g q) =
      squareIntegral aₗ bₗ L f + squareIntegral aₗ bₗ L g := by
  simp only [squareIntegral]
  simp_rw [show ∀ y, (∫ x in aₗ..(aₗ + L), (f (x, y) + g (x, y))) =
      (∫ x in aₗ..(aₗ + L), f (x, y)) + ∫ x in aₗ..(aₗ + L), g (x, y) from fun y ↦
    intervalIntegral.integral_add
      ((hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_add
    ((continuous_innerIntegral_x aₗ L hf).intervalIntegrable _ _)
    ((continuous_innerIntegral_x aₗ L hg).intervalIntegrable _ _)

/-- Subtraction property of `squareIntegral` for continuous integrands. -/
theorem squareIntegral_sub (aₗ bₗ L : ℝ) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    squareIntegral aₗ bₗ L (fun q ↦ f q - g q) =
      squareIntegral aₗ bₗ L f - squareIntegral aₗ bₗ L g := by
  simpa only [sub_eq_add_neg, squareIntegral_neg] using
    squareIntegral_add aₗ bₗ L hf (g := fun q ↦ -g q) hg.neg

/-- Nonnegativity of `squareIntegral` for nonnegative integrands on squares with `0 ≤ L`. -/
theorem squareIntegral_nonneg {aₗ bₗ L : ℝ} (hL : 0 ≤ L) {f : ℝ × ℝ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    0 ≤ squareIntegral aₗ bₗ L f :=
  intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hf (x, y)

/-- Nonnegativity of the continuous electric potential energy for `0 ≤ L`. -/
theorem electricEnergy_nonneg {aₗ bₗ L : ℝ} (hL : 0 ≤ L) (φ : ℝ × ℝ → ℝ) :
    0 ≤ electricEnergy aₗ bₗ L φ :=
  mul_nonneg (by norm_num) (squareIntegral_nonneg hL fun _ ↦ by positivity)

/-! ### Bi-Periodicity and Iterated Fréchet Derivative Representations -/

/-- Periodicity of a spatial function `f : ℝ × ℝ → ℝ` with period `L` in both coordinates. -/
def IsBiPeriodic (L : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ q : ℝ × ℝ, f (q.1 + L, q.2) = f q) ∧ (∀ q : ℝ × ℝ, f (q.1, q.2 + L) = f q)

section BiPeriodic
variable {L : ℝ} {f g : ℝ × ℝ → ℝ}

private lemma IsBiPeriodic.periodic_x (hf : IsBiPeriodic L f) : Function.Periodic f (L, 0) :=
  fun p ↦ by simpa [Prod.add_def] using hf.1 p
private lemma IsBiPeriodic.periodic_y (hf : IsBiPeriodic L f) : Function.Periodic f (0, L) :=
  fun p ↦ by simpa [Prod.add_def] using hf.2 p

/-- Constant functions are bi-periodic. -/
theorem isBiPeriodic_const (L c : ℝ) : IsBiPeriodic L (fun _ : ℝ × ℝ ↦ c) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Sums of bi-periodic functions are bi-periodic. -/
theorem IsBiPeriodic.add (hf : IsBiPeriodic L f) (hg : IsBiPeriodic L g) :
    IsBiPeriodic L (fun q ↦ f q + g q) :=
  ⟨fun q ↦ by dsimp only; rw [hf.1, hg.1], fun q ↦ by dsimp only; rw [hf.2, hg.2]⟩
/-- Products of bi-periodic functions are bi-periodic. -/
theorem IsBiPeriodic.mul (hf : IsBiPeriodic L f) (hg : IsBiPeriodic L g) :
    IsBiPeriodic L (fun q ↦ f q * g q) :=
  ⟨fun q ↦ by dsimp only; rw [hf.1, hg.1], fun q ↦ by dsimp only; rw [hf.2, hg.2]⟩
/-- Scalar multiples of bi-periodic functions are bi-periodic. -/
theorem IsBiPeriodic.const_mul (hf : IsBiPeriodic L f) (c : ℝ) :
    IsBiPeriodic L (fun q ↦ c * f q) :=
  ⟨fun q ↦ by dsimp only; rw [hf.1], fun q ↦ by dsimp only; rw [hf.2]⟩

/-- Iterated Fréchet derivatives of a bi-periodic function are bi-periodic. -/
theorem IsBiPeriodic.iteratedFDeriv (hf : IsBiPeriodic L f) (k : ℕ) :
    (∀ q : ℝ × ℝ, iteratedFDeriv ℝ k f (q.1 + L, q.2) = iteratedFDeriv ℝ k f q) ∧
      (∀ q : ℝ × ℝ, iteratedFDeriv ℝ k f (q.1, q.2 + L) = iteratedFDeriv ℝ k f q) :=
  ⟨fun q ↦ by simpa [Prod.add_def] using hf.periodic_x.iteratedFDeriv k q,
    fun q ↦ by simpa [Prod.add_def] using hf.periodic_y.iteratedFDeriv k q⟩

/-- Partial derivatives in `x` of a bi-periodic function are bi-periodic. -/
theorem IsBiPeriodic.partialX (hf : IsBiPeriodic L f) (k : ℕ) : IsBiPeriodic L (partialX k f) :=
  ⟨fun q ↦ (show Function.Periodic (fun x ↦ f (x, q.2)) L from fun x ↦ hf.1 (x, q.2)).iteratedDeriv
      k q.1,
    fun q ↦ by rw [partialX_def, partialX_def]; congr 1; funext x; exact hf.2 (x, q.2)⟩
/-- Partial derivatives in `y` of a bi-periodic function are bi-periodic. -/
theorem IsBiPeriodic.partialY (hf : IsBiPeriodic L f) (k : ℕ) : IsBiPeriodic L (partialY k f) :=
  ⟨fun q ↦ by rw [partialY_def, partialY_def]; congr 1; funext y; exact hf.1 (q.1, y),
    fun q ↦ (show Function.Periodic (fun y ↦ f (q.1, y)) L from fun y ↦ hf.2 (q.1, y)).iteratedDeriv
      k q.2⟩

end BiPeriodic

private lemma iteratedDeriv_comp_affine {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f)
    (L : ℝ →L[ℝ] ℝ × ℝ) (b : ℝ × ℝ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ f (L s + b)) t = iteratedFDeriv ℝ k f (L t + b) (fun _ ↦ L 1) := by
  have hshift : ContDiff ℝ k (fun z : ℝ × ℝ ↦ f (z + b)) := hf.comp (contDiff_id.add contDiff_const)
  change iteratedDeriv k ((fun z : ℝ × ℝ ↦ f (z + b)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hshift t le_rfl]
  simp [iteratedFDeriv_comp_add_right]

/-- `partialX k f q` equals the `k`-th Fréchet derivative evaluated on `(1, 0), …, (1, 0)`. -/
theorem partialX_eq_iteratedFDeriv {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (q : ℝ × ℝ) :
    partialX k f q = iteratedFDeriv ℝ k f q (fun _ ↦ (1, 0)) := by
  simpa [partialX_def] using
    iteratedDeriv_comp_affine hf (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, q.2) q.1
/-- `partialY k f q` equals the `k`-th Fréchet derivative evaluated on `(0, 1), …, (0, 1)`. -/
theorem partialY_eq_iteratedFDeriv {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (q : ℝ × ℝ) :
    partialY k f q = iteratedFDeriv ℝ k f q (fun _ ↦ (0, 1)) := by
  simpa [partialY_def] using
    iteratedDeriv_comp_affine hf (ContinuousLinearMap.inr ℝ ℝ ℝ) (q.1, 0) q.2

private lemma deriv_iteratedFDeriv_eval {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (k + 1) f)
    (v : Fin k → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (w : ℝ × ℝ) (t : ℝ) (hγ : HasDerivAt γ w t) :
    deriv (fun s ↦ iteratedFDeriv ℝ k f (γ s) v) t =
      iteratedFDeriv ℝ (k + 1) f (γ t) (Fin.cons w v) := by
  let evalV := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ v
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (γ t) :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable (by simp) (γ t)
  have hfull := (evalV.hasFDerivAt.comp (γ t) hd.hasFDerivAt).comp_hasDerivAt t hγ
  rw [show (fun s ↦ iteratedFDeriv ℝ k f (γ s) v) = ((⇑evalV ∘ iteratedFDeriv ℝ k f) ∘ γ) from rfl,
    hfull.deriv, ContinuousLinearMap.comp_apply, iteratedFDeriv_succ_apply_left]; simp [evalV]

/-- Mixed derivative `∂_x (∂_y^k f)` in terms of `iteratedFDeriv ℝ (k + 1)`. -/
theorem partialX_one_partialY_eq_iteratedFDeriv {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (k + 1) f) (q : ℝ × ℝ) :
    partialX 1 (partialY k f) q =
      iteratedFDeriv ℝ (k + 1) f q (Fin.cons (1, 0) (fun _ ↦ (0, 1))) := by
  rw [partialX_one, show (fun x ↦ partialY k f (x, q.2)) =
      fun x ↦ iteratedFDeriv ℝ k f (x, q.2) (fun _ ↦ (0, 1)) from
      funext fun x ↦ partialY_eq_iteratedFDeriv (hf.of_le (by exact_mod_cast Nat.le_succ k)) _]
  exact deriv_iteratedFDeriv_eval hf (fun _ ↦ (0, 1)) (fun x ↦ (x, q.2)) (1, 0) q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
/-- Mixed derivative `∂_y (∂_x^k f)` in terms of `iteratedFDeriv ℝ (k + 1)`. -/
theorem partialY_one_partialX_eq_iteratedFDeriv {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (k + 1) f) (q : ℝ × ℝ) :
    partialY 1 (partialX k f) q =
      iteratedFDeriv ℝ (k + 1) f q (Fin.cons (0, 1) (fun _ ↦ (1, 0))) := by
  rw [partialY_one, show (fun y ↦ partialX k f (q.1, y)) =
      fun y ↦ iteratedFDeriv ℝ k f (q.1, y) (fun _ ↦ (1, 0)) from
      funext fun y ↦ partialX_eq_iteratedFDeriv (hf.of_le (by exact_mod_cast Nat.le_succ k)) _]
  exact deriv_iteratedFDeriv_eval hf (fun _ ↦ (1, 0)) (fun y ↦ (q.1, y)) (0, 1) q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))

private lemma contDiff_of_eq_iteratedFDeriv {m k n : ℕ} {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ n f)
    (h : m + k ≤ n) (v : Fin k → ℝ × ℝ) (hg : ∀ q, g q = iteratedFDeriv ℝ k f q v) :
    ContDiff ℝ m g := by
  let evalV := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ v
  rw [show g = evalV ∘ iteratedFDeriv ℝ k f from funext hg]
  exact evalV.contDiff.comp (hf.iteratedFDeriv_right (by exact_mod_cast h))

/-- Smoothness of `partialX k f` when `f` is `C^n` with `m + k ≤ n`. -/
theorem contDiff_partialX {m k n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ n f) (h : m + k ≤ n) :
    ContDiff ℝ m (partialX k f) :=
  contDiff_of_eq_iteratedFDeriv hf h (fun _ ↦ (1, 0)) fun q ↦
    partialX_eq_iteratedFDeriv (hf.of_le (by exact_mod_cast (Nat.le_add_left k m).trans h)) q
/-- Smoothness of `partialY k f` when `f` is `C^n` with `m + k ≤ n`. -/
theorem contDiff_partialY {m k n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ n f) (h : m + k ≤ n) :
    ContDiff ℝ m (partialY k f) :=
  contDiff_of_eq_iteratedFDeriv hf h (fun _ ↦ (0, 1)) fun q ↦
    partialY_eq_iteratedFDeriv (hf.of_le (by exact_mod_cast (Nat.le_add_left k m).trans h)) q

/-- Product-rule expansion `∇ · (w ∇ v) = ∂_x w · ∂_x v + ∂_y w · ∂_y v + w Δ v`. -/
theorem divGrad2D_eq_expanded {w v : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 2 v)
    (q : ℝ × ℝ) :
    divGrad2D w v q =
      partialX 1 w q * partialX 1 v q + partialY 1 w q * partialY 1 v q +
        w q * laplacian2D v q := by
  have dx : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → DifferentiableAt ℝ (fun x ↦ f (x, q.2)) q.1 :=
    fun hf ↦ (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
  have dy : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → DifferentiableAt ℝ (fun y ↦ f (q.1, y)) q.2 :=
    fun hf ↦ (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2
  rw [divGrad2D_def, deriv_fun_mul (dx hw) (dx (contDiff_partialX hv (m := 1) (k := 1) le_rfl)),
    deriv_fun_mul (dy hw) (dy (contDiff_partialY hv (m := 1) (k := 1) le_rfl)), laplacian2D_def,
    partialX_succ 1 v q, partialY_succ 1 v q, partialX_one w q, partialY_one w q,
    partialX_one (partialX 1 v) q, partialY_one (partialY 1 v) q]; ring

/-! ### Periodic Time-Space Regularity `C^{kt}([0, T]; C^{ks}_p(Ω))` -/

/-- Regularity class `C^{kt}([0, T]; C^{ks}_p(Ω))` on a square of side length `L`:
for every `t ∈ [0, T]`, `u t` is `L`-periodic in both coordinates; for every `k ≤ ks`,
`t ↦ iteratedFDeriv ℝ k (u t) q` is `C^{kt}` on `[0, T]`; for every `m ≤ kt`,
`q ↦ ∂_t^m u(t, q)` is `C^{ks}` on `ℝ × ℝ`; and for all `m ≤ kt`, `k ≤ ks`, the mixed
derivative `∂_t^m D^k_q u` is jointly continuous on `[0, T] × (ℝ × ℝ)` and agrees with
`D^k_q (∂_t^m u)`. -/
def IsPeriodicTimeSpaceSmooth (L T : ℝ) (kt ks : ℕ) (u : ℝ → ℝ × ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, IsBiPeriodic L (u t)) ∧
  (∀ k ≤ ks, ∀ q : ℝ × ℝ,
    ContDiffOn ℝ kt (fun t ↦ iteratedFDeriv ℝ k (u t) q) (Set.Icc 0 T)) ∧
  (∀ m ≤ kt, ∀ t ∈ Set.Icc 0 T,
    ContDiff ℝ ks (fun q : ℝ × ℝ ↦ partialT T m u t q)) ∧
  (∀ m ≤ kt, ∀ k ≤ ks,
    ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) ↦
        iteratedDerivWithin m (fun s ↦ iteratedFDeriv ℝ k (u s) p.2) (Set.Icc 0 T) p.1)
      (Set.Icc 0 T ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
      iteratedFDeriv ℝ k (partialT T m u t) q =
        iteratedDerivWithin m (fun s ↦ iteratedFDeriv ℝ k (u s) q) (Set.Icc 0 T) t)

private lemma clm_iteratedDerivWithin_comp_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {s : Set ℝ} {t : ℝ} {m : ℕ}
    (hf : ContDiffWithinAt ℝ m f s t) (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) :
    iteratedDerivWithin m (L ∘ f) s t = L (iteratedDerivWithin m f s t) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    L.iteratedFDerivWithin_comp_left hf hs ht le_rfl]; rfl

private lemma exists_shift_mem_square {L : ℝ} (hL : 0 < L) (q : ℝ × ℝ) :
    ∃ (q' : ℝ × ℝ) (mx my : ℤ),
      q' ∈ Set.Icc 0 L ×ˢ Set.Icc 0 L ∧ q = q' + mx • (L, (0 : ℝ)) + my • ((0 : ℝ), L) := by
  have h1 : ∀ x : ℝ, x - (⌊x / L⌋ : ℤ) * L ∈ Set.Icc 0 L := fun x ↦
    ⟨by have := (le_div_iff₀ hL).mp (Int.floor_le (x / L)); linarith,
     by have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L)); linarith⟩
  exact ⟨(q.1 - ⌊q.1 / L⌋ * L, q.2 - ⌊q.2 / L⌋ * L), ⌊q.1 / L⌋, ⌊q.2 / L⌋,
    ⟨h1 q.1, h1 q.2⟩, by ext <;> simp [zsmul_eq_mul]⟩

section SmoothAPI
variable {L T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ}

/-- Regularity `IsPeriodicTimeSpaceSmooth` is monotone in `(kt, ks)`. -/
theorem IsPeriodicTimeSpaceSmooth.mono {kt' ks' : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hkt : kt' ≤ kt) (hks : ks' ≤ ks) :
    IsPeriodicTimeSpaceSmooth L T kt' ks' u :=
  ⟨hu.1, fun k hk q ↦ (hu.2.1 k (hk.trans hks) q).of_le (by exact_mod_cast hkt),
    fun m hm t ht ↦ (hu.2.2.1 m (hm.trans hkt) t ht).of_le (by exact_mod_cast hks),
    fun m hm k hk ↦ hu.2.2.2 m (hm.trans hkt) k (hk.trans hks)⟩

/-- Spatial slices `u t` are `C^{ks}` for every `t ∈ [0, T]`. -/
theorem IsPeriodicTimeSpaceSmooth.contDiff_eval
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ ks (u t) := by simpa only [partialT_zero] using hu.2.2.1 0 (Nat.zero_le _) t ht

private lemma IsPeriodicTimeSpaceSmooth.contDiffOn_of_eq {k : ℕ} {op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hk : k ≤ ks) (v : Fin k → ℝ × ℝ)
    (hop : ∀ f, ContDiff ℝ k f → ∀ q, op f q = iteratedFDeriv ℝ k f q v) (q : ℝ × ℝ) :
    ContDiffOn ℝ kt (fun t ↦ op (u t) q) (Set.Icc 0 T) := by
  let evalV := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ v
  exact (evalV.contDiff.comp_contDiffOn (hu.2.1 k hk q)).congr fun _ ht ↦
    hop _ ((hu.contDiff_eval ht).of_le (by exact_mod_cast hk)) q

/-- Time slices `t ↦ u t q` are `C^{kt}` on `[0, T]` for every `q : ℝ × ℝ`. -/
theorem IsPeriodicTimeSpaceSmooth.contDiffOn_eval
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (q : ℝ × ℝ) :
    ContDiffOn ℝ kt (fun t ↦ u t q) (Set.Icc 0 T) :=
  hu.contDiffOn_of_eq (op := id) (Nat.zero_le _) Fin.elim0 (fun _ _ _ ↦ by simp) q
/-- Time traces `t ↦ ∂_x^a u(t, q)` are `C^{kt}` on `[0, T]` for `a ≤ ks`. -/
theorem IsPeriodicTimeSpaceSmooth.contDiffOn_partialX {a : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (ha : a ≤ ks) (q : ℝ × ℝ) :
    ContDiffOn ℝ kt (fun t ↦ partialX a (u t) q) (Set.Icc 0 T) :=
  hu.contDiffOn_of_eq ha (fun _ ↦ (1, 0)) (fun _ hf ↦ partialX_eq_iteratedFDeriv hf) q
/-- Time traces `t ↦ ∂_y^b u(t, q)` are `C^{kt}` on `[0, T]` for `b ≤ ks`. -/
theorem IsPeriodicTimeSpaceSmooth.contDiffOn_partialY {b : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hb : b ≤ ks) (q : ℝ × ℝ) :
    ContDiffOn ℝ kt (fun t ↦ partialY b (u t) q) (Set.Icc 0 T) :=
  hu.contDiffOn_of_eq hb (fun _ ↦ (0, 1)) (fun _ hf ↦ partialY_eq_iteratedFDeriv hf) q

/-- Time derivatives `partialT T m u t` remain bi-periodic in space for `t ∈ [0, T]`. -/
theorem IsPeriodicTimeSpaceSmooth.isBiPeriodic_partialT
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IsBiPeriodic L (partialT T m u t) :=
  ⟨fun q ↦ iteratedDerivWithin_congr (fun s hs ↦ (hu.1 s hs).1 q) ht,
    fun q ↦ iteratedDerivWithin_congr (fun s hs ↦ (hu.1 s hs).2 q) ht⟩

private lemma IsPeriodicTimeSpaceSmooth.iteratedDerivWithin_op_eq {m k : ℕ}
    {op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} (hu : IsPeriodicTimeSpaceSmooth L T kt ks u)
    (hT : 0 < T) (hm : m ≤ kt) (hk : k ≤ ks) (v : Fin k → ℝ × ℝ)
    (hop : ∀ f, ContDiff ℝ k f → ∀ q, op f q = iteratedFDeriv ℝ k f q v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) :
    iteratedDerivWithin m (fun s ↦ op (u s) q) (Set.Icc 0 T) t = op (partialT T m u t) q := by
  let evalV := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ v
  have hcongr : Set.EqOn (fun s ↦ op (u s) q)
      (evalV ∘ fun s ↦ iteratedFDeriv ℝ k (u s) q) (Set.Icc 0 T) := fun _ hs ↦
    hop _ ((hu.contDiff_eval hs).of_le (by exact_mod_cast hk)) q
  rw [iteratedDerivWithin_congr hcongr ht, clm_iteratedDerivWithin_comp_left evalV
      (((hu.2.1 k hk q).of_le (by exact_mod_cast hm)).contDiffWithinAt ht)
      (uniqueDiffOn_Icc hT) ht, ← (hu.2.2.2 m hm k hk).2 t ht q]
  exact (hop _ ((hu.2.2.1 m hm t ht).of_le (by exact_mod_cast hk)) q).symm

/-- Commutation of time derivatives within `[0, T]` and spatial `x`-derivatives. -/
theorem IsPeriodicTimeSpaceSmooth.iteratedDerivWithin_partialX_eq {m a : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hT : 0 < T) (hm : m ≤ kt) (ha : a ≤ ks)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) :
    iteratedDerivWithin m (fun s ↦ partialX a (u s) q) (Set.Icc 0 T) t =
      partialX a (partialT T m u t) q :=
  hu.iteratedDerivWithin_op_eq hT hm ha (fun _ ↦ (1, 0))
    (fun _ hf ↦ partialX_eq_iteratedFDeriv hf) ht q
/-- Commutation of time derivatives within `[0, T]` and spatial `y`-derivatives. -/
theorem IsPeriodicTimeSpaceSmooth.iteratedDerivWithin_partialY_eq {m b : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hT : 0 < T) (hm : m ≤ kt) (hb : b ≤ ks)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) :
    iteratedDerivWithin m (fun s ↦ partialY b (u s) q) (Set.Icc 0 T) t =
      partialY b (partialT T m u t) q :=
  hu.iteratedDerivWithin_op_eq hT hm hb (fun _ ↦ (0, 1))
    (fun _ hf ↦ partialY_eq_iteratedFDeriv hf) ht q

/-- Uniform global bound on `‖iteratedFDeriv ℝ k (partialT T m u t) q‖` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_iteratedFDeriv {m k : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hm : m ≤ kt) (hk : k ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (partialT T m u t) q‖ ≤ M := by
  have hK : IsCompact (Set.Icc 0 T ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hu.2.2.2 m hm k hk).1.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
  refine ⟨max C 0, le_max_right C 0, fun t ht q ↦ ?_⟩
  obtain ⟨q', mx, my, hq', hqeq⟩ := exists_shift_mem_square hL q
  have hper := hu.isBiPeriodic_partialT m ht
  rw [hqeq, (hper.periodic_y.iteratedFDeriv k).zsmul my,
    (hper.periodic_x.iteratedFDeriv k).zsmul mx, (hu.2.2.2 m hm k hk).2 t ht q']
  exact (hC (t, q') ⟨ht, hq'⟩).trans (le_max_left C 0)

private lemma IsPeriodicTimeSpaceSmooth.exists_bound_op {m k : ℕ}
    {op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L)
    (hm : m ≤ kt) (hk : k ≤ ks) (v : Fin k → ℝ × ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (hop : ∀ f, ContDiff ℝ k f → ∀ q, op f q = iteratedFDeriv ℝ k f q v) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ, |op (partialT T m u t) q| ≤ M := by
  obtain ⟨M, hM, hb⟩ := hu.exists_bound_iteratedFDeriv hL hm hk
  refine ⟨M, hM, fun t ht q ↦ ?_⟩
  rw [hop _ ((hu.2.2.1 m hm t ht).of_le (by exact_mod_cast hk)) q, ← Real.norm_eq_abs]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by simpa [hv] using hb t ht q)

/-- Uniform global bound on `|∂_x^k ∂_t^m u(t, q)|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_partialX {m k : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hm : m ≤ kt) (hk : k ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ, |partialX k (partialT T m u t) q| ≤ M :=
  hu.exists_bound_op hL hm hk (fun _ ↦ (1, 0)) (fun _ ↦ by simp)
    (fun _ hf ↦ partialX_eq_iteratedFDeriv hf)
/-- Uniform global bound on `|∂_y^k ∂_t^m u(t, q)|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_partialY {m k : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hm : m ≤ kt) (hk : k ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ, |partialY k (partialT T m u t) q| ≤ M :=
  hu.exists_bound_op hL hm hk (fun _ ↦ (0, 1)) (fun _ ↦ by simp)
    (fun _ hf ↦ partialY_eq_iteratedFDeriv hf)
/-- Uniform global bound on `|∂_t^m u(t, q)|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_partialT {m : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hm : m ≤ kt) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ, |partialT T m u t q| ≤ M := by
  simpa only [partialX_zero] using hu.exists_bound_partialX hL hm (Nat.zero_le ks)
/-- Uniform global bound on `|∂_x (∂_y^k ∂_t^m u(t, q))|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_partialX_one_partialY {m k : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hm : m ≤ kt) (hk : k + 1 ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
      |partialX 1 (partialY k (partialT T m u t)) q| ≤ M :=
  hu.exists_bound_op hL hm hk (Fin.cons (1, 0) (fun _ ↦ (0, 1)))
    (Fin.cases (by simp) fun _ ↦ by simp)
    (fun _ hf ↦ partialX_one_partialY_eq_iteratedFDeriv (by exact_mod_cast hf))
/-- Uniform global bound on `|∂_y (∂_x^k ∂_t^m u(t, q))|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_partialY_one_partialX {m k : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hm : m ≤ kt) (hk : k + 1 ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
      |partialY 1 (partialX k (partialT T m u t)) q| ≤ M :=
  hu.exists_bound_op hL hm hk (Fin.cons (0, 1) (fun _ ↦ (1, 0)))
    (Fin.cases (by simp) fun _ ↦ by simp)
    (fun _ hf ↦ partialY_one_partialX_eq_iteratedFDeriv (by exact_mod_cast hf))

/-- Uniform global bound on `|∂_t^m (∂_x^a u(·, q))|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_iteratedDerivWithin_partialX {m a : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hT : 0 < T)
    (hm : m ≤ kt) (ha : a ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
      |iteratedDerivWithin m (fun s ↦ partialX a (u s) q) (Set.Icc 0 T) t| ≤ M := by
  obtain ⟨M, hM, hbound⟩ := hu.exists_bound_partialX hL hm ha
  exact ⟨M, hM, fun t ht q ↦ by
    rw [hu.iteratedDerivWithin_partialX_eq hT hm ha ht q]; exact hbound t ht q⟩
/-- Uniform global bound on `|∂_t^m (∂_y^b u(·, q))|` over `[0, T] × ℝ²`. -/
theorem IsPeriodicTimeSpaceSmooth.exists_bound_iteratedDerivWithin_partialY {m b : ℕ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hL : 0 < L) (hT : 0 < T)
    (hm : m ≤ kt) (hb : b ≤ ks) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
      |iteratedDerivWithin m (fun s ↦ partialY b (u s) q) (Set.Icc 0 T) t| ≤ M := by
  obtain ⟨M, hM, hbound⟩ := hu.exists_bound_partialY hL hm hb
  exact ⟨M, hM, fun t ht q ↦ by
    rw [hu.iteratedDerivWithin_partialY_eq hT hm hb ht q]; exact hbound t ht q⟩

end SmoothAPI

private lemma iteratedFDeriv_const_add_mul {k : ℕ} (hk : k ≠ 0) (c a : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ k g) (q : ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun x ↦ c + a * g x) q = a • iteratedFDeriv ℝ k g q := by
  rw [show (fun x ↦ c + a * g x) = (fun _ ↦ c) + fun x ↦ a • g x from rfl,
    iteratedFDeriv_add_apply contDiff_const.contDiffAt (hg.const_smul a).contDiffAt,
    iteratedFDeriv_const_of_ne hk, Pi.zero_apply, zero_add]
  exact iteratedFDeriv_const_smul_apply (R := ℝ) (a := a) hg.contDiffAt

/-- Separable functions `c + f(t) * g(q)` belong to `C^{kt}([0, T]; C^{ks}_p(Ω))` whenever `f` is
`C^{kt}` on `[0, T]` and `g` is `C^{ks}` and bi-periodic on `ℝ × ℝ`. -/
theorem isPeriodicTimeSpaceSmooth_const_add_mul {L T : ℝ} {kt ks : ℕ} (c : ℝ)
    {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ kt f (Set.Icc 0 T)) (hg : ContDiff ℝ ks g) (hper : IsBiPeriodic L g) :
    IsPeriodicTimeSpaceSmooth L T kt ks (fun t q ↦ c + f t * g q) := by
  let u : ℝ → ℝ × ℝ → ℝ := fun t q ↦ c + f t * g q
  let Φ₀ : ℝ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ℝ × ℝ) ℝ :=
    (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.toContinuousLinearMap
  have hΦ₀ : ∀ (h : ℝ × ℝ → ℝ) q, iteratedFDeriv ℝ 0 h q = Φ₀ (h q) := fun _ _ ↦ by ext v; simp [Φ₀]
  have huniq := uniqueDiffOn_Icc hT
  have hpt : ∀ m ≤ kt, ∀ t ∈ Set.Icc 0 T, ∀ q, partialT T m u t q =
      (if m = 0 then c else 0) + iteratedDerivWithin m f (Set.Icc 0 T) t * g q := by
    intro m hm t ht q
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [u]
    · have hfm : ContDiffOn ℝ m f (Set.Icc 0 T) := hf.of_le (by exact_mod_cast hm)
      have hconst : iteratedDerivWithin m (fun _ : ℝ ↦ c) (Set.Icc 0 T) t = 0 := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_const_of_ne hmpos.ne' c (Set.Icc 0 T), Pi.zero_apply]; rfl
      have hmul : iteratedDerivWithin m (fun s ↦ f s * g q) (Set.Icc 0 T) t =
          iteratedDerivWithin m f (Set.Icc 0 T) t * g q := by
        simpa only [smul_eq_mul] using
          iteratedDerivWithin_smul_const ht huniq (hfm.contDiffWithinAt ht) (v := g q)
      have hadd := iteratedDerivWithin_add (f := fun _ : ℝ ↦ c) (g := fun s ↦ f s * g q)
        ht huniq (contDiffOn_const.contDiffWithinAt ht)
        ((hfm.mul contDiffOn_const).contDiffWithinAt ht)
      simp only [hmpos.ne', ↓reduceIte, zero_add, partialT_def]
      change iteratedDerivWithin m ((fun _ ↦ c) + fun s ↦ f s * g q) (Set.Icc 0 T) t = _
      rw [hadd, hconst, zero_add, hmul]
  have hfst : Set.MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ)
      (Set.Icc 0 T ×ˢ Set.univ) (Set.Icc 0 T) := fun _ hp ↦ hp.1
  refine ⟨fun t _ ↦ (isBiPeriodic_const L c).add (hper.const_mul (f t)), ?_, ?_, ?_⟩
  · intro k hk q
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [show (fun t ↦ iteratedFDeriv ℝ 0 (u t) q) = fun t ↦ Φ₀ (c + f t * g q) from
        funext fun t ↦ hΦ₀ (u t) q]
      exact Φ₀.contDiff.comp_contDiffOn (contDiffOn_const.add (hf.mul contDiffOn_const))
    · have hgk : ContDiff ℝ k g := hg.of_le (by exact_mod_cast hk)
      rw [show (fun t ↦ iteratedFDeriv ℝ k (u t) q) = fun t ↦ f t • iteratedFDeriv ℝ k g q from
        funext fun t ↦ iteratedFDeriv_const_add_mul hkpos.ne' c (f t) hgk q]
      exact hf.smul contDiffOn_const
  · intro m hm t ht
    rw [show (fun q ↦ partialT T m u t q) =
        fun q ↦ (if m = 0 then c else 0) + iteratedDerivWithin m f (Set.Icc 0 T) t * g q from
        funext (hpt m hm t ht)]
    exact contDiff_const.add (contDiff_const.mul hg)
  · intro m hm k hk
    have hfm : ContDiffOn ℝ m f (Set.Icc 0 T) := hf.of_le (by exact_mod_cast hm)
    have hcf := (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) huniq).comp
      continuousOn_fst hfst
    have hgk : ContDiff ℝ k g := hg.of_le (by exact_mod_cast hk)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hfn0 : ∀ (p : ℝ × (ℝ × ℝ)), p.1 ∈ Set.Icc 0 T →
          iteratedDerivWithin m (fun s ↦ iteratedFDeriv ℝ 0 (u s) p.2) (Set.Icc 0 T) p.1 =
            Φ₀ (partialT T m u p.1 p.2) := fun p hp ↦ by
        rw [show (fun s ↦ iteratedFDeriv ℝ 0 (u s) p.2) = Φ₀ ∘ fun s ↦ u s p.2 from
          funext fun s ↦ hΦ₀ (u s) p.2, clm_iteratedDerivWithin_comp_left Φ₀
          ((contDiffOn_const.add (hfm.mul contDiffOn_const)).contDiffWithinAt hp) huniq hp]; rfl
      refine ⟨(Φ₀.continuous.comp_continuousOn
        ((continuousOn_const (c := if m = 0 then c else 0)).add
          (hcf.mul (hg.continuous.comp continuous_snd).continuousOn))).congr fun p hp ↦ by
            rw [hfn0 p hp.1, hpt m hm p.1 hp.1]; rfl,
        fun t ht q ↦ by rw [hfn0 (t, q) ht, hΦ₀]⟩
    · have hfnk : ∀ (p : ℝ × (ℝ × ℝ)), p.1 ∈ Set.Icc 0 T →
          iteratedDerivWithin m (fun s ↦ iteratedFDeriv ℝ k (u s) p.2) (Set.Icc 0 T) p.1 =
            iteratedDerivWithin m f (Set.Icc 0 T) p.1 • iteratedFDeriv ℝ k g p.2 := fun p hp ↦ by
        rw [show (fun s ↦ iteratedFDeriv ℝ k (u s) p.2) =
            fun s ↦ f s • iteratedFDeriv ℝ k g p.2 from
            funext fun s ↦ iteratedFDeriv_const_add_mul hkpos.ne' c (f s) hgk p.2,
          iteratedDerivWithin_smul_const hp huniq (hfm.contDiffWithinAt hp)]
      refine ⟨(hcf.smul ((hg.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
          continuous_snd).continuousOn).congr fun p hp ↦ hfnk p hp.1, fun t ht q ↦ ?_⟩
      rw [hfnk (t, q) ht, show partialT T m u t =
          fun x ↦ (if m = 0 then c else 0) + iteratedDerivWithin m f (Set.Icc 0 T) t * g x from
          funext (hpt m hm t ht), iteratedFDeriv_const_add_mul hkpos.ne' _ _ hgk q]

/-! ### Continuous PNP Solution Predicate and Conservation Laws -/

/-- Exact periodic solution `(p, n, φ)` of the 2D Poisson–Nernst–Planck system on
`[aₗ, aₗ + L] × [bₗ, bₗ + L]` over `[0, T]`, incorporating nonnegativity, positive equal initial
masses, zero-mean electric potential, and the coupled PDE system. -/
def IsPeriodicPNPSolution (aₗ bₗ L T : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ, 0 ≤ p t q ∧ 0 ≤ n t q) ∧
  (0 < squareIntegral aₗ bₗ L (p 0) ∧
    squareIntegral aₗ bₗ L (p 0) = squareIntegral aₗ bₗ L (n 0)) ∧
  (∀ t ∈ Set.Icc 0 T, squareIntegral aₗ bₗ L (φ t) = 0) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ q : ℝ × ℝ,
    partialT T 1 p t q = laplacian2D (p t) q + divGrad2D (p t) (φ t) q ∧
    partialT T 1 n t q = laplacian2D (n t) q - divGrad2D (n t) (φ t) q ∧
    -laplacian2D (φ t) q = p t q - n t q)

private lemma intervalIntegral_swap_continuousOn {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap
    ((hF.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

private lemma integral_deriv_periodic_eq_zero {a L : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : g (a + L) = g a) : ∫ x in a..(a + L), deriv g x = 0 := by
  have hcont : Continuous (deriv g) := by
    rw [show deriv g = fun x ↦ fderiv ℝ g x 1 from
      funext fun x ↦ ((hg.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv]
    exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt)
    (hcont.intervalIntegrable a (a + L)), hper, sub_self]

/-- The square integral of `∂_x f` vanishes for any `C¹` bi-periodic function `f`. -/
theorem squareIntegral_partialX_eq_zero_of_biPeriodic (aₗ bₗ L : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : IsBiPeriodic L f) :
    squareIntegral aₗ bₗ L (partialX 1 f) = 0 := by
  rw [squareIntegral_def]
  simp [show ∀ y, (∫ x in aₗ..(aₗ + L), partialX 1 f (x, y)) = 0 from fun y ↦ by
    simp_rw [partialX_one]
    exact integral_deriv_periodic_eq_zero (hf.comp (contDiff_id.prodMk contDiff_const))
      (hper.1 (aₗ, y))]
/-- The square integral of `∂_y f` vanishes for any `C¹` bi-periodic function `f`. -/
theorem squareIntegral_partialY_eq_zero_of_biPeriodic (aₗ bₗ L : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : IsBiPeriodic L f) :
    squareIntegral aₗ bₗ L (partialY 1 f) = 0 := by
  rw [squareIntegral_def, ← intervalIntegral_swap_continuousOn
    (F := fun x y ↦ partialY 1 f (x, y))
    (contDiff_partialY hf (m := 0) (k := 1) le_rfl).continuous.continuousOn]
  simp [show ∀ x, (∫ y in bₗ..(bₗ + L), partialY 1 f (x, y)) = 0 from fun x ↦ by
    simp_rw [partialY_one]
    exact integral_deriv_periodic_eq_zero (hf.comp (contDiff_const.prodMk contDiff_id))
      (hper.2 (x, bₗ))]
/-- Both first-order partial derivatives of a `C¹` bi-periodic function have zero square
integral. -/
theorem squareIntegral_deriv_eq_zero_of_biPeriodic (aₗ bₗ L : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : IsBiPeriodic L f) :
    squareIntegral aₗ bₗ L (partialX 1 f) = 0 ∧ squareIntegral aₗ bₗ L (partialY 1 f) = 0 :=
  ⟨squareIntegral_partialX_eq_zero_of_biPeriodic aₗ bₗ L hf hper,
    squareIntegral_partialY_eq_zero_of_biPeriodic aₗ bₗ L hf hper⟩

private lemma divGrad2D_eq_partials (w v : ℝ × ℝ → ℝ) :
    divGrad2D w v = fun q ↦ partialX 1 (fun q' ↦ w q' * partialX 1 v q') q +
      partialY 1 (fun q' ↦ w q' * partialY 1 v q') q :=
  funext fun q ↦ by rw [divGrad2D_def, partialX_one, partialY_one]

/-- The square integral of `Δ f` vanishes for any `C²` bi-periodic function `f`. -/
theorem squareIntegral_laplacian2D_eq_zero (aₗ bₗ L : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : IsBiPeriodic L f) :
    squareIntegral aₗ bₗ L (laplacian2D f) = 0 := by
  have hfx := contDiff_partialX hf (m := 1) (k := 1) le_rfl
  have hfy := contDiff_partialY hf (m := 1) (k := 1) le_rfl
  rw [show laplacian2D f = fun q ↦ partialX 1 (partialX 1 f) q + partialY 1 (partialY 1 f) q from
      funext fun q ↦ by rw [laplacian2D_def, partialX_succ 1 f q, partialY_succ 1 f q],
    squareIntegral_add aₗ bₗ L (contDiff_partialX hfx (m := 0) (k := 1) le_rfl).continuous
      (contDiff_partialY hfy (m := 0) (k := 1) le_rfl).continuous,
    squareIntegral_partialX_eq_zero_of_biPeriodic aₗ bₗ L hfx (hper.partialX 1),
    squareIntegral_partialY_eq_zero_of_biPeriodic aₗ bₗ L hfy (hper.partialY 1), add_zero]

/-- The square integral of `∇ · (w ∇ v)` vanishes for `C¹` bi-periodic `w` and `C²` bi-periodic
`v`. -/
theorem squareIntegral_divGrad2D_eq_zero (aₗ bₗ L : ℝ) {w v : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 2 v)
    (hw_per : IsBiPeriodic L w) (hv_per : IsBiPeriodic L v) :
    squareIntegral aₗ bₗ L (divGrad2D w v) = 0 := by
  have hwx := hw.mul (contDiff_partialX hv (m := 1) (k := 1) le_rfl)
  have hwy := hw.mul (contDiff_partialY hv (m := 1) (k := 1) le_rfl)
  rw [divGrad2D_eq_partials,
    squareIntegral_add aₗ bₗ L (contDiff_partialX hwx (m := 0) (k := 1) le_rfl).continuous
      (contDiff_partialY hwy (m := 0) (k := 1) le_rfl).continuous,
    squareIntegral_partialX_eq_zero_of_biPeriodic aₗ bₗ L hwx (hw_per.mul (hv_per.partialX 1)),
    squareIntegral_partialY_eq_zero_of_biPeriodic aₗ bₗ L hwy (hw_per.mul (hv_per.partialY 1)),
    add_zero]

private lemma continuousOn_partialT_one {L T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hkt : 1 ≤ kt) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ partialT T 1 u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ) := by
  let eval0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ ℝ × ℝ) ℝ Fin.elim0
  refine (eval0.continuous.comp_continuousOn (hu.2.2.2 1 hkt 0 (Nat.zero_le _)).1).congr
    fun p hp ↦ by dsimp only [Function.comp_apply]
                  rw [← (hu.2.2.2 1 hkt 0 (Nat.zero_le _)).2 p.1 hp.1 p.2]; simp [eval0]

private lemma continuousOn_comp_map {α : Type*} [TopologicalSpace α]
    {F : ℝ × (ℝ × ℝ) → ℝ} {S : Set (ℝ × (ℝ × ℝ))} {A : Set α}
    (hF : ContinuousOn F S) (φ : α → ℝ × (ℝ × ℝ)) (hφ : Continuous φ)
    (hA : ∀ x ∈ A, φ x ∈ S) : ContinuousOn (fun x ↦ F (φ x)) A := hF.comp hφ.continuousOn hA

private lemma ftc_partialT_one {L T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hkt : 1 ≤ kt)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (q : ℝ × ℝ) :
    u t q - u 0 q = ∫ s in (0 : ℝ)..t, partialT T 1 u s q := by
  have hcd : ContDiffOn ℝ 1 (fun s ↦ u s q) (Set.Icc 0 T) :=
    (hu.contDiffOn_eval q).of_le (by exact_mod_cast hkt)
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hderiv :
      ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ u r q) (partialT T 1 u s q) s := fun s hs ↦ by
    have hnhds : Set.Icc 0 T ∈ nhds s := Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)
    rw [partialT_one, derivWithin_of_mem_nhds hnhds]
    exact ((hcd.differentiableOn (by simp) s (hsub ⟨hs.1.le, hs.2.le⟩)).differentiableAt
      hnhds).hasDerivAt
  have hcs := continuousOn_comp_map (continuousOn_partialT_one hu hkt) (fun s ↦ (s, q))
    (by fun_prop) fun s hs ↦ ⟨hsub hs, Set.mem_univ _⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hcd.continuousOn.mono hsub) hderiv (hcs.intervalIntegrable_of_Icc ht.1)).symm

private lemma integrableOn_inner_x_partialT {aₗ bₗ L T : ℝ} {kt ks : ℕ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hkt : 1 ≤ kt) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (Function.uncurry (fun y s ↦ ∫ x in aₗ..(aₗ + L), partialT T 1 u s (x, y)))
      (Set.uIoc bₗ (bₗ + L) ×ˢ Set.uIoc 0 t) := by
  let S := Set.uIoc bₗ (bₗ + L) ×ˢ Set.uIoc 0 t; let Ix := Set.uIoc aₗ (aₗ + L)
  have hcont3 := continuousOn_comp_map (continuousOn_partialT_one hu hkt)
    (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2, (z.2, z.1.1))) (by fun_prop)
    (A := (Set.uIcc bₗ (bₗ + L) ×ˢ Set.uIcc 0 t) ×ˢ Set.uIcc aₗ (aₗ + L)) fun z hz ↦ by
      have hs : z.1.2 ∈ Set.Icc 0 t := by simpa [Set.uIcc_of_le ht.1] using hz.1.2
      exact ⟨⟨hs.1, hs.2.trans ht.2⟩, Set.mem_univ _⟩
  have hint3 : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ partialT T 1 u z.1.2 (z.2, z.1.1))
      ((volume.restrict S).prod (volume.restrict Ix)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcont3.integrableOn_compact ((isCompact_uIcc.prod isCompact_uIcc).prod isCompact_uIcc))
      |>.mono_set (Set.prod_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        Set.Ioc_subset_Icc_self)
  change Integrable _ (volume.restrict S)
  rcases le_total aₗ (aₗ + L) with hle | hle
  · rw [show Function.uncurry (fun y s ↦ ∫ x in aₗ..(aₗ + L), partialT T 1 u s (x, y)) =
        fun p : ℝ × ℝ ↦ ∫ x in Ix, partialT T 1 u p.2 (x, p.1) from by
        ext ⟨y, s⟩; simp [Ix, Set.uIoc_of_le hle, intervalIntegral.integral_of_le hle]]
    exact hint3.integral_prod_left
  · rw [show Function.uncurry (fun y s ↦ ∫ x in aₗ..(aₗ + L), partialT T 1 u s (x, y)) =
        fun p : ℝ × ℝ ↦ -(∫ x in Ix, partialT T 1 u p.2 (x, p.1)) from by
        ext ⟨y, s⟩; simp [Ix, Set.uIoc_of_ge hle, intervalIntegral.integral_of_ge hle]]
    exact hint3.integral_prod_left.neg

/-- Fundamental theorem of calculus + Fubini identity for `squareIntegral`:
`∫_Ω u(t) - ∫_Ω u(0) = ∫_0^t ∫_Ω ∂_t u(s) ds`. -/
theorem squareIntegral_sub_eq_integral_partialT {aₗ bₗ L T : ℝ} {kt ks : ℕ}
    {u : ℝ → ℝ × ℝ → ℝ} (hu : IsPeriodicTimeSpaceSmooth L T kt ks u) (hkt : 1 ≤ kt)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    squareIntegral aₗ bₗ L (u t) - squareIntegral aₗ bₗ L (u 0) =
      ∫ s in (0 : ℝ)..t, squareIntegral aₗ bₗ L (partialT T 1 u s) := by
  rw [← squareIntegral_sub aₗ bₗ L (hu.contDiff_eval ht).continuous
      (hu.contDiff_eval ⟨le_rfl, ht.1.trans ht.2⟩).continuous]
  simp_rw [squareIntegral_def, show ∀ y, (∫ x in aₗ..(aₗ + L), (u t (x, y) - u 0 (x, y))) =
      ∫ s in (0 : ℝ)..t, ∫ x in aₗ..(aₗ + L), partialT T 1 u s (x, y) from fun y ↦ by
    simp_rw [ftc_partialT_one hu hkt ht]
    refine intervalIntegral_swap_continuousOn ?_
    rw [show Function.uncurry (fun x s ↦ partialT T 1 u s (x, y)) =
        fun p : ℝ × ℝ ↦ partialT T 1 u p.2 (p.1, y) from by ext ⟨x, s⟩; rfl]
    exact continuousOn_comp_map (continuousOn_partialT_one hu hkt)
      (fun p : ℝ × ℝ ↦ (p.2, (p.1, y))) (by fun_prop) fun p hp ↦ by
      have hs : p.2 ∈ Set.Icc 0 t := by simpa [Set.uIcc_of_le ht.1] using hp.2
      exact ⟨⟨hs.1, hs.2.trans ht.2⟩, Set.mem_univ _⟩]
  exact intervalIntegral_intervalIntegral_swap (integrableOn_inner_x_partialT hu hkt ht)

private lemma mass_conservation_of_signed_pde {aₗ bₗ L T : ℝ} {u φ : ℝ → ℝ × ℝ → ℝ} (σ : ℝ)
    (hu : IsPeriodicTimeSpaceSmooth L T 1 2 u) (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ)
    (hpde : ∀ s ∈ Set.Icc 0 T, ∀ q,
      partialT T 1 u s q = laplacian2D (u s) q + σ * divGrad2D (u s) (φ s) q)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    squareIntegral aₗ bₗ L (u t) = squareIntegral aₗ bₗ L (u 0) := by
  have hzero : ∀ s ∈ Set.uIcc 0 t, squareIntegral aₗ bₗ L (partialT T 1 u s) = 0 := fun s hs ↦ by
    have hs' : s ∈ Set.Icc 0 t := by simpa [Set.uIcc_of_le ht.1] using hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs'.1, hs'.2.trans ht.2⟩
    have huc := hu.contDiff_eval hsT; have hφc := hφ.contDiff_eval hsT
    have hu1 : ContDiff ℝ 1 (u s) := huc.of_le one_le_two
    have hlap : Continuous (laplacian2D (u s)) :=
      (contDiff_partialX huc (m := 0) (k := 2) le_rfl).continuous.add
        (contDiff_partialY huc (m := 0) (k := 2) le_rfl).continuous
    have hdg : Continuous (fun q ↦ σ * divGrad2D (u s) (φ s) q) := by
      rw [divGrad2D_eq_partials]
      exact continuous_const.mul
        ((contDiff_partialX (hu1.mul (contDiff_partialX hφc (m := 1) (k := 1) le_rfl))
            (m := 0) (k := 1) le_rfl).continuous.add
          (contDiff_partialY (hu1.mul (contDiff_partialY hφc (m := 1) (k := 1) le_rfl))
            (m := 0) (k := 1) le_rfl).continuous)
    rw [show partialT T 1 u s = fun q ↦ laplacian2D (u s) q + σ * divGrad2D (u s) (φ s) q from
        funext (hpde s hsT), squareIntegral_add aₗ bₗ L hlap hdg, squareIntegral_smul,
      squareIntegral_laplacian2D_eq_zero aₗ bₗ L huc (hu.1 s hsT),
      squareIntegral_divGrad2D_eq_zero aₗ bₗ L hu1 hφc (hu.1 s hsT) (hφ.1 s hsT)]; ring
  exact sub_eq_zero.mp <| (squareIntegral_sub_eq_integral_partialT hu le_rfl ht).trans <| by
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Continuous mass conservation for the positive ion concentration `p`:
`∫_Ω p(t) = ∫_Ω p(0)` for all `t ∈ [0, T]`. -/
theorem IsPeriodicPNPSolution.mass_conservation_p {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 1 2 p) (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    squareIntegral aₗ bₗ L (p t) = squareIntegral aₗ bₗ L (p 0) :=
  mass_conservation_of_signed_pde 1 hp hφ
    (fun s hs q ↦ by simpa only [one_mul] using (hsol.2.2.2 s hs q).1) ht
/-- Continuous mass conservation for the negative ion concentration `n`:
`∫_Ω n(t) = ∫_Ω n(0)` for all `t ∈ [0, T]`. -/
theorem IsPeriodicPNPSolution.mass_conservation_n {aₗ bₗ L T : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hn : IsPeriodicTimeSpaceSmooth L T 1 2 n) (hφ : IsPeriodicTimeSpaceSmooth L T 1 2 φ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    squareIntegral aₗ bₗ L (n t) = squareIntegral aₗ bₗ L (n 0) :=
  mass_conservation_of_signed_pde (-1) hn hφ
    (fun s hs q ↦ by have h := (hsol.2.2.2 s hs q).2.1; linarith) ht

end Papers.arxiv_2403_04291
