module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.HarmonicStructure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2406_19510.Defs
public import Papers.arxiv_2406_19510.IntervalSpectral
public import Papers.arxiv_2406_19510.SierpinskiGasket
public import Papers.arxiv_2406_19510.WeightedSampling
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Drift Laplacian, Sierpiński Walk Dimension, and Open Conjectures

Formalization of the Section 5 drift Laplacian operator, its linear coordinate-scaling and `L²(g²)`
symmetry identities, the Sierpiński gasket walk-dimension scaling identity, and all eight open
conjectures from Sections 4.5, 5, and 6.3 of Akwei et al., *Convergence, optimization and stability
of singular eigenmaps* (`arXiv:2406.19510v2`), isolated in `namespace Papers.arxiv_2406_19510`.
All proved theorems hold under standard Lean axioms; every open conjecture is defined strictly as a
`Prop` predicate without axiomatization.

## Main declarations

- **Section 5 drift Laplacian & proved identities**: `driftLaplacian`, `driftLaplacian_def`,
  `driftLaplacian_apply`, `driftLaplacian_const`, `driftLaplacian_comp_mul`,
  `driftLaplacian_comp_mul_density`, `weightedDirichletEnergy_sq_eq_integral_driftLaplacian`,
  `erratum_driftLaplacian_dirichletForm_factor_two`.
- **Section 6.3 walk-dimension exponent**: `sgWalkDimension`, `sgWalkDimension_def`,
  `two_lt_sgWalkDimension`, `rpow_neg_sgWalkDimension_two_pow`,
  `rpow_neg_sgWalkDimension_inv_two_pow`.
- **Sierpiński gasket structural predicates**: `IsSierpinskiSymmetry`,
  `isSierpinskiSymmetry_def`, `isSierpinskiSymmetry_one`, `HasZeroSGNormalDeriv`,
  `hasZeroSGNormalDeriv_def`, `hasZeroSGNormalDeriv_const`, `sgGraphEnergy`, `IsSGFiniteEnergy`,
  `IsKigamiNeumannLaplacian`, `isKigamiNeumannLaplacian_unique`,
  `isKigamiNeumannLaplacian_apply_const`.
- **Open conjectures (`Prop` definitions)**:
  - `ConjectureBetterConvergence` (`\label{conj:betterconvergence}`, L788–790)
  - `ConjectureWeightedEigenmapApprox` (`\label{conj-BN-GK}`, L863–869)
  - `ConjectureDirichletFormDiscretization` (`\label{conj-BGLK}`, L880–882)
  - `ConjectureSierpinskiCellularConvergence` (`\label{Sierpinski-conj}`, L970–976)
  - `ConjectureSierpinskiRandomGraphRate` (`\label{conj:SGlapbyrandgraphs}`, L990–997)
  - `ConjectureSierpinskiRandomRotation` (`\label{conj-conv-rot}`, L1003–1006)
  - `ConjectureSierpinskiEuclideanSpectral` (`\label{conj-conv2}`, L1008–1010)
  - `ConjectureSierpinskiEuclideanWeakNotStrong` (`\label{conj-no-conv3}`, L1017–1019)

## Source correspondence

- `\label{conj:betterconvergence}` (L788–790): `ConjectureBetterConvergence`.
- `\label{eq-Delta-g}` (L866), coordinate-scaling remark (L870), and L873–875: `driftLaplacian`,
  `driftLaplacian_comp_mul`, `driftLaplacian_comp_mul_density`,
  `weightedDirichletEnergy_sq_eq_integral_driftLaplacian`,
  `erratum_driftLaplacian_dirichletForm_factor_two`.
- `\label{conj-BN-GK}` (L863–869): `ConjectureWeightedEigenmapApprox`.
- `\label{conj-BGLK}` (L880–882): `ConjectureDirichletFormDiscretization`.
- Walk-dimension scaling `5^m` / `log 5 / log 2` (L948, L973): `sgWalkDimension`,
  `two_lt_sgWalkDimension`, `rpow_neg_sgWalkDimension_two_pow`,
  `rpow_neg_sgWalkDimension_inv_two_pow`.
- `\label{Sierpinski-conj}` (L970–976): `ConjectureSierpinskiCellularConvergence`.
- `\label{conj:SGlapbyrandgraphs}` (L990–997): `ConjectureSierpinskiRandomGraphRate`.
- `\label{conj-conv-rot}` (L1003–1006): `ConjectureSierpinskiRandomRotation`.
- `\label{conj-conv2}` (L1008–1010): `ConjectureSierpinskiEuclideanSpectral`.
- `\label{conj-no-conv3}` (L1017–1019): `ConjectureSierpinskiEuclideanWeakNotStrong`.

## Formalization Notes and notation notes

- **Factor-of-two discrepancy (L873–875)**: L873 states that `\eqref{eq-Delta-g}`,
  `\mathcal{L}_{(g)} f = -2 (g'/g) f' - f''`, is associated to the Dirichlet form `\mathcal{E}_g`
  with weight `g` in `\eqref{eq-weak-Lp}`. In fact, `\mathcal{L}_{(g)}` is symmetric with respect
  to `g² dx` (`weightedDirichletEnergy_sq_eq_integral_driftLaplacian`), whereas pairing
  `\mathcal{L}_{(g)}` with weight `g dx` disagrees with `\mathcal{E}_g(f)`, witnessed by the
  Gaussian `g(x) = f(x) = exp(-x² / 2)` (`erratum_driftLaplacian_dirichletForm_factor_two`).
- **Notation typos in Section 6.3 (L986 & L993)**: L986 omits `≤ ε` in the index set
  `{x_j : d_cell(x, x_j)}` and writes `f(x_j) - f(x_k)` instead of `f(x_j) - f(x)` (corrected in
  `cellularRandomGraphLaplacian`); L993 writes `\mathcal{L}_ε(ω)` instead of
  `\mathcal{L}_{ε,n}(ω)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Section 5 Drift Laplacian, Coordinate Scaling, and Symmetry Measure -/

section DriftLaplacian

open Filter MeasureTheory Topology

/-- Drift Laplacian `\mathcal{L}_{(g)} f(x) = -2 (g'(x) / g(x)) f'(x) - f''(x)` from
`\label{eq-Delta-g}` (L866). -/
def driftLaplacian (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * (deriv g x / g x) * deriv f x - deriv (deriv f) x

/-- Definitional unfolding of `driftLaplacian`. -/
lemma driftLaplacian_def (g f : ℝ → ℝ) (x : ℝ) :
    driftLaplacian g f x = -2 * (deriv g x / g x) * deriv f x - deriv (deriv f) x := rfl

/-- Evaluation lemma for `driftLaplacian`. -/
@[simp, grind =]
lemma driftLaplacian_apply (g f : ℝ → ℝ) (x : ℝ) :
    driftLaplacian g f x = -2 * (deriv g x / g x) * deriv f x - deriv (deriv f) x := rfl

/-- Constant functions are annihilated by `driftLaplacian`. -/
lemma driftLaplacian_const (g : ℝ → ℝ) (c x : ℝ) :
    driftLaplacian g (fun _ ↦ c) x = 0 := by
  simp [deriv_const']

/-- **Coordinate-scaling theorem (L870)**: under a linear change of coordinates `x ↦ a * x` and
arbitrary nonzero density rescaling `c ≠ 0`, `driftLaplacian` scales by the multiplicative factor
`a ^ 2`. -/
theorem driftLaplacian_comp_mul {g f : ℝ → ℝ} {a c x : ℝ} (hc : c ≠ 0)
    (hg : DifferentiableAt ℝ g (a * x)) (hf : Differentiable ℝ f)
    (hf' : DifferentiableAt ℝ (deriv f) (a * x)) :
    driftLaplacian (fun t ↦ c * g (a * t)) (fun t ↦ f (a * t)) x =
      a ^ 2 * driftLaplacian g f (a * x) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a * s) a t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul a
  have hdg : deriv (fun t ↦ c * g (a * t)) x = c * (deriv g (a * x) * a) := by
    have hcomp : HasDerivAt (fun t ↦ g (a * t)) (deriv g (a * x) * a) x :=
      hg.hasDerivAt.comp x (hlin x)
    exact (hcomp.const_mul c).deriv
  have hdf_eq : deriv (fun t ↦ f (a * t)) = fun t ↦ deriv f (a * t) * a := by
    funext t
    exact ((hf (a * t)).hasDerivAt.comp t (hlin t)).deriv
  have hddf : deriv (deriv (fun t ↦ f (a * t))) x = deriv (deriv f) (a * x) * a * a := by
    rw [hdf_eq]
    have hcomp : HasDerivAt (fun t ↦ deriv f (a * t)) (deriv (deriv f) (a * x) * a) x :=
      hf'.hasDerivAt.comp x (hlin x)
    exact (hcomp.mul_const a).deriv
  rw [driftLaplacian_apply, driftLaplacian_apply, hdg, hddf, hdf_eq,
    mul_div_mul_left _ _ hc]
  ring

/-- **Density-preserving coordinate-scaling corollary (L870)**: for `a ≠ 0`, replacing `g` by the
rescaled density `x ↦ |a| * g (a * x)` and `f` by `x ↦ f (a * x)` scales `driftLaplacian` by
`a ^ 2`. -/
theorem driftLaplacian_comp_mul_density {g f : ℝ → ℝ} {a x : ℝ} (ha : a ≠ 0)
    (hg : DifferentiableAt ℝ g (a * x)) (hf : Differentiable ℝ f)
    (hf' : DifferentiableAt ℝ (deriv f) (a * x)) :
    driftLaplacian (fun t ↦ |a| * g (a * t)) (fun t ↦ f (a * t)) x =
      a ^ 2 * driftLaplacian g f (a * x) :=
  driftLaplacian_comp_mul (abs_ne_zero.mpr ha) hg hf hf'

/-- **Symmetry measure theorem for `driftLaplacian` (L873–875)**: integrating by parts with respect
to the squared weight `g² dx` identifies `weightedDirichletEnergy (fun x ↦ (g x) ^ 2) f` with
`∫ x, f x * driftLaplacian g f x * (g x) ^ 2`. -/
theorem weightedDirichletEnergy_sq_eq_integral_driftLaplacian {g f : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgne : ∀ x : ℝ, g x ≠ 0) (hf : ContDiff ℝ 2 f)
    (hE : Integrable (fun x ↦ (deriv f x) ^ 2 * (g x) ^ 2))
    (hR : Integrable (fun x ↦ f x * driftLaplacian g f x * (g x) ^ 2))
    (hbot : Tendsto (fun x ↦ f x * (deriv f x * (g x) ^ 2)) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ f x * (deriv f x * (g x) ^ 2)) atTop (𝓝 0)) :
    weightedDirichletEnergy (fun x ↦ (g x) ^ 2) f =
      ∫ x : ℝ, f x * driftLaplacian g f x * (g x) ^ 2 := by
  have hg2 : ContDiff ℝ 1 (fun x ↦ (g x) ^ 2) := hg.pow 2
  have hg2ne : ∀ x : ℝ, (g x) ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (hgne x)
  have hderiv_sq : ∀ x : ℝ, deriv (fun t ↦ (g t) ^ 2) x = 2 * g x * deriv g x := fun x ↦ by
    have hd := ((hg.differentiable one_ne_zero x).hasDerivAt.pow 2).deriv
    change deriv (fun t ↦ (g t) ^ 2) x = _ at hd
    rw [hd]; ring
  have hintegrand : ∀ x : ℝ,
      f x * ((deriv (fun t ↦ (g t) ^ 2) x / (g x) ^ 2) * deriv f x + deriv (deriv f) x) *
          (g x) ^ 2 = -(f x * driftLaplacian g f x * (g x) ^ 2) := fun x ↦ by
    rw [hderiv_sq x, driftLaplacian_apply]; field_simp [hgne x]; ring
  rw [weightedDirichletEnergy_eq_neg_integral hg2 hg2ne hf hE
    (hR.neg.congr (ae_of_all _ fun x ↦ (hintegrand x).symm)) hbot htop]
  simp_rw [hintegrand]; rw [integral_neg, neg_neg]

private lemma hasDerivAt_gaussian_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) (-x * Real.exp (-(x ^ 2) / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; norm_num; ring
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_deriv_gaussian_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-(t ^ 2) / 2))
      ((x ^ 2 - 1) * Real.exp (-(x ^ 2) / 2)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (-t) * Real.exp (-(t ^ 2) / 2))
      ((-1) * Real.exp (-(x ^ 2) / 2) + (-x) * (-x * Real.exp (-(x ^ 2) / 2))) x :=
    (hasDerivAt_id x).neg.mul (hasDerivAt_gaussian_half x)
  convert hd using 1; ring

private lemma integrable_sq_mul_exp_neg_three_halves :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul 2).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  have hx2 : x ^ 2 ≤ 2 * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2)]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
  calc x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
      ≤ (2 * Real.exp ((1 / 2 : ℝ) * x ^ 2)) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 : ℝ) * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 1; ring

private lemma tendsto_id_mul_exp_neg_three_halves_atTop :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ x⁻¹) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hle : x ^ 2 ≤ Real.exp ((3 / 2 : ℝ) * x ^ 2) := by
    nlinarith [sq_nonneg x, Real.add_one_le_exp ((3 / 2 : ℝ) * x ^ 2)]
  rw [Real.norm_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le),
    show Real.exp (-(3 / 2 : ℝ) * x ^ 2) = (Real.exp ((3 / 2 : ℝ) * x ^ 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc x = x⁻¹ * x ^ 2 := by field_simp [hx0.ne']
    _ ≤ x⁻¹ * Real.exp ((3 / 2 : ℝ) * x ^ 2) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hx0.le)

private lemma tendsto_id_mul_exp_neg_three_halves_atBot :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) atBot (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    tendsto_id_mul_exp_neg_three_halves_atTop.neg.comp tendsto_neg_atBot_atTop

/-- **Erratum witness for L873–875**: for the smooth, strictly positive Gaussian weight
`g(x) = exp(-x² / 2)` and `f = g`, the weighted Dirichlet energy `weightedDirichletEnergy g g` is
strictly positive whereas `∫ x, g x * driftLaplacian g g x * g x = 0`, refuting the L873–875
identification of `\mathcal{L}_{(g)}` (`-2 (g'/g) f' - f''`) with the `L²(g dx)` Dirichlet form
`\mathcal{E}_g` (it is instead associated to `\mathcal{E}_{g²}`, as proved in
`weightedDirichletEnergy_sq_eq_integral_driftLaplacian`). -/
theorem erratum_driftLaplacian_dirichletForm_factor_two :
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2) / 2)
    0 < weightedDirichletEnergy g g ∧
      (∫ x : ℝ, g x * driftLaplacian g g x * g x) = 0 ∧
      weightedDirichletEnergy g g ≠ ∫ x : ℝ, g x * driftLaplacian g g x * g x := by
  intro g
  have hdg : deriv g = fun x ↦ -x * Real.exp (-(x ^ 2) / 2) :=
    funext fun x ↦ (hasDerivAt_gaussian_half x).deriv
  have hddg : deriv (deriv g) = fun x ↦ (x ^ 2 - 1) * Real.exp (-(x ^ 2) / 2) := by
    rw [hdg]; exact funext fun x ↦ (hasDerivAt_deriv_gaussian_half x).deriv
  have hexp3 : ∀ x : ℝ, Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) *
      Real.exp (-(x ^ 2) / 2) = Real.exp (-(3 / 2 : ℝ) * x ^ 2) := fun x ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hE_eq : (fun x : ℝ ↦ (deriv g x) ^ 2 * g x) =
      fun x : ℝ ↦ x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    funext x; rw [hdg]; dsimp only [g]
    calc (-x * Real.exp (-(x ^ 2) / 2)) ^ 2 * Real.exp (-(x ^ 2) / 2)
        = x ^ 2 * (Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) *
            Real.exp (-(x ^ 2) / 2)) := by ring
      _ = x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by rw [hexp3]
  have hE_pos : 0 < weightedDirichletEnergy g g := by
    rw [weightedDirichletEnergy_apply, hE_eq,
      integral_pos_iff_support_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)
        integrable_sq_mul_exp_neg_three_halves]
    exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)
      ).isOpen_support.measure_pos volume ⟨1, Function.mem_support.mpr (mul_pos (by norm_num)
      (Real.exp_pos _)).ne'⟩
  have hR_eq : (fun x : ℝ ↦ g x * driftLaplacian g g x * g x) =
      fun x : ℝ ↦ (1 - 3 * x ^ 2) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
    funext x; rw [driftLaplacian_apply, hddg, hdg]; dsimp only [g]
    rw [mul_div_cancel_right₀ (-x) (Real.exp_ne_zero _)]
    calc Real.exp (-(x ^ 2) / 2) *
          (-2 * -x * (-x * Real.exp (-(x ^ 2) / 2)) - (x ^ 2 - 1) * Real.exp (-(x ^ 2) / 2)) *
            Real.exp (-(x ^ 2) / 2)
        = (1 - 3 * x ^ 2) * (Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) *
            Real.exp (-(x ^ 2) / 2)) := by ring
      _ = (1 - 3 * x ^ 2) * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by rw [hexp3]
  have hR_int : Integrable (fun x : ℝ ↦ (1 - 3 * x ^ 2) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) := by
    rw [show (fun x : ℝ ↦ (1 - 3 * x ^ 2) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) = fun x : ℝ ↦
      Real.exp (-(3 / 2 : ℝ) * x ^ 2) - 3 * (x ^ 2 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) from
      funext fun x ↦ by ring]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)).sub
      (integrable_sq_mul_exp_neg_three_halves.const_mul 3)
  have hR_zero : (∫ x : ℝ, g x * driftLaplacian g g x * g x) = 0 := by
    rw [hR_eq]
    have hprim : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.exp (-(3 / 2 : ℝ) * t ^ 2))
        ((1 - 3 * x ^ 2) * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) x := fun x ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-(3 / 2 : ℝ) * t ^ 2))
          (1 * Real.exp (-(3 / 2 : ℝ) * x ^ 2) +
            x * (Real.exp (-(3 / 2 : ℝ) * x ^ 2) * (-(3 / 2 : ℝ) * ((2 : ℕ) * x ^ (2 - 1))))) x :=
        (hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).const_mul (-(3 / 2 : ℝ))).exp)
      convert hd using 1; norm_num; ring
    simpa using integral_of_hasDerivAt_of_tendsto hprim hR_int
      tendsto_id_mul_exp_neg_three_halves_atBot tendsto_id_mul_exp_neg_three_halves_atTop
  exact ⟨hE_pos, hR_zero, by linarith⟩

end DriftLaplacian

/-! ### 2. Sierpiński Gasket Walk Dimension and Scaling Identity -/

section WalkDimension

/-- Walk dimension `d_w = log 5 / log 2` of the Sierpiński gasket (L948, L973). -/
def sgWalkDimension : ℝ := Real.log 5 / Real.log 2

/-- Definitional unfolding of `sgWalkDimension`. -/
lemma sgWalkDimension_def : sgWalkDimension = Real.log 5 / Real.log 2 := rfl

/-- The walk dimension of the Sierpiński gasket strictly exceeds the Euclidean scaling exponent
`2` (reflecting the `5^m` vs. `4^m` renormalization contrast discussed at L948). -/
theorem two_lt_sgWalkDimension : 2 < sgWalkDimension := by
  rw [sgWalkDimension_def, lt_div_iff₀ (Real.log_pos one_lt_two)]
  have hlog : Real.log ((2 : ℝ) ^ (2 : ℕ)) < Real.log 5 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at hlog; simpa using hlog

/-- Exact walk-dimension scaling at cellular scale `ε = 2^(-m)`:
`(2^(-m))^(-sgWalkDimension) = 5^m` (L948, L973). -/
theorem rpow_neg_sgWalkDimension_two_pow (m : ℕ) :
    ((2 : ℝ) ^ (-(m : ℤ))) ^ (-sgWalkDimension) = (5 : ℝ) ^ m := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), sgWalkDimension_def,
    show ((-(m : ℤ) : ℤ) : ℝ) * -(Real.log 5 / Real.log 2) =
      (Real.log 5 / Real.log 2) * (m : ℝ) by push_cast; ring,
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos zero_lt_two,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by norm_num : (0 : ℝ) < 5),
    Real.rpow_natCast]

/-- Companion form of `rpow_neg_sgWalkDimension_two_pow` for `((2 : ℝ)⁻¹ ^ m)`. -/
theorem rpow_neg_sgWalkDimension_inv_two_pow (m : ℕ) :
    ((2 : ℝ)⁻¹ ^ m) ^ (-sgWalkDimension) = (5 : ℝ) ^ m := by
  rw [show ((2 : ℝ)⁻¹ ^ m) = (2 : ℝ) ^ (-(m : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow],
    rpow_neg_sgWalkDimension_two_pow]

end WalkDimension

/-! ### 3. Sierpiński Gasket Symmetries and Kigami Boundary Normal Derivatives -/

section SierpinskiPredicates

open Filter MeasureTheory PaperLib Topology

/-- An orthogonal matrix `T ∈ O(2)` is a symmetry of the Sierpiński gasket if some affine
translation `x ↦ T x + v` preserves the vertex set `{p₀, p₁, p₂}` of the equilateral triangle. -/
def IsSierpinskiSymmetry (T : Matrix.orthogonalGroup (Fin 2) ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin 2),
    (fun x ↦ Matrix.toEuclideanLin T.1 x + v) '' Set.range sierpinskiVertex =
      Set.range sierpinskiVertex

/-- Definitional unfolding of `IsSierpinskiSymmetry`. -/
lemma isSierpinskiSymmetry_def (T : Matrix.orthogonalGroup (Fin 2) ℝ) :
    IsSierpinskiSymmetry T =
      (∃ v : EuclideanSpace ℝ (Fin 2),
        (fun x ↦ Matrix.toEuclideanLin T.1 x + v) '' Set.range sierpinskiVertex =
          Set.range sierpinskiVertex) := rfl

/-- The identity transformation in `O(2)` is a symmetry of the Sierpiński gasket. -/
theorem isSierpinskiSymmetry_one : IsSierpinskiSymmetry 1 := by
  refine ⟨0, ?_⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toEuclideanLin (1 : Matrix.orthogonalGroup (Fin 2) ℝ).1 x + 0) = id := by
    funext x
    change Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) x + 0 = x
    simp
  rw [hfun, Set.image_id]

private lemma toEuclideanLin_fin2_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (Matrix.toEuclideanLin A x) i = A i 0 * x 0 + A i 1 * x 1 := by
  change ((Matrix.toLpLin 2 2 A) x) i = _
  rw [Matrix.toLpLin_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive non-identity witness for `IsSierpinskiSymmetry`: the horizontal reflection
`diag(-1, 1) ∈ O(2)` composed with translation by `(1, 0)` swaps `p₀` and `p₁` and fixes `p₂`. -/
theorem isSierpinskiSymmetry_reflection :
    ∃ T : Matrix.orthogonalGroup (Fin 2) ℝ, T ≠ 1 ∧ IsSierpinskiSymmetry T := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  let T : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨M, hM_orth⟩
  have hT_ne : T ≠ 1 := fun h1 ↦ by
    have h00 := congrArg (fun g : Matrix.orthogonalGroup (Fin 2) ℝ ↦ g.1 0 0) h1
    simp [T, M] at h00; norm_num at h00
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hm0 : Matrix.toEuclideanLin T.1 (sierpinskiVertex 0) + v = sierpinskiVertex 1 := by
    ext i; fin_cases i
    · rw [PiLp.add_apply, toEuclideanLin_fin2_apply]
      simp [T, M, v, sierpinskiVertex_zero, sierpinskiVertex_one]
    · rw [PiLp.add_apply, toEuclideanLin_fin2_apply]
      simp [T, M, v, sierpinskiVertex_zero, sierpinskiVertex_one]
  have hm1 : Matrix.toEuclideanLin T.1 (sierpinskiVertex 1) + v = sierpinskiVertex 0 := by
    ext i; fin_cases i
    · rw [PiLp.add_apply, toEuclideanLin_fin2_apply]
      simp [T, M, v, sierpinskiVertex_zero, sierpinskiVertex_one]
    · rw [PiLp.add_apply, toEuclideanLin_fin2_apply]
      simp [T, M, v, sierpinskiVertex_zero, sierpinskiVertex_one]
  have hm2 : Matrix.toEuclideanLin T.1 (sierpinskiVertex 2) + v = sierpinskiVertex 2 := by
    ext i; fin_cases i
    · rw [PiLp.add_apply, toEuclideanLin_fin2_apply]
      simp [T, M, v, sierpinskiVertex_two]; norm_num
    · rw [PiLp.add_apply, toEuclideanLin_fin2_apply]
      simp [T, M, v, sierpinskiVertex_two]
  refine ⟨T, hT_ne, v, ?_⟩
  ext z; simp only [Set.mem_image, Set.mem_range]; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i
    · exact ⟨1, hm0.symm⟩
    · exact ⟨0, hm1.symm⟩
    · exact ⟨2, hm2.symm⟩
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact ⟨sierpinskiVertex 1, ⟨1, rfl⟩, hm1⟩
    · exact ⟨sierpinskiVertex 0, ⟨0, rfl⟩, hm0⟩
    · exact ⟨sierpinskiVertex 2, ⟨2, rfl⟩, hm2⟩

/-- Negative witness for `IsSierpinskiSymmetry`: rotation by `π / 4` in `O(2)` does not map
`{p₀, p₁, p₂}` onto itself under any translation. -/
theorem not_isSierpinskiSymmetry_rotQuarterPi :
    ∃ T : Matrix.orthogonalGroup (Fin 2) ℝ, ¬ IsSierpinskiSymmetry T := by
  let c : ℝ := Real.sqrt 2 / 2
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![c, -c; c, c]
  have hc2 : c ^ 2 = 1 / 2 := by dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc2]
  let T : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨M, hM_orth⟩
  refine ⟨T, fun ⟨v, hv⟩ ↦ ?_⟩
  have h0 : Matrix.toEuclideanLin T.1 (sierpinskiVertex 0) = 0 := by
    ext i; fin_cases i
    · rw [toEuclideanLin_fin2_apply]; simp [T, M, sierpinskiVertex_zero]
    · rw [toEuclideanLin_fin2_apply]; simp [T, M, sierpinskiVertex_zero]
  have hv_mem : v ∈ Set.range sierpinskiVertex := by
    rw [← hv]; refine ⟨sierpinskiVertex 0, ⟨0, rfl⟩, ?_⟩; dsimp only; rw [h0, zero_add]
  rcases hv_mem with ⟨b, hb⟩
  have h1_mem : Matrix.toEuclideanLin T.1 (sierpinskiVertex 1) +
    v ∈ Set.range sierpinskiVertex := by
    rw [← hv]; exact ⟨sierpinskiVertex 1, ⟨1, rfl⟩, rfl⟩
  rcases h1_mem with ⟨a, ha⟩
  have hdiff : Matrix.toEuclideanLin T.1 (sierpinskiVertex 1) =
      sierpinskiVertex a - sierpinskiVertex b := by
    rw [hb, eq_sub_iff_add_eq]; exact ha.symm
  have hcoord1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hdiff
  rw [toEuclideanLin_fin2_apply] at hcoord1
  simp only [T, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    sierpinskiVertex_one, PiLp.sub_apply] at hcoord1
  have hsq_lhs : (c * 1 + c * 0) ^ 2 = 1 / 2 := by linarith [hc2]
  have hsq_rhs : (sierpinskiVertex a 1 - sierpinskiVertex b 1) ^ 2 = 0 ∨
      (sierpinskiVertex a 1 - sierpinskiVertex b 1) ^ 2 = 3 / 4 := by
    fin_cases a <;> fin_cases b <;>
      simp [sierpinskiVertex_zero, sierpinskiVertex_one, sierpinskiVertex_two,
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  rw [hcoord1] at hsq_lhs; rcases hsq_rhs with h0' | h34 <;> linarith

/-- Vanishing of Kigami's normal (Neumann) derivatives (`[Kigamibook, Definition 3.7.6]`, cited at
L988–991) at all three boundary vertices `{p₀, p₁, p₂}` of the Sierpiński gasket:
`(5 / 3)^m ∑_{j ≠ i} (f(p_i) - f(F_i^[m](p_j))) → 0` as `m → ∞`. -/
def HasZeroSGNormalDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ i : Fin 3,
    Tendsto
      (fun m : ℕ ↦ ((5 : ℝ) / 3) ^ m *
        ∑ j ∈ Finset.univ.erase i,
          (f (sierpinskiVertex i) - f ((sierpinskiGasketIFS i)^[m] (sierpinskiVertex j))))
      atTop (𝓝 0)

/-- Definitional unfolding of `HasZeroSGNormalDeriv`. -/
lemma hasZeroSGNormalDeriv_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasZeroSGNormalDeriv f =
      (∀ i : Fin 3,
        Tendsto
          (fun m : ℕ ↦ ((5 : ℝ) / 3) ^ m *
            ∑ j ∈ Finset.univ.erase i,
              (f (sierpinskiVertex i) - f ((sierpinskiGasketIFS i)^[m] (sierpinskiVertex j))))
          atTop (𝓝 0)) := rfl

/-- Constant functions have vanishing Kigami normal derivatives on `SG`. -/
theorem hasZeroSGNormalDeriv_const (c : ℝ) : HasZeroSGNormalDeriv (fun _ ↦ c) := by
  intro i; simp

/-- Negative witness for `HasZeroSGNormalDeriv`: the radial power function
`x ↦ ‖x‖ ^ (log (5 / 3) / log 2)` has constant nonzero Kigami normal derivative `-2` at `p₀`. -/
theorem not_hasZeroSGNormalDeriv_rpow :
    ¬ HasZeroSGNormalDeriv
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (Real.log (5 / 3) / Real.log 2)) := by
  intro hzero
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα : 0 < Real.log (5 / 3) / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2
  have hp0 : sierpinskiVertex 0 = 0 := by ext i; fin_cases i <;> rfl
  have hiter0 : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      (sierpinskiGasketIFS 0)^[m] x = ((1 / 2 : ℝ) ^ m) • x := fun m x ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, sierpinskiGasketIFS_apply, hp0, sub_zero, add_zero,
        pow_succ', mul_smul]
  have hterm : ∀ m : ℕ, ((5 : ℝ) / 3) ^ m * ∑ j ∈ Finset.univ.erase (0 : Fin 3),
      (‖sierpinskiVertex 0‖ ^ (Real.log (5 / 3) / Real.log 2) -
        ‖(sierpinskiGasketIFS 0)^[m] (sierpinskiVertex j)‖ ^ (Real.log (5 / 3) / Real.log 2)) =
      -2 := fun m ↦ by
    have hj_val : ∀ j ∈ Finset.univ.erase (0 : Fin 3),
        ‖(sierpinskiGasketIFS 0)^[m] (sierpinskiVertex j)‖ ^ (Real.log (5 / 3) / Real.log 2) =
          (((5 : ℝ) / 3) ^ m)⁻¹ := fun j hj ↦ by
      have hnj : ‖sierpinskiVertex j‖ = 1 := by
        simpa [dist_eq_norm, hp0] using dist_sierpinskiVertex (Finset.ne_of_mem_erase hj)
      rw [hiter0 m (sierpinskiVertex j), norm_smul, Real.norm_of_nonneg (by positivity), hnj,
        mul_one, show (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)],
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
        show (-(m : ℝ)) * (Real.log (5 / 3) / Real.log 2) =
          (Real.log (5 / 3) / Real.log 2) * (-(m : ℝ)) by ring,
        Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos zero_lt_two,
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by norm_num : (0 : ℝ) < 5 / 3),
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [hp0, norm_zero, Real.zero_rpow hα.ne', hj_val j hj, zero_sub],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hpne : ((5 : ℝ) / 3) ^ m ≠ 0 := by positivity
    calc ((5 : ℝ) / 3) ^ m * (((3 - 1 : ℕ) : ℝ) * -(((5 : ℝ) / 3) ^ m)⁻¹)
        = -(((3 - 1 : ℕ) : ℝ) * (((5 : ℝ) / 3) ^ m * (((5 : ℝ) / 3) ^ m)⁻¹)) := by ring
      _ = -2 := by rw [mul_inv_cancel₀ hpne]; norm_num
  have ht := hzero 0; simp_rw [hterm] at ht
  have hneq := tendsto_nhds_unique ht tendsto_const_nhds; norm_num at hneq

open scoped InnerProductSpace in
/-- Level-`m` renormalized Kigami graph energy bilinear form on the Sierpiński gasket:
`ℰ_m(f, g) = (5 / 3)^m * (1 / 2) ∑_{|w| = m} ∑_{i ≠ j} (f(F_w(p_i)) - f(F_w(p_j)))
(g(F_w(p_i)) - g(F_w(p_j)))`. -/
def sgGraphEnergy (m : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ((5 : ℝ) / 3) ^ m * (1 / 2 : ℝ) *
    ∑ w ∈ Dynamics.wordsOfLengthFinset (Fin 3) m,
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (f (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
          f (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) *
        (g (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
          g (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j)))

/-- Definitional unfolding of `sgGraphEnergy`. -/
lemma sgGraphEnergy_def (m : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sgGraphEnergy m f g =
      ((5 : ℝ) / 3) ^ m * (1 / 2 : ℝ) *
        ∑ w ∈ Dynamics.wordsOfLengthFinset (Fin 3) m,
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            (f (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
              f (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) *
            (g (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
              g (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) := rfl

/-- Evaluation lemma for `sgGraphEnergy`. -/
@[simp, grind =]
lemma sgGraphEnergy_apply (m : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sgGraphEnergy m f g =
      ((5 : ℝ) / 3) ^ m * (1 / 2 : ℝ) *
        ∑ w ∈ Dynamics.wordsOfLengthFinset (Fin 3) m,
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            (f (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
              f (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) *
            (g (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
              g (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) := rfl

/-- Constant functions have zero level-`m` Kigami graph energy against every test function. -/
lemma sgGraphEnergy_const_left (m : ℕ) (c : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sgGraphEnergy m (fun _ ↦ c) g = 0 := by simp [sgGraphEnergy_apply]

/-- Level-`m` Kigami graph energy is nonnegative on the diagonal. -/
lemma sgGraphEnergy_nonneg (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ sgGraphEnergy m f f := by
  rw [sgGraphEnergy_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Standard `3 × 3` discrete graph Laplacian matrix on the Sierpiński gasket boundary
`{p₀, p₁, p₂}` in Kigami's sign convention. -/
def sgDiscreteLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else 1

lemma sgDiscreteLaplacian_def :
    sgDiscreteLaplacian = Matrix.of (fun i j : Fin 3 ↦ if i = j then (-2 : ℝ) else 1) := rfl

@[simp, grind =]
lemma sgDiscreteLaplacian_apply (i j : Fin 3) :
    sgDiscreteLaplacian i j = if i = j then (-2 : ℝ) else 1 := rfl

/-- `sgDiscreteLaplacian` satisfies `Analysis.IsDiscreteLaplacian`. -/
theorem isDiscreteLaplacian_sgDiscreteLaplacian :
    Analysis.IsDiscreteLaplacian sgDiscreteLaplacian := by
  rw [Analysis.isDiscreteLaplacian_iff]
  refine ⟨by ext i j; simp [eq_comm], fun u ↦ ⟨fun hu ↦ ⟨u 0, ?_⟩, ?_⟩,
    fun p q hpq ↦ by simp [hpq]⟩
  · have h0 : -2 * u 0 + u 1 + u 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hu 0
    have h1 : u 0 + -2 * u 1 + u 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hu 1
    funext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨c, rfl⟩; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma levelZeroEnergy_sgDiscreteLaplacian_eq (u : Fin 3 → ℝ) :
    Analysis.levelZeroEnergy sgDiscreteLaplacian u =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, (u i - u j) ^ 2 := by
  rw [Analysis.levelZeroEnergy_eq_half_sum_sq isDiscreteLaplacian_sgDiscreteLaplacian]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin 3 ↦ sgDiscreteLaplacian i j * (u i - u j) ^ 2)
    (Finset.mem_univ i), sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]

private lemma levelZeroEnergy_sgDiscreteLaplacian_three (u : Fin 3 → ℝ) :
    Analysis.levelZeroEnergy sgDiscreteLaplacian u =
      (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2 := by
  rw [levelZeroEnergy_sgDiscreteLaplacian_eq, Fin.sum_univ_three,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  ring

/-- Exact identification of `sgGraphEnergy m f f` with Kigami's renormalized `levelEnergy`
at resistance scaling `r = (3 / 5, 3 / 5, 3 / 5)`. -/
theorem sgGraphEnergy_eq_levelEnergy (m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sgGraphEnergy m f f =
      Analysis.levelEnergy sierpinskiGasketIFS sierpinskiVertex sgDiscreteLaplacian
        (fun _ : Fin 3 ↦ (3 / 5 : ℝ)) m f := by
  rw [sgGraphEnergy_apply, Analysis.levelEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Dynamics.wordProd_const, Dynamics.mem_wordsOfLengthFinset_iff.mp hw, ← inv_pow, inv_div,
    levelZeroEnergy_sgDiscreteLaplacian_eq]
  simp_rw [sq]; ring

/-- `(sgDiscreteLaplacian, fun _ ↦ 3 / 5)` is a regular harmonic structure on the Sierpiński
gasket `(sierpinskiGasketIFS, sierpinskiVertex)`. -/
theorem isRegularHarmonicStructure_sierpinskiGasket :
    Analysis.IsRegularHarmonicStructure sierpinskiGasketIFS sierpinskiVertex
      sgDiscreteLaplacian (fun _ : Fin 3 ↦ (3 / 5 : ℝ)) := by
  rw [Analysis.isRegularHarmonicStructure_iff, Analysis.isHarmonicStructure_iff]
  have hinj_v : Function.Injective sierpinskiVertex := fun i j hij ↦ by
    by_contra hne; have hd := dist_sierpinskiVertex hne; rw [hij, dist_self] at hd; norm_num at hd
  refine ⟨⟨hinj_v, isDiscreteLaplacian_sgDiscreteLaplacian,
    fun _ ↦ by norm_num, fun u ↦ ?_⟩, fun _ ↦ by norm_num⟩
  let q₀ := sierpinskiGasketIFS 1 (sierpinskiVertex 2)
  let q₁ := sierpinskiGasketIFS 0 (sierpinskiVertex 2)
  let q₂ := sierpinskiGasketIFS 0 (sierpinskiVertex 1)
  have hE1 : ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
      Analysis.levelEnergy sierpinskiGasketIFS sierpinskiVertex sgDiscreteLaplacian
        (fun _ : Fin 3 ↦ (3 / 5 : ℝ)) 1 v =
        (5 / 3 : ℝ) * (((v (sierpinskiVertex 0) - v q₂) ^ 2 + (v q₂ - v q₁) ^ 2 +
            (v q₁ - v (sierpinskiVertex 0)) ^ 2) + ((v q₂ - v (sierpinskiVertex 1)) ^ 2 +
            (v (sierpinskiVertex 1) - v q₀) ^ 2 + (v q₀ - v q₂) ^ 2) +
          ((v q₁ - v q₀) ^ 2 + (v q₀ - v (sierpinskiVertex 2)) ^ 2 +
            (v (sierpinskiVertex 2) - v q₁) ^ 2)) := fun v ↦ by
    rw [Analysis.levelEnergy_one, Fin.sum_univ_three]
    simp only [inv_div, levelZeroEnergy_sgDiscreteLaplacian_three, sierpinskiGasketIFS_self,
      show sierpinskiGasketIFS 1 (sierpinskiVertex 0) = q₂ from sierpinskiGasketIFS_vertex_symm 1 0,
      show sierpinskiGasketIFS 2 (sierpinskiVertex 0) = q₁ from sierpinskiGasketIFS_vertex_symm 2 0,
      show sierpinskiGasketIFS 2 (sierpinskiVertex 1) = q₀ from sierpinskiGasketIFS_vertex_symm 2 1]
    dsimp [q₀, q₁, q₂]; ring
  let y₀ : ℝ := (1 / 5 : ℝ) * u 0 + (2 / 5 : ℝ) * u 1 + (2 / 5 : ℝ) * u 2
  let y₁ : ℝ := (2 / 5 : ℝ) * u 0 + (1 / 5 : ℝ) * u 1 + (2 / 5 : ℝ) * u 2
  let y₂ : ℝ := (2 / 5 : ℝ) * u 0 + (2 / 5 : ℝ) * u 1 + (1 / 5 : ℝ) * u 2
  refine le_antisymm ?_ ?_
  · refine le_csInf
      (Analysis.nonempty_levelEnergy_one_extensions hinj_v sgDiscreteLaplacian _ u) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [levelZeroEnergy_sgDiscreteLaplacian_three, hE1, hv 0, hv 1, hv 2]
    let d₀ := v q₀ - y₀; let d₁ := v q₁ - y₁; let d₂ := v q₂ - y₂
    have hpoly : (5 / 3 : ℝ) * (((u 0 - v q₂) ^ 2 + (v q₂ - v q₁) ^ 2 + (v q₁ - u 0) ^ 2) +
          ((v q₂ - u 1) ^ 2 + (u 1 - v q₀) ^ 2 + (v q₀ - v q₂) ^ 2) +
          ((v q₁ - v q₀) ^ 2 + (v q₀ - u 2) ^ 2 + (u 2 - v q₁) ^ 2)) -
        ((u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2) =
      (5 / 3 : ℝ) * (2 * d₀ ^ 2 + 2 * d₁ ^ 2 + 2 * d₂ ^ 2 +
        (d₀ - d₁) ^ 2 + (d₁ - d₂) ^ 2 + (d₂ - d₀) ^ 2) := by dsimp [d₀, d₁, d₂, y₀, y₁, y₂]; ring
    have hnn : 0 ≤ (5 / 3 : ℝ) * (2 * d₀ ^ 2 + 2 * d₁ ^ 2 + 2 * d₂ ^ 2 +
        (d₀ - d₁) ^ 2 + (d₁ - d₂) ^ 2 + (d₂ - d₀) ^ 2) := by positivity
    linarith [hpoly, hnn]
  · classical
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      if x = sierpinskiVertex 0 then u 0 else if x = sierpinskiVertex 1 then u 1
      else if x = sierpinskiVertex 2 then u 2 else if x = q₀ then y₀
      else if x = q₁ then y₁ else if x = q₂ then y₂ else 0
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hq0 : q₀ 0 = 3 / 4 ∧ q₀ 1 = Real.sqrt 3 / 4 := by
      simp only [q₀, sierpinskiGasketIFS_apply, sierpinskiVertex_one, sierpinskiVertex_two,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
    have hq1 : q₁ 0 = 1 / 4 ∧ q₁ 1 = Real.sqrt 3 / 4 := by
      simp only [q₁, sierpinskiGasketIFS_apply, sierpinskiVertex_zero, sierpinskiVertex_two,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
    have hq2 : q₂ 0 = 1 / 2 ∧ q₂ 1 = 0 := by
      simp only [q₂, sierpinskiGasketIFS_apply, sierpinskiVertex_zero, sierpinskiVertex_one,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
    have hq0_ne : ∀ i : Fin 3, q₀ ≠ sierpinskiVertex i := fun i h ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
      fin_cases i <;> simp [hq0.2] at h1; linarith
    have hq1_ne : ∀ i : Fin 3, q₁ ≠ sierpinskiVertex i := fun i h ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
      fin_cases i <;> simp [hq1.2] at h1; linarith
    have hq2_ne : ∀ i : Fin 3, q₂ ≠ sierpinskiVertex i := fun i h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
      fin_cases i <;> simp [hq2.1, hq2.2] at h0 h1; linarith
    have hq10 : q₁ ≠ q₀ := fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; linarith [hq0.1, hq1.1]
    have hq20 : q₂ ≠ q₀ := fun h ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; linarith [hq0.2, hq2.2]
    have hq21 : q₂ ≠ q₁ := fun h ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; linarith [hq1.2, hq2.2]
    have hv_p : ∀ p : Fin 3, v (sierpinskiVertex p) = u p := fun p ↦ by
      fin_cases p <;> simp [v]
    have heq_e : Analysis.levelEnergy sierpinskiGasketIFS sierpinskiVertex sgDiscreteLaplacian
        (fun _ : Fin 3 ↦ (3 / 5 : ℝ)) 1 v = Analysis.levelZeroEnergy sgDiscreteLaplacian u := by
      rw [hE1, levelZeroEnergy_sgDiscreteLaplacian_three, hv_p 0, hv_p 1, hv_p 2]
      simp only [v, hq0_ne 0, hq0_ne 1, hq0_ne 2, hq1_ne 0, hq1_ne 1, hq1_ne 2, hq10,
        hq2_ne 0, hq2_ne 1, hq2_ne 2, hq20, hq21, ↓reduceIte]
      dsimp [y₀, y₁, y₂]; ring
    exact csInf_le (Analysis.bddBelow_levelEnergy_one_extensions
      isDiscreteLaplacian_sgDiscreteLaplacian (fun _ ↦ by norm_num) u) ⟨v, hv_p, heq_e.symm⟩

/-- Kigami's finite-energy domain `dom(ℰ)` on the Sierpiński gasket: functions continuous on
`sierpinskiGasket` whose renormalized graph energies `sgGraphEnergy m f f` remain uniformly
bounded in `m`. -/
def IsSGFiniteEnergy (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContinuousOn f sierpinskiGasket ∧ ∃ E : ℝ, ∀ m : ℕ, sgGraphEnergy m f f ≤ E

/-- Definitional unfolding of `IsSGFiniteEnergy`. -/
lemma isSGFiniteEnergy_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSGFiniteEnergy f =
      (ContinuousOn f sierpinskiGasket ∧ ∃ E : ℝ, ∀ m : ℕ, sgGraphEnergy m f f ≤ E) := rfl

/-- Constant functions belong to Kigami's finite-energy domain `IsSGFiniteEnergy`. -/
theorem isSGFiniteEnergy_const (c : ℝ) : IsSGFiniteEnergy (fun _ ↦ c) :=
  ⟨continuousOn_const, 0, fun m ↦ by simp⟩

/-- Equivalence between `IsSGFiniteEnergy f` and continuity plus boundedness of Kigami's
level-`m` harmonic-structure energies. -/
theorem isSGFiniteEnergy_iff_bddAbove_levelEnergy (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSGFiniteEnergy f ↔
      ContinuousOn f sierpinskiGasket ∧
        BddAbove (Set.range fun m : ℕ ↦
          Analysis.levelEnergy sierpinskiGasketIFS sierpinskiVertex sgDiscreteLaplacian
            (fun _ : Fin 3 ↦ (3 / 5 : ℝ)) m f) := by
  simp_rw [isSGFiniteEnergy_def, ← sgGraphEnergy_eq_levelEnergy, bddAbove_def, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- Negative witness for `IsSGFiniteEnergy`: the Euclidean coordinate projection `x ↦ x 0` has
level-`m` graph energy `(3 / 2) * (5 / 4)^m → ∞`, hence does not belong to `dom(ℰ)`. -/
theorem not_isSGFiniteEnergy_coordZero :
    ¬ IsSGFiniteEnergy (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hlin : ∀ (w : Dynamics.Word (Fin 3)) (x y : EuclideanSpace ℝ (Fin 2)),
      f₀ (Dynamics.wordMap sierpinskiGasketIFS w x) -
        f₀ (Dynamics.wordMap sierpinskiGasketIFS w y) =
      ((1 / 2 : ℝ) ^ w.length) * (f₀ x - f₀ y) := fun w x y ↦ by
    induction w with
    | nil => simp [f₀]
    | cons a u ih =>
      simp only [Dynamics.wordMap_cons, Function.comp_apply, sierpinskiGasketIFS_apply, f₀,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, List.length_cons, pow_succ']
      have hih := ih; simp only [f₀] at hih; linarith
  have henergy : ∀ m : ℕ, sgGraphEnergy m f₀ f₀ = (3 / 2 : ℝ) * ((5 / 4 : ℝ) ^ m) := fun m ↦ by
    rw [sgGraphEnergy_apply]
    have hcell_sum : ∀ w ∈ Dynamics.wordsOfLengthFinset (Fin 3) m,
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          (f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
            f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) *
          (f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
            f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j)))) =
          ((1 / 4 : ℝ) ^ m) * 3 := fun w hw ↦ by
      have hlen : w.length = m := Dynamics.mem_wordsOfLengthFinset_iff.mp hw
      have hbase : ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          (f₀ (sierpinskiVertex i) - f₀ (sierpinskiVertex j)) ^ 2 = 3 := by
        rw [Fin.sum_univ_three, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
          show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
          show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
        simp only [Finset.mem_singleton, Fin.isValue, zero_ne_one, not_false_eq_true,
          Finset.sum_insert, Finset.sum_singleton, f₀, sierpinskiVertex_zero,
          sierpinskiVertex_one, sierpinskiVertex_two]; norm_num
      have hq : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            (f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
              f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j))) *
            (f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex i)) -
              f₀ (Dynamics.wordMap sierpinskiGasketIFS w (sierpinskiVertex j)))
          = ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
              ((1 / 4 : ℝ) ^ m) * (f₀ (sierpinskiVertex i) - f₀ (sierpinskiVertex j)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hlin w (sierpinskiVertex i) (sierpinskiVertex j), hlen, ← sq, mul_pow, hq]
        _ = ((1 / 4 : ℝ) ^ m) * 3 := by simp_rw [← Finset.mul_sum]; rw [hbase]
    rw [Finset.sum_congr rfl hcell_sum, Finset.sum_const, Dynamics.card_wordsOfLengthFinset,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc ((5 : ℝ) / 3) ^ m * (1 / 2 : ℝ) * ((3 : ℝ) ^ m * (((1 / 4 : ℝ) ^ m) * 3))
        = (3 / 2 : ℝ) * (((5 : ℝ) / 3 * 3 * (1 / 4 : ℝ)) ^ m) := by rw [mul_pow, mul_pow]; ring
      _ = (3 / 2 : ℝ) * ((5 / 4 : ℝ) ^ m) := by norm_num
  rintro ⟨_, E, hE⟩
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 5 / 4)).const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2))
    (E + 1)).exists
  linarith [hE m, henergy m]

open scoped InnerProductSpace in
/-- Characterization of Kigami's standard Neumann Laplacian on
`(sierpinskiGasket, sierpinskiMeasure)` via the weak Gauss–Green identity for the renormalized
resistance form `sgGraphEnergy`: `L` is a Markovian Laplacian on `L²(sierpinskiMeasure)` whose
graph `L u = g` consists precisely of pairs `(u, g)` where `u` has a finite-energy continuous
representative `f` satisfying `lim_{m → ∞} sgGraphEnergy m f v = -⟪g, v⟫` for every finite-energy
`v ∈ L²(sierpinskiMeasure)`. -/
def IsKigamiNeumannLaplacian
    (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) : Prop :=
  IsMarkovianLaplacian sierpinskiMeasure L ∧
  ∀ (u g : Lp ℝ 2 sierpinskiMeasure),
    (∃ hdom : u ∈ L.domain, L ⟨u, hdom⟩ = g) ↔
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : MemLp f 2 sierpinskiMeasure),
      IsSGFiniteEnergy f ∧ hf.toLp f = u ∧
      ∀ (v : EuclideanSpace ℝ (Fin 2) → ℝ) (hv : MemLp v 2 sierpinskiMeasure),
        IsSGFiniteEnergy v →
        Tendsto (fun m : ℕ ↦ sgGraphEnergy m f v) atTop (𝓝 (-⟪g, hv.toLp v⟫_ℝ))

open scoped InnerProductSpace in
/-- Definitional unfolding of `IsKigamiNeumannLaplacian`. -/
lemma isKigamiNeumannLaplacian_def
    (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) :
    IsKigamiNeumannLaplacian L =
      (IsMarkovianLaplacian sierpinskiMeasure L ∧
        ∀ (u g : Lp ℝ 2 sierpinskiMeasure),
          (∃ hdom : u ∈ L.domain, L ⟨u, hdom⟩ = g) ↔
          ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : MemLp f 2 sierpinskiMeasure),
            IsSGFiniteEnergy f ∧ hf.toLp f = u ∧
            ∀ (v : EuclideanSpace ℝ (Fin 2) → ℝ) (hv : MemLp v 2 sierpinskiMeasure),
              IsSGFiniteEnergy v →
              Tendsto (fun m : ℕ ↦ sgGraphEnergy m f v) atTop (𝓝 (-⟪g, hv.toLp v⟫_ℝ))) := rfl

/-- Uniqueness of Kigami's standard Neumann Laplacian: `IsKigamiNeumannLaplacian` uniquely
determines the operator `L` on `L²(sierpinskiMeasure)`. -/
theorem isKigamiNeumannLaplacian_unique
    {L₁ L₂ : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure}
    (h₁ : IsKigamiNeumannLaplacian L₁) (h₂ : IsKigamiNeumannLaplacian L₂) : L₁ = L₂ := by
  have hdom : L₁.domain = L₂.domain := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu₂, _⟩ := (h₂.2 u (L₁ ⟨u, hu⟩)).mpr ((h₁.2 u (L₁ ⟨u, hu⟩)).mp ⟨hu, rfl⟩)
      exact hu₂
    · intro hu
      obtain ⟨hu₁, _⟩ := (h₁.2 u (L₂ ⟨u, hu⟩)).mpr ((h₂.2 u (L₂ ⟨u, hu⟩)).mp ⟨hu, rfl⟩)
      exact hu₁
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  obtain ⟨_, heq⟩ := (h₂.2 x (L₁ ⟨x, hx₁⟩)).mpr ((h₁.2 x (L₁ ⟨x, hx₁⟩)).mp ⟨hx₁, rfl⟩)
  exact heq.symm

/-- Every constant function lies in the domain of Kigami's Neumann Laplacian and is annihilated
by it. -/
theorem isKigamiNeumannLaplacian_apply_const
    {L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure}
    (hL : IsKigamiNeumannLaplacian L) (c : ℝ)
    (hc : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) 2 sierpinskiMeasure) :
    ∃ hdom : hc.toLp (fun _ ↦ c) ∈ L.domain, L ⟨hc.toLp (fun _ ↦ c), hdom⟩ = 0 := by
  refine (hL.2 (hc.toLp (fun _ ↦ c)) 0).mpr ⟨fun _ ↦ c, hc, isSGFiniteEnergy_const c, rfl, ?_⟩
  intro v hv _
  simp

end SierpinskiPredicates

/-! ### 4. Open Conjectures from Sections 4.5, 5, and 6.3 -/

section OpenConjectures

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace

/-- **Conjecture `\label{conj:betterconvergence}` (L788–790)**: for the `k`-th Neumann
eigenfunction `φ_k` (`neumannEigenfun k`) on `[-1, 1]` and random graph Laplacians
`randomGraphLaplacianEps` on i.i.d. uniform samples in `[-1, 1]` with `ε(n) ~ c n^(-β)`:
1. if `0 < β < 1`, the `k`-th graph-Laplacian eigenfunctions `φ_n` converge uniformly (`L∞`) to
   `φ_k` on `[-1, 1]`;
2. if `0 < β < 2 / 3`, they additionally converge in Dirichlet (`H¹`) energy
   `∫_{-1}^1 (φ_k' - φ_n')² → 0`;
3. if `0 < β < 1 / 3`, the rescaled graph Laplacians `(ε n)⁻² L_{ε(n),n}(ω) φ_n` converge
   pointwise on `(-1, 1)` to `(1 / 6) φ_k''`. -/
def ConjectureBetterConvergence.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ),
    iIndepFun X P →
    (∀ j : ℕ, HasLaw (X j) ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)) P) →
    ∀ (k : ℕ) (β : ℝ) (ε : ℕ → ℝ),
      0 < β → β < 1 → (∀ n : ℕ, 0 < ε n) →
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) ^ β) atTop (𝓝 c)) →
      ∀ᵐ ω ∂P,
        ∃ (φn : ℕ → ℝ → ℝ) (lamn : ℕ → ℝ),
          (∀ n : ℕ, ContDiff ℝ 1 (φn n)) ∧
          (∀ (n : ℕ) (j : Fin n),
            randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n) (X j.val ω) ω =
              lamn n * φn n (X j.val ω)) ∧
          Tendsto (fun n : ℕ ↦ (ε n)⁻¹ ^ 2 * lamn n) atTop
            (𝓝 (-((1 / 6 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2))) ∧
          TendstoUniformlyOn φn (neumannEigenfun k) atTop (Set.Icc (-1 : ℝ) 1) ∧
          (β < 2 / 3 →
            Tendsto
              (fun n : ℕ ↦
                ∫ x in (-1 : ℝ)..1, (deriv (neumannEigenfun k) x - deriv (φn n) x) ^ 2)
              atTop (𝓝 0)) ∧
          (β < 1 / 3 →
            ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
              Tendsto
                (fun n : ℕ ↦
                  (ε n)⁻¹ ^ 2 *
                    randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n) x ω)
                atTop (𝓝 ((1 / 6 : ℝ) * deriv (deriv (neumannEigenfun k)) x)))

/-- Definitional unfolding of `ConjectureBetterConvergence`. -/
lemma conjectureBetterConvergence_def.{u} : ConjectureBetterConvergence.{u} =
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
      iIndepFun X P →
      (∀ j : ℕ, HasLaw (X j) ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)) P) →
      ∀ (k : ℕ) (β : ℝ) (ε : ℕ → ℝ),
        0 < β → β < 1 → (∀ n : ℕ, 0 < ε n) →
        (∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) ^ β) atTop (𝓝 c)) →
        ∀ᵐ ω ∂P, ∃ (φn : ℕ → ℝ → ℝ) (lamn : ℕ → ℝ),
          (∀ n : ℕ, ContDiff ℝ 1 (φn n)) ∧
          (∀ (n : ℕ) (j : Fin n),
            randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n) (X j.val ω) ω =
              lamn n * φn n (X j.val ω)) ∧
          Tendsto (fun n : ℕ ↦ (ε n)⁻¹ ^ 2 * lamn n) atTop
            (𝓝 (-((1 / 6 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2))) ∧
          TendstoUniformlyOn φn (neumannEigenfun k) atTop (Set.Icc (-1 : ℝ) 1) ∧
          (β < 2 / 3 → Tendsto (fun n : ℕ ↦
            ∫ x in (-1 : ℝ)..1, (deriv (neumannEigenfun k) x - deriv (φn n) x) ^ 2)
            atTop (𝓝 0)) ∧
          (β < 1 / 3 → ∀ x ∈ Set.Ioo (-1 : ℝ) 1, Tendsto (fun n : ℕ ↦
            (ε n)⁻¹ ^ 2 * randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n) x ω)
            atTop (𝓝 ((1 / 6 : ℝ) * deriv (deriv (neumannEigenfun k)) x)))) := rfl

/-- **Conjecture `\label{conj-BN-GK}` (L863–869)**: for i.i.d. points sampled from a smooth
positive probability density `g` on `ℝ`, eigenmaps of the random graph averaging Laplacians
`randomGraphLaplacianEps` give locally uniform approximations to the corresponding `L²(g² dx)`
eigenmap of the drift Laplacian `driftLaplacian g`. -/
def ConjectureWeightedEigenmapApprox.{u} : Prop :=
  ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → (∀ x : ℝ, 0 < g x) → (∫ x : ℝ, g x) = 1 →
    ∀ (d : ℕ) (φ : Fin d → ℝ → ℝ) (μval : Fin d → ℝ),
      (∀ m : Fin d, ContDiff ℝ 2 (φ m)) →
      (∀ (m : Fin d) (x : ℝ), driftLaplacian g (φ m) x = μval m * φ m x) →
      (∀ m : Fin d, Integrable (fun x : ℝ ↦ (φ m x) ^ 2 * g x ^ 2)) →
      (∀ m : Fin d, Integrable (fun x : ℝ ↦ (deriv (φ m) x) ^ 2 * g x ^ 2)) →
      (∀ m : Fin d, 0 < ∫ x : ℝ, (φ m x) ^ 2 * g x ^ 2) →
      (∀ m : Fin d, weightedDirichletEnergy (fun x ↦ g x ^ 2) (φ m) =
        μval m * ∫ x : ℝ, (φ m x) ^ 2 * g x ^ 2) →
      ∃ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → ℝ), iIndepFun X P →
          (∀ j : ℕ, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P) →
          ∀ᵐ ω ∂P, ∃ (φn : ℕ → Fin d → ℝ → ℝ) (lamn : ℕ → Fin d → ℝ),
            (∀ (n : ℕ) (m : Fin d) (j : Fin n),
              randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n m) (X j.val ω) ω =
                lamn n m * φn n m (X j.val ω)) ∧
            (∀ m : Fin d,
              Tendsto (fun n : ℕ ↦ -(6 : ℝ) * (ε n)⁻¹ ^ 2 * lamn n m) atTop (𝓝 (μval m))) ∧
            (∀ (K : Set ℝ), IsCompact K →
              ∀ m : Fin d, TendstoUniformlyOn (fun n ↦ φn n m) (φ m) atTop K)

/-- Definitional unfolding of `ConjectureWeightedEigenmapApprox`. -/
lemma conjectureWeightedEigenmapApprox_def.{u} : ConjectureWeightedEigenmapApprox.{u} =
    (∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → (∀ x : ℝ, 0 < g x) → (∫ x : ℝ, g x) = 1 →
      ∀ (d : ℕ) (φ : Fin d → ℝ → ℝ) (μval : Fin d → ℝ),
        (∀ m : Fin d, ContDiff ℝ 2 (φ m)) →
        (∀ (m : Fin d) (x : ℝ), driftLaplacian g (φ m) x = μval m * φ m x) →
        (∀ m : Fin d, Integrable (fun x : ℝ ↦ (φ m x) ^ 2 * g x ^ 2)) →
        (∀ m : Fin d, Integrable (fun x : ℝ ↦ (deriv (φ m) x) ^ 2 * g x ^ 2)) →
        (∀ m : Fin d, 0 < ∫ x : ℝ, (φ m x) ^ 2 * g x ^ 2) →
        (∀ m : Fin d, weightedDirichletEnergy (fun x ↦ g x ^ 2) (φ m) =
          μval m * ∫ x : ℝ, (φ m x) ^ 2 * g x ^ 2) →
        ∃ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℕ → Ω → ℝ), iIndepFun X P →
            (∀ j : ℕ, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P) →
            ∀ᵐ ω ∂P, ∃ (φn : ℕ → Fin d → ℝ → ℝ) (lamn : ℕ → Fin d → ℝ),
              (∀ (n : ℕ) (m : Fin d) (j : Fin n),
                randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n m) (X j.val ω) ω =
                  lamn n m * φn n m (X j.val ω)) ∧
              (∀ m : Fin d,
                Tendsto (fun n : ℕ ↦ -(6 : ℝ) * (ε n)⁻¹ ^ 2 * lamn n m) atTop (𝓝 (μval m))) ∧
              (∀ (K : Set ℝ), IsCompact K →
                ∀ m : Fin d, TendstoUniformlyOn (fun n ↦ φn n m) (φ m) atTop K)) := rfl

/-- **Conjecture `\label{conj-BGLK}` (L880–882)**: locally uniform approximations to the eigenmap
of the weak Dirichlet-form Laplacian `\eqref{eq-weak-Lp}` can be obtained by finite-dimensional
resistance-form discretizations of both sides of `weightedDirichletEnergy g` and the weighted
`L²(g dx)` inner product. -/
def ConjectureDirichletFormDiscretization : Prop :=
  ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → (∀ x : ℝ, 0 < g x) → (∫ x : ℝ, g x) = 1 →
    ∀ (d : ℕ) (φ : Fin d → ℝ → ℝ) (μval : Fin d → ℝ),
      (∀ m : Fin d, ContDiff ℝ 2 (φ m)) →
      (∀ (m : Fin d) (x : ℝ),
        -((deriv g x / g x) * deriv (φ m) x + deriv (deriv (φ m)) x) = μval m * φ m x) →
      (∀ m : Fin d, Integrable (fun x : ℝ ↦ (φ m x) ^ 2 * g x)) →
      (∀ m : Fin d, Integrable (fun x : ℝ ↦ (deriv (φ m) x) ^ 2 * g x)) →
      (∀ m : Fin d, 0 < ∫ x : ℝ, (φ m x) ^ 2 * g x) →
      (∀ m : Fin d, weightedDirichletEnergy g (φ m) = μval m * ∫ x : ℝ, (φ m x) ^ 2 * g x) →
      ∃ (pts : (n : ℕ) → Fin n → ℝ) (c : (n : ℕ) → Fin n → Fin n → ℝ)
        (w : (n : ℕ) → Fin n → ℝ) (φn : ℕ → Fin d → ℝ → ℝ) (lamn : ℕ → Fin d → ℝ),
        (∀ (n : ℕ) (i j : Fin n), 0 ≤ c n i j ∧ c n i j = c n j i) ∧
        (∀ (n : ℕ) (i : Fin n), 0 < w n i) ∧
        (∀ u : ℝ → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
          Tendsto (fun n : ℕ ↦
            (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c n i j * (u (pts n i) - u (pts n j)) ^ 2)
            atTop (𝓝 (weightedDirichletEnergy g u)) ∧
          Tendsto (fun n : ℕ ↦ ∑ i : Fin n, w n i * (u (pts n i)) ^ 2)
            atTop (𝓝 (∫ x : ℝ, (u x) ^ 2 * g x))) ∧
        (∀ (n : ℕ) (m : Fin d) (v : Fin n → ℝ),
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
              c n i j * (φn n m (pts n i) - φn n m (pts n j)) * (v i - v j) =
            lamn n m * ∑ i : Fin n, w n i * φn n m (pts n i) * v i) ∧
        (∀ m : Fin d, Tendsto (fun n : ℕ ↦ lamn n m) atTop (𝓝 (μval m))) ∧
        (∀ (K : Set ℝ), IsCompact K →
          ∀ m : Fin d, TendstoUniformlyOn (fun n ↦ φn n m) (φ m) atTop K)

/-- Definitional unfolding of `ConjectureDirichletFormDiscretization`. -/
lemma conjectureDirichletFormDiscretization_def : ConjectureDirichletFormDiscretization =
    (∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → (∀ x : ℝ, 0 < g x) → (∫ x : ℝ, g x) = 1 →
      ∀ (d : ℕ) (φ : Fin d → ℝ → ℝ) (μval : Fin d → ℝ),
        (∀ m : Fin d, ContDiff ℝ 2 (φ m)) →
        (∀ (m : Fin d) (x : ℝ),
          -((deriv g x / g x) * deriv (φ m) x + deriv (deriv (φ m)) x) = μval m * φ m x) →
        (∀ m : Fin d, Integrable (fun x : ℝ ↦ (φ m x) ^ 2 * g x)) →
        (∀ m : Fin d, Integrable (fun x : ℝ ↦ (deriv (φ m) x) ^ 2 * g x)) →
        (∀ m : Fin d, 0 < ∫ x : ℝ, (φ m x) ^ 2 * g x) →
        (∀ m : Fin d, weightedDirichletEnergy g (φ m) = μval m * ∫ x : ℝ, (φ m x) ^ 2 * g x) →
        ∃ (pts : (n : ℕ) → Fin n → ℝ) (c : (n : ℕ) → Fin n → Fin n → ℝ)
          (w : (n : ℕ) → Fin n → ℝ) (φn : ℕ → Fin d → ℝ → ℝ) (lamn : ℕ → Fin d → ℝ),
          (∀ (n : ℕ) (i j : Fin n), 0 ≤ c n i j ∧ c n i j = c n j i) ∧
          (∀ (n : ℕ) (i : Fin n), 0 < w n i) ∧
          (∀ u : ℝ → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
            Tendsto (fun n : ℕ ↦
              (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c n i j * (u (pts n i) - u (pts n j)) ^ 2)
              atTop (𝓝 (weightedDirichletEnergy g u)) ∧
            Tendsto (fun n : ℕ ↦ ∑ i : Fin n, w n i * (u (pts n i)) ^ 2)
              atTop (𝓝 (∫ x : ℝ, (u x) ^ 2 * g x))) ∧
          (∀ (n : ℕ) (m : Fin d) (v : Fin n → ℝ),
            (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
                c n i j * (φn n m (pts n i) - φn n m (pts n j)) * (v i - v j) =
              lamn n m * ∑ i : Fin n, w n i * φn n m (pts n i) * v i) ∧
          (∀ m : Fin d, Tendsto (fun n : ℕ ↦ lamn n m) atTop (𝓝 (μval m))) ∧
          (∀ (K : Set ℝ), IsCompact K →
            ∀ m : Fin d, TendstoUniformlyOn (fun n ↦ φn n m) (φ m) atTop K)) := rfl

/-- **Conjecture `\label{Sierpinski-conj}` (L970–976)**: on the Sierpiński gasket `(SG, μ)`,
for Kigami's standard Neumann Laplacian `L` (`IsKigamiNeumannLaplacian L`), there exists a nonzero
constant `c` such that `ε^(-sgWalkDimension) * cellularAveragingLaplacian μ ε f` converges uniformly
on `SG` to `c * L f` for every continuous `f` in the Hölder domain of `L`, and the eigenvalues and
eigenfunctions of `cellularAveragingLaplacian μ ε` converge to those of `L`. -/
def ConjectureSierpinskiCellularConvergence : Prop :=
  ∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
    IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
    (∀ (f Lf : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hf : MemLp f 2 sierpinskiMeasure) (hLf : MemLp Lf 2 sierpinskiMeasure)
      (hdom : hf.toLp f ∈ L.domain),
      ContinuousOn f sierpinskiGasket → L ⟨hf.toLp f, hdom⟩ = hLf.toLp Lf →
      (∃ (C α : ℝ≥0), 0 < α ∧ HolderOnWith C α Lf sierpinskiGasket) →
      TendstoUniformlyOn
        (fun ε x ↦ ε ^ (-sgWalkDimension) * cellularAveragingLaplacian sierpinskiMeasure ε f x)
        (fun x ↦ c * Lf x) (nhdsWithin 0 (Set.Ioi 0)) sierpinskiGasket) ∧
    (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (μval : ℝ)
      (hφ : MemLp φ 2 sierpinskiMeasure) (hdom : hφ.toLp φ ∈ L.domain),
      ContinuousOn φ sierpinskiGasket → hφ.toLp φ ≠ 0 →
      L ⟨hφ.toLp φ, hdom⟩ = μval • hφ.toLp φ →
      ∃ (φ_ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (lamEps : ℝ → ℝ),
        (∀ ε > 0, ∀ x ∈ sierpinskiGasket,
          cellularAveragingLaplacian sierpinskiMeasure ε (φ_ε ε) x = lamEps ε * φ_ε ε x) ∧
        Tendsto (fun ε ↦ ε ^ (-sgWalkDimension) * lamEps ε) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (c * μval)) ∧
        TendstoUniformlyOn φ_ε φ (nhdsWithin 0 (Set.Ioi 0)) sierpinskiGasket)

/-- Definitional unfolding of `ConjectureSierpinskiCellularConvergence`. -/
lemma conjectureSierpinskiCellularConvergence_def : ConjectureSierpinskiCellularConvergence =
    (∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
      IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
      (∀ (f Lf : EuclideanSpace ℝ (Fin 2) → ℝ)
        (hf : MemLp f 2 sierpinskiMeasure) (hLf : MemLp Lf 2 sierpinskiMeasure)
        (hdom : hf.toLp f ∈ L.domain),
        ContinuousOn f sierpinskiGasket → L ⟨hf.toLp f, hdom⟩ = hLf.toLp Lf →
        (∃ (C α : ℝ≥0), 0 < α ∧ HolderOnWith C α Lf sierpinskiGasket) →
        TendstoUniformlyOn
          (fun ε x ↦ ε ^ (-sgWalkDimension) * cellularAveragingLaplacian sierpinskiMeasure ε f x)
          (fun x ↦ c * Lf x) (nhdsWithin 0 (Set.Ioi 0)) sierpinskiGasket) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (μval : ℝ)
        (hφ : MemLp φ 2 sierpinskiMeasure) (hdom : hφ.toLp φ ∈ L.domain),
        ContinuousOn φ sierpinskiGasket → hφ.toLp φ ≠ 0 →
        L ⟨hφ.toLp φ, hdom⟩ = μval • hφ.toLp φ →
        ∃ (φ_ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (lamEps : ℝ → ℝ),
          (∀ ε > 0, ∀ x ∈ sierpinskiGasket,
            cellularAveragingLaplacian sierpinskiMeasure ε (φ_ε ε) x = lamEps ε * φ_ε ε x) ∧
          Tendsto (fun ε ↦ ε ^ (-sgWalkDimension) * lamEps ε) (nhdsWithin 0 (Set.Ioi 0))
            (𝓝 (c * μval)) ∧
          TendstoUniformlyOn φ_ε φ (nhdsWithin 0 (Set.Ioi 0)) sierpinskiGasket)) := rfl

/-- **Conjecture `\label{conj:SGlapbyrandgraphs}` (L990–997)**: for continuous `f : SG → ℝ` with
vanishing Kigami normal derivatives at `{p₀, p₁, p₂}` (`HasZeroSGNormalDeriv f`) and `α`-Hölder
continuous `L f` (for Kigami's standard Neumann Laplacian `L`), there exist `β > 1` and
`γ = γ(α, β) > 0` such that whenever `ε(n) → 0⁺` satisfies `n ε(n)^β → ∞`, at every interior point
`x ∈ SG \ {p₀, p₁, p₂}` the `L¹` expectation error of the rescaled cellular random graph Laplacian
decays at rate `O(n^(-γ))`.

*Notation notes on the source TeX*: L986 omits `≤ ε` in the index set `{x_j : d_cell(x, x_j)}` and
prints `f(x_j) - f(x_k)` instead of `f(x_j) - f(x)` (both corrected in
`cellularRandomGraphLaplacian`); L993 prints `\mathcal{L}_ε(ω)` instead of
`\mathcal{L}_{ε,n}(ω)`. -/
def ConjectureSierpinskiRandomGraphRate.{u} : Prop :=
  ∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
    IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
      (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
      ∀ (f Lf : EuclideanSpace ℝ (Fin 2) → ℝ)
        (hf : MemLp f 2 sierpinskiMeasure) (hLf : MemLp Lf 2 sierpinskiMeasure)
        (hdom : hf.toLp f ∈ L.domain) (C_H α : ℝ≥0),
        ContinuousOn f sierpinskiGasket → HasZeroSGNormalDeriv f →
        L ⟨hf.toLp f, hdom⟩ = hLf.toLp Lf → 0 < α → HolderOnWith C_H α Lf sierpinskiGasket →
        ∃ β : ℝ, 1 < β ∧ ∃ γ : ℝ, 0 < γ ∧
          ∀ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
            Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ β) atTop atTop →
            ∀ x ∈ sierpinskiGasket \ Set.range sierpinskiVertex,
              ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
                ∫ ω, |(ε n) ^ (-sgWalkDimension) *
                    cellularRandomGraphLaplacian (fun j : Fin n ↦ X j.val) (ε n) f x ω -
                    c * Lf x| ∂P ≤ C * (n : ℝ) ^ (-γ)

/-- Definitional unfolding of `ConjectureSierpinskiRandomGraphRate`. -/
lemma conjectureSierpinskiRandomGraphRate_def.{u} : ConjectureSierpinskiRandomGraphRate.{u} =
    (∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
      IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
        (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
        ∀ (f Lf : EuclideanSpace ℝ (Fin 2) → ℝ)
          (hf : MemLp f 2 sierpinskiMeasure) (hLf : MemLp Lf 2 sierpinskiMeasure)
          (hdom : hf.toLp f ∈ L.domain) (C_H α : ℝ≥0),
          ContinuousOn f sierpinskiGasket → HasZeroSGNormalDeriv f →
          L ⟨hf.toLp f, hdom⟩ = hLf.toLp Lf → 0 < α → HolderOnWith C_H α Lf sierpinskiGasket →
          ∃ β : ℝ, 1 < β ∧ ∃ γ : ℝ, 0 < γ ∧
            ∀ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
              Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ β) atTop atTop →
              ∀ x ∈ sierpinskiGasket \ Set.range sierpinskiVertex,
                ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
                  ∫ ω, |(ε n) ^ (-sgWalkDimension) *
                      cellularRandomGraphLaplacian (fun j : Fin n ↦ X j.val) (ε n) f x ω -
                      c * Lf x| ∂P ≤ C * (n : ℝ) ^ (-γ)) := rfl

/-- **Conjecture `\label{conj-conv-rot}` (L1003–1006)**: as `n → ∞` and `ε(n) → 0` sufficiently
slowly, random graph eigenmaps approximating the multiplicity-two first nonzero Neumann eigenspace
of Kigami's standard Neumann Laplacian `L` on `SG` produce randomly rotated images
`R_n(ω) · Φ(x)` (`R_n(ω) ∈ O(2)`) of the nonrandom eigenmap `Φ`, with rescaled eigenvalues
converging to `c * μ₁` and random orthogonal rotations converging in distribution to a probability
measure on `Matrix.orthogonalGroup (Fin 2) ℝ` with a density `ρ` (relative to the canonical Haar
measure `TauCeti.orthogonalGroupMeasure 2`) invariant under `IsSierpinskiSymmetry`. -/
def ConjectureSierpinskiRandomRotation.{u} : Prop :=
  ∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure)
    (c μ₁ : ℝ) (φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ₁ : MemLp φ₁ 2 sierpinskiMeasure) (hφ₂ : MemLp φ₂ 2 sierpinskiMeasure)
    (hd₁ : hφ₁.toLp φ₁ ∈ L.domain) (hd₂ : hφ₂.toLp φ₂ ∈ L.domain)
    (ε : ℕ → ℝ) (ρ : Matrix.orthogonalGroup (Fin 2) ℝ → ℝ≥0∞),
    IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧ μ₁ < 0 ∧
    ContinuousOn φ₁ sierpinskiGasket ∧ ContinuousOn φ₂ sierpinskiGasket ∧
    L ⟨hφ₁.toLp φ₁, hd₁⟩ = μ₁ • hφ₁.toLp φ₁ ∧ L ⟨hφ₂.toLp φ₂, hd₂⟩ = μ₁ • hφ₂.toLp φ₂ ∧
    ‖hφ₁.toLp φ₁‖ = 1 ∧ ‖hφ₂.toLp φ₂‖ = 1 ∧ ⟪hφ₁.toLp φ₁, hφ₂.toLp φ₂⟫_ℝ = 0 ∧
    (∀ (ψ : L.domain) (μ : ℝ), (ψ : Lp ℝ 2 sierpinskiMeasure) ≠ 0 →
      L ψ = μ • (ψ : Lp ℝ 2 sierpinskiMeasure) → μ < 0 → μ ≤ μ₁) ∧
    (∀ ψ : L.domain, L ψ = μ₁ • (ψ : Lp ℝ 2 sierpinskiMeasure) →
      (ψ : Lp ℝ 2 sierpinskiMeasure) ∈
        Submodule.span ℝ ({hφ₁.toLp φ₁, hφ₂.toLp φ₂} : Set (Lp ℝ 2 sierpinskiMeasure))) ∧
    (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    Measurable ρ ∧ IsProbabilityMeasure ((TauCeti.orthogonalGroupMeasure 2).withDensity ρ) ∧
    (∀ S : Matrix.orthogonalGroup (Fin 2) ℝ, IsSierpinskiSymmetry S →
      ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ, ρ (S * Q) = ρ Q) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
      (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
      ∃ (Φn : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (lamn : ℕ → Ω → Fin 2 → ℝ) (R : ℕ → Ω → Matrix.orthogonalGroup (Fin 2) ℝ),
        (∀ n : ℕ, Measurable (R n)) ∧
        (∀ (n : ℕ) (ω : Ω) (r : Fin 2) (j : Fin n),
          randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n)
              (fun x ↦ Φn n ω x r) (X j.val ω) ω = lamn n ω r * Φn n ω (X j.val ω) r) ∧
        (∀ᵐ ω ∂P, ∀ r : Fin 2,
          Tendsto (fun n : ℕ ↦ (ε n) ^ (-sgWalkDimension) * lamn n ω r) atTop (𝓝 (c * μ₁))) ∧
        (∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ sierpinskiGasket,
          dist (Φn n ω x) (Matrix.toEuclideanLin (R n ω).1 !₂[φ₁ x, φ₂ x]) < δ) ∧
        (∀ h : BoundedContinuousFunction (Matrix.orthogonalGroup (Fin 2) ℝ) ℝ,
          Tendsto (fun n : ℕ ↦ ∫ ω, h (R n ω) ∂P) atTop
            (𝓝 (∫ Q, h Q ∂((TauCeti.orthogonalGroupMeasure 2).withDensity ρ))))

/-- Definitional unfolding of `ConjectureSierpinskiRandomRotation`. -/
lemma conjectureSierpinskiRandomRotation_def.{u} : ConjectureSierpinskiRandomRotation.{u} =
    (∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure)
      (c μ₁ : ℝ) (φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hφ₁ : MemLp φ₁ 2 sierpinskiMeasure) (hφ₂ : MemLp φ₂ 2 sierpinskiMeasure)
      (hd₁ : hφ₁.toLp φ₁ ∈ L.domain) (hd₂ : hφ₂.toLp φ₂ ∈ L.domain)
      (ε : ℕ → ℝ) (ρ : Matrix.orthogonalGroup (Fin 2) ℝ → ℝ≥0∞),
      IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧ μ₁ < 0 ∧
      ContinuousOn φ₁ sierpinskiGasket ∧ ContinuousOn φ₂ sierpinskiGasket ∧
      L ⟨hφ₁.toLp φ₁, hd₁⟩ = μ₁ • hφ₁.toLp φ₁ ∧ L ⟨hφ₂.toLp φ₂, hd₂⟩ = μ₁ • hφ₂.toLp φ₂ ∧
      ‖hφ₁.toLp φ₁‖ = 1 ∧ ‖hφ₂.toLp φ₂‖ = 1 ∧ ⟪hφ₁.toLp φ₁, hφ₂.toLp φ₂⟫_ℝ = 0 ∧
      (∀ (ψ : L.domain) (μ : ℝ), (ψ : Lp ℝ 2 sierpinskiMeasure) ≠ 0 →
        L ψ = μ • (ψ : Lp ℝ 2 sierpinskiMeasure) → μ < 0 → μ ≤ μ₁) ∧
      (∀ ψ : L.domain, L ψ = μ₁ • (ψ : Lp ℝ 2 sierpinskiMeasure) →
        (ψ : Lp ℝ 2 sierpinskiMeasure) ∈
          Submodule.span ℝ ({hφ₁.toLp φ₁, hφ₂.toLp φ₂} : Set (Lp ℝ 2 sierpinskiMeasure))) ∧
      (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Measurable ρ ∧ IsProbabilityMeasure ((TauCeti.orthogonalGroupMeasure 2).withDensity ρ) ∧
      (∀ S : Matrix.orthogonalGroup (Fin 2) ℝ, IsSierpinskiSymmetry S →
        ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ, ρ (S * Q) = ρ Q) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
        (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
        ∃ (Φn : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (lamn : ℕ → Ω → Fin 2 → ℝ) (R : ℕ → Ω → Matrix.orthogonalGroup (Fin 2) ℝ),
          (∀ n : ℕ, Measurable (R n)) ∧
          (∀ (n : ℕ) (ω : Ω) (r : Fin 2) (j : Fin n),
            randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n)
                (fun x ↦ Φn n ω x r) (X j.val ω) ω = lamn n ω r * Φn n ω (X j.val ω) r) ∧
          (∀ᵐ ω ∂P, ∀ r : Fin 2,
            Tendsto (fun n : ℕ ↦ (ε n) ^ (-sgWalkDimension) * lamn n ω r) atTop (𝓝 (c * μ₁))) ∧
          (∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ sierpinskiGasket,
            dist (Φn n ω x) (Matrix.toEuclideanLin (R n ω).1 !₂[φ₁ x, φ₂ x]) < δ) ∧
          (∀ h : BoundedContinuousFunction (Matrix.orthogonalGroup (Fin 2) ℝ) ℝ,
            Tendsto (fun n : ℕ ↦ ∫ ω, h (R n ω) ∂P) atTop
              (𝓝 (∫ Q, h Q ∂((TauCeti.orthogonalGroupMeasure 2).withDensity ρ))))) := rfl

/-- **Conjecture `\label{conj-conv2}` (L1008–1010)**: for both the rescaled Euclidean-ball
averaging Laplacian `averagingLaplacianSet sierpinskiMeasure (fun x ↦ Metric.closedBall x ε)` and
the rescaled Euclidean random graph Laplacian `randomGraphLaplacianEps` on `SG`, the eigenvalues
and properly normalized and aligned eigenfunctions converge uniformly to those of Kigami's standard
Neumann Laplacian `L` (`IsKigamiNeumannLaplacian L`). -/
def ConjectureSierpinskiEuclideanSpectral.{u} : Prop :=
  ∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
    IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
    (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (μval : ℝ)
      (hφ : MemLp φ 2 sierpinskiMeasure) (hdom : hφ.toLp φ ∈ L.domain),
      ContinuousOn φ sierpinskiGasket → hφ.toLp φ ≠ 0 →
      L ⟨hφ.toLp φ, hdom⟩ = μval • hφ.toLp φ →
      ∃ (φ_ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (lamEps : ℝ → ℝ),
        (∀ ε > 0, ∀ x ∈ sierpinskiGasket,
          averagingLaplacianSet sierpinskiMeasure (fun z ↦ Metric.closedBall z ε) (φ_ε ε) x =
            lamEps ε * φ_ε ε x) ∧
        Tendsto (fun ε ↦ ε ^ (-sgWalkDimension) * lamEps ε) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (c * μval)) ∧
        TendstoUniformlyOn φ_ε φ (nhdsWithin 0 (Set.Ioi 0)) sierpinskiGasket) ∧
    (∃ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
        (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
        ∀ᵐ ω ∂P, ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (μval : ℝ)
          (hφ : MemLp φ 2 sierpinskiMeasure) (hdom : hφ.toLp φ ∈ L.domain),
          ContinuousOn φ sierpinskiGasket → hφ.toLp φ ≠ 0 →
          L ⟨hφ.toLp φ, hdom⟩ = μval • hφ.toLp φ →
          ∃ (φn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (lamn : ℕ → ℝ),
            (∀ (n : ℕ) (j : Fin n),
              randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n) (X j.val ω) ω =
                lamn n * φn n (X j.val ω)) ∧
            Tendsto (fun n : ℕ ↦ (ε n) ^ (-sgWalkDimension) * lamn n) atTop (𝓝 (c * μval)) ∧
            TendstoUniformlyOn φn φ atTop sierpinskiGasket)

/-- Definitional unfolding of `ConjectureSierpinskiEuclideanSpectral`. -/
lemma conjectureSierpinskiEuclideanSpectral_def.{u} : ConjectureSierpinskiEuclideanSpectral.{u} =
    (∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
      IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
      (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (μval : ℝ)
        (hφ : MemLp φ 2 sierpinskiMeasure) (hdom : hφ.toLp φ ∈ L.domain),
        ContinuousOn φ sierpinskiGasket → hφ.toLp φ ≠ 0 →
        L ⟨hφ.toLp φ, hdom⟩ = μval • hφ.toLp φ →
        ∃ (φ_ε : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (lamEps : ℝ → ℝ),
          (∀ ε > 0, ∀ x ∈ sierpinskiGasket,
            averagingLaplacianSet sierpinskiMeasure (fun z ↦ Metric.closedBall z ε) (φ_ε ε) x =
              lamEps ε * φ_ε ε x) ∧
          Tendsto (fun ε ↦ ε ^ (-sgWalkDimension) * lamEps ε) (nhdsWithin 0 (Set.Ioi 0))
            (𝓝 (c * μval)) ∧
          TendstoUniformlyOn φ_ε φ (nhdsWithin 0 (Set.Ioi 0)) sierpinskiGasket) ∧
      (∃ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
          (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
          ∀ᵐ ω ∂P, ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (μval : ℝ)
            (hφ : MemLp φ 2 sierpinskiMeasure) (hdom : hφ.toLp φ ∈ L.domain),
            ContinuousOn φ sierpinskiGasket → hφ.toLp φ ≠ 0 →
            L ⟨hφ.toLp φ, hdom⟩ = μval • hφ.toLp φ →
            ∃ (φn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (lamn : ℕ → ℝ),
              (∀ (n : ℕ) (j : Fin n),
                randomGraphLaplacianEps (fun i : Fin n ↦ X i.val) (ε n) (φn n) (X j.val ω) ω =
                  lamn n * φn n (X j.val ω)) ∧
              Tendsto (fun n : ℕ ↦ (ε n) ^ (-sgWalkDimension) * lamn n) atTop (𝓝 (c * μval)) ∧
              TendstoUniformlyOn φn φ atTop sierpinskiGasket)) := rfl

/-- **Conjecture `\label{conj-no-conv3}` (L1017–1019)**: for continuous `f` with Hölder-continuous
`L f` on `SG` (for Kigami's standard Neumann Laplacian `L`) and Euclidean-metric averaging and
random graph Laplacians, there exists a sequence `ε_j → 0⁺` along which the rescaled Euclidean
averaging Laplacian (and similarly the expected rescaled Euclidean random graph Laplacian) converges
to `c • L f` in the weak-`L²(μ)` topology, while for non-harmonic `f` (`L f ≠ 0`) convergence fails
in the strong-`L²(μ)` norm topology for every sequence `ε_j → 0⁺`. -/
def ConjectureSierpinskiEuclideanWeakNotStrong.{u} : Prop :=
  ∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
    IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
    ∀ (f Lf : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hf : MemLp f 2 sierpinskiMeasure) (hLf : MemLp Lf 2 sierpinskiMeasure)
      (hdom : hf.toLp f ∈ L.domain),
      ContinuousOn f sierpinskiGasket → L ⟨hf.toLp f, hdom⟩ = hLf.toLp Lf →
      (∃ (C α : ℝ≥0), 0 < α ∧ HolderOnWith C α Lf sierpinskiGasket) →
      (∃ (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 sierpinskiMeasure),
        (∀ j : ℕ, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
        (∀ j : ℕ, (u j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[sierpinskiMeasure]
          fun x ↦ (ε j) ^ (-sgWalkDimension) *
            averagingLaplacianSet sierpinskiMeasure (fun z ↦ Metric.closedBall z (ε j)) f x) ∧
        ∀ ψ : Lp ℝ 2 sierpinskiMeasure,
          Tendsto (fun j : ℕ ↦ ⟪u j, ψ⟫_ℝ) atTop (𝓝 ⟪c • hLf.toLp Lf, ψ⟫_ℝ)) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
        (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
        ∃ (ε : ℕ → ℝ) (N : ℕ → ℕ) (v : ℕ → Lp ℝ 2 sierpinskiMeasure),
          (∀ j : ℕ, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
          (∀ j : ℕ, (v j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[sierpinskiMeasure]
            fun x ↦ (ε j) ^ (-sgWalkDimension) *
              ∫ ω, randomGraphLaplacianEps (fun i : Fin (N j) ↦ X i.val) (ε j) f x ω ∂P) ∧
          ∀ ψ : Lp ℝ 2 sierpinskiMeasure,
            Tendsto (fun j : ℕ ↦ ⟪v j, ψ⟫_ℝ) atTop (𝓝 ⟪c • hLf.toLp Lf, ψ⟫_ℝ)) ∧
      (hLf.toLp Lf ≠ 0 →
        ∀ (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 sierpinskiMeasure),
          (∀ j : ℕ, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
          (∀ j : ℕ, (u j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[sierpinskiMeasure]
            fun x ↦ (ε j) ^ (-sgWalkDimension) *
              averagingLaplacianSet sierpinskiMeasure (fun z ↦ Metric.closedBall z (ε j)) f x) →
          ¬ Tendsto (fun j : ℕ ↦ ‖u j - c • hLf.toLp Lf‖) atTop (𝓝 0))

/-- Definitional unfolding of `ConjectureSierpinskiEuclideanWeakNotStrong`. -/
lemma conjectureSierpinskiEuclideanWeakNotStrong_def.{u} :
    ConjectureSierpinskiEuclideanWeakNotStrong.{u} =
    (∃ (L : Lp ℝ 2 sierpinskiMeasure →ₗ.[ℝ] Lp ℝ 2 sierpinskiMeasure) (c : ℝ),
      IsKigamiNeumannLaplacian L ∧ c ≠ 0 ∧
      ∀ (f Lf : EuclideanSpace ℝ (Fin 2) → ℝ)
        (hf : MemLp f 2 sierpinskiMeasure) (hLf : MemLp Lf 2 sierpinskiMeasure)
        (hdom : hf.toLp f ∈ L.domain),
        ContinuousOn f sierpinskiGasket → L ⟨hf.toLp f, hdom⟩ = hLf.toLp Lf →
        (∃ (C α : ℝ≥0), 0 < α ∧ HolderOnWith C α Lf sierpinskiGasket) →
        (∃ (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 sierpinskiMeasure),
          (∀ j : ℕ, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
          (∀ j : ℕ, (u j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[sierpinskiMeasure]
            fun x ↦ (ε j) ^ (-sgWalkDimension) *
              averagingLaplacianSet sierpinskiMeasure (fun z ↦ Metric.closedBall z (ε j)) f x) ∧
          ∀ ψ : Lp ℝ 2 sierpinskiMeasure,
            Tendsto (fun j : ℕ ↦ ⟪u j, ψ⟫_ℝ) atTop (𝓝 ⟪c • hLf.toLp Lf, ψ⟫_ℝ)) ∧
        (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun X P →
          (∀ j : ℕ, HasLaw (X j) sierpinskiMeasure P) →
          ∃ (ε : ℕ → ℝ) (N : ℕ → ℕ) (v : ℕ → Lp ℝ 2 sierpinskiMeasure),
            (∀ j : ℕ, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
            (∀ j : ℕ, (v j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[sierpinskiMeasure]
              fun x ↦ (ε j) ^ (-sgWalkDimension) *
                ∫ ω, randomGraphLaplacianEps (fun i : Fin (N j) ↦ X i.val) (ε j) f x ω ∂P) ∧
            ∀ ψ : Lp ℝ 2 sierpinskiMeasure,
              Tendsto (fun j : ℕ ↦ ⟪v j, ψ⟫_ℝ) atTop (𝓝 ⟪c • hLf.toLp Lf, ψ⟫_ℝ)) ∧
        (hLf.toLp Lf ≠ 0 →
          ∀ (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 sierpinskiMeasure),
            (∀ j : ℕ, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
            (∀ j : ℕ, (u j : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[sierpinskiMeasure]
              fun x ↦ (ε j) ^ (-sgWalkDimension) *
                averagingLaplacianSet sierpinskiMeasure (fun z ↦ Metric.closedBall z (ε j)) f x) →
            ¬ Tendsto (fun j : ℕ ↦ ‖u j - c • hLf.toLp Lf‖) atTop (𝓝 0))) := rfl

end OpenConjectures
end Papers.arxiv_2406_19510
end
