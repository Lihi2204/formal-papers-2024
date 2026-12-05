module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2401_10981.Defs

import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Irreducible Loop Integrals and Asymptotic Expansions

This module formalizes Sections 3.1 and 3.1.1 of Padilla and Smith (`arXiv:2401.10981v1`),
developing $\eta$-regularized one-fold irreducible loop integrals (ILIs) on 4D Euclidean momentum
space, Wick rotation and rotational averaging for rank-2 and rank-4 tensor ILIs, partial-fraction
reductions, 4D spherical reduction, and large-cutoff asymptotics ($\Lambda \to \infty$) for
convergent ($\alpha > 0$), logarithmically divergent ($\alpha = 0$), quadratically divergent
($\alpha = -1$), and higher power-divergent ($\alpha \le -2$) loop integrals under standard Lean
axioms.

## Main declarations

- `minkowskiMetricInv`, `euclidMetricInv`, `symTensor4`, `euclidSymTensor4`: inverse mostly-positive
  Minkowski metric $\mathrm{diag}(-1, 1, 1, 1)$ built on `PseudoEuclidean.minkowski13Sign`,
  Euclidean Kronecker delta, and totally symmetric rank-4 tensor $S^{\mu\nu\rho\sigma}$.
- `wickFactor`, `wickMomentum`, `wickTensorILI2`, `tensorILI2`, `wickTensorILI4`, `tensorILI4`,
  `scalarILI`: genuine 4D momentum-space and Wick-rotated loop integrals over
  `EuclideanSpace ℝ (Fin 4)`.
- `integral_euclid_mul_mul_radial`, `integral_euclid_mul4_radial`: 4D Euclidean rotational
  averaging identities via coordinate sign-flips, permutations, and $45^\circ$ rotations.
- `tensorILI2_eq_radial_4d`, `tensorILI4_eq_radial_4d`, `tensorILI2_eq_scalarILI`,
  `tensorILI4_eq_scalarILI`: rotational reductions (`\eqref{JLIs2}`–`\eqref{JLIs3}`) and
  partial-fraction decompositions (`\eqref{decomp1}`–`\eqref{decomp2}`).
- `scalarILI_eq_radial`, `scalarILI_tendsto_of_pos`, `scalarILI_zero_isLittleO`,
  `scalarILI_neg_one_isLittleO`, `scalarILI_neg_add_two`: 4D spherical integral reduction and
  large-cutoff asymptotic expansions (`\eqref{ascon}`–`\eqref{asn}`).

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 3.1 (`\label{sec:eta}`, lines 378–397) and Section 3.1.1 (`\label{sec:ilis}`,
  lines 399–450, equations `\eqref{ILIs1}`–`\eqref{gammanint}`).

## Formalization Notes

None in Section 3.1 / 3.1.1.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology BigOperators ENNReal

/-! ### 1. Metrics, Symmetric Rank-4 Tensor, and Wick Rotation Factors -/

section MetricsAndTensors

/-- Inverse Minkowski metric $g^{\mu\nu} = \mathrm{diag}(-1, 1, 1, 1)$ in mostly-positive
signature, built on `PseudoEuclidean.minkowski13Sign`. -/
def minkowskiMetricInv (μ ν : Fin 4) : ℝ :=
  if μ = ν then PseudoEuclidean.minkowski13Sign μ else 0

theorem minkowskiMetricInv_def :
    minkowskiMetricInv = fun μ ν ↦
      if μ = ν then PseudoEuclidean.minkowski13Sign μ else 0 := by rfl

@[simp] theorem minkowskiMetricInv_apply (μ ν : Fin 4) :
    minkowskiMetricInv μ ν = if μ = ν then PseudoEuclidean.minkowski13Sign μ else 0 := by rfl

theorem minkowskiMetricInv_symm (μ ν : Fin 4) :
    minkowskiMetricInv μ ν = minkowskiMetricInv ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · simp [minkowskiMetricInv_apply, h, Ne.symm h]

/-- Inverse 4D Euclidean Kronecker delta metric $\delta^{\mu\nu}$. -/
def euclidMetricInv (μ ν : Fin 4) : ℝ := if μ = ν then 1 else 0

theorem euclidMetricInv_def :
    euclidMetricInv = fun μ ν ↦ if μ = ν then (1 : ℝ) else 0 := by rfl

@[simp] theorem euclidMetricInv_apply (μ ν : Fin 4) :
    euclidMetricInv μ ν = if μ = ν then 1 else 0 := by rfl

theorem euclidMetricInv_symm (μ ν : Fin 4) : euclidMetricInv μ ν = euclidMetricInv ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · simp [euclidMetricInv_apply, h, Ne.symm h]

/-- Totally symmetric rank-4 Minkowski tensor
$S^{\mu\nu\rho\sigma} = g^{\mu\nu}g^{\rho\sigma} + g^{\mu\rho}g^{\nu\sigma} +
g^{\mu\sigma}g^{\nu\rho}$. -/
def symTensor4 (μ ν ρ σ : Fin 4) : ℝ :=
  minkowskiMetricInv μ ν * minkowskiMetricInv ρ σ +
    minkowskiMetricInv μ ρ * minkowskiMetricInv ν σ +
    minkowskiMetricInv μ σ * minkowskiMetricInv ν ρ

theorem symTensor4_def :
    symTensor4 = fun μ ν ρ σ ↦
      minkowskiMetricInv μ ν * minkowskiMetricInv ρ σ +
        minkowskiMetricInv μ ρ * minkowskiMetricInv ν σ +
        minkowskiMetricInv μ σ * minkowskiMetricInv ν ρ := by rfl

@[simp] theorem symTensor4_apply (μ ν ρ σ : Fin 4) :
    symTensor4 μ ν ρ σ =
      minkowskiMetricInv μ ν * minkowskiMetricInv ρ σ +
        minkowskiMetricInv μ ρ * minkowskiMetricInv ν σ +
        minkowskiMetricInv μ σ * minkowskiMetricInv ν ρ := by rfl

theorem symTensor4_swap_left (μ ν ρ σ : Fin 4) : symTensor4 μ ν ρ σ = symTensor4 ν μ ρ σ := by
  simp only [symTensor4_apply, minkowskiMetricInv_symm]; ring

theorem symTensor4_swap_mid (μ ν ρ σ : Fin 4) : symTensor4 μ ν ρ σ = symTensor4 μ ρ ν σ := by
  simp only [symTensor4_apply, minkowskiMetricInv_symm]; ring

theorem symTensor4_swap_right (μ ν ρ σ : Fin 4) : symTensor4 μ ν ρ σ = symTensor4 μ ν σ ρ := by
  simp only [symTensor4_apply, minkowskiMetricInv_symm]; ring

/-- Totally symmetric rank-4 Euclidean tensor
$\delta^{\mu\nu}\delta^{\rho\sigma} + \delta^{\mu\rho}\delta^{\nu\sigma} +
\delta^{\mu\sigma}\delta^{\nu\rho}$. -/
def euclidSymTensor4 (μ ν ρ σ : Fin 4) : ℝ :=
  euclidMetricInv μ ν * euclidMetricInv ρ σ +
    euclidMetricInv μ ρ * euclidMetricInv ν σ +
    euclidMetricInv μ σ * euclidMetricInv ν ρ

theorem euclidSymTensor4_def :
    euclidSymTensor4 = fun μ ν ρ σ ↦
      euclidMetricInv μ ν * euclidMetricInv ρ σ +
        euclidMetricInv μ ρ * euclidMetricInv ν σ +
        euclidMetricInv μ σ * euclidMetricInv ν ρ := by rfl

@[simp] theorem euclidSymTensor4_apply (μ ν ρ σ : Fin 4) :
    euclidSymTensor4 μ ν ρ σ =
      euclidMetricInv μ ν * euclidMetricInv ρ σ +
        euclidMetricInv μ ρ * euclidMetricInv ν σ +
        euclidMetricInv μ σ * euclidMetricInv ν ρ := by rfl

theorem euclidSymTensor4_swap_left (μ ν ρ σ : Fin 4) :
    euclidSymTensor4 μ ν ρ σ = euclidSymTensor4 ν μ ρ σ := by
  simp only [euclidSymTensor4_apply, euclidMetricInv_symm]; ring

theorem euclidSymTensor4_swap_mid (μ ν ρ σ : Fin 4) :
    euclidSymTensor4 μ ν ρ σ = euclidSymTensor4 μ ρ ν σ := by
  simp only [euclidSymTensor4_apply, euclidMetricInv_symm]; ring

theorem euclidSymTensor4_swap_right (μ ν ρ σ : Fin 4) :
    euclidSymTensor4 μ ν ρ σ = euclidSymTensor4 μ ν σ ρ := by
  simp only [euclidSymTensor4_apply, euclidMetricInv_symm]; ring

/-- Wick rotation factor for momentum components $k_0 \to i k_4$, sending index `0` to `i` and
spatial indices `1, 2, 3` to `1`. -/
def wickFactor (μ : Fin 4) : ℂ := if μ = 0 then Complex.I else 1

theorem wickFactor_def : wickFactor = fun μ : Fin 4 ↦ if μ = 0 then Complex.I else 1 := by rfl
theorem wickFactor_apply (μ : Fin 4) : wickFactor μ = if μ = 0 then Complex.I else 1 := by rfl

theorem wickFactor_mul_self (μ : Fin 4) :
    wickFactor μ * wickFactor μ = (PseudoEuclidean.minkowski13Sign μ : ℂ) := by
  simp only [wickFactor_apply, PseudoEuclidean.minkowski13Sign_def]
  fin_cases μ <;> simp

theorem wickFactor_mul_euclidMetricInv (μ ν : Fin 4) :
    wickFactor μ * wickFactor ν * (euclidMetricInv μ ν : ℂ) = (minkowskiMetricInv μ ν : ℂ) := by
  by_cases h : μ = ν
  · subst h; simp [euclidMetricInv_apply, minkowskiMetricInv_apply, wickFactor_mul_self]
  · simp [euclidMetricInv_apply, minkowskiMetricInv_apply, h]

theorem wickFactor4_mul_euclidSymTensor4 (μ ν ρ σ : Fin 4) :
    wickFactor μ * wickFactor ν * wickFactor ρ * wickFactor σ *
      (euclidSymTensor4 μ ν ρ σ : ℂ) = (symTensor4 μ ν ρ σ : ℂ) := by
  simp only [euclidSymTensor4_apply, symTensor4_apply, Complex.ofReal_add, Complex.ofReal_mul]
  calc wickFactor μ * wickFactor ν * wickFactor ρ * wickFactor σ *
        ((euclidMetricInv μ ν : ℂ) * (euclidMetricInv ρ σ : ℂ) +
          (euclidMetricInv μ ρ : ℂ) * (euclidMetricInv ν σ : ℂ) +
          (euclidMetricInv μ σ : ℂ) * (euclidMetricInv ν ρ : ℂ))
      = (wickFactor μ * wickFactor ν * (euclidMetricInv μ ν : ℂ)) *
          (wickFactor ρ * wickFactor σ * (euclidMetricInv ρ σ : ℂ)) +
        (wickFactor μ * wickFactor ρ * (euclidMetricInv μ ρ : ℂ)) *
          (wickFactor ν * wickFactor σ * (euclidMetricInv ν σ : ℂ)) +
        (wickFactor μ * wickFactor σ * (euclidMetricInv μ σ : ℂ)) *
          (wickFactor ν * wickFactor ρ * (euclidMetricInv ν ρ : ℂ)) := by ring
    _ = _ := by simp only [wickFactor_mul_euclidMetricInv]

end MetricsAndTensors

/-! ### 2. 4D Euclidean Rotational Averaging -/

section RotationalAveraging

private noncomputable def euclidOrthogonalEquiv
    (f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x)
    (hsq : ∀ x, ∑ i : Fin 4, (f x i) ^ 2 = ∑ i : Fin 4, (x i) ^ 2) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf
  map_add' := hadd
  map_smul' := hsmul
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hsq x

private noncomputable def negCoordIso (α : Fin 4) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ if i = α then -x i else x i)
  euclidOrthogonalEquiv f f
    (fun x y ↦ by ext i; dsimp [f]; split_ifs <;> simp [neg_add_rev]; ring)
    (fun c x ↦ by ext i; dsimp [f]; split_ifs <;> simp)
    (fun x ↦ by ext i; dsimp [f]; split_ifs <;> simp)
    (fun x ↦ by ext i; dsimp [f]; split_ifs <;> simp)
    (fun x ↦ Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; split_ifs <;> ring)

private noncomputable def permCoordIso (p : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ x (p i))
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ x (p.symm i))
  euclidOrthogonalEquiv f g (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x ↦ by ext i; dsimp [f, g]; simp) (fun x ↦ by ext i; dsimp [f, g]; simp)
    (fun x ↦ Equiv.sum_comp p (fun i ↦ (x i) ^ 2))

private noncomputable def rot01Iso :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x ↦ WithLp.toLp 2
    (fun i ↦ if i = 0 then (x 0 + x 1) / √2 else if i = 1 then (x 0 - x 1) / √2 else x i)
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    have hsq2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · change ((x 0 + x 1) / √2 + (x 0 - x 1) / √2) / √2 = x 0
      field_simp [hsq2]; rw [hsq2_sq]; ring
    · change ((x 0 + x 1) / √2 - (x 0 - x 1) / √2) / √2 = x 1
      field_simp [hsq2]; rw [hsq2_sq]; ring
    · simp only [f, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · simp only [f, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  euclidOrthogonalEquiv f f
    (fun x y ↦ by ext i; dsimp [f]; split_ifs <;> ring)
    (fun c x ↦ by ext i; dsimp [f]; split_ifs <;> ring) hinv hinv
    (fun x ↦ by
      simp only [Fin.sum_univ_four, f, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      change ((x 0 + x 1) / √2) ^ 2 + ((x 0 - x 1) / √2) ^ 2 + x 2 ^ 2 + x 3 ^ 2 = _
      field_simp; rw [hsq2]; ring)

private lemma integral_comp_isometry {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : EuclideanSpace ℝ (Fin 4) → G) :
    ∫ k : EuclideanSpace ℝ (Fin 4), g (e k) = ∫ k : EuclideanSpace ℝ (Fin 4), g k :=
  e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

private lemma abs_coord_le_norm (k : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) : |k μ| ≤ ‖k‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k μ

private lemma integrable_euclid_coord_mul {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 2 * F ‖k‖))
    (μ ν : Fin 4) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ k μ * k ν * F ‖k‖) := by
  have hc := fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  refine hF_int.mono
    (((hc μ).mul (hc ν)).mul (hF_meas.comp continuous_norm.measurable)).aestronglyMeasurable
    (.of_forall fun k ↦ ?_)
  have h1 := abs_coord_le_norm k μ; have h2 := abs_coord_le_norm k ν
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ‖k‖)]
  calc |k μ| * |k ν| * |F ‖k‖| ≤ ‖k‖ * ‖k‖ * |F ‖k‖| := by gcongr
    _ = ‖k‖ ^ 2 * |F ‖k‖| := by ring

private lemma integrable_euclid_coord_mul4 {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 4 * F ‖k‖))
    (μ ν ρ σ : Fin 4) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ k μ * k ν * k ρ * k σ * F ‖k‖) := by
  have hc := fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  refine hF_int.mono
    (((((hc μ).mul (hc ν)).mul (hc ρ)).mul (hc σ)).mul
      (hF_meas.comp continuous_norm.measurable)).aestronglyMeasurable
    (.of_forall fun k ↦ ?_)
  have h1 := abs_coord_le_norm k μ; have h2 := abs_coord_le_norm k ν
  have h3 := abs_coord_le_norm k ρ; have h4 := abs_coord_le_norm k σ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg k) 4)]
  calc |k μ| * |k ν| * |k ρ| * |k σ| * |F ‖k‖|
      ≤ ‖k‖ * ‖k‖ * ‖k‖ * ‖k‖ * |F ‖k‖| := by gcongr
    _ = ‖k‖ ^ 4 * |F ‖k‖| := by ring

/-- 4D Euclidean rank-2 rotational averaging: for any radial function `F ‖k‖` with
`‖k‖ ^ 2 * F ‖k‖` integrable, `∫ k, k μ * k ν * F ‖k‖` equals
`(1 / 4) * euclidMetricInv μ ν * ∫ k, ‖k‖ ^ 2 * F ‖k‖`. -/
theorem integral_euclid_mul_mul_radial {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 2 * F ‖k‖))
    (μ ν : Fin 4) :
    (∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖) =
      (1 / 4 : ℝ) * euclidMetricInv μ ν *
        ∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 2 * F ‖k‖ := by
  by_cases hμν : μ = ν
  · subst hμν
    have hswap : ∀ α : Fin 4,
        (∫ k : EuclideanSpace ℝ (Fin 4), k α * k α * F ‖k‖) =
          ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k μ * F ‖k‖ := fun α ↦ by
      let p := Equiv.swap α μ
      refine (integral_comp_isometry (permCoordIso p) _).symm.trans
        (integral_congr_ae (.of_forall fun k ↦ ?_))
      dsimp only; rw [(permCoordIso p).norm_map k]
      change k (p α) * k (p α) * F ‖k‖ = _; simp [p, Equiv.swap_apply_left]
    have heq : (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 2 * F ‖k‖) =
        fun k ↦ ∑ α : Fin 4, k α * k α * F ‖k‖ := by
      funext k; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [Real.norm_eq_abs, sq]
    have h4 : (∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 2 * F ‖k‖) =
        4 * ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k μ * F ‖k‖ := by
      rw [heq, integral_finsetSum _ fun α _ ↦ integrable_euclid_coord_mul hF_meas hF_int α α]
      simp_rw [hswap]; simp
    rw [euclidMetricInv_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, h4]; ring
  · have hneg : (∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖) =
        -(∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖) := by
      calc ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖
          = ∫ k : EuclideanSpace ℝ (Fin 4),
              (negCoordIso μ k) μ * (negCoordIso μ k) ν * F ‖negCoordIso μ k‖ :=
            (integral_comp_isometry (negCoordIso μ) _).symm
        _ = ∫ k : EuclideanSpace ℝ (Fin 4), -(k μ * k ν * F ‖k‖) := by
            refine integral_congr_ae (.of_forall fun k ↦ ?_)
            dsimp only; rw [(negCoordIso μ).norm_map k]
            change (if μ = μ then -k μ else k μ) * (if ν = μ then -k ν else k ν) * F ‖k‖ = _
            simp [Ne.symm hμν]
        _ = -(∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖) := integral_neg _
    have hzero : ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖ = 0 := by linarith
    rw [hzero, euclidMetricInv_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hμν),
      mul_zero, zero_mul]

private lemma integral_euclid_mul4_neg_coord {F : ℝ → ℝ} (α μ ν ρ σ : Fin 4) :
    (∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖) =
      (if μ = α then (-1 : ℝ) else 1) * (if ν = α then (-1 : ℝ) else 1) *
        (if ρ = α then (-1 : ℝ) else 1) * (if σ = α then (-1 : ℝ) else 1) *
        ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖ := by
  let sgn : Fin 4 → ℝ := fun i ↦ if i = α then (-1 : ℝ) else 1
  calc ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖
      = ∫ k : EuclideanSpace ℝ (Fin 4),
          (negCoordIso α k) μ * (negCoordIso α k) ν *
            (negCoordIso α k) ρ * (negCoordIso α k) σ * F ‖negCoordIso α k‖ :=
        (integral_comp_isometry (negCoordIso α) _).symm
    _ = ∫ k : EuclideanSpace ℝ (Fin 4),
          (sgn μ * sgn ν * sgn ρ * sgn σ) * (k μ * k ν * k ρ * k σ * F ‖k‖) := by
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        dsimp only; rw [(negCoordIso α).norm_map k]
        have hc : ∀ i, (negCoordIso α k) i = sgn i * k i := fun i ↦ by
          change (if i = α then -k i else k i) = sgn i * k i; dsimp [sgn]; split_ifs <;> simp
        rw [hc μ, hc ν, hc ρ, hc σ]; ring
    _ = (sgn μ * sgn ν * sgn ρ * sgn σ) *
          ∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖ :=
        integral_const_mul _ _

private lemma integral_euclid_mul4_perm {F : ℝ → ℝ} (p : Equiv.Perm (Fin 4))
    (μ ν ρ σ : Fin 4) :
    (∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖) =
      ∫ k : EuclideanSpace ℝ (Fin 4), k (p μ) * k (p ν) * k (p ρ) * k (p σ) * F ‖k‖ := by
  refine (integral_comp_isometry (permCoordIso p) _).symm.trans
    (integral_congr_ae (.of_forall fun k ↦ ?_))
  dsimp only; rw [(permCoordIso p).norm_map k]; rfl

private lemma exists_perm_pair {a b : Fin 4} (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = a ∧ p 1 = b := by
  let p₁ := Equiv.swap 0 a
  have hb' : p₁.symm b ≠ 0 := fun h ↦ hab (by
    calc a = p₁ 0 := (Equiv.swap_apply_left 0 a).symm
      _ = p₁ (p₁.symm b) := by rw [h]
      _ = b := Equiv.apply_symm_apply p₁ b)
  refine ⟨(Equiv.swap 1 (p₁.symm b)).trans p₁, ?_, ?_⟩
  · have h0 : Equiv.swap (1 : Fin 4) (p₁.symm b) 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) hb'.symm
    rw [Equiv.trans_apply, h0]; exact Equiv.swap_apply_left 0 a
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]; exact Equiv.apply_symm_apply p₁ b

/-- 4D Euclidean rank-4 rotational averaging: for any radial function `F ‖k‖` with
`‖k‖ ^ 4 * F ‖k‖` integrable, `∫ k, k μ * k ν * k ρ * k σ * F ‖k‖` equals
`(1 / 24) * euclidSymTensor4 μ ν ρ σ * ∫ k, ‖k‖ ^ 4 * F ‖k‖`. -/
theorem integral_euclid_mul4_radial {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 4 * F ‖k‖))
    (μ ν ρ σ : Fin 4) :
    (∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖) =
      (1 / 24 : ℝ) * euclidSymTensor4 μ ν ρ σ *
        ∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 4 * F ‖k‖ := by
  let I : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun a b c d ↦ ∫ k : EuclideanSpace ℝ (Fin 4), k a * k b * k c * k d * F ‖k‖
  let J : ℝ := ∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 4 * F ‖k‖
  have hI0000_1111 : I 0 0 0 0 = I 1 1 1 1 := integral_euclid_mul4_perm (Equiv.swap 0 1) 0 0 0 0
  have hI0001 : I 0 0 0 1 = 0 := by
    have h := integral_euclid_mul4_neg_coord (F := F) 1 0 0 0 1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_neg] at h; linarith
  have hI0111 : I 0 1 1 1 = 0 := by
    have h := integral_euclid_mul4_neg_coord (F := F) 0 0 1 1 1
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, neg_mul] at h; linarith
  have hrot : I 0 0 0 0 =
      (1 / 4 : ℝ) * (I 0 0 0 0 + 4 * I 0 0 0 1 + 6 * I 0 0 1 1 + 4 * I 0 1 1 1 + I 1 1 1 1) := by
    have h0 : I 0 0 0 0 = ∫ k : EuclideanSpace ℝ (Fin 4), ((rot01Iso k) 0) ^ 4 * F ‖rot01Iso k‖ :=
      (integral_comp_isometry rot01Iso
        (fun k : EuclideanSpace ℝ (Fin 4) ↦ k 0 * k 0 * k 0 * k 0 * F ‖k‖)).symm.trans
        (integral_congr_ae (.of_forall fun k ↦ by dsimp only; ring))
    let f4 := fun a b c d (k : EuclideanSpace ℝ (Fin 4)) ↦ k a * k b * k c * k d * F ‖k‖
    have hint := fun a b c d ↦ integrable_euclid_coord_mul4 hF_meas hF_int a b c d
    have hexp : (fun k : EuclideanSpace ℝ (Fin 4) ↦ ((rot01Iso k) 0) ^ 4 * F ‖rot01Iso k‖) =
        fun k ↦ (1 / 4 : ℝ) * f4 0 0 0 0 k + f4 0 0 0 1 k + (6 / 4 : ℝ) * f4 0 0 1 1 k +
          f4 0 1 1 1 k + (1 / 4 : ℝ) * f4 1 1 1 1 k := by
      funext k
      have hsq2 : (√2 : ℝ) ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
      have hc : (rot01Iso k) 0 = (k 0 + k 1) / √2 := rfl
      dsimp only [f4]; rw [rot01Iso.norm_map k, hc, div_pow, hsq2]; ring
    have ht01 : Integrable (fun k ↦ (1 / 4 : ℝ) * f4 0 0 0 0 k + f4 0 0 0 1 k) :=
      ((hint 0 0 0 0).const_mul _).add (hint 0 0 0 1)
    have ht012 : Integrable (fun k ↦
        (1 / 4 : ℝ) * f4 0 0 0 0 k + f4 0 0 0 1 k + (6 / 4 : ℝ) * f4 0 0 1 1 k) :=
      ht01.add ((hint 0 0 1 1).const_mul _)
    have ht0123 : Integrable (fun k ↦ (1 / 4 : ℝ) * f4 0 0 0 0 k + f4 0 0 0 1 k +
        (6 / 4 : ℝ) * f4 0 0 1 1 k + f4 0 1 1 1 k) := ht012.add (hint 0 1 1 1)
    rw [hexp, integral_add ht0123 ((hint 1 1 1 1).const_mul _), integral_add ht012 (hint 0 1 1 1),
      integral_add ht01 ((hint 0 0 1 1).const_mul _),
      integral_add ((hint 0 0 0 0).const_mul _) (hint 0 0 0 1)] at h0
    simp only [integral_const_mul, I] at h0; linarith
  have h0000_eq : I 0 0 0 0 = 3 * I 0 0 1 1 := by linarith [hrot, hI0000_1111, hI0001, hI0111]
  have hdiag : ∀ a : Fin 4, I a a a a = 3 * I 0 0 1 1 := fun a ↦ by
    have hp := integral_euclid_mul4_perm (F := F) (Equiv.swap 0 a) 0 0 0 0
    simp only [Equiv.swap_apply_left] at hp
    change I 0 0 0 0 = I a a a a at hp; rw [← hp]; exact h0000_eq
  have hpair : ∀ {a b : Fin 4}, a ≠ b → I a a b b = I 0 0 1 1 := fun {a b} hab ↦ by
    rcases exists_perm_pair hab with ⟨p, h0, h1⟩
    dsimp only [I]; rw [integral_euclid_mul4_perm p 0 0 1 1, h0, h1]
  have hJ : J = 24 * I 0 0 1 1 := by
    have heq : (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 4 * F ‖k‖) =
        fun k ↦ ∑ a : Fin 4, ∑ b : Fin 4, k a * k a * k b * k b * F ‖k‖ := by
      funext k
      have hsq : ‖k‖ ^ 2 = ∑ a : Fin 4, k a * k a := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by simp [sq]
      rw [show ‖k‖ ^ 4 * F ‖k‖ = (‖k‖ ^ 2 * ‖k‖ ^ 2) * F ‖k‖ by ring, hsq, Finset.sum_mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hrow : ∀ a : Fin 4, (∑ b : Fin 4, I a a b b) = 6 * I 0 0 1 1 := fun a ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        Finset.sum_congr rfl fun b hb ↦ hpair (Finset.ne_of_mem_erase hb).symm]
      simp [hdiag a]; ring
    dsimp [J]; rw [heq, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_euclid_coord_mul4 hF_meas hF_int a a b b]
    simp_rw [I] at hrow
    simp_rw [integral_finsetSum _ fun b _ ↦ integrable_euclid_coord_mul4 hF_meas hF_int _ _ b b,
      hrow]; simp; ring
  have hI0011 : I 0 0 1 1 = (1 / 24 : ℝ) * J := by linarith
  have hdiag_pair : ∀ a b c d : Fin 4, a = b →
      I a b c d = (1 / 24 : ℝ) * euclidSymTensor4 a b c d * J := by
    intro a b c d hab; subst hab
    by_cases hcd : c = d
    · subst hcd; by_cases hac : a = c
      · subst hac; have hS : euclidSymTensor4 a a a a = 3 := by simp; norm_num
        change I a a a a = _; rw [hS, hdiag a, hI0011]; ring
      · have hS : euclidSymTensor4 a a c c = 1 := by simp [hac]
        change I a a c c = _; rw [hS, hpair hac, hI0011]; ring
    · have hzero : I a a c d = 0 := by
        by_cases hca : c = a
        · subst hca; have h := integral_euclid_mul4_neg_coord (F := F) d c c c d
          simp only [hcd, ↓reduceIte, mul_one, mul_neg] at h; linarith
        · have h := integral_euclid_mul4_neg_coord (F := F) c a a c d
          simp only [Ne.symm hca, Ne.symm hcd, ↓reduceIte, mul_one] at h; linarith
      have hS : euclidSymTensor4 a a c d = 0 := by
        by_cases hca : c = a
        · subst hca; simp [hcd]
        · simp [hcd, Ne.symm hca]
      change I a a c d = _; rw [hzero, hS]; ring
  by_cases hμν : μ = ν
  · exact hdiag_pair μ ν ρ σ hμν
  · by_cases hμρ : μ = ρ
    · have hI : I μ ν ρ σ = I μ ρ ν σ := integral_congr_ae (.of_forall fun k ↦ by ring)
      change I μ ν ρ σ = _; rw [hI, euclidSymTensor4_swap_mid]; exact hdiag_pair μ ρ ν σ hμρ
    · by_cases hμσ : μ = σ
      · have hI : I μ ν ρ σ = I μ σ ρ ν := integral_congr_ae (.of_forall fun k ↦ by ring)
        have hS : euclidSymTensor4 μ ν ρ σ = euclidSymTensor4 μ σ ρ ν := by
          rw [euclidSymTensor4_swap_right, euclidSymTensor4_swap_mid, euclidSymTensor4_swap_right]
        change I μ ν ρ σ = _; rw [hI, hS]; exact hdiag_pair μ σ ρ ν hμσ
      · have hzero : I μ ν ρ σ = 0 := by
          have h := integral_euclid_mul4_neg_coord (F := F) μ μ ν ρ σ
          simp only [↓reduceIte, Ne.symm hμν, Ne.symm hμρ, Ne.symm hμσ, neg_mul] at h; linarith
        have hS : euclidSymTensor4 μ ν ρ σ = 0 := by simp [hμν, hμρ, hμσ]
        change I μ ν ρ σ = _; rw [hzero, hS]; ring

end RotationalAveraging

/-! ### 3. Irreducible Loop Integrals, Integrability, Linearity, and Partial Fractions -/

section ILIDefinitions

/-- Scalar one-fold irreducible loop integral in 4D Euclidean momentum space:
$J_{-2\alpha}[\eta](M^2) = \int \frac{d^4 k}{(2\pi)^4}
\frac{1}{(k^2 + M^2)^{2 + \alpha}} \eta\left(\frac{|k|}{\Lambda}\right)$. -/
noncomputable def scalarILI (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) : ℝ :=
  (2 * π) ^ (-4 : ℤ) *
    ∫ k : EuclideanSpace ℝ (Fin 4), (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ)

theorem scalarILI_def :
    scalarILI = fun (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) ↦
      (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4), (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ) := by rfl

@[simp] theorem scalarILI_apply (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) :
    scalarILI α η Λ Msq =
      (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4), (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ) := by rfl

/-- Wick-rotated momentum component `wickFactor μ * k μ`. -/
noncomputable def wickMomentum (μ : Fin 4) (k : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  wickFactor μ * (k μ : ℂ)

theorem wickMomentum_def :
    wickMomentum = fun (μ : Fin 4) (k : EuclideanSpace ℝ (Fin 4)) ↦
      wickFactor μ * (k μ : ℂ) := by rfl

theorem wickMomentum_apply (μ : Fin 4) (k : EuclideanSpace ℝ (Fin 4)) :
    wickMomentum μ k = wickFactor μ * (k μ : ℂ) := by rfl

/-- Complex Wick-rotated rank-2 tensor ILI before taking the real part. -/
noncomputable def wickTensorILI2 (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) : ℂ :=
  ((2 * π) ^ (-4 : ℤ) : ℂ) *
    ∫ k : EuclideanSpace ℝ (Fin 4),
      wickMomentum μ k * wickMomentum ν k *
        (((‖k‖ ^ 2 + Msq) ^ (-(3 + α)) * η (‖k‖ / Λ) : ℝ) : ℂ)

theorem wickTensorILI2_def :
    wickTensorILI2 = fun (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) ↦
      ((2 * π) ^ (-4 : ℤ) : ℂ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          wickMomentum μ k * wickMomentum ν k *
            (((‖k‖ ^ 2 + Msq) ^ (-(3 + α)) * η (‖k‖ / Λ) : ℝ) : ℂ) := by rfl

/-- Rank-2 tensor irreducible loop integral $J_{-2\alpha}^{\mu\nu}[\eta](M^2)$, defined as the
real part of the Wick-rotated 4D momentum integral. -/
noncomputable def tensorILI2 (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) : ℝ :=
  (wickTensorILI2 α η Λ Msq μ ν).re

theorem tensorILI2_def :
    tensorILI2 = fun (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) ↦
      (wickTensorILI2 α η Λ Msq μ ν).re := by rfl

@[simp] theorem tensorILI2_apply (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν : Fin 4) :
    tensorILI2 α η Λ Msq μ ν = (wickTensorILI2 α η Λ Msq μ ν).re := by rfl

/-- Complex Wick-rotated rank-4 tensor ILI before taking the real part. -/
noncomputable def wickTensorILI4 (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ σ : Fin 4) : ℂ :=
  ((2 * π) ^ (-4 : ℤ) : ℂ) *
    ∫ k : EuclideanSpace ℝ (Fin 4),
      wickMomentum μ k * wickMomentum ν k * wickMomentum ρ k * wickMomentum σ k *
        (((‖k‖ ^ 2 + Msq) ^ (-(4 + α)) * η (‖k‖ / Λ) : ℝ) : ℂ)

theorem wickTensorILI4_def :
    wickTensorILI4 = fun (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ σ : Fin 4) ↦
      ((2 * π) ^ (-4 : ℤ) : ℂ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          wickMomentum μ k * wickMomentum ν k * wickMomentum ρ k * wickMomentum σ k *
            (((‖k‖ ^ 2 + Msq) ^ (-(4 + α)) * η (‖k‖ / Λ) : ℝ) : ℂ) := by rfl

/-- Rank-4 tensor irreducible loop integral $J_{-2\alpha}^{\mu\nu\rho\sigma}[\eta](M^2)$,
defined as the real part of the Wick-rotated 4D momentum integral. -/
noncomputable def tensorILI4 (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ σ : Fin 4) : ℝ :=
  (wickTensorILI4 α η Λ Msq μ ν ρ σ).re

theorem tensorILI4_def :
    tensorILI4 = fun (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ σ : Fin 4) ↦
      (wickTensorILI4 α η Λ Msq μ ν ρ σ).re := by rfl

@[simp] theorem tensorILI4_apply (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) (μ ν ρ σ : Fin 4) :
    tensorILI4 α η Λ Msq μ ν ρ σ = (wickTensorILI4 α η Λ Msq μ ν ρ σ).re := by rfl

end ILIDefinitions

section IntegrabilityAndReductions

private lemma isHalfLineSchwartz_div {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ : ℝ} (hΛ : 0 < Λ) : IsHalfLineSchwartz (fun r ↦ η (r / Λ)) := by
  simpa [div_eq_inv_mul] using hη.scale (inv_pos.mpr hΛ)

private lemma continuous_sq_add_zpow {Msq : ℝ} (hM : 0 < Msq) (m : ℤ) :
    Continuous (fun r : ℝ ↦ (r ^ 2 + Msq) ^ m) :=
  ((continuous_pow 2).add continuous_const).zpow₀ _ fun r ↦
    Or.inl (ne_of_gt (by positivity : 0 < r ^ 2 + Msq))

lemma integrableOn_Ioi_pow_mul_sq_add_zpow_of_nonneg {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ : ℝ} (hΛ : 0 < Λ) (Msq : ℝ) (p k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ p * (r ^ 2 + Msq) ^ k * η (r / Λ)) (Ioi (0 : ℝ)) := by
  have hηs := isHalfLineSchwartz_div hη hΛ
  have hcont : Continuous (fun r : ℝ ↦ r ^ p * (r ^ 2 + Msq) ^ k * η (r / Λ)) :=
    ((continuous_pow p).mul (((continuous_pow 2).add continuous_const).pow k)).mul hηs.continuous
  have hdom : IntegrableOn (fun r : ℝ ↦ (2 : ℝ) ^ k *
      (|r ^ (p + 2 * k) * η (r / Λ)| + |Msq| ^ k * |r ^ p * η (r / Λ)|)) (Ioi (0 : ℝ)) :=
    ((hηs.integrableOn_pow_mul (p + 2 * k)).norm.add
      ((hηs.integrableOn_pow_mul p).norm.const_mul (|Msq| ^ k))).const_mul (2 ^ k)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.le
  have hadd : |r ^ 2 + Msq| ≤ 2 * max (r ^ 2) |Msq| := by
    calc |r ^ 2 + Msq| ≤ |r ^ 2| + |Msq| := abs_add_le _ _
      _ = r ^ 2 + |Msq| := by rw [abs_of_nonneg (sq_nonneg r)]
      _ ≤ max (r ^ 2) |Msq| + max (r ^ 2) |Msq| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max (r ^ 2) |Msq| := by ring
  have hpow : |r ^ 2 + Msq| ^ k ≤ 2 ^ k * (r ^ (2 * k) + |Msq| ^ k) := by
    calc |r ^ 2 + Msq| ^ k ≤ (2 * max (r ^ 2) |Msq|) ^ k := pow_le_pow_left₀ (abs_nonneg _) hadd k
      _ = 2 ^ k * (max (r ^ 2) |Msq|) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * (r ^ (2 * k) + |Msq| ^ k) := by
          gcongr
          rcases le_total (r ^ 2) |Msq| with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg hr0 _)
          · rw [max_eq_left h, ← pow_mul]
            exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 p), abs_pow]
  calc r ^ p * |r ^ 2 + Msq| ^ k * |η (r / Λ)|
      ≤ r ^ p * (2 ^ k * (r ^ (2 * k) + |Msq| ^ k)) * |η (r / Λ)| := by gcongr
    _ = 2 ^ k * (|r ^ (p + 2 * k) * η (r / Λ)| + |Msq| ^ k * |r ^ p * η (r / Λ)|) := by
        simp only [pow_add, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]; ring

lemma integrableOn_Ioi_pow_mul_sq_add_zpow {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (p : ℕ) (m : ℤ) :
    IntegrableOn (fun r : ℝ ↦ r ^ p * (r ^ 2 + Msq) ^ m * η (r / Λ)) (Ioi (0 : ℝ)) := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    simpa [zpow_natCast] using integrableOn_Ioi_pow_mul_sq_add_zpow_of_nonneg hη hΛ Msq p m
  · have hm' : 0 ≤ -m := by omega
    lift (-m) to ℕ using hm' with k hk
    have hmk : m = -(k : ℤ) := by omega
    have hηs := isHalfLineSchwartz_div hη hΛ
    have hcont : Continuous (fun r : ℝ ↦ r ^ p * (r ^ 2 + Msq) ^ m * η (r / Λ)) :=
      ((continuous_pow p).mul (continuous_sq_add_zpow hM m)).mul hηs.continuous
    refine ((hηs.integrableOn_pow_mul p).norm.const_mul (Msq⁻¹ ^ k)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := hr.le
    have hpos : 0 < r ^ 2 + Msq := by positivity
    have hbd : (r ^ 2 + Msq) ^ m ≤ Msq⁻¹ ^ k := by
      rw [hmk, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hM (by linarith [sq_nonneg r])) k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 p),
      abs_of_nonneg (zpow_nonneg hpos.le m)]
    calc r ^ p * (r ^ 2 + Msq) ^ m * |η (r / Λ)| ≤ r ^ p * (Msq⁻¹ ^ k) * |η (r / Λ)| := by gcongr
      _ = Msq⁻¹ ^ k * |r ^ p * η (r / Λ)| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 p)]; ring

private lemma integrable_euclid_radial_of_Ioi {h : ℝ → ℝ}
    (hcont : Continuous h) (hIoi : IntegrableOn (fun r : ℝ ↦ r ^ 3 * h r) (Ioi (0 : ℝ))) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ h ‖k‖) := by
  refine ⟨(hcont.comp continuous_norm).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, MeasureTheory.lintegral_comp_norm hcont.measurable.eNorm,
    finrank_euclideanSpace_fin]
  have hIoi_lint : ∫⁻ r in Ioi (0 : ℝ), ‖h r‖ₑ * ENNReal.ofReal (r ^ 3) < ∞ := by
    have heq : ∫⁻ r in Ioi (0 : ℝ), ‖h r‖ₑ * ENNReal.ofReal (r ^ 3) =
        ∫⁻ r in Ioi (0 : ℝ), ‖r ^ 3 * h r‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (pow_nonneg hr.le 3), mul_comm,
        ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
    rw [heq]; exact hIoi.hasFiniteIntegral
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ?_
  simpa using hIoi_lint

lemma integrable_euclid_norm_pow_mul_sq_add_zpow_of_nonneg {η : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) {Λ : ℝ} (hΛ : 0 < Λ) (Msq : ℝ) (p k : ℕ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ p * (‖x‖ ^ 2 + Msq) ^ k * η (‖x‖ / Λ)) := by
  refine integrable_euclid_radial_of_Ioi
    (((continuous_pow p).mul (((continuous_pow 2).add continuous_const).pow k)).mul
      (isHalfLineSchwartz_div hη hΛ).continuous) ?_
  simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using
    integrableOn_Ioi_pow_mul_sq_add_zpow_of_nonneg hη hΛ Msq (3 + p) k

lemma integrable_euclid_norm_pow_mul_sq_add_zpow {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (p : ℕ) (m : ℤ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ p * (‖x‖ ^ 2 + Msq) ^ m * η (‖x‖ / Λ)) := by
  refine integrable_euclid_radial_of_Ioi
    (((continuous_pow p).mul (continuous_sq_add_zpow hM m)).mul
      (isHalfLineSchwartz_div hη hΛ).continuous) ?_
  simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using
    integrableOn_Ioi_pow_mul_sq_add_zpow hη hΛ hM (3 + p) m

lemma integrable_scalarILI_integrand {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (α : ℤ) :
    Integrable
      (fun k : EuclideanSpace ℝ (Fin 4) ↦ (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ)) := by
  simpa using integrable_euclid_norm_pow_mul_sq_add_zpow hη hΛ hM 0 (-(2 + α))

/-- Linearity of `scalarILI` under scaling the regulator by a constant. -/
theorem scalarILI_const_mul (α : ℤ) (c : ℝ) (η : ℝ → ℝ) (Λ Msq : ℝ) :
    scalarILI α (fun x ↦ c * η x) Λ Msq = c * scalarILI α η Λ Msq := by
  simp only [scalarILI_apply]
  rw [show (fun k : EuclideanSpace ℝ (Fin 4) ↦
      (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * (c * η (‖k‖ / Λ))) =
      fun k ↦ c * ((‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ)) from funext fun _ ↦ by ring,
    integral_const_mul]; ring

/-- Negation linearity of `scalarILI` in the regulator. -/
theorem scalarILI_neg (α : ℤ) (η : ℝ → ℝ) (Λ Msq : ℝ) :
    scalarILI α (-η) Λ Msq = -scalarILI α η Λ Msq := by
  simpa using scalarILI_const_mul α (-1) η Λ Msq

/-- Additivity of `scalarILI` in the regulator. -/
theorem scalarILI_add (α : ℤ) {η₁ η₂ : ℝ → ℝ}
    (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    scalarILI α (η₁ + η₂) Λ Msq = scalarILI α η₁ Λ Msq + scalarILI α η₂ Λ Msq := by
  simp only [scalarILI_apply, Pi.add_apply, mul_add]
  rw [integral_add (integrable_scalarILI_integrand h₁ hΛ hM α)
    (integrable_scalarILI_integrand h₂ hΛ hM α)]; ring

/-- Subtractivity of `scalarILI` in the regulator. -/
theorem scalarILI_sub (α : ℤ) {η₁ η₂ : ℝ → ℝ}
    (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    scalarILI α (η₁ - η₂) Λ Msq = scalarILI α η₁ Λ Msq - scalarILI α η₂ Λ Msq := by
  simp only [scalarILI_apply, Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable_scalarILI_integrand h₁ hΛ hM α)
    (integrable_scalarILI_integrand h₂ hΛ hM α)]; ring

theorem wickTensorILI2_eq_ofReal (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    wickTensorILI2 α η Λ Msq μ ν =
      (((1 / 4 : ℝ) * minkowskiMetricInv μ ν * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          ‖k‖ ^ 2 * (‖k‖ ^ 2 + Msq) ^ (-(3 + α)) * η (‖k‖ / Λ) : ℝ) : ℂ) := by
  let F : ℝ → ℝ := fun r ↦ (r ^ 2 + Msq) ^ (-(3 + α)) * η (r / Λ)
  have hF_meas : Measurable F :=
    (continuous_sq_add_zpow hM (-(3 + α))).measurable.mul
      (isHalfLineSchwartz_div hη hΛ).continuous.measurable
  have hF_int : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 2 * F ‖k‖) := by
    simpa [F, mul_assoc] using integrable_euclid_norm_pow_mul_sq_add_zpow hη hΛ hM 2 (-(3 + α))
  have hfactor : (fun k : EuclideanSpace ℝ (Fin 4) ↦
      wickMomentum μ k * wickMomentum ν k * ((F ‖k‖ : ℝ) : ℂ)) =
      fun k ↦ (wickFactor μ * wickFactor ν) * ((k μ * k ν * F ‖k‖ : ℝ) : ℂ) := by
    funext k; simp only [wickMomentum_apply, Complex.ofReal_mul]; ring
  have hofReal :
      (∫ k : EuclideanSpace ℝ (Fin 4), ((k μ * k ν * F ‖k‖ : ℝ) : ℂ)) =
        ((∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * F ‖k‖ : ℝ) : ℂ) := integral_ofReal
  rw [wickTensorILI2_def]
  change ((2 * π) ^ (-4 : ℤ) : ℂ) *
      (∫ k : EuclideanSpace ℝ (Fin 4), wickMomentum μ k * wickMomentum ν k * ((F ‖k‖ : ℝ) : ℂ)) = _
  rw [hfactor, integral_const_mul, hofReal,
    integral_euclid_mul_mul_radial hF_meas hF_int μ ν]
  have hwick := wickFactor_mul_euclidMetricInv μ ν
  calc ((2 * π) ^ (-4 : ℤ) : ℂ) * ((wickFactor μ * wickFactor ν) *
        (((1 / 4 : ℝ) * euclidMetricInv μ ν *
          ∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 2 * F ‖k‖ : ℝ) : ℂ))
      = (1 / 4 : ℂ) * (wickFactor μ * wickFactor ν * (euclidMetricInv μ ν : ℂ)) *
          ((2 * π) ^ (-4 : ℤ) : ℂ) *
          ((∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 2 * F ‖k‖ : ℝ) : ℂ) := by push_cast; ring
    _ = _ := by rw [hwick]; simp only [F, mul_assoc]; push_cast; ring

/-- Rotational reduction `\eqref{JLIs2}` for the rank-2 tensor ILI:
$J_{-2\alpha}^{\mu\nu}[\eta](M^2) = \frac{1}{4} g^{\mu\nu} \int \frac{d^4 k}{(2\pi)^4}
\frac{k^2}{(k^2 + M^2)^{3 + \alpha}} \eta(|k|/\Lambda)$. -/
theorem tensorILI2_eq_radial_4d (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    tensorILI2 α η Λ Msq μ ν =
      (1 / 4 : ℝ) * minkowskiMetricInv μ ν * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          ‖k‖ ^ 2 * (‖k‖ ^ 2 + Msq) ^ (-(3 + α)) * η (‖k‖ / Λ) := by
  rw [tensorILI2_apply, wickTensorILI2_eq_ofReal α hη hΛ hM μ ν, Complex.ofReal_re]

theorem wickTensorILI4_eq_ofReal (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν ρ σ : Fin 4) :
    wickTensorILI4 α η Λ Msq μ ν ρ σ =
      (((1 / 24 : ℝ) * symTensor4 μ ν ρ σ * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          ‖k‖ ^ 4 * (‖k‖ ^ 2 + Msq) ^ (-(4 + α)) * η (‖k‖ / Λ) : ℝ) : ℂ) := by
  let F : ℝ → ℝ := fun r ↦ (r ^ 2 + Msq) ^ (-(4 + α)) * η (r / Λ)
  have hF_meas : Measurable F :=
    (continuous_sq_add_zpow hM (-(4 + α))).measurable.mul
      (isHalfLineSchwartz_div hη hΛ).continuous.measurable
  have hF_int : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ ‖k‖ ^ 4 * F ‖k‖) := by
    simpa [F, mul_assoc] using integrable_euclid_norm_pow_mul_sq_add_zpow hη hΛ hM 4 (-(4 + α))
  have hfactor : (fun k : EuclideanSpace ℝ (Fin 4) ↦
      wickMomentum μ k * wickMomentum ν k * wickMomentum ρ k * wickMomentum σ k *
        ((F ‖k‖ : ℝ) : ℂ)) =
      fun k ↦ (wickFactor μ * wickFactor ν * wickFactor ρ * wickFactor σ) *
        ((k μ * k ν * k ρ * k σ * F ‖k‖ : ℝ) : ℂ) := by
    funext k; simp only [wickMomentum_apply, Complex.ofReal_mul]; ring
  have hofReal :
      (∫ k : EuclideanSpace ℝ (Fin 4), ((k μ * k ν * k ρ * k σ * F ‖k‖ : ℝ) : ℂ)) =
        ((∫ k : EuclideanSpace ℝ (Fin 4), k μ * k ν * k ρ * k σ * F ‖k‖ : ℝ) : ℂ) :=
    integral_ofReal
  rw [wickTensorILI4_def]
  change ((2 * π) ^ (-4 : ℤ) : ℂ) *
      (∫ k : EuclideanSpace ℝ (Fin 4), wickMomentum μ k * wickMomentum ν k *
        wickMomentum ρ k * wickMomentum σ k * ((F ‖k‖ : ℝ) : ℂ)) = _
  rw [hfactor, integral_const_mul, hofReal,
    integral_euclid_mul4_radial hF_meas hF_int μ ν ρ σ]
  have hwick := wickFactor4_mul_euclidSymTensor4 μ ν ρ σ
  calc ((2 * π) ^ (-4 : ℤ) : ℂ) * ((wickFactor μ * wickFactor ν * wickFactor ρ * wickFactor σ) *
        (((1 / 24 : ℝ) * euclidSymTensor4 μ ν ρ σ *
          ∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 4 * F ‖k‖ : ℝ) : ℂ))
      = (1 / 24 : ℂ) * (wickFactor μ * wickFactor ν * wickFactor ρ * wickFactor σ *
          (euclidSymTensor4 μ ν ρ σ : ℂ)) * ((2 * π) ^ (-4 : ℤ) : ℂ) *
          ((∫ k : EuclideanSpace ℝ (Fin 4), ‖k‖ ^ 4 * F ‖k‖ : ℝ) : ℂ) := by push_cast; ring
    _ = _ := by rw [hwick]; simp only [F, mul_assoc]; push_cast; ring

/-- Rotational reduction `\eqref{JLIs3}` for the rank-4 tensor ILI:
$J_{-2\alpha}^{\mu\nu\rho\sigma}[\eta](M^2) = \frac{1}{4!} S^{\mu\nu\rho\sigma}
\int \frac{d^4 k}{(2\pi)^4} \frac{k^4}{(k^2 + M^2)^{4 + \alpha}} \eta(|k|/\Lambda)$. -/
theorem tensorILI4_eq_radial_4d (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν ρ σ : Fin 4) :
    tensorILI4 α η Λ Msq μ ν ρ σ =
      (1 / 24 : ℝ) * symTensor4 μ ν ρ σ * (2 * π) ^ (-4 : ℤ) *
        ∫ k : EuclideanSpace ℝ (Fin 4),
          ‖k‖ ^ 4 * (‖k‖ ^ 2 + Msq) ^ (-(4 + α)) * η (‖k‖ / Λ) := by
  rw [tensorILI4_apply, wickTensorILI4_eq_ofReal α hη hΛ hM μ ν ρ σ, Complex.ofReal_re]

/-- Partial-fraction decomposition `\eqref{decomp1}`:
$J_{-2\alpha}^{\mu\nu}[\eta](M^2) = \frac{1}{4} g^{\mu\nu}
\left[J_{-2\alpha}[\eta](M^2) - M^2 J_{-2(\alpha+1)}[\eta](M^2)\right]$. -/
theorem tensorILI2_eq_scalarILI (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    tensorILI2 α η Λ Msq μ ν =
      (1 / 4 : ℝ) * minkowskiMetricInv μ ν *
        (scalarILI α η Λ Msq - Msq * scalarILI (α + 1) η Λ Msq) := by
  rw [tensorILI2_eq_radial_4d α hη hΛ hM μ ν]
  have heq : (fun k : EuclideanSpace ℝ (Fin 4) ↦
      ‖k‖ ^ 2 * (‖k‖ ^ 2 + Msq) ^ (-(3 + α)) * η (‖k‖ / Λ)) =
      fun k ↦ (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ) -
        Msq * ((‖k‖ ^ 2 + Msq) ^ (-(2 + (α + 1))) * η (‖k‖ / Λ)) := by
    funext k; have hpos : ‖k‖ ^ 2 + Msq ≠ 0 := by positivity
    rw [show (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) = (‖k‖ ^ 2 + Msq) * (‖k‖ ^ 2 + Msq) ^ (-(3 + α)) by
        rw [show -(2 + α) = 1 + -(3 + α) by omega, zpow_add₀ hpos, zpow_one],
      show (‖k‖ ^ 2 + Msq) ^ (-(2 + (α + 1))) = (‖k‖ ^ 2 + Msq) ^ (-(3 + α)) by congr 1; omega]
    ring
  rw [heq, integral_sub (integrable_scalarILI_integrand hη hΛ hM α)
    ((integrable_scalarILI_integrand hη hΛ hM (α + 1)).const_mul Msq), integral_const_mul]
  simp only [scalarILI_apply]; ring

/-- Partial-fraction decomposition `\eqref{decomp2}`:
$J_{-2\alpha}^{\mu\nu\rho\sigma}[\eta](M^2) = \frac{1}{4!} S^{\mu\nu\rho\sigma}
\left[J_{-2\alpha}[\eta](M^2) - 2 M^2 J_{-2(\alpha+1)}[\eta](M^2) +
M^4 J_{-2(\alpha+2)}[\eta](M^2)\right]$. -/
theorem tensorILI4_eq_scalarILI (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν ρ σ : Fin 4) :
    tensorILI4 α η Λ Msq μ ν ρ σ =
      (1 / 24 : ℝ) * symTensor4 μ ν ρ σ *
        (scalarILI α η Λ Msq - 2 * Msq * scalarILI (α + 1) η Λ Msq +
          Msq ^ 2 * scalarILI (α + 2) η Λ Msq) := by
  rw [tensorILI4_eq_radial_4d α hη hΛ hM μ ν ρ σ]
  let f0 : EuclideanSpace ℝ (Fin 4) → ℝ := fun k ↦ (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) * η (‖k‖ / Λ)
  let f1 : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun k ↦ 2 * Msq * ((‖k‖ ^ 2 + Msq) ^ (-(2 + (α + 1))) * η (‖k‖ / Λ))
  let f2 : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun k ↦ Msq ^ 2 * ((‖k‖ ^ 2 + Msq) ^ (-(2 + (α + 2))) * η (‖k‖ / Λ))
  have heq : (fun k : EuclideanSpace ℝ (Fin 4) ↦
      ‖k‖ ^ 4 * (‖k‖ ^ 2 + Msq) ^ (-(4 + α)) * η (‖k‖ / Λ)) =
      fun k ↦ (f0 k - f1 k) + f2 k := by
    funext k; dsimp only [f0, f1, f2]; have hpos : ‖k‖ ^ 2 + Msq ≠ 0 := by positivity
    rw [show (‖k‖ ^ 2 + Msq) ^ (-(2 + α)) = (‖k‖ ^ 2 + Msq) ^ 2 * (‖k‖ ^ 2 + Msq) ^ (-(4 + α)) by
        rw [show -(2 + α) = (2 : ℤ) + -(4 + α) by omega, zpow_add₀ hpos, zpow_two, ← sq],
      show (‖k‖ ^ 2 + Msq) ^ (-(2 + (α + 1))) = (‖k‖ ^ 2 + Msq) * (‖k‖ ^ 2 + Msq) ^ (-(4 + α)) by
        rw [show -(2 + (α + 1)) = 1 + -(4 + α) by omega, zpow_add₀ hpos, zpow_one],
      show (‖k‖ ^ 2 + Msq) ^ (-(2 + (α + 2))) = (‖k‖ ^ 2 + Msq) ^ (-(4 + α)) by congr 1; omega]
    ring
  have hi0 := integrable_scalarILI_integrand hη hΛ hM α
  have hi1 := (integrable_scalarILI_integrand hη hΛ hM (α + 1)).const_mul (2 * Msq)
  have hi2 := (integrable_scalarILI_integrand hη hΛ hM (α + 2)).const_mul (Msq ^ 2)
  have hi01 : Integrable (fun k ↦ f0 k - f1 k) := hi0.sub hi1
  rw [heq, integral_add hi01 hi2, integral_sub hi0 hi1]
  simp only [integral_const_mul, scalarILI_apply]; ring

end IntegrabilityAndReductions

/-! ### 4. 4D Spherical Reduction and Large-Cutoff Asymptotic Expansions -/

section SphericalAndAsymptotics

theorem volume_ball_fin4 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal = π ^ 2 / 2 := by
  rw [EuclideanSpace.volume_ball]
  have hgamma : Real.Gamma ((Fintype.card (Fin 4) : ℝ) / 2 + 1) = 2 := by
    rw [show (Fintype.card (Fin 4) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; norm_num
  have hsqrt4 : √π ^ Fintype.card (Fin 4) = π ^ 2 := by
    calc √π ^ Fintype.card (Fin 4) = (√π ^ 2) ^ 2 := by rw [Fintype.card_fin]; ring
      _ = π ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hgamma, hsqrt4]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π ^ 2 / 2)]

private lemma radial_scalar_reduction {h : ℝ → ℝ} (hmeas : Measurable h)
    (hint : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ h ‖k‖)) :
    (2 * π) ^ (-4 : ℤ) * ∫ k : EuclideanSpace ℝ (Fin 4), h ‖k‖ =
      (1 / (8 * π ^ 2)) * ∫ r in Ioi (0 : ℝ), r ^ 3 * h r := by
  have hcomp := MeasureTheory.integral_comp_norm (V := EuclideanSpace ℝ (Fin 4)) hmeas hint
  rw [finrank_euclideanSpace_fin, volume_ball_fin4] at hcomp
  norm_num at hcomp
  have hpi : (2 * π) ^ (-4 : ℤ) * (4 * (π ^ 2 / 2)) = 1 / (8 * π ^ 2) := by
    have hpi0 : π ≠ 0 := Real.pi_ne_zero
    rw [zpow_neg]; field_simp; ring
  rw [hcomp, ← mul_assoc, hpi]

/-- 4D spherical integral reduction (Eq. 75):
$J_{-2\alpha}[\eta](M^2) = \frac{1}{8\pi^2} \int_0^\infty
\frac{r^3}{(r^2 + M^2)^{2 + \alpha}} \eta\left(\frac{r}{\Lambda}\right)\,dr$. -/
theorem scalarILI_eq_radial (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    scalarILI α η Λ Msq =
      (1 / (8 * π ^ 2)) *
        ∫ r in Ioi (0 : ℝ), r ^ 3 * (r ^ 2 + Msq) ^ (-(2 + α)) * η (r / Λ) := by
  let h : ℝ → ℝ := fun r ↦ (r ^ 2 + Msq) ^ (-(2 + α)) * η (r / Λ)
  have hmeas : Measurable h :=
    (continuous_sq_add_zpow hM (-(2 + α))).measurable.mul
      (isHalfLineSchwartz_div hη hΛ).continuous.measurable
  rw [scalarILI_apply]
  change (2 * π) ^ (-4 : ℤ) * ∫ k : EuclideanSpace ℝ (Fin 4), h ‖k‖ = _
  rw [radial_scalar_reduction hmeas (integrable_scalarILI_integrand hη hΛ hM α)]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [h]; ring

theorem scalarILI_eq_radial_of_le_neg_two (s : ℕ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ : ℝ} (hΛ : 0 < Λ) (Msq : ℝ) :
    scalarILI (-(s + 2 : ℤ)) η Λ Msq =
      (1 / (8 * π ^ 2)) *
        ∫ r in Ioi (0 : ℝ), r ^ 3 * (r ^ 2 + Msq) ^ s * η (r / Λ) := by
  let h : ℝ → ℝ := fun r ↦ (r ^ 2 + Msq) ^ s * η (r / Λ)
  have hmeas : Measurable h :=
    (((continuous_pow 2).add continuous_const).pow s).measurable.mul
      (isHalfLineSchwartz_div hη hΛ).continuous.measurable
  have hpow : (-(2 + -(s + 2 : ℤ)) : ℤ) = (s : ℤ) := by omega
  have hint : Integrable (fun k : EuclideanSpace ℝ (Fin 4) ↦ h ‖k‖) := by
    simpa [h] using integrable_euclid_norm_pow_mul_sq_add_zpow_of_nonneg hη hΛ Msq 0 s
  rw [scalarILI_apply]
  have heq : (fun k : EuclideanSpace ℝ (Fin 4) ↦
      (‖k‖ ^ 2 + Msq) ^ (-(2 + -(s + 2 : ℤ))) * η (‖k‖ / Λ)) = fun k ↦ h ‖k‖ := by
    funext k; simp [h, zpow_natCast]
  rw [heq, radial_scalar_reduction hmeas hint]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [h]; ring

private lemma tendsto_integral_Ioi_mul_regulator {g : ℝ → ℝ} {η : ℝ → ℝ}
    (hη : IsRegulator η) (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hg_int : IntegrableOn g (Ioi (0 : ℝ))) :
    Tendsto (fun Λ : ℝ ↦ ∫ r in Ioi (0 : ℝ), g r * η (r / Λ)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := by
  rcases hη.isHalfLineSchwartz.decay_val 0 with ⟨C, hC_pos, hbd⟩
  have hmeas : ∀ᶠ Λ in atTop,
      AEStronglyMeasurable (fun r : ℝ ↦ g r * η (r / Λ)) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ _
    exact (hg_cont.mul (hη.isHalfLineSchwartz.continuous.comp
      (continuous_id.div_const Λ)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ Λ in atTop, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖g r * η (r / Λ)‖ ≤ C * ‖g r‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have hη_bd : |η (r / Λ)| ≤ C := by simpa using hbd (r / Λ) (div_nonneg hr0.le hΛ.le)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |g r| * |η (r / Λ)| ≤ |g r| * C := mul_le_mul_of_nonneg_left hη_bd (abs_nonneg _)
      _ = C * |g r| := by ring
  have hpt : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun Λ : ℝ ↦ g r * η (r / Λ)) atTop (𝓝 (g r)) := by
    filter_upwards with r
    have hη0 := (hη.isHalfLineSchwartz.continuous.tendsto 0).comp
      ((tendsto_const_nhds (x := r)).div_atTop tendsto_id)
    rw [hη.eval_zero] at hη0
    simpa using hη0.const_mul (g r)
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
    hmeas hbound (hg_int.norm.const_mul C) hpt

private lemma integrableOn_Ioi_rpow_denom {α : ℝ} (hα : 0 < α) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) :=
    (continuous_pow 3).mul (((continuous_pow 2).add continuous_const).rpow_const
      fun r ↦ Or.inl (ne_of_gt (by positivity : 0 < r ^ 2 + M ^ 2)))
  have hIoc : IntegrableOn (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) (Ioc 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - 2 * α < -1) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : (1 : ℝ) < r := hr
    have hr0 : 0 < r := by linarith
    have hle : (r ^ 2 + M ^ 2) ^ (-(2 + α)) ≤ (r ^ 2) ^ (-(2 + α)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) (by linarith [sq_pos_of_pos hM]) (by linarith)
    have hrpow : r ^ 3 * (r ^ 2) ^ (-(2 + α)) = r ^ (-1 - 2 * α) := by
      rw [show r ^ 3 = r ^ (3 : ℝ) from (Real.rpow_natCast r 3).symm,
        show (r ^ 2) ^ (-(2 + α)) = r ^ (2 * -(2 + α)) by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; norm_num,
        ← Real.rpow_add hr0]
      congr 1; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le 3)
      (Real.rpow_nonneg (by positivity) _))]
    calc r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α)) ≤ r ^ 3 * (r ^ 2) ^ (-(2 + α)) := by gcongr
      _ = r ^ (-1 - 2 * α) := hrpow
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integral_Ioi_rpow_denom {α : ℝ} (hα : 0 < α) {M : ℝ} (hM : 0 < M) :
    (∫ r in Ioi (0 : ℝ), r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) =
      1 / (2 * α * (1 + α) * M ^ (2 * α)) := by
  let G : ℝ → ℝ := fun r ↦
    -(1 / (2 * α)) * (r ^ 2 + M ^ 2) ^ (-α) +
      (M ^ 2 / (2 * (α + 1))) * (r ^ 2 + M ^ 2) ^ (-(α + 1))
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt G (r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) r := fun r _ ↦ by
    have hpos : 0 < r ^ 2 + M ^ 2 := by positivity
    have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + M ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (M ^ 2))
    have hsum := ((hbase.rpow_const (p := -α) (Or.inl hpos.ne')).const_mul (-(1 / (2 * α)))).add
      ((hbase.rpow_const (p := -(α + 1)) (Or.inl hpos.ne')).const_mul (M ^ 2 / (2 * (α + 1))))
    convert hsum using 1
    rw [show (r ^ 2 + M ^ 2) ^ (-α - 1) = (r ^ 2 + M ^ 2) * (r ^ 2 + M ^ 2) ^ (-(2 + α)) by
        rw [show -α - 1 = 1 + -(2 + α) by ring, Real.rpow_add hpos, Real.rpow_one],
      show (r ^ 2 + M ^ 2) ^ (-(α + 1) - 1) = (r ^ 2 + M ^ 2) ^ (-(2 + α)) by congr 1; ring]
    field_simp [hα.ne', (by linarith : α + 1 ≠ 0)]; ring
  have hbase_top : Tendsto (fun r : ℝ ↦ r ^ 2 + M ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop hα).comp hbase_top).const_mul (-(1 / (2 * α)))
    have h2 := ((tendsto_rpow_neg_atTop (by linarith : 0 < α + 1)).comp hbase_top).const_mul
      (M ^ 2 / (2 * (α + 1)))
    simpa [G] using h1.add h2
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_Ioi_rpow_denom hα hM) hlim]
  have hM2 : (M ^ 2) ^ (-(α + 1)) = (M ^ 2)⁻¹ * (M ^ 2) ^ (-α) := by
    rw [show -(α + 1) = -1 + -α by ring, Real.rpow_add (sq_pos_of_pos hM), Real.rpow_neg_one]
  have hM2' : (M ^ 2) ^ (-α) = (M ^ (2 * α))⁻¹ := by
    rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le,
      show ((2 : ℕ) : ℝ) * -α = -(2 * α) by norm_num, Real.rpow_neg hM.le]
  dsimp [G]
  rw [zero_pow (by norm_num), zero_add, hM2, hM2']
  field_simp [hα.ne', (by linarith : 1 + α ≠ 0), hM.ne',
    (Real.rpow_pos_of_pos hM (2 * α)).ne']; ring

/-- Large-cutoff convergence `\eqref{ascon}` for real exponent `α > 0`. -/
theorem tendsto_radialILI_atTop_of_pos {α : ℝ} (hα : 0 < α) {η : ℝ → ℝ} (hη : IsRegulator η)
    {M : ℝ} (hM : 0 < M) :
    Tendsto
      (fun Λ ↦ (1 / (8 * π ^ 2)) *
        ∫ r in Ioi (0 : ℝ), r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α)) * η (r / Λ))
      atTop (𝓝 (1 / (16 * π ^ 2 * α * (1 + α) * M ^ (2 * α)))) := by
  have hg_cont : Continuous (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + α))) :=
    (continuous_pow 3).mul (((continuous_pow 2).add continuous_const).rpow_const
      fun r ↦ Or.inl (ne_of_gt (by positivity : 0 < r ^ 2 + M ^ 2)))
  have hlim := (tendsto_integral_Ioi_mul_regulator hη hg_cont.continuousOn
    (integrableOn_Ioi_rpow_denom hα hM)).const_mul (1 / (8 * π ^ 2))
  rw [integral_Ioi_rpow_denom hα hM] at hlim
  refine hlim.trans_eq ?_
  congr 1; rw [div_mul_div_comm, one_mul]; congr 1; ring

/-- Convergent asymptotic limit `\eqref{ascon}` for $\alpha \ge 1$:
$J_{-2\alpha}[\eta](M^2) \to
\frac{1}{16\pi^2 \alpha(1+\alpha) M^{2\alpha}}$ as $\Lambda \to \infty$. -/
theorem scalarILI_tendsto_of_pos {α : ℤ} (hα : 1 ≤ α) {η : ℝ → ℝ} (hη : IsRegulator η)
    {M : ℝ} (hM : M ≠ 0) :
    Tendsto (fun Λ ↦ scalarILI α η Λ (M ^ 2)) atTop
      (𝓝 (1 / (16 * π ^ 2 * (α : ℝ) * (1 + (α : ℝ)) * M ^ (2 * α)))) := by
  have hreal := tendsto_radialILI_atTop_of_pos
    (Int.cast_pos.mpr (by omega : (0 : ℤ) < α)) hη (abs_pos.mpr hM)
  have hpow : |M| ^ (2 * (α : ℝ)) = M ^ (2 * α) := by
    have hsq : |M| ^ (2 : ℤ) = M ^ (2 : ℤ) := by norm_cast; exact sq_abs M
    rw [show (2 : ℝ) * (α : ℝ) = ((2 * α : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, zpow_mul, hsq, ← zpow_mul]
  rw [hpow] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  rw [scalarILI_eq_radial α hη.isHalfLineSchwartz hΛ (sq_pos_of_ne_zero hM)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [sq_abs, show (-(2 + (α : ℝ)) : ℝ) = ((-(2 + α) : ℤ) : ℝ) by push_cast; ring,
    Real.rpow_intCast]

private lemma log_one_add_div_sq_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    0 ≤ Real.log (1 + c / x ^ 2) ∧
      Real.log (1 + c / x ^ 2) ≤ Real.log (1 + c) + c + 2 * |Real.log x| := by
  have hpos : 0 < 1 + c / x ^ 2 := by positivity
  refine ⟨Real.log_nonneg (by linarith [div_nonneg hc (sq_nonneg x)]), ?_⟩
  by_cases hx1 : x ≤ 1
  · have hle : 1 + c / x ^ 2 ≤ (1 + c) / x ^ 2 := by
      have : (x ^ 2 + c) / x ^ 2 ≤ (1 + c) / x ^ 2 := by gcongr; nlinarith
      rwa [add_div, div_self (sq_pos_of_pos hx).ne'] at this
    have hlog_le := Real.log_le_log hpos hle
    rw [Real.log_div (by positivity) (sq_pos_of_pos hx).ne', Real.log_pow,
      show Real.log x = -|Real.log x| by rw [abs_of_nonpos (Real.log_nonpos hx.le hx1)]; ring]
      at hlog_le
    push_cast at hlog_le; linarith
  · push Not at hx1
    have h1 : Real.log (1 + c / x ^ 2) ≤ c / x ^ 2 := by linarith [Real.log_le_sub_one_of_pos hpos]
    have h2 : c / x ^ 2 ≤ c := div_le_self hc (one_le_pow₀ hx1.le)
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + c), abs_nonneg (Real.log x)]

private lemma integrableOn_Ioi_r_div_sq_add {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    IntegrableOn (fun r : ℝ ↦ (r / (r ^ 2 + Msq)) * η (r / Λ)) (Ioi (0 : ℝ)) := by
  have hηs := isHalfLineSchwartz_div hη hΛ
  have hcont : Continuous (fun r : ℝ ↦ (r / (r ^ 2 + Msq)) * η (r / Λ)) :=
    (continuous_id.div ((continuous_pow 2).add continuous_const)
      fun r ↦ ne_of_gt (by positivity : 0 < r ^ 2 + Msq)).mul hηs.continuous
  refine ((hηs.integrableOn_pow_mul 1).norm.const_mul Msq⁻¹).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.le
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hr0,
    abs_of_nonneg (by positivity : 0 ≤ r ^ 2 + Msq)]
  have hdiv : r / (r ^ 2 + Msq) ≤ r * Msq⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hM (by linarith [sq_nonneg r] : Msq ≤ r ^ 2 + Msq))
      hr0
  calc r / (r ^ 2 + Msq) * |η (r / Λ)| ≤ r * Msq⁻¹ * |η (r / Λ)| := by gcongr
    _ = Msq⁻¹ * |r ^ 1 * η (r / Λ)| := by rw [pow_one, abs_mul, abs_of_nonneg hr0]; ring

private lemma radialLogIntegral_sub_tendsto_zero {η : ℝ → ℝ} (hη : IsRegulator η)
    {M : ℝ} (hM : M ≠ 0) :
    Tendsto
      (fun Λ ↦ (∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + M ^ 2)) * η (r / Λ)) -
        (Real.log (Λ / |M|) + gammaFinitePart η))
      atTop (𝓝 0) := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hMabs : 0 < |M| := abs_pos.mpr hM
  let F₀ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * (Real.log (r ^ 2 + M ^ 2) - Real.log (M ^ 2))
  have hF₀_bd : ∀ r : ℝ, 0 ≤ F₀ r ∧ F₀ r ≤ r ^ 2 / (2 * M ^ 2) := fun r ↦ by
    have hlog_eq : Real.log (r ^ 2 + M ^ 2) - Real.log (M ^ 2) =
        Real.log ((r ^ 2 + M ^ 2) / M ^ 2) := (Real.log_div (by positivity) hM2.ne').symm
    have hge1 : 1 ≤ (r ^ 2 + M ^ 2) / M ^ 2 := by rw [le_div_iff₀ hM2]; linarith [sq_nonneg r]
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < (r ^ 2 + M ^ 2) / M ^ 2)
    have hsub : (r ^ 2 + M ^ 2) / M ^ 2 - 1 = r ^ 2 / M ^ 2 := by field_simp [hM2.ne']; ring
    dsimp [F₀]; rw [hlog_eq]
    refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hge1), ?_⟩
    have hhalf :
        (1 / 2 : ℝ) * Real.log ((r ^ 2 + M ^ 2) / M ^ 2) ≤ (1 / 2 : ℝ) * (r ^ 2 / M ^ 2) := by
      gcongr; linarith
    linarith [hhalf, show (1 / 2 : ℝ) * (r ^ 2 / M ^ 2) = r ^ 2 / (2 * M ^ 2) by ring]
  have hF₀_deriv : ∀ r : ℝ, HasDerivAt F₀ (r / (r ^ 2 + M ^ 2)) r := fun r ↦ by
    convert (((((hasDerivAt_pow 2 r).add_const (M ^ 2)).log (by positivity)).sub_const
      (Real.log (M ^ 2))).const_mul (1 / 2 : ℝ)) using 1
    field_simp; ring
  have hibp : ∀ {Λ : ℝ}, 0 < Λ →
      (∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + M ^ 2)) * η (r / Λ)) =
        -(∫ x in Ioi (0 : ℝ), F₀ (Λ * x) * deriv η x) := fun {Λ} hΛ ↦ by
    have hηs := isHalfLineSchwartz_div hη.isHalfLineSchwartz hΛ
    have hint1 := integrableOn_Ioi_r_div_sq_add hη.isHalfLineSchwartz hΛ hM2
    have hηd : ∀ r : ℝ, HasDerivAt (fun t ↦ η (t / Λ)) (Λ⁻¹ * deriv η (r / Λ)) r := fun r ↦ by
      have hcomp := (hη.isHalfLineSchwartz.differentiable.differentiableAt.hasDerivAt).comp r
        ((hasDerivAt_id r).div_const Λ)
      simpa [Function.comp_def, div_eq_inv_mul, mul_comm] using hcomp
    have hint2 : IntegrableOn (fun r ↦ F₀ r * (Λ⁻¹ * deriv η (r / Λ))) (Ioi (0 : ℝ)) := by
      have hderiv_s : (fun r ↦ deriv (fun t ↦ η (t / Λ)) r) = fun r ↦ Λ⁻¹ * deriv η (r / Λ) :=
        funext fun r ↦ (hηd r).deriv
      have hint_d2 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (Λ⁻¹ * deriv η (r / Λ))) (Ioi (0 : ℝ)) := by
        simpa [hderiv_s, iteratedDeriv_one] using hηs.integrableOn_pow_mul_iteratedDeriv 2 1
      have hcont : Continuous (fun r ↦ F₀ r * (Λ⁻¹ * deriv η (r / Λ))) :=
        (continuous_const.mul ((Continuous.log ((continuous_pow 2).add continuous_const)
          fun r ↦ ne_of_gt (by positivity : 0 < r ^ 2 + M ^ 2)).sub continuous_const)).mul
          (continuous_const.mul ((hη.isHalfLineSchwartz.contDiff 2).continuous_deriv
            (by norm_num) |>.comp (continuous_id.div_const Λ)))
      refine (hint_d2.norm.const_mul (2 * M ^ 2)⁻¹).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hbd := hF₀_bd r; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbd.1]
      calc F₀ r * |Λ⁻¹ * deriv η (r / Λ)|
          ≤ (r ^ 2 / (2 * M ^ 2)) * |Λ⁻¹ * deriv η (r / Λ)| := by gcongr; exact hbd.2
        _ = (2 * M ^ 2)⁻¹ * |r ^ 2 * (Λ⁻¹ * deriv η (r / Λ))| := by
            simp only [abs_mul, abs_sq, abs_inv, abs_of_nonneg hΛ.le, div_eq_mul_inv]; ring
    have hg_top : Tendsto (fun r ↦ F₀ r * η (r / Λ)) atTop (𝓝 0) := by
      have h2' := (hηs.tendsto_pow_mul_iteratedDeriv_atTop 2 0).norm.const_mul (2 * M ^ 2)⁻¹
      simp only [iteratedDeriv_zero, Real.norm_eq_abs, abs_mul, abs_sq, norm_zero, mul_zero] at h2'
      refine squeeze_zero_norm' ?_ h2'
      filter_upwards with r
      have hbd := hF₀_bd r; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbd.1]
      calc F₀ r * |η (r / Λ)| ≤ (r ^ 2 / (2 * M ^ 2)) * |η (r / Λ)| := by gcongr; exact hbd.2
        _ = (2 * M ^ 2)⁻¹ * (r ^ 2 * |η (r / Λ)|) := by rw [div_eq_mul_inv]; ring
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun r _ ↦ (hF₀_deriv r).mul (hηd r)) (hint1.add hint2) hg_top
    rw [integral_add hint1 hint2, show (F₀ * fun t ↦ η (t / Λ)) 0 = 0 by simp [F₀], sub_zero]
      at hftc
    have heq_mul : (∫ x in Ioi (0 : ℝ), F₀ (Λ * x) * deriv η x) =
        Λ⁻¹ * ∫ r in Ioi (0 : ℝ), F₀ r * deriv η (r / Λ) := by
      have hsub := integral_comp_mul_left_Ioi (fun r ↦ F₀ r * deriv η (r / Λ)) 0 hΛ
      simp only [mul_zero, smul_eq_mul] at hsub
      simpa [mul_div_cancel_left₀ _ hΛ.ne'] using hsub
    have hpull : (∫ r in Ioi (0 : ℝ), F₀ r * (Λ⁻¹ * deriv η (r / Λ))) =
        Λ⁻¹ * ∫ r in Ioi (0 : ℝ), F₀ r * deriv η (r / Λ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    linarith [hftc, heq_mul, hpull]
  have hint_deriv : IntegrableOn (deriv η) (Ioi (0 : ℝ)) := by
    simpa using hη.isHalfLineSchwartz.integrableOn_pow_mul_iteratedDeriv 0 1
  have hint_log_deriv := hη.isHalfLineSchwartz.integrableOn_deriv_mul_log
  have hdom_bd : ∀ c : ℝ, IntegrableOn
      (fun x : ℝ ↦ |deriv η x| * (Real.log (1 + c) + c + 2 * |Real.log x|)) (Ioi (0 : ℝ)) :=
    fun c ↦ IntegrableOn.congr_fun ((hint_deriv.norm.const_mul (Real.log (1 + c) + c)).add
      (hint_log_deriv.norm.const_mul 2))
      (fun x _ ↦ by simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]; ring) measurableSet_Ioi
  have hcont_log : ∀ {Λ : ℝ}, 0 < Λ →
      ContinuousOn (fun x : ℝ ↦ deriv η x * Real.log (1 + M ^ 2 / (Λ * x) ^ 2)) (Ioi (0 : ℝ)) :=
    fun {Λ} hΛ ↦
      ((hη.isHalfLineSchwartz.contDiff 2).continuous_deriv (by norm_num)).continuousOn.mul
        (ContinuousOn.log (continuousOn_const.add (continuousOn_const.div
          ((continuous_const.mul continuous_id).pow 2).continuousOn
          fun x hx ↦ pow_ne_zero 2 (mul_pos hΛ (hx : 0 < x)).ne'))
          fun x hx ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (div_nonneg hM2.le (sq_nonneg _))))
  have herr_tendsto : Tendsto
      (fun Λ : ℝ ↦ ∫ x in Ioi (0 : ℝ), deriv η x * Real.log (1 + M ^ 2 / (Λ * x) ^ 2))
      atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (bound := fun x : ℝ ↦ |deriv η x| * (Real.log (1 + M ^ 2) + M ^ 2 + 2 * |Real.log x|))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun Λ hΛ ↦
        (hcont_log hΛ).aestronglyMeasurable measurableSet_Ioi) ?_ (hdom_bd (M ^ 2)) ?_
    · simpa using ht
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
      have hlog1 : Real.log (1 + M ^ 2 / (Λ * x) ^ 2) ≤ Real.log (1 + M ^ 2 / x ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hΛx : x ^ 2 ≤ (Λ * x) ^ 2 := by
          rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg x) (one_le_pow₀ hΛ)
        gcongr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg (by
        linarith [div_nonneg hM2.le (sq_nonneg (Λ * x))]))]
      exact mul_le_mul_of_nonneg_left (hlog1.trans (log_one_add_div_sq_le hM2.le hx).2)
        (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hsq : Tendsto (fun Λ : ℝ ↦ M ^ 2 / (Λ * x) ^ 2) atTop (𝓝 0) := by
        rw [show (fun Λ : ℝ ↦ M ^ 2 / (Λ * x) ^ 2) = fun Λ ↦ (M ^ 2 / x ^ 2) / Λ ^ 2 from
          funext fun Λ ↦ by rw [mul_pow, div_div, mul_comm (Λ ^ 2) (x ^ 2)]]
        exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hlog1 := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsq))
      simpa using hlog1.const_mul (deriv η x)
  have hmain_eq : ∀ᶠ Λ in atTop,
      (∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + M ^ 2)) * η (r / Λ)) -
        (Real.log (Λ / |M|) + gammaFinitePart η) =
      -(1 / 2 : ℝ) *
        ∫ x in Ioi (0 : ℝ), deriv η x * Real.log (1 + M ^ 2 / (Λ * x) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    rw [hibp hΛ]
    let g0 : ℝ → ℝ := fun x ↦ Real.log (Λ / |M|) * deriv η x
    let g1 : ℝ → ℝ := fun x ↦ deriv η x * Real.log x
    let g2 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (deriv η x * Real.log (1 + M ^ 2 / (Λ * x) ^ 2))
    have hF_expand : ∀ x ∈ Ioi (0 : ℝ), F₀ (Λ * x) * deriv η x = g0 x + g1 x + g2 x :=
      fun x hx ↦ by
        have hx0 : 0 < x := hx; have hΛx : 0 < Λ * x := mul_pos hΛ hx0
        have hfac : (Λ * x) ^ 2 + M ^ 2 = (Λ * x) ^ 2 * (1 + M ^ 2 / (Λ * x) ^ 2) := by
          field_simp [hΛx.ne']
        have hlog1 : Real.log ((Λ * x) ^ 2 + M ^ 2) =
            2 * Real.log Λ + 2 * Real.log x + Real.log (1 + M ^ 2 / (Λ * x) ^ 2) := by
          rw [hfac, Real.log_mul (sq_pos_of_pos hΛx).ne' (by positivity), Real.log_pow,
            Real.log_mul hΛ.ne' hx0.ne']; push_cast; ring
        have hlogM : Real.log (M ^ 2) = 2 * Real.log |M| := by
          rw [← sq_abs M, Real.log_pow]; push_cast; ring
        dsimp only [F₀, g0, g1, g2]; rw [hlog1, hlogM, Real.log_div hΛ.ne' hMabs.ne']; ring
    have hint_err : IntegrableOn g2 (Ioi (0 : ℝ)) := by
      refine ((hdom_bd ((M / Λ) ^ 2)).const_mul (1 / 2)).mono'
        ((continuousOn_const.mul (hcont_log hΛ)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hbd := log_one_add_div_sq_le (sq_nonneg (M / Λ)) hx
      dsimp only [g2]
      rw [show M ^ 2 / (Λ * x) ^ 2 = (M / Λ) ^ 2 / x ^ 2 by
        rw [div_pow, mul_pow, div_div, mul_comm (Λ ^ 2) (x ^ 2), ← div_div],
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_mul, abs_of_nonneg hbd.1]
      gcongr; exact hbd.2
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (f := η)
      (f' := deriv η) (m := 0) hη.isHalfLineSchwartz.continuous.continuousWithinAt
      (fun x _ ↦ hη.isHalfLineSchwartz.differentiable.differentiableAt.hasDerivAt)
      hint_deriv hη.isHalfLineSchwartz.tendsto_atTop
    have hint_f : ∫ x in Ioi (0 : ℝ), deriv η x = -1 := by linarith [hftc, hη.eval_zero]
    have hg0 : IntegrableOn g0 (Ioi (0 : ℝ)) := hint_deriv.const_mul _
    have hg01 : IntegrableOn (fun x ↦ g0 x + g1 x) (Ioi (0 : ℝ)) := hg0.add hint_log_deriv
    rw [setIntegral_congr_fun measurableSet_Ioi hF_expand,
      integral_add hg01 hint_err, integral_add hg0 hint_log_deriv, gammaFinitePart_def]
    simp only [g0, g2, integral_const_mul, hint_f]; ring
  have h0 := herr_tendsto.const_mul (-(1 / 2 : ℝ))
  rw [mul_zero] at h0
  exact h0.congr' (by filter_upwards [hmain_eq] with Λ hΛ; exact hΛ.symm)

private lemma integral_Ioi_pow_mul_div (z : ℕ) (η : ℝ → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    (∫ r in Ioi (0 : ℝ), r ^ z * η (r / Λ)) = Λ ^ (z + 1) * mellinMoment z η := by
  have heq : mellinMoment z (fun r ↦ η (Λ⁻¹ * r)) = ∫ r in Ioi (0 : ℝ), r ^ z * η (r / Λ) := by
    rw [mellinMoment_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [div_eq_inv_mul]
  have hpow : (Λ⁻¹) ^ (-(z + 1 : ℤ)) = Λ ^ (z + 1) := by
    rw [show -(z + 1 : ℤ) = -((z + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, inv_zpow, inv_inv, zpow_natCast]
  rw [← heq, mellinMoment_scale z η (inv_pos.mpr hΛ), hpow]

/-- Logarithmically divergent asymptotic expansion `\eqref{as0}` ($\alpha = 0$):
$J_0[\eta](M^2) - \frac{1}{8\pi^2}\left(\ln(\Lambda/|M|) + \gamma[\eta] - \frac{1}{2}\right) = o(1)$
as $\Lambda \to \infty$. -/
theorem scalarILI_zero_isLittleO {η : ℝ → ℝ} (hη : IsRegulator η) {M : ℝ} (hM : M ≠ 0) :
    (fun Λ ↦ scalarILI 0 η Λ (M ^ 2) -
      (1 / (8 * π ^ 2)) * (Real.log (Λ / |M|) + gammaFinitePart η - 1 / 2))
      =o[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hcont_sub : Continuous (fun r : ℝ ↦ M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div (((continuous_pow 2).add continuous_const).pow 2)
      fun r ↦ pow_ne_zero 2 (ne_of_gt (by positivity : 0 < r ^ 2 + M ^ 2))
  have hint_sub : IntegrableOn (fun r : ℝ ↦ M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) (Ioi (0 : ℝ)) := by
    have hIoc : IntegrableOn (fun r : ℝ ↦ M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) (Ioc (0 : ℝ) 1) :=
      hcont_sub.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoi : IntegrableOn (fun r : ℝ ↦ M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul
        (M ^ 2)).mono' hcont_sub.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : (1 : ℝ) < r := hr
      have hr0 : (0 : ℝ) < r := by linarith
      have hden : (r ^ 2) ^ 2 ≤ (r ^ 2 + M ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg r) (by linarith) 2
      have hrpow : M ^ 2 * r / (r ^ 2) ^ 2 = M ^ 2 * r ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = 1 - 4 by norm_num, Real.rpow_sub hr0, Real.rpow_one,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hM2.le hr0.le) (sq_nonneg _))]
      calc M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2 ≤ M ^ 2 * r / (r ^ 2) ^ 2 := by gcongr
        _ = M ^ 2 * r ^ (-3 : ℝ) := hrpow
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
  have hval_sub : (∫ r in Ioi (0 : ℝ), M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) = 1 / 2 := by
    let H : ℝ → ℝ := fun r ↦ -(M ^ 2 / 2) * (r ^ 2 + M ^ 2)⁻¹
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt H (M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) r := fun r _ ↦ by
      convert (((hasDerivAt_pow 2 r).add_const (M ^ 2)).inv (by positivity)).const_mul
        (-(M ^ 2 / 2)) using 1; field_simp; ring
    have hlim : Tendsto H atTop (𝓝 0) := by
      simpa [H] using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
        (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := M ^ 2)))).const_mul
        (-(M ^ 2 / 2))
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sub hlim]
    dsimp [H]; rw [zero_pow (by norm_num), zero_add]; field_simp [hM2.ne']; ring
  have hsub_tendsto : Tendsto
      (fun Λ : ℝ ↦ ∫ r in Ioi (0 : ℝ), (M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) * η (r / Λ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [hval_sub] using tendsto_integral_Ioi_mul_regulator hη hcont_sub.continuousOn hint_sub
  have hcomb := (radialLogIntegral_sub_tendsto_zero hη hM).sub
    (hsub_tendsto.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))))
  simp only [sub_self] at hcomb
  have hc := hcomb.const_mul (1 / (8 * π ^ 2)); rw [mul_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have hηs := isHalfLineSchwartz_div hη.isHalfLineSchwartz hΛ
  have hint1 := integrableOn_Ioi_r_div_sq_add hη.isHalfLineSchwartz hΛ hM2
  have hint2 : IntegrableOn (fun r : ℝ ↦ (M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) * η (r / Λ))
      (Ioi (0 : ℝ)) := by
    refine ((hηs.integrableOn_pow_mul 1).norm.const_mul (M ^ 2)⁻¹).mono'
      (hcont_sub.mul hηs.continuous).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have hsq : (M ^ 2) ^ 2 ≤ (r ^ 2 + M ^ 2) ^ 2 :=
      pow_le_pow_left₀ hM2.le (by linarith [sq_nonneg r]) 2
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (mul_nonneg hM2.le hr0.le), abs_of_nonneg (sq_nonneg _)]
    calc M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2 * |η (r / Λ)|
        ≤ M ^ 2 * r / (M ^ 2) ^ 2 * |η (r / Λ)| := by gcongr
      _ = (M ^ 2)⁻¹ * |r ^ 1 * η (r / Λ)| := by
          rw [pow_one, abs_mul, abs_of_nonneg hr0.le]; field_simp [hM2.ne']
  have hsplit_eq : (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + (0 : ℤ))) * η (r / Λ)) =
      fun r ↦ (r / (r ^ 2 + M ^ 2)) * η (r / Λ) -
        (M ^ 2 * r / (r ^ 2 + M ^ 2) ^ 2) * η (r / Λ) := by
    funext r; have hpos : r ^ 2 + M ^ 2 ≠ 0 := by positivity
    rw [show (-(2 + (0 : ℤ)) : ℤ) = -2 by norm_num, zpow_neg, zpow_two]; field_simp [hpos]; ring
  rw [scalarILI_eq_radial 0 hη.isHalfLineSchwartz hΛ hM2, hsplit_eq, integral_sub hint1 hint2]
  ring

/-- Quadratically divergent asymptotic expansion `\eqref{as2}` ($\alpha = -1$, $J_2$):
$J_2[\eta](M^2) - \frac{1}{8\pi^2}\left(\Lambda^2 C_1[\eta] -
M^2(\ln(\Lambda/|M|) + \gamma[\eta])\right) = o(1)$ as $\Lambda \to \infty$. -/
theorem scalarILI_neg_one_isLittleO {η : ℝ → ℝ} (hη : IsRegulator η) {M : ℝ} (hM : M ≠ 0) :
    (fun Λ ↦ scalarILI (-1) η Λ (M ^ 2) -
      (1 / (8 * π ^ 2)) *
        (Λ ^ 2 * mellinMoment 1 η - M ^ 2 * (Real.log (Λ / |M|) + gammaFinitePart η)))
      =o[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hlog := (radialLogIntegral_sub_tendsto_zero hη hM).const_mul (-(M ^ 2 / (8 * π ^ 2)))
  rw [mul_zero] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have hηs := isHalfLineSchwartz_div hη.isHalfLineSchwartz hΛ
  have hint1 : IntegrableOn (fun r : ℝ ↦ r * η (r / Λ)) (Ioi (0 : ℝ)) := by
    simpa [pow_one] using hηs.integrableOn_pow_mul 1
  have hint2 := (integrableOn_Ioi_r_div_sq_add hη.isHalfLineSchwartz hΛ hM2).const_mul (M ^ 2)
  have hsplit_eq : (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ (-(2 + (-1 : ℤ))) * η (r / Λ)) =
      fun r ↦ r * η (r / Λ) - M ^ 2 * ((r / (r ^ 2 + M ^ 2)) * η (r / Λ)) := by
    funext r; have hpos : r ^ 2 + M ^ 2 ≠ 0 := by positivity
    rw [show (-(2 + (-1 : ℤ)) : ℤ) = -1 by norm_num, zpow_neg_one]; field_simp [hpos]; ring
  have hmellin : (∫ r in Ioi (0 : ℝ), r * η (r / Λ)) = Λ ^ 2 * mellinMoment 1 η := by
    simpa [pow_one] using integral_Ioi_pow_mul_div 1 η hΛ
  rw [scalarILI_eq_radial (-1) hη.isHalfLineSchwartz hΛ hM2, hsplit_eq,
    integral_sub hint1 hint2, integral_const_mul, hmellin]
  ring

/-- Higher power-divergent asymptotic expansion `\eqref{asn}` for $\alpha = -(s + 2)$ (`s : ℕ`):
for $\Lambda > 0$, $J_{2s+4}[\eta](M^2)$ equals the finite Mellin polynomial
$\frac{1}{8\pi^2} \sum_{z=0}^s \binom{s}{z} C_{2z+3}[\eta] M^{2(s-z)} \Lambda^{2z+4}$. -/
theorem scalarILI_neg_add_two (s : ℕ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ : ℝ} (hΛ : 0 < Λ) (M : ℝ) :
    scalarILI (-(s + 2 : ℤ)) η Λ (M ^ 2) =
      (1 / (8 * π ^ 2)) *
        ∑ z ∈ Finset.range (s + 1),
          (s.choose z : ℝ) * mellinMoment (2 * z + 3) η *
            M ^ (2 * (s - z)) * Λ ^ (2 * z + 4) := by
  rw [scalarILI_eq_radial_of_le_neg_two s hη hΛ (M ^ 2)]
  congr 1
  have hηs := isHalfLineSchwartz_div hη hΛ
  have hexp : (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + M ^ 2) ^ s * η (r / Λ)) =
      fun r ↦ ∑ z ∈ Finset.range (s + 1),
        ((s.choose z : ℝ) * M ^ (2 * (s - z))) * (r ^ (2 * z + 3) * η (r / Λ)) := by
    funext r; rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← pow_mul, ← pow_mul, pow_add r (2 * z) 3]; ring
  rw [hexp, integral_finsetSum _ fun z _ ↦ (hηs.integrableOn_pow_mul (2 * z + 3)).const_mul _]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_const_mul, integral_Ioi_pow_mul_div (2 * z + 3) η hΛ]; ring

end SphericalAndAsymptotics

end Papers.arxiv_2401_10981
