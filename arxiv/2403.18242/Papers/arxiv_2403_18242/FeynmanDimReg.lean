module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic
public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2403_18242.Defs

import PaperLib.Analysis.IntegralEquation.IntegroDifferential.Convolution
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Perturbative Feynman Diagrams and Dimensional Regularization for the Modified Scalar Theory

Formalization of Euclidean tensor symmetrization, Schwinger-Beta dimensional regularization
master integrals, constant-background scaleless vanishing, the one-loop $2$-vertex and
$n$-vertex diagrams ($\mathcal{D}_2, \mathcal{I}_2, \mathcal{D}_n, \mathcal{I}_n$), and the
$m$-loop $2$-vertex hierarchy ($\mathcal{D}_{m,2}, L_{m,2}, \mathfrak{L}_{m,2}$) from
`arXiv:2403.18242v3`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.18242».integral_odd_mul_radial_eq_zero`,
  `Papers.«arxiv-2403.18242».integral_coord_mul_radial`,
  `Papers.«arxiv-2403.18242».integral_four_coord_mul_gaussian`,
  `Papers.«arxiv-2403.18242».doubleFactorial_symmetrization_ratio`:
  Euclidean $\mathbb{R}^D$ rotational tensor symmetrization and double-factorial ratios.
- `Papers.«arxiv-2403.18242».radial_euclidean_master_integral`,
  `Papers.«arxiv-2403.18242».dimRegMasterEuclidean`, `Papers.«arxiv-2403.18242».dimRegMaster`,
  `Papers.«arxiv-2403.18242».radial_euclidean_eq_dimRegMasterEuclidean`,
  `Papers.«arxiv-2403.18242».dimRegMaster_scaleless_zero`:
  convergent Euclidean radial Beta evaluation, dimensional-regularization master integral,
  and constant-background scaleless vanishing.
- `Papers.«arxiv-2403.18242».feynman_denom_two`,
  `Papers.«arxiv-2403.18242».I2_shifted_even_numerator`,
  `Papers.«arxiv-2403.18242».D2_symmetrization_factor`,
  `Papers.«arxiv-2403.18242».tendsto_mul_Gamma_neg_one_sub`,
  `Papers.«arxiv-2403.18242».tendsto_Gamma_neg_one_sub_sub_inv`,
  `Papers.«arxiv-2403.18242».I2_dimReg`,
  `Papers.«arxiv-2403.18242».I2_dimReg_trace_mu_rho_eq_zero`,
  `Papers.«arxiv-2403.18242».tendsto_mul_I2_dimReg`:
  one-loop $2$-vertex Feynman parameterization, Gamma Laurent expansion, $d$-dimensional
  trace-vanishing identity, and repaired $1/\epsilon$ pole.
- `Papers.«arxiv-2403.18242».feynman_simplex_propagator_prod`,
  `Papers.«arxiv-2403.18242».feynman_n_denom_shift`, `Papers.«arxiv-2403.18242».shiftVecCorr`,
  `Papers.«arxiv-2403.18242».dimRegMaster_finite_at_two`,
  `Papers.«arxiv-2403.18242».tendsto_mul_C2n`, `Papers.«arxiv-2403.18242».tendsto_mul_D2n`,
  `Papers.«arxiv-2403.18242».feynman_denom_Lm2`,
  `Papers.«arxiv-2403.18242».Lm2_shifted_even_numerator`,
  `Papers.«arxiv-2403.18242».Lm2_one_step_scaling`,
  `Papers.«arxiv-2403.18242».Lm2_iterated_pole`:
  one-loop $n$-vertex UV finiteness and poles, and $m$-loop $2$-vertex $(1/\epsilon)^m q^{2m}$
  divergence hierarchy.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Real Nat

namespace Papers.arxiv_2403_18242

/-! ### Euclidean $\mathbb{R}^D$ Rotational Tensor Symmetrization -/

private noncomputable def flipCoordEquiv {D : ℕ} (i : Fin D) :
    EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun x := WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
  invFun x := WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
  map_add' x y := by ext k; by_cases hk : k = i <;> simp [hk]; ring
  map_smul' c x := by ext k; by_cases hk : k = i <;> simp [hk]
  left_inv x := by ext k; by_cases hk : k = i <;> simp [hk]
  right_inv x := by ext k; by_cases hk : k = i <;> simp [hk]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]

/-- Any integrable odd function integrated against a radial weight on $\mathbb{R}^D$ vanishes. -/
theorem integral_odd_mul_radial_eq_zero {D : ℕ}
    (P : EuclideanSpace ℝ (Fin D) → ℝ) (f : ℝ → ℝ) (hodd : ∀ ℓ, P (-ℓ) = -P ℓ)
    (hInt : Integrable (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ P ℓ * f ‖ℓ‖)) :
    ∫ ℓ : EuclideanSpace ℝ (Fin D), P ℓ * f ‖ℓ‖ = 0 := by
  have hneg : ∫ ℓ : EuclideanSpace ℝ (Fin D), P (-ℓ) * f ‖-ℓ‖ =
      ∫ ℓ : EuclideanSpace ℝ (Fin D), P ℓ * f ‖ℓ‖ :=
    PaperLib.MeasureTheory.integral_comp_linearIsometryEquiv
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin D)))
      (fun ℓ ↦ P ℓ * f ‖ℓ‖)
  have hneg_int : Integrable (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ P (-ℓ) * f ‖-ℓ‖) :=
    hInt.neg.congr (Filter.Eventually.of_forall fun ℓ ↦ by
      dsimp only [Pi.neg_apply]; rw [hodd, norm_neg, neg_mul])
  have hsum : (∫ ℓ : EuclideanSpace ℝ (Fin D), P ℓ * f ‖ℓ‖) +
      (∫ ℓ : EuclideanSpace ℝ (Fin D), P (-ℓ) * f ‖-ℓ‖) = 0 := by
    rw [← integral_add hInt hneg_int]
    simp [hodd]
  linarith

/-- Second-moment Euclidean rotational symmetrization:
$\int \ell^\mu \ell^\nu f(\|\ell\|)\, \mathrm{d}^D\ell =
\frac{\delta^{\mu\nu}}{D} \int \|\ell\|^2 f(\|\ell\|)\, \mathrm{d}^D\ell$. -/
theorem integral_coord_mul_radial {D : ℕ} (hD : 0 < D) (f : ℝ → ℝ)
    (hInt : ∀ k : Fin D, Integrable (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ (ℓ k) ^ 2 * f ‖ℓ‖))
    (i j : Fin D) :
    ∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ i * ℓ j * f ‖ℓ‖ =
      (if i = j then (1 : ℝ) / D else 0) * ∫ ℓ : EuclideanSpace ℝ (Fin D), ‖ℓ‖ ^ 2 * f ‖ℓ‖ := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hconst : ∀ k : Fin D, ∫ ℓ : EuclideanSpace ℝ (Fin D), (ℓ k) ^ 2 * f ‖ℓ‖ =
        ∫ ℓ : EuclideanSpace ℝ (Fin D), (ℓ i) ^ 2 * f ‖ℓ‖ := fun k ↦ by
      rw [← PaperLib.MeasureTheory.integral_comp_linearIsometryEquiv
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k))
        (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ (ℓ i) ^ 2 * f ‖ℓ‖)]
      congr 1; ext ℓ
      simp only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    have hsum : ∫ ℓ : EuclideanSpace ℝ (Fin D), ‖ℓ‖ ^ 2 * f ‖ℓ‖ =
        (D : ℝ) * ∫ ℓ : EuclideanSpace ℝ (Fin D), (ℓ i) ^ 2 * f ‖ℓ‖ := by
      have hrew : (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ ‖ℓ‖ ^ 2 * f ‖ℓ‖) =
          fun ℓ ↦ ∑ k : Fin D, (ℓ k) ^ 2 * f ‖ℓ‖ := by
        ext ℓ; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hrew, integral_finsetSum _ (fun k _ ↦ hInt k)]
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    simp_rw [show ∀ ℓ : EuclideanSpace ℝ (Fin D), ℓ i * ℓ i * f ‖ℓ‖ = (ℓ i) ^ 2 * f ‖ℓ‖ from
      fun _ ↦ by ring]
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hD)]
  · simp only [hij, ↓reduceIte, zero_mul]
    have hflip := PaperLib.MeasureTheory.integral_comp_linearIsometryEquiv
      (flipCoordEquiv i) (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ ℓ i * ℓ j * f ‖ℓ‖)
    have hneg : ∫ ℓ : EuclideanSpace ℝ (Fin D),
        (flipCoordEquiv i ℓ) i * (flipCoordEquiv i ℓ) j * f ‖flipCoordEquiv i ℓ‖ =
        -(∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ i * ℓ j * f ‖ℓ‖) := by
      rw [← integral_neg]; congr 1; ext ℓ
      have hi : (flipCoordEquiv i ℓ) i = -ℓ i := by simp [flipCoordEquiv]
      have hj : (flipCoordEquiv i ℓ) j = ℓ j := by simp [flipCoordEquiv, Ne.symm hij]
      rw [hi, hj, LinearIsometryEquiv.norm_map]; ring
    linarith

private lemma gamma_add_one_half (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / 2 ^ n * √π := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    simp [Int.doubleFactorial_neg_one]
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih,
      show 2 * ((k + 1 : ℕ) : ℤ) - 1 = (2 * (k : ℤ) - 1) + 2 by push_cast; ring,
      Int.cast_doubleFactorial_add_two (R := ℝ) (by omega : (-1 : ℤ) ≤ 2 * (k : ℤ) - 1)]
    push_cast; rw [pow_succ]; ring

private lemma integrable_pow_two_mul_gaussian {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-a * x ^ 2)) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-a * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)] : (-1 : ℝ) < (2 * n : ℕ))).congr_fun
      (fun x _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-a * x ^ 2)) (Iic 0) := by
    have hc := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      (f := fun x ↦ x ^ (2 * n) * Real.exp (-a * x ^ 2))
    rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at hc
    exact ((hc.mpr hpos).congr_fun (fun x _ ↦ by simp)
      measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos

/-- One-dimensional even Gaussian moment:
$\int_{-\infty}^{\infty} x^{2n} e^{-a x^2}\, \mathrm{d}x =
\frac{(2n - 1)!!}{(2a)^n} \sqrt{\pi / a}$ for $a > 0$. -/
theorem integral_pow_two_mul_gaussian {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) * Real.exp (-a * x ^ 2) =
      (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / (2 * a) ^ n * √(π / a) := by
  have hev : ∀ x : ℝ, (-x) ^ (2 * n) * Real.exp (-a * (-x) ^ 2) =
      x ^ (2 * n) * Real.exp (-a * x ^ 2) := fun x ↦ by rw [pow_mul, neg_sq, ← pow_mul]
  have hsplit : ∫ x : ℝ, x ^ (2 * n) * Real.exp (-a * x ^ 2) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ (2 * n) * Real.exp (-a * x ^ 2) := by
    have h1 := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (integrable_pow_two_mul_gaussian ha n)
    rw [compl_Ioi] at h1
    have h2 : ∫ x in Iic (0 : ℝ), x ^ (2 * n) * Real.exp (-a * x ^ 2) =
        ∫ x in Ioi (0 : ℝ), x ^ (2 * n) * Real.exp (-a * x ^ 2) := by
      rw [setIntegral_congr_fun measurableSet_Iic fun x _ ↦ (hev x).symm,
        integral_comp_neg_Iic (0 : ℝ) (fun x ↦ x ^ (2 * n) * Real.exp (-a * x ^ 2)), neg_zero]
    linarith
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by
      rw [← Real.rpow_natCast x (2 * n), ← Real.rpow_two x]),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)] : (-1 : ℝ) < (2 * n : ℕ)) ha,
    show (((2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 by push_cast; ring,
    gamma_add_one_half n]
  have hpow : a ^ (-(((2 * n : ℕ) : ℝ) + 1) / 2) = (a ^ n)⁻¹ * (√a)⁻¹ := by
    rw [show -(((2 * n : ℕ) : ℝ) + 1) / 2 = -(n : ℝ) + -(1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add ha, Real.rpow_neg (le_of_lt ha), Real.rpow_neg (le_of_lt ha),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hpow, Real.sqrt_div (le_of_lt Real.pi_pos), mul_pow]
  field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.mpr ha)]

private lemma gaussian_prod_eq {D : ℕ} (a : ℝ) (ℓ : EuclideanSpace ℝ (Fin D)) :
    Real.exp (-a * ‖ℓ‖ ^ 2) = ∏ k : Fin D, Real.exp (-a * (ℓ k) ^ 2) := by
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs])

private lemma prod_ite_two {D : ℕ} {μ ν : Fin D} (h : μ ≠ ν) (f : Fin D → ℝ) :
    ∏ k : Fin D, (if k = μ ∨ k = ν then f k else 1) = f μ * f ν := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ ν⟩)]
  have hr : ∏ k ∈ (Finset.univ.erase μ).erase ν, (if k = μ ∨ k = ν then f k else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  simp [hr]

private lemma integrable_sq_sq_gaussian {D : ℕ} {a : ℝ} (ha : 0 < a) (μ ν : Fin D) :
    Integrable (fun ℓ : EuclideanSpace ℝ (Fin D) ↦
      (ℓ μ) ^ 2 * (ℓ ν) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin D)
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) := by
    simpa only [mul_zero, pow_zero, one_mul] using integrable_pow_two_mul_gaussian ha 0
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) := by
    simpa only [mul_one] using integrable_pow_two_mul_gaussian ha 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-a * x ^ 2)) :=
    integrable_pow_two_mul_gaussian ha 2
  by_cases h : μ = ν
  · subst h
    have hp : Integrable (fun v : Fin D → ℝ ↦
        ∏ k : Fin D, (if k = μ then v k ^ 4 else 1) * Real.exp (-a * v k ^ 2)) :=
      Integrable.fintype_prod (μ := fun _ : Fin D ↦ (volume : Measure ℝ))
        (f := fun k x ↦ (if k = μ then x ^ 4 else 1) * Real.exp (-a * x ^ 2)) fun k ↦ by
          by_cases hk : k = μ
          · simp only [hk, ↓reduceIte]; exact h2
          · simp only [hk, ↓reduceIte, one_mul]; exact h0
    refine ((hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm.measurableEmbedding).mpr hp).congr
      (Filter.Eventually.of_forall fun ℓ ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.toLp_symm_apply, gaussian_prod_eq,
      Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · have hp : Integrable (fun v : Fin D → ℝ ↦
        ∏ k : Fin D, (if k = μ ∨ k = ν then v k ^ 2 else 1) * Real.exp (-a * v k ^ 2)) :=
      Integrable.fintype_prod (μ := fun _ : Fin D ↦ (volume : Measure ℝ))
        (f := fun k x ↦ (if k = μ ∨ k = ν then x ^ 2 else 1) * Real.exp (-a * x ^ 2)) fun k ↦ by
          by_cases hk : k = μ ∨ k = ν
          · simp only [hk, ↓reduceIte]; exact h1
          · simp only [hk, ↓reduceIte, one_mul]; exact h0
    refine ((hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm.measurableEmbedding).mpr hp).congr
      (Filter.Eventually.of_forall fun ℓ ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.toLp_symm_apply, gaussian_prod_eq,
      Finset.prod_mul_distrib, prod_ite_two h]

private lemma integral_sq_sq_gaussian {D : ℕ} {a : ℝ} (ha : 0 < a) (μ ν : Fin D) :
    ∫ ℓ : EuclideanSpace ℝ (Fin D), (ℓ μ) ^ 2 * (ℓ ν) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2) =
      (if μ = ν then 3 else 1) / (4 * a ^ 2) * (√(π / a)) ^ D := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin D)
  have h0 : ∫ x : ℝ, Real.exp (-a * x ^ 2) = √(π / a) := by
    simpa [Int.doubleFactorial_neg_one] using integral_pow_two_mul_gaussian ha 0
  have h1 : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = 1 / (2 * a) * √(π / a) := by
    have hdf : Int.doubleFactorial (2 * (1 : ℤ) - 1) = 1 := Int.doubleFactorial_one
    simpa [hdf] using integral_pow_two_mul_gaussian ha 1
  have h2 : ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) = 3 / (2 * a) ^ 2 * √(π / a) := by
    have hdf : (Int.doubleFactorial 3 : ℝ) = 3 := by
      rw [show (3 : ℤ) = (3 : ℕ) by rfl, Int.doubleFactorial_natCast]
      norm_num [Nat.doubleFactorial]
    simpa [hdf] using integral_pow_two_mul_gaussian ha 2
  by_cases h : μ = ν
  · subst h; simp only [↓reduceIte]
    have hfun : (fun ℓ : EuclideanSpace ℝ (Fin D) ↦
        (ℓ μ) ^ 2 * (ℓ μ) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2)) =
        fun ℓ ↦ ∏ k : Fin D, (if k = μ then ((MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm ℓ) k ^ 4
          else 1) * Real.exp (-a * ((MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm ℓ) k ^ 2) := by
      ext ℓ; rw [gaussian_prod_eq, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, MeasurableEquiv.toLp_symm_apply]; ring
    rw [hfun, hmp.integral_comp' (g := fun v : Fin D → ℝ ↦
      ∏ k : Fin D, (if k = μ then v k ^ 4 else 1) * Real.exp (-a * v k ^ 2)),
      MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin D ↦ (volume : Measure ℝ))
        (f := fun k x ↦ (if k = μ then x ^ 4 else 1) * Real.exp (-a * x ^ 2)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
    have he : ∏ k ∈ Finset.univ.erase μ,
        ∫ x : ℝ, (if k = μ then x ^ 4 else 1) * Real.exp (-a * x ^ 2) = (√(π / a)) ^ (D - 1) := by
      rw [Finset.prod_congr rfl (fun k hk ↦ by simpa [(Finset.mem_erase.mp hk).1] using h0),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [show ∫ x : ℝ, (if μ = μ then x ^ 4 else 1) * Real.exp (-a * x ^ 2) =
        3 / (2 * a) ^ 2 * √(π / a) by simpa using h2, he,
      show 3 / (2 * a) ^ 2 * √(π / a) * √(π / a) ^ (D - 1) =
        3 / (4 * a ^ 2) * (√(π / a) ^ (D - 1) * √(π / a)) by ring,
      ← pow_succ, Nat.sub_add_cancel (Fin.pos μ)]
  · simp only [h, ↓reduceIte]
    have hfun : (fun ℓ : EuclideanSpace ℝ (Fin D) ↦
        (ℓ μ) ^ 2 * (ℓ ν) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2)) =
        fun ℓ ↦ ∏ k : Fin D, (if k = μ ∨ k = ν then ((MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm ℓ) k
          ^ 2 else 1) * Real.exp (-a * ((MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm ℓ) k ^ 2) := by
      ext ℓ; rw [gaussian_prod_eq, Finset.prod_mul_distrib, prod_ite_two h]
      simp only [MeasurableEquiv.toLp_symm_apply]
    rw [hfun, hmp.integral_comp' (g := fun v : Fin D → ℝ ↦
      ∏ k : Fin D, (if k = μ ∨ k = ν then v k ^ 2 else 1) * Real.exp (-a * v k ^ 2)),
      MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin D ↦ (volume : Measure ℝ))
        (f := fun k x ↦ (if k = μ ∨ k = ν then x ^ 2 else 1) * Real.exp (-a * x ^ 2)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
    have hν : ν ∈ Finset.univ.erase μ := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ ν⟩
    rw [← Finset.mul_prod_erase _ _ hν]
    have he : ∏ k ∈ (Finset.univ.erase μ).erase ν,
        ∫ x : ℝ, (if k = μ ∨ k = ν then x ^ 2 else 1) * Real.exp (-a * x ^ 2) =
        (√(π / a)) ^ (D - 2) := by
      rw [Finset.prod_congr rfl (fun k hk ↦ by
        simpa [(Finset.mem_erase.mp hk).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1] using h0),
        Finset.prod_const, Finset.card_erase_of_mem hν,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
    have hD2 : 2 ≤ D := by
      have hc := Finset.card_le_univ ({μ, ν} : Finset (Fin D))
      rw [Finset.card_pair h, Fintype.card_fin] at hc; exact hc
    rw [show ∫ x : ℝ, (if μ = μ ∨ μ = ν then x ^ 2 else 1) * Real.exp (-a * x ^ 2) =
        1 / (2 * a) * √(π / a) by simpa using h1,
      show ∫ x : ℝ, (if ν = μ ∨ ν = ν then x ^ 2 else 1) * Real.exp (-a * x ^ 2) =
        1 / (2 * a) * √(π / a) by simpa using h1, he,
      show 1 / (2 * a) * √(π / a) * (1 / (2 * a) * √(π / a) * √(π / a) ^ (D - 2)) =
        1 / (4 * a ^ 2) * (√(π / a) * (√(π / a) * √(π / a) ^ (D - 2))) by ring,
      ← pow_succ', ← pow_succ', show D - 2 + 1 + 1 = D by omega]

/-- Fourth-moment Euclidean rotational symmetrization with Gaussian weight $e^{-a\|\ell\|^2}$:
$\int \ell^\mu \ell^\nu \ell^\rho \ell^\tau e^{-a\|\ell\|^2}\, \mathrm{d}^D\ell =
\frac{\delta^{\mu\nu}\delta^{\rho\tau} + \delta^{\mu\rho}\delta^{\nu\tau} +
\delta^{\mu\tau}\delta^{\nu\rho}}{D(D + 2)} \int \|\ell\|^4 e^{-a\|\ell\|^2}\, \mathrm{d}^D\ell$. -/
theorem integral_four_coord_mul_gaussian {D : ℕ} (hD : 0 < D) {a : ℝ} (ha : 0 < a)
    (μ ν ρ τ : Fin D) :
    ∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ ρ * ℓ τ * Real.exp (-a * ‖ℓ‖ ^ 2) =
      (((if μ = ν ∧ ρ = τ then (1 : ℝ) else 0) + (if μ = ρ ∧ ν = τ then 1 else 0) +
        (if μ = τ ∧ ν = ρ then 1 else 0)) / ((D : ℝ) * (D + 2))) *
      ∫ ℓ : EuclideanSpace ℝ (Fin D), ‖ℓ‖ ^ 4 * Real.exp (-a * ‖ℓ‖ ^ 2) := by
  have hnorm4 : ∫ ℓ : EuclideanSpace ℝ (Fin D), ‖ℓ‖ ^ 4 * Real.exp (-a * ‖ℓ‖ ^ 2) =
      (D : ℝ) * (D + 2) / (4 * a ^ 2) * (√(π / a)) ^ D := by
    have hrew : (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ ‖ℓ‖ ^ 4 * Real.exp (-a * ‖ℓ‖ ^ 2)) =
        fun ℓ ↦ ∑ i : Fin D, ∑ j : Fin D, (ℓ i) ^ 2 * (ℓ j) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2) := by
      ext ℓ
      rw [show ‖ℓ‖ ^ 4 = (‖ℓ‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    rw [hrew, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
      integrable_sq_sq_gaussian ha i j))]
    have hinner : ∀ i : Fin D, ∫ ℓ : EuclideanSpace ℝ (Fin D),
        ∑ j : Fin D, (ℓ i) ^ 2 * (ℓ j) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2) =
        ((D : ℝ) + 2) / (4 * a ^ 2) * (√(π / a)) ^ D := fun i ↦ by
      rw [integral_finsetSum _ (fun j _ ↦ integrable_sq_sq_gaussian ha i j)]
      simp only [integral_sq_sq_gaussian ha]; rw [← Finset.sum_mul, ← Finset.sum_div]
      have hs : ∑ j : Fin D, (if i = j then (3 : ℝ) else 1) = (D : ℝ) + 2 := by
        have hpt : ∀ j : Fin D, (if i = j then (3 : ℝ) else 1) = 1 + (if j = i then 2 else 0) :=
          fun j ↦ by
            by_cases h : i = j
            · simp [h]; norm_num
            · simp [h, eq_comm]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hnorm4]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDne : (D : ℝ) * (D + 2) ≠ 0 := by positivity
  have hodd : ∀ k : Fin D,
      (if k = μ then (1 : ℕ) else 0) + (if k = ν then 1 else 0) +
      (if k = ρ then 1 else 0) + (if k = τ then 1 else 0) = 1 →
      ∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ ρ * ℓ τ * Real.exp (-a * ‖ℓ‖ ^ 2) = 0 := by
    intro k hk
    have hfl := PaperLib.MeasureTheory.integral_comp_linearIsometryEquiv (flipCoordEquiv k)
      (fun ℓ : EuclideanSpace ℝ (Fin D) ↦ ℓ μ * ℓ ν * ℓ ρ * ℓ τ * Real.exp (-a * ‖ℓ‖ ^ 2))
    have hneg : ∫ ℓ : EuclideanSpace ℝ (Fin D), (flipCoordEquiv k ℓ) μ * (flipCoordEquiv k ℓ) ν *
        (flipCoordEquiv k ℓ) ρ * (flipCoordEquiv k ℓ) τ * Real.exp (-a * ‖flipCoordEquiv k ℓ‖ ^ 2) =
        -(∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ ρ * ℓ τ * Real.exp (-a * ‖ℓ‖ ^ 2)) := by
      rw [← integral_neg]; congr 1; ext ℓ; rw [LinearIsometryEquiv.norm_map]
      have hc : ∀ m : Fin D, (flipCoordEquiv k ℓ) m = if m = k then -ℓ m else ℓ m :=
        fun _ ↦ by simp [flipCoordEquiv]
      rw [hc μ, hc ν, hc ρ, hc τ]
      by_cases h1 : μ = k <;> by_cases h2 : ν = k <;> by_cases h3 : ρ = k <;>
        by_cases h4 : τ = k <;> simp [h1, h2, h3, h4, eq_comm] at hk ⊢
    linarith
  by_cases h1 : μ = ν ∧ ρ = τ
  · rcases h1 with ⟨rfl, rfl⟩
    rw [show ∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ μ * ℓ ρ * ℓ ρ * Real.exp (-a * ‖ℓ‖ ^ 2) =
        (if μ = ρ then 3 else 1) / (4 * a ^ 2) * (√(π / a)) ^ D by
      simpa only [sq, mul_assoc] using integral_sq_sq_gaussian ha μ ρ]
    by_cases hmr : μ = ρ
    · subst hmr; simp only [and_self, ↓reduceIte]; field_simp [hDne]; ring
    · simp only [hmr, and_self, ↓reduceIte, add_zero]; field_simp [hDne]
  · by_cases h2 : μ = ρ ∧ ν = τ
    · rcases h2 with ⟨rfl, rfl⟩
      have hmn : μ ≠ ν := fun heq ↦ h1 ⟨heq, heq⟩
      rw [show ∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ μ * ℓ ν * Real.exp (-a * ‖ℓ‖ ^ 2) =
          1 / (4 * a ^ 2) * (√(π / a)) ^ D by
        simp_rw [show ∀ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ μ * ℓ ν *
            Real.exp (-a * ‖ℓ‖ ^ 2) = (ℓ μ) ^ 2 * (ℓ ν) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2) from
          fun _ ↦ by ring]
        rw [integral_sq_sq_gaussian ha]; simp only [hmn, ↓reduceIte]]
      simp only [hmn, hmn.symm, and_self, ↓reduceIte, zero_add, add_zero]; field_simp [hDne]
    · by_cases h3 : μ = τ ∧ ν = ρ
      · rcases h3 with ⟨rfl, rfl⟩
        have hmn : μ ≠ ν := fun heq ↦ h1 ⟨heq, heq.symm⟩
        rw [show ∫ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ ν * ℓ μ * Real.exp (-a * ‖ℓ‖ ^ 2) =
            1 / (4 * a ^ 2) * (√(π / a)) ^ D by
          simp_rw [show ∀ ℓ : EuclideanSpace ℝ (Fin D), ℓ μ * ℓ ν * ℓ ν * ℓ μ *
              Real.exp (-a * ‖ℓ‖ ^ 2) = (ℓ μ) ^ 2 * (ℓ ν) ^ 2 * Real.exp (-a * ‖ℓ‖ ^ 2) from
            fun _ ↦ by ring]
          rw [integral_sq_sq_gaussian ha]; simp only [hmn, ↓reduceIte]]
        simp only [hmn, hmn.symm, and_self, ↓reduceIte, zero_add]; field_simp [hDne]
      · simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_div, zero_mul]
        by_cases hμν : μ = ν
        · subst hμν; have hρτ : ρ ≠ τ := fun heq ↦ h1 ⟨rfl, heq⟩
          by_cases hμρ : μ = ρ
          · subst hμρ; exact hodd τ (by simp [hρτ.symm])
          · exact hodd ρ (by simp [Ne.symm hμρ, hρτ])
        · by_cases hμρ : μ = ρ
          · subst hμρ; have hντ : ν ≠ τ := fun heq ↦ h2 ⟨rfl, heq⟩
            by_cases hμτ : μ = τ
            · subst hμτ; exact hodd ν (by simp [Ne.symm hμν])
            · exact hodd τ (by simp [Ne.symm hμτ, hντ.symm])
          · by_cases hμτ : μ = τ
            · subst hμτ
              have hνρ : ν ≠ ρ := fun heq ↦ h3 ⟨rfl, heq⟩
              exact hodd ν (by simp [Ne.symm hμν, hνρ])
            · exact hodd μ (by simp [hμν, hμρ, hμτ])

/-- General even-$2n$ symmetrization prefactor identity:
$\frac{(D - 2)!!}{(D - 2 + 2n)!!} = \frac{\Gamma(D/2)}{2^n \Gamma(D/2 + n)}$ for $D \ge 1$. -/
theorem doubleFactorial_symmetrization_ratio (D n : ℕ) (hD : 0 < D) :
    (Int.doubleFactorial ((D : ℤ) - 2) : ℝ) /
      (Int.doubleFactorial ((D : ℤ) - 2 + 2 * (n : ℤ)) : ℝ) =
      Real.Gamma ((D : ℝ) / 2) / (2 ^ n * Real.Gamma ((D : ℝ) / 2 + n)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) / 2 := by positivity
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul]
    rw [div_self (Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)),
      div_self (ne_of_gt (Real.Gamma_pos_of_pos hDpos))]
  | succ k ih =>
    have hstep_df : (Int.doubleFactorial ((D : ℤ) - 2 + 2 * ((k + 1 : ℕ) : ℤ)) : ℝ) =
        2 * ((D : ℝ) / 2 + k) * (Int.doubleFactorial ((D : ℤ) - 2 + 2 * (k : ℤ)) : ℝ) := by
      rw [show (D : ℤ) - 2 + 2 * ((k + 1 : ℕ) : ℤ) = ((D : ℤ) - 2 + 2 * (k : ℤ)) + 2 by
          push_cast; ring, Int.cast_doubleFactorial_add_two (R := ℝ) (by omega)]
      push_cast; ring
    have hstep_G : Real.Gamma ((D : ℝ) / 2 + ((k + 1 : ℕ) : ℝ)) =
        ((D : ℝ) / 2 + k) * Real.Gamma ((D : ℝ) / 2 + k) := by
      rw [show (D : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) = ((D : ℝ) / 2 + k) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hne1 : (D : ℝ) / 2 + k ≠ 0 := by positivity
    have hne2 : (Int.doubleFactorial ((D : ℤ) - 2 + 2 * (k : ℤ)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
    have hGne : Real.Gamma ((D : ℝ) / 2 + k) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    rw [hstep_df, hstep_G, pow_succ,
      show (Int.doubleFactorial ((D : ℤ) - 2) : ℝ) /
          (2 * ((D : ℝ) / 2 + k) * (Int.doubleFactorial ((D : ℤ) - 2 + 2 * (k : ℤ)) : ℝ)) =
        (1 / (2 * ((D : ℝ) / 2 + k))) * ((Int.doubleFactorial ((D : ℤ) - 2) : ℝ) /
          (Int.doubleFactorial ((D : ℤ) - 2 + 2 * (k : ℤ)) : ℝ)) by field_simp [hne1, hne2], ih]
    field_simp [hne1, hGne]

/-! ### Dimensional Regularization Master Integral and Scaleless Vanishing -/

/-- Exact convergent Euclidean radial momentum integral in $D$ dimensions:
$\int_0^\infty r^{D - 1 + 2\beta} (r^2 + m^2)^{-\alpha}\, \mathrm{d}r =
\frac{\Gamma(\beta + D/2)\,\Gamma(\alpha - \beta - D/2)}{2\,\Gamma(\alpha)}
m^{D + 2\beta - 2\alpha}$. -/
theorem radial_euclidean_master_integral {D : ℕ} {α β m : ℝ}
    (hm : 0 < m) (h1 : 0 < β + (D : ℝ) / 2) (h2 : β + (D : ℝ) / 2 < α) :
    ∫ r in Ioi (0 : ℝ), r ^ ((D : ℝ) - 1 + 2 * β) * (r ^ 2 + m ^ 2) ^ (-α) =
      Real.Gamma (β + (D : ℝ) / 2) * Real.Gamma (α - β - (D : ℝ) / 2) / (2 * Real.Gamma α) *
        m ^ ((D : ℝ) + 2 * β - 2 * α) := by
  have hs : 0 < (D : ℝ) + 2 * β := by linarith
  have hsr : (D : ℝ) + 2 * β < 2 * α := by linarith
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r : ℝ ↦ r ^ ((D : ℝ) - 1 + 2 * β) * (r ^ 2 + m ^ 2) ^ (-α)) 0 hm
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hscaled :
      ∫ y in Ioi (0 : ℝ), (m * y) ^ ((D : ℝ) - 1 + 2 * β) * ((m * y) ^ 2 + m ^ 2) ^ (-α) =
        m ^ ((D : ℝ) + 2 * β - 1 - 2 * α) *
          ∫ y in Ioi (0 : ℝ), y ^ (((D : ℝ) + 2 * β) - 1) * (1 + y ^ 2) ^ (-(2 * α) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [Real.mul_rpow (le_of_lt hm) (le_of_lt hy),
      show (m * y) ^ 2 + m ^ 2 = m ^ 2 * (1 + y ^ 2) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast m 2,
      ← Real.rpow_mul (le_of_lt hm), show (D : ℝ) - 1 + 2 * β = (D : ℝ) + 2 * β - 1 by ring,
      show -(2 * α) / 2 = -α by ring]
    have hexp : m ^ ((D : ℝ) + 2 * β - 1) * m ^ ((2 : ℕ) * (-α)) =
        m ^ ((D : ℝ) + 2 * β - 1 - 2 * α) := by
      rw [← Real.rpow_add hm]; congr 1; push_cast; ring
    rw [← hexp]; ring
  have hbeta : ∀ {u v : ℝ}, 0 < u → 0 < v →
      ProbabilityTheory.beta u v = Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    intro u v hu hv
    rw [ProbabilityTheory.beta_eq_betaIntegralReal u v hu hv,
      Complex.betaIntegral_eq_Gamma_mul_div u v (by simpa) (by simpa),
      ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    norm_cast
  have hmain : ∫ r in Ioi (0 : ℝ), r ^ ((D : ℝ) - 1 + 2 * β) * (r ^ 2 + m ^ 2) ^ (-α) =
      m * ∫ y in Ioi (0 : ℝ), (m * y) ^ ((D : ℝ) - 1 + 2 * β) * ((m * y) ^ 2 + m ^ 2) ^ (-α) := by
    rw [hcomp]; field_simp [ne_of_gt hm]
  rw [hmain, hscaled, TauCeti.integral_rpow_mul_one_add_sq_rpow hs hsr,
    hbeta (by linarith) (by linarith), show ((D : ℝ) + 2 * β) / 2 = β + (D : ℝ) / 2 by ring,
    show (2 * α - ((D : ℝ) + 2 * β)) / 2 = α - β - (D : ℝ) / 2 by ring,
    show β + (D : ℝ) / 2 + (α - β - (D : ℝ) / 2) = α by ring]
  have hmpow : m * m ^ ((D : ℝ) + 2 * β - 1 - 2 * α) = m ^ ((D : ℝ) + 2 * β - 2 * α) := by
    calc m * m ^ ((D : ℝ) + 2 * β - 1 - 2 * α)
      _ = m ^ (1 : ℝ) * m ^ ((D : ℝ) + 2 * β - 1 - 2 * α) := by rw [Real.rpow_one]
      _ = m ^ ((D : ℝ) + 2 * β - 2 * α) := by rw [← Real.rpow_add hm]; congr 1; ring
  rw [show m * (m ^ ((D : ℝ) + 2 * β - 1 - 2 * α) *
      (Real.Gamma (β + (D : ℝ) / 2) * Real.Gamma (α - β - (D : ℝ) / 2) / Real.Gamma α / 2)) =
    (m * m ^ ((D : ℝ) + 2 * β - 1 - 2 * α)) *
      (Real.Gamma (β + (D : ℝ) / 2) * Real.Gamma (α - β - (D : ℝ) / 2) / (2 * Real.Gamma α)) by
    ring, hmpow]; ring

/-- Analytic continuation of the Euclidean momentum master integral
$(2\pi)^{-d} \int \mathrm{d}^d\ell_E \, \ell_E^{2\beta} / (\ell_E^2 + m^2)^\alpha$. -/
noncomputable def dimRegMasterEuclidean (d α β mSq : ℂ) : ℂ :=
  (Complex.Gamma (β + d / 2) * Complex.Gamma (α - β - d / 2)) /
    ((4 * (Real.pi : ℂ)) ^ (d / 2) * Complex.Gamma α * Complex.Gamma (d / 2)) *
    mSq ^ (d / 2 - α + β)

theorem dimRegMasterEuclidean_def (d α β mSq : ℂ) :
    dimRegMasterEuclidean d α β mSq =
      (Complex.Gamma (β + d / 2) * Complex.Gamma (α - β - d / 2)) /
        ((4 * (Real.pi : ℂ)) ^ (d / 2) * Complex.Gamma α * Complex.Gamma (d / 2)) *
        mSq ^ (d / 2 - α + β) := by unfold dimRegMasterEuclidean; rfl

/-- Wick-rotated Minkowski dimensional-regularization master integral
$(2\pi)^{-d} \int \mathrm{d}^d\ell \, \ell^{2\beta} / (\ell^2 - \Delta^2)^\alpha$. -/
noncomputable def dimRegMaster (d α β ΔSq : ℂ) : ℂ :=
  Complex.I * (-1 : ℂ) ^ (α + β) * dimRegMasterEuclidean d α β ΔSq

theorem dimRegMaster_def (d α β ΔSq : ℂ) :
    dimRegMaster d α β ΔSq =
      Complex.I * (-1 : ℂ) ^ (α + β) * dimRegMasterEuclidean d α β ΔSq := by
  unfold dimRegMaster; rfl

/-- Bridge identity for negative real $\Delta^2 = -m^2$ ($m^2 > 0$) and integer $\beta$:
`dimRegMaster d α β (-m^2) = i (-1)^{d/2} dimRegMasterEuclidean d α β (m^2)`. -/
theorem dimRegMaster_neg_ofReal (d α : ℂ) (β : ℤ) {mSq : ℝ} (hm : 0 < mSq) :
    dimRegMaster d α (β : ℂ) (-(mSq : ℂ)) =
      Complex.I * (-1 : ℂ) ^ (d / 2) * dimRegMasterEuclidean d α (β : ℂ) (mSq : ℂ) := by
  rw [dimRegMaster_def, dimRegMasterEuclidean_def, dimRegMasterEuclidean_def]
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hpow : (-(mSq : ℂ)) ^ (d / 2 - α + (β : ℂ)) =
      (-1 : ℂ) ^ (d / 2 - α + (β : ℂ)) * (mSq : ℂ) ^ (d / 2 - α + (β : ℂ)) := by
    rw [show -(mSq : ℂ) = (-1 : ℂ) * (mSq : ℂ) by ring]
    refine Complex.mul_cpow ?_ _
    rw [Complex.arg_neg_one, Complex.arg_ofReal_of_nonneg hm.le, add_zero]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hsign : (-1 : ℂ) ^ (α + (β : ℂ)) * (-1 : ℂ) ^ (d / 2 - α + (β : ℂ)) =
      (-1 : ℂ) ^ (d / 2) := by
    rw [← Complex.cpow_add _ _ hneg1,
      show α + (β : ℂ) + (d / 2 - α + (β : ℂ)) = d / 2 + ((2 * β : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hneg1, Complex.cpow_intCast, zpow_mul]
    norm_num
  rw [hpow]
  calc Complex.I * (-1 : ℂ) ^ (α + (β : ℂ)) *
        (Complex.Gamma ((β : ℂ) + d / 2) * Complex.Gamma (α - (β : ℂ) - d / 2) /
          ((4 * (π : ℂ)) ^ (d / 2) * Complex.Gamma α * Complex.Gamma (d / 2)) *
          ((-1 : ℂ) ^ (d / 2 - α + (β : ℂ)) * (mSq : ℂ) ^ (d / 2 - α + (β : ℂ))))
    _ = Complex.I * ((-1 : ℂ) ^ (α + (β : ℂ)) * (-1 : ℂ) ^ (d / 2 - α + (β : ℂ))) *
        (Complex.Gamma ((β : ℂ) + d / 2) * Complex.Gamma (α - (β : ℂ) - d / 2) /
          ((4 * (π : ℂ)) ^ (d / 2) * Complex.Gamma α * Complex.Gamma (d / 2)) *
          (mSq : ℂ) ^ (d / 2 - α + (β : ℂ))) := by ring
    _ = Complex.I * (-1 : ℂ) ^ (d / 2) *
        (Complex.Gamma ((β : ℂ) + d / 2) * Complex.Gamma (α - (β : ℂ) - d / 2) /
          ((4 * (π : ℂ)) ^ (d / 2) * Complex.Gamma α * Complex.Gamma (d / 2)) *
          (mSq : ℂ) ^ (d / 2 - α + (β : ℂ))) := by rw [hsign]

/-- In the convergent strip for integer $D \ge 1$ and $m > 0$, multiplying the radial
integral by the $(D-1)$-sphere surface factor equals `dimRegMasterEuclidean D α β (m ^ 2)`. -/
theorem radial_euclidean_eq_dimRegMasterEuclidean {D : ℕ} (hD : 0 < D) {α β m : ℝ}
    (hm : 0 < m) (h1 : 0 < β + (D : ℝ) / 2) (h2 : β + (D : ℝ) / 2 < α) :
    (((2 * π ^ ((D : ℝ) / 2) / ((2 * π) ^ D * Real.Gamma ((D : ℝ) / 2))) *
      ∫ r in Ioi (0 : ℝ), r ^ ((D : ℝ) - 1 + 2 * β) * (r ^ 2 + m ^ 2) ^ (-α) : ℝ) : ℂ) =
      dimRegMasterEuclidean D α β ((m ^ 2 : ℝ) : ℂ) := by
  rw [radial_euclidean_master_integral hm h1 h2, dimRegMasterEuclidean_def]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have h4pi : (0 : ℝ) < 4 * π := by positivity
  have hreal :
      (2 * π ^ ((D : ℝ) / 2) / ((2 * π) ^ D * Real.Gamma ((D : ℝ) / 2))) *
        (Real.Gamma (β + (D : ℝ) / 2) * Real.Gamma (α - β - (D : ℝ) / 2) / (2 * Real.Gamma α) *
          m ^ ((D : ℝ) + 2 * β - 2 * α)) =
      (Real.Gamma (β + (D : ℝ) / 2) * Real.Gamma (α - β - (D : ℝ) / 2)) /
        ((4 * π) ^ ((D : ℝ) / 2) * Real.Gamma α * Real.Gamma ((D : ℝ) / 2)) *
        (m ^ 2) ^ ((D : ℝ) / 2 - α + β) := by
    have h4 : (4 * π) ^ ((D : ℝ) / 2) * π ^ ((D : ℝ) / 2) = (2 * π) ^ D := by
      rw [← Real.mul_rpow (le_of_lt h4pi) (le_of_lt hpi), show 4 * π * π = (2 * π) ^ 2 by ring,
        ← Real.rpow_natCast (2 * π) 2, ← Real.rpow_mul (by positivity),
        show (2 : ℕ) * ((D : ℝ) / 2) = (D : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hm2 : (m ^ 2) ^ ((D : ℝ) / 2 - α + β) = m ^ ((D : ℝ) + 2 * β - 2 * α) := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_mul (le_of_lt hm)]; congr 1; push_cast; ring
    rw [hm2, ← h4]
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by positivity : 0 < (D : ℝ) / 2)),
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < α)),
      ne_of_gt (Real.rpow_pos_of_pos hpi _), ne_of_gt (Real.rpow_pos_of_pos h4pi _)]
  rw [hreal]; push_cast
  rw [show (Real.Gamma (β + (D : ℝ) / 2) : ℂ) = Complex.Gamma ((β : ℂ) + (D : ℂ) / 2) by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring,
    show (Real.Gamma (α - β - (D : ℝ) / 2) : ℂ) = Complex.Gamma ((α : ℂ) - (β : ℂ) - (D : ℂ) / 2) by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring,
    (Complex.Gamma_ofReal α).symm,
    show (Real.Gamma ((D : ℝ) / 2) : ℂ) = Complex.Gamma ((D : ℂ) / 2) by
      rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring,
    show (((4 * π) ^ ((D : ℝ) / 2) : ℝ) : ℂ) = (4 * (π : ℂ)) ^ ((D : ℂ) / 2) by
      rw [Complex.ofReal_cpow (le_of_lt h4pi)]; push_cast; rfl,
    show (((m ^ 2) ^ ((D : ℝ) / 2 - α + β) : ℝ) : ℂ) =
      ((m : ℂ) ^ 2) ^ ((D : ℂ) / 2 - (α : ℂ) + (β : ℂ)) by
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl]

/-- Constant-background scaleless vanishing: for $\mathrm{Re}(d) > 0$, $d \notin 2\mathbb{N}$,
and $n \ge 1$, `dimRegMaster d n n 0 = 0`, $\Gamma(-z/2)$ is holomorphic at $d$, and
$\Gamma(n) \neq 0$. -/
theorem dimRegMaster_scaleless_zero {d : ℂ} (hd : 0 < d.re)
    (hd_not_even : ∀ k : ℕ, d ≠ 2 * k) {n : ℕ} (hn : 0 < n) :
    dimRegMaster d n n 0 = 0 ∧
      DifferentiableAt ℂ (fun z ↦ Complex.Gamma (-z / 2)) d ∧
      Complex.Gamma (n : ℂ) ≠ 0 := by
  refine ⟨?_, ?_, Complex.Gamma_ne_zero_of_re_pos (by simp; omega)⟩
  · rw [dimRegMaster_def, dimRegMasterEuclidean_def,
      show d / 2 - (n : ℂ) + (n : ℂ) = d / 2 by ring,
      Complex.zero_cpow (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith),
      mul_zero, mul_zero]
  · have hG : DifferentiableAt ℂ Complex.Gamma (-d / 2) :=
      Complex.differentiableAt_Gamma (-d / 2) fun m hm ↦
        hd_not_even m (by linear_combination -2 * hm)
    exact hG.comp d ((differentiableAt_id.neg).div_const (2 : ℂ))

/-! ### One-Loop Two-Vertex Diagram $\mathcal{I}_2$, Gamma Poles, and Repaired Pole Residue -/

/-- Exact two-propagator Feynman denominator identity:
$(1 - x)\|\ell\|^2 + x\|\ell + q\|^2 = \|\ell + x q\|^2 + x(1 - x)\|q\|^2$. -/
theorem feynman_denom_two {D : ℕ} (ℓ q : EuclideanSpace ℝ (Fin D)) (x : ℝ) :
    (1 - x) * ‖ℓ‖ ^ 2 + x * ‖ℓ + q‖ ^ 2 = ‖ℓ + x • q‖ ^ 2 + x * (1 - x) * ‖q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Even part of the shifted $\mathcal{I}_2$ numerator; the four middle terms carry the exact
coefficient $-x(1 - x) = x^2 - x$. -/
theorem I2_shifted_even_numerator {D : ℕ} (ℓ q : Fin D → ℂ) (x : ℂ) (μ ν ρ τ : Fin D) :
    (((ℓ ν + (1 - x) * q ν) * (ℓ μ - x * q μ) * (ℓ τ + (1 - x) * q τ) * (ℓ ρ - x * q ρ)) +
      ((-ℓ ν + (1 - x) * q ν) * (-ℓ μ - x * q μ) * (-ℓ τ + (1 - x) * q τ) * (-ℓ ρ - x * q ρ))) /
        2 =
      ℓ ν * ℓ μ * ℓ τ * ℓ ρ + x ^ 2 * ℓ ν * q μ * ℓ τ * q ρ +
      (1 - x) ^ 2 * q ν * ℓ μ * q τ * ℓ ρ -
      x * (1 - x) * (q ν * q μ * ℓ τ * ℓ ρ + q ν * ℓ μ * ℓ τ * q ρ +
        ℓ ν * ℓ μ * q τ * q ρ + ℓ ν * q μ * q τ * ℓ ρ) +
      x ^ 2 * (1 - x) ^ 2 * q ν * q μ * q τ * q ρ := by ring

/-- Reduction of the four-term $\mathcal{D}_2$ index contraction to $4\, P_{\mu\nu}^{ij}(-q)\,
\mathcal{I}_2^{\mu\nu\rho\tau}\, P_{\rho\tau}^{ij}(q)$ using $P_{\mu\nu}^{ij} = P_{\nu\mu}^{ji}$
and $\mathcal{I}_2^{\nu\mu\tau\rho} = \mathcal{I}_2^{\mu\nu\rho\tau}$. -/
theorem D2_symmetrization_factor {N D : ℕ}
    (Pm Pp : Fin D → Fin D → Fin N → Fin N → ℂ)
    (I2 : Fin D → Fin D → Fin D → Fin D → ℂ)
    (hPp : ∀ μ ν i j, Pp μ ν i j = Pp ν μ j i)
    (hI2 : ∀ μ ν ρ τ, I2 ν μ τ ρ = I2 μ ν ρ τ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
      Pm μ ν i j * (Pp ρ τ i j * I2 μ ν ρ τ + Pp ρ τ j i * I2 μ ν τ ρ +
        Pp ρ τ j i * I2 ν μ ρ τ + Pp ρ τ i j * I2 ν μ τ ρ) =
      4 * ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
        Pm μ ν i j * I2 μ ν ρ τ * Pp ρ τ i j := by
  simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
  have hstep : ∀ (F : Fin D → Fin D → Fin N → Fin N → Fin D → Fin D → ℂ),
      (∀ i j μ ν ρ τ, F μ ν i j ρ τ = Pp ρ τ i j * I2 μ ν ρ τ) →
      ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
        Pm μ ν i j * F μ ν i j ρ τ =
      ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
        Pm μ ν i j * (Pp ρ τ i j * I2 μ ν ρ τ) := fun _ hF ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by rw [hF]
  have h2 : ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
      Pm μ ν i j * (Pp ρ τ j i * I2 μ ν τ ρ) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
        Pm μ ν i j * (Pp ρ τ i j * I2 μ ν ρ τ) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by rw [hPp]
  have h3 : ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
      Pm μ ν i j * (Pp ρ τ j i * I2 ν μ ρ τ) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
        Pm μ ν i j * (Pp ρ τ i j * I2 μ ν ρ τ) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by rw [hPp, hI2]
  have h4 := hstep (fun μ ν i j ρ τ ↦ Pp ρ τ i j * I2 ν μ τ ρ) (fun _ _ _ _ _ _ ↦ by rw [hI2])
  rw [h2, h3, h4, show ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
      Pm μ ν i j * (Pp ρ τ i j * I2 μ ν ρ τ) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ τ : Fin D,
        Pm μ ν i j * (I2 μ ν ρ τ * Pp ρ τ i j) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma tendsto_cpow_add_zero {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    Tendsto (fun ε : ℂ ↦ z ^ (c + ε)) (𝓝[≠] 0) (𝓝 (z ^ c)) := by
  simp_rw [Complex.cpow_def_of_ne_zero hz]
  have hcont : ContinuousAt (fun ε : ℂ ↦ Complex.exp (Complex.log z * (c + ε))) 0 := by fun_prop
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rwa [add_zero] at ht

/-- Simple pole residue of $\Gamma(-1 - \varepsilon)$ at $\varepsilon = 0$:
$\lim_{\varepsilon \to 0} \varepsilon\,\Gamma(-1 - \varepsilon) = 1$. -/
theorem tendsto_mul_Gamma_neg_one_sub :
    Tendsto (fun ε : ℂ ↦ ε * Complex.Gamma (-1 - ε)) (𝓝[≠] 0) (𝓝 1) := by
  have hd := Complex.hasDerivAt_inv_Gamma_neg_nat 1
  simp only [Nat.cast_one, pow_one, Nat.factorial_one, mul_one] at hd
  rw [show (-1 : ℂ) = (-1 : ℂ) - 0 by ring] at hd
  have hlin : HasDerivAt (fun ε : ℂ ↦ (-1 : ℂ) - ε) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (-1 : ℂ)).fun_sub (hasDerivAt_id' (0 : ℂ))
  have hcomp : HasDerivAt (fun ε : ℂ ↦ (Complex.Gamma (-1 - ε))⁻¹) 1 0 := by
    simpa [Function.comp_def] using hd.comp (0 : ℂ) hlin
  have hG : (Complex.Gamma (-1 : ℂ))⁻¹ = 0 := by
    have h0 : Complex.Gamma (-1 : ℂ) = 0 := by simpa using Complex.Gamma_neg_nat_eq_zero 1
    simp [h0]
  have hinv : Tendsto (fun ε : ℂ ↦ (ε * Complex.Gamma (-1 - ε))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    refine hcomp.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [smul_eq_mul, zero_add, sub_zero, hG, mul_inv]
  simpa only [inv_inv, inv_one] using hinv.inv₀ (by norm_num : (1 : ℂ) ≠ 0)

/-- Simple pole residue of $\Gamma(-\varepsilon)$ at $\varepsilon = 0$:
$\lim_{\varepsilon \to 0} \varepsilon\,\Gamma(-\varepsilon) = -1$. -/
theorem tendsto_mul_Gamma_neg :
    Tendsto (fun ε : ℂ ↦ ε * Complex.Gamma (-ε)) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hd := Complex.hasDerivAt_inv_Gamma_neg_nat 0
  simp only [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hd
  rw [show (0 : ℂ) = -(0 : ℂ) by ring] at hd
  have hcomp : HasDerivAt (fun ε : ℂ ↦ (Complex.Gamma (-ε))⁻¹) (-1) 0 := by
    simpa [Function.comp_def] using hd.comp (0 : ℂ) (hasDerivAt_id' (0 : ℂ)).neg
  have hinv : Tendsto (fun ε : ℂ ↦ (ε * Complex.Gamma (-ε))⁻¹) (𝓝[≠] 0) (𝓝 (-1)) := by
    refine hcomp.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [smul_eq_mul, zero_add, neg_zero, Complex.Gamma_zero, inv_zero, sub_zero, mul_inv]
  simpa only [inv_inv, inv_neg, inv_one] using hinv.inv₀ (by norm_num : (-1 : ℂ) ≠ 0)

/-- Constant $O(1)$ Laurent term of $\Gamma(-1 - \varepsilon)$ at $\varepsilon = 0$:
$\lim_{\varepsilon \to 0} (\Gamma(-1 - \varepsilon) - 1/\varepsilon) = \gamma_{\mathrm{EM}} - 1$,
correcting the printed $-\gamma_{\mathrm{EM}} + 1$. -/
theorem tendsto_Gamma_neg_one_sub_sub_inv :
    Tendsto (fun ε : ℝ ↦ Real.Gamma (-1 - ε) - 1 / ε)
      (𝓝[≠] 0) (𝓝 (Real.eulerMascheroniConstant - 1)) := by
  have hderiv : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) ((1 : ℝ) - 0) := by
    have h := (Real.differentiableAt_Gamma (s := (1 : ℝ)) (fun m h ↦ by
      have := Nat.cast_nonneg (α := ℝ) m; linarith)).hasDerivAt
    rw [Real.eulerMascheroniConstant_eq_neg_deriv, neg_neg, sub_zero]; exact h
  have hlin : HasDerivAt (fun ε : ℝ ↦ (1 : ℝ) - ε) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
  have hcomp : HasDerivAt (fun ε : ℝ ↦ Real.Gamma (1 - ε)) Real.eulerMascheroniConstant 0 := by
    simpa [Function.comp_def] using hderiv.comp (0 : ℝ) hlin
  have hnum : Tendsto (fun ε : ℝ ↦ (Real.Gamma (1 - ε) - 1) / ε - 1)
      (𝓝[≠] 0) (𝓝 (Real.eulerMascheroniConstant - 1)) := by
    refine (hcomp.tendsto_slope_zero.sub tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [smul_eq_mul, zero_add, sub_zero, Real.Gamma_one, div_eq_inv_mul]
  have hden : Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 + ε)⁻¹) 0 :=
      (continuousAt_const.fun_add continuousAt_id).inv₀ (by norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hprod := hden.mul hnum; rw [one_mul] at hprod
  refine hprod.congr' ?_
  have hev : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 ∧ 1 + ε ≠ 0 :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((continuousAt_const.fun_add continuousAt_id).eventually_ne (by norm_num)))
  filter_upwards [hev] with ε ⟨hε, h1ε⟩
  have hG1 : Real.Gamma (1 - ε) = (-ε) * Real.Gamma (-ε) := by
    rw [show (1 : ℝ) - ε = (-ε) + 1 by ring, Real.Gamma_add_one (neg_ne_zero.mpr hε)]
  have hG2 : Real.Gamma (-ε) = (-1 - ε) * Real.Gamma (-1 - ε) := by
    rw [show -ε = (-1 - ε) + 1 by ring, Real.Gamma_add_one (fun h ↦ h1ε (by linarith))]
  rw [hG1, hG2]; field_simp [hε, h1ε]; ring

/-- Dimensionally regularized one-loop $2$-vertex integral $\mathcal{I}_2^{\mu\nu\rho\tau}(d, q)$
assembled from the five shifted even terms via `dimRegMaster` (with phase factors
$(-1)^{d/2 - 2 + \beta}$ from $\Delta^2 = -q^2 x(1 - x)$) and `Complex.betaIntegral`. -/
noncomputable def I2_dimReg {D : ℕ} (d : ℂ) (g : Fin D → Fin D → ℂ)
    (q : Fin D → ℂ) (qSq : ℂ) (μ ν ρ τ : Fin D) : ℂ :=
  (1 / (d * (d + 2))) * ((-1 : ℂ) ^ (d / 2 - 2 + 2) * dimRegMaster d 2 2 qSq) *
    Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) *
    (g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ) +
  (1 / d) * ((-1 : ℂ) ^ (d / 2 - 2 + 1) * dimRegMaster d 2 1 qSq) *
    (Complex.betaIntegral (d / 2 + 2) (d / 2) * (g ν τ * q μ * q ρ) +
     Complex.betaIntegral (d / 2) (d / 2 + 2) * (g μ ρ * q ν * q τ) -
     Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) *
       (q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ)) +
  ((-1 : ℂ) ^ (d / 2 - 2 + 0) * dimRegMaster d 2 0 qSq) *
    Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) * (q ν * q μ * q τ * q ρ)

theorem I2_dimReg_def {D : ℕ} (d : ℂ) (g : Fin D → Fin D → ℂ)
    (q : Fin D → ℂ) (qSq : ℂ) (μ ν ρ τ : Fin D) :
    I2_dimReg d g q qSq μ ν ρ τ =
      (1 / (d * (d + 2))) * ((-1 : ℂ) ^ (d / 2 - 2 + 2) * dimRegMaster d 2 2 qSq) *
          Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) *
          (g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ) +
      (1 / d) * ((-1 : ℂ) ^ (d / 2 - 2 + 1) * dimRegMaster d 2 1 qSq) *
        (Complex.betaIntegral (d / 2 + 2) (d / 2) * (g ν τ * q μ * q ρ) +
         Complex.betaIntegral (d / 2) (d / 2 + 2) * (g μ ρ * q ν * q τ) -
         Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) *
           (q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ)) +
      ((-1 : ℂ) ^ (d / 2 - 2 + 0) * dimRegMaster d 2 0 qSq) *
        Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) *
        (q ν * q μ * q τ * q ρ) := by unfold I2_dimReg; rfl

/-- Closed-form Gamma evaluation of `I2_dimReg` for $\mathrm{Re}(d) > 0$ ($d \neq 2$):
the coefficients are $(+1, +d, -(d + 2), +d(d - 2))$. -/
theorem I2_dimReg_eq_closed_form {D : ℕ} {d : ℂ} (hd : 0 < d.re) (hd2 : d ≠ 2)
    (g : Fin D → Fin D → ℂ) (q : Fin D → ℂ) (qSq : ℂ) (μ ν ρ τ : Fin D) :
    I2_dimReg d g q qSq μ ν ρ τ =
      (Complex.I * (-1 : ℂ) ^ (d / 2) * Complex.Gamma (-d / 2) /
        (4 * (4 * (π : ℂ)) ^ (d / 2))) *
      (Complex.Gamma (d / 2 + 1) ^ 2 / Complex.Gamma (d + 2)) *
      (qSq ^ (d / 2) * (g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ) +
       d * qSq ^ (d / 2 - 1) *
         (q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ) -
       (d + 2) * qSq ^ (d / 2 - 1) * (g μ ρ * q ν * q τ + g ν τ * q μ * q ρ) +
       d * (d - 2) * qSq ^ (d / 2 - 2) * (q ν * q μ * q τ * q ρ)) := by
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd
  have hd2_pos : 0 < (d / 2).re := by simp [hd]
  have hd2_ne : d / 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hdp2_ne : d + 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hGd2_ne : Complex.Gamma (d / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hd2_pos
  have hGdp2_ne : Complex.Gamma (d + 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGp1 : Complex.Gamma (d / 2 + 1) = (d / 2) * Complex.Gamma (d / 2) :=
    Complex.Gamma_add_one (d / 2) hd2_ne
  have hGp2 : Complex.Gamma (d / 2 + 2) = (d / 2 + 1) * Complex.Gamma (d / 2 + 1) := by
    rw [show d / 2 + 2 = (d / 2 + 1) + 1 by ring,
      Complex.Gamma_add_one _ (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)]
  have hG1m : Complex.Gamma (1 - d / 2) = (-d / 2) * Complex.Gamma (-d / 2) := by
    rw [show 1 - d / 2 = (-d / 2) + 1 by ring,
      Complex.Gamma_add_one _ (fun h ↦ hd2_ne (by linear_combination -h))]
  have hG2m : Complex.Gamma (2 - d / 2) = (1 - d / 2) * Complex.Gamma (1 - d / 2) := by
    rw [show 2 - d / 2 = (1 - d / 2) + 1 by ring,
      Complex.Gamma_add_one _ (fun h ↦ hd2 (by linear_combination -2 * h))]
  have hB1 : Complex.betaIntegral (d / 2 + 1) (d / 2 + 1) =
      Complex.Gamma (d / 2 + 1) ^ 2 / Complex.Gamma (d + 2) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith),
      show d / 2 + 1 + (d / 2 + 1) = d + 2 by ring, sq]
  have hB2 : Complex.betaIntegral (d / 2 + 2) (d / 2) =
      (d + 2) / d * (Complex.Gamma (d / 2 + 1) ^ 2 / Complex.Gamma (d + 2)) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) hd2_pos,
      show d / 2 + 2 + d / 2 = d + 2 by ring, hGp2, hGp1]; field_simp [hd0]
  have hB3 : Complex.betaIntegral (d / 2) (d / 2 + 2) =
      (d + 2) / d * (Complex.Gamma (d / 2 + 1) ^ 2 / Complex.Gamma (d + 2)) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hd2_pos (by simp; linarith),
      show d / 2 + (d / 2 + 2) = d + 2 by ring, hGp2, hGp1]; field_simp [hd0]
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hphase : ∀ β : ℕ, (-1 : ℂ) ^ (d / 2 - 2 + (β : ℂ)) * dimRegMaster d 2 (β : ℂ) qSq =
      Complex.I * (-1 : ℂ) ^ (d / 2) * dimRegMasterEuclidean d 2 (β : ℂ) qSq := fun β ↦ by
    rw [dimRegMaster_def]
    have hs : (-1 : ℂ) ^ (d / 2 - 2 + (β : ℂ)) * (-1 : ℂ) ^ ((2 : ℂ) + (β : ℂ)) =
        (-1 : ℂ) ^ (d / 2) := by
      rw [← Complex.cpow_add _ _ hneg1,
        show d / 2 - 2 + (β : ℂ) + ((2 : ℂ) + (β : ℂ)) = d / 2 + ((2 * β : ℕ) : ℂ) by
          push_cast; ring,
        Complex.cpow_add _ _ hneg1, Complex.cpow_natCast, pow_mul]
      norm_num
    calc (-1 : ℂ) ^ (d / 2 - 2 + (β : ℂ)) *
          (Complex.I * (-1 : ℂ) ^ ((2 : ℂ) + (β : ℂ)) * dimRegMasterEuclidean d 2 (β : ℂ) qSq)
      _ = Complex.I * ((-1 : ℂ) ^ (d / 2 - 2 + (β : ℂ)) * (-1 : ℂ) ^ ((2 : ℂ) + (β : ℂ))) *
          dimRegMasterEuclidean d 2 (β : ℂ) qSq := by ring
      _ = Complex.I * (-1 : ℂ) ^ (d / 2) * dimRegMasterEuclidean d 2 (β : ℂ) qSq := by rw [hs]
  have hp2 : (-1 : ℂ) ^ (d / 2 - 2 + 2) * dimRegMaster d 2 2 qSq =
      Complex.I * (-1 : ℂ) ^ (d / 2) * dimRegMasterEuclidean d 2 2 qSq := by
    simpa using hphase 2
  have hp1 : (-1 : ℂ) ^ (d / 2 - 2 + 1) * dimRegMaster d 2 1 qSq =
      Complex.I * (-1 : ℂ) ^ (d / 2) * dimRegMasterEuclidean d 2 1 qSq := by
    simpa using hphase 1
  have hp0 : (-1 : ℂ) ^ (d / 2 - 2 + 0) * dimRegMaster d 2 0 qSq =
      Complex.I * (-1 : ℂ) ^ (d / 2) * dimRegMasterEuclidean d 2 0 qSq := by
    simpa using hphase 0
  rw [I2_dimReg_def, hB1, hB2, hB3, hp2, hp1, hp0]
  simp only [dimRegMasterEuclidean_def]
  rw [show Complex.Gamma (2 : ℂ) = 1 by simp,
    show (2 : ℂ) + d / 2 = d / 2 + 2 by ring, show (2 : ℂ) - 2 - d / 2 = -d / 2 by ring,
    show d / 2 - 2 + 2 = d / 2 by ring, show (1 : ℂ) + d / 2 = d / 2 + 1 by ring,
    show (2 : ℂ) - 1 - d / 2 = 1 - d / 2 by ring, show d / 2 - 2 + 1 = d / 2 - 1 by ring,
    show (0 : ℂ) + d / 2 = d / 2 by ring, show (2 : ℂ) - 0 - d / 2 = 2 - d / 2 by ring,
    show d / 2 - 2 + 0 = d / 2 - 2 by ring, hGp2, hGp1, hG2m, hG1m]
  have h4ne : (4 * (π : ℂ)) ^ (d / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 4 * π).ne')]
    exact Complex.exp_ne_zero _
  field_simp [hd0, hdp2_ne, hGd2_ne, h4ne, hGdp2_ne]; ring

/-- $D$-dimensional trace-vanishing identity $\sum_\mu \mathcal{I}_2^{\mu\nu\mu\tau}(D, q) = 0$
reflecting the scaleless integral $\int (\ell + q)^\nu (\ell + q)^\tau / (\ell + q)^2 = 0$. -/
theorem I2_dimReg_trace_mu_rho_eq_zero {D : ℕ} (hD : 0 < D) (hD2 : D ≠ 2)
    (q : Fin D → ℂ) (hq : ∑ μ : Fin D, q μ ^ 2 ≠ 0) (ν τ : Fin D) :
    ∑ μ : Fin D,
      I2_dimReg (D : ℂ) (fun a b ↦ if a = b then 1 else 0) q (∑ a : Fin D, q a ^ 2) μ ν μ τ =
      0 := by
  set qSq := ∑ a : Fin D, q a ^ 2
  have hrew : ∀ μ : Fin D, I2_dimReg (D : ℂ) (fun a b ↦ if a = b then 1 else 0) q qSq μ ν μ τ =
      (Complex.I * (-1 : ℂ) ^ ((D : ℂ) / 2) * Complex.Gamma (-(D : ℂ) / 2) /
        (4 * (4 * (π : ℂ)) ^ ((D : ℂ) / 2))) *
      (Complex.Gamma ((D : ℂ) / 2 + 1) ^ 2 / Complex.Gamma ((D : ℂ) + 2)) *
      (qSq ^ ((D : ℂ) / 2) * ((if μ = ν then (1 : ℂ) else 0) * (if μ = τ then 1 else 0) +
          (if ν = τ then 1 else 0) + (if μ = τ then 1 else 0) * (if ν = μ then 1 else 0)) +
       (D : ℂ) * qSq ^ ((D : ℂ) / 2 - 1) * (q ν * q μ * (if τ = μ then 1 else 0) +
          (if μ = τ then 1 else 0) * q ν * q μ + (if ν = μ then 1 else 0) * q τ * q μ +
          (if ν = μ then 1 else 0) * q μ * q τ) -
       ((D : ℂ) + 2) * qSq ^ ((D : ℂ) / 2 - 1) *
          (q ν * q τ + (if ν = τ then 1 else 0) * q μ * q μ) +
       (D : ℂ) * ((D : ℂ) - 2) * qSq ^ ((D : ℂ) / 2 - 2) * (q ν * q μ * q τ * q μ)) := fun μ ↦ by
    rw [I2_dimReg_eq_closed_form (by simp [hD]) (by exact_mod_cast hD2)]; simp
  simp_rw [hrew, ← Finset.mul_sum]
  apply mul_eq_zero_of_right
  have hs1 : ∑ μ : Fin D, ((if μ = ν then (1 : ℂ) else 0) * (if μ = τ then 1 else 0) +
      (if ν = τ then 1 else 0) + (if μ = τ then 1 else 0) * (if ν = μ then 1 else 0)) =
      ((D : ℂ) + 2) * (if ν = τ then 1 else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_eq_single ν (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single τ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hντ : ν = τ
    · simp [hντ]; ring
    · simp [hντ]
  have hs2 : ∑ μ : Fin D, (q ν * q μ * (if τ = μ then 1 else 0) +
      (if μ = τ then 1 else 0) * q ν * q μ + (if ν = μ then 1 else 0) * q τ * q μ +
      (if ν = μ then 1 else 0) * q μ * q τ) = 4 * q ν * q τ := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_eq_single τ (fun _ _ h ↦ by simp [h.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single τ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single ν (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single ν (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp; ring
  have hs3 : ∑ μ : Fin D, (q ν * q τ + (if ν = τ then 1 else 0) * q μ * q μ) =
      (D : ℂ) * q ν * q τ + (if ν = τ then 1 else 0) * qSq := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun μ _ ↦ (sq (q μ)).symm
  have hs4 : ∑ μ : Fin D, q ν * q μ * q τ * q μ = q ν * q τ * qSq := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2, hs3, hs4]
  have hp1 : qSq ^ ((D : ℂ) / 2) = qSq ^ ((D : ℂ) / 2 - 1) * qSq := by
    conv_lhs => rw [show (D : ℂ) / 2 = ((D : ℂ) / 2 - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hq, Complex.cpow_one]
  have hp2 : qSq ^ ((D : ℂ) / 2 - 1) = qSq ^ ((D : ℂ) / 2 - 2) * qSq := by
    conv_lhs => rw [show (D : ℂ) / 2 - 1 = ((D : ℂ) / 2 - 2) + 1 by ring]
    rw [Complex.cpow_add _ _ hq, Complex.cpow_one]
  rw [hp1, hp2]; ring

/-- Repaired $1/\epsilon$ pole residue of $\mathcal{I}_2^{\mu\nu\rho\tau}(2 + 2\varepsilon, q)$
as $\varepsilon \to 0$: the coefficients are $(+1, +2, -4)$ rather than $(+1, +2, +4)$. -/
theorem tendsto_mul_I2_dimReg {D : ℕ} (g : Fin D → Fin D → ℂ)
    (q : Fin D → ℂ) {qSq : ℂ} (hq : qSq ≠ 0) (μ ν ρ τ : Fin D) :
    Tendsto (fun ε : ℂ ↦ ε * I2_dimReg (2 + 2 * ε) g q qSq μ ν ρ τ) (𝓝[≠] 0)
      (𝓝 ((-Complex.I / (24 * (4 * (π : ℂ)))) *
        (qSq * (g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ) +
         2 * (q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ) -
         4 * (g μ ρ * q ν * q τ + g ν τ * q μ * q ρ)))) := by
  have hev : ∀ᶠ ε : ℂ in 𝓝[≠] 0, 0 < (2 + 2 * ε).re ∧ (2 + 2 * ε) ≠ 2 := by
    have hre : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), 0 < (2 + 2 * ε).re :=
      (Complex.continuous_re.continuousAt.comp (by fun_prop)).eventually
        (Ioi_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hre] with ε (hε : ε ≠ 0) hpos
    exact ⟨hpos, fun h ↦ hε (by linear_combination (1 / 2 : ℂ) * h)⟩
  have h4pi : (4 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 4 * π).ne'
  have hlim_neg1 : Tendsto (fun ε : ℂ ↦ (-1 : ℂ) ^ (1 + ε)) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa using tendsto_cpow_add_zero (by norm_num : (-1 : ℂ) ≠ 0) 1
  have hlim_4pi : Tendsto (fun ε : ℂ ↦ (4 * (π : ℂ)) ^ (1 + ε)) (𝓝[≠] 0) (𝓝 (4 * (π : ℂ))) := by
    simpa using tendsto_cpow_add_zero h4pi 1
  have hlim_G2 : Tendsto (fun ε : ℂ ↦ Complex.Gamma (2 + ε)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt Complex.Gamma (2 : ℂ) := (Complex.differentiableAt_Gamma (2 : ℂ)
      (fun m h ↦ by have := congrArg Complex.re h; simp at this; linarith)).continuousAt
    have hc' : ContinuousAt (fun ε : ℂ ↦ Complex.Gamma (2 + ε)) 0 :=
      hc.comp_of_eq (show ContinuousAt (fun ε : ℂ ↦ (2 : ℂ) + ε) 0 by fun_prop) (by ring)
    simpa using hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hlim_G4 : Tendsto (fun ε : ℂ ↦ Complex.Gamma (4 + 2 * ε)) (𝓝[≠] 0) (𝓝 6) := by
    have hG4 : Complex.Gamma (4 : ℂ) = 6 := by
      rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hc : ContinuousAt Complex.Gamma (4 : ℂ) := (Complex.differentiableAt_Gamma (4 : ℂ)
      (fun m h ↦ by have := congrArg Complex.re h; simp at this; linarith)).continuousAt
    have hc' : ContinuousAt (fun ε : ℂ ↦ Complex.Gamma (4 + 2 * ε)) 0 :=
      hc.comp_of_eq (show ContinuousAt (fun ε : ℂ ↦ (4 : ℂ) + 2 * ε) 0 by fun_prop) (by ring)
    have ht := hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [mul_zero, add_zero, hG4] at ht
  have hid : Tendsto (fun ε : ℂ ↦ ε) (𝓝[≠] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hq1 : Tendsto (fun ε : ℂ ↦ qSq ^ (1 + ε)) (𝓝[≠] 0) (𝓝 qSq) := by
    simpa using tendsto_cpow_add_zero hq 1
  have hq0 : Tendsto (fun ε : ℂ ↦ qSq ^ ((0 : ℂ) + ε)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_cpow_add_zero hq 0
  have hqm1 := tendsto_cpow_add_zero hq (-1)
  set T1 := g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ
  set T2 := q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ
  set T3 := g μ ρ * q ν * q τ + g ν τ * q μ * q ρ
  set T4 := q ν * q μ * q τ * q ρ
  have hbr : Tendsto (fun ε : ℂ ↦ qSq ^ (1 + ε) * T1 + (2 + 2 * ε) * qSq ^ ((0 : ℂ) + ε) * T2 -
      (2 + 2 * ε + 2) * qSq ^ ((0 : ℂ) + ε) * T3 +
      (2 + 2 * ε) * (2 + 2 * ε - 2) * qSq ^ ((-1 : ℂ) + ε) * T4)
      (𝓝[≠] 0) (𝓝 (qSq * T1 + 2 * T2 - 4 * T3)) := by
    have h2e : Tendsto (fun ε : ℂ ↦ (2 : ℂ) + 2 * ε) (𝓝[≠] 0) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℂ))).add
        ((tendsto_const_nhds (x := (2 : ℂ))).mul hid)
    have h := (((hq1.mul (tendsto_const_nhds (x := T1))).add
      ((h2e.mul hq0).mul (tendsto_const_nhds (x := T2)))).sub
      (((h2e.add (tendsto_const_nhds (x := (2 : ℂ)))).mul hq0).mul
        (tendsto_const_nhds (x := T3)))).add
      (((h2e.mul (h2e.sub (tendsto_const_nhds (x := (2 : ℂ))))).mul hqm1).mul
        (tendsto_const_nhds (x := T4)))
    convert h using 2; ring
  have hpref : Tendsto (fun ε : ℂ ↦
      (Complex.I * (-1 : ℂ) ^ (1 + ε) * (ε * Complex.Gamma (-1 - ε)) /
        (4 * (4 * (π : ℂ)) ^ (1 + ε))) *
      (Complex.Gamma (2 + ε) ^ 2 / Complex.Gamma (4 + 2 * ε)))
      (𝓝[≠] 0) (𝓝 (-Complex.I / (24 * (4 * (π : ℂ))))) := by
    have hp := ((((tendsto_const_nhds (x := Complex.I)).mul hlim_neg1).mul
      tendsto_mul_Gamma_neg_one_sub).div
      ((tendsto_const_nhds (x := (4 : ℂ))).mul hlim_4pi)
      (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) h4pi)).mul
      ((hlim_G2.pow 2).div hlim_G4 (by norm_num : (6 : ℂ) ≠ 0))
    convert hp using 2; field_simp [h4pi]; ring
  refine (hpref.mul hbr).congr' ?_
  filter_upwards [hev] with ε ⟨hpos, hne2⟩
  rw [I2_dimReg_eq_closed_form hpos hne2, show (2 + 2 * ε) / 2 = 1 + ε by ring,
    show -(2 + 2 * ε) / 2 = -1 - ε by ring, show (1 : ℂ) + ε + 1 = 2 + ε by ring,
    show (2 : ℂ) + 2 * ε + 2 = 4 + 2 * ε by ring, show (1 : ℂ) + ε - 1 = (0 : ℂ) + ε by ring,
    show (1 : ℂ) + ε - 2 = (-1 : ℂ) + ε by ring]
  ring

/-! ### One-Loop $n$-Vertex Diagram $\mathcal{I}_n$ and $m$-Loop Two-Vertex Hierarchy $L_{m,2}$ -/

/-- Exact $n$-propagator Feynman simplex parameterization identity via the projective simplex
Beta integral `Real.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum`. -/
theorem feynman_simplex_propagator_prod {k : ℕ} {A : Fin (k + 1) → ℝ} (hA : ∀ i, 0 < A i) :
    ∏ i : Fin (k + 1), (A i)⁻¹ =
      (k ! : ℝ) * ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Ioi (0 : ℝ)),
        (A (Fin.last k) + ∑ i : Fin k, t i * A i.castSucc) ^ (-(k + 1 : ℝ)) := by
  have hbeta := Real.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum
    (a := fun _ : Fin (k + 1) ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
  rw [Real.simplexBetaIntegral_def] at hbeta
  simp only [Real.simplexBetaIntegrand_def, sub_self, Real.rpow_zero, Finset.prod_const_one,
    one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Real.Gamma_one] at hbeta
  rw [show Real.Gamma ((k + 1 : ℕ) : ℝ) = (k ! : ℝ) by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]] at hbeta
  let c : Fin k → ℝ := fun i ↦ A i.castSucc / A (Fin.last k)
  have hcpos : ∀ i, 0 < c i := fun i ↦ div_pos (hA i.castSucc) (hA (Fin.last k))
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun t i ↦ c i * t i
      map_add' := fun t u ↦ by ext i; simp [mul_add]
      map_smul' := fun r t ↦ by ext i; simp; ring
      invFun := fun u i ↦ (c i)⁻¹ * u i
      left_inv := fun t ↦ by ext i; simp [inv_mul_cancel_left₀ (ne_of_gt (hcpos i))]
      right_inv := fun u ↦ by ext i; simp [mul_inv_cancel_left₀ (ne_of_gt (hcpos i))] }
  have hdet : |(LinearMap.det e.toLinearMap)| = ∏ i : Fin k, c i := by
    have hmat : LinearMap.det e.toLinearMap = ∏ i : Fin k, c i := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin k)),
        show LinearMap.toMatrix (Pi.basisFun ℝ (Fin k)) (Pi.basisFun ℝ (Fin k)) e.toLinearMap =
            Matrix.diagonal c by
          ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
          simp [e, Pi.basisFun_apply]; by_cases h : i = j <;> simp [h], Matrix.det_diagonal]
    rw [hmat, abs_of_pos (Finset.prod_pos fun i _ ↦ hcpos i)]
  have himg : e '' (Set.pi Set.univ (fun _ : Fin k ↦ Ioi (0 : ℝ))) =
      Set.pi Set.univ (fun _ : Fin k ↦ Ioi (0 : ℝ)) := by
    ext u; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]
    refine ⟨fun ⟨t, ht, htu⟩ i ↦ htu ▸ mul_pos (hcpos i) (ht i), fun hu ↦
      ⟨fun i ↦ (c i)⁻¹ * u i, fun i ↦ mul_pos (inv_pos.mpr (hcpos i)) (hu i), ?_⟩⟩
    ext i; exact mul_inv_cancel_left₀ (ne_of_gt (hcpos i)) (u i)
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := Set.pi Set.univ (fun _ : Fin k ↦ Ioi (0 : ℝ))) (f := fun t ↦ e t)
    (f' := fun _ ↦ e.toContinuousLinearEquiv.toContinuousLinearMap)
    (g := fun u ↦ ((1 + ∑ i : Fin k, u i) ^ ((k + 1 : ℕ) : ℝ))⁻¹)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    (fun _ _ ↦ e.toContinuousLinearEquiv.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
  rw [himg, hbeta] at hchg
  simp only [ContinuousLinearMap.det, smul_eq_mul, integral_const_mul] at hchg
  rw [show (e.toContinuousLinearEquiv.toContinuousLinearMap : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) =
      e.toLinearMap from rfl, hdet] at hchg
  have hrew : ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Ioi (0 : ℝ)),
        (A (Fin.last k) + ∑ i : Fin k, t i * A i.castSucc) ^ (-(k + 1 : ℝ)) =
      (A (Fin.last k) ^ ((k + 1 : ℕ) : ℝ))⁻¹ *
        ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Ioi (0 : ℝ)),
          ((1 + ∑ i : Fin k, e t i) ^ ((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_
    have hpos : 0 < 1 + ∑ i : Fin k, e t i := by
      have hnn : 0 ≤ ∑ i : Fin k, e t i :=
        Finset.sum_nonneg fun i _ ↦ le_of_lt (mul_pos (hcpos i) (ht i (Set.mem_univ i)))
      linarith
    have hfac : A (Fin.last k) + ∑ i : Fin k, t i * A i.castSucc =
        A (Fin.last k) * (1 + ∑ i : Fin k, e t i) := by
      rw [mul_add, mul_one, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change t i * A i.castSucc = A (Fin.last k) * (c i * t i)
      simp only [c]; field_simp [ne_of_gt (hA (Fin.last k))]
    rw [hfac, show -(k + 1 : ℝ) = -(((k + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.mul_rpow (le_of_lt (hA (Fin.last k))) (le_of_lt hpos),
      Real.rpow_neg (le_of_lt (hA (Fin.last k))), Real.rpow_neg (le_of_lt hpos)]
  rw [hrew, Fin.prod_univ_castSucc, Finset.prod_inv_distrib]
  have hfac_p : ∏ i : Fin k, c i = (∏ i : Fin k, A i.castSucc) / A (Fin.last k) ^ k := by
    simp only [c, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAk : A (Fin.last k) ^ ((k + 1 : ℕ) : ℝ) = A (Fin.last k) * A (Fin.last k) ^ k := by
    rw [Real.rpow_natCast, pow_succ']
  have hne1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne2 : A (Fin.last k) ≠ 0 := ne_of_gt (hA (Fin.last k))
  have hne3 : ∏ i : Fin k, A i.castSucc ≠ 0 := ne_of_gt (Finset.prod_pos fun i _ ↦ hA i.castSucc)
  rw [hfac_p] at hchg; rw [hAk]; field_simp [hne1, hne2, hne3] at hchg ⊢; linarith

/-- Exact $n$-propagator denominator completion of the square when $\sum_i x_i = 1$. -/
theorem feynman_n_denom_shift {n D : ℕ} (x : Fin n → ℝ) (hx : ∑ i : Fin n, x i = 1)
    (ℓ : EuclideanSpace ℝ (Fin D)) (s : Fin n → EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin n, x i * ‖ℓ + s i‖ ^ 2 =
      ‖ℓ + ∑ i : Fin n, x i • s i‖ ^ 2 +
        (∑ i : Fin n, x i * ‖s i‖ ^ 2 - ‖∑ i : Fin n, x i • s i‖ ^ 2) := by
  have h1 : ∀ i : Fin n, x i * ‖ℓ + s i‖ ^ 2 =
      x i * ‖ℓ‖ ^ 2 + 2 * @inner ℝ _ _ ℓ (x i • s i) + x i * ‖s i‖ ^ 2 :=
    fun i ↦ by rw [norm_add_sq_real, real_inner_smul_right]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hx, one_mul, ← Finset.mul_sum,
    ← inner_sum]
  rw [norm_add_sq_real]; ring

/-- Corrected shift vector $f_{\mathrm{corr}}^\mu(x, q, a) =
-\sum_{i=0}^{n-1}\sum_{j \le i} x_i q_j^\mu + \sum_{j \le \lfloor a/2 \rfloor} q_j^\mu$
(0-indexed $a \in \mathrm{Fin}(2n)$, correcting the sign error on the first sum). -/
def shiftVecCorr {n D : ℕ} (μ : Fin D) (x : Fin n → ℂ) (q : Fin n → Fin D → ℂ)
    (a : Fin (2 * n)) : ℂ :=
  -(∑ i : Fin n, ∑ j : Fin n, if j ≤ i then x i * q j μ else 0) +
    ∑ j : Fin n, if j.val ≤ a.val / 2 then q j μ else 0

theorem shiftVecCorr_def {n D : ℕ} (μ : Fin D) (x : Fin n → ℂ) (q : Fin n → Fin D → ℂ)
    (a : Fin (2 * n)) :
    shiftVecCorr μ x q a =
      -(∑ i : Fin n, ∑ j : Fin n, if j ≤ i then x i * q j μ else 0) +
        ∑ j : Fin n, if j.val ≤ a.val / 2 then q j μ else 0 := by unfold shiftVecCorr; rfl

/-- Shifted vertex momentum identity reproducing $\ell^\mu + f_{\mathrm{corr}}^\mu(x, q, a)$. -/
theorem shiftVecCorr_eq_shifted_momentum {n D : ℕ} (μ : Fin D) (x : Fin n → ℂ)
    (q : Fin n → Fin D → ℂ) (ℓ : Fin D → ℂ) (a : Fin (2 * n)) :
    (ℓ μ - ∑ i : Fin n, ∑ j : Fin n, if j ≤ i then x i * q j μ else 0) +
        (∑ j : Fin n, if j.val ≤ a.val / 2 then q j μ else 0) =
      ℓ μ + shiftVecCorr μ x q a := by rw [shiftVecCorr_def]; ring

/-- Degree-$2n$ and degree-$(2n-2)$ extraction of a shifted $2n$-fold vertex product. -/
theorem vertex_prod_shifted_expansion {m : ℕ} (u v : Fin m → ℂ) :
    ∏ a : Fin m, (u a + v a) =
      (∏ a : Fin m, u a) +
      (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, (∏ a ∈ s, v a) * (∏ c ∈ sᶜ, u c)) +
      (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun s ↦ s.card ≠ 0 ∧ s.card ≠ 2),
        (∏ a ∈ s, v a) * (∏ c ∈ sᶜ, u c)) := by
  have h1 : ∏ a : Fin m, (u a + v a) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, (∏ a ∈ s, v a) * (∏ c ∈ sᶜ, u c) := by
    rw [show (∏ a : Fin m, (u a + v a)) = ∏ a : Fin m, (v a + u a) from
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _, Finset.prod_add]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (Finset.prod_congr
      (by ext c; simp) fun _ _ ↦ rfl)
  rw [h1]
  have hpart : (Finset.univ : Finset (Fin m)).powerset =
      {∅} ∪ (Finset.univ : Finset (Fin m)).powersetCard 2 ∪
        ((Finset.univ : Finset (Fin m)).powerset.filter (fun s ↦ s.card ≠ 0 ∧ s.card ≠ 2)) := by
    ext s; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_powersetCard, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : s.card = 0
    · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
    · by_cases h2 : s.card = 2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h0, h2⟩
  have hd1 : Disjoint ({∅} : Finset (Finset (Fin m)))
      ((Finset.univ : Finset (Fin m)).powersetCard 2) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_powersetCard]; norm_num
  have hd2 : Disjoint ({∅} ∪ (Finset.univ : Finset (Fin m)).powersetCard 2)
      ((Finset.univ : Finset (Fin m)).powerset.filter (fun s ↦ s.card ≠ 0 ∧ s.card ≠ 2)) := by
    rw [Finset.disjoint_left]; intro s hs hsf
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_powersetCard,
      Finset.mem_filter] at hs hsf
    rcases hs with rfl | ⟨_, h2⟩
    · exact hsf.2.1 Finset.card_empty
    · exact hsf.2.2 h2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  simp only [Finset.prod_empty, one_mul, Finset.compl_empty]

/-- UV finiteness of $\mathcal{O}(\ell^{2n-4})$ and lower terms in $\mathcal{I}_n$:
for $n > 2$, $\beta \le n - 2$, and $m^2 \neq 0$, `dimRegMaster d n β mSq` is continuous at
$d = 2$. -/
theorem dimRegMaster_finite_at_two {n β : ℕ} (hn : 2 < n) (hβ : β ≤ n - 2)
    {mSq : ℂ} (hm : mSq ≠ 0) :
    Tendsto (fun d : ℂ ↦ dimRegMaster d n β mSq) (𝓝 2) (𝓝 (dimRegMaster 2 n β mSq)) := by
  have h1 : 0 < ((β : ℂ) + (2 : ℂ) / 2).re := by norm_num; positivity
  have h2 : 0 < ((n : ℂ) - (β : ℂ) - (2 : ℂ) / 2).re := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.re_ofNat]
    have : (β : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (by omega : β + 1 < n)
    linarith
  have h4pi : (4 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 4 * π).ne'
  have hc_cpow : ∀ {z : ℂ} (_ : z ≠ 0) (f : ℂ → ℂ), ContinuousAt f 2 →
      ContinuousAt (fun d : ℂ ↦ z ^ f d) 2 := fun {z} hz f hf ↦ by
    rw [show (fun d ↦ z ^ f d) = fun d ↦ Complex.exp (Complex.log z * f d) from
      funext fun d ↦ Complex.cpow_def_of_ne_zero hz _]
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.fun_mul hf)
  have hcont : ContinuousAt (fun d : ℂ ↦ dimRegMaster d n β mSq) 2 := by
    simp only [dimRegMaster_def, dimRegMasterEuclidean_def]
    have hcG1 : ContinuousAt (fun d : ℂ ↦ Complex.Gamma ((β : ℂ) + d / 2)) 2 :=
      ((Complex.differentiableAt_Gamma ((β : ℂ) + (2 : ℂ) / 2) (fun m h ↦ by
        have := congrArg Complex.re h; simp at this; linarith)).continuousAt).comp_of_eq
        (show ContinuousAt (fun d : ℂ ↦ (β : ℂ) + d / 2) 2 by fun_prop) rfl
    have hcG2 : ContinuousAt (fun d : ℂ ↦ Complex.Gamma ((n : ℂ) - (β : ℂ) - d / 2)) 2 :=
      ((Complex.differentiableAt_Gamma ((n : ℂ) - (β : ℂ) - (2 : ℂ) / 2) (fun m h ↦ by
        have hr := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.re_ofNat,
          Complex.neg_re] at hr h2
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)).continuousAt).comp_of_eq
        (show ContinuousAt (fun d : ℂ ↦ (n : ℂ) - (β : ℂ) - d / 2) 2 by fun_prop) rfl
    have hcG3 : ContinuousAt (fun d : ℂ ↦ Complex.Gamma (d / 2)) 2 :=
      ((Complex.differentiableAt_Gamma ((2 : ℂ) / 2) (fun m h ↦ by
        have := congrArg Complex.re h; simp at this; linarith)).continuousAt).comp_of_eq
        (show ContinuousAt (fun d : ℂ ↦ d / 2) 2 by fun_prop) rfl
    have hden_ne : (4 * (π : ℂ)) ^ ((2 : ℂ) / 2) * Complex.Gamma (n : ℂ) *
        Complex.Gamma ((2 : ℂ) / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero
          (by rw [Complex.cpow_def_of_ne_zero h4pi]; exact Complex.exp_ne_zero _)
        (Complex.Gamma_ne_zero_of_re_pos (by simp; omega)))
        (by rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one]; norm_num)
    have hnum : ContinuousAt (fun d : ℂ ↦
        Complex.Gamma ((β : ℂ) + d / 2) * Complex.Gamma ((n : ℂ) - (β : ℂ) - d / 2)) 2 :=
      hcG1.fun_mul hcG2
    have hden : ContinuousAt (fun d : ℂ ↦
        (4 * (π : ℂ)) ^ (d / 2) * Complex.Gamma (n : ℂ) * Complex.Gamma (d / 2)) 2 :=
      ((hc_cpow h4pi (fun d ↦ d / 2) (by fun_prop)).fun_mul continuousAt_const).fun_mul hcG3
    exact continuousAt_const.fun_mul
      ((ContinuousAt.div hnum hden hden_ne).fun_mul
        (hc_cpow hm (fun d ↦ d / 2 - (n : ℂ) + (β : ℂ)) (by fun_prop)))
  exact hcont.tendsto

/-- Leading $n$-vertex one-loop contribution
$\mathbf{C}_{2n}(d, n, \Delta^2, g^{\mu_1\cdots\mu_{2n}})$. -/
noncomputable def C2n_dimReg (d : ℂ) (n : ℕ) (ΔSq gSym : ℂ) : ℂ :=
  (Complex.Gamma (d / 2) / (2 ^ n * Complex.Gamma (d / 2 + n))) * dimRegMaster d n n ΔSq * gSym

theorem C2n_dimReg_def (d : ℂ) (n : ℕ) (ΔSq gSym : ℂ) :
    C2n_dimReg d n ΔSq gSym =
      (Complex.Gamma (d / 2) / (2 ^ n * Complex.Gamma (d / 2 + n))) *
        dimRegMaster d n n ΔSq * gSym := by unfold C2n_dimReg; rfl

/-- Subleading $n$-vertex one-loop contribution $\mathbf{D}_{2n}(d, n, \Delta^2, \text{fTerm})$. -/
noncomputable def D2n_dimReg (d : ℂ) (n : ℕ) (ΔSq fTerm : ℂ) : ℂ :=
  (Complex.Gamma (d / 2) / (2 ^ (n - 1) * Complex.Gamma (d / 2 + (n - 1 : ℕ)))) *
    dimRegMaster d n (n - 1 : ℕ) ΔSq * fTerm

theorem D2n_dimReg_def (d : ℂ) (n : ℕ) (ΔSq fTerm : ℂ) :
    D2n_dimReg d n ΔSq fTerm =
      (Complex.Gamma (d / 2) / (2 ^ (n - 1) * Complex.Gamma (d / 2 + (n - 1 : ℕ)))) *
        dimRegMaster d n (n - 1 : ℕ) ΔSq * fTerm := by unfold D2n_dimReg; rfl

/-- Simple $1/\epsilon$ pole of $\mathbf{C}_{2n}$ at $d = 2 + 2\varepsilon$. -/
theorem tendsto_mul_C2n {n : ℕ} (hn : 0 < n) {ΔSq : ℂ} (hΔ : ΔSq ≠ 0) (gSym : ℂ) :
    Tendsto (fun ε : ℂ ↦ ε * C2n_dimReg (2 + 2 * ε) n ΔSq gSym) (𝓝[≠] 0)
      (𝓝 ((Complex.I / (2 ^ n * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) * ΔSq * gSym)) := by
  have hev : ∀ᶠ ε : ℂ in 𝓝[≠] 0, 0 < (1 + ε).re :=
    nhdsWithin_le_nhds ((Complex.continuous_re.continuousAt.comp (by fun_prop)).eventually
      (Ioi_mem_nhds (by norm_num)))
  have hGne : Complex.Gamma (n : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; omega)
  have h4pi : (4 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 4 * π).ne'
  have hsign : (-1 : ℂ) ^ ((n : ℂ) + (n : ℂ)) = 1 := by
    rw [show (n : ℂ) + (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, pow_mul]
    norm_num
  have h4p : Tendsto (fun ε : ℂ ↦ (4 * (π : ℂ)) ^ (1 + ε)) (𝓝[≠] 0) (𝓝 (4 * (π : ℂ))) := by
    simpa using tendsto_cpow_add_zero h4pi 1
  have hD1 : Tendsto (fun ε : ℂ ↦ ΔSq ^ (1 + ε)) (𝓝[≠] 0) (𝓝 ΔSq) := by
    simpa using tendsto_cpow_add_zero hΔ 1
  have hlim : Tendsto (fun ε : ℂ ↦
      (Complex.I * (ε * Complex.Gamma (-1 - ε)) /
        ((2 : ℂ) ^ n * (4 * (π : ℂ)) ^ (1 + ε) * Complex.Gamma (n : ℂ))) * (ΔSq ^ (1 + ε) * gSym))
      (𝓝[≠] 0) (𝓝 ((Complex.I * 1 /
        ((2 : ℂ) ^ n * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) * (ΔSq * gSym))) :=
    ((tendsto_const_nhds.mul tendsto_mul_Gamma_neg_one_sub).div
      ((tendsto_const_nhds.mul h4p).mul tendsto_const_nhds)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)) h4pi) hGne)).mul
      (hD1.mul tendsto_const_nhds)
  rw [show (Complex.I * 1 / ((2 : ℂ) ^ n * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) *
      (ΔSq * gSym) =
      (Complex.I / (2 ^ n * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) * ΔSq * gSym by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with ε hpos
  have hpos_n : 0 < (1 + ε + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at hpos ⊢
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [C2n_dimReg_def, dimRegMaster_def, hsign, mul_one, dimRegMasterEuclidean_def,
    show (2 + 2 * ε) / 2 = 1 + ε by ring, show (n : ℂ) + (1 + ε) = 1 + ε + (n : ℂ) by ring,
    show (n : ℂ) - (n : ℂ) - (1 + ε) = -1 - ε by ring,
    show 1 + ε - (n : ℂ) + (n : ℂ) = 1 + ε by ring]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hpos, Complex.Gamma_ne_zero_of_re_pos hpos_n]

/-- Simple $1/\epsilon$ pole of $\mathbf{D}_{2n}$ at $d = 2 + 2\varepsilon$. -/
theorem tendsto_mul_D2n {n : ℕ} (hn : 0 < n) {ΔSq : ℂ} (hΔ : ΔSq ≠ 0) (fTerm : ℂ) :
    Tendsto (fun ε : ℂ ↦ ε * D2n_dimReg (2 + 2 * ε) n ΔSq fTerm) (𝓝[≠] 0)
      (𝓝 ((Complex.I / (2 ^ (n - 1) * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) * fTerm)) := by
  have hev : ∀ᶠ ε : ℂ in 𝓝[≠] 0, 0 < (1 + ε).re :=
    nhdsWithin_le_nhds ((Complex.continuous_re.continuousAt.comp (by fun_prop)).eventually
      (Ioi_mem_nhds (by norm_num)))
  have hGne : Complex.Gamma (n : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; omega)
  have h4pi : (4 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 4 * π).ne'
  have hsign : (-1 : ℂ) ^ ((n : ℂ) + ((n - 1 : ℕ) : ℂ)) = -1 := by
    rw [show (n : ℂ) + ((n - 1 : ℕ) : ℂ) = ((2 * (n - 1) + 1 : ℕ) : ℂ) by
        push_cast; rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]; ring,
      Complex.cpow_natCast, pow_succ, pow_mul]
    norm_num
  have h4p : Tendsto (fun ε : ℂ ↦ (4 * (π : ℂ)) ^ (1 + ε)) (𝓝[≠] 0) (𝓝 (4 * (π : ℂ))) := by
    simpa using tendsto_cpow_add_zero h4pi 1
  have hD0 : Tendsto (fun ε : ℂ ↦ ΔSq ^ ε) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_cpow_add_zero hΔ 0
  have hlim : Tendsto (fun ε : ℂ ↦
      (Complex.I * -1 * (ε * Complex.Gamma (-ε)) /
        ((2 : ℂ) ^ (n - 1) * (4 * (π : ℂ)) ^ (1 + ε) * Complex.Gamma (n : ℂ))) *
        (ΔSq ^ ε * fTerm))
      (𝓝[≠] 0) (𝓝 ((Complex.I * -1 * -1 /
        ((2 : ℂ) ^ (n - 1) * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) * (1 * fTerm))) :=
    ((tendsto_const_nhds.mul tendsto_mul_Gamma_neg).div
      ((tendsto_const_nhds.mul h4p).mul tendsto_const_nhds)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero (n - 1) (by norm_num : (2 : ℂ) ≠ 0)) h4pi) hGne)).mul
      (hD0.mul tendsto_const_nhds)
  rw [show (Complex.I * -1 * -1 / ((2 : ℂ) ^ (n - 1) * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) *
      (1 * fTerm) =
      (Complex.I / (2 ^ (n - 1) * (4 * (π : ℂ)) * Complex.Gamma (n : ℂ))) * fTerm by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with ε hpos
  have hpos_n : 0 < (1 + ε + ((n - 1 : ℕ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at hpos ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  rw [D2n_dimReg_def, dimRegMaster_def, hsign, dimRegMasterEuclidean_def,
    show (2 + 2 * ε) / 2 = 1 + ε by ring,
    show ((n - 1 : ℕ) : ℂ) + (1 + ε) = 1 + ε + ((n - 1 : ℕ) : ℂ) by ring,
    show (n : ℂ) - ((n - 1 : ℕ) : ℂ) - (1 + ε) = -ε by rw [hn1]; ring,
    show 1 + ε - (n : ℂ) + ((n - 1 : ℕ) : ℂ) = ε by rw [hn1]; ring]
  have hG1 := Complex.Gamma_ne_zero_of_re_pos hpos
  have hGn := Complex.Gamma_ne_zero_of_re_pos hpos_n
  have h2ne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4pne : (4 * (π : ℂ)) ^ (1 + ε) ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl h4pi))
  field_simp [hG1, hGn, h2ne, h4pne, hGne]

/-- Exact Feynman denominator identity for $L_{m, 2}$ (correcting the printed sign typos):
$(1 - x)\|\ell_m\|^2 + x\|\ell_m - \ell_{m-1}\|^2 =
\|\ell_m - x \ell_{m-1}\|^2 + x(1 - x)\|\ell_{m-1}\|^2$. -/
theorem feynman_denom_Lm2 {D : ℕ} (ℓm ℓprev : EuclideanSpace ℝ (Fin D)) (x : ℝ) :
    (1 - x) * ‖ℓm‖ ^ 2 + x * ‖ℓm - ℓprev‖ ^ 2 =
      ‖ℓm - x • ℓprev‖ ^ 2 + x * (1 - x) * ‖ℓprev‖ ^ 2 := by
  simpa only [sub_eq_add_neg, smul_neg, norm_neg] using feynman_denom_two ℓm (-ℓprev) x

/-- Even part of the shifted $L_{m, 2}$ numerator under $\ell_m \mapsto \ell_m + x \ell_{m-1}$,
exhibiting all six even tensor structures (including all four $-x(1 - x)$ cross terms). -/
theorem Lm2_shifted_even_numerator {D : ℕ} (ℓm ℓprev : Fin D → ℂ) (x : ℂ) (ν1 τ1 ν0 τ0 : Fin D) :
    (((ℓm ν1 + x * ℓprev ν1) * (ℓm τ1 + x * ℓprev τ1) *
      (ℓm ν0 - (1 - x) * ℓprev ν0) * (ℓm τ0 - (1 - x) * ℓprev τ0)) +
     ((-ℓm ν1 + x * ℓprev ν1) * (-ℓm τ1 + x * ℓprev τ1) *
      (-ℓm ν0 - (1 - x) * ℓprev ν0) * (-ℓm τ0 - (1 - x) * ℓprev τ0))) / 2 =
      ℓm ν1 * ℓm τ1 * ℓm ν0 * ℓm τ0 + x ^ 2 * ℓprev ν1 * ℓprev τ1 * ℓm ν0 * ℓm τ0 +
      (1 - x) ^ 2 * ℓm ν1 * ℓm τ1 * ℓprev ν0 * ℓprev τ0 -
      x * (1 - x) * (ℓm ν1 * ℓprev τ1 * ℓm ν0 * ℓprev τ0 + ℓm ν1 * ℓprev τ1 * ℓprev ν0 * ℓm τ0 +
        ℓprev ν1 * ℓm τ1 * ℓm ν0 * ℓprev τ0 + ℓprev ν1 * ℓm τ1 * ℓprev ν0 * ℓm τ0) +
      x ^ 2 * (1 - x) ^ 2 * ℓprev ν1 * ℓprev τ1 * ℓprev ν0 * ℓprev τ0 := by ring

/-- Single-step $L_{m, 2}$ scaling: evaluating the $\ell_m$ integral via `I2_dimReg`
yields $\Gamma(-d/2)\, (\ell_{m-1}^2)^{d/2}$ times a dimensionless tensor polynomial. -/
theorem Lm2_one_step_scaling {D : ℕ} {d : ℂ} (hd : 0 < d.re) (hd2 : d ≠ 2)
    (g : Fin D → Fin D → ℂ) (ℓprev : Fin D → ℂ) {ℓSq : ℂ} (hℓ : ℓSq ≠ 0)
    (ν1 τ1 ν0 τ0 : Fin D) :
    I2_dimReg d g (fun a ↦ -ℓprev a) ℓSq ν1 ν0 τ1 τ0 =
      Complex.Gamma (-d / 2) * ℓSq ^ (d / 2) *
        ((Complex.I * (-1 : ℂ) ^ (d / 2) / (4 * (4 * (π : ℂ)) ^ (d / 2))) *
          (Complex.Gamma (d / 2 + 1) ^ 2 / Complex.Gamma (d + 2)) *
          ((g ν1 ν0 * g τ1 τ0 + g ν1 τ1 * g ν0 τ0 + g ν1 τ0 * g ν0 τ1) +
           d * ℓSq⁻¹ * (ℓprev ν0 * ℓprev ν1 * g τ0 τ1 + g ν1 τ0 * ℓprev ν0 * ℓprev τ1 +
             g ν0 ν1 * ℓprev τ0 * ℓprev τ1 + g ν0 τ1 * ℓprev ν1 * ℓprev τ0) -
           (d + 2) * ℓSq⁻¹ * (g ν1 τ1 * ℓprev ν0 * ℓprev τ0 + g ν0 τ0 * ℓprev ν1 * ℓprev τ1) +
           d * (d - 2) * ℓSq⁻¹ ^ 2 * (ℓprev ν0 * ℓprev ν1 * ℓprev τ0 * ℓprev τ1))) := by
  rw [I2_dimReg_eq_closed_form hd hd2,
    show ℓSq ^ (d / 2 - 1) = ℓSq ^ (d / 2) * ℓSq⁻¹ by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hℓ]; rfl,
    show ℓSq ^ (d / 2 - 2) = ℓSq ^ (d / 2) * ℓSq⁻¹ ^ 2 by
      rw [sq, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hℓ, ← Complex.cpow_add _ _ hℓ]
      congr 1; ring]
  ring

/-- Inductive $m$-loop two-vertex divergence scaling $\mathfrak{L}_{m, 2} \sim
\Gamma(-d/2)^m (q^2)^{dm/2} \sim (1/\varepsilon)^m q^{2m}$ at $d = 2 + 2\varepsilon$. -/
theorem Lm2_iterated_pole (m : ℕ) {qSq : ℂ} (hq : qSq ≠ 0) :
    Tendsto (fun ε : ℂ ↦
      ε ^ m * (Complex.Gamma (-(2 + 2 * ε) / 2) * qSq ^ ((2 + 2 * ε) / 2)) ^ m)
      (𝓝[≠] 0) (𝓝 (qSq ^ m)) := by
  have h1 : Tendsto (fun ε : ℂ ↦
      ε * (Complex.Gamma (-(2 + 2 * ε) / 2) * qSq ^ ((2 + 2 * ε) / 2))) (𝓝[≠] 0) (𝓝 qSq) := by
    have hq1 : Tendsto (fun ε : ℂ ↦ qSq ^ (1 + ε)) (𝓝[≠] 0) (𝓝 qSq) := by
      simpa using tendsto_cpow_add_zero hq 1
    have hprod := tendsto_mul_Gamma_neg_one_sub.mul hq1
    rw [one_mul] at hprod
    refine hprod.congr fun ε ↦ ?_
    rw [show -(2 + 2 * ε) / 2 = -1 - ε by ring, show (2 + 2 * ε) / 2 = 1 + ε by ring]; ring
  exact (h1.pow m).congr fun ε ↦ mul_pow _ _ _

end Papers.arxiv_2403_18242
