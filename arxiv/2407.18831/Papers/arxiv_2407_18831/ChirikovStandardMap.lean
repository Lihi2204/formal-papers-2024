module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Dynamics.Hamiltonian.StandardMapTorus
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Normalized Chirikov Standard Map: Symplecticity, Fixed Points, and Linearized Stability

This module formalizes the normalized Chirikov Standard Map (CSM) studied in Jiménez López and
García-Garrido (`arXiv:2407.18831`) on `UnitAddCircle × UnitAddCircle`, its planar lift on
`ℝ × ℝ`, and its realization on `EuclideanSpace ℝ (Fin 2)` for discrete Lagrangian descriptors and
the Smaller Alignment Index (SALI). It establishes smooth invertibility and quotient/`2π`-rescaling
bridges, the explicit `2 × 2` Jacobian matrix with unit determinant, preservation of
`TauCeti.stdSymplecticForm`, Haar and Lebesgue measure preservation, inversion symmetry, exact
fixed-point classification on `[0, 1) × [0, 1)` and the two-torus, hyperbolic saddle eigenvalues and
positive Lyapunov exponent at `(0, 0)`, linearly elliptic center stability at `(1 / 2, 0)` for
`0 < K < 4`, and concrete theorems at `K ∈ {0.5, 0.971635, 1.5}`.

## Main declarations

- `csmTorus`, `csmPlanar`, `csmPlanarInv`,
  `csmPlanarHomeomorph`, `csmEuclidean`, `csmEuclideanInv`,
  `csmEuclideanHomeomorph`: torus, planar, and Euclidean CSM realizations and inverses.
- `jacobianCsmPlanar`, `fderiv_csmPlanar_apply`,
  `toMatrix_fderiv_csmPlanar`, `toMatrix_fderiv_csmEuclidean`,
  `det_jacobian_csmPlanar_eq_one`: explicit `2 × 2` Jacobian matrix and unit determinant.
- `stdSymplecticForm_fderiv_csmPlanar`, `fderivCsmPlanarLinearEquiv`,
  `isSymplectomorphism_fderiv_csmPlanar`: preservation of `TauCeti.stdSymplecticForm`.
- `measurePreserving_csmTorus`, `measurePreserving_csmPlanar`,
  `measurePreserving_csmEuclidean`, `csmTorus_neg`, `csmPlanar_neg`:
  Haar/Lebesgue measure preservation and inversion symmetry.
- `csmPlanar_fixedPoint_iff_of_mem_Ico`, `fixedPoints_csmPlanar_inter_Ico_prod`,
  `csmTorus_fixedPoint_iff`: fixed-point classification on `[0, 1) × [0, 1)` and torus.
- `csmOriginEigPlus`, `csmOriginEigMinus`, `csmOriginLyapunovExp`,
  `hasEigenvalue_fderiv_csmPlanar_origin_iff`, `csmOriginLyapunovExp_pos`,
  `abs_trace_jacobianCsmPlanar_half_lt_two`,
  `not_hasEigenvalue_fderiv_csmPlanar_half`: hyperbolic saddle and elliptic center theory.
- `csm_regime_0p5`, `csm_regime_0p971635`, `csm_regime_1p5`,
  `csm_paper_regimes`: concrete stability and measure preservation for
  `K ∈ {0.5, 0.971635, 1.5}`.

## Source correspondence

- `\label{std_map}` (Appendix A): `csmTorus`, `csmPlanar`,
  `csmPlanarInv`, `csmEuclidean`, `csmTorus_coe_eq_csmPlanar`,
  `iterate_csmTorus_coe_eq_csmPlanar`,
  `two_pi_smul_csmPlanar_eq_chirikovStandardMap`, `jacobianCsmPlanar`,
  `det_jacobian_csmPlanar_eq_one`, `stdSymplecticForm_fderiv_csmPlanar`,
  `measurePreserving_csmTorus`, `csmPlanar_fixedPoint_iff_of_mem_Ico`,
  `csmTorus_fixedPoint_iff`, `csmOriginLyapunovExp_pos`,
  `abs_trace_jacobianCsmPlanar_half_lt_two`.
- `\label{PSOS_StdMap_K1p5}`,
  `\label{svm_vs_sali_results_StdMap}` (Sections 2.1 and 3, Appendix A):
  `csm_regime_0p5`, `csm_regime_0p971635`, `csm_regime_1p5`,
  `csm_paper_regimes`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_18831
open Dynamics

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace

/-! ### Torus, planar, and Euclidean realizations of the Chirikov Standard Map -/

section Realizations

/-- The **normalized Chirikov Standard Map** on the unit two-torus `UnitAddCircle × UnitAddCircle`
with nonlinearity parameter `K : ℝ`:
`y_{n+1} = y_n + (K / (2π)) sin(2π x_n) mod 1`, `x_{n+1} = x_n + y_{n+1} mod 1`. -/
noncomputable abbrev csmTorus (K : ℝ) :
    UnitAddCircle × UnitAddCircle → UnitAddCircle × UnitAddCircle :=
  standardMapTorus K

lemma csmTorus_def (K : ℝ) : csmTorus K = standardMapTorus K := rfl

/-- Planar lift of the normalized Chirikov Standard Map on `ℝ × ℝ`:
`(x, y) ↦ (x + y + (K / (2π)) sin(2π x), y + (K / (2π)) sin(2π x))`. -/
noncomputable def csmPlanar (K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1),
    z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1))

lemma csmPlanar_def (K : ℝ) (z : ℝ × ℝ) :
    csmPlanar K z = (z.1 + z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1),
      z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1)) := rfl
@[simp, grind =] lemma csmPlanar_fst (K : ℝ) (z : ℝ × ℝ) :
    (csmPlanar K z).1 = z.1 + z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1) := rfl
@[simp, grind =] lemma csmPlanar_snd (K : ℝ) (z : ℝ × ℝ) :
    (csmPlanar K z).2 = z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1) := rfl
@[simp, grind =] lemma csmPlanar_zero (z : ℝ × ℝ) : csmPlanar 0 z = (z.1 + z.2, z.2) := by
  ext <;> simp only [csmPlanar_fst, csmPlanar_snd, zero_div, zero_mul, add_zero]
@[simp, grind =] lemma csmPlanar_origin (K : ℝ) : csmPlanar K (0, 0) = (0, 0) := by
  ext <;> simp only [csmPlanar_fst, csmPlanar_snd, mul_zero, Real.sin_zero, add_zero]

/-- Explicit inverse of `csmPlanar K` on `ℝ × ℝ`:
`(x', y') ↦ (x' - y', y' - (K / (2π)) sin(2π (x' - y')))`. -/
noncomputable def csmPlanarInv (K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - z.2, z.2 - K / (2 * Real.pi) * Real.sin (2 * Real.pi * (z.1 - z.2)))

lemma csmPlanarInv_def (K : ℝ) (z : ℝ × ℝ) :
    csmPlanarInv K z =
      (z.1 - z.2, z.2 - K / (2 * Real.pi) * Real.sin (2 * Real.pi * (z.1 - z.2))) := rfl
@[simp, grind =] lemma csmPlanarInv_fst (K : ℝ) (z : ℝ × ℝ) : (csmPlanarInv K z).1 = z.1 - z.2 :=
  rfl
@[simp, grind =] lemma csmPlanarInv_snd (K : ℝ) (z : ℝ × ℝ) :
    (csmPlanarInv K z).2 = z.2 - K / (2 * Real.pi) * Real.sin (2 * Real.pi * (z.1 - z.2)) := rfl

/-- Left inverse identity `csmPlanarInv K (csmPlanar K z) = z`. -/
@[simp, grind =] theorem csmPlanarInv_csmPlanar (K : ℝ) (z : ℝ × ℝ) :
    csmPlanarInv K (csmPlanar K z) = z := by
  have hsub : (csmPlanar K z).1 - (csmPlanar K z).2 = z.1 := by
    simp only [csmPlanar_fst, csmPlanar_snd]; ring
  exact Prod.ext hsub (by rw [csmPlanarInv_snd, hsub, csmPlanar_snd, add_sub_cancel_right])

/-- Right inverse identity `csmPlanar K (csmPlanarInv K z) = z`. -/
@[simp, grind =] theorem csmPlanar_csmPlanarInv (K : ℝ) (z : ℝ × ℝ) :
    csmPlanar K (csmPlanarInv K z) = z := by
  ext <;> simp only [csmPlanar_fst, csmPlanar_snd, csmPlanarInv_fst, csmPlanarInv_snd] <;> ring

/-- `csmPlanar K` is bijective on `ℝ × ℝ` for every `K : ℝ`. -/
theorem bijective_csmPlanar (K : ℝ) : Bijective (csmPlanar K) :=
  ⟨LeftInverse.injective (csmPlanarInv_csmPlanar K),
    RightInverse.surjective (csmPlanar_csmPlanarInv K)⟩

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`, including `∞` and `⊤`) of `csmPlanar K`. -/
@[fun_prop] theorem contDiff_csmPlanar {n : WithTop ℕ∞} (K : ℝ) : ContDiff ℝ n (csmPlanar K) := by
  rw [funext (csmPlanar_def K)]; fun_prop

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`, including `∞` and `⊤`) of `csmPlanarInv K`.
-/
@[fun_prop] theorem contDiff_csmPlanarInv {n : WithTop ℕ∞} (K : ℝ) :
    ContDiff ℝ n (csmPlanarInv K) := by rw [funext (csmPlanarInv_def K)]; fun_prop

/-- Differentiability of `csmPlanar K` on `ℝ × ℝ`. -/
@[fun_prop] theorem differentiable_csmPlanar (K : ℝ) : Differentiable ℝ (csmPlanar K) :=
  (contDiff_csmPlanar (n := 1) K).differentiable one_ne_zero

/-- Continuity of `csmPlanar K` on `ℝ × ℝ`. -/
@[fun_prop, continuity] theorem continuous_csmPlanar (K : ℝ) : Continuous (csmPlanar K) :=
  (contDiff_csmPlanar (n := 0) K).continuous

/-- Continuity of `csmPlanarInv K` on `ℝ × ℝ`. -/
@[fun_prop, continuity] theorem continuous_csmPlanarInv (K : ℝ) : Continuous (csmPlanarInv K) :=
  (contDiff_csmPlanarInv (n := 0) K).continuous

/-- Bundled homeomorphism of `ℝ × ℝ` induced by `csmPlanar K` and `csmPlanarInv K`
(a global smooth diffeomorphism via `contDiff_csmPlanar` and `contDiff_csmPlanarInv`). -/
noncomputable def csmPlanarHomeomorph (K : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := csmPlanar K
  invFun := csmPlanarInv K
  left_inv := csmPlanarInv_csmPlanar K
  right_inv := csmPlanar_csmPlanarInv K
  continuous_toFun := continuous_csmPlanar K
  continuous_invFun := continuous_csmPlanarInv K

lemma csmPlanarHomeomorph_def (K : ℝ) : ⇑(csmPlanarHomeomorph K) = csmPlanar K := rfl
@[simp, grind =] lemma csmPlanarHomeomorph_apply (K : ℝ) (z : ℝ × ℝ) :
    csmPlanarHomeomorph K z = csmPlanar K z := rfl
@[simp, grind =] lemma csmPlanarHomeomorph_symm_apply (K : ℝ) (z : ℝ × ℝ) :
    (csmPlanarHomeomorph K).symm z = csmPlanarInv K z := rfl

/-- Quotient bridge between `csmTorus` (`Dynamics.standardMapTorus`) and
`csmPlanar`: projecting `ℝ × ℝ → UnitAddCircle × UnitAddCircle` semiconjugates
`csmPlanar K` onto `csmTorus K`. -/
theorem csmTorus_coe_eq_csmPlanar (K : ℝ) (z : ℝ × ℝ) :
    csmTorus K ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) =
      (((csmPlanar K z).1 : UnitAddCircle), ((csmPlanar K z).2 : UnitAddCircle)) :=
  standardMapTorus_coe K z.1 z.2

/-- Quotient bridge for all forward iterates `(csmTorus K)^[n]` and `(csmPlanar K)^[n]`. -/
theorem iterate_csmTorus_coe_eq_csmPlanar (K : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    (csmTorus K)^[n] ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) =
      ((((csmPlanar K)^[n] z).1 : UnitAddCircle), (((csmPlanar K)^[n] z).2 : UnitAddCircle)) := by
  induction n generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, csmTorus_coe_eq_csmPlanar, ih]

/-- Quotient bridge between `Dynamics.standardMapTorusInv K` and `csmPlanarInv K`. -/
theorem standardMapTorusInv_coe_eq_csmPlanarInv (K : ℝ) (z : ℝ × ℝ) :
    standardMapTorusInv K ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) =
      (((csmPlanarInv K z).1 : UnitAddCircle), ((csmPlanarInv K z).2 : UnitAddCircle)) := by
  apply (standardMapTorusHomeomorph K).injective
  rw [standardMapTorusHomeomorph_apply, standardMapTorus_standardMapTorusInv,
    standardMapTorusHomeomorph_apply, standardMapTorus_coe]
  have h := csmPlanar_csmPlanarInv K z
  rw [show (csmPlanarInv K z).1 + (csmPlanarInv K z).2 +
      K / (2 * Real.pi) * Real.sin (2 * Real.pi * (csmPlanarInv K z).1) = z.1 from
      congrArg Prod.fst h,
    show (csmPlanarInv K z).2 +
      K / (2 * Real.pi) * Real.sin (2 * Real.pi * (csmPlanarInv K z).1) = z.2 from
      congrArg Prod.snd h]

/-- Integer-lattice equivariance of `csmPlanar K` under `(x, y) ↦ (x + m, y + n)`. -/
theorem csmPlanar_add_int (K : ℝ) (z : ℝ × ℝ) (m n : ℤ) :
    csmPlanar K (z.1 + m, z.2 + n) = ((csmPlanar K z).1 + m + n, (csmPlanar K z).2 + n) := by
  have hsin : Real.sin (2 * Real.pi * (z.1 + m)) = Real.sin (2 * Real.pi * z.1) := by
    rw [show 2 * Real.pi * (z.1 + m) = 2 * Real.pi * z.1 + m * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  ext <;> simp only [csmPlanar_fst, csmPlanar_snd, hsin] <;> ring

/-- Linear topological conjugacy via `2π` rescaling between `csmPlanar K` and
`Dynamics.chirikovStandardMap K`: `(2π) • csmPlanar K z = chirikovStandardMap K ((2π) • z)`. -/
theorem two_pi_smul_csmPlanar_eq_chirikovStandardMap (K : ℝ) (z : ℝ × ℝ) :
    (2 * Real.pi) • csmPlanar K z = chirikovStandardMap K ((2 * Real.pi) • z) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, csmPlanar_fst, csmPlanar_snd,
    chirikovStandardMap_fst, chirikovStandardMap_snd] <;> field_simp [h2pi]

/-- Explicit rescaling formula expressing `csmPlanar K` in terms of
`Dynamics.chirikovStandardMap K`. -/
theorem csmPlanar_eq_chirikovStandardMap (K : ℝ) (z : ℝ × ℝ) :
    csmPlanar K z =
      ((chirikovStandardMap K (2 * Real.pi * z.1, 2 * Real.pi * z.2)).1 / (2 * Real.pi),
        (chirikovStandardMap K (2 * Real.pi * z.1, 2 * Real.pi * z.2)).2 / (2 * Real.pi)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  ext <;> simp only [csmPlanar_fst, csmPlanar_snd, chirikovStandardMap_fst,
    chirikovStandardMap_snd] <;> field_simp [h2pi]

private noncomputable def euclideanTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private lemma euclideanTwoEquivProd_apply (z : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoEquivProd z = (z 0, z 1) := rfl

private lemma euclideanTwoEquivProd_symm_apply (w : ℝ × ℝ) :
    euclideanTwoEquivProd.symm w = WithLp.toLp 2 ![w.1, w.2] := by ext i; fin_cases i <;> rfl

/-- Realization of the normalized Chirikov Standard Map on `EuclideanSpace ℝ (Fin 2)`, compatible
with discrete Lagrangian descriptors and SALI on Euclidean phase spaces. -/
noncomputable def csmEuclidean (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0 + z 1 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z 0),
    z 1 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z 0)]

lemma csmEuclidean_def (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclidean K z = WithLp.toLp 2
      ![z 0 + z 1 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z 0),
        z 1 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z 0)] := rfl
@[simp, grind =] lemma csmEuclidean_apply_zero (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclidean K z 0 = z 0 + z 1 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z 0) := rfl
@[simp, grind =] lemma csmEuclidean_apply_one (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclidean K z 1 = z 1 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z 0) := rfl

/-- Explicit inverse of `csmEuclidean K` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def csmEuclideanInv (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0 - z 1,
    z 1 - K / (2 * Real.pi) * Real.sin (2 * Real.pi * (z 0 - z 1))]

lemma csmEuclideanInv_def (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclideanInv K z = WithLp.toLp 2
      ![z 0 - z 1, z 1 - K / (2 * Real.pi) * Real.sin (2 * Real.pi * (z 0 - z 1))] := rfl
@[simp, grind =] lemma csmEuclideanInv_apply_zero (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclideanInv K z 0 = z 0 - z 1 := rfl
@[simp, grind =] lemma csmEuclideanInv_apply_one (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclideanInv K z 1 = z 1 - K / (2 * Real.pi) * Real.sin (2 * Real.pi * (z 0 - z 1)) := rfl

private lemma csmEuclidean_eq_conj (K : ℝ) :
    csmEuclidean K = euclideanTwoEquivProd.symm ∘ csmPlanar K ∘ euclideanTwoEquivProd := by
  ext z i; fin_cases i <;> rfl
private lemma csmEuclideanInv_eq_conj (K : ℝ) :
    csmEuclideanInv K = euclideanTwoEquivProd.symm ∘ csmPlanarInv K ∘ euclideanTwoEquivProd := by
  ext z i; fin_cases i <;> rfl

/-- Coordinate bridge between `csmEuclidean K` and `csmPlanar K`. -/
theorem csmPlanar_pair_eq_csmEuclidean (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmPlanar K (z 0, z 1) = (csmEuclidean K z 0, csmEuclidean K z 1) := rfl

/-- Left inverse identity `csmEuclideanInv K (csmEuclidean K z) = z`. -/
@[simp, grind =] theorem csmEuclideanInv_csmEuclidean (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclideanInv K (csmEuclidean K z) = z := by
  rw [csmEuclidean_eq_conj, csmEuclideanInv_eq_conj]
  simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, csmPlanarInv_csmPlanar,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Right inverse identity `csmEuclidean K (csmEuclideanInv K z) = z`. -/
@[simp, grind =] theorem csmEuclidean_csmEuclideanInv (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclidean K (csmEuclideanInv K z) = z := by
  rw [csmEuclidean_eq_conj, csmEuclideanInv_eq_conj]
  simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, csmPlanar_csmPlanarInv,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`, including `∞` and `⊤`) of `csmEuclidean K`.
-/
@[fun_prop] theorem contDiff_csmEuclidean {n : WithTop ℕ∞} (K : ℝ) :
    ContDiff ℝ n (csmEuclidean K) := by
  rw [csmEuclidean_eq_conj]
  exact euclideanTwoEquivProd.symm.contDiff.comp
    ((contDiff_csmPlanar K).comp euclideanTwoEquivProd.contDiff)

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`, including `∞` and `⊤`) of
`csmEuclideanInv K`. -/
@[fun_prop] theorem contDiff_csmEuclideanInv {n : WithTop ℕ∞} (K : ℝ) :
    ContDiff ℝ n (csmEuclideanInv K) := by
  rw [csmEuclideanInv_eq_conj]
  exact euclideanTwoEquivProd.symm.contDiff.comp
    ((contDiff_csmPlanarInv K).comp euclideanTwoEquivProd.contDiff)

/-- Differentiability of `csmEuclidean K` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem differentiable_csmEuclidean (K : ℝ) : Differentiable ℝ (csmEuclidean K) :=
  (contDiff_csmEuclidean (n := 1) K).differentiable one_ne_zero

/-- Bundled homeomorphism of `EuclideanSpace ℝ (Fin 2)` induced by `csmEuclidean K` and
`csmEuclideanInv K` (a global smooth diffeomorphism via `contDiff_csmEuclidean` and
`contDiff_csmEuclideanInv`). -/
noncomputable def csmEuclideanHomeomorph (K : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := csmEuclidean K
  invFun := csmEuclideanInv K
  left_inv := csmEuclideanInv_csmEuclidean K
  right_inv := csmEuclidean_csmEuclideanInv K
  continuous_toFun := (contDiff_csmEuclidean (n := 0) K).continuous
  continuous_invFun := (contDiff_csmEuclideanInv (n := 0) K).continuous

lemma csmEuclideanHomeomorph_def (K : ℝ) : ⇑(csmEuclideanHomeomorph K) = csmEuclidean K := rfl
@[simp, grind =] lemma csmEuclideanHomeomorph_apply (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    csmEuclideanHomeomorph K z = csmEuclidean K z := rfl
@[simp, grind =] lemma csmEuclideanHomeomorph_symm_apply (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (csmEuclideanHomeomorph K).symm z = csmEuclideanInv K z := rfl

end Realizations

/-! ### Jacobian matrix, symplecticity, area preservation, and inversion symmetry -/

section SymplecticityAndMeasure

/-- Explicit `2 × 2` Jacobian matrix `[[1 + K cos(2π x), 1], [K cos(2π x), 1]]` of
`csmPlanar K` at `z = (x, y) : ℝ × ℝ`. -/
noncomputable def jacobianCsmPlanar (K : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + K * Real.cos (2 * Real.pi * z.1) | 0, 1 => 1
    | 1, 0 => K * Real.cos (2 * Real.pi * z.1) | 1, 1 => 1

lemma jacobianCsmPlanar_def (K : ℝ) (z : ℝ × ℝ) :
    jacobianCsmPlanar K z = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 + K * Real.cos (2 * Real.pi * z.1) | 0, 1 => 1
      | 1, 0 => K * Real.cos (2 * Real.pi * z.1) | 1, 1 => 1 := rfl
@[simp, grind =] lemma jacobianCsmPlanar_zero_zero (K : ℝ) (z : ℝ × ℝ) :
    jacobianCsmPlanar K z 0 0 = 1 + K * Real.cos (2 * Real.pi * z.1) := rfl
@[simp, grind =] lemma jacobianCsmPlanar_zero_one (K : ℝ) (z : ℝ × ℝ) :
    jacobianCsmPlanar K z 0 1 = 1 := rfl
@[simp, grind =] lemma jacobianCsmPlanar_one_zero (K : ℝ) (z : ℝ × ℝ) :
    jacobianCsmPlanar K z 1 0 = K * Real.cos (2 * Real.pi * z.1) := rfl
@[simp, grind =] lemma jacobianCsmPlanar_one_one (K : ℝ) (z : ℝ × ℝ) :
    jacobianCsmPlanar K z 1 1 = 1 := rfl

/-- Exact `HasFDerivAt` formula for `csmPlanar K` at `z : ℝ × ℝ`. -/
theorem hasFDerivAt_csmPlanar (K : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (csmPlanar K)
      (((1 + K * Real.cos (2 * Real.pi * z.1)) • fst ℝ ℝ ℝ + snd ℝ ℝ ℝ).prod
        ((K * Real.cos (2 * Real.pi * z.1)) • fst ℝ ℝ ℝ + snd ℝ ℝ ℝ)) z := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : HasFDerivAt (fun w : ℝ × ℝ ↦ 2 * Real.pi * w.1) ((2 * Real.pi) • fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.const_mul (2 * Real.pi)
  have hsin : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sin (2 * Real.pi * w.1))
      ((Real.cos (2 * Real.pi * z.1) * (2 * Real.pi)) • fst ℝ ℝ ℝ) z := by
    refine ((Real.hasStrictDerivAt_sin (2 * Real.pi * z.1)).hasDerivAt.comp_hasFDerivAt z
      harg).congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [smul_apply, coe_fst', smul_eq_mul]; ring
  have hkick : HasFDerivAt (fun w : ℝ × ℝ ↦ K / (2 * Real.pi) * Real.sin (2 * Real.pi * w.1))
      ((K * Real.cos (2 * Real.pi * z.1)) • fst ℝ ℝ ℝ) z := by
    refine (hsin.const_mul (K / (2 * Real.pi))).congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [smul_apply, coe_fst', smul_eq_mul]; field_simp [h2pi]
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * w.1))
      ((K * Real.cos (2 * Real.pi * z.1)) • fst ℝ ℝ ℝ + snd ℝ ℝ ℝ) z :=
    (hasFDerivAt_snd.add hkick).congr_fderiv (add_comm _ _)
  have hfst : HasFDerivAt
      (fun w : ℝ × ℝ ↦ w.1 + w.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * w.1))
      ((1 + K * Real.cos (2 * Real.pi * z.1)) • fst ℝ ℝ ℝ + snd ℝ ℝ ℝ) z := by
    refine ((hasFDerivAt_fst.add hasFDerivAt_snd).add hkick).congr_fderiv
      (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]; ring
  exact hfst.prodMk hsnd

/-- Pointwise evaluation of `fderiv ℝ (csmPlanar K) z` on `dz : ℝ × ℝ`. -/
@[simp, grind =] theorem fderiv_csmPlanar_apply (K : ℝ) (z dz : ℝ × ℝ) :
    fderiv ℝ (csmPlanar K) z dz =
      ((1 + K * Real.cos (2 * Real.pi * z.1)) * dz.1 + dz.2,
        K * Real.cos (2 * Real.pi * z.1) * dz.1 + dz.2) := by
  rw [(hasFDerivAt_csmPlanar K z).fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]

/-- In the standard coordinate basis of `ℝ × ℝ`, the matrix of `fderiv ℝ (csmPlanar K) z` is
`jacobianCsmPlanar K z`. -/
theorem toMatrix_fderiv_csmPlanar (K : ℝ) (z : ℝ × ℝ) :
    LinearMap.toMatrix
      ((Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ))
      ((Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ))
      (fderiv ℝ (csmPlanar K) z).toLinearMap =
    jacobianCsmPlanar K z := by
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply,
    LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply, ContinuousLinearMap.coe_coe]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, LinearEquiv.finTwoArrow_apply,
      LinearEquiv.finTwoArrow_symm_apply, fderiv_csmPlanar_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_one, mul_zero,
      add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      jacobianCsmPlanar_zero_zero, jacobianCsmPlanar_zero_one, jacobianCsmPlanar_one_zero,
      jacobianCsmPlanar_one_one]

/-- Evaluation of `fderiv ℝ (csmEuclidean K) z` as matrix-vector multiplication by
`jacobianCsmPlanar K (z 0, z 1)`. -/
theorem ofLp_fderiv_csmEuclidean_apply (K : ℝ) (z dz : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (csmEuclidean K) z dz).ofLp =
      (jacobianCsmPlanar K (z 0, z 1)).mulVec dz.ofLp := by
  have hd : HasFDerivAt (csmEuclidean K)
      (euclideanTwoEquivProd.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (csmPlanar K) (euclideanTwoEquivProd z)).comp
          euclideanTwoEquivProd.toContinuousLinearMap)) z := by
    rw [csmEuclidean_eq_conj]
    exact euclideanTwoEquivProd.symm.hasFDerivAt.comp z
      ((differentiable_csmPlanar K (euclideanTwoEquivProd z)).hasFDerivAt.comp z
        euclideanTwoEquivProd.hasFDerivAt)
  rw [hd.fderiv]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, euclideanTwoEquivProd_apply, fderiv_csmPlanar_apply,
      euclideanTwoEquivProd_symm_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobianCsmPlanar_zero_zero,
      jacobianCsmPlanar_zero_one, jacobianCsmPlanar_one_zero, jacobianCsmPlanar_one_one, one_mul]

/-- In the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)`, the matrix of
`fderiv ℝ (csmEuclidean K) z` is `jacobianCsmPlanar K (z 0, z 1)`. -/
theorem toMatrix_fderiv_csmEuclidean (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (csmEuclidean K) z).toLinearMap =
    jacobianCsmPlanar K (z 0, z 1) := by
  ext i j
  rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr,
    ContinuousLinearMap.coe_coe,
    congrFun (ofLp_fderiv_csmEuclidean_apply K z (PiLp.basisFun 2 ℝ (Fin 2) j)) i,
    PiLp.basisFun_apply, PiLp.ofLp_single]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      mul_one, mul_zero, add_zero, zero_add]

/-- The Jacobian matrix `jacobianCsmPlanar K z` has determinant `1` for every `K` and `z`.
-/
@[simp, grind =] theorem det_jacobianCsmPlanar (K : ℝ) (z : ℝ × ℝ) :
    (jacobianCsmPlanar K z).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [jacobianCsmPlanar_zero_zero, jacobianCsmPlanar_one_one, jacobianCsmPlanar_zero_one,
    jacobianCsmPlanar_one_zero]; ring

/-- The `2 × 2` Jacobian matrix of `csmPlanar K` has determinant `1` for all `K, x, y : ℝ`.
-/
theorem det_jacobian_csmPlanar_eq_one (K x y : ℝ) : (jacobianCsmPlanar K (x, y)).det = 1 :=
  det_jacobianCsmPlanar K (x, y)

/-- Basis-free determinant `LinearMap.det (fderiv ℝ (csmPlanar K) z).toLinearMap = 1`. -/
@[simp, grind =] theorem det_fderiv_csmPlanar_eq_one (K : ℝ) (z : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ (csmPlanar K) z).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix ((Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)),
    toMatrix_fderiv_csmPlanar, det_jacobianCsmPlanar]

/-- Basis-free determinant `LinearMap.det (fderiv ℝ (csmEuclidean K) z).toLinearMap = 1`. -/
@[simp, grind =] theorem det_fderiv_csmEuclidean_eq_one (K : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (csmEuclidean K) z).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    toMatrix_fderiv_csmEuclidean, det_jacobianCsmPlanar]

/-- Trace of the Jacobian matrix `jacobianCsmPlanar K z`. -/
@[simp, grind =] theorem trace_jacobianCsmPlanar (K : ℝ) (z : ℝ × ℝ) :
    (jacobianCsmPlanar K z).trace = 2 + K * Real.cos (2 * Real.pi * z.1) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, jacobianCsmPlanar_zero_zero,
    jacobianCsmPlanar_one_one]; ring

/-- Basis-free trace of `fderiv ℝ (csmPlanar K) z`. -/
theorem trace_fderiv_csmPlanar (K : ℝ) (z : ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (csmPlanar K) z).toLinearMap =
      2 + K * Real.cos (2 * Real.pi * z.1) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ
      ((Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)),
    toMatrix_fderiv_csmPlanar, trace_jacobianCsmPlanar]

/-- **Symplecticity of `csmPlanar K`.**
At every phase-space point `z : ℝ × ℝ`, the Fréchet derivative `fderiv ℝ (csmPlanar K) z` preserves
the standard symplectic form `TauCeti.stdSymplecticForm` on `ℝ × ℝ`. -/
@[grind =] theorem stdSymplecticForm_fderiv_csmPlanar (K : ℝ) (z u w : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (fderiv ℝ (csmPlanar K) z u) (fderiv ℝ (csmPlanar K) z w) =
      TauCeti.stdSymplecticForm u w := by
  simp only [TauCeti.stdSymplecticForm_apply, fderiv_csmPlanar_apply, RCLike.inner_apply,
    conj_trivial]; ring

/-- Linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)` induced by `fderiv ℝ (csmPlanar K) z`. -/
noncomputable def fderivCsmPlanarLinearEquiv (K : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toLinearMap := (fderiv ℝ (csmPlanar K) z).toLinearMap
  invFun := fun dw ↦ (dw.1 - dw.2, -K * Real.cos (2 * Real.pi * z.1) * (dw.1 - dw.2) + dw.2)
  left_inv := fun du ↦ by
    change (fun dw : ℝ × ℝ ↦ (dw.1 - dw.2, -K * Real.cos (2 * Real.pi * z.1) * (dw.1 - dw.2) +
      dw.2)) (fderiv ℝ (csmPlanar K) z du) = du
    rw [fderiv_csmPlanar_apply]; ext <;> dsimp only <;> ring
  right_inv := fun dw ↦ by
    change fderiv ℝ (csmPlanar K) z
      (dw.1 - dw.2, -K * Real.cos (2 * Real.pi * z.1) * (dw.1 - dw.2) + dw.2) = dw
    rw [fderiv_csmPlanar_apply]; ext <;> dsimp only <;> ring

lemma fderivCsmPlanarLinearEquiv_def (K : ℝ) (z : ℝ × ℝ) :
    (fderivCsmPlanarLinearEquiv K z).toLinearMap = (fderiv ℝ (csmPlanar K) z).toLinearMap := rfl
@[simp, grind =] lemma fderivCsmPlanarLinearEquiv_apply (K : ℝ) (z u : ℝ × ℝ) :
    fderivCsmPlanarLinearEquiv K z u = fderiv ℝ (csmPlanar K) z u := rfl
@[simp, grind =] lemma fderivCsmPlanarLinearEquiv_symm_apply (K : ℝ) (z dw : ℝ × ℝ) :
    (fderivCsmPlanarLinearEquiv K z).symm dw =
      (dw.1 - dw.2, -K * Real.cos (2 * Real.pi * z.1) * (dw.1 - dw.2) + dw.2) := rfl

/-- The linearized map `fderivCsmPlanarLinearEquiv K z` is a linear symplectomorphism of
`(ℝ × ℝ, TauCeti.stdSymplecticForm)` for every `K : ℝ` and `z : ℝ × ℝ`. -/
theorem isSymplectomorphism_fderiv_csmPlanar (K : ℝ) (z : ℝ × ℝ) :
    TauCeti.SymplecticForm.IsSymplectomorphism (TauCeti.stdSymplecticForm (V := ℝ))
      (TauCeti.stdSymplecticForm (V := ℝ)) (fderivCsmPlanarLinearEquiv K z) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  exact stdSymplecticForm_fderiv_csmPlanar K z

/-- **Haar probability measure preservation of `csmTorus K`**. -/
theorem measurePreserving_csmTorus (K : ℝ) : MeasurePreserving (csmTorus K) volume volume :=
  measurePreserving_standardMapTorus K

/-- **Inversion symmetry of `csmTorus K`** on `UnitAddCircle × UnitAddCircle`. -/
theorem csmTorus_neg (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    csmTorus K (-x.1, -x.2) = (-(csmTorus K x).1, -(csmTorus K x).2) := standardMapTorus_neg K x

/-- Central inversion symmetry `csmPlanar K (-z) = -csmPlanar K z` on `ℝ × ℝ`. -/
@[simp, grind =] theorem csmPlanar_neg (K : ℝ) (z : ℝ × ℝ) : csmPlanar K (-z) = -csmPlanar K z := by
  ext <;> simp only [csmPlanar_fst, csmPlanar_snd, Prod.fst_neg, Prod.snd_neg, mul_neg,
    Real.sin_neg] <;> ring

private lemma measurePreserving_planarKickShear (K : ℝ) :
    MeasurePreserving
      (fun z : ℝ × ℝ ↦ (z.1, z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1)))
      volume volume := by
  let g : ℝ → ℝ := fun x ↦ K / (2 * Real.pi) * Real.sin (2 * Real.pi * x)
  have hg : Measurable g := by fun_prop
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ (z.1, z.2 + g z.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply (hmeas hs),
    Measure.prod_apply hs]
  exact lintegral_congr fun x ↦ (measurePreserving_add_right (volume : Measure ℝ)
    (g x)).measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet

private lemma measurePreserving_planarDriftShear :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)) volume volume := by
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas hs),
    Measure.prod_apply_symm hs]
  exact lintegral_congr fun y ↦ (measurePreserving_add_right (volume : Measure ℝ)
    y).measure_preimage (hs.preimage measurable_prodMk_right).nullMeasurableSet

/-- **Lebesgue area preservation of `csmPlanar K`** on `ℝ × ℝ`. -/
theorem measurePreserving_csmPlanar (K : ℝ) : MeasurePreserving (csmPlanar K) volume volume := by
  have hcomp : csmPlanar K = (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)) ∘
      (fun z : ℝ × ℝ ↦ (z.1, z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1))) := by
    ext z <;> simp only [Function.comp_apply, csmPlanar_fst, csmPlanar_snd, add_assoc]
  rw [hcomp]
  exact measurePreserving_planarDriftShear.comp (measurePreserving_planarKickShear K)

/-- **Lebesgue area preservation of `csmEuclidean K`** on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_csmEuclidean (K : ℝ) :
    MeasurePreserving (csmEuclidean K) volume volume := by
  rw [csmEuclidean_eq_conj]
  exact ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm).comp
    ((measurePreserving_csmPlanar K).comp
      ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))))

end SymplecticityAndMeasure

/-! ### Fixed-point classification, linearized stability, and paper parameter regimes -/

section FixedPointsAndStability

/-- The half-period point `(1 / 2, 0)` is fixed by `csmPlanar K` for every `K : ℝ`. -/
@[grind =] theorem csmPlanar_half_zero (K : ℝ) : csmPlanar K (1 / 2, 0) = (1 / 2, 0) := by
  have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  refine Prod.ext ?_ ?_ <;>
    { simp only [csmPlanar_fst, csmPlanar_snd]; rw [harg, Real.sin_pi]; ring }

/-- Global fixed-point characterization of `csmPlanar K` on `ℝ × ℝ` for `K ≠ 0`:
`csmPlanar K z = z` if and only if `z.2 = 0` and `2 * z.1` is an integer. -/
theorem csmPlanar_fixedPoint_iff {K : ℝ} (hK : K ≠ 0) (z : ℝ × ℝ) :
    csmPlanar K z = z ↔ (∃ k : ℤ, z.1 = (k : ℝ) / 2) ∧ z.2 = 0 := by
  have hKpi : K / (2 * Real.pi) ≠ 0 := div_ne_zero hK (by positivity)
  constructor
  · intro hfix
    have hsnd : z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1) = z.2 :=
      congrArg Prod.snd hfix
    have hkick : K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1) = 0 := by linarith
    have hfst : z.1 + z.2 + K / (2 * Real.pi) * Real.sin (2 * Real.pi * z.1) = z.1 :=
      congrArg Prod.fst hfix
    have hz2 : z.2 = 0 := by linarith
    rcases Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hkick).resolve_left hKpi) with ⟨k, hk⟩
    have hkx : (k : ℝ) = 2 * z.1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    exact ⟨⟨k, by linarith⟩, hz2⟩
  · rintro ⟨⟨k, hk⟩, hz2⟩
    have harg : 2 * Real.pi * ((k : ℝ) / 2) = (k : ℝ) * Real.pi := by ring
    refine Prod.ext ?_ ?_ <;>
      { simp only [csmPlanar_fst, csmPlanar_snd, hk, hz2]; rw [harg, Real.sin_int_mul_pi]; ring }

/-- **Fixed-point classification of `csmPlanar K` for `z.1 ∈ [0, 1)`.**
For every `K ≠ 0` and `z : ℝ × ℝ` with `z.1 ∈ [0, 1)`, `csmPlanar K z = z` holds if and only if
`z = (0, 0)` or `z = (1 / 2, 0)`. -/
theorem csmPlanar_fixedPoint_iff_of_mem_Ico {K : ℝ} (hK : K ≠ 0) {z : ℝ × ℝ}
    (hx : z.1 ∈ Set.Ico (0 : ℝ) 1) :
    csmPlanar K z = z ↔ z = (0, 0) ∨ z = (1 / 2, 0) := by
  rw [csmPlanar_fixedPoint_iff hK]
  constructor
  · rintro ⟨⟨k, hk⟩, hz2⟩
    have hk0 : 0 ≤ k := by exact_mod_cast (by linarith [hx.1] : (0 : ℝ) ≤ (k : ℝ))
    have hk2 : k < 2 := by exact_mod_cast (by linarith [hx.2] : (k : ℝ) < (2 : ℝ))
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · left; refine Prod.ext ?_ hz2; simp only [Int.cast_zero, zero_div] at hk; exact hk
    · right; refine Prod.ext ?_ hz2; simp only [Int.cast_one] at hk; exact hk
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by norm_num⟩, rfl⟩
    · exact ⟨⟨1, by norm_num⟩, rfl⟩

/-- On `[0, 1) × [0, 1)`, the fixed-point set of `csmPlanar K` (`K ≠ 0`) is
`{(0, 0), (1 / 2, 0)}`. -/
theorem fixedPoints_csmPlanar_inter_Ico_prod {K : ℝ} (hK : K ≠ 0) :
    Function.fixedPoints (csmPlanar K) ∩ (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) =
      {(0, 0), (1 / 2, 0)} := by
  ext z
  simp only [Set.mem_inter_iff, Function.mem_fixedPoints, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfix, hx, -⟩; exact (csmPlanar_fixedPoint_iff_of_mem_Ico hK hx).mp hfix
  · rintro (rfl | rfl)
    · exact ⟨csmPlanar_origin K, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩
    · exact ⟨csmPlanar_half_zero K, by norm_num, ⟨le_rfl, zero_lt_one⟩⟩

private lemma eq_zero_of_coe_unitAddCircle_eq_zero_of_abs_lt_one {t : ℝ}
    (hcoe : (t : UnitAddCircle) = 0) (ht : |t| < 1) : t = 0 := by
  have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
  rcases le_or_gt 0 t with hnonneg | hneg
  · rw [← QuotientAddGroup.mk_zero] at hcoe
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hnonneg, by linarith [abs_lt.mp ht]⟩ h0mem).mp hcoe
  · have hneg_coe : ((-t : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.mk_neg, hcoe, neg_zero, QuotientAddGroup.mk_zero]
    linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨by linarith, by linarith [abs_lt.mp ht]⟩
      h0mem).mp hneg_coe]

/-- Both `(0, 0)` and `((1 / 2 : ℝ), 0)` are fixed points of `csmTorus K` for all `K : ℝ`.
-/
theorem csmTorus_fixed_origin_and_half (K : ℝ) :
    csmTorus K (0, 0) = (0, 0) ∧
      csmTorus K (((1 / 2 : ℝ) : UnitAddCircle), 0) = (((1 / 2 : ℝ) : UnitAddCircle), 0) := by
  refine ⟨?_, ?_⟩
  · have h0 := csmTorus_coe_eq_csmPlanar K (0, 0)
    rwa [csmPlanar_origin, QuotientAddGroup.mk_zero] at h0
  · have hh := csmTorus_coe_eq_csmPlanar K (1 / 2, 0)
    rwa [csmPlanar_half_zero, QuotientAddGroup.mk_zero] at hh

/-- **Fixed-point classification of `csmTorus K` on `UnitAddCircle × UnitAddCircle`.**
When `K ≠ 0` and `|K| < 2π` (covering all `0 < K < 4` and `K ∈ {0.5, 0.971635, 1.5}`), the fixed
points of `csmTorus K` on `UnitAddCircle × UnitAddCircle` are `(0, 0)` and `((1 / 2 : ℝ), 0)`. -/
theorem csmTorus_fixedPoint_iff {K : ℝ} (hK0 : K ≠ 0) (hKbd : |K| < 2 * Real.pi)
    (w : UnitAddCircle × UnitAddCircle) :
    csmTorus K w = w ↔ w = (0, 0) ∨ w = (((1 / 2 : ℝ) : UnitAddCircle), 0) := by
  constructor
  · intro hfix
    have hp_eq : w.1 + (csmTorus K w).2 = w.1 := by
      have h1 := congrArg Prod.fst hfix
      rwa [csmTorus_def, standardMapTorus_fst, ← standardMapTorus_snd] at h1
    have hp'_zero : (csmTorus K w).2 = 0 := add_eq_left.mp hp_eq
    have hw2 : w.2 = 0 := (congrArg Prod.snd hfix).symm.trans hp'_zero
    set x : ℝ := unitCoord w.1
    have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := unitCoord_mem_Ico w.1
    have hw_eq : w = ((x : UnitAddCircle), ((0 : ℝ) : UnitAddCircle)) :=
      Prod.ext (coe_unitCoord w.1).symm (by rw [hw2, QuotientAddGroup.mk_zero])
    have hcoe_kick :
        ((K / (2 * Real.pi) * Real.sin (2 * Real.pi * x) : ℝ) : UnitAddCircle) = 0 := by
      have h2 := hp'_zero
      rwa [hw_eq, csmTorus_def, standardMapTorus_coe, zero_add] at h2
    have habs_lt : |K / (2 * Real.pi) * Real.sin (2 * Real.pi * x)| < 1 := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      rw [abs_mul, abs_div, abs_of_pos h2pi_pos]
      calc |K| / (2 * Real.pi) * |Real.sin (2 * Real.pi * x)|
          ≤ |K| / (2 * Real.pi) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = |K| / (2 * Real.pi) := mul_one _
        _ < (2 * Real.pi) / (2 * Real.pi) := by gcongr
        _ = 1 := div_self h2pi_pos.ne'
    have hkick_zero : K / (2 * Real.pi) * Real.sin (2 * Real.pi * x) = 0 :=
      eq_zero_of_coe_unitAddCircle_eq_zero_of_abs_lt_one hcoe_kick habs_lt
    have hplanar_fix : csmPlanar K (x, 0) = (x, 0) := by
      ext <;> simp only [csmPlanar_fst, csmPlanar_snd, hkick_zero, add_zero]
    rcases (csmPlanar_fixedPoint_iff_of_mem_Ico hK0 hx_mem).mp hplanar_fix with h0 | hhalf
    · left; have hx0 : x = 0 := congrArg Prod.fst h0; rw [hw_eq, hx0, QuotientAddGroup.mk_zero]
    · right; have hxh : x = 1 / 2 := congrArg Prod.fst hhalf
      rw [hw_eq, hxh, QuotientAddGroup.mk_zero]
  · rintro (rfl | rfl)
    · exact (csmTorus_fixed_origin_and_half K).1
    · exact (csmTorus_fixed_origin_and_half K).2

/-- Sharpness of `|K| < 2π` in `csmTorus_fixedPoint_iff`: at `K = 2π`, `((1 / 4 : ℝ), 0)`
is an additional rotational fixed point of `csmTorus (2π)` on `UnitAddCircle × UnitAddCircle`. -/
theorem csmTorus_two_pi_fixed_quarter :
    csmTorus (2 * Real.pi) (((1 / 4 : ℝ) : UnitAddCircle), 0) =
      (((1 / 4 : ℝ) : UnitAddCircle), 0) ∧
    (((1 / 4 : ℝ) : UnitAddCircle), (0 : UnitAddCircle)) ≠ (0, 0) ∧
    (((1 / 4 : ℝ) : UnitAddCircle), (0 : UnitAddCircle)) ≠
      (((1 / 2 : ℝ) : UnitAddCircle), 0) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hc := csmTorus_coe_eq_csmPlanar (2 * Real.pi) (1 / 4, 0)
    rw [QuotientAddGroup.mk_zero] at hc; rw [hc]
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    refine Prod.ext ?_ ?_
    · simp only [csmPlanar_fst, add_zero]
      rw [harg, Real.sin_pi_div_two, div_self h2pi, mul_one, QuotientAddGroup.mk_add,
        AddCircle.coe_period, add_zero]
    · simp only [csmPlanar_snd, zero_add]
      rw [harg, Real.sin_pi_div_two, div_self h2pi, mul_one, AddCircle.coe_period]
  · intro h0
    have hfst := congrArg Prod.fst h0
    rw [← QuotientAddGroup.mk_zero, AddCircle.coe_eq_coe_iff_of_mem_Ico
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico 0 (0 + 1))
      (by norm_num : (0 : ℝ) ∈ Set.Ico 0 (0 + 1))] at hfst
    norm_num at hfst
  · intro hhalf
    have hfst := congrArg Prod.fst hhalf
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico 0 (0 + 1))
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 (0 + 1))] at hfst
    norm_num at hfst

/-- Trace of the Jacobian `jacobianCsmPlanar K (0, 0)` at the origin is `2 + K`. -/
@[grind =] theorem trace_jacobianCsmPlanar_origin (K : ℝ) :
    (jacobianCsmPlanar K (0, 0)).trace = 2 + K := by
  rw [trace_jacobianCsmPlanar]; simp only [mul_zero, Real.cos_zero, mul_one]

/-- For `K > 0`, the Jacobian trace at `(0, 0)` strictly exceeds `2`. -/
theorem two_lt_trace_jacobianCsmPlanar_origin {K : ℝ} (hK : 0 < K) :
    2 < (jacobianCsmPlanar K (0, 0)).trace := by rw [trace_jacobianCsmPlanar_origin]; linarith

/-- Unstable (expanding) eigenvalue `(2 + K + √(K² + 4K)) / 2` of `Df(0, 0)`. -/
noncomputable def csmOriginEigPlus (K : ℝ) : ℝ := (2 + K + Real.sqrt (K ^ 2 + 4 * K)) / 2
lemma csmOriginEigPlus_def (K : ℝ) :
    csmOriginEigPlus K = (2 + K + Real.sqrt (K ^ 2 + 4 * K)) / 2 := rfl

/-- Stable (contracting) eigenvalue `(2 + K - √(K² + 4K)) / 2` of `Df(0, 0)`. -/
noncomputable def csmOriginEigMinus (K : ℝ) : ℝ := (2 + K - Real.sqrt (K ^ 2 + 4 * K)) / 2
lemma csmOriginEigMinus_def (K : ℝ) :
    csmOriginEigMinus K = (2 + K - Real.sqrt (K ^ 2 + 4 * K)) / 2 := rfl

/-- Positive Lyapunov exponent `log ((2 + K + √(K² + 4K)) / 2)` at `(0, 0)`. -/
noncomputable def csmOriginLyapunovExp (K : ℝ) : ℝ := Real.log (csmOriginEigPlus K)
lemma csmOriginLyapunovExp_def (K : ℝ) : csmOriginLyapunovExp K = Real.log (csmOriginEigPlus K) :=
  rfl

/-- Sum of the eigenvalues at `(0, 0)` equals the trace `2 + K`. -/
@[simp, grind =] theorem csmOriginEigPlus_add_csmOriginEigMinus (K : ℝ) :
    csmOriginEigPlus K + csmOriginEigMinus K = 2 + K := by
  rw [csmOriginEigPlus_def, csmOriginEigMinus_def]; ring

/-- For `K ≥ 0`, the product of the eigenvalues at `(0, 0)` equals `1`. -/
theorem csmOriginEigPlus_mul_csmOriginEigMinus {K : ℝ} (hK : 0 ≤ K) :
    csmOriginEigPlus K * csmOriginEigMinus K = 1 := by
  have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ K ^ 2 + 4 * K)
  rw [csmOriginEigPlus_def, csmOriginEigMinus_def]; linear_combination -hsq / 4

private lemma fderiv_csmPlanar_origin_hasEigenvector_of_charEq {K μ : ℝ}
    (hchar : μ ^ 2 - (2 + K) * μ + 1 = 0) :
    Module.End.HasEigenvector (fderiv ℝ (csmPlanar K) (0, 0)).toLinearMap μ (1, μ - 1 - K) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)⟩
  change fderiv ℝ (csmPlanar K) (0, 0) (1, μ - 1 - K) = μ • (1, μ - 1 - K)
  rw [fderiv_csmPlanar_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul, mul_zero, Real.cos_zero, mul_one]; ring
  · simp only [Prod.smul_snd, smul_eq_mul, mul_zero, Real.cos_zero, mul_one]
    linear_combination -hchar

private lemma fderiv_csmPlanar_hasEigenvalue_charEq {K x μ : ℝ}
    (hμ : Module.End.HasEigenvalue (fderiv ℝ (csmPlanar K) (x, 0)).toLinearMap μ) :
    μ ^ 2 - (2 + K * Real.cos (2 * Real.pi * x)) * μ + 1 = 0 := by
  rcases hμ.exists_hasEigenvector with ⟨⟨a, b⟩, hv⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  rcases hv with ⟨heq, hne⟩
  change fderiv ℝ (csmPlanar K) (x, 0) (a, b) = μ • (a, b) at heq
  rw [fderiv_csmPlanar_apply] at heq
  set c : ℝ := K * Real.cos (2 * Real.pi * x)
  have h1 : (1 + c) * a + b = μ * a := congrArg Prod.fst heq
  have h2 : c * a + b = μ * b := congrArg Prod.snd heq
  have ha : a ≠ 0 := fun ha0 ↦ by
    subst ha0; have hb0 : b = 0 := by linarith
    exact hne (Prod.ext rfl hb0)
  have hquad_a : (μ ^ 2 - (2 + c) * μ + 1) * a = 0 := by
    have hb : b = (μ - 1 - c) * a := by linarith
    rw [hb] at h2; linear_combination -h2
  exact (mul_eq_zero.mp hquad_a).resolve_right ha

/-- Explicit unstable eigenvector `(1, λ₊ - 1 - K)` of `fderiv ℝ (csmPlanar K) (0, 0)` for `K ≥ 0`.
-/
theorem hasEigenvector_fderiv_csmPlanar_origin_plus {K : ℝ} (hK : 0 ≤ K) :
    Module.End.HasEigenvector (fderiv ℝ (csmPlanar K) (0, 0)).toLinearMap
      (csmOriginEigPlus K) (1, csmOriginEigPlus K - 1 - K) :=
  fderiv_csmPlanar_origin_hasEigenvector_of_charEq (by
    linear_combination -(csmOriginEigPlus_mul_csmOriginEigMinus hK) +
      csmOriginEigPlus K * csmOriginEigPlus_add_csmOriginEigMinus K)

/-- Explicit stable eigenvector `(1, λ₋ - 1 - K)` of `fderiv ℝ (csmPlanar K) (0, 0)` for `K ≥ 0`.
-/
theorem hasEigenvector_fderiv_csmPlanar_origin_minus {K : ℝ} (hK : 0 ≤ K) :
    Module.End.HasEigenvector (fderiv ℝ (csmPlanar K) (0, 0)).toLinearMap
      (csmOriginEigMinus K) (1, csmOriginEigMinus K - 1 - K) :=
  fderiv_csmPlanar_origin_hasEigenvector_of_charEq (by
    linear_combination -(csmOriginEigPlus_mul_csmOriginEigMinus hK) +
      csmOriginEigMinus K * csmOriginEigPlus_add_csmOriginEigMinus K)

/-- Exact classification of the real eigenvalues of `fderiv ℝ (csmPlanar K) (0, 0)` for `K ≥ 0`:
they are precisely `csmOriginEigPlus K` and `csmOriginEigMinus K`. -/
theorem hasEigenvalue_fderiv_csmPlanar_origin_iff {K : ℝ} (hK : 0 ≤ K) (μ : ℝ) :
    Module.End.HasEigenvalue (fderiv ℝ (csmPlanar K) (0, 0)).toLinearMap μ ↔
      μ = csmOriginEigPlus K ∨ μ = csmOriginEigMinus K := by
  constructor
  · intro hμ
    have hquad : μ ^ 2 - (2 + K) * μ + 1 = 0 := by
      have hq := fderiv_csmPlanar_hasEigenvalue_charEq hμ
      simp only [mul_zero, Real.cos_zero, mul_one] at hq; exact hq
    have hfact : (μ - csmOriginEigPlus K) * (μ - csmOriginEigMinus K) = 0 := by
      linear_combination hquad - μ * csmOriginEigPlus_add_csmOriginEigMinus K +
        csmOriginEigPlus_mul_csmOriginEigMinus hK
    exact (mul_eq_zero.mp hfact).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl | rfl)
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (hasEigenvector_fderiv_csmPlanar_origin_plus hK)
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (hasEigenvector_fderiv_csmPlanar_origin_minus hK)

/-- **Hyperbolic saddle inequalities at `(0, 0)` for `K > 0`**:
`0 < csmOriginEigMinus K < 1 < csmOriginEigPlus K`. -/
theorem csmOrigin_hyperbolic_bounds {K : ℝ} (hK : 0 < K) :
    0 < csmOriginEigMinus K ∧ csmOriginEigMinus K < 1 ∧ 1 < csmOriginEigPlus K := by
  have hsqrt_pos : 0 < Real.sqrt (K ^ 2 + 4 * K) := Real.sqrt_pos.mpr (by positivity)
  have hgt_one : 1 < csmOriginEigPlus K := by rw [csmOriginEigPlus_def]; linarith
  have hprod := csmOriginEigPlus_mul_csmOriginEigMinus hK.le
  have hpos_minus : 0 < csmOriginEigMinus K := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ csmOriginEigPlus K) hle]
  exact ⟨hpos_minus, by nlinarith, hgt_one⟩

/-- **Positivity of the Lyapunov exponent at `(0, 0)` for `K > 0`**:
`0 < log ((2 + K + √(K² + 4K)) / 2)`. -/
theorem csmOriginLyapunovExp_pos {K : ℝ} (hK : 0 < K) : 0 < csmOriginLyapunovExp K :=
  Real.log_pos (csmOrigin_hyperbolic_bounds hK).2.2

/-- At `(0, 0)` for `K > 0`, the stable logarithmic multiplier equals `-csmOriginLyapunovExp K < 0`.
-/
theorem log_csmOriginEigMinus_eq_neg {K : ℝ} (hK : 0 < K) :
    Real.log (csmOriginEigMinus K) = -csmOriginLyapunovExp K := by
  have hb := csmOrigin_hyperbolic_bounds hK
  have hlog : Real.log (csmOriginEigPlus K * csmOriginEigMinus K) = 0 := by
    rw [csmOriginEigPlus_mul_csmOriginEigMinus hK.le, Real.log_one]
  rw [Real.log_mul (by linarith [hb.2.2]) hb.1.ne'] at hlog
  rw [csmOriginLyapunovExp_def]; linarith

/-- Trace of the Jacobian `jacobianCsmPlanar K (1 / 2, 0)` at `(1 / 2, 0)` is `2 - K`. -/
@[grind =] theorem trace_jacobianCsmPlanar_half (K : ℝ) :
    (jacobianCsmPlanar K (1 / 2, 0)).trace = 2 - K := by
  rw [trace_jacobianCsmPlanar, Prod.fst, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    Real.cos_pi]; ring

/-- **Linearly elliptic center trace bound at `(1 / 2, 0)`**: for `0 < K < 4`,
`|(jacobianCsmPlanar K (1 / 2, 0)).trace| < 2`. -/
theorem abs_trace_jacobianCsmPlanar_half_lt_two {K : ℝ} (hK0 : 0 < K) (hK4 : K < 4) :
    |(jacobianCsmPlanar K (1 / 2, 0)).trace| < 2 := by
  rw [trace_jacobianCsmPlanar_half, abs_lt]; constructor <;> linarith

/-- Strictly negative characteristic discriminant `trace² - 4 det = K (K - 4) < 0` at `(1 / 2, 0)`
for `0 < K < 4`. -/
theorem charDiscriminant_jacobianCsmPlanar_half_neg {K : ℝ} (hK0 : 0 < K) (hK4 : K < 4) :
    (jacobianCsmPlanar K (1 / 2, 0)).trace ^ 2 -
        4 * (jacobianCsmPlanar K (1 / 2, 0)).det < 0 := by
  rw [trace_jacobianCsmPlanar_half, det_jacobianCsmPlanar]; nlinarith

/-- **Absence of real eigenvalues at the elliptic center `(1 / 2, 0)` for `0 < K < 4`.** -/
theorem not_hasEigenvalue_fderiv_csmPlanar_half {K : ℝ} (hK0 : 0 < K) (hK4 : K < 4) (μ : ℝ) :
    ¬ Module.End.HasEigenvalue (fderiv ℝ (csmPlanar K) (1 / 2, 0)).toLinearMap μ := by
  intro hμ
  have hq := fderiv_csmPlanar_hasEigenvalue_charEq hμ
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at hq
  have hsq : 0 ≤ (μ - (2 - K) / 2) ^ 2 := sq_nonneg _
  have hk : 0 < K * (4 - K) / 4 := by nlinarith
  linarith

/-- Sharpness of `K < 4` at `(1 / 2, 0)`: at the period-doubling threshold `K = 4`, the trace equals
`-2` and `-1` is a real eigenvalue with eigenvector `(1, 2)`. -/
theorem hasEigenvector_fderiv_csmPlanar_half_at_four :
    (jacobianCsmPlanar 4 (1 / 2, 0)).trace = -2 ∧
      Module.End.HasEigenvector (fderiv ℝ (csmPlanar 4) (1 / 2, 0)).toLinearMap (-1) (1, 2) := by
  refine ⟨by rw [trace_jacobianCsmPlanar_half]; norm_num, ?_⟩
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)⟩
  change fderiv ℝ (csmPlanar 4) (1 / 2, 0) (1, 2) = (-1 : ℝ) • (1, 2)
  rw [fderiv_csmPlanar_apply, Prod.fst, Prod.snd, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    Real.cos_pi]
  ext <;> norm_num

/-- Unified dynamical, symplectic, measure-preserving, and fixed-point stability theorem for any
parameter `K` in the regime `0 < K < 4`. -/
theorem csm_elliptic_hyperbolic_regime {K : ℝ} (hK0 : 0 < K) (hK4 : K < 4) :
    MeasurePreserving (csmTorus K) volume volume ∧
      (∀ z : ℝ × ℝ, (jacobianCsmPlanar K z).det = 1) ∧
      (∀ z u w : ℝ × ℝ,
        TauCeti.stdSymplecticForm (fderiv ℝ (csmPlanar K) z u) (fderiv ℝ (csmPlanar K) z w) =
          TauCeti.stdSymplecticForm u w) ∧
      (∀ w : UnitAddCircle × UnitAddCircle,
        csmTorus K w = w ↔ w = (0, 0) ∨ w = (((1 / 2 : ℝ) : UnitAddCircle), 0)) ∧
      0 < csmOriginLyapunovExp K ∧
      |(jacobianCsmPlanar K (1 / 2, 0)).trace| < 2 ∧
      ∀ μ : ℝ, ¬ Module.End.HasEigenvalue (fderiv ℝ (csmPlanar K) (1 / 2, 0)).toLinearMap μ := by
  have hKbd : |K| < 2 * Real.pi := by rw [abs_of_pos hK0]; linarith [Real.two_le_pi]
  exact ⟨measurePreserving_csmTorus K, det_jacobianCsmPlanar K,
    stdSymplecticForm_fderiv_csmPlanar K, csmTorus_fixedPoint_iff hK0.ne' hKbd,
    csmOriginLyapunovExp_pos hK0, abs_trace_jacobianCsmPlanar_half_lt_two hK0 hK4,
    not_hasEigenvalue_fderiv_csmPlanar_half hK0 hK4⟩

/-- Concrete dynamical regime for the subcritical parameter `K = 0.5`: Haar measure preservation,
unit Jacobian, torus fixed points `(0, 0)` and `(1 / 2, 0)`, positive Lyapunov exponent at `(0, 0)`,
and linearly elliptic center (`|trace| < 2`, no real eigenvalues) at `(1 / 2, 0)`. -/
theorem csm_regime_0p5 :
    MeasurePreserving (csmTorus 0.5) volume volume ∧
      (∀ z : ℝ × ℝ, (jacobianCsmPlanar 0.5 z).det = 1) ∧
      (∀ w : UnitAddCircle × UnitAddCircle,
        csmTorus 0.5 w = w ↔ w = (0, 0) ∨ w = (((1 / 2 : ℝ) : UnitAddCircle), 0)) ∧
      0 < csmOriginLyapunovExp 0.5 ∧ |(jacobianCsmPlanar 0.5 (1 / 2, 0)).trace| < 2 ∧
      ∀ μ : ℝ, ¬ Module.End.HasEigenvalue (fderiv ℝ (csmPlanar 0.5) (1 / 2, 0)).toLinearMap μ := by
  have h := csm_elliptic_hyperbolic_regime (K := (0.5 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Concrete dynamical regime for Greene's critical parameter `K = 0.971635`: Haar measure
preservation, unit Jacobian, torus fixed points `(0, 0)` and `(1 / 2, 0)`, positive Lyapunov
exponent at `(0, 0)`, and linearly elliptic center at `(1 / 2, 0)`. -/
theorem csm_regime_0p971635 :
    MeasurePreserving (csmTorus 0.971635) volume volume ∧
      (∀ z : ℝ × ℝ, (jacobianCsmPlanar 0.971635 z).det = 1) ∧
      (∀ w : UnitAddCircle × UnitAddCircle,
        csmTorus 0.971635 w = w ↔ w = (0, 0) ∨ w = (((1 / 2 : ℝ) : UnitAddCircle), 0)) ∧
      0 < csmOriginLyapunovExp 0.971635 ∧ |(jacobianCsmPlanar 0.971635 (1 / 2, 0)).trace| < 2 ∧
      ∀ μ : ℝ,
        ¬ Module.End.HasEigenvalue (fderiv ℝ (csmPlanar 0.971635) (1 / 2, 0)).toLinearMap μ := by
  have h := csm_elliptic_hyperbolic_regime (K := (0.971635 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Concrete dynamical regime for the supercritical parameter `K = 1.5`: Haar measure preservation,
unit Jacobian, torus fixed points `(0, 0)` and `(1 / 2, 0)`, positive Lyapunov exponent at `(0, 0)`,
and linearly elliptic center (`|trace| < 2`, no real eigenvalues) at `(1 / 2, 0)`. -/
theorem csm_regime_1p5 :
    MeasurePreserving (csmTorus 1.5) volume volume ∧
      (∀ z : ℝ × ℝ, (jacobianCsmPlanar 1.5 z).det = 1) ∧
      (∀ w : UnitAddCircle × UnitAddCircle,
        csmTorus 1.5 w = w ↔ w = (0, 0) ∨ w = (((1 / 2 : ℝ) : UnitAddCircle), 0)) ∧
      0 < csmOriginLyapunovExp 1.5 ∧ |(jacobianCsmPlanar 1.5 (1 / 2, 0)).trace| < 2 ∧
      ∀ μ : ℝ, ¬ Module.End.HasEigenvalue (fderiv ℝ (csmPlanar 1.5) (1 / 2, 0)).toLinearMap μ := by
  have h := csm_elliptic_hyperbolic_regime (K := (1.5 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- All three simulated parameters `K ∈ {0.5, 0.971635, 1.5}` lie in `0 < K < 4`, so `(0, 0)` is
hyperbolic with positive Lyapunov exponent while `(1 / 2, 0)` is linearly elliptic (`|trace| < 2`).
-/
theorem csm_paper_regimes {K : ℝ} (hK : K ∈ ({(0.5 : ℝ), 0.971635, 1.5} : Set ℝ)) :
    0 < K ∧ K < 4 ∧ MeasurePreserving (csmTorus K) volume volume ∧
      (∀ z : ℝ × ℝ, (jacobianCsmPlanar K z).det = 1) ∧
      0 < csmOriginLyapunovExp K ∧ |(jacobianCsmPlanar K (1 / 2, 0)).trace| < 2 := by
  have hbounds : 0 < K ∧ K < 4 := by rcases hK with rfl | rfl | rfl <;> constructor <;> norm_num
  have h := csm_elliptic_hyperbolic_regime hbounds.1 hbounds.2
  exact ⟨hbounds.1, hbounds.2, h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end FixedPointsAndStability

end Papers.arxiv_2407_18831
