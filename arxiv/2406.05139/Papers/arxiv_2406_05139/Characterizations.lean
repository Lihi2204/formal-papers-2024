module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2406_05139.FundamentalForms
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator

/-!
# Shape Operators and Curvature Characterizations of Betchov–Da Rios Soliton Surfaces

This module formalizes under standard Lean axioms the orthonormal tangent bases, shape-operator
matrices, Gaussian curvature and flatness characterization, mean curvature vector and minimality
characterization, and Gaussian torsion and semi-umbilicity characterization for Betchov–Da Rios
soliton surfaces in $\mathbb{R}^4$ equipped with the extended Darboux frame field of the second
kind (`ED²`-frame), corresponding to the second part of Section 3 of Ahmet Kazan and Mustafa
Altın, arXiv:2406.05139v1:

1. **Orthonormal tangent bases and `TauCeti.shapeOperator` bridges**: parameter-space vectors
   `tangentBasisU`, `tangentBasisD`, and `tangentBasisPos`, induced orthonormal bases of
   $\mathrm{im}(d\Omega_p)$, shape-operator matrix entries $h_{ij}^k$, matrices $A_E, A_N$, and
   canonical determinant and trace bridges to `TauCeti.shapeOperator S.Ω p (S.E p)` and
   `TauCeti.shapeOperator S.Ω p (S.N p)`.
2. **Gaussian curvature and flatness**: `gaussianCurvature`, curvature-jet and $a_{34}$ formulas,
   `IsFlatAt`, `IsFlat`, and the flatness equivalence $a_{34} = \kappa_n \tau_g^1 (\kappa_g^2)^2$.
3. **Mean curvature vector and minimality**: `meanCurvatureVec` defined from
   `TauCeti.meanCurvatureVector`, trace decomposition, curvature-jet and $(a_{23}, a_{34})$
   formulas, equivalence with `TauCeti.IsMinimalAt`, and the minimality characterization
   $a_{23} = 0 \land a_{34} = -\kappa_n^3 \tau_g^1$.
4. **Gaussian torsion and semi-umbilicity**: `gaussianTorsion`, equality with `ganchevH`, sharp
   $|\tau_g^1|$ and $\tau_g^1 > 0$ formulas, `IsSemiUmbilicAt`, `IsSemiUmbilic`, and the
   unconditional semi-umbilicity characterization
   $a_{34} \kappa_g^2 = \kappa_n^3 \tau_g^1 \kappa_g^2$.

## Main declarations

* `Papers.arxiv_2406_05139.tangentBasisU`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.tangentBasisD`, `tangentBasisPos`,
  `tangentOrthonormalBasis`, `h11_1`..`h22_2`, `shapeMatrixE`, `shapeMatrixN`,
  `det_shapeOperator_E`, `det_shapeOperator_N`, `trace_shapeOperator_E`, `trace_shapeOperator_N`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.gaussianCurvature`, `gaussianCurvature_eq`,
  `gaussianCurvature_eq_a34`, `IsFlatAt`, `IsFlat`, `isFlatAt_iff_a34`, `isFlat_iff_a34`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.meanCurvatureVec`, `meanCurvatureVec_eq`,
  `meanCurvatureVec_eq_a23_a34`, `IsMinimalAt`, `IsMinimal`, `isMinimalAt_iff_tauCeti`,
  `isMinimalAt_iff_a23_a34`, `isMinimal_iff_a23_a34`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.gaussianTorsion`,
  `gaussianTorsion_eq_ganchevH`, `gaussianTorsion_eq`, `gaussianTorsion_eq_of_tg1_pos`,
  `gaussianTorsion_eq_a34`, `IsSemiUmbilicAt`, `IsSemiUmbilic`, `isSemiUmbilicAt_iff_a34`,
  `isSemiUmbilic_iff_a34`.

## Source correspondence

* Section 3 (lines 1053–1304 of `arXiv:2406.05139v1`): Eqs. `(3.11)`–`(3.12)` (`h11_1_eq`..
  `h22_2_eq`, `shapeMatrixE`, `shapeMatrixN`, `det_shapeOperator_E`, `det_shapeOperator_N`,
  `trace_shapeOperator_E`, `trace_shapeOperator_N`); Subsection 3.1, Theorems 3–4 and Eqs.
  `(3.12)`–`(3.13)` (`gaussianCurvature_eq`, `gaussianCurvature_eq_a34`, `isFlatAt_iff_a34`,
  `isFlat_iff_a34`); Subsection 3.2, Theorems 5–6 and Eqs. `(3.14)`–`(3.15)`
  (`meanCurvatureVec_eq`, `meanCurvatureVec_eq_a23_a34`, `isMinimalAt_iff_a23_a34`,
  `isMinimal_iff_a23_a34`); Subsection 3.3, Theorems 7–8 and Eqs. `(3.16)`–`(3.18)`
  (`gaussianTorsion_eq`, `gaussianTorsion_eq_of_tg1_pos`, `gaussianTorsion_eq_a34`,
  `isSemiUmbilicAt_iff_a34`, `isSemiUmbilic_iff_a34`).

## Formalization Notes

* In Eq. `(3.16)` (`K_N = \dots / \mathcal{W}^3`), the positive area element
  $\mathcal{W} = \kappa_n^2 |\tau_g^1|$ gives
  $\mathcal{W}^3 = \kappa_n^6 \tau_g^{1\,2} |\tau_g^1|$, so $K_N$ carries $\kappa_n^3 |\tau_g^1|$
  in the denominator (`gaussianTorsion_eq`, `gaussianTorsion_eq_a34`) and specializes to Eqs.
  `(3.17)`–`(3.18)` when $\tau_g^1 > 0$ (`gaussianTorsion_eq_of_tg1_pos`,
  `gaussianTorsion_eq_a34_of_tg1_pos`). Because $\kappa_n^2 |\tau_g^1| \ne 0$ for all
  $\tau_g^1 \ne 0$, Theorem 8 (`isSemiUmbilicAt_iff_a34`, `isSemiUmbilic_iff_a34`) holds
  unconditionally on `domain`. See `README.md#formalization-notes`. -/

public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace Topology

noncomputable section
namespace Papers.arxiv_2406_05139

/-- First unit tangent parameter vector `coordE0 = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`, pushed
forward by $d\Omega_p$ to $T(p)$. -/
def tangentBasisU : EuclideanSpace ℝ (Fin 2) := coordE0

/-- Defining identity for `tangentBasisU`. -/
theorem tangentBasisU_def : tangentBasisU = coordE0 := by rfl

@[simp, grind =] theorem tangentBasisU_zero : tangentBasisU 0 = 1 := by
  simp [tangentBasisU_def, coordE0_def]
@[simp, grind =] theorem tangentBasisU_one : tangentBasisU 1 = 0 := by
  simp [tangentBasisU_def, coordE0_def]

namespace BetchovDaRiosED2Surface

/-! ### 1. Orthonormal Tangent Bases, `TauCeti.shapeOperator` Bridge, and Shape Matrices -/

section ShapeOperators
variable (S : BetchovDaRiosED2Surface)

/-- Second orthonormal tangent parameter vector $(\kappa_n^2 \tau_g^1)^{-1} e_1$, pushed forward
by $d\Omega_p$ to $D(p)$. -/
def tangentBasisD (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (S.kn p ^ 2 * S.tg1 p)⁻¹ • coordE1

/-- Positively-oriented orthonormal tangent parameter vector $\mathcal{W}(p)^{-1} e_1$, pushed
forward by $d\Omega_p$ to $(\tau_g^1(p) / |\tau_g^1(p)|) D(p)$. -/
def tangentBasisPos (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (S.areaElement p)⁻¹ • coordE1

/-- Shape-operator coefficient $h_{11}^1 = c_{11}^1 / g_{11}$ along $E$. -/
def h11_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := S.c11_1 p / S.g11 p
/-- Shape-operator coefficient $h_{11}^2 = c_{11}^2 / g_{11}$ along $N$. -/
def h11_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := S.c11_2 p / S.g11 p
/-- Shape-operator off-diagonal coefficient $h_{12}^1$ along $E$ in the `(T, D)` tangent frame. -/
def h12_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.c12_1 p - S.g12 p / S.g11 p * S.c11_1 p) / (S.kn p ^ 2 * S.tg1 p)
/-- Shape-operator off-diagonal coefficient $h_{12}^2$ along $N$ in the `(T, D)` tangent frame. -/
def h12_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.c12_2 p - S.g12 p / S.g11 p * S.c11_2 p) / (S.kn p ^ 2 * S.tg1 p)
/-- Shape-operator coefficient $h_{22}^1$ along $E$. -/
def h22_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.g11 p * S.c22_1 p - 2 * S.g12 p * S.c12_1 p + S.g12 p ^ 2 / S.g11 p * S.c11_1 p) /
    S.areaElement p ^ 2
/-- Shape-operator coefficient $h_{22}^2$ along $N$. -/
def h22_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.g11 p * S.c22_2 p - 2 * S.g12 p * S.c12_2 p + S.g12 p ^ 2 / S.g11 p * S.c11_2 p) /
    S.areaElement p ^ 2

/-- Positively-oriented off-diagonal shape coefficient along $E$ normalized by `areaElement`. -/
def h12Pos_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.c12_1 p - S.g12 p / S.g11 p * S.c11_1 p) / S.areaElement p
/-- Positively-oriented off-diagonal shape coefficient along $N$ normalized by `areaElement`. -/
def h12Pos_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.c12_2 p - S.g12 p / S.g11 p * S.c11_2 p) / S.areaElement p

/-- Symmetric $2 \times 2$ shape matrix $A_E$ in the `(T, D)` orthonormal tangent frame. -/
def shapeMatrixE (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![S.h11_1 p, S.h12_1 p], ![S.h12_1 p, S.h22_1 p]]
/-- Symmetric $2 \times 2$ shape matrix $A_N$ in the `(T, D)` orthonormal tangent frame. -/
def shapeMatrixN (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![S.h11_2 p, S.h12_2 p], ![S.h12_2 p, S.h22_2 p]]
/-- Symmetric $2 \times 2$ shape matrix along $E$ in `(tangentBasisU, tangentBasisPos)`. -/
def shapeMatrixPosE (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![S.h11_1 p, S.h12Pos_1 p], ![S.h12Pos_1 p, S.h22_1 p]]
/-- Symmetric $2 \times 2$ shape matrix along $N$ in `(tangentBasisU, tangentBasisPos)`. -/
def shapeMatrixPosN (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![S.h11_2 p, S.h12Pos_2 p], ![S.h12Pos_2 p, S.h22_2 p]]

section ShapeDefs
variable (p : EuclideanSpace ℝ (Fin 2))
theorem tangentBasisD_def : S.tangentBasisD p = (S.kn p ^ 2 * S.tg1 p)⁻¹ • coordE1 := by rfl
theorem tangentBasisPos_def : S.tangentBasisPos p = (S.areaElement p)⁻¹ • coordE1 := by rfl
@[simp, grind =] theorem tangentBasisD_zero : S.tangentBasisD p 0 = 0 := by
  simp [tangentBasisD_def, coordE1_def]
@[simp, grind =] theorem tangentBasisD_one :
    S.tangentBasisD p 1 = (S.kn p ^ 2 * S.tg1 p)⁻¹ := by simp [tangentBasisD_def, coordE1_def]
@[simp, grind =] theorem tangentBasisPos_zero : S.tangentBasisPos p 0 = 0 := by
  simp [tangentBasisPos_def, coordE1_def]
@[simp, grind =] theorem tangentBasisPos_one :
    S.tangentBasisPos p 1 = (S.areaElement p)⁻¹ := by simp [tangentBasisPos_def, coordE1_def]
theorem h11_1_def : S.h11_1 p = S.c11_1 p / S.g11 p := by rfl
theorem h11_2_def : S.h11_2 p = S.c11_2 p / S.g11 p := by rfl
theorem h12_1_def :
    S.h12_1 p = (S.c12_1 p - S.g12 p / S.g11 p * S.c11_1 p) / (S.kn p ^ 2 * S.tg1 p) := by rfl
theorem h12_2_def :
    S.h12_2 p = (S.c12_2 p - S.g12 p / S.g11 p * S.c11_2 p) / (S.kn p ^ 2 * S.tg1 p) := by rfl
theorem h22_1_def : S.h22_1 p =
    (S.g11 p * S.c22_1 p - 2 * S.g12 p * S.c12_1 p + S.g12 p ^ 2 / S.g11 p * S.c11_1 p) /
      S.areaElement p ^ 2 := by rfl
theorem h22_2_def : S.h22_2 p =
    (S.g11 p * S.c22_2 p - 2 * S.g12 p * S.c12_2 p + S.g12 p ^ 2 / S.g11 p * S.c11_2 p) /
      S.areaElement p ^ 2 := by rfl
theorem h12Pos_1_def :
    S.h12Pos_1 p = (S.c12_1 p - S.g12 p / S.g11 p * S.c11_1 p) / S.areaElement p := by rfl
theorem h12Pos_2_def :
    S.h12Pos_2 p = (S.c12_2 p - S.g12 p / S.g11 p * S.c11_2 p) / S.areaElement p := by rfl
theorem shapeMatrixE_def :
    S.shapeMatrixE p = ![![S.h11_1 p, S.h12_1 p], ![S.h12_1 p, S.h22_1 p]] := by rfl
theorem shapeMatrixN_def :
    S.shapeMatrixN p = ![![S.h11_2 p, S.h12_2 p], ![S.h12_2 p, S.h22_2 p]] := by rfl
theorem shapeMatrixPosE_def :
    S.shapeMatrixPosE p = ![![S.h11_1 p, S.h12Pos_1 p], ![S.h12Pos_1 p, S.h22_1 p]] := by rfl
theorem shapeMatrixPosN_def :
    S.shapeMatrixPosN p = ![![S.h11_2 p, S.h12Pos_2 p], ![S.h12Pos_2 p, S.h22_2 p]] := by rfl
@[simp, grind =] theorem shapeMatrixE_zero_zero : S.shapeMatrixE p 0 0 = S.h11_1 p := by rfl
@[simp, grind =] theorem shapeMatrixE_zero_one : S.shapeMatrixE p 0 1 = S.h12_1 p := by rfl
@[simp, grind =] theorem shapeMatrixE_one_zero : S.shapeMatrixE p 1 0 = S.h12_1 p := by rfl
@[simp, grind =] theorem shapeMatrixE_one_one : S.shapeMatrixE p 1 1 = S.h22_1 p := by rfl
@[simp, grind =] theorem shapeMatrixN_zero_zero : S.shapeMatrixN p 0 0 = S.h11_2 p := by rfl
@[simp, grind =] theorem shapeMatrixN_zero_one : S.shapeMatrixN p 0 1 = S.h12_2 p := by rfl
@[simp, grind =] theorem shapeMatrixN_one_zero : S.shapeMatrixN p 1 0 = S.h12_2 p := by rfl
@[simp, grind =] theorem shapeMatrixN_one_one : S.shapeMatrixN p 1 1 = S.h22_2 p := by rfl
@[simp, grind =] theorem shapeMatrixPosE_zero_zero : S.shapeMatrixPosE p 0 0 = S.h11_1 p := by rfl
@[simp, grind =] theorem shapeMatrixPosE_zero_one :
    S.shapeMatrixPosE p 0 1 = S.h12Pos_1 p := by rfl
@[simp, grind =] theorem shapeMatrixPosE_one_zero :
    S.shapeMatrixPosE p 1 0 = S.h12Pos_1 p := by rfl
@[simp, grind =] theorem shapeMatrixPosE_one_one : S.shapeMatrixPosE p 1 1 = S.h22_1 p := by rfl
@[simp, grind =] theorem shapeMatrixPosN_zero_zero : S.shapeMatrixPosN p 0 0 = S.h11_2 p := by rfl
@[simp, grind =] theorem shapeMatrixPosN_zero_one :
    S.shapeMatrixPosN p 0 1 = S.h12Pos_2 p := by rfl
@[simp, grind =] theorem shapeMatrixPosN_one_zero :
    S.shapeMatrixPosN p 1 0 = S.h12Pos_2 p := by rfl
@[simp, grind =] theorem shapeMatrixPosN_one_one : S.shapeMatrixPosN p 1 1 = S.h22_2 p := by rfl
end ShapeDefs

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Pushforward and orthonormality properties of `tangentBasisU`, `tangentBasisD`, and
`tangentBasisPos` on `domain`. -/
theorem fderiv_omega_tangentBasisU (hp : p ∈ S.domain) :
    fderiv ℝ S.Ω p tangentBasisU = S.T p := S.fderiv_omega_coordE0 hp
theorem fderiv_omega_tangentBasisD (hp : p ∈ S.domain) :
    fderiv ℝ S.Ω p (S.tangentBasisD p) = S.D p := by
  rw [tangentBasisD_def, map_smul, S.fderiv_omega_coordE1 hp,
    inv_smul_smul₀ (S.kn_sq_mul_tg1_ne_zero hp)]
theorem fderiv_omega_tangentBasisPos (hp : p ∈ S.domain) :
    fderiv ℝ S.Ω p (S.tangentBasisPos p) = (S.tg1 p / |S.tg1 p|) • S.D p := by
  have hkn0 := S.kn_ne_zero hp
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [tangentBasisPos_def, map_smul, S.fderiv_omega_coordE1 hp, S.areaElement_eq hp, smul_smul]
  congr 1; field_simp [hkn0, htg_abs]
theorem norm_fderiv_omega_tangentBasisU (hp : p ∈ S.domain) :
    ‖fderiv ℝ S.Ω p tangentBasisU‖ = 1 := by rw [S.fderiv_omega_tangentBasisU hp, S.unit_T' hp]
theorem norm_fderiv_omega_tangentBasisD (hp : p ∈ S.domain) :
    ‖fderiv ℝ S.Ω p (S.tangentBasisD p)‖ = 1 := by
  rw [S.fderiv_omega_tangentBasisD hp, S.unit_D' hp]
theorem inner_fderiv_omega_tangentBasisU_tangentBasisD (hp : p ∈ S.domain) :
    ⟪fderiv ℝ S.Ω p tangentBasisU, fderiv ℝ S.Ω p (S.tangentBasisD p)⟫ = 0 := by
  rw [S.fderiv_omega_tangentBasisU hp, S.fderiv_omega_tangentBasisD hp, S.orth_TD']

private def scaleEquiv {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := toLp 2 ![u 0, s⁻¹ * u 1]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c u := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun u := toLp 2 ![u 0, s * u 1]
  left_inv u := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hs]
  right_inv u := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hs]

private def paramBasis {s : ℝ} (hs : s ≠ 0) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (scaleEquiv hs)

private lemma paramBasis_zero {s : ℝ} (hs : s ≠ 0) : paramBasis hs 0 = tangentBasisU := by
  ext i; fin_cases i <;> simp [paramBasis, scaleEquiv, tangentBasisU_def, coordE0_def]

private lemma paramBasis_one {s : ℝ} (hs : s ≠ 0) : paramBasis hs 1 = s⁻¹ • coordE1 := by
  ext i; fin_cases i <;> simp [paramBasis, scaleEquiv, coordE1_def]

private lemma paramBasis_kn_one (hp : p ∈ S.domain) :
    paramBasis (S.kn_sq_mul_tg1_ne_zero hp) 1 = S.tangentBasisD p := paramBasis_one _

/-- Orthonormal basis `(T(p), D(p))` of the tangent space $\mathrm{im}(d\Omega_p)$, obtained by
pushing forward `(tangentBasisU, tangentBasisD p)`. -/
def tangentOrthonormalBasis (hp : p ∈ S.domain) :
    OrthonormalBasis (Fin 2) ℝ (fderiv ℝ S.Ω p).range :=
  let b := (paramBasis (S.kn_sq_mul_tg1_ne_zero hp)).map
    (LinearEquiv.ofInjective
      (fderiv ℝ S.Ω p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (S.injective_fderiv_omega hp))
  b.toOrthonormalBasis <| by
    have hDT : ⟪S.D p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TD'
    rw [orthonormal_iff_ite]; intro i j; rw [Submodule.coe_inner]
    fin_cases i <;> fin_cases j <;>
      simp [b, paramBasis_zero, S.paramBasis_kn_one hp, S.fderiv_omega_tangentBasisU hp,
        S.fderiv_omega_tangentBasisD hp, S.unit_T' hp, S.unit_D' hp, S.orth_TD', hDT]

@[simp] theorem coe_tangentOrthonormalBasis_zero (hp : p ∈ S.domain) :
    (S.tangentOrthonormalBasis hp 0 : EuclideanSpace ℝ (Fin 4)) = S.T p := by
  simp [tangentOrthonormalBasis, paramBasis_zero, S.fderiv_omega_tangentBasisU hp]

@[simp] theorem coe_tangentOrthonormalBasis_one (hp : p ∈ S.domain) :
    (S.tangentOrthonormalBasis hp 1 : EuclideanSpace ℝ (Fin 4)) = S.D p := by
  simp [tangentOrthonormalBasis, S.paramBasis_kn_one hp, S.fderiv_omega_tangentBasisD hp]

/-- Evaluations of the shape-operator matrix entries $h_{ij}^k$ and `h12Pos_k` on `domain`. -/
theorem h11_1_eq (hp : p ∈ S.domain) : S.h11_1 p = 0 := by
  rw [h11_1_def, S.c11_1_eq hp, zero_div]
theorem h11_2_eq (hp : p ∈ S.domain) : S.h11_2 p = S.kn p := by
  rw [h11_2_def, S.c11_2_eq hp, S.g11_eq hp, div_one]
theorem h12_1_eq (hp : p ∈ S.domain) : S.h12_1 p = -S.kg2 p := by
  rw [h12_1_def, S.c12_1_eq hp, S.g12_eq hp, S.g11_eq hp, S.c11_1_eq hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
theorem h12_2_eq (hp : p ∈ S.domain) : S.h12_2 p = 0 := by
  rw [h12_2_def, S.c12_2_eq hp, S.g12_eq hp, zero_div, zero_mul, sub_zero, zero_div]
theorem h12Pos_1_eq (hp : p ∈ S.domain) :
    S.h12Pos_1 p = -S.tg1 p * S.kg2 p / |S.tg1 p| := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [h12Pos_1_def, S.c12_1_eq hp, S.g12_eq hp, S.g11_eq hp, S.c11_1_eq hp, S.areaElement_eq hp]
  field_simp [S.kn_ne_zero hp, htg_abs]; ring
theorem h12Pos_1_eq_h12_1_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.h12Pos_1 p = S.h12_1 p := by
  rw [h12Pos_1_def, h12_1_def, S.areaElement_eq_of_tg1_pos hp htg]
theorem h12Pos_2_eq (hp : p ∈ S.domain) : S.h12Pos_2 p = 0 := by
  rw [h12Pos_2_def, S.c12_2_eq hp, S.g12_eq hp, zero_div, zero_mul, sub_zero, zero_div]
theorem h22_1_eq_a23 (hp : p ∈ S.domain) :
    S.h22_1 p = -S.a23 p / (S.kn p ^ 2 * S.tg1 p) := by
  rw [h22_1_def, S.g11_eq hp, S.g12_eq hp, S.c22_1_eq_a23 hp, S.areaElement_sq hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
theorem h22_1_eq_a23Num (hp : p ∈ S.domain) :
    S.h22_1 p = S.a23Num p / (S.kn p ^ 2 * S.tg1 p) ^ 2 := by
  rw [h22_1_def, S.g11_eq hp, S.g12_eq hp, S.c22_1_eq_a23Num hp, S.areaElement_sq hp]; ring
theorem h22_1_eq (hp : p ∈ S.domain) :
    S.h22_1 p = 1 / (S.kn p ^ 2 * S.tg1 p) ^ 2 *
      (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
        S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
        2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
          (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
        2 * S.kn p * partialU S.kn p *
          (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
        S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
          6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) := by
  rw [S.h22_1_eq_a23Num hp, S.a23Num_def]; ring
theorem h22_2_eq_a34 (hp : p ∈ S.domain) :
    S.h22_2 p = S.a34 p / (S.kn p ^ 2 * S.tg1 p) := by
  rw [h22_2_def, S.g11_eq hp, S.g12_eq hp, S.c22_2_eq_a34 hp, S.areaElement_sq hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
theorem h22_2_eq (hp : p ∈ S.domain) :
    S.h22_2 p = 1 / (S.kn p ^ 2 * S.tg1 p) *
      (S.kn p * S.tg1 p * S.kg2 p ^ 2 - 4 * partialU S.kn p * partialU S.tg1 p -
        S.kn p * partialUU S.tg1 p -
        2 * S.tg1 p / S.kn p * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p)) := by
  rw [S.h22_2_eq_a34 hp, S.a34_def]; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]

/-- Evaluation of `TauCeti.secondFundamentalForm ℝ S.Ω p` on `(tangentBasisU, tangentBasisD p)` in
terms of $h_{ij}^k$. -/
theorem secondFundamentalForm_tangentBasisU_self (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU tangentBasisU =
      S.h11_1 p • S.E p + S.h11_2 p • S.N p := by
  rw [tangentBasisU_def, S.secondFundamentalForm_coordE0_coordE0 hp, S.c11_1_eq hp, S.c11_2_eq hp,
    S.h11_1_eq hp, S.h11_2_eq hp]
theorem secondFundamentalForm_tangentBasisU_tangentBasisD (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU (S.tangentBasisD p) =
      S.h12_1 p • S.E p + S.h12_2 p • S.N p := by
  rw [tangentBasisU_def, tangentBasisD_def, map_smul, S.secondFundamentalForm_coordE0_coordE1 hp,
    S.c12_1_eq hp, S.c12_2_eq hp, S.h12_1_eq hp, S.h12_2_eq hp, zero_smul, smul_add, smul_smul,
    smul_zero]
  congr 2; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]
theorem secondFundamentalForm_tangentBasisD_self (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p (S.tangentBasisD p) (S.tangentBasisD p) =
      S.h22_1 p • S.E p + S.h22_2 p • S.N p := by
  rw [tangentBasisD_def, map_smul, map_smul, smul_apply, smul_smul,
    S.secondFundamentalForm_coordE1_coordE1 hp, smul_add, smul_smul, smul_smul, S.c22_1_eq_a23 hp,
    S.c22_2_eq_a34 hp, S.h22_1_eq_a23 hp, S.h22_2_eq_a34 hp]
  congr 1 <;> congr 1 <;> field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]

private lemma shapeOperator_eq_toLin_of_orthonormal (hp : p ∈ S.domain) {s : ℝ} (hs : s ≠ 0)
    (hs_sq : s ^ 2 = (S.kn p ^ 2 * S.tg1 p) ^ 2) {ν : EuclideanSpace ℝ (Fin 4)}
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = ⟪ν, TauCeti.secondFundamentalForm ℝ S.Ω p (paramBasis hs 0) (paramBasis hs 0)⟫)
    (h01 : M 0 1 = ⟪ν, TauCeti.secondFundamentalForm ℝ S.Ω p (paramBasis hs 0) (paramBasis hs 1)⟫)
    (h10 : M 1 0 = M 0 1) (h11 : M 1 1 =
      ⟪ν, TauCeti.secondFundamentalForm ℝ S.Ω p (paramBasis hs 1) (paramBasis hs 1)⟫) :
    TauCeti.shapeOperator S.Ω p ν = Matrix.toLin (paramBasis hs) (paramBasis hs) M := by
  set b := paramBasis hs
  symm
  rw [TauCeti.eq_shapeOperator_iff (S.injective_fderiv_omega hp)]
  have hb (u : EuclideanSpace ℝ (Fin 2)) : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr u]
    rw [Fin.sum_univ_two]
  have hd0 : fderiv ℝ S.Ω p (b 0) = S.T p := by
    rw [show b 0 = tangentBasisU from paramBasis_zero hs, S.fderiv_omega_tangentBasisU hp]
  have hd1 : fderiv ℝ S.Ω p (b 1) = (s⁻¹ * (S.kn p ^ 2 * S.tg1 p)) • S.D p := by
    rw [show b 1 = s⁻¹ • coordE1 from paramBasis_one hs, map_smul, S.fderiv_omega_coordE1 hp,
      smul_smul]
  have h11_inner : ⟪fderiv ℝ S.Ω p (b 1), fderiv ℝ S.Ω p (b 1)⟫ = 1 := by
    rw [hd1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      S.unit_D' hp, one_pow, mul_one]
    field_simp [hs]; linear_combination -hs_sq
  have hTT : ⟪S.T p, S.T p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_T' hp, one_pow]
  have h01_inner : ⟪fderiv ℝ S.Ω p (b 0), fderiv ℝ S.Ω p (b 1)⟫ = 0 := by
    rw [hd0, hd1, real_inner_smul_right, S.orth_TD', mul_zero]
  have h10_inner : ⟪fderiv ℝ S.Ω p (b 1), fderiv ℝ S.Ω p (b 0)⟫ = 0 := by
    rw [real_inner_comm, h01_inner]
  have h00_inner : ⟪fderiv ℝ S.Ω p (b 0), fderiv ℝ S.Ω p (b 0)⟫ = 1 := by rw [hd0, hTT]
  have hL0 : Matrix.toLin b b M (b 0) = M 0 0 • b 0 + M 1 0 • b 1 := by
    rw [Matrix.toLin_self, Fin.sum_univ_two]
  have hL1 : Matrix.toLin b b M (b 1) = M 0 1 • b 0 + M 1 1 • b 1 := by
    rw [Matrix.toLin_self, Fin.sum_univ_two]
  have hsymm : ⟪ν, TauCeti.secondFundamentalForm ℝ S.Ω p (b 1) (b 0)⟫ = M 0 1 := by
    rw [S.secondFundamentalForm_symm hp, h01]
  intro v w
  conv_lhs => rw [hb v, hb w]
  conv_rhs => rw [hb v, hb w]
  simp only [map_add, map_smul, add_apply, smul_apply, hL0, hL1, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h00_inner, h01_inner, h10_inner, h11_inner,
    ← h00, ← h01, hsymm, ← h11, h10]; ring

private lemma shapeOperator_E_eq_toLin (hp : p ∈ S.domain) :
    TauCeti.shapeOperator S.Ω p (S.E p) =
      Matrix.toLin (paramBasis (S.kn_sq_mul_tg1_ne_zero hp))
        (paramBasis (S.kn_sq_mul_tg1_ne_zero hp)) (S.shapeMatrixE p) := by
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  refine S.shapeOperator_eq_toLin_of_orthonormal hp (S.kn_sq_mul_tg1_ne_zero hp) rfl ?_ ?_ rfl ?_
  · rw [paramBasis_zero, S.secondFundamentalForm_tangentBasisU_self hp, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hEE, S.orth_EN hp]; simp
  · rw [paramBasis_zero, S.paramBasis_kn_one hp,
      S.secondFundamentalForm_tangentBasisU_tangentBasisD hp, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hEE, S.orth_EN hp]; simp
  · rw [S.paramBasis_kn_one hp, S.secondFundamentalForm_tangentBasisD_self hp,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hEE, S.orth_EN hp]; simp

private lemma shapeOperator_N_eq_toLin (hp : p ∈ S.domain) :
    TauCeti.shapeOperator S.Ω p (S.N p) =
      Matrix.toLin (paramBasis (S.kn_sq_mul_tg1_ne_zero hp))
        (paramBasis (S.kn_sq_mul_tg1_ne_zero hp)) (S.shapeMatrixN p) := by
  have hNN : ⟪S.N p, S.N p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow]
  have hNE : ⟪S.N p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_EN hp
  refine S.shapeOperator_eq_toLin_of_orthonormal hp (S.kn_sq_mul_tg1_ne_zero hp) rfl ?_ ?_ rfl ?_
  · rw [paramBasis_zero, S.secondFundamentalForm_tangentBasisU_self hp, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hNE, hNN]; simp
  · rw [paramBasis_zero, S.paramBasis_kn_one hp,
      S.secondFundamentalForm_tangentBasisU_tangentBasisD hp, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hNE, hNN]; simp
  · rw [S.paramBasis_kn_one hp, S.secondFundamentalForm_tangentBasisD_self hp,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hNE, hNN]; simp

/-- Explicit action of `TauCeti.shapeOperator` along $E$ and $N$ on the orthonormal tangent
basis vectors `(tangentBasisU, tangentBasisD p)`. -/
theorem shapeOperator_E_tangentBasisU (hp : p ∈ S.domain) :
    TauCeti.shapeOperator S.Ω p (S.E p) tangentBasisU =
      S.h11_1 p • tangentBasisU + S.h12_1 p • S.tangentBasisD p := by
  rw [S.shapeOperator_E_eq_toLin hp, ← paramBasis_zero (S.kn_sq_mul_tg1_ne_zero hp),
    Matrix.toLin_self, Fin.sum_univ_two, paramBasis_zero, S.paramBasis_kn_one hp]; simp
theorem shapeOperator_E_tangentBasisD (hp : p ∈ S.domain) :
    TauCeti.shapeOperator S.Ω p (S.E p) (S.tangentBasisD p) =
      S.h12_1 p • tangentBasisU + S.h22_1 p • S.tangentBasisD p := by
  rw [S.shapeOperator_E_eq_toLin hp, ← S.paramBasis_kn_one hp,
    Matrix.toLin_self, Fin.sum_univ_two, paramBasis_zero, S.paramBasis_kn_one hp]; simp
theorem shapeOperator_N_tangentBasisU (hp : p ∈ S.domain) :
    TauCeti.shapeOperator S.Ω p (S.N p) tangentBasisU =
      S.h11_2 p • tangentBasisU + S.h12_2 p • S.tangentBasisD p := by
  rw [S.shapeOperator_N_eq_toLin hp, ← paramBasis_zero (S.kn_sq_mul_tg1_ne_zero hp),
    Matrix.toLin_self, Fin.sum_univ_two, paramBasis_zero, S.paramBasis_kn_one hp]; simp
theorem shapeOperator_N_tangentBasisD (hp : p ∈ S.domain) :
    TauCeti.shapeOperator S.Ω p (S.N p) (S.tangentBasisD p) =
      S.h12_2 p • tangentBasisU + S.h22_2 p • S.tangentBasisD p := by
  rw [S.shapeOperator_N_eq_toLin hp, ← S.paramBasis_kn_one hp,
    Matrix.toLin_self, Fin.sum_univ_two, paramBasis_zero, S.paramBasis_kn_one hp]; simp

/-- Canonical determinant and trace bridges from `TauCeti.shapeOperator` along $E$ and $N$ to
both `(shapeMatrixE, shapeMatrixN)` and `(shapeMatrixPosE, shapeMatrixPosN)`. -/
theorem det_shapeOperator_E (hp : p ∈ S.domain) :
    LinearMap.det (TauCeti.shapeOperator S.Ω p (S.E p)) = (S.shapeMatrixE p).det := by
  rw [S.shapeOperator_E_eq_toLin hp, LinearMap.det_toLin]
theorem det_shapeOperator_N (hp : p ∈ S.domain) :
    LinearMap.det (TauCeti.shapeOperator S.Ω p (S.N p)) = (S.shapeMatrixN p).det := by
  rw [S.shapeOperator_N_eq_toLin hp, LinearMap.det_toLin]
theorem trace_shapeOperator_E (hp : p ∈ S.domain) :
    LinearMap.trace ℝ _ (TauCeti.shapeOperator S.Ω p (S.E p)) = (S.shapeMatrixE p).trace := by
  rw [S.shapeOperator_E_eq_toLin hp, Matrix.trace_toLin_eq]
theorem trace_shapeOperator_N (hp : p ∈ S.domain) :
    LinearMap.trace ℝ _ (TauCeti.shapeOperator S.Ω p (S.N p)) = (S.shapeMatrixN p).trace := by
  rw [S.shapeOperator_N_eq_toLin hp, Matrix.trace_toLin_eq]
theorem det_shapeMatrixPosE_eq (hp : p ∈ S.domain) :
    (S.shapeMatrixPosE p).det = (S.shapeMatrixE p).det := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp only [shapeMatrixPosE_zero_zero,
    shapeMatrixPosE_one_one, shapeMatrixPosE_zero_one, shapeMatrixPosE_one_zero,
    shapeMatrixE_zero_zero, shapeMatrixE_one_one, shapeMatrixE_zero_one, shapeMatrixE_one_zero,
    S.h12Pos_1_eq hp, S.h12_1_eq hp]
  field_simp [htg_abs]; rw [sq_abs]; ring
theorem det_shapeMatrixPosN_eq (hp : p ∈ S.domain) :
    (S.shapeMatrixPosN p).det = (S.shapeMatrixN p).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [S.h12Pos_2_eq hp, S.h12_2_eq hp]
theorem trace_shapeMatrixPosE_eq : (S.shapeMatrixPosE p).trace = (S.shapeMatrixE p).trace := by
  simp [Matrix.trace_fin_two]
theorem trace_shapeMatrixPosN_eq : (S.shapeMatrixPosN p).trace = (S.shapeMatrixN p).trace := by
  simp [Matrix.trace_fin_two]
theorem inner_E_secondFundamentalForm_tangentBasisU_tangentBasisPos (hp : p ∈ S.domain) :
    ⟪S.E p, TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU (S.tangentBasisPos p)⟫ =
      S.h12Pos_1 p := by
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [tangentBasisU_def, tangentBasisPos_def, map_smul,
    S.secondFundamentalForm_coordE0_coordE1 hp, inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hEE, S.orth_EN hp, S.c12_1_eq hp,
    S.areaElement_eq hp, S.h12Pos_1_eq hp]
  field_simp [S.kn_ne_zero hp, htg_abs]; ring

end ShapeOperators

/-! ### 2. Gaussian Curvature and Flatness Characterization -/

section GaussianCurvatureAndFlatness
variable (S : BetchovDaRiosED2Surface)

/-- Intrinsic Gaussian curvature $K(p) = \det(S_E) + \det(S_N)$ defined canonically from
`TauCeti.shapeOperator` along the orthonormal normal frame $(E, N)$. -/
def gaussianCurvature (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  LinearMap.det (TauCeti.shapeOperator S.Ω p (S.E p)) +
    LinearMap.det (TauCeti.shapeOperator S.Ω p (S.N p))

/-- Pointwise flatness predicate $K(p) = 0$. -/
def IsFlatAt (p : EuclideanSpace ℝ (Fin 2)) : Prop := S.gaussianCurvature p = 0
/-- Global flatness of the soliton surface on `domain`. -/
def IsFlat : Prop := ∀ p ∈ S.domain, S.IsFlatAt p

theorem gaussianCurvature_def (p : EuclideanSpace ℝ (Fin 2)) :
    S.gaussianCurvature p = LinearMap.det (TauCeti.shapeOperator S.Ω p (S.E p)) +
      LinearMap.det (TauCeti.shapeOperator S.Ω p (S.N p)) := by rfl
@[simp, grind =] theorem isFlatAt_iff (p : EuclideanSpace ℝ (Fin 2)) :
    S.IsFlatAt p ↔ S.gaussianCurvature p = 0 := Iff.rfl
@[simp, grind =] theorem isFlat_iff : S.IsFlat ↔ ∀ p ∈ S.domain, S.IsFlatAt p := Iff.rfl

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Expression of `gaussianCurvature` as $\det(A_E) + \det(A_N)$ on `domain`. -/
theorem gaussianCurvature_eq_det_shapeMatrix (hp : p ∈ S.domain) :
    S.gaussianCurvature p = (S.shapeMatrixE p).det + (S.shapeMatrixN p).det := by
  rw [gaussianCurvature_def, S.det_shapeOperator_E hp, S.det_shapeOperator_N hp]

/-- Compact connection-coefficient formula for the Gaussian curvature $K(p)$ on `domain`. -/
theorem gaussianCurvature_eq_a34 (hp : p ∈ S.domain) :
    S.gaussianCurvature p =
      (S.a34 p - S.kn p * S.tg1 p * S.kg2 p ^ 2) / (S.kn p * S.tg1 p) := by
  rw [S.gaussianCurvature_eq_det_shapeMatrix hp, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [shapeMatrixE_zero_zero, shapeMatrixE_one_one, shapeMatrixE_zero_one,
    shapeMatrixE_one_zero, shapeMatrixN_zero_zero, shapeMatrixN_one_one, shapeMatrixN_zero_one,
    shapeMatrixN_one_zero, S.h11_1_eq hp, S.h12_1_eq hp, S.h11_2_eq hp, S.h12_2_eq hp,
    S.h22_2_eq_a34 hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring

/-- Curvature-jet formula for the Gaussian curvature $K(p)$ on `domain`, holding unconditionally
for all $\tau_g^1(p) \ne 0$. -/
theorem gaussianCurvature_eq (hp : p ∈ S.domain) :
    S.gaussianCurvature p =
      -(S.kn p * (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) +
          2 * S.tg1 p * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p)) /
        (S.kn p ^ 2 * S.tg1 p) := by
  rw [S.gaussianCurvature_eq_a34 hp, S.a34_def]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring

/-- Pointwise flatness characterization $K(p) = 0 \iff a_{34}(p) = \kappa_n(p) \tau_g^1(p)
\kappa_g^2(p)^2$ on `domain`. -/
theorem isFlatAt_iff_a34 (hp : p ∈ S.domain) :
    S.IsFlatAt p ↔ S.a34 p = S.kn p * S.tg1 p * S.kg2 p ^ 2 := by
  rw [isFlatAt_iff, S.gaussianCurvature_eq_a34 hp,
    div_eq_zero_iff, sub_eq_zero]
  exact or_iff_left (mul_ne_zero (S.kn_ne_zero hp) (S.tg1_ne_zero hp))

/-- Surface-level flatness characterization on `domain`. -/
theorem isFlat_iff_a34 :
    S.IsFlat ↔ ∀ p ∈ S.domain, S.a34 p = S.kn p * S.tg1 p * S.kg2 p ^ 2 :=
  ⟨fun h p hp ↦ (S.isFlatAt_iff_a34 hp).mp (h p hp),
   fun h p hp ↦ (S.isFlatAt_iff_a34 hp).mpr (h p hp)⟩

end GaussianCurvatureAndFlatness

/-! ### 3. Mean Curvature Vector and Minimality Characterization -/

section MeanCurvatureAndMinimality
variable (S : BetchovDaRiosED2Surface)

/-- Mean curvature vector $\vec{H}(p) = \tfrac{1}{2}\mathrm{tr}_g(\mathrm{II}_p)$, defined as one
half of `TauCeti.meanCurvatureVector S.Ω p`. -/
def meanCurvatureVec (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (1 / 2 : ℝ) • TauCeti.meanCurvatureVector S.Ω p

/-- Pointwise minimality predicate $\vec{H}(p) = 0$. -/
def IsMinimalAt (p : EuclideanSpace ℝ (Fin 2)) : Prop := S.meanCurvatureVec p = 0
/-- Global minimality of the soliton surface on `domain`. -/
def IsMinimal : Prop := ∀ p ∈ S.domain, S.IsMinimalAt p

theorem meanCurvatureVec_def (p : EuclideanSpace ℝ (Fin 2)) :
    S.meanCurvatureVec p = (1 / 2 : ℝ) • TauCeti.meanCurvatureVector S.Ω p := by rfl
@[simp, grind =] theorem isMinimalAt_iff (p : EuclideanSpace ℝ (Fin 2)) :
    S.IsMinimalAt p ↔ S.meanCurvatureVec p = 0 := Iff.rfl
@[simp, grind =] theorem isMinimal_iff : S.IsMinimal ↔ ∀ p ∈ S.domain, S.IsMinimalAt p := Iff.rfl

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Orthonormal-basis sum formula for `meanCurvatureVec` along `(tangentBasisU, tangentBasisD p)`.
-/
theorem meanCurvatureVec_eq_half_sum (hp : p ∈ S.domain) :
    S.meanCurvatureVec p =
      (1 / 2 : ℝ) • (TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU tangentBasisU +
        TauCeti.secondFundamentalForm ℝ S.Ω p (S.tangentBasisD p) (S.tangentBasisD p)) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![tangentBasisU, S.tangentBasisD p]
  have he (k : Fin 2) : fderiv ℝ S.Ω p (e k) = S.tangentOrthonormalBasis hp k := by
    fin_cases k <;> simp [e, S.fderiv_omega_tangentBasisU hp, S.fderiv_omega_tangentBasisD hp]
  rw [meanCurvatureVec_def,
    TauCeti.meanCurvatureVector_eq_sum (S.injective_fderiv_omega hp)
      (S.tangentOrthonormalBasis hp) he,
    Fin.sum_univ_two]
  rfl

/-- Shape-matrix trace decomposition $\vec{H}(p) = \tfrac{1}{2}(\mathrm{tr}(A_E) E +
\mathrm{tr}(A_N) N)$ on `domain`. -/
theorem meanCurvatureVec_eq_trace (hp : p ∈ S.domain) :
    S.meanCurvatureVec p =
      (1 / 2 : ℝ) • ((S.shapeMatrixE p).trace • S.E p + (S.shapeMatrixN p).trace • S.N p) := by
  rw [S.meanCurvatureVec_eq_half_sum hp, S.secondFundamentalForm_tangentBasisU_self hp,
    S.secondFundamentalForm_tangentBasisD_self hp, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [shapeMatrixE_zero_zero, shapeMatrixE_one_one, shapeMatrixN_zero_zero,
    shapeMatrixN_one_one, add_smul]
  congr 1; abel

/-- Connection-coefficient formula for the mean curvature vector $\vec{H}(p)$ on `domain`. -/
theorem meanCurvatureVec_eq_a23_a34 (hp : p ∈ S.domain) :
    S.meanCurvatureVec p =
      (1 / (2 * (S.kn p ^ 2 * S.tg1 p) ^ 2)) •
        ((-S.a23 p * S.kn p ^ 2 * S.tg1 p) • S.E p +
          (S.kn p * S.tg1 p * (S.a34 p * S.kn p + S.kn p ^ 4 * S.tg1 p)) • S.N p) := by
  have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  rw [S.meanCurvatureVec_eq_trace hp, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [shapeMatrixE_zero_zero, shapeMatrixE_one_one, shapeMatrixN_zero_zero,
    shapeMatrixN_one_one, S.h11_1_eq hp, S.h22_1_eq_a23 hp, S.h11_2_eq hp, S.h22_2_eq_a34 hp,
    smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp [hkn0, htg0] <;> ring

/-- Full curvature-jet formula for the mean curvature vector $\vec{H}(p)$ on `domain`, holding
unconditionally for all $\tau_g^1(p) \ne 0$. -/
theorem meanCurvatureVec_eq (hp : p ∈ S.domain) :
    S.meanCurvatureVec p =
      (1 / (2 * (S.kn p ^ 2 * S.tg1 p) ^ 2)) •
        ((-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
            S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
            2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
              (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
            2 * S.kn p * partialU S.kn p *
              (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
            S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 *
              (5 * partialU S.kn p * partialUU S.tg1 p +
                6 * partialU S.tg1 p * partialUU S.kn p +
                2 * S.tg1 p * partialUUU S.kn p)) • S.E p +
          (S.kn p * S.tg1 p *
            ((S.kn p * S.kg2 p) ^ 2 * S.tg1 p -
              S.kn p * (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) +
              S.tg1 p * (S.kn p ^ 4 - 2 * partialU S.kn p ^ 2 -
                2 * S.kn p * partialUU S.kn p))) • S.N p) := by
  have ha23 : -S.a23 p * S.kn p ^ 2 * S.tg1 p = S.a23Num p := by
    linarith [S.a23_mul_tg1_kn_sq hp]
  rw [S.meanCurvatureVec_eq_a23_a34 hp, ha23, S.a23Num_def, S.a34_mul_kn hp]
  congr 1; congr 1; congr 1; ring

/-- Squared norm formula for `meanCurvatureVec` in terms of $a_{23}$ and $a_{34}$ on `domain`. -/
theorem norm_meanCurvatureVec_sq_eq_a23_a34 (hp : p ∈ S.domain) :
    ‖S.meanCurvatureVec p‖ ^ 2 =
      (S.a23 p ^ 2 + (S.a34 p + S.kn p ^ 3 * S.tg1 p) ^ 2) /
        (4 * (S.kn p ^ 2 * S.tg1 p) ^ 2) := by
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  have hNN : ⟪S.N p, S.N p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow]
  have hNE : ⟪S.N p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_EN hp
  rw [← real_inner_self_eq_norm_sq, S.meanCurvatureVec_eq_a23_a34 hp, smul_add, smul_smul,
    smul_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hEE, hNN, S.orth_EN hp, hNE]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring

/-- Canonical bridge identifying `IsMinimalAt` with `TauCeti.IsMinimalAt S.Ω p` on `domain`. -/
theorem isMinimalAt_iff_tauCeti (hp : p ∈ S.domain) :
    S.IsMinimalAt p ↔ TauCeti.IsMinimalAt S.Ω p := by
  rw [isMinimalAt_iff, meanCurvatureVec_def, TauCeti.isMinimalAt_iff,
    smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact ⟨fun h ↦ ⟨S.injective_fderiv_omega hp, h⟩, And.right⟩

/-- Pointwise minimality characterization $\vec{H}(p) = 0 \iff a_{23}(p) = 0 \land a_{34}(p) =
-\kappa_n(p)^3 \tau_g^1(p)$ on `domain`. -/
theorem isMinimalAt_iff_a23_a34 (hp : p ∈ S.domain) :
    S.IsMinimalAt p ↔ S.a23 p = 0 ∧ S.a34 p = -S.kn p ^ 3 * S.tg1 p := by
  have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  have hNN : ⟪S.N p, S.N p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow]
  have hNE : ⟪S.N p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_EN hp
  have hc0 : (1 / (2 * (S.kn p ^ 2 * S.tg1 p) ^ 2) : ℝ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (S.kn_sq_mul_tg1_ne_zero hp)))
  rw [isMinimalAt_iff, S.meanCurvatureVec_eq_a23_a34 hp, smul_eq_zero_iff_right hc0]
  constructor
  · intro h0
    have hE := congrArg (fun z ↦ ⟪z, S.E p⟫) h0
    have hN := congrArg (fun z ↦ ⟪z, S.N p⟫) h0
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, hEE, hNN, S.orth_EN hp,
      hNE, mul_one, mul_zero, add_zero, zero_add] at hE hN
    have ha23 : S.a23 p = 0 := by
      have hmul : (-S.a23 p) * (S.kn p ^ 2 * S.tg1 p) = 0 := by linear_combination hE
      exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (S.kn_sq_mul_tg1_ne_zero hp))
    have ha34 : S.a34 p = -S.kn p ^ 3 * S.tg1 p := by
      have h1 : S.a34 p * S.kn p + S.kn p ^ 4 * S.tg1 p = 0 :=
        (mul_eq_zero.mp hN).resolve_left (mul_ne_zero hkn0 htg0)
      exact mul_right_cancel₀ hkn0 (by linear_combination h1)
    exact ⟨ha23, ha34⟩
  · rintro ⟨ha23, ha34⟩
    have hN0 : S.a34 p * S.kn p + S.kn p ^ 4 * S.tg1 p = 0 := by rw [ha34]; ring
    simp [ha23, hN0]

/-- Surface-level minimality characterization on `domain`. -/
theorem isMinimal_iff_a23_a34 :
    S.IsMinimal ↔ ∀ p ∈ S.domain, S.a23 p = 0 ∧ S.a34 p = -S.kn p ^ 3 * S.tg1 p :=
  ⟨fun h p hp ↦ (S.isMinimalAt_iff_a23_a34 hp).mp (h p hp),
   fun h p hp ↦ (S.isMinimalAt_iff_a23_a34 hp).mpr (h p hp)⟩

end MeanCurvatureAndMinimality

/-! ### 4. Gaussian Torsion and Semi-Umbilicity Characterization -/

section GaussianTorsionAndSemiUmbilicity
variable (S : BetchovDaRiosED2Surface)

/-- Gaussian torsion (normal curvature function) $K_N(p)$ of the surface patch, defined with the
positive area element $\mathcal{W}(p)^3$. -/
def gaussianTorsion (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (S.g11 p * (S.c12_1 p * S.c22_2 p - S.c12_2 p * S.c22_1 p) -
      S.g12 p * (S.c11_1 p * S.c22_2 p - S.c11_2 p * S.c22_1 p) +
      S.g22 p * (S.c11_1 p * S.c12_2 p - S.c11_2 p * S.c12_1 p)) /
    S.areaElement p ^ 3

/-- Pointwise semi-umbilicity predicate $K_N(p) = 0$. -/
def IsSemiUmbilicAt (p : EuclideanSpace ℝ (Fin 2)) : Prop := S.gaussianTorsion p = 0
/-- Global semi-umbilicity of the soliton surface on `domain`. -/
def IsSemiUmbilic : Prop := ∀ p ∈ S.domain, S.IsSemiUmbilicAt p

theorem gaussianTorsion_def (p : EuclideanSpace ℝ (Fin 2)) :
    S.gaussianTorsion p =
      (S.g11 p * (S.c12_1 p * S.c22_2 p - S.c12_2 p * S.c22_1 p) -
          S.g12 p * (S.c11_1 p * S.c22_2 p - S.c11_2 p * S.c22_1 p) +
          S.g22 p * (S.c11_1 p * S.c12_2 p - S.c11_2 p * S.c12_1 p)) /
        S.areaElement p ^ 3 := by rfl
@[simp, grind =] theorem isSemiUmbilicAt_iff (p : EuclideanSpace ℝ (Fin 2)) :
    S.IsSemiUmbilicAt p ↔ S.gaussianTorsion p = 0 := Iff.rfl
@[simp, grind =] theorem isSemiUmbilic_iff :
    S.IsSemiUmbilic ↔ ∀ p ∈ S.domain, S.IsSemiUmbilicAt p := Iff.rfl

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Equality $K_N(p) = h(p)$ between the Gaussian torsion and the second Ganchev–Milousheva
invariant on `domain`. -/
theorem gaussianTorsion_eq_ganchevH (hp : p ∈ S.domain) :
    S.gaussianTorsion p = S.ganchevH p := by
  have hkn0 := S.kn_ne_zero hp
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  have hcub : |S.tg1 p| ^ 3 = S.tg1 p ^ 2 * |S.tg1 p| := by
    calc |S.tg1 p| ^ 3 = |S.tg1 p| ^ 2 * |S.tg1 p| := by ring
      _ = S.tg1 p ^ 2 * |S.tg1 p| := by rw [sq_abs]
  rw [gaussianTorsion_def, S.g11_eq hp, S.g12_eq hp, S.g22_eq hp, S.c11_1_eq hp, S.c11_2_eq hp,
    S.c12_1_eq hp, S.c12_2_eq hp, S.c22_2_eq_a34 hp, S.areaElement_eq hp, mul_pow, hcub,
    S.ganchevH_eq_a34 hp]
  field_simp [hkn0, S.tg1_ne_zero hp, htg_abs]; ring

/-- Compact connection-coefficient formula for the Gaussian torsion $K_N(p)$ on `domain`, plus its
specialization when $\tau_g^1(p) > 0$. -/
theorem gaussianTorsion_eq_a34 (hp : p ∈ S.domain) :
    S.gaussianTorsion p =
      (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * |S.tg1 p|) := by
  rw [S.gaussianTorsion_eq_ganchevH hp, S.ganchevH_eq_a34 hp]
theorem gaussianTorsion_eq_a34_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.gaussianTorsion p =
      (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p) := by
  rw [S.gaussianTorsion_eq_a34 hp, abs_of_pos htg]

/-- Sharp curvature-jet formula for the Gaussian torsion $K_N(p)$ on `domain` and its
positive-torsion specialization when $\tau_g^1(p) > 0$. -/
theorem gaussianTorsion_eq (hp : p ∈ S.domain) :
    S.gaussianTorsion p =
      S.kg2 p / (S.kn p ^ 3 * |S.tg1 p|) *
        ((-(S.kn p * S.kg2 p) ^ 2 + S.kn p ^ 4 + 2 * partialU S.kn p ^ 2 +
            2 * S.kn p * partialUU S.kn p) * S.tg1 p +
          (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.kn p) := by
  rw [S.gaussianTorsion_eq_ganchevH hp, S.ganchevH_eq hp]; ring
theorem gaussianTorsion_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.gaussianTorsion p =
      S.kg2 p / (S.kn p ^ 3 * S.tg1 p) *
        ((-(S.kn p * S.kg2 p) ^ 2 + S.kn p ^ 4 + 2 * partialU S.kn p ^ 2 +
            2 * S.kn p * partialUU S.kn p) * S.tg1 p +
          (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.kn p) := by
  rw [S.gaussianTorsion_eq hp, abs_of_pos htg]

/-- Pointwise semi-umbilicity characterization $K_N(p) = 0 \iff a_{34}(p) \kappa_g^2(p) =
\kappa_n(p)^3 \tau_g^1(p) \kappa_g^2(p)$, holding unconditionally for all $\tau_g^1(p) \ne 0$ on
`domain`. -/
theorem isSemiUmbilicAt_iff_a34 (hp : p ∈ S.domain) :
    S.IsSemiUmbilicAt p ↔ S.a34 p * S.kg2 p = S.kn p ^ 3 * S.tg1 p * S.kg2 p := by
  have hden : S.kn p ^ 2 * |S.tg1 p| ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (S.kn_ne_zero hp)) (abs_ne_zero.mpr (S.tg1_ne_zero hp))
  rw [isSemiUmbilicAt_iff, S.gaussianTorsion_eq_a34 hp, div_eq_zero_iff,
    or_iff_left hden, sub_eq_zero, eq_comm]

/-- Surface-level semi-umbilicity characterization on `domain`. -/
theorem isSemiUmbilic_iff_a34 :
    S.IsSemiUmbilic ↔ ∀ p ∈ S.domain, S.a34 p * S.kg2 p = S.kn p ^ 3 * S.tg1 p * S.kg2 p :=
  ⟨fun h p hp ↦ (S.isSemiUmbilicAt_iff_a34 hp).mp (h p hp),
   fun h p hp ↦ (S.isSemiUmbilicAt_iff_a34 hp).mpr (h p hp)⟩
end GaussianTorsionAndSemiUmbilicity
end BetchovDaRiosED2Surface
end Papers.arxiv_2406_05139
end
