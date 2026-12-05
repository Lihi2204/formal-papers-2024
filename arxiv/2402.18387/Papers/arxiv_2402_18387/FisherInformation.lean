module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fisher Information Matrix Derivations for Multi-Cell CBF and CoMP ISAC

This module formalizes Section II.B.2 and Section II.B.3 (and the shared Schur-complement CRB LMI
and covariance-parameterized FIM operators used in Sections III–IV) of Nithin Babu, Christos
Masouros, Constantinos B. Papadias, and Yonina C. Eldar, *"Precoding for Multi-Cell ISAC: from
Coordinated Beamforming to Coordinated Multipoint and Bi-Static Sensing"* (`arXiv:2402.18387v1`).

## Main declarations

- **Sesquilinear Forms and Outer-Product Trace Identities**:
  `Papers.arxiv_2402_18387.conjQuadForm`,
  `Papers.arxiv_2402_18387.entryConj`,
  `Papers.arxiv_2402_18387.slepianBangsEntry_outer_mul`.
- **Mean Echo Derivatives (`HasDerivAt`)**:
  `Papers.arxiv_2402_18387.cbfEchoMean`,
  `Papers.arxiv_2402_18387.hasDerivAt_cbfEchoMean_theta`,
  `Papers.arxiv_2402_18387.hasDerivAt_cbfEchoMean_alphaRe`,
  `Papers.arxiv_2402_18387.hasDerivAt_cbfEchoMean_alphaIm`,
  `Papers.arxiv_2402_18387.compEchoMean`,
  `Papers.arxiv_2402_18387.hasDerivAt_compEchoMean_theta`,
  `Papers.arxiv_2402_18387.hasDerivAt_compEchoMean_alphaRe`,
  `Papers.arxiv_2402_18387.hasDerivAt_compEchoMean_alphaIm`.
- **Rank-1 ICR Covariance Factorization & Positive-Definite Echo Covariances**:
  `Papers.arxiv_2402_18387.targetResponse_mul_cov_mul_conjTranspose`,
  `Papers.arxiv_2402_18387.cbfNoiseCov`,
  `Papers.arxiv_2402_18387.compNoiseCov`,
  `Papers.arxiv_2402_18387.cbfNoiseCov_posDef`,
  `Papers.arxiv_2402_18387.compNoiseCov_posDef`,
  `Papers.arxiv_2402_18387.cbfNoiseCov_one_cell`.
- **Proposition 1 (CBF FIM, Eqs. (8)–(13)) & Proposition 2 (CoMP FIM, Eqs. (14)–(18))**:
  `Papers.arxiv_2402_18387.cbfF11_eq`,
  `Papers.arxiv_2402_18387.cbfF12_eq`,
  `Papers.arxiv_2402_18387.cbfF22_eq`,
  `Papers.arxiv_2402_18387.compF11_eq`,
  `Papers.arxiv_2402_18387.compF12_eq`,
  `Papers.arxiv_2402_18387.compF22_eq`,
  `Papers.arxiv_2402_18387.compFim_one_cell`.
- **Schur-Complement CRB LMI and Covariance-Parameterized FIMs**:
  `Papers.arxiv_2402_18387.schurLmi4`,
  `Papers.arxiv_2402_18387.schurLmi4_posSemidef_iff_crb_le`,
  `Papers.arxiv_2402_18387.crb_diag_pos`,
  `Papers.arxiv_2402_18387.crb_diag_antitone`,
  `Papers.arxiv_2402_18387.cbfFimOfCov`,
  `Papers.arxiv_2402_18387.cbfFimOfCov_eq_slepianBangsFim`,
  `Papers.arxiv_2402_18387.compFimOfCov`,
  `Papers.arxiv_2402_18387.compFimOfCov_eq_slepianBangsFim`.

## Source correspondence

- Equations (12)–(13): `hasDerivAt_cbfEchoMean_theta`,
  `hasDerivAt_cbfEchoMean_alphaRe`.
- Equations (8)–(11) (Proposition 1, `\label{fim_part}`–`\label{cmcbf}`): `cbfF11_eq`, `cbfF12_eq`,
  `cbfF22_eq`, `cbfNoiseCov`.
- Equations (17)–(18): `hasDerivAt_compEchoMean_theta`,
  `hasDerivAt_compEchoMean_alphaRe`.
- Equations (14)–(16) (Proposition 2, `\label{compfim}`–`\label{compfim2}`): `compF11_eq`,
  `compF12_eq`, `compF22_eq`.
- Equations (19a), (38a), (48a), (62a): `schurLmi4`, `schurLmi4_posSemidef_iff_crb_le`,
  `cbfFimOfCov`, `compFimOfCov`.

## Source notes

- Proposition 1, Eqs. (8)–(9): Taking `(dμ_{m,cbf}/dθ_{mm})ᴴ` conjugates `α_{mm}` to
  `conj α_{mm}`, yielding `‖α_{mm}‖²` in `F11_{m,cbf}` and `conj α_{mm}` in `F12_{m,cbf}`
  rather than un-conjugated `α_{mm}²` and `α_{mm}`.
- Proposition 2, Eqs. (14)–(15): `F11_{m,comp}` carries `‖α_{mm}‖²` in the first four terms,
  `conj α_{mm} * α_{nm}` / `α_{mm} * conj α_{nm}` in the cross terms with `a_{mm}ᴴ` and
  `ȧ_{mm}ᴴ` in matching positions, and a double sum `∑_{n ≠ m} ∑_{n' ≠ m} conj α_{nm} * α_{n'm}`
  in the last term; `F12_{m,comp}` carries `conj α_{mm}` and `conj α_{nm}`. See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2402_18387

/-! ### 1. Sesquilinear Forms, Entrywise Conjugation, and Outer-Product Trace Reduction -/

section OuterProductTrace

/-- Sesquilinear Hermitian inner product `u₁ᴴ M u₂ = ∑ i, ∑ j, conj (u₁ i) * M i j * u₂ j`. -/
def conjQuadForm {n : ℕ} (u₁ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (u₂ : Fin n → ℂ) : ℂ :=
  star u₁ ⬝ᵥ (M *ᵥ u₂)

theorem conjQuadForm_def {n : ℕ} (u₁ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (u₂ : Fin n → ℂ) :
    conjQuadForm u₁ M u₂ = star u₁ ⬝ᵥ (M *ᵥ u₂) := rfl

theorem conjQuadForm_eq_sum {n : ℕ} (u₁ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (u₂ : Fin n → ℂ) :
    conjQuadForm u₁ M u₂ = ∑ i : Fin n, ∑ j : Fin n, star (u₁ i) * M i j * u₂ j := by
  simp only [conjQuadForm, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- Entrywise complex conjugate `M*` of a complex matrix `M`. -/
def entryConj {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ :=
  M.map star

theorem entryConj_def {m n : Type*} (M : Matrix m n ℂ) :
    entryConj M = M.map star := rfl

@[simp]
theorem entryConj_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    entryConj M i j = star (M i j) := rfl

theorem slepianBangsEntry_add_left {Nrx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (A₁ A₂ B : Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv (A₁ + A₂) B =
      slepianBangsEntry Cinv A₁ B + slepianBangsEntry Cinv A₂ B := by
  simp only [slepianBangsEntry_def, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

theorem slepianBangsEntry_add_right {Nrx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (A B₁ B₂ : Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv A (B₁ + B₂) =
      slepianBangsEntry Cinv A B₁ + slepianBangsEntry Cinv A B₂ := by
  simp only [slepianBangsEntry_def, Matrix.mul_add, Matrix.trace_add]

theorem slepianBangsEntry_sum_left {ι : Type*} {Nrx L : ℕ} (s : Finset ι)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (A : ι → Matrix (Fin Nrx) (Fin L) ℂ)
    (B : Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv (∑ i ∈ s, A i) B = ∑ i ∈ s, slepianBangsEntry Cinv (A i) B := by
  simp only [slepianBangsEntry_def, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]

theorem slepianBangsEntry_sum_right {ι : Type*} {Nrx L : ℕ} (s : Finset ι)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (A : Matrix (Fin Nrx) (Fin L) ℂ)
    (B : ι → Matrix (Fin Nrx) (Fin L) ℂ) :
    slepianBangsEntry Cinv A (∑ i ∈ s, B i) = ∑ i ∈ s, slepianBangsEntry Cinv A (B i) := by
  simp only [slepianBangsEntry_def, Matrix.mul_sum, Matrix.trace_sum]

/-- Fundamental Slepian–Bangs trace factorization for rank-one outer products:
`tr(((u₁ w₁ᵀ) X)ᴴ C⁻¹ ((u₂ w₂ᵀ) X)) = L * (u₁ᴴ C⁻¹ u₂) * (w₁ᴴ R* w₂)`
when `(1 / L) • (X Xᴴ) = R`. -/
theorem slepianBangsEntry_outer_mul {Nrx M L : ℕ}
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (u₁ u₂ : Fin Nrx → ℂ) (w₁ w₂ : Fin M → ℂ)
    (X : Matrix (Fin M) (Fin L) ℂ) (R : Matrix (Fin M) (Fin M) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    slepianBangsEntry Cinv (vecMulVec u₁ w₁ * X) (vecMulVec u₂ w₂ * X) =
      (L : ℂ) * conjQuadForm u₁ Cinv u₂ * conjQuadForm w₁ (entryConj R) w₂ :=
  InformationTheory.slepianBangsEntry_outer_mul hL hR

end OuterProductTrace

/-! ### 2. Mean Echo Derivatives (`HasDerivAt`) for CBF and CoMP -/

section EchoMeanDerivatives

/-- Mean reflected echo matrix `μ_{m,cbf} = (α_{mm} a_{mm} v_{mm}ᵀ) X_m` in CBF mode. -/
def cbfEchoMean {Nrx Ntx L : ℕ} (α : ℂ) (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) : Matrix (Fin Nrx) (Fin L) ℂ :=
  targetResponse α a v * X

theorem cbfEchoMean_def {Nrx Ntx L : ℕ} (α : ℂ) (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) :
    cbfEchoMean α a v X = targetResponse α a v * X := rfl

/-- Derivative `dμ_{m,cbf} / dθ_{mm} = α_{mm} (ȧ_{mm} v_{mm}ᵀ + a_{mm} v̇_{mm}ᵀ) X_m`
(Eq. (12)). -/
def cbfDmuTheta {Nrx Ntx L : ℕ} (α : ℂ) (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) : Matrix (Fin Nrx) (Fin L) ℂ :=
  α • ((vecMulVec adot v + vecMulVec a vdot) * X)

theorem cbfDmuTheta_def {Nrx Ntx L : ℕ} (α : ℂ) (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) :
    cbfDmuTheta α a adot v vdot X = α • ((vecMulVec adot v + vecMulVec a vdot) * X) := rfl

/-- Derivative `dμ_{m,cbf} / dα_{mm}^R = a_{mm} v_{mm}ᵀ X_m` (Eq. (13)). -/
def cbfDmuAlphaR {Nrx Ntx L : ℕ} (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) : Matrix (Fin Nrx) (Fin L) ℂ :=
  vecMulVec a v * X

theorem cbfDmuAlphaR_def {Nrx Ntx L : ℕ} (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) :
    cbfDmuAlphaR a v X = vecMulVec a v * X := rfl

private lemma hasDerivAt_outer_mul_entry {Nrx Ntx L : ℕ}
    (a adot : ℝ → Fin Nrx → ℂ) (v vdot : ℝ → Fin Ntx → ℂ) (θ₀ : ℝ)
    (ha : ∀ r, HasDerivAt (fun θ ↦ a θ r) (adot θ₀ r) θ₀)
    (hv : ∀ c, HasDerivAt (fun θ ↦ v θ c) (vdot θ₀ c) θ₀)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) (r : Fin Nrx) (l : Fin L) :
    HasDerivAt (fun θ ↦ (vecMulVec (a θ) (v θ) * X) r l)
      (((vecMulVec (adot θ₀) (v θ₀) + vecMulVec (a θ₀) (vdot θ₀)) * X) r l) θ₀ := by
  have hsum : HasDerivAt (fun θ ↦ ∑ c : Fin Ntx, a θ r * v θ c * X c l)
      (∑ c : Fin Ntx, (adot θ₀ r * v θ₀ c + a θ₀ r * vdot θ₀ c) * X c l) θ₀ := by
    refine HasDerivAt.fun_sum fun c _ ↦ ?_
    exact ((ha r).mul (hv c)).mul_const (X c l)
  convert hsum using 1
  · ext θ
    simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc]
  · simp [Matrix.mul_apply, vecMulVec_apply, add_mul]

/-- Entrywise derivative of `cbfEchoMean` with respect to angle `θ_{mm}` (Eq. (12)). -/
theorem hasDerivAt_cbfEchoMean_theta {Nrx Ntx L : ℕ} (α : ℂ)
    {a adot : ℝ → Fin Nrx → ℂ} {v vdot : ℝ → Fin Ntx → ℂ} {θ₀ : ℝ}
    (ha : ∀ r, HasDerivAt (fun θ ↦ a θ r) (adot θ₀ r) θ₀)
    (hv : ∀ c, HasDerivAt (fun θ ↦ v θ c) (vdot θ₀ c) θ₀)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) (r : Fin Nrx) (l : Fin L) :
    HasDerivAt (fun θ ↦ cbfEchoMean α (a θ) (v θ) X r l)
      (cbfDmuTheta α (a θ₀) (adot θ₀) (v θ₀) (vdot θ₀) X r l) θ₀ := by
  have h := (hasDerivAt_outer_mul_entry a adot v vdot θ₀ ha hv X r l).const_mul α
  convert h using 1
  · ext θ
    simp [cbfEchoMean, targetResponse_def, Matrix.smul_mul]
  · simp [cbfDmuTheta, smul_eq_mul]

/-- Entrywise derivative of `cbfEchoMean` with respect to `α_{mm}^R` (Eq. (13)). -/
theorem hasDerivAt_cbfEchoMean_alphaRe {Nrx Ntx L : ℕ} (αR αI : ℝ)
    (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ) (X : Matrix (Fin Ntx) (Fin L) ℂ)
    (r : Fin Nrx) (l : Fin L) :
    HasDerivAt
      (fun x : ℝ ↦ cbfEchoMean ((x : ℂ) + Complex.I * (αI : ℂ)) a v X r l)
      (cbfDmuAlphaR a v X r l) αR := by
  have hre : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + Complex.I * (αI : ℂ)) 1 αR := by
    simpa using (hasDerivAt_id αR).ofReal_comp.add_const (Complex.I * (αI : ℂ))
  have h := hre.mul_const ((vecMulVec a v * X) r l)
  convert h using 1
  · ext x
    simp [cbfEchoMean, targetResponse_def, Matrix.smul_mul]
  · simp [cbfDmuAlphaR]

/-- Wirtinger identity for `cbfEchoMean`:
`∂μ_{m,cbf} / ∂α_{mm}^I = j • (∂μ_{m,cbf} / ∂α_{mm}^R)`. -/
theorem hasDerivAt_cbfEchoMean_alphaIm {Nrx Ntx L : ℕ} (αR αI : ℝ)
    (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ) (X : Matrix (Fin Ntx) (Fin L) ℂ)
    (r : Fin Nrx) (l : Fin L) :
    HasDerivAt
      (fun y : ℝ ↦ cbfEchoMean ((αR : ℂ) + Complex.I * (y : ℂ)) a v X r l)
      ((Complex.I • cbfDmuAlphaR a v X) r l) αI := by
  have him : HasDerivAt (fun y : ℝ ↦ (αR : ℂ) + Complex.I * (y : ℂ)) Complex.I αI := by
    simpa using ((hasDerivAt_id αI).ofReal_comp.const_mul Complex.I).const_add (αR : ℂ)
  have h := him.mul_const ((vecMulVec a v * X) r l)
  convert h using 1
  · ext y
    simp [cbfEchoMean, targetResponse_def, Matrix.smul_mul]
  · simp [cbfDmuAlphaR, smul_eq_mul]

/-- Mean reflected echo matrix `μ_{m,cmp}` at BS `m` in CoMP mode (Eq. (17) setup). -/
def compEchoMean {J Nrx Ntx L : ℕ} (m : Fin J) (α : Fin J → ℂ) (a : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) :
    Matrix (Fin Nrx) (Fin L) ℂ :=
  targetResponse (α m) a (zeroPadVec J Ntx m (v m)) * (blockSelect J Ntx m * X) +
    ∑ n ∈ Finset.univ.erase m,
      targetResponse (α n) a (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X)

theorem compEchoMean_def {J Nrx Ntx L : ℕ} (m : Fin J) (α : Fin J → ℂ) (a : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) :
    compEchoMean m α a v X =
      targetResponse (α m) a (zeroPadVec J Ntx m (v m)) * (blockSelect J Ntx m * X) +
        ∑ n ∈ Finset.univ.erase m,
          targetResponse (α n) a (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X) := rfl

/-- Derivative `dμ_{m,cmp} / dθ_{mm}` in CoMP mode (Eq. (17)). -/
def compDmuTheta {J Nrx Ntx L : ℕ} (m : Fin J) (α : Fin J → ℂ)
    (a adot : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) : Matrix (Fin Nrx) (Fin L) ℂ :=
  α m • ((vecMulVec adot (zeroPadVec J Ntx m (v m)) +
      vecMulVec a (zeroPadVec J Ntx m vdotm)) * (blockSelect J Ntx m * X)) +
    ∑ n ∈ Finset.univ.erase m,
      α n • (vecMulVec adot (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X))

theorem compDmuTheta_def {J Nrx Ntx L : ℕ} (m : Fin J) (α : Fin J → ℂ)
    (a adot : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) :
    compDmuTheta m α a adot v vdotm X =
      α m • ((vecMulVec adot (zeroPadVec J Ntx m (v m)) +
          vecMulVec a (zeroPadVec J Ntx m vdotm)) * (blockSelect J Ntx m * X)) +
        ∑ n ∈ Finset.univ.erase m,
          α n • (vecMulVec adot (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X)) := rfl

/-- Derivative `dμ_{m,cmp} / dα_{mm}^R` in CoMP mode (Eq. (18)). -/
def compDmuAlphaR {J Nrx Ntx L : ℕ} (m : Fin J) (a : Fin Nrx → ℂ)
    (vm : Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) :
    Matrix (Fin Nrx) (Fin L) ℂ :=
  vecMulVec a (zeroPadVec J Ntx m vm) * (blockSelect J Ntx m * X)

theorem compDmuAlphaR_def {J Nrx Ntx L : ℕ} (m : Fin J) (a : Fin Nrx → ℂ)
    (vm : Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) :
    compDmuAlphaR m a vm X = vecMulVec a (zeroPadVec J Ntx m vm) * (blockSelect J Ntx m * X) :=
  rfl

/-- Entrywise derivative of `compEchoMean` with respect to `θ_{mm}` (Eq. (17)). -/
theorem hasDerivAt_compEchoMean_theta {J Nrx Ntx L : ℕ} (m : Fin J) (α : Fin J → ℂ)
    {a adot : ℝ → Fin Nrx → ℂ} {vm vdotm : ℝ → Fin Ntx → ℂ}
    (vOther : Fin J → Fin Ntx → ℂ) {θ₀ : ℝ}
    (ha : ∀ r, HasDerivAt (fun θ ↦ a θ r) (adot θ₀ r) θ₀)
    (hvm : ∀ c, HasDerivAt (fun θ ↦ vm θ c) (vdotm θ₀ c) θ₀)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ) (r : Fin Nrx) (l : Fin L) :
    let vFamily : ℝ → Fin J → Fin Ntx → ℂ :=
      fun θ n ↦ if n = m then vm θ else vOther n
    HasDerivAt (fun θ ↦ compEchoMean m α (a θ) (vFamily θ) X r l)
      (compDmuTheta m α (a θ₀) (adot θ₀) (vFamily θ₀) (vdotm θ₀) X r l) θ₀ := by
  intro vFamily
  have hzpad : ∀ idx : Fin (J * Ntx),
      HasDerivAt (fun θ ↦ zeroPadVec J Ntx m (vm θ) idx)
        (zeroPadVec J Ntx m (vdotm θ₀) idx) θ₀ := by
    intro idx
    by_cases hm : idx.divNat = m
    · simp only [zeroPadVec_def, hm, ↓reduceIte]
      exact hvm idx.modNat
    · simp only [zeroPadVec_def, hm, ↓reduceIte]
      exact hasDerivAt_const θ₀ (0 : ℂ)
  have hfirst :
      HasDerivAt
        (fun θ ↦ (targetResponse (α m) (a θ) (zeroPadVec J Ntx m (vm θ)) *
          (blockSelect J Ntx m * X)) r l)
        ((α m • ((vecMulVec (adot θ₀) (zeroPadVec J Ntx m (vm θ₀)) +
          vecMulVec (a θ₀) (zeroPadVec J Ntx m (vdotm θ₀))) *
            (blockSelect J Ntx m * X))) r l) θ₀ := by
    have h := (hasDerivAt_outer_mul_entry a adot
      (fun θ ↦ zeroPadVec J Ntx m (vm θ)) (fun _ ↦ zeroPadVec J Ntx m (vdotm θ₀))
      θ₀ ha hzpad (blockSelect J Ntx m * X) r l).const_mul (α m)
    convert h using 1
    ext θ
    simp [targetResponse_def, Matrix.smul_mul]
  have hsec :
      HasDerivAt
        (fun θ ↦ ∑ n ∈ Finset.univ.erase m,
          (targetResponse (α n) (a θ) (zeroPadVec J Ntx n (vOther n)) *
            (blockSelect J Ntx n * X)) r l)
        (∑ n ∈ Finset.univ.erase m,
          (α n • (vecMulVec (adot θ₀) (zeroPadVec J Ntx n (vOther n)) *
            (blockSelect J Ntx n * X))) r l) θ₀ := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have h := (hasDerivAt_outer_mul_entry a adot
      (fun _ ↦ zeroPadVec J Ntx n (vOther n)) (fun _ _ ↦ 0)
      θ₀ ha (fun c ↦ hasDerivAt_const θ₀ (zeroPadVec J Ntx n (vOther n) c))
      (blockSelect J Ntx n * X) r l).const_mul (α n)
    have hzero : vecMulVec (a θ₀) (fun _ : Fin (J * Ntx) ↦ (0 : ℂ)) = 0 := by
      ext i j
      simp [vecMulVec_apply]
    convert h using 1
    · ext θ
      simp [targetResponse_def, Matrix.smul_mul]
    · simp [hzero, smul_eq_mul]
  have hcomb := hfirst.add hsec
  convert hcomb using 1
  · ext θ
    simp only [compEchoMean, Matrix.add_apply, Matrix.sum_apply, vFamily, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_right]
    exact Finset.ne_of_mem_erase hn
  · simp only [compDmuTheta, Matrix.add_apply, Matrix.sum_apply, vFamily, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_right]
    exact Finset.ne_of_mem_erase hn

/-- Entrywise derivative of `compEchoMean` with respect to `α_{mm}^R` (Eq. (18)). -/
theorem hasDerivAt_compEchoMean_alphaRe {J Nrx Ntx L : ℕ} (m : Fin J)
    (αR αI : ℝ) (αOther : Fin J → ℂ) (a : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ)
    (r : Fin Nrx) (l : Fin L) :
    let αFamily : ℝ → Fin J → ℂ :=
      fun x n ↦ if n = m then (x : ℂ) + Complex.I * (αI : ℂ) else αOther n
    HasDerivAt (fun x : ℝ ↦ compEchoMean m (αFamily x) a v X r l)
      (compDmuAlphaR m a (v m) X r l) αR := by
  intro αFamily
  have hre : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + Complex.I * (αI : ℂ)) 1 αR := by
    simpa using (hasDerivAt_id αR).ofReal_comp.add_const (Complex.I * (αI : ℂ))
  have h := (hre.mul_const ((vecMulVec a (zeroPadVec J Ntx m (v m)) *
      (blockSelect J Ntx m * X)) r l)).add_const
    (∑ n ∈ Finset.univ.erase m,
      (targetResponse (αOther n) a (zeroPadVec J Ntx n (v n)) *
        (blockSelect J Ntx n * X)) r l)
  convert h using 1
  · ext x
    simp only [compEchoMean, αFamily, ↓reduceIte, Matrix.add_apply, Matrix.sum_apply,
      targetResponse_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_right]
    exact Finset.ne_of_mem_erase hn
  · simp [compDmuAlphaR]

/-- Wirtinger identity for `compEchoMean`:
`∂μ_{m,cmp} / ∂α_{mm}^I = j • (∂μ_{m,cmp} / ∂α_{mm}^R)`. -/
theorem hasDerivAt_compEchoMean_alphaIm {J Nrx Ntx L : ℕ} (m : Fin J)
    (αR αI : ℝ) (αOther : Fin J → ℂ) (a : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ)
    (r : Fin Nrx) (l : Fin L) :
    let αFamily : ℝ → Fin J → ℂ :=
      fun y n ↦ if n = m then (αR : ℂ) + Complex.I * (y : ℂ) else αOther n
    HasDerivAt (fun y : ℝ ↦ compEchoMean m (αFamily y) a v X r l)
      ((Complex.I • compDmuAlphaR m a (v m) X) r l) αI := by
  intro αFamily
  have him : HasDerivAt (fun y : ℝ ↦ (αR : ℂ) + Complex.I * (y : ℂ)) Complex.I αI := by
    simpa using ((hasDerivAt_id αI).ofReal_comp.const_mul Complex.I).const_add (αR : ℂ)
  have h := (him.mul_const ((vecMulVec a (zeroPadVec J Ntx m (v m)) *
      (blockSelect J Ntx m * X)) r l)).add_const
    (∑ n ∈ Finset.univ.erase m,
      (targetResponse (αOther n) a (zeroPadVec J Ntx n (v n)) *
        (blockSelect J Ntx n * X)) r l)
  convert h using 1
  · ext y
    simp only [compEchoMean, αFamily, ↓reduceIte, Matrix.add_apply, Matrix.sum_apply,
      targetResponse_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_right]
    exact Finset.ne_of_mem_erase hn
  · simp [compDmuAlphaR, smul_eq_mul]

end EchoMeanDerivatives

/-! ### 3. Rank-1 ICR Covariance Factorization and Positive-Definite Echo Covariances -/

section EchoCovariances

private lemma star_mul_self_eq_normSq (α : ℂ) :
    star α * α = (Complex.normSq α : ℂ) :=
  Complex.ext (by simp [Complex.normSq, mul_comm]) (by simp [Complex.normSq]; ring)

/-- Rank-1 ICR covariance factorization:
`G_{nm} R G_{nm}ᴴ = ‖α_{nm}‖² (v_{nm}ᴴ R* v_{nm}) a_{mm} a_{mm}ᴴ` for Hermitian `R`. -/
theorem targetResponse_mul_cov_mul_conjTranspose {Nrx Ntx : ℕ}
    (α : ℂ) (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) (hR : R.IsHermitian) :
    targetResponse α a v * R * (targetResponse α a v)ᴴ =
      ((Complex.normSq α : ℂ) * conjQuadForm v (entryConj R) v) • vecMulVec a (star a) := by
  ext r r'
  have hα : α * star α = (Complex.normSq α : ℂ) := by
    rw [mul_comm, star_mul_self_eq_normSq]
  have hquad : (∑ i : Fin Ntx, ∑ j : Fin Ntx, v j * R j i * star (v i)) =
      conjQuadForm v (entryConj R) v := by
    rw [conjQuadForm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [entryConj_apply, hR.apply j i]
    ac_rfl
  simp only [targetResponse_def, Matrix.smul_mul, Matrix.conjTranspose_smul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, vecMulVec_apply,
    Pi.star_apply, star_mul]
  rw [← hα, ← hquad]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ac_rfl

/-- CBF echo interference-plus-noise covariance matrix
`C_{m,cbf} = L ∑_{n ≠ m} G_{nm} W_n G_{nm}ᴴ + σ_R² I_{Nrx}` (Eq. (11)). -/
def cbfNoiseCov {J Nrx Ntx : ℕ} (L : ℕ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (W : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ) (m : Fin J) :
    Matrix (Fin Nrx) (Fin Nrx) ℂ :=
  (L : ℂ) • (∑ n ∈ Finset.univ.erase m, G n m * W n * (G n m)ᴴ) + (σRSq : ℂ) • 1

theorem cbfNoiseCov_def {J Nrx Ntx : ℕ} (L : ℕ) (σRSq : ℝ)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (W : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ) (m : Fin J) :
    cbfNoiseCov L σRSq G W m =
      (L : ℂ) • (∑ n ∈ Finset.univ.erase m, G n m * W n * (G n m)ᴴ) + (σRSq : ℂ) • 1 := rfl

/-- CoMP echo noise covariance matrix `C_{m,cmp} = σ_R² I_{Nrx}`. -/
def compNoiseCov (Nrx : ℕ) (σRSq : ℝ) : Matrix (Fin Nrx) (Fin Nrx) ℂ :=
  (σRSq : ℂ) • 1

theorem compNoiseCov_def (Nrx : ℕ) (σRSq : ℝ) :
    compNoiseCov Nrx σRSq = (σRSq : ℂ) • 1 := rfl

/-- CoMP noise covariance `C_{m,cmp} = σ_R² I_{Nrx}` is Hermitian positive definite when
`0 < σ_R²`. -/
theorem compNoiseCov_posDef {Nrx : ℕ} {σRSq : ℝ} (hσ : 0 < σRSq) :
    (compNoiseCov Nrx σRSq).PosDef := by
  have h1 : (1 : Matrix (Fin Nrx) (Fin Nrx) ℂ).PosDef := Matrix.PosDef.one
  have hsmul : compNoiseCov Nrx σRSq =
      (σRSq : ℝ) • (1 : Matrix (Fin Nrx) (Fin Nrx) ℂ) := by
    ext i j
    simp [compNoiseCov, Complex.real_smul]
  rw [hsmul]
  exact h1.smul hσ

/-- CBF echo covariance `C_{m,cbf}` is Hermitian positive definite whenever each `W_n` is
positive semidefinite and `0 < σ_R²`. -/
theorem cbfNoiseCov_posDef {J Nrx Ntx : ℕ} (L : ℕ) {σRSq : ℝ} (hσ : 0 < σRSq)
    (G : Fin J → Fin J → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (W : Fin J → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (hW : ∀ n, (W n).PosSemidef) (m : Fin J) :
    (cbfNoiseCov L σRSq G W m).PosDef := by
  have hicr : (∑ n ∈ Finset.univ.erase m, G n m * W n * (G n m)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun n _ ↦ (hW n).mul_mul_conjTranspose_same (G n m)
  have hicrL : ((L : ℂ) • ∑ n ∈ Finset.univ.erase m, G n m * W n * (G n m)ᴴ).PosSemidef := by
    have hsmul : ((L : ℂ) • ∑ n ∈ Finset.univ.erase m, G n m * W n * (G n m)ᴴ) =
        (L : ℝ) • ∑ n ∈ Finset.univ.erase m, G n m * W n * (G n m)ᴴ := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact hicr.smul (Nat.cast_nonneg L)
  exact (compNoiseCov_posDef hσ).posSemidef_add hicrL

/-- Single-cell (`J = 1`) reduction: `C_{0,cbf} = C_{0,cmp}`. -/
@[simp]
theorem cbfNoiseCov_one_cell {Nrx Ntx : ℕ} (L : ℕ) (σRSq : ℝ)
    (G : Fin 1 → Fin 1 → Matrix (Fin Nrx) (Fin Ntx) ℂ)
    (W : Fin 1 → Matrix (Fin Ntx) (Fin Ntx) ℂ) (m : Fin 1) :
    cbfNoiseCov L σRSq G W m = compNoiseCov Nrx σRSq := by
  obtain rfl : m = 0 := Fin.eq_zero m
  have hem : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext x
    simp [Fin.eq_zero x]
  rw [cbfNoiseCov, hem, Finset.sum_empty, smul_zero, zero_add, compNoiseCov]

end EchoCovariances

/-! ### 4. Proposition 1 (CBF FIM) and Proposition 2 (CoMP FIM) -/

section PropositionsOneAndTwo

/-- Exact cyclic-trace expansion of the CBF angle-angle Fisher information entry `F11_{m,cbf}`
with `‖α_{mm}‖²`. -/
theorem cbfF11_eq {Nrx Ntx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (α : ℂ) (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) (R : Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let dmuTheta := cbfDmuTheta α a adot v vdot X
    slepianBangsEntry Cinv dmuTheta dmuTheta =
      (L : ℂ) * (Complex.normSq α : ℂ) *
        (conjQuadForm adot Cinv adot * conjQuadForm v (entryConj R) v +
         conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) vdot +
         conjQuadForm a Cinv adot * conjQuadForm vdot (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) vdot) := by
  intro dmuTheta
  have hα : star α * α = (Complex.normSq α : ℂ) := star_mul_self_eq_normSq α
  dsimp only [dmuTheta, cbfDmuTheta]
  rw [slepianBangsEntry_smul_left, slepianBangsEntry_smul_right,
    Matrix.add_mul, slepianBangsEntry_add_left, slepianBangsEntry_add_right,
    slepianBangsEntry_add_right]
  rw [slepianBangsEntry_outer_mul Cinv adot adot v v X R hL hR,
    slepianBangsEntry_outer_mul Cinv adot a v vdot X R hL hR,
    slepianBangsEntry_outer_mul Cinv a adot vdot v X R hL hR,
    slepianBangsEntry_outer_mul Cinv a a vdot vdot X R hL hR,
    ← mul_assoc (star α), hα]
  ring

/-- Exact cyclic-trace expansion of the CBF angle-amplitude Fisher information entry
`F12_{m,cbf}` with `conj α_{mm}`. -/
theorem cbfF12_eq {Nrx Ntx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (α : ℂ) (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) (R : Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let dmuTheta := cbfDmuTheta α a adot v vdot X
    let dmuAlphaR := cbfDmuAlphaR a v X
    slepianBangsEntry Cinv dmuTheta dmuAlphaR =
      (L : ℂ) * star α *
        (conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) v) := by
  intro dmuTheta dmuAlphaR
  dsimp only [dmuTheta, dmuAlphaR, cbfDmuTheta, cbfDmuAlphaR]
  rw [slepianBangsEntry_smul_left, Matrix.add_mul, slepianBangsEntry_add_left,
    slepianBangsEntry_outer_mul Cinv adot a v v X R hL hR,
    slepianBangsEntry_outer_mul Cinv a a vdot v X R hL hR]
  ring

/-- Exact cyclic-trace expansion of the CBF amplitude-amplitude Fisher information entry
`F22_{m,cbf}`. -/
theorem cbfF22_eq {Nrx Ntx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (a : Fin Nrx → ℂ) (v : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) (R : Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let dmuAlphaR := cbfDmuAlphaR a v X
    slepianBangsEntry Cinv dmuAlphaR dmuAlphaR =
      (L : ℂ) * (conjQuadForm a Cinv a * conjQuadForm v (entryConj R) v) := by
  intro dmuAlphaR
  dsimp only [dmuAlphaR, cbfDmuAlphaR]
  rw [slepianBangsEntry_outer_mul Cinv a a v v X R hL hR]
  ring

/-- Real-gain specialization of the CBF angle-angle FIM entry: when `α.im = 0`, `‖α‖² = α²`,
matching the un-conjugated prefactor. -/
theorem cbfF11_eq_of_im_zero {Nrx Ntx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    {α : ℂ} (hα : α.im = 0) (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) (R : Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    slepianBangsEntry Cinv (cbfDmuTheta α a adot v vdot X) (cbfDmuTheta α a adot v vdot X) =
      (L : ℂ) * α ^ 2 *
        (conjQuadForm adot Cinv adot * conjQuadForm v (entryConj R) v +
         conjQuadForm adot Cinv a * conjQuadForm v (entryConj R) vdot +
         conjQuadForm a Cinv adot * conjQuadForm vdot (entryConj R) v +
         conjQuadForm a Cinv a * conjQuadForm vdot (entryConj R) vdot) := by
  have hsq : (Complex.normSq α : ℂ) = α ^ 2 := by
    have hconj : star α = α := Complex.conj_eq_iff_im.mpr hα
    calc
      (Complex.normSq α : ℂ) = star α * α := (star_mul_self_eq_normSq α).symm
      _ = α ^ 2 := by rw [hconj, sq]
  rw [cbfF11_eq Cinv α a adot v vdot X R hL hR, hsq]

private lemma comp_outer_block_eq {Nrx M L : ℕ}
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (u₁ u₂ : Fin Nrx → ℂ) (w₁ w₂ : Fin M → ℂ)
    (D₁ D₂ : Matrix (Fin M) (Fin M) ℂ) (hD₁ : D₁.IsHermitian) (hD₂ : D₂.IsHermitian)
    (X : Matrix (Fin M) (Fin L) ℂ) (R : Matrix (Fin M) (Fin M) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    slepianBangsEntry Cinv (vecMulVec u₁ w₁ * (D₁ * X)) (vecMulVec u₂ w₂ * (D₂ * X)) =
      (L : ℂ) * conjQuadForm u₁ Cinv u₂ *
        conjQuadForm w₁ (entryConj D₁ * entryConj R * (entryConj D₂)ᴴ) w₂ := by
  have hvec (u : Fin Nrx → ℂ) (w : Fin M → ℂ) (D : Matrix (Fin M) (Fin M) ℂ) :
      vecMulVec u w * (D * X) = vecMulVec u (Dᵀ *ᵥ w) * X := by
    rw [← Matrix.mul_assoc]
    congr 1
    ext r c
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ac_rfl
  rw [hvec u₁ w₁ D₁, hvec u₂ w₂ D₂,
    slepianBangsEntry_outer_mul Cinv u₁ u₂ (D₁ᵀ *ᵥ w₁) (D₂ᵀ *ᵥ w₂) X R hL hR]
  congr 1
  simp only [conjQuadForm_eq_sum, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    entryConj_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul]
  calc
    (∑ a : Fin M, ∑ d : Fin M,
      (∑ b : Fin M, star (w₁ b) * star (D₁ b a)) * star (R a d) * ∑ c : Fin M, D₂ c d * w₂ c)
      = ∑ a : Fin M, ∑ d : Fin M, ∑ b : Fin M, ∑ c : Fin M,
          star (w₁ b) * (D₁ a b * star (R a d) * star (D₂ d c)) * w₂ c := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hD₁.apply a b, ← hD₂.apply c d]
        ring
    _ = ∑ a : Fin M, ∑ b : Fin M, ∑ d : Fin M, ∑ c : Fin M,
          star (w₁ b) * (D₁ a b * star (R a d) * star (D₂ d c)) * w₂ c :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ b : Fin M, ∑ a : Fin M, ∑ d : Fin M, ∑ c : Fin M,
          star (w₁ b) * (D₁ a b * star (R a d) * star (D₂ d c)) * w₂ c :=
        Finset.sum_comm
    _ = ∑ b : Fin M, ∑ a : Fin M, ∑ c : Fin M, ∑ d : Fin M,
          star (w₁ b) * (D₁ a b * star (R a d) * star (D₂ d c)) * w₂ c :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ b : Fin M, ∑ c : Fin M, ∑ a : Fin M, ∑ d : Fin M,
          star (w₁ b) * (D₁ a b * star (R a d) * star (D₂ d c)) * w₂ c :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, ∑ a : Fin M,
          star (w₁ b) * (D₁ a b * star (R a d) * star (D₂ d c)) * w₂ c :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ b : Fin M, ∑ c : Fin M,
          star (w₁ b) * (∑ d : Fin M,
            (∑ a : Fin M, star (D₁ b a) * star (R a d)) * star (star (D₂ c d))) * w₂ c := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hD₁.apply a b, hD₂.apply d c]

/-- Exact 9-term expansion of the CoMP angle-angle Fisher information entry `F11_{m,comp}` with
repaired conjugates, repaired receive-steering vectors `a`/`ȧ` in cross terms, and full double sum
over `n, n' ≠ m`. -/
theorem compF11_eq {J Nrx Ntx L : ℕ} (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let D := fun n ↦ blockSelect J Ntx n
    let vp := fun n ↦ zeroPadVec J Ntx n (v n)
    let vpdotm := zeroPadVec J Ntx m vdotm
    let Rc := entryConj R
    let dmuTheta := compDmuTheta m α a adot v vdotm X
    slepianBangsEntry Cinv dmuTheta dmuTheta =
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
      (L : ℂ) * star (α m) * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
      (L : ℂ) * star (α m) * conjQuadForm a Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
      (L : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
      (L : ℂ) * α m * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
      (L : ℂ) * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
          star (α n) * α n' * conjQuadForm (vp n) (D n * Rc * (D n')ᴴ) (vp n')) := by
  intro D vp vpdotm Rc dmuTheta
  have hD_conj (n : Fin J) : entryConj (blockSelect J Ntx n) = blockSelect J Ntx n := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hn : i.divNat = n <;> simp [blockSelect_def, hn]
    · simp [blockSelect_def, hij]
  have hterm (u₁ u₂ : Fin Nrx → ℂ) (w₁ w₂ : Fin (J * Ntx) → ℂ) (n₁ n₂ : Fin J) :
      slepianBangsEntry Cinv (vecMulVec u₁ w₁ * (blockSelect J Ntx n₁ * X))
          (vecMulVec u₂ w₂ * (blockSelect J Ntx n₂ * X)) =
        (L : ℂ) * conjQuadForm u₁ Cinv u₂ *
          conjQuadForm w₁ (blockSelect J Ntx n₁ * entryConj R * (blockSelect J Ntx n₂)ᴴ) w₂ := by
    have h := comp_outer_block_eq Cinv u₁ u₂ w₁ w₂ (blockSelect J Ntx n₁) (blockSelect J Ntx n₂)
      (blockSelect_isHermitian J Ntx n₁) (blockSelect_isHermitian J Ntx n₂) X R hL hR
    rwa [hD_conj n₁, hD_conj n₂] at h
  have hα : star (α m) * α m = (Complex.normSq (α m) : ℂ) := star_mul_self_eq_normSq (α m)
  have hm_eq :
      (vecMulVec adot (zeroPadVec J Ntx m (v m)) +
        vecMulVec a (zeroPadVec J Ntx m vdotm)) * (blockSelect J Ntx m * X) =
      vecMulVec adot (vp m) * (blockSelect J Ntx m * X) +
        vecMulVec a vpdotm * (blockSelect J Ntx m * X) :=
    Matrix.add_mul _ _ _
  dsimp only [dmuTheta, compDmuTheta]
  rw [hm_eq, slepianBangsEntry_add_left, slepianBangsEntry_add_right, slepianBangsEntry_add_right]
  have h11 :
      slepianBangsEntry Cinv
        (α m • (vecMulVec adot (vp m) * (blockSelect J Ntx m * X) +
          vecMulVec a vpdotm * (blockSelect J Ntx m * X)))
        (α m • (vecMulVec adot (vp m) * (blockSelect J Ntx m * X) +
          vecMulVec a vpdotm * (blockSelect J Ntx m * X))) =
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (L : ℂ) * (Complex.normSq (α m) : ℂ) *
        conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm := by
    rw [slepianBangsEntry_smul_left, slepianBangsEntry_smul_right,
      slepianBangsEntry_add_left, slepianBangsEntry_add_right, slepianBangsEntry_add_right,
      hterm adot adot (vp m) (vp m) m m, hterm adot a (vp m) vpdotm m m,
      hterm a adot vpdotm (vp m) m m, hterm a a vpdotm vpdotm m m,
      ← mul_assoc (star (α m)), hα]
    dsimp only [D, Rc]
    ring
  have h12 :
      slepianBangsEntry Cinv
        (α m • (vecMulVec adot (vp m) * (blockSelect J Ntx m * X) +
          vecMulVec a vpdotm * (blockSelect J Ntx m * X)))
        (∑ n ∈ Finset.univ.erase m,
          α n • (vecMulVec adot (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X))) =
      (L : ℂ) * star (α m) * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
      (L : ℂ) * star (α m) * conjQuadForm a Cinv adot *
        (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) := by
    rw [slepianBangsEntry_smul_left, slepianBangsEntry_sum_right]
    simp_rw [slepianBangsEntry_smul_right, slepianBangsEntry_add_left,
      hterm adot adot (vp m) _ m _, hterm a adot vpdotm _ m _]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [vp, D, Rc]
    ring
  have h21 :
      slepianBangsEntry Cinv
        (∑ n ∈ Finset.univ.erase m,
          α n • (vecMulVec adot (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X)))
        (α m • (vecMulVec adot (vp m) * (blockSelect J Ntx m * X) +
          vecMulVec a vpdotm * (blockSelect J Ntx m * X))) =
      (L : ℂ) * α m * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m,
          star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
      (L : ℂ) * α m * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m,
          star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) := by
    rw [slepianBangsEntry_smul_right, slepianBangsEntry_sum_left]
    simp_rw [slepianBangsEntry_smul_left, slepianBangsEntry_add_right,
      hterm adot adot _ (vp m) _ m, hterm adot a _ vpdotm _ m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [vp, D, Rc]
    ring
  have h22 :
      slepianBangsEntry Cinv
        (∑ n ∈ Finset.univ.erase m,
          α n • (vecMulVec adot (zeroPadVec J Ntx n (v n)) * (blockSelect J Ntx n * X)))
        (∑ n' ∈ Finset.univ.erase m,
          α n' • (vecMulVec adot (zeroPadVec J Ntx n' (v n')) * (blockSelect J Ntx n' * X))) =
      (L : ℂ) * conjQuadForm adot Cinv adot *
        (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
          star (α n) * α n' * conjQuadForm (vp n) (D n * Rc * (D n')ᴴ) (vp n')) := by
    simp_rw [slepianBangsEntry_sum_left, slepianBangsEntry_sum_right,
      slepianBangsEntry_smul_left, slepianBangsEntry_smul_right, hterm adot adot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    dsimp only [vp, D, Rc]
    ring
  rw [h11, h12, h21, h22]
  ring

/-- Exact 3-term expansion of the CoMP angle-amplitude Fisher information entry `F12_{m,comp}`
with `conj α_{mm}` and `conj α_{nm}`. -/
theorem compF12_eq {J Nrx Ntx L : ℕ} (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let D := fun n ↦ blockSelect J Ntx n
    let vp := fun n ↦ zeroPadVec J Ntx n (v n)
    let vpdotm := zeroPadVec J Ntx m vdotm
    let Rc := entryConj R
    let dmuTheta := compDmuTheta m α a adot v vdotm X
    let dmuAlphaR := compDmuAlphaR m a (v m) X
    slepianBangsEntry Cinv dmuTheta dmuAlphaR =
      (L : ℂ) * star (α m) * conjQuadForm adot Cinv a *
        conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
      (L : ℂ) * star (α m) * conjQuadForm a Cinv a *
        conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
      (L : ℂ) * conjQuadForm adot Cinv a *
        (∑ n ∈ Finset.univ.erase m,
          star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) := by
  intro D vp vpdotm Rc dmuTheta dmuAlphaR
  have hD_conj (n : Fin J) : entryConj (blockSelect J Ntx n) = blockSelect J Ntx n := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hn : i.divNat = n <;> simp [blockSelect_def, hn]
    · simp [blockSelect_def, hij]
  have hterm (u₁ u₂ : Fin Nrx → ℂ) (w₁ w₂ : Fin (J * Ntx) → ℂ) (n₁ n₂ : Fin J) :
      slepianBangsEntry Cinv (vecMulVec u₁ w₁ * (blockSelect J Ntx n₁ * X))
          (vecMulVec u₂ w₂ * (blockSelect J Ntx n₂ * X)) =
        (L : ℂ) * conjQuadForm u₁ Cinv u₂ *
          conjQuadForm w₁ (blockSelect J Ntx n₁ * entryConj R * (blockSelect J Ntx n₂)ᴴ) w₂ := by
    have h := comp_outer_block_eq Cinv u₁ u₂ w₁ w₂ (blockSelect J Ntx n₁) (blockSelect J Ntx n₂)
      (blockSelect_isHermitian J Ntx n₁) (blockSelect_isHermitian J Ntx n₂) X R hL hR
    rwa [hD_conj n₁, hD_conj n₂] at h
  dsimp only [dmuTheta, dmuAlphaR, compDmuTheta, compDmuAlphaR]
  rw [slepianBangsEntry_add_left, slepianBangsEntry_smul_left, Matrix.add_mul,
    slepianBangsEntry_add_left, hterm adot a (vp m) (vp m) m m, hterm a a vpdotm (vp m) m m,
    slepianBangsEntry_sum_left]
  simp_rw [slepianBangsEntry_smul_left, hterm adot a]
  simp only [Finset.mul_sum]
  dsimp only [vp, D, Rc]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring

/-- Exact expansion of the CoMP amplitude-amplitude Fisher information entry `F22_{m,comp}`. -/
theorem compF22_eq {J Nrx Ntx L : ℕ} (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (a : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ)
    (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (hL : (L : ℂ) ≠ 0) (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let D := fun n ↦ blockSelect J Ntx n
    let vp := fun n ↦ zeroPadVec J Ntx n (v n)
    let Rc := entryConj R
    let dmuAlphaR := compDmuAlphaR m a (v m) X
    slepianBangsEntry Cinv dmuAlphaR dmuAlphaR =
      (L : ℂ) * conjQuadForm a Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) := by
  intro D vp Rc dmuAlphaR
  have hD_conj : entryConj (D m) = D m := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hm : i.divNat = m <;> simp [D, blockSelect_def, hm]
    · simp [D, blockSelect_def, hij]
  have h := comp_outer_block_eq Cinv a a (vp m) (vp m) (D m) (D m)
    (blockSelect_isHermitian J Ntx m) (blockSelect_isHermitian J Ntx m) X R hL hR
  rw [hD_conj] at h
  simpa only [dmuAlphaR, compDmuAlphaR, mul_assoc] using h

/-- Single-cell (`J = 1`) coincidence of CoMP and CBF `3 × 3` Fisher Information Matrices:
when `J = 1`, the inter-cell bi-static sums vanish and `compDmuTheta` / `compDmuAlphaR`
yield the exact same `3 × 3` FIM as `cbfDmuTheta` / `cbfDmuAlphaR`. -/
theorem compFim_one_cell {Nrx Ntx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (α : Fin 1 → ℂ) (a adot : Fin Nrx → ℂ) (v : Fin 1 → Fin Ntx → ℂ) (vdot0 : Fin Ntx → ℂ)
    (X : Matrix (Fin Ntx) (Fin L) ℂ) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx :=
      { toFun := fun i ↦ i.modNat
        invFun := fun i ↦ ⟨i.1, by simp [i.2]⟩
        left_inv := fun i ↦ by
          ext
          simp [Fin.modNat, Nat.mod_eq_of_lt (by simpa using i.2)]
        right_inv := fun i ↦ by
          ext
          simp [Fin.modNat, Nat.mod_eq_of_lt i.2] }
    let Xcmp : Matrix (Fin (1 * Ntx)) (Fin L) ℂ := X.submatrix eIdx id
    let dmuThetaCbf := cbfDmuTheta (α 0) a adot (v 0) vdot0 X
    let dmuAlphaRCbf := cbfDmuAlphaR a (v 0) X
    let dmuThetaCmp := compDmuTheta 0 α a adot v vdot0 Xcmp
    let dmuAlphaRCmp := compDmuAlphaR 0 a (v 0) Xcmp
    slepianBangsFim
      (slepianBangsEntry Cinv dmuThetaCmp dmuThetaCmp)
      (slepianBangsEntry Cinv dmuThetaCmp dmuAlphaRCmp)
      (slepianBangsEntry Cinv dmuAlphaRCmp dmuAlphaRCmp) =
    slepianBangsFim
      (slepianBangsEntry Cinv dmuThetaCbf dmuThetaCbf)
      (slepianBangsEntry Cinv dmuThetaCbf dmuAlphaRCbf)
      (slepianBangsEntry Cinv dmuAlphaRCbf dmuAlphaRCbf) := by
  intro eIdx Xcmp dmuThetaCbf dmuAlphaRCbf dmuThetaCmp dmuAlphaRCmp
  have hem : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext x
    simp [Fin.eq_zero x]
  have hzpad (w : Fin Ntx → ℂ) (i : Fin (1 * Ntx)) :
      zeroPadVec 1 Ntx 0 w i = w (eIdx i) := by
    have hi : i.divNat = 0 := Fin.eq_zero _
    simp [zeroPadVec_def, hi, eIdx]
  have hmul_eq (u : Fin Nrx → ℂ) (w : Fin Ntx → ℂ) :
      vecMulVec u (zeroPadVec 1 Ntx 0 w) * (blockSelect 1 Ntx 0 * Xcmp) = vecMulVec u w * X := by
    rw [blockSelect_one_cell, Matrix.one_mul]
    ext r l
    simp only [Matrix.mul_apply, vecMulVec_apply, hzpad, Xcmp]
    refine Equiv.sum_comp eIdx (fun c ↦ u r * w c * X c l)
  have htheta : dmuThetaCmp = dmuThetaCbf := by
    simp only [dmuThetaCmp, compDmuTheta, hem, Finset.sum_empty, add_zero, Matrix.add_mul,
      hmul_eq, dmuThetaCbf, cbfDmuTheta]
  have halpha : dmuAlphaRCmp = dmuAlphaRCbf := by
    simp only [dmuAlphaRCmp, compDmuAlphaR, hmul_eq, dmuAlphaRCbf, cbfDmuAlphaR]
  rw [htheta, halpha]

end PropositionsOneAndTwo

/-! ### 5. Schur-Complement CRB LMI Equivalence and Covariance-Parameterized FIMs -/

section SchurComplementAndCovFim

/-- `4 × 4` block LMI matrix `[[F, e_l]; [e_lᵀ, t]]` over `Fin 3 ⊕ Fin 1` for CRB epigraph
constraints (Eqs. (19a), (38a), (48a), (62a)). -/
def schurLmi4 (F : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3) (t : ℝ) :
    Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks F
    (Matrix.of fun i (_ : Fin 1) ↦ if i = l then 1 else 0)
    (Matrix.of fun (_ : Fin 1) j ↦ if j = l then 1 else 0)
    (Matrix.of fun _ _ ↦ t)

theorem schurLmi4_def (F : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3) (t : ℝ) :
    schurLmi4 F l t = Matrix.fromBlocks F (Matrix.of fun i (_ : Fin 1) ↦ if i = l then 1 else 0)
      (Matrix.of fun (_ : Fin 1) j ↦ if j = l then 1 else 0) (Matrix.of fun _ _ ↦ t) := rfl

theorem schurLmi4_convex_comb (F₁ F₂ : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3)
    (t₁ t₂ a b : ℝ) (hab : a + b = 1) :
    schurLmi4 (a • F₁ + b • F₂) l (a * t₁ + b * t₂) =
      a • schurLmi4 F₁ l t₁ + b • schurLmi4 F₂ l t₂ := by
  ext (i | i) (j | j) <;> simp only [schurLmi4_def, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  all_goals split_ifs <;> simp [hab]

/-- Schur complement equivalence for CRB epigraphs: when `F` is positive definite,
`[[F, e_l]; [e_lᵀ, t]] ⪰ 0` if and only if `F⁻¹ l l ≤ t`. -/
theorem schurLmi4_posSemidef_iff_crb_le {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.PosDef)
    (l : Fin 3) (t : ℝ) :
    (schurLmi4 F l t).PosSemidef ↔ F⁻¹ l l ≤ t := by
  let _ := hF.isUnit.invertible
  let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = l then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t
  have hB : Bᴴ = Matrix.of fun (_ : Fin 1) j ↦ if j = l then 1 else 0 := by ext i j; simp [B]
  rw [schurLmi4_def, ← hB, hF.fromBlocks₁₁ B D]
  have hdiag : D - Bᴴ * F⁻¹ * B = Matrix.diagonal fun _ : Fin 1 ↦ t - F⁻¹ l l := by
    ext i j; fin_cases i; fin_cases j; simp [D, B, Matrix.mul_apply]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]; simp [sub_nonneg]

/-- Strict positivity of every diagonal CRB entry `F⁻¹ l l` when `F` is positive definite. -/
theorem crb_diag_pos {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.PosDef) (l : Fin 3) : 0 < F⁻¹ l l :=
  hF.inv.diag_pos

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.1.fromBlocks Matrix.conjTranspose_zero hD.1) fun x ↦ ?_
  · have hquad : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib]
    rw [hquad]; exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- Loewner monotonicity of diagonal CRB entries: if `F₁` and `F₂` are positive definite and
`F₁ ≤ F₂` in the Loewner order, then `F₂⁻¹ l l ≤ F₁⁻¹ l l`. -/
theorem crb_diag_antitone {F₁ F₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF1 : F₁.PosDef) (hF2 : F₂.PosDef) (hle : F₁ ≤ F₂) (l : Fin 3) :
    F₂⁻¹ l l ≤ F₁⁻¹ l l := by
  rw [← schurLmi4_posSemidef_iff_crb_le hF2 l (F₁⁻¹ l l)]
  have h1 := (schurLmi4_posSemidef_iff_crb_le hF1 l (F₁⁻¹ l l)).mpr le_rfl
  have hdiff : schurLmi4 F₂ l (F₁⁻¹ l l) =
      schurLmi4 F₁ l (F₁⁻¹ l l) + Matrix.fromBlocks (F₂ - F₁) 0 0 0 := by
    ext (i | i) (j | j) <;> simp [schurLmi4_def]
  rw [hdiff]
  exact h1.add (posSemidef_fromBlocks_diag (Matrix.le_iff.mp hle) Matrix.PosSemidef.zero)

/-- `3 × 3` real CBF Fisher Information Matrix as an `ℝ`-linear function of the BS transmit
covariance matrix `R = ∑_{k=1}^K W_{mk}` for fixed interference-plus-noise inverse `Cinv`
(Eqs. (8)–(10)). -/
noncomputable def cbfFimOfCov {Nrx Ntx : ℕ} (L : ℕ) (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : ℂ)
    (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Rc := entryConj R
  slepianBangsFim
    ((L : ℂ) * (Complex.normSq α : ℂ) * (conjQuadForm adot Cinv adot * conjQuadForm v Rc v +
      conjQuadForm adot Cinv a * conjQuadForm v Rc vdot +
      conjQuadForm a Cinv adot * conjQuadForm vdot Rc v +
      conjQuadForm a Cinv a * conjQuadForm vdot Rc vdot))
    ((L : ℂ) * star α * (conjQuadForm adot Cinv a * conjQuadForm v Rc v +
      conjQuadForm a Cinv a * conjQuadForm vdot Rc v))
    ((L : ℂ) * (conjQuadForm a Cinv a * conjQuadForm v Rc v))

theorem cbfFimOfCov_def {Nrx Ntx : ℕ} (L : ℕ) (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : ℂ)
    (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ)
    (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfFimOfCov L Cinv α a adot v vdot R =
      let Rc := entryConj R
      slepianBangsFim
        ((L : ℂ) * (Complex.normSq α : ℂ) * (conjQuadForm adot Cinv adot * conjQuadForm v Rc v +
          conjQuadForm adot Cinv a * conjQuadForm v Rc vdot +
          conjQuadForm a Cinv adot * conjQuadForm vdot Rc v +
          conjQuadForm a Cinv a * conjQuadForm vdot Rc vdot))
        ((L : ℂ) * star α * (conjQuadForm adot Cinv a * conjQuadForm v Rc v +
          conjQuadForm a Cinv a * conjQuadForm vdot Rc v))
        ((L : ℂ) * (conjQuadForm a Cinv a * conjQuadForm v Rc v)) := rfl

private lemma entryConj_add {m n : Type*} (A B : Matrix m n ℂ) :
    entryConj (A + B) = entryConj A + entryConj B := by ext i j; simp [entryConj_apply]

private lemma entryConj_real_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℂ) :
    entryConj (c • A) = c • entryConj A := by
  ext i j; simp [entryConj_apply, Complex.real_smul]

private lemma conjQuadForm_add_mid {n : ℕ} (u₁ : Fin n → ℂ) (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ)
    (u₂ : Fin n → ℂ) :
    conjQuadForm u₁ (M₁ + M₂) u₂ = conjQuadForm u₁ M₁ u₂ + conjQuadForm u₁ M₂ u₂ := by
  simp only [conjQuadForm_eq_sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma conjQuadForm_real_smul_mid {n : ℕ} (u₁ : Fin n → ℂ) (c : ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (u₂ : Fin n → ℂ) :
    conjQuadForm u₁ (c • M) u₂ = (c : ℂ) * conjQuadForm u₁ M u₂ := by
  simp only [conjQuadForm_eq_sum, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem cbfFimOfCov_add {Nrx Ntx : ℕ} (L : ℕ) (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : ℂ)
    (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ) (R₁ R₂ : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfFimOfCov L Cinv α a adot v vdot (R₁ + R₂) =
      cbfFimOfCov L Cinv α a adot v vdot R₁ + cbfFimOfCov L Cinv α a adot v vdot R₂ := by
  simp only [cbfFimOfCov_def, entryConj_add, conjQuadForm_add_mid]
  rw [← InformationTheory.slepianBangsFim_add]; congr 1 <;> ring

theorem cbfFimOfCov_smul {Nrx Ntx : ℕ} (L : ℕ) (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : ℂ)
    (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ) (c : ℝ) (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) :
    cbfFimOfCov L Cinv α a adot v vdot (c • R) = c • cbfFimOfCov L Cinv α a adot v vdot R := by
  simp only [cbfFimOfCov_def, entryConj_real_smul, conjQuadForm_real_smul_mid]
  rw [← InformationTheory.slepianBangsFim_real_smul]; congr 1 <;> ring

/-- Agreement of `cbfFimOfCov` with the Slepian–Bangs FIM when `(1 / L) • (X Xᴴ) = R`. -/
theorem cbfFimOfCov_eq_slepianBangsFim {Nrx Ntx L : ℕ} (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ)
    (α : ℂ) (a adot : Fin Nrx → ℂ) (v vdot : Fin Ntx → ℂ) (X : Matrix (Fin Ntx) (Fin L) ℂ)
    (R : Matrix (Fin Ntx) (Fin Ntx) ℂ) (hL : (L : ℂ) ≠ 0)
    (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let dmuTheta := cbfDmuTheta α a adot v vdot X
    let dmuAlphaR := cbfDmuAlphaR a v X
    cbfFimOfCov L Cinv α a adot v vdot R =
      slepianBangsFim (slepianBangsEntry Cinv dmuTheta dmuTheta)
        (slepianBangsEntry Cinv dmuTheta dmuAlphaR)
        (slepianBangsEntry Cinv dmuAlphaR dmuAlphaR) := by
  intro dmuTheta dmuAlphaR
  rw [cbfFimOfCov_def, cbfF11_eq Cinv α a adot v vdot X R hL hR,
    cbfF12_eq Cinv α a adot v vdot X R hL hR, cbfF22_eq Cinv a v X R hL hR]

/-- `3 × 3` real CoMP Fisher Information Matrix for target `m` as an `ℝ`-linear function of the
joint transmit covariance matrix `R = ∑_{k=1}^{JK} W_k` (Eqs. (14)–(16)). -/
noncomputable def compFimOfCov {J Nrx Ntx : ℕ} (L : ℕ) (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := fun n ↦ blockSelect J Ntx n
  let vp := fun n ↦ zeroPadVec J Ntx n (v n)
  let vpdotm := zeroPadVec J Ntx m vdotm
  let Rc := entryConj R
  slepianBangsFim
    ((L : ℂ) * (Complex.normSq (α m) : ℂ) *
      conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
     (L : ℂ) * (Complex.normSq (α m) : ℂ) *
      conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
     (L : ℂ) * (Complex.normSq (α m) : ℂ) *
      conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
     (L : ℂ) * (Complex.normSq (α m) : ℂ) *
      conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
     (L : ℂ) * star (α m) * conjQuadForm adot Cinv adot *
      (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
     (L : ℂ) * star (α m) * conjQuadForm a Cinv adot *
      (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
     (L : ℂ) * α m * conjQuadForm adot Cinv adot *
      (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
     (L : ℂ) * α m * conjQuadForm adot Cinv a *
      (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
     (L : ℂ) * conjQuadForm adot Cinv adot *
      (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
        star (α n) * α n' * conjQuadForm (vp n) (D n * Rc * (D n')ᴴ) (vp n')))
    ((L : ℂ) * star (α m) * conjQuadForm adot Cinv a *
      conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
     (L : ℂ) * star (α m) * conjQuadForm a Cinv a *
      conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
     (L : ℂ) * conjQuadForm adot Cinv a *
      (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)))
    ((L : ℂ) * conjQuadForm a Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m))

theorem compFimOfCov_def {J Nrx Ntx : ℕ} (L : ℕ) (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ)
    (a adot : Fin Nrx → ℂ) (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compFimOfCov L m Cinv α a adot v vdotm R =
      let D := fun n ↦ blockSelect J Ntx n
      let vp := fun n ↦ zeroPadVec J Ntx n (v n)
      let vpdotm := zeroPadVec J Ntx m vdotm
      let Rc := entryConj R
      slepianBangsFim
        ((L : ℂ) * (Complex.normSq (α m) : ℂ) *
          conjQuadForm adot Cinv adot * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
         (L : ℂ) * (Complex.normSq (α m) : ℂ) *
          conjQuadForm adot Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) vpdotm +
         (L : ℂ) * (Complex.normSq (α m) : ℂ) *
          conjQuadForm a Cinv adot * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
         (L : ℂ) * (Complex.normSq (α m) : ℂ) *
          conjQuadForm a Cinv a * conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) vpdotm +
         (L : ℂ) * star (α m) * conjQuadForm adot Cinv adot *
          (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm (vp m) (D m * Rc * (D n)ᴴ) (vp n)) +
         (L : ℂ) * star (α m) * conjQuadForm a Cinv adot *
          (∑ n ∈ Finset.univ.erase m, α n * conjQuadForm vpdotm (D m * Rc * (D n)ᴴ) (vp n)) +
         (L : ℂ) * α m * conjQuadForm adot Cinv adot *
          (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)) +
         (L : ℂ) * α m * conjQuadForm adot Cinv a *
          (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) vpdotm) +
         (L : ℂ) * conjQuadForm adot Cinv adot *
          (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
            star (α n) * α n' * conjQuadForm (vp n) (D n * Rc * (D n')ᴴ) (vp n')))
        ((L : ℂ) * star (α m) * conjQuadForm adot Cinv a *
          conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m) +
         (L : ℂ) * star (α m) * conjQuadForm a Cinv a *
          conjQuadForm vpdotm (D m * Rc * (D m)ᴴ) (vp m) +
         (L : ℂ) * conjQuadForm adot Cinv a *
          (∑ n ∈ Finset.univ.erase m, star (α n) * conjQuadForm (vp n) (D n * Rc * (D m)ᴴ) (vp m)))
        ((L : ℂ) * conjQuadForm a Cinv a * conjQuadForm (vp m) (D m * Rc * (D m)ᴴ) (vp m)) := rfl

private lemma block_sandwich_add {n : ℕ} (D₁ D₂ R₁ R₂ : Matrix (Fin n) (Fin n) ℂ) :
    D₁ * entryConj (R₁ + R₂) * D₂ᴴ = D₁ * entryConj R₁ * D₂ᴴ + D₁ * entryConj R₂ * D₂ᴴ := by
  rw [entryConj_add, Matrix.mul_add, Matrix.add_mul]

private lemma block_sandwich_smul {n : ℕ} (c : ℝ) (D₁ D₂ R : Matrix (Fin n) (Fin n) ℂ) :
    D₁ * entryConj (c • R) * D₂ᴴ = c • (D₁ * entryConj R * D₂ᴴ) := by
  rw [entryConj_real_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem compFimOfCov_add {J Nrx Ntx : ℕ} (L : ℕ) (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ) (a adot : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ)
    (R₁ R₂ : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compFimOfCov L m Cinv α a adot v vdotm (R₁ + R₂) =
      compFimOfCov L m Cinv α a adot v vdotm R₁ + compFimOfCov L m Cinv α a adot v vdotm R₂ := by
  simp only [compFimOfCov_def, block_sandwich_add, conjQuadForm_add_mid, mul_add,
    Finset.sum_add_distrib]
  rw [← InformationTheory.slepianBangsFim_add]; congr 1 <;> ring

theorem compFimOfCov_smul {J Nrx Ntx : ℕ} (L : ℕ) (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ) (a adot : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ) (c : ℝ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) :
    compFimOfCov L m Cinv α a adot v vdotm (c • R) =
      c • compFimOfCov L m Cinv α a adot v vdotm R := by
  simp only [compFimOfCov_def, block_sandwich_smul, conjQuadForm_real_smul_mid]
  simp_rw [mul_left_comm _ (c : ℂ), ← Finset.mul_sum]
  rw [← InformationTheory.slepianBangsFim_real_smul]; congr 1 <;> ring

/-- Agreement of `compFimOfCov` with the Slepian–Bangs FIM for `(1 / L) • (X Xᴴ) = R`. -/
theorem compFimOfCov_eq_slepianBangsFim {J Nrx Ntx L : ℕ} (m : Fin J)
    (Cinv : Matrix (Fin Nrx) (Fin Nrx) ℂ) (α : Fin J → ℂ) (a adot : Fin Nrx → ℂ)
    (v : Fin J → Fin Ntx → ℂ) (vdotm : Fin Ntx → ℂ) (X : Matrix (Fin (J * Ntx)) (Fin L) ℂ)
    (R : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (hL : (L : ℂ) ≠ 0)
    (hR : ((1 : ℂ) / (L : ℂ)) • (X * Xᴴ) = R) :
    let dmuTheta := compDmuTheta m α a adot v vdotm X
    let dmuAlphaR := compDmuAlphaR m a (v m) X
    compFimOfCov L m Cinv α a adot v vdotm R = slepianBangsFim
      (slepianBangsEntry Cinv dmuTheta dmuTheta) (slepianBangsEntry Cinv dmuTheta dmuAlphaR)
      (slepianBangsEntry Cinv dmuAlphaR dmuAlphaR) := by
  intro dmuTheta dmuAlphaR
  rw [compFimOfCov_def, compF11_eq m Cinv α a adot v vdotm X R hL hR,
    compF12_eq m Cinv α a adot v vdotm X R hL hR, compF22_eq m Cinv a v X R hL hR]

end SchurComplementAndCovFim

end Papers.arxiv_2402_18387
