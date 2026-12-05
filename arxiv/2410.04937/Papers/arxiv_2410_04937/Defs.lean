module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Afham, Chris Ferrie,
   "Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance",
   arXiv:2410.04937, https://arxiv.org/abs/2410.04937, DOI: https://doi.org/10.1063/5.0252803.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.Analysis.Matrix.Polar

/-!
# Core Definitions for Generalized Quantum Fidelities and Bures-Wasserstein Geometry

This module defines the shared matrix-analytic, information-theoretic, and Riemannian-geometric
objects studied in A. Afham and Chris Ferrie, *"Riemannian-geometric generalizations of quantum
fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937` (*Journal of Mathematical Physics*,
2025, DOI: `10.1063/5.0252803`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- **Polar factor, positive-spectrum square root, and symmetrized division**:
  `polarFactor`, `HasPosRealSpectrum`, `posSpecSqrt`, `symmDiv`, `pureState`.
- **Classical, named, and generalized quantum fidelities**:
  `classicalFidelity`, `uhlmannFidelity`, `holevoFidelity`, `matsumotoFidelity`,
  `logEuclideanFidelity`, `zFidelity`, `generalizedFidelity`, `generalizedFidelityUnitary`,
  `polarFidelity`, `meanUnitaryFactor`, `interiorFidelity`.
- **Bures-Wasserstein, Hellinger, and generalized Bures distances**:
  `buresDistSq`, `buresDist`, `hellingerDistSq`, `generalizedBuresDistSq`, `generalizedBuresDist`.
- **Riemannian metrics, exponential/logarithmic maps, geodesics, and squared distances on
  positive definite matrices**:
  `eucInner`, `bwInner`, `aiInner`, `eucNormSq`, `bwNormSq`, `aiNormSq`,
  `eucExp`, `bwExp`, `aiExp`, `eucLog`, `bwLog`, `aiLog`,
  `eucGeodesic`, `bwGeodesic`, `aiGeodesic`, `eucDistSq`, `aiDistSq`.

## Source correspondence

- `main.tex`, Section 1 (Equations 1–9) and Table 1.
- Section 2, Table 2, Equations 10–17.
- Section 3.1, Definition 3.1 (`generalizedFidelity`) and Section 3.2, Definition 3.2
  (`generalizedBuresDistSq`, `generalizedBuresDist`).
- Section 4.2 and Section 5,
  Equation 82 and Definition 5.2 (`polarFidelity`, `interiorFidelity`).
- Appendix A.1, Definition A.1 (reusing `TauCeti.geometricMean` and
  `Matrix.weightedGeometricMean`).

## Formalization Notes

None in this module (see `Papers/arxiv_2410_04937/README.md`, `## Formalization Notes`, for
statement discrepancies addressed in downstream modules).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder

/-! ### 1. Polar Factor, Positive-Spectrum Square Root, and Matrix Operations -/

section MatrixOps

/-- Rank-one outer product $|\psi\rangle\langle\psi|$ associated with a vector
$\psi \in \mathbb{C}^m$. -/
def pureState {m : Type*} (ψ : EuclideanSpace ℂ m) : Matrix m m ℂ :=
  Matrix.vecMulVec ψ (star ψ)

theorem pureState_def {m : Type*} (ψ : EuclideanSpace ℂ m) :
    pureState ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

@[simp, grind =]
theorem pureState_apply {m : Type*} (ψ : EuclideanSpace ℂ m) (i j : m) :
    pureState ψ i j = ψ i * star (ψ j) := by rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitary polar factor $\mathrm{Pol}(A) = A (\sqrt{A^* A})^{-1}$ of a square complex matrix
$A$. -/
def polarFactor (A : Matrix n n ℂ) : Matrix n n ℂ :=
  A * (CFC.sqrt (Aᴴ * A))⁻¹

theorem polarFactor_def (A : Matrix n n ℂ) :
    polarFactor A = A * (CFC.sqrt (Aᴴ * A))⁻¹ := by rfl

/-- Predicate that every complex eigenvalue (spectral point) of $B$ is a strictly positive real
number. -/
def HasPosRealSpectrum (B : Matrix n n ℂ) : Prop :=
  ∀ z ∈ spectrum ℂ B, 0 < z.re ∧ z.im = 0

theorem hasPosRealSpectrum_def (B : Matrix n n ℂ) :
    HasPosRealSpectrum B ↔ ∀ z ∈ spectrum ℂ B, 0 < z.re ∧ z.im = 0 := by rfl

@[simp, grind =]
theorem hasPosRealSpectrum_iff {B : Matrix n n ℂ} :
    HasPosRealSpectrum B ↔ ∀ z ∈ spectrum ℂ B, 0 < z.re ∧ z.im = 0 := by rfl

/-- The principal square root $\sqrt{A}$ of a matrix $A$ with positive real eigenvalues (such as
the product $P Q$ of two positive definite matrices), selected as the unique matrix $B$ with
positive real spectrum satisfying $B^2 = A$ when such a matrix exists, and falling back to
`CFC.sqrt A` otherwise. -/
def posSpecSqrt (A : Matrix n n ℂ) : Matrix n n ℂ :=
  @dite _ (∃ B : Matrix n n ℂ, B * B = A ∧ HasPosRealSpectrum B) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ CFC.sqrt A)

theorem posSpecSqrt_def (A : Matrix n n ℂ) :
    posSpecSqrt A =
      @dite _ (∃ B : Matrix n n ℂ, B * B = A ∧ HasPosRealSpectrum B) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ CFC.sqrt A) := by rfl

/-- Symmetrized matrix division $\frac{A}{B} := B^{-1/2} A B^{-1/2}$. -/
def symmDiv (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

theorem symmDiv_def (A B : Matrix n n ℂ) :
    symmDiv A B = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by rfl

/-- For an invertible matrix $A$, `polarFactor A` coincides with the canonical unitary polar factor
`Units.polarUnitary` from `TauCeti`. -/
theorem polarFactor_eq_polarUnitary {A : Matrix n n ℂ} (hA : IsUnit A) :
    polarFactor A = (hA.unit.polarUnitary : Matrix n n ℂ) := by
  let u := hA.unit
  have hpos : IsStrictlyPositive (CFC.sqrt (star (u : Matrix n n ℂ) * u)) :=
    Units.isStrictlyPositive_sqrt_star_mul u
  have hunit_sqrt : IsUnit (CFC.sqrt (Aᴴ * A)) := by
    simpa [u, star_eq_conjTranspose] using hpos.isUnit
  have hmul : (u.polarUnitary : Matrix n n ℂ) * CFC.sqrt (Aᴴ * A) = A := by
    simpa [u, star_eq_conjTranspose] using Units.polarUnitary_mul_sqrt_star_mul u
  let _ : Invertible (CFC.sqrt (Aᴴ * A)) := hunit_sqrt.invertible
  calc
    polarFactor A =
        (u.polarUnitary : Matrix n n ℂ) * CFC.sqrt (Aᴴ * A) * (CFC.sqrt (Aᴴ * A))⁻¹ := by
      rw [polarFactor_def, hmul]
    _ = (u.polarUnitary : Matrix n n ℂ) := by
      rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- For an invertible matrix $A$, `polarFactor A` is unitary. -/
theorem polarFactor_mem_unitaryGroup {A : Matrix n n ℂ} (hA : IsUnit A) :
    polarFactor A ∈ Matrix.unitaryGroup n ℂ := by
  rw [polarFactor_eq_polarUnitary hA]
  exact hA.unit.polarUnitary.2

/-- Right polar decomposition $A = \mathrm{Pol}(A) \sqrt{A^* A}$ for invertible $A$. -/
theorem polarFactor_mul_sqrt_conjTranspose_mul {A : Matrix n n ℂ} (hA : IsUnit A) :
    polarFactor A * CFC.sqrt (Aᴴ * A) = A := by
  rw [polarFactor_eq_polarUnitary hA]
  simpa [star_eq_conjTranspose] using Units.polarUnitary_mul_sqrt_star_mul hA.unit

/-- Left polar decomposition $A = \sqrt{A A^*} \mathrm{Pol}(A)$ for invertible $A$. -/
theorem sqrt_mul_conjTranspose_mul_polarFactor {A : Matrix n n ℂ} (hA : IsUnit A) :
    CFC.sqrt (A * Aᴴ) * polarFactor A = A := by
  rw [polarFactor_eq_polarUnitary hA]
  simpa [star_eq_conjTranspose] using Units.sqrt_mul_star_mul_polarUnitary hA.unit

/-- Adjoint equivariance $\mathrm{Pol}(A^*) = \mathrm{Pol}(A)^*$ for invertible $A$. -/
theorem polarFactor_conjTranspose {A : Matrix n n ℂ} (hA : IsUnit A) :
    polarFactor Aᴴ = (polarFactor A)ᴴ := by
  have hAstar : IsUnit Aᴴ := by
    rw [← star_eq_conjTranspose]
    exact hA.star
  have hu : hAstar.unit = star hA.unit := by
    ext
    simp
  rw [polarFactor_eq_polarUnitary hAstar, polarFactor_eq_polarUnitary hA, hu,
    Units.polarUnitary_star]
  rfl

end MatrixOps

/-! ### 2. Classical, Named, and Generalized Quantum Fidelities -/

section Fidelities

/-- Classical fidelity (Bhattacharyya coefficient) $\mathrm{F}_{\mathrm{cl}}(p, q) =
\sum_i \sqrt{p_i q_i}$ for vectors $p, q : n \to \mathbb{R}$. -/
def classicalFidelity {n : Type*} [Fintype n] (p q : n → ℝ) : ℝ :=
  ∑ i, Real.sqrt (p i * q i)

theorem classicalFidelity_def {n : Type*} [Fintype n] (p q : n → ℝ) :
    classicalFidelity p q = ∑ i, Real.sqrt (p i * q i) := by rfl

@[simp, grind =]
theorem classicalFidelity_apply {n : Type*} [Fintype n] (p q : n → ℝ) :
    classicalFidelity p q = ∑ i, Real.sqrt (p i * q i) := by rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Uhlmann fidelity $\mathrm{F}^{\mathrm{U}}(P, Q) :=
\mathrm{Tr}[\sqrt{P^{1/2} Q P^{1/2}}]$. -/
def uhlmannFidelity (P Q : Matrix n n ℂ) : ℝ :=
  (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace.re

theorem uhlmannFidelity_def (P Q : Matrix n n ℂ) :
    uhlmannFidelity P Q = (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace.re := by rfl

/-- Holevo fidelity $\mathrm{F}^{\mathrm{H}}(P, Q) := \mathrm{Tr}[P^{1/2} Q^{1/2}]$. -/
def holevoFidelity (P Q : Matrix n n ℂ) : ℝ :=
  (CFC.sqrt P * CFC.sqrt Q).trace.re

theorem holevoFidelity_def (P Q : Matrix n n ℂ) :
    holevoFidelity P Q = (CFC.sqrt P * CFC.sqrt Q).trace.re := by rfl

/-- Matsumoto fidelity $\mathrm{F}^{\mathrm{M}}(P, Q) := \mathrm{Tr}[P \# Q]$, defined on the
canonical operator geometric mean `TauCeti.geometricMean`. -/
def matsumotoFidelity (P Q : Matrix n n ℂ) : ℝ :=
  (TauCeti.geometricMean P Q).trace.re

theorem matsumotoFidelity_def (P Q : Matrix n n ℂ) :
    matsumotoFidelity P Q = (TauCeti.geometricMean P Q).trace.re := by rfl

/-- Log-Euclidean fidelity $\mathrm{F}^{\mathrm{LE}}(P, Q) :=
\mathrm{Tr}[\exp((\ln P + \ln Q)/2)]$. -/
def logEuclideanFidelity (P Q : Matrix n n ℂ) : ℝ :=
  (NormedSpace.exp (((2 : ℝ)⁻¹ : ℝ) • (cfc Real.log P + cfc Real.log Q))).trace.re

theorem logEuclideanFidelity_def (P Q : Matrix n n ℂ) :
    logEuclideanFidelity P Q =
      (NormedSpace.exp (((2 : ℝ)⁻¹ : ℝ) • (cfc Real.log P + cfc Real.log Q))).trace.re := by rfl

/-- The $z$-fidelity $\mathrm{F}^z(P, Q) :=
\mathrm{Tr}[(P^{1/(2z)} Q^{1/(2z)})^z]$ (represented via the symmetrized sandwich
$(P^{1/(4z)} Q^{1/(2z)} P^{1/(4z)})^z$ sharing the same spectrum for $P, Q \ge 0$). -/
def zFidelity (z : ℝ) (P Q : Matrix n n ℂ) : ℝ :=
  ((P ^ (1 / (4 * z)) * Q ^ (1 / (2 * z)) * P ^ (1 / (4 * z))) ^ z).trace.re

theorem zFidelity_def (z : ℝ) (P Q : Matrix n n ℂ) :
    zFidelity z P Q =
      ((P ^ (1 / (4 * z)) * Q ^ (1 / (2 * z)) * P ^ (1 / (4 * z))) ^ z).trace.re := by rfl

/-- Coercing `uhlmannFidelity P Q` to `ℂ` recovers the exact matrix trace
$\mathrm{Tr}[\sqrt{P^{1/2} Q P^{1/2}}]$. -/
@[simp, grind =]
theorem ofReal_uhlmannFidelity (P Q : Matrix n n ℂ) :
    ((uhlmannFidelity P Q : ℝ) : ℂ) = (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace := by
  have hH : (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hconj : star (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace =
      (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace := by
    rw [← trace_conjTranspose, hH.eq]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm

/-- Coercing `holevoFidelity P Q` to `ℂ` recovers the exact matrix trace
$\mathrm{Tr}[P^{1/2} Q^{1/2}]$. -/
@[simp, grind =]
theorem ofReal_holevoFidelity (P Q : Matrix n n ℂ) :
    ((holevoFidelity P Q : ℝ) : ℂ) = (CFC.sqrt P * CFC.sqrt Q).trace := by
  have hP : (CFC.sqrt P).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hQ : (CFC.sqrt Q).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hconj : star (CFC.sqrt P * CFC.sqrt Q).trace = (CFC.sqrt P * CFC.sqrt Q).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, hQ.eq, trace_mul_comm]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm

/-- Coercing `matsumotoFidelity P Q` to `ℂ` recovers the exact matrix trace
$\mathrm{Tr}[P \# Q]$. -/
@[simp, grind =]
theorem ofReal_matsumotoFidelity (P Q : Matrix n n ℂ) :
    ((matsumotoFidelity P Q : ℝ) : ℂ) = (TauCeti.geometricMean P Q).trace := by
  have hH : (TauCeti.geometricMean P Q).IsHermitian := Matrix.isHermitian_geometricMean
  have hconj : star (TauCeti.geometricMean P Q).trace = (TauCeti.geometricMean P Q).trace := by
    rw [← trace_conjTranspose, hH.eq]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm

/-- Generalized fidelity $\mathrm{F}_R(P, Q) :=
\mathrm{Tr}[\sqrt{R^{1/2} P R^{1/2}}\, R^{-1}\, \sqrt{R^{1/2} Q R^{1/2}}]$ between $P$ and $Q$ at
base $R$. -/
def generalizedFidelity (R P Q : Matrix n n ℂ) : ℂ :=
  (CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) * R⁻¹ * CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R)).trace

theorem generalizedFidelity_def (R P Q : Matrix n n ℂ) :
    generalizedFidelity R P Q =
      (CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) * R⁻¹ *
        CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R)).trace := by rfl

/-- The unitary factor $U_Q U_P^*$ of the generalized fidelity $\mathrm{F}_R(P, Q)$, where
$U_P = \mathrm{Pol}(P^{1/2} R^{1/2})$ and $U_Q = \mathrm{Pol}(Q^{1/2} R^{1/2})$. -/
def generalizedFidelityUnitary (R P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  polarFactor (CFC.sqrt Q * CFC.sqrt R) * (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ

theorem generalizedFidelityUnitary_def (R P Q : Matrix n n ℂ) :
    generalizedFidelityUnitary R P Q =
      polarFactor (CFC.sqrt Q * CFC.sqrt R) * (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ := by rfl

/-- The $x$-polar fidelity $\overline{\mathrm{F}}_x(P, Q) :=
\frac{1}{2}(\mathrm{F}_{P^x}(P, Q) + \mathrm{F}_{Q^x}(P, Q))$. -/
def polarFidelity (x : ℝ) (P Q : Matrix n n ℂ) : ℂ :=
  (generalizedFidelity (P ^ x) P Q + generalizedFidelity (Q ^ x) P Q) / 2

theorem polarFidelity_def (x : ℝ) (P Q : Matrix n n ℂ) :
    polarFidelity x P Q =
      (generalizedFidelity (P ^ x) P Q + generalizedFidelity (Q ^ x) P Q) / 2 := by rfl

/-- Mean unitary factor $\overline{V} := \sum_i \mu_i V_i$ of a weighted collection of bases
$(R, \mu)$ for interior fidelity. -/
def meanUnitaryFactor {ι : Type*} [Fintype ι] (μ : ι → ℝ) (R : ι → Matrix n n ℂ)
    (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, (μ i : ℂ) • generalizedFidelityUnitary (R i) P Q

theorem meanUnitaryFactor_def {ι : Type*} [Fintype ι] (μ : ι → ℝ) (R : ι → Matrix n n ℂ)
    (P Q : Matrix n n ℂ) :
    meanUnitaryFactor μ R P Q = ∑ i, (μ i : ℂ) • generalizedFidelityUnitary (R i) P Q := by rfl

/-- Interior fidelity $\mathrm{F}_{(R, \mu)}(P, Q) := \sum_i \mu_i \mathrm{F}_{R_i}(P, Q)$ over a
finite weighted collection of bases $(R, \mu)$. -/
def interiorFidelity {ι : Type*} [Fintype ι] (μ : ι → ℝ) (R : ι → Matrix n n ℂ)
    (P Q : Matrix n n ℂ) : ℂ :=
  ∑ i, (μ i : ℂ) * generalizedFidelity (R i) P Q

theorem interiorFidelity_def {ι : Type*} [Fintype ι] (μ : ι → ℝ) (R : ι → Matrix n n ℂ)
    (P Q : Matrix n n ℂ) :
    interiorFidelity μ R P Q = ∑ i, (μ i : ℂ) * generalizedFidelity (R i) P Q := by rfl

end Fidelities

/-! ### 3. Bures-Wasserstein, Hellinger, and Generalized Bures Distances -/

section Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared Bures-Wasserstein distance $\mathrm{B}^{\mathrm{U}}(P, Q) = d_{\mathrm{BW}}^2(P, Q) :=
\mathrm{Tr}[P + Q] - 2 \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
def buresDistSq (P Q : Matrix n n ℂ) : ℝ :=
  (P + Q).trace.re - 2 * uhlmannFidelity P Q

theorem buresDistSq_def (P Q : Matrix n n ℂ) :
    buresDistSq P Q = (P + Q).trace.re - 2 * uhlmannFidelity P Q := by rfl

/-- Bures-Wasserstein distance $\mathrm{b}^{\mathrm{U}}(P, Q) :=
\sqrt{\mathrm{B}^{\mathrm{U}}(P, Q)}$. -/
def buresDist (P Q : Matrix n n ℂ) : ℝ :=
  Real.sqrt (buresDistSq P Q)

theorem buresDist_def (P Q : Matrix n n ℂ) :
    buresDist P Q = Real.sqrt (buresDistSq P Q) := by rfl

/-- Squared matrix Hellinger distance $d_{\mathrm{H}}^2(P, Q) :=
\mathrm{Tr}[P + Q] - 2 \mathrm{F}^{\mathrm{H}}(P, Q)$. -/
def hellingerDistSq (P Q : Matrix n n ℂ) : ℝ :=
  (P + Q).trace.re - 2 * holevoFidelity P Q

theorem hellingerDistSq_def (P Q : Matrix n n ℂ) :
    hellingerDistSq P Q = (P + Q).trace.re - 2 * holevoFidelity P Q := by rfl

/-- Squared generalized Bures(-Wasserstein) distance $\mathrm{B}_R(P, Q) :=
\mathrm{Tr}[P + Q] - 2 \mathrm{Re} \mathrm{F}_R(P, Q)$ between $P$ and $Q$ at base $R$. -/
def generalizedBuresDistSq (R P Q : Matrix n n ℂ) : ℝ :=
  (P + Q).trace.re - 2 * (generalizedFidelity R P Q).re

theorem generalizedBuresDistSq_def (R P Q : Matrix n n ℂ) :
    generalizedBuresDistSq R P Q = (P + Q).trace.re - 2 * (generalizedFidelity R P Q).re := by
  rfl

/-- Generalized Bures(-Wasserstein) distance $\mathrm{b}_R(P, Q) := \sqrt{\mathrm{B}_R(P, Q)}$
between $P$ and $Q$ at base $R$. -/
def generalizedBuresDist (R P Q : Matrix n n ℂ) : ℝ :=
  Real.sqrt (generalizedBuresDistSq R P Q)

theorem generalizedBuresDist_def (R P Q : Matrix n n ℂ) :
    generalizedBuresDist R P Q = Real.sqrt (generalizedBuresDistSq R P Q) := by rfl

end Distances

/-! ### 4. Riemannian Metrics, Exponential/Log Maps, and Geodesics on $\mathbb{P}_d$ -/

section RiemannianEuclideanLinear

variable {n : Type*}

/-- Euclidean Riemannian exponential map $\mathrm{Exp}_P^{\mathrm{Euc}}[V] := P + V$. -/
def eucExp (P V : Matrix n n ℂ) : Matrix n n ℂ :=
  P + V

theorem eucExp_def (P V : Matrix n n ℂ) : eucExp P V = P + V := by rfl

@[simp, grind =]
theorem eucExp_apply (P V : Matrix n n ℂ) : eucExp P V = P + V := by rfl

/-- Euclidean Riemannian logarithmic map $\mathrm{Log}_P^{\mathrm{Euc}}[Q] := Q - P$. -/
def eucLog (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  Q - P

theorem eucLog_def (P Q : Matrix n n ℂ) : eucLog P Q = Q - P := by rfl

@[simp, grind =]
theorem eucLog_apply (P Q : Matrix n n ℂ) : eucLog P Q = Q - P := by rfl

/-- Euclidean geodesic $\gamma_{PQ}^{\mathrm{Euc}}(t) := (1 - t) P + t Q$. -/
def eucGeodesic (P Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (1 - t) • P + t • Q

theorem eucGeodesic_def (P Q : Matrix n n ℂ) (t : ℝ) :
    eucGeodesic P Q t = (1 - t) • P + t • Q := by rfl

@[simp, grind =]
theorem eucGeodesic_apply (P Q : Matrix n n ℂ) (t : ℝ) :
    eucGeodesic P Q t = (1 - t) • P + t • Q := by rfl

end RiemannianEuclideanLinear

section RiemannianFintype

variable {n : Type*} [Fintype n]

/-- Euclidean tangent pairing $\langle U, V \rangle_P^{\mathrm{Euc}} := \mathrm{Tr}[U V]$. -/
def eucInner (_P U V : Matrix n n ℂ) : ℂ :=
  (U * V).trace

theorem eucInner_def (P U V : Matrix n n ℂ) :
    eucInner P U V = (U * V).trace := by rfl

@[simp, grind =]
theorem eucInner_apply (P U V : Matrix n n ℂ) :
    eucInner P U V = (U * V).trace := by rfl

/-- Bures-Wasserstein tangent pairing $\langle U, V \rangle_P^{\mathrm{BW}} :=
\mathrm{Tr}[\mathcal{L}_P(U) P \mathcal{L}_P(V)]$, where
$\mathcal{L}_P = \mathrm{lyapunovSolve}\, P$ solves $P X + X P = U$. -/
def bwInner (P U V : Matrix n n ℂ) : ℂ :=
  (Matrix.lyapunovSolve P U * P * Matrix.lyapunovSolve P V).trace

theorem bwInner_def (P U V : Matrix n n ℂ) :
    bwInner P U V = (Matrix.lyapunovSolve P U * P * Matrix.lyapunovSolve P V).trace := by rfl

/-- Squared Euclidean tangent norm $\|X\|_{P, \mathrm{Euc}}^2 :=
\mathrm{Re}\langle X, X \rangle_P^{\mathrm{Euc}}$. -/
def eucNormSq (P X : Matrix n n ℂ) : ℝ :=
  (eucInner P X X).re

theorem eucNormSq_def (P X : Matrix n n ℂ) :
    eucNormSq P X = (eucInner P X X).re := by rfl

/-- Squared Bures-Wasserstein tangent norm $\|X\|_{P, \mathrm{BW}}^2 :=
\mathrm{Re}\langle X, X \rangle_P^{\mathrm{BW}}$. -/
def bwNormSq (P X : Matrix n n ℂ) : ℝ :=
  (bwInner P X X).re

theorem bwNormSq_def (P X : Matrix n n ℂ) :
    bwNormSq P X = (bwInner P X X).re := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Squared Euclidean (Frobenius) distance $d_{\mathrm{Euc}}^2(P, Q) := \|P - Q\|_2^2$. -/
def eucDistSq (P Q : Matrix n n ℂ) : ℝ :=
  ‖P - Q‖ ^ 2

open scoped Matrix.Norms.Frobenius in
theorem eucDistSq_def (P Q : Matrix n n ℂ) :
    eucDistSq P Q = ‖P - Q‖ ^ 2 := by rfl

end RiemannianFintype

section RiemannianDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Affine-invariant tangent pairing $\langle U, V \rangle_P^{\mathrm{AI}} :=
\mathrm{Tr}[P^{-1} U P^{-1} V]$. -/
def aiInner (P U V : Matrix n n ℂ) : ℂ :=
  (P⁻¹ * U * P⁻¹ * V).trace

theorem aiInner_def (P U V : Matrix n n ℂ) :
    aiInner P U V = (P⁻¹ * U * P⁻¹ * V).trace := by rfl

@[simp, grind =]
theorem aiInner_apply (P U V : Matrix n n ℂ) :
    aiInner P U V = (P⁻¹ * U * P⁻¹ * V).trace := by rfl

/-- Squared Affine-invariant tangent norm $\|X\|_{P, \mathrm{AI}}^2 :=
\mathrm{Re}\langle X, X \rangle_P^{\mathrm{AI}}$. -/
def aiNormSq (P X : Matrix n n ℂ) : ℝ :=
  (aiInner P X X).re

theorem aiNormSq_def (P X : Matrix n n ℂ) :
    aiNormSq P X = (aiInner P X X).re := by rfl

/-- Bures-Wasserstein Riemannian exponential map
$\mathrm{Exp}_P^{\mathrm{BW}}[V] := (I + \mathcal{L}_P(V)) P (I + \mathcal{L}_P(V))$. -/
def bwExp (P V : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + Matrix.lyapunovSolve P V) * P * (1 + Matrix.lyapunovSolve P V)

theorem bwExp_def (P V : Matrix n n ℂ) :
    bwExp P V = (1 + Matrix.lyapunovSolve P V) * P * (1 + Matrix.lyapunovSolve P V) := by rfl

/-- Affine-invariant Riemannian exponential map
$\mathrm{Exp}_P^{\mathrm{AI}}[V] := P^{1/2} \exp(P^{-1/2} V P^{-1/2}) P^{1/2}$. -/
def aiExp (P V : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt P * NormedSpace.exp (symmDiv V P) * CFC.sqrt P

theorem aiExp_def (P V : Matrix n n ℂ) :
    aiExp P V = CFC.sqrt P * NormedSpace.exp (symmDiv V P) * CFC.sqrt P := by rfl

/-- Bures-Wasserstein Riemannian logarithmic map
$\mathrm{Log}_P^{\mathrm{BW}}[Q] := \mathcal{L}_P^{-1}((P^{-1} \# Q) - I)$, where
$\mathcal{L}_P^{-1}(Z) = P Z + Z P$ (`Matrix.lyapunovMap P Z`). -/
def bwLog (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.lyapunovMap P (TauCeti.geometricMean P⁻¹ Q - 1)

theorem bwLog_def (P Q : Matrix n n ℂ) :
    bwLog P Q = Matrix.lyapunovMap P (TauCeti.geometricMean P⁻¹ Q - 1) := by rfl

/-- Affine-invariant Riemannian logarithmic map
$\mathrm{Log}_P^{\mathrm{AI}}[Q] := P^{1/2} \log(P^{-1/2} Q P^{-1/2}) P^{1/2}$. -/
def aiLog (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt P * cfc Real.log (symmDiv Q P) * CFC.sqrt P

theorem aiLog_def (P Q : Matrix n n ℂ) :
    aiLog P Q = CFC.sqrt P * cfc Real.log (symmDiv Q P) * CFC.sqrt P := by rfl

/-- Bures-Wasserstein geodesic
$\gamma_{PQ}^{\mathrm{BW}}(t) := [(1 - t) I + t (P^{-1} \# Q)] P [(1 - t) I + t (P^{-1} \# Q)]$. -/
def bwGeodesic (P Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ((1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean P⁻¹ Q) * P *
    ((1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean P⁻¹ Q)

theorem bwGeodesic_def (P Q : Matrix n n ℂ) (t : ℝ) :
    bwGeodesic P Q t =
      ((1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean P⁻¹ Q) * P *
        ((1 - t) • (1 : Matrix n n ℂ) + t • TauCeti.geometricMean P⁻¹ Q) := by rfl

/-- Affine-invariant geodesic
$\gamma_{PQ}^{\mathrm{AI}}(t) := P^{1/2} (P^{-1/2} Q P^{-1/2})^t P^{1/2}$, defined directly via
`Matrix.weightedGeometricMean`. -/
def aiGeodesic (P Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.weightedGeometricMean t P Q

theorem aiGeodesic_def (P Q : Matrix n n ℂ) (t : ℝ) :
    aiGeodesic P Q t = Matrix.weightedGeometricMean t P Q := by rfl

@[simp, grind =]
theorem aiGeodesic_apply (P Q : Matrix n n ℂ) (t : ℝ) :
    aiGeodesic P Q t = Matrix.weightedGeometricMean t P Q := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Squared Affine-invariant distance $d_{\mathrm{AI}}^2(P, Q) := \|\log(P / Q)\|_2^2$. -/
def aiDistSq (P Q : Matrix n n ℂ) : ℝ :=
  ‖cfc Real.log (symmDiv P Q)‖ ^ 2

open scoped Matrix.Norms.Frobenius in
theorem aiDistSq_def (P Q : Matrix n n ℂ) :
    aiDistSq P Q = ‖cfc Real.log (symmDiv P Q)‖ ^ 2 := by rfl

end RiemannianDecidable

/-! ### 5. Shared Bridge Lemmas for Positive Definite Matrices and Equivalent Fidelity Forms -/

section SharedBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma geometricMean_inv_eq_ringInverse (S T : Matrix n n ℂ) :
    TauCeti.geometricMean S⁻¹ T = TauCeti.geometricMean (Ring.inverse S) T := by
  rw [Matrix.nonsing_inv_eq_ringInverse]

private lemma isUnit_sqrt_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

/-- For positive definite $P, Q, R$, $\mathrm{F}_R(P, Q) =
\mathrm{Tr}[Q^{1/2} U_Q U_P^* P^{1/2}]$ where $U_P = \mathrm{Pol}(P^{1/2} R^{1/2})$ and
$U_Q = \mathrm{Pol}(Q^{1/2} R^{1/2})$. -/
theorem generalizedFidelity_eq_trace_unitary {R P Q : Matrix n n ℂ}
    (hR : R.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) :
    generalizedFidelity R P Q =
      (CFC.sqrt Q * generalizedFidelityUnitary R P Q * CFC.sqrt P).trace := by
  have hSR_herm : (CFC.sqrt R).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hSP_herm : (CFC.sqrt P).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSQ_herm : (CFC.sqrt Q).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hPR_unit : IsUnit (CFC.sqrt P * CFC.sqrt R) :=
    (isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hR)
  have hQR_unit : IsUnit (CFC.sqrt Q * CFC.sqrt R) :=
    (isUnit_sqrt_of_posDef hQ).mul (isUnit_sqrt_of_posDef hR)
  have hUP_mem : polarFactor (CFC.sqrt P * CFC.sqrt R) ∈ Matrix.unitaryGroup n ℂ :=
    polarFactor_mem_unitaryGroup hPR_unit
  have hUP_star_mul :
      (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * polarFactor (CFC.sqrt P * CFC.sqrt R) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hUP_mem
  have hP_decomp :
      CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) =
        (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P * CFC.sqrt R := by
    have h1 := polarFactor_mul_sqrt_conjTranspose_mul hPR_unit
    have h2 : (CFC.sqrt P * CFC.sqrt R)ᴴ * (CFC.sqrt P * CFC.sqrt R) =
        CFC.sqrt R * P * CFC.sqrt R := by
      rw [conjTranspose_mul, hSR_herm.eq, hSP_herm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P),
        CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, ← Matrix.mul_assoc]
    rw [h2] at h1
    calc
      CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) =
          ((polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ *
            polarFactor (CFC.sqrt P * CFC.sqrt R)) *
            CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) := by
        rw [hUP_star_mul, Matrix.one_mul]
      _ = (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * (CFC.sqrt P * CFC.sqrt R) := by
        rw [Matrix.mul_assoc, h1]
      _ = (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P * CFC.sqrt R := by
        rw [← Matrix.mul_assoc]
  have hQ_decomp :
      CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) =
        CFC.sqrt R * CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R) := by
    have h1 := congrArg conjTranspose (polarFactor_mul_sqrt_conjTranspose_mul hQR_unit)
    have h2 : (CFC.sqrt Q * CFC.sqrt R)ᴴ * (CFC.sqrt Q * CFC.sqrt R) =
        CFC.sqrt R * Q * CFC.sqrt R := by
      rw [conjTranspose_mul, hSR_herm.eq, hSQ_herm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q),
        CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg, ← Matrix.mul_assoc]
    rw [h2, conjTranspose_mul, conjTranspose_mul, hSR_herm.eq, hSQ_herm.eq,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq] at h1
    have hUQ_mem : polarFactor (CFC.sqrt Q * CFC.sqrt R) ∈ Matrix.unitaryGroup n ℂ :=
      polarFactor_mem_unitaryGroup hQR_unit
    have hmul_UQ :
        (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * polarFactor (CFC.sqrt Q * CFC.sqrt R) = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hUQ_mem
    calc
      CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) =
          CFC.sqrt (CFC.sqrt R * Q * CFC.sqrt R) *
            ((polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ *
              polarFactor (CFC.sqrt Q * CFC.sqrt R)) := by
        rw [hmul_UQ, Matrix.mul_one]
      _ = CFC.sqrt R * CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R) := by
        rw [← Matrix.mul_assoc, h1]
  let _ : Invertible (CFC.sqrt R) := (isUnit_sqrt_of_posDef hR).invertible
  have hRinv : R⁻¹ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hR_cancel : CFC.sqrt R * R⁻¹ * CFC.sqrt R = 1 := by
    rw [hRinv, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.inv_mul_of_invertible]
  rw [generalizedFidelity_def, hP_decomp, hQ_decomp, generalizedFidelityUnitary_def]
  have hmid :
      (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P * CFC.sqrt R * R⁻¹ *
        (CFC.sqrt R * CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R)) =
      (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P *
        (CFC.sqrt R * R⁻¹ * CFC.sqrt R) * CFC.sqrt Q *
          polarFactor (CFC.sqrt Q * CFC.sqrt R) := by
    simp only [Matrix.mul_assoc]
  rw [hmid, hR_cancel, Matrix.mul_one]
  calc
    ((polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P * CFC.sqrt Q *
        polarFactor (CFC.sqrt Q * CFC.sqrt R)).trace =
      (((polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P) *
        (CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R))).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R)) *
          ((polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ * CFC.sqrt P)).trace := by
      rw [Matrix.trace_mul_comm]
    _ = (CFC.sqrt Q *
          (polarFactor (CFC.sqrt Q * CFC.sqrt R) *
            (polarFactor (CFC.sqrt P * CFC.sqrt R))ᴴ) *
          CFC.sqrt P).trace := by
      simp only [Matrix.mul_assoc]

/-- Equivalent geometric-mean form $\mathrm{F}_R(P, Q) =
\mathrm{Tr}[(R^{-1} \# Q) R (R^{-1} \# P)]$ for positive definite $R$ and arbitrary $P, Q$. -/
theorem generalizedFidelity_eq_trace_geometricMean {R : Matrix n n ℂ} (hR : R.PosDef)
    (P Q : Matrix n n ℂ) :
    generalizedFidelity R P Q =
      (TauCeti.geometricMean R⁻¹ Q * R * TauCeti.geometricMean R⁻¹ P).trace := by
  set SR := CFC.sqrt R
  let _ : Invertible SR := (isUnit_sqrt_of_posDef hR).invertible
  have hRR : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hRinv : R⁻¹ = SR⁻¹ * SR⁻¹ := by
    rw [← hRR, Matrix.mul_inv_rev]
  rw [geometricMean_inv_eq_ringInverse R Q,
    geometricMean_inv_eq_ringInverse R P,
    hR.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
    hR.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt, generalizedFidelity_def]
  set SP := CFC.sqrt (SR * P * SR)
  set SQ := CFC.sqrt (SR * Q * SR)
  have hmid : SR⁻¹ * R * SR⁻¹ = 1 := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
      Matrix.mul_inv_of_invertible]
  have hcalc :
      SR⁻¹ * SQ * SR⁻¹ * R * (SR⁻¹ * SP * SR⁻¹) =
        SR⁻¹ * SQ * (SR⁻¹ * R * SR⁻¹) * SP * SR⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hcalc, hmid, Matrix.mul_one]
  refine (?_ : (SR⁻¹ * SQ * SP * SR⁻¹).trace = (SP * R⁻¹ * SQ).trace).symm
  calc
    (SR⁻¹ * SQ * SP * SR⁻¹).trace = (SR⁻¹ * (SR⁻¹ * SQ * SP)).trace := by
      rw [Matrix.trace_mul_comm]
    _ = ((R⁻¹ * SQ) * SP).trace := by
      rw [hRinv]
      simp only [Matrix.mul_assoc]
    _ = (SP * R⁻¹ * SQ).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]

end SharedBridges

end Papers.arxiv_2410_04937
