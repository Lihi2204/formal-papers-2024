module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import PaperLib.Analysis.InnerProductSpace.MetricAmended
public import PaperLib.LinearAlgebra.Basis.DysonDynamics.Stationary
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Dyson Maps, Eligible Physical Metrics, and Hamiltonian-Generated Metrics

Formalization of Sections 1 and 2.1–2.2 of Miloslav Znojil, *Non-Hermitian-Hamiltonian-induced
unitarity and optional physical inner products in Hilbert space*, `arXiv:2408.02491v1`, built on
`PaperLib.LinearAlgebra.PseudoHermitian.Basic`,
`PaperLib.Analysis.InnerProductSpace.MetricAmended`, and
`PaperLib.LinearAlgebra.DysonDynamics.Stationary`.

## Main declarations

* `dysonMetric`, `dysonAvatar`: $\Theta = \Omega^* \Omega$ and
  $\mathfrak{h} = \Omega H \Omega^{-1}$.
* `isHermitian_dysonAvatar_iff_isPseudoHermitianWith`,
  `isHermitian_dysonAvatar_iff_isQuasiHermitianWith`,
  `clm_selfAdjoint_metricAmended_iff`, `clm_selfAdjoint_metricAmended_iff_forall`,
  `isSelfAdjoint_dysonAvatar_clm_iff`,
  `isQuasiHermitianWith_dysonPullDown_clm_iff`: equivalences between self-adjointness of the
  Dyson avatar $\mathfrak{h}$ and $\Theta$-quasi-Hermiticity $H^* \Theta = \Theta H$.
* `dysonEigenBasisMatrix`, `dysonMetric_dysonEigenBasisMatrix_eq_sum`,
  `conjTranspose_mul_dysonEigenBasisMatrix_weighted_eq_iff`,
  `isQuasiHermitianWith_sum_eigenOuter`, `eq_sum_eigenOuter_of_isQuasiHermitianWith`: spectral
  reconstruction $\Theta(\vec{\kappa}) = \sum_n |\psi_n\rangle\!\rangle \kappa_n^2 \langle\!\langle
  \psi_n|$ from eigenvectors of $H^*$ and completeness for simple real spectra.
* `hamiltonianMetric`, `isHermitian_hamiltonianMetric`, `conjTranspose_mul_hamiltonianMetric`,
  `isQuasiHermitianWith_hamiltonianMetric_even`, `hamiltonianMetric_eigenOuter_eq`,
  `isQuasiHermitianWith_hamiltonianMetric_of_eigenpos`,
  `isQuasiHermitianWith_hamiltonianMetric_of_distinct_pos_charpoly`: the Hamiltonian-generated
  metric family $\Theta_\rho = \Theta_0 H^\rho$.

## Source correspondence

* `13arev.tex` (`arXiv:2408.02491v1`):
  * Eq. `phyr` & `thetaquia`: `amendedSesqForm_selfAdjoint_iff`,
    `clm_selfAdjoint_metricAmended_iff`, `Matrix.isQuasiHermitianWith_iff_toEuclideanLin`.
  * Eq. `equus` & `esa`: `dysonMetric`, `dysonAvatar`, `posDef_dysonMetric`,
    `isHermitian_dysonAvatar_iff_isQuasiHermitianWith`, `isSelfAdjoint_dysonAvatar_clm_iff`,
    `isQuasiHermitianWith_dysonPullDown_clm_iff`.
  * Eq. `uieNu`–`dequus`: `dysonEigenBasisMatrix`,
    `conjTranspose_mul_dysonEigenBasisMatrix_eq_iff`,
    `conjTranspose_mul_dysonEigenBasisMatrix_weighted_eq_iff`,
    `conjTranspose_mulVec_of_biorthogonal`, `dysonMetric_dysonEigenBasisMatrix_eq_sum`,
    `isQuasiHermitianWith_sum_eigenOuter`, `eq_sum_eigenOuter_of_isQuasiHermitianWith`.
  * Eq. `psoucin` & `ddequus`: `hamiltonianMetric`, `isHermitian_hamiltonianMetric`,
    `conjTranspose_mul_hamiltonianMetric`, `isPseudoHermitianWith_hamiltonianMetric`,
    `isQuasiHermitianWith_hamiltonianMetric_even`, `hamiltonianMetric_eigenOuter_eq`,
    `isQuasiHermitianWith_hamiltonianMetric_of_eigenpos`,
    `isQuasiHermitianWith_hamiltonianMetric_of_distinct_pos_charpoly`.

## Formalization Notes

Section 2.2 (`Eq. psoucin`, `13arev.tex:491-498`, `arXiv:2408.02491v1`) states without spectral
hypotheses that $\Theta_0$-quasi-Hermiticity of $H$ implies $\Theta_\rho$-quasi-Hermiticity for
$\Theta_\rho = \Theta_0 H^\rho$ ($\rho = 1, 2, \ldots$); singular $H$ and odd $\rho$ with negative
eigenvalues are refuted in `Papers/arxiv_2408_02491/ErrataWitnesses.lean`, while sharp
invertibility and positive-spectrum repairs are proved in `DysonMetrics.lean` and
`SpectralExtensions.lean` (see `README.md#formalization-notes` §1). Fixed-eigenvector
completeness (`eq_sum_eigenOuter_of_isQuasiHermitianWith`) incorporates Section 2.1's tacit
non-degeneracy hypothesis (`Function.Injective E`).
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Physical Inner Product, Quasi-Hermiticity, and Dyson Maps -/

section MatrixDysonDefs
variable {n R : Type*} [Fintype n] [CommRing R]

/-- The physical metric induced by a Dyson map $\Omega$: $\Theta = \Omega^* \Omega$. -/
def dysonMetric [StarRing R] (Ω : Matrix n n R) : Matrix n n R := Ωᴴ * Ω

/-- Definitional expansion of `dysonMetric`. -/
theorem dysonMetric_def [StarRing R] (Ω : Matrix n n R) : dysonMetric Ω = Ωᴴ * Ω := by rfl

/-- Entrywise evaluation of `dysonMetric`. -/
@[simp, grind =]
theorem dysonMetric_apply [StarRing R] (Ω : Matrix n n R) (i j : n) :
    dysonMetric Ω i j = ∑ k : n, star (Ω k i) * Ω k j := by
  rw [dysonMetric_def, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]

/-- $\Theta = \Omega^* \Omega$ is always Hermitian. -/
theorem isHermitian_dysonMetric [StarRing R] (Ω : Matrix n n R) :
    (dysonMetric Ω).IsHermitian := by
  rw [dysonMetric_def, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The Dyson-transformed avatar Hamiltonian $\mathfrak{h} = \Omega H \Omega^{-1}$. -/
noncomputable def dysonAvatar [DecidableEq n] (Ω H : Matrix n n R) : Matrix n n R := Ω * H * Ω⁻¹

/-- Definitional expansion of `dysonAvatar`. -/
theorem dysonAvatar_def [DecidableEq n] (Ω H : Matrix n n R) :
    dysonAvatar Ω H = Ω * H * Ω⁻¹ := by rfl

end MatrixDysonDefs

section MatrixDyson
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Equivalences linking Hermiticity of the Dyson avatar $\mathfrak{h} = \Omega H \Omega^{-1}$
with the intertwining condition $H^* \Theta = \Theta H$ for $\Theta = \Omega^* \Omega$. -/
theorem isHermitian_dysonAvatar_iff_conjTranspose_mul_eq {Ω H : Matrix n n R} (hΩ : IsUnit Ω) :
    (dysonAvatar Ω H).IsHermitian ↔ Hᴴ * dysonMetric Ω = dysonMetric Ω * H := by
  have hdet : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hmul : Ωᴴ * Ωᴴ⁻¹ = 1 := by
    rw [← conjTranspose_nonsing_inv, ← conjTranspose_mul, nonsing_inv_mul Ω hdet, conjTranspose_one]
  have hmulL : Ωᴴ⁻¹ * Ωᴴ = 1 := by
    rw [← conjTranspose_nonsing_inv, ← conjTranspose_mul, mul_nonsing_inv Ω hdet, conjTranspose_one]
  rw [dysonAvatar_def, dysonMetric_def, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_nonsing_inv]
  constructor
  · intro h
    calc Hᴴ * (Ωᴴ * Ω) = (1 * Hᴴ * Ωᴴ) * Ω := by
          rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = ((Ωᴴ * Ωᴴ⁻¹) * Hᴴ * Ωᴴ) * Ω := by rw [hmul]
      _ = Ωᴴ * (Ωᴴ⁻¹ * (Hᴴ * Ωᴴ)) * Ω := by simp only [Matrix.mul_assoc]
      _ = Ωᴴ * (Ω * H * Ω⁻¹) * Ω := by rw [h]
      _ = (Ωᴴ * Ω) * H * (Ω⁻¹ * Ω) := by simp only [Matrix.mul_assoc]
      _ = (Ωᴴ * Ω) * H := by rw [nonsing_inv_mul Ω hdet, Matrix.mul_one]
  · intro h
    calc Ωᴴ⁻¹ * (Hᴴ * Ωᴴ) = Ωᴴ⁻¹ * (Hᴴ * (Ωᴴ * 1)) := by rw [Matrix.mul_one]
      _ = Ωᴴ⁻¹ * (Hᴴ * (Ωᴴ * (Ω * Ω⁻¹))) := by rw [mul_nonsing_inv Ω hdet]
      _ = Ωᴴ⁻¹ * (Hᴴ * (Ωᴴ * Ω)) * Ω⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Ωᴴ⁻¹ * Ωᴴ) * (Ω * H * Ω⁻¹) := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = Ω * H * Ω⁻¹ := by rw [hmulL, Matrix.one_mul]

/-- For an invertible Dyson map $\Omega$, $\mathfrak{h} = \Omega H \Omega^{-1}$ is Hermitian if
and only if $H$ is pseudo-Hermitian with respect to $\Theta = \Omega^* \Omega$. -/
theorem isHermitian_dysonAvatar_iff_isPseudoHermitianWith {Ω H : Matrix n n R} (hΩ : IsUnit Ω) :
    (dysonAvatar Ω H).IsHermitian ↔ H.IsPseudoHermitianWith (dysonMetric Ω) := by
  have hunitΘ : IsUnit (dysonMetric Ω) := by
    have hΩH : IsUnit Ωᴴ := by simpa only [star_eq_conjTranspose] using hΩ.star
    rw [dysonMetric_def]
    exact hΩH.mul hΩ
  rw [isPseudoHermitianWith_iff_conjTranspose_mul_eq,
    isHermitian_dysonAvatar_iff_conjTranspose_mul_eq hΩ]
  exact ⟨fun h ↦ ⟨isHermitian_dysonMetric Ω, hunitΘ, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Amended physical sesquilinear self-adjointness matches $H^* \Theta = \Theta H$. -/
theorem amendedSesqForm_selfAdjoint_iff {H Θ : Matrix n n R} :
    LinearMap.IsSesqSelfAdjoint Θ.kreinSesqForm ⇑H.toLin' ↔ Hᴴ * Θ = Θ * H :=
  isSesqSelfAdjoint_kreinSesqForm_toLin'_iff

end MatrixDyson

section RCLikeDyson
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Over an `RCLike` scalar field ($\mathbb{R}$ or $\mathbb{C}$), an invertible Dyson map $\Omega$
induces a strictly positive-definite metric $\Theta = \Omega^* \Omega$. -/
theorem posDef_dysonMetric {Ω : Matrix n n 𝕜} (hΩ : IsUnit Ω) : (dysonMetric Ω).PosDef := by
  have hdet : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hinj : Function.Injective Ω.mulVec := by
    intro u v huv
    have h1 := congrArg (Ω⁻¹ *ᵥ ·) huv
    simpa only [mulVec_mulVec, nonsing_inv_mul Ω hdet, one_mulVec] using h1
  rw [dysonMetric_def]
  exact Matrix.PosDef.conjTranspose_mul_self Ω hinj

/-- Over $\mathbb{R}$ or $\mathbb{C}$, for an invertible Dyson map $\Omega$, the avatar
$\mathfrak{h} = \Omega H \Omega^{-1}$ is Hermitian if and only if $H$ is quasi-Hermitian with
respect to $\Theta = \Omega^* \Omega$. -/
theorem isHermitian_dysonAvatar_iff_isQuasiHermitianWith {Ω H : Matrix n n 𝕜} (hΩ : IsUnit Ω) :
    (dysonAvatar Ω H).IsHermitian ↔ H.IsQuasiHermitianWith (dysonMetric Ω) := by
  rw [isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq,
    isHermitian_dysonAvatar_iff_conjTranspose_mul_eq hΩ]
  exact ⟨fun h ↦ ⟨posDef_dysonMetric hΩ, h⟩, fun ⟨_, h⟩ ↦ h⟩

end RCLikeDyson

section HilbertDyson

open InnerProductSpace

/-- Bounded-operator Dieudonné quasi-Hermiticity equivalence (`Eq. phyr` and `Eq. thetaquia`) via
`InnerProductSpace.MetricAmended`: $H$ is self-adjoint with respect to the $\Theta$-amended inner
product on `MetricAmended Θ hΘ` if and only if $H^* \Theta = \Theta H$. -/
theorem clm_selfAdjoint_metricAmended_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (Θ : E →L[𝕜] E) (hΘ : IsStrictlyPositive Θ)
    (H : E →L[𝕜] E) :
    IsSelfAdjoint (MetricAmended.conjIota Θ hΘ H) ↔
      ContinuousLinearMap.adjoint H ∘L Θ = Θ ∘L H :=
  MetricAmended.isSelfAdjoint_conjIota_iff Θ hΘ H

/-- Pointwise amended-inner-product symmetry characterization for `MetricAmended.conjIota`
(`Eq. phyr`): $\langle H x, \Theta y \rangle = \langle x, \Theta (H y) \rangle$. -/
theorem clm_selfAdjoint_metricAmended_iff_forall {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (Θ : E →L[𝕜] E) (hΘ : IsStrictlyPositive Θ)
    (H : E →L[𝕜] E) :
    IsSelfAdjoint (MetricAmended.conjIota Θ hΘ H) ↔
      ∀ x y : E, inner 𝕜 (H x) (Θ y) = inner 𝕜 x (Θ (H y)) :=
  MetricAmended.isSelfAdjoint_conjIota_iff_forall Θ hΘ H

/-- Bounded Hilbert-space Dyson map equivalence (`Eq. equus` and `Eq. esa`): for an invertible
continuous linear Dyson map $\Omega : E \simeq_L[\Bbbk] F$, the avatar $\Omega H \Omega^{-1}$
is self-adjoint on $F$ if and only if $H^* \Theta = \Theta H$ for
$\Theta = \Omega^* \Omega$. -/
theorem isSelfAdjoint_dysonAvatar_clm_iff {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (Ω : E ≃L[𝕜] F) (H : E →L[𝕜] E) :
    IsSelfAdjoint ((Ω : E →L[𝕜] F) ∘L H ∘L (Ω.symm : F →L[𝕜] E)) ↔
      ContinuousLinearMap.adjoint H ∘L InnerProductSpace.dysonMetric Ω =
        InnerProductSpace.dysonMetric Ω ∘L H :=
  isSelfAdjoint_dysonConj_iff Ω H

/-- Pulled-down complex bounded operator characterization (`Eq. esa`):
$A = \Omega^{-1} \mathfrak{h} \Omega$ is $\Theta$-quasi-Hermitian ($\Theta = \Omega^* \Omega$) if
and only if the avatar $\mathfrak{h}$ is self-adjoint. -/
theorem isQuasiHermitianWith_dysonPullDown_clm_iff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (Ω : E ≃L[ℂ] F) (hAv : F →L[ℂ] F) :
    (ContinuousLinearMap.dysonPullDown Ω hAv).IsQuasiHermitianWith
        (ContinuousLinearMap.dysonMetric Ω) ↔ IsSelfAdjoint hAv :=
  ContinuousLinearMap.isQuasiHermitianWith_dysonPullDown_iff Ω hAv

end HilbertDyson

/-! ### Part 2: Spectral Eigenvector Construction of Eligible Metrics -/

section SpectralMetricDefs
variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- The adjoint Dyson matrix $\Omega^\dagger(\vec{\kappa}) = [|\psi_1\rangle\!\rangle \kappa_1,
\dots, |\psi_N\rangle\!\rangle \kappa_N]$ whose $j$-th column is $\kappa_j \psi_j$. -/
def dysonEigenBasisMatrix (ψ : n → n → 𝕜) (κ : n → 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ κ j * ψ j i

/-- Definitional expansion of `dysonEigenBasisMatrix`. -/
theorem dysonEigenBasisMatrix_def (ψ : n → n → 𝕜) (κ : n → 𝕜) :
    dysonEigenBasisMatrix ψ κ = Matrix.of (fun i j ↦ κ j * ψ j i) := by rfl

/-- Entrywise evaluation of `dysonEigenBasisMatrix`. -/
@[simp, grind =]
theorem dysonEigenBasisMatrix_apply (ψ : n → n → 𝕜) (κ : n → 𝕜) (i j : n) :
    dysonEigenBasisMatrix ψ κ i j = κ j * ψ j i := by rfl

variable [Fintype n]

/-- Outer-product expansion of the metric induced by $\Omega(\vec{\kappa}) =
(\Omega^\dagger(\vec{\kappa}))^*$:
$\Theta(\vec{\kappa}) = \sum_{j} |\psi_j\rangle\!\rangle |\kappa_j|^2 \langle\!\langle \psi_j|$. -/
theorem dysonMetric_dysonEigenBasisMatrix_eq_sum (ψ : n → n → 𝕜) (κ : n → 𝕜) :
    dysonMetric (dysonEigenBasisMatrix ψ κ)ᴴ =
      ∑ j : n, (star (κ j) * κ j) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
  classical
  refine Matrix.ext fun i k ↦ ?_
  rw [dysonMetric_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, dysonEigenBasisMatrix_apply,
    star_mul, star_star, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- Real-parameter specialization of `dysonMetric_dysonEigenBasisMatrix_eq_sum`:
$\Theta(\vec{\kappa}) = \sum_{j} |\psi_j\rangle\!\rangle \kappa_j^2 \langle\!\langle \psi_j|$. -/
theorem dysonMetric_dysonEigenBasisMatrix_real_eq_sum (ψ : n → n → 𝕜) (κ : n → ℝ) :
    dysonMetric (dysonEigenBasisMatrix ψ (fun j ↦ (κ j : 𝕜)))ᴴ =
      ∑ j : n, ((κ j : 𝕜) ^ 2) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
  rw [dysonMetric_dysonEigenBasisMatrix_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_ofReal, sq]

end SpectralMetricDefs

section SpectralMetric
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Column-eigenvalue relation $H^* \Omega_0^* = \Omega_0^* \mathrm{diag}(E_1,\dots,E_N)$
is equivalent to the $N$-plet of auxiliary Schrödinger equations
$H^* |\psi_j\rangle\!\rangle = E_j |\psi_j\rangle\!\rangle$. -/
theorem conjTranspose_mul_dysonEigenBasisMatrix_eq_iff (H : Matrix n n 𝕜) (ψ : n → n → 𝕜)
    (E : n → 𝕜) :
    Hᴴ * dysonEigenBasisMatrix ψ (fun _ ↦ 1) =
        dysonEigenBasisMatrix ψ (fun _ ↦ 1) * Matrix.diagonal E ↔
      ∀ j : n, Hᴴ *ᵥ ψ j = E j • ψ j := by
  constructor
  · intro h j
    ext i
    have hij := congrArg (fun M : Matrix n n 𝕜 ↦ M i j) h
    rw [Matrix.mul_apply, Matrix.mul_apply] at hij
    simp only [dysonEigenBasisMatrix_apply, one_mul, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (E j)]
    exact hij
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun v : n → 𝕜 ↦ v i) (h j)
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [dysonEigenBasisMatrix_apply, one_mul, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hij, mul_comm]

/-- Rescaled column-eigenvalue relation (`Eq. kacuieNu`):
$H^* \Omega^\dagger(\vec{\kappa}) = \Omega^\dagger(\vec{\kappa}) \mathrm{diag}(E_1,\dots,E_N)$
holds for all $\kappa_j \neq 0$ iff $H^* |\psi_j\rangle\!\rangle = E_j |\psi_j\rangle\!\rangle$. -/
theorem conjTranspose_mul_dysonEigenBasisMatrix_weighted_eq_iff (H : Matrix n n 𝕜)
    (ψ : n → n → 𝕜) (κ E : n → 𝕜) (hκ : ∀ j : n, κ j ≠ 0) :
    Hᴴ * dysonEigenBasisMatrix ψ κ = dysonEigenBasisMatrix ψ κ * Matrix.diagonal E ↔
      ∀ j : n, Hᴴ *ᵥ ψ j = E j • ψ j := by
  constructor
  · intro h j
    ext i
    have hij := congrArg (fun M : Matrix n n 𝕜 ↦ M i j) h
    rw [Matrix.mul_apply, Matrix.mul_apply] at hij
    simp only [dysonEigenBasisMatrix_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    have hmul : κ j * (Hᴴ *ᵥ ψ j) i = κ j * (E j • ψ j) i := by
      rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc ∑ k : n, κ j * (Hᴴ i k * ψ j k)
          = ∑ k : n, Hᴴ i k * (κ j * ψ j k) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = κ j * ψ j i * E j := hij
        _ = κ j * (E j * ψ j i) := by ring
    exact mul_left_cancel₀ (hκ j) hmul
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun v : n → 𝕜 ↦ v i) (h j)
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [dysonEigenBasisMatrix_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ k : n, Hᴴ i k * (κ j * ψ j k)
        = κ j * ∑ k : n, Hᴴ i k * ψ j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = κ j * (E j * ψ j i) := by rw [hij]
      _ = κ j * ψ j i * E j := by ring

private lemma isUnit_dysonEigenBasisMatrix {ψ : n → n → 𝕜} {κ : n → 𝕜}
    (hψ : LinearIndependent 𝕜 ψ) (hκ : ∀ j, κ j ≠ 0) :
    IsUnit (dysonEigenBasisMatrix ψ κ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hcol : LinearIndependent 𝕜 (fun j i ↦ dysonEigenBasisMatrix ψ κ i j) := by
    rw [Fintype.linearIndependent_iff]
    intro l hl j
    have hl' : ∑ k, (l k * κ k) • ψ k = 0 := by
      ext i
      have hi := congrArg (fun v : n → 𝕜 ↦ v i) hl
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hi
    have hj := Fintype.linearIndependent_iff.mp hψ (fun k ↦ l k * κ k) hl' j
    exact (mul_eq_zero.mp hj).resolve_right (hκ j)
  have hinj : Function.Injective (dysonEigenBasisMatrix ψ κ).mulVec := by
    intro u v huv
    have hzero : (dysonEigenBasisMatrix ψ κ) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    have hsum : ∑ j, (u j - v j) • (fun i ↦ dysonEigenBasisMatrix ψ κ i j) = 0 := by
      ext i
      have hi := congrArg (fun w : n → 𝕜 ↦ w i) hzero
      simpa [mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using hi
    have hcoeff := Fintype.linearIndependent_iff.mp hcol (fun j ↦ u j - v j) hsum
    ext j
    exact sub_eq_zero.mp (hcoeff j)
  have hne : ∃ v ≠ 0, (dysonEigenBasisMatrix ψ κ) *ᵥ v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rcases hne with ⟨v, hv, hmv⟩
  exact hv (hinj (by rw [hmv, mulVec_zero]))

/-- When $\psi_1,\dots,\psi_N$ form a linearly independent eigenbasis of $H^*$ with real eigenvalues
$E_1,\dots,E_N \in \mathbb{R}$ and $\kappa_j \neq 0$, $H$ is quasi-Hermitian with respect to
$\Theta(\vec{\kappa}) = \sum_{j} |\psi_j\rangle\!\rangle \kappa_j^2 \langle\!\langle \psi_j|$. -/
theorem isQuasiHermitianWith_sum_eigenOuter {H : Matrix n n 𝕜} {ψ : n → n → 𝕜} {E : n → ℝ}
    {κ : n → ℝ} (hψ : LinearIndependent 𝕜 ψ) (hκ : ∀ j, κ j ≠ 0)
    (heig : ∀ j : n, Hᴴ *ᵥ ψ j = (E j : 𝕜) • ψ j) :
    H.IsQuasiHermitianWith
      (∑ j : n, ((κ j : 𝕜) ^ 2) • Matrix.vecMulVec (ψ j) (star (ψ j))) := by
  let Ω : Matrix n n 𝕜 := (dysonEigenBasisMatrix ψ (fun j ↦ (κ j : 𝕜)))ᴴ
  have hΩ_unit : IsUnit Ω := by
    have h1 : IsUnit (dysonEigenBasisMatrix ψ (fun j ↦ (κ j : 𝕜))) :=
      isUnit_dysonEigenBasisMatrix hψ fun j ↦ RCLike.ofReal_ne_zero.mpr (hκ j)
    simpa only [Ω, star_eq_conjTranspose] using h1.star
  have hΘ : dysonMetric Ω = ∑ j : n, ((κ j : 𝕜) ^ 2) • Matrix.vecMulVec (ψ j) (star (ψ j)) :=
    dysonMetric_dysonEigenBasisMatrix_real_eq_sum ψ κ
  rw [← hΘ, isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq]
  refine ⟨posDef_dysonMetric hΩ_unit, ?_⟩
  rw [hΘ, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hL : Hᴴ * Matrix.vecMulVec (ψ j) (star (ψ j)) =
      Matrix.vecMulVec ((E j : 𝕜) • ψ j) (star (ψ j)) := by
    refine Matrix.ext fun i k ↦ ?_
    rw [Matrix.mul_apply]
    simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    have hi := congrArg (fun v : n → 𝕜 ↦ v i) (heig j)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc ∑ l : n, Hᴴ i l * (ψ j l * star (ψ j k))
        = (∑ l : n, Hᴴ i l * ψ j l) * star (ψ j k) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ((E j : 𝕜) * ψ j i) * star (ψ j k) := by rw [hi]
  have hR : Matrix.vecMulVec (ψ j) (star (ψ j)) * H =
      Matrix.vecMulVec (ψ j) ((E j : 𝕜) • star (ψ j)) := by
    refine Matrix.ext fun i k ↦ ?_
    rw [Matrix.mul_apply]
    simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    have hk := congrArg (fun v : n → 𝕜 ↦ star (v k)) (heig j)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
      RCLike.star_def, RCLike.conj_ofReal, conjTranspose_apply] at hk
    have hk' : ∑ l : n, star (ψ j l) * H l k = (E j : 𝕜) * star (ψ j k) := by
      calc ∑ l : n, star (ψ j l) * H l k
          = ∑ l : n, star (ψ j l) * star (star (H l k)) := by
            refine Finset.sum_congr rfl fun l _ ↦ by rw [star_star]
        _ = star (ψ j k) * (E j : 𝕜) := by simpa [RCLike.star_def] using hk
        _ = (E j : 𝕜) * star (ψ j k) := mul_comm _ _
    calc ∑ l : n, (ψ j i * star (ψ j l)) * H l k
        = ψ j i * ∑ l : n, star (ψ j l) * H l k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ψ j i * ((E j : 𝕜) * star (ψ j k)) := by rw [hk']
  rw [hL, hR]
  refine Matrix.ext fun i k ↦ ?_
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- From right eigenvectors $H b_j = E_j b_j$ and a biorthogonal resolution of the identity
$\sum_j |\psi_j\rangle\!\rangle\langle b_j| = 1$ with $\langle\!\langle \psi_i | b_j \rangle =
\delta_{ij}$, the vectors $\psi_j$ satisfy the conjugate Schrödinger equations
$H^* |\psi_j\rangle\!\rangle = E_j |\psi_j\rangle\!\rangle$. -/
theorem conjTranspose_mulVec_of_biorthogonal {H : Matrix n n 𝕜} {b ψ : n → n → 𝕜} {E : n → ℝ}
    (hb : ∀ j : n, H *ᵥ b j = (E j : 𝕜) • b j)
    (hbiorth : ∀ i j : n, star (ψ i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hcompl : ∑ j : n, Matrix.vecMulVec (ψ j) (star (b j)) = 1) (k : n) :
    Hᴴ *ᵥ ψ k = (E k : 𝕜) • ψ k := by
  have hcomplH : ∑ j : n, Matrix.vecMulVec (b j) (star (ψ j)) = 1 := by
    have h1 := congrArg Matrix.conjTranspose hcompl
    rw [conjTranspose_one, conjTranspose_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Matrix.ext fun i l ↦ ?_
    simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hH : H = ∑ j : n, (E j : 𝕜) • Matrix.vecMulVec (b j) (star (ψ j)) := by
    calc H = H * 1 := (Matrix.mul_one H).symm
      _ = H * ∑ j : n, Matrix.vecMulVec (b j) (star (ψ j)) := by rw [hcomplH]
      _ = ∑ j : n, H * Matrix.vecMulVec (b j) (star (ψ j)) := Matrix.mul_sum _ _ _
      _ = ∑ j : n, (E j : 𝕜) • Matrix.vecMulVec (b j) (star (ψ j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Matrix.ext fun i l ↦ ?_
        have hi := congrArg (fun v : n → 𝕜 ↦ v i) (hb j)
        rw [Matrix.mul_apply, Matrix.smul_apply]
        simp only [vecMulVec_apply, Pi.star_apply, smul_eq_mul, Pi.smul_apply] at hi ⊢
        calc ∑ m : n, H i m * (b j m * star (ψ j l))
            = (∑ m : n, H i m * b j m) * star (ψ j l) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ((E j : 𝕜) * b j i) * star (ψ j l) := by
              have him : (H *ᵥ b j) i = ∑ m : n, H i m * b j m := rfl
              rw [← him, hi]
          _ = (E j : 𝕜) * (b j i * star (ψ j l)) := by ring
  have hH_adj : Hᴴ = ∑ j : n, (E j : 𝕜) • Matrix.vecMulVec (ψ j) (star (b j)) := by
    rw [hH, conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal]
    congr 1
    refine Matrix.ext fun i l ↦ ?_
    simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  rw [hH_adj, sum_mulVec]
  have hterm : ∀ j : n, ((E j : 𝕜) • Matrix.vecMulVec (ψ j) (star (b j))) *ᵥ ψ k =
      (if j = k then (E k : 𝕜) else 0) • ψ j := by
    intro j
    rw [smul_mulVec, vecMulVec_mulVec]
    have hdot : star (b j) ⬝ᵥ ψ k = if j = k then 1 else 0 := by
      have hk := congrArg star (hbiorth k j)
      have hLHS : star (star (ψ k) ⬝ᵥ b j) = star (b j) ⬝ᵥ ψ k := by
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
      rw [hLHS] at hk
      by_cases hjk : j = k
      · subst hjk; simpa using hk
      · have hkj : k ≠ j := fun h ↦ hjk h.symm
        simpa [hjk, hkj] using hk
    rw [hdot]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Completeness of the spectral metric parametrization (Section 2.1): if $H$ admits a
biorthogonal pair of eigenbases $b_j, \psi_j$ ($H b_j = E_j b_j$,
$\langle\!\langle \psi_i \mid b_j \rangle = \delta_{ij}$, completeness
$\sum_j |\psi_j\rangle\!\rangle\langle b_j| = 1$) with pairwise distinct real
eigenvalues $E_j$, then every eligible quasi-Hermitian metric $\Theta$ for $H$ has the form
$\sum_j \kappa_j^2 \lvert \psi_j \rangle\!\rangle \langle\!\langle \psi_j \rvert$ with
$\kappa_j > 0$. -/
theorem eq_sum_eigenOuter_of_isQuasiHermitianWith {H Θ : Matrix n n 𝕜} {b ψ : n → n → 𝕜}
    {E : n → ℝ} (hE : Function.Injective E)
    (hb : ∀ j : n, H *ᵥ b j = (E j : 𝕜) • b j)
    (hbiorth : ∀ i j : n, star (ψ i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hcompl : ∑ j : n, Matrix.vecMulVec (ψ j) (star (b j)) = 1)
    (hΘ : H.IsQuasiHermitianWith Θ) :
    ∃ κ : n → ℝ, (∀ j, 0 < κ j) ∧
      Θ = ∑ j : n, ((κ j : 𝕜) ^ 2) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
  have hpos : Θ.PosDef := hΘ.posDef_metric
  have hint : Hᴴ * Θ = Θ * H := hΘ.conjTranspose_mul_eq
  have hbne : ∀ j : n, b j ≠ 0 := by
    intro j h0
    have h1 := hbiorth j j
    rw [h0, dotProduct_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    exact zero_ne_one h1
  let c : n → ℝ := fun j ↦ RCLike.re (star (b j) ⬝ᵥ (Θ *ᵥ b j))
  have hc_pos : ∀ j : n, 0 < c j := fun j ↦ by
    simpa [c] using (RCLike.lt_iff_re_im.mp (hpos.dotProduct_mulVec_pos (hbne j))).1
  have hcross : ∀ i j : n, i ≠ j → star (b i) ⬝ᵥ (Θ *ᵥ b j) = 0 := by
    intro i j hij
    have hL : star (b i) ⬝ᵥ (Hᴴ *ᵥ (Θ *ᵥ b j)) = (E i : 𝕜) * (star (b i) ⬝ᵥ (Θ *ᵥ b j)) := by
      rw [dotProduct_mulVec, ← Matrix.star_mulVec H (b i), hb i, star_smul, smul_dotProduct,
        RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul]
    have hR : star (b i) ⬝ᵥ ((Θ * H) *ᵥ b j) = (E j : 𝕜) * (star (b i) ⬝ᵥ (Θ *ᵥ b j)) := by
      rw [← mulVec_mulVec, hb j, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have heq : Hᴴ *ᵥ (Θ *ᵥ b j) = (Θ * H) *ᵥ b j := by
      rw [mulVec_mulVec, hint]
    have hdiff : ((E i : 𝕜) - (E j : 𝕜)) * (star (b i) ⬝ᵥ (Θ *ᵥ b j)) = 0 := by
      have := congrArg (star (b i) ⬝ᵥ ·) heq
      rw [hL, hR] at this
      linear_combination this
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact False.elim (hij (hE (RCLike.ofReal_injective (sub_eq_zero.mp h0))))
    · exact h0
  have hΘb : ∀ j : n, Θ *ᵥ b j = (c j : 𝕜) • ψ j := by
    intro j
    have hleft : (1 : Matrix n n 𝕜) *ᵥ (Θ *ᵥ b j) = Θ *ᵥ b j := one_mulVec _
    rw [← hcompl, sum_mulVec] at hleft
    have hterm : ∀ i : n, Matrix.vecMulVec (ψ i) (star (b i)) *ᵥ (Θ *ᵥ b j) =
        (if i = j then (c j : 𝕜) else 0) • ψ i := by
      intro i
      rw [vecMulVec_mulVec]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have him : RCLike.im (star (b i) ⬝ᵥ (Θ *ᵥ b i)) = 0 := by
          simpa using (RCLike.lt_iff_re_im.mp (hpos.dotProduct_mulVec_pos (hbne i))).2.symm
        have hre : ((RCLike.re (star (b i) ⬝ᵥ (Θ *ᵥ b i)) : ℝ) : 𝕜) =
            star (b i) ⬝ᵥ (Θ *ᵥ b i) := by
          apply RCLike.ext <;> simp [him]
        ext k
        simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          smul_eq_mul, c]
        rw [hre, mul_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, hcross i j hij, MulOpposite.op_zero,
          zero_smul, zero_smul]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at hleft
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_smul, zero_smul] at hleft
    exact hleft.symm
  refine ⟨fun j ↦ Real.sqrt (c j), fun j ↦ Real.sqrt_pos.mpr (hc_pos j), ?_⟩
  have hsq : ∀ j : n, ((Real.sqrt (c j) : 𝕜) ^ 2) = (c j : 𝕜) := fun j ↦ by
    norm_cast
    exact Real.sq_sqrt (le_of_lt (hc_pos j))
  simp_rw [hsq]
  have hcomplH : ∑ j : n, Matrix.vecMulVec (b j) (star (ψ j)) = 1 := by
    have h1 := congrArg Matrix.conjTranspose hcompl
    rw [conjTranspose_one, conjTranspose_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Matrix.ext fun i k ↦ ?_
    simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
  calc Θ = Θ * 1 := (Matrix.mul_one Θ).symm
    _ = Θ * ∑ j : n, Matrix.vecMulVec (b j) (star (ψ j)) := by rw [hcomplH]
    _ = ∑ j : n, Θ * Matrix.vecMulVec (b j) (star (ψ j)) := Matrix.mul_sum _ _ _
    _ = ∑ j : n, (c j : 𝕜) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Matrix.ext fun i k ↦ ?_
      have hi := congrArg (fun v : n → 𝕜 ↦ v i) (hΘb j)
      rw [Matrix.mul_apply, Matrix.smul_apply]
      simp only [vecMulVec_apply, Pi.star_apply, smul_eq_mul, Pi.smul_apply] at hi ⊢
      calc ∑ l : n, Θ i l * (b j l * star (ψ j k))
          = (∑ l : n, Θ i l * b j l) * star (ψ j k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ((c j : 𝕜) * ψ j i) * star (ψ j k) := by
          rw [← mulVec_eq_sum]; exact congrArg (· * _) hi
        _ = (c j : 𝕜) * (ψ j i * star (ψ j k)) := by ring
where
  mulVec_eq_sum (M : Matrix n n 𝕜) (v : n → 𝕜) (i : n) :
      (M *ᵥ v) i = ∑ l : n, M i l * v l := rfl

end SpectralMetric

/-! ### Part 3: Hamiltonian-Generated Metrics $\Theta_\rho = \Theta_0 H^\rho$ -/

section HamiltonianMetricsDefs
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The $\rho$-th Hamiltonian-generated metric $\Theta_\rho = \Theta_0 H^\rho$. -/
def hamiltonianMetric (Θ₀ H : Matrix n n R) (ρ : ℕ) : Matrix n n R := Θ₀ * H ^ ρ

/-- Definitional expansion of `hamiltonianMetric`. -/
theorem hamiltonianMetric_def (Θ₀ H : Matrix n n R) (ρ : ℕ) :
    hamiltonianMetric Θ₀ H ρ = Θ₀ * H ^ ρ := by rfl

/-- Zero-exponent evaluation: $\Theta_0 H^0 = \Theta_0$. -/
@[simp, grind =]
theorem hamiltonianMetric_zero (Θ₀ H : Matrix n n R) : hamiltonianMetric Θ₀ H 0 = Θ₀ := by
  simp [hamiltonianMetric_def]

/-- Successor recurrence: $\Theta_{\rho+1} = \Theta_\rho H$. -/
@[simp]
theorem hamiltonianMetric_succ (Θ₀ H : Matrix n n R) (ρ : ℕ) :
    hamiltonianMetric Θ₀ H (ρ + 1) = hamiltonianMetric Θ₀ H ρ * H := by
  simp [hamiltonianMetric_def, pow_succ, Matrix.mul_assoc]

end HamiltonianMetricsDefs

section HamiltonianMetrics
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Intertwining identity $H^* \Theta_\rho = \Theta_\rho H$ for every $\rho \in \mathbb{N}$
whenever $H^* \Theta_0 = \Theta_0 H$. -/
theorem conjTranspose_mul_hamiltonianMetric {Θ₀ H : Matrix n n R}
    (hint : Hᴴ * Θ₀ = Θ₀ * H) (ρ : ℕ) :
    Hᴴ * hamiltonianMetric Θ₀ H ρ = hamiltonianMetric Θ₀ H ρ * H := by
  induction ρ with
  | zero => simpa using hint
  | succ ρ ih =>
    rw [hamiltonianMetric_succ]
    calc Hᴴ * (hamiltonianMetric Θ₀ H ρ * H)
        = (Hᴴ * hamiltonianMetric Θ₀ H ρ) * H := (Matrix.mul_assoc _ _ _).symm
      _ = (hamiltonianMetric Θ₀ H ρ * H) * H := by rw [ih]

/-- Hermiticity of $\Theta_\rho = \Theta_0 H^\rho$ whenever $\Theta_0^* = \Theta_0$ and
$H^* \Theta_0 = \Theta_0 H$. -/
theorem isHermitian_hamiltonianMetric {Θ₀ H : Matrix n n R} (hΘ : Θ₀.IsHermitian)
    (hint : Hᴴ * Θ₀ = Θ₀ * H) (ρ : ℕ) :
    (hamiltonianMetric Θ₀ H ρ).IsHermitian := by
  rw [IsHermitian]
  induction ρ with
  | zero => simpa using hΘ.eq
  | succ ρ ih =>
    rw [hamiltonianMetric_succ, conjTranspose_mul, ih]
    exact conjTranspose_mul_hamiltonianMetric hint ρ

/-- If $H$ is $\Theta_0$-pseudo-Hermitian and invertible (or $\rho = 0$), then $H$ is
$\Theta_\rho$-pseudo-Hermitian for $\Theta_\rho = \Theta_0 H^\rho$. -/
theorem isPseudoHermitianWith_hamiltonianMetric {Θ₀ H : Matrix n n R}
    (hH : H.IsPseudoHermitianWith Θ₀) {ρ : ℕ} (hunit : ρ = 0 ∨ IsUnit H) :
    H.IsPseudoHermitianWith (hamiltonianMetric Θ₀ H ρ) := by
  rw [isPseudoHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨isHermitian_hamiltonianMetric hH.isHermitian_metric hH.conjTranspose_mul_eq ρ, ?_,
    conjTranspose_mul_hamiltonianMetric hH.conjTranspose_mul_eq ρ⟩
  rcases hunit with rfl | hHu
  · simpa using hH.isUnit
  · rw [hamiltonianMetric_def]
    exact hH.isUnit.mul (hHu.pow ρ)

end HamiltonianMetrics

section HamiltonianMetricsRCLike
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Congruence factorization for even exponents $\rho = 2k$:
$\Theta_0 H^{2k} = (H^k)^* \Theta_0 H^k$. -/
theorem hamiltonianMetric_two_mul {Θ₀ H : Matrix n n 𝕜} (hint : Hᴴ * Θ₀ = Θ₀ * H) (k : ℕ) :
    hamiltonianMetric Θ₀ H (2 * k) = (H ^ k)ᴴ * Θ₀ * H ^ k := by
  have hk : (H ^ k)ᴴ * Θ₀ = Θ₀ * H ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (H ^ (k + 1))ᴴ * Θ₀
          = (H ^ k * H)ᴴ * Θ₀ := by rw [pow_succ]
        _ = Hᴴ * ((H ^ k)ᴴ * Θ₀) := by rw [conjTranspose_mul, Matrix.mul_assoc]
        _ = Hᴴ * (Θ₀ * H ^ k) := by rw [ih]
        _ = (Hᴴ * Θ₀) * H ^ k := (Matrix.mul_assoc _ _ _).symm
        _ = Θ₀ * (H * H ^ k) := by rw [hint, Matrix.mul_assoc]
        _ = Θ₀ * H ^ (k + 1) := by rw [← pow_succ']
  calc hamiltonianMetric Θ₀ H (2 * k)
      = Θ₀ * (H ^ k * H ^ k) := by rw [hamiltonianMetric_def, two_mul, pow_add]
    _ = (Θ₀ * H ^ k) * H ^ k := (Matrix.mul_assoc _ _ _).symm
    _ = (H ^ k)ᴴ * Θ₀ * H ^ k := by rw [hk]

/-- For every even exponent $\rho = 2k$ and invertible $H$ satisfying $H^* \Theta_0 = \Theta_0 H$
with $\Theta_0 > 0$, $\Theta_{2k} = \Theta_0 H^{2k}$ is positive definite and $H$ is
$\Theta_{2k}$-quasi-Hermitian. -/
theorem isQuasiHermitianWith_hamiltonianMetric_even {Θ₀ H : Matrix n n 𝕜}
    (hH : H.IsQuasiHermitianWith Θ₀) (hHu : IsUnit H) (k : ℕ) :
    H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H (2 * k)) := by
  have hdet : IsUnit (H ^ k).det := by
    rw [det_pow]; exact ((isUnit_iff_isUnit_det H).mp hHu).pow k
  have hinj : Function.Injective (H ^ k).mulVec := by
    intro u v huv
    have hd := congrArg ((H ^ k)⁻¹ *ᵥ ·) huv
    simpa only [mulVec_mulVec, nonsing_inv_mul (H ^ k) hdet, one_mulVec] using hd
  have hpos : (hamiltonianMetric Θ₀ H (2 * k)).PosDef := by
    rw [hamiltonianMetric_two_mul hH.conjTranspose_mul_eq k]
    exact hH.posDef_metric.conjTranspose_mul_mul_same hinj
  exact isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq.mpr
    ⟨hpos, conjTranspose_mul_hamiltonianMetric hH.conjTranspose_mul_eq (2 * k)⟩

/-- Spectral expansion of the Hamiltonian-generated metric:
$\Theta_\rho(\vec{\kappa}) = \Theta_0(\vec{\kappa}) H^\rho = \sum_{j} |\psi_j\rangle\!\rangle
\kappa_j^2 E_j^\rho \langle\!\langle \psi_j|$. -/
theorem hamiltonianMetric_eigenOuter_eq (H : Matrix n n 𝕜) (ψ : n → n → 𝕜) (E : n → ℝ)
    (c : n → 𝕜) (heig : ∀ j : n, Hᴴ *ᵥ ψ j = (E j : 𝕜) • ψ j) (ρ : ℕ) :
    hamiltonianMetric (∑ j : n, c j • Matrix.vecMulVec (ψ j) (star (ψ j))) H ρ =
      ∑ j : n, (c j * (E j : 𝕜) ^ ρ) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [hamiltonianMetric_succ, ih, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul]
    have hmul : Matrix.vecMulVec (ψ j) (star (ψ j)) * H =
        (E j : 𝕜) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
      refine Matrix.ext fun i k ↦ ?_
      rw [Matrix.mul_apply, Matrix.smul_apply]
      simp only [vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      have hk := congrArg (fun v : n → 𝕜 ↦ star (v k)) (heig j)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
        RCLike.star_def, RCLike.conj_ofReal, conjTranspose_apply] at hk
      have hk' : ∑ l : n, star (ψ j l) * H l k = (E j : 𝕜) * star (ψ j k) := by
        calc ∑ l : n, star (ψ j l) * H l k
            = ∑ l : n, star (ψ j l) * star (star (H l k)) :=
              Finset.sum_congr rfl fun l _ ↦ by rw [star_star]
          _ = star (ψ j k) * (E j : 𝕜) := by simpa [RCLike.star_def] using hk
          _ = (E j : 𝕜) * star (ψ j k) := mul_comm _ _
      calc ∑ l : n, (ψ j i * star (ψ j l)) * H l k
          = ψ j i * ∑ l : n, star (ψ j l) * H l k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (E j : 𝕜) * (ψ j i * star (ψ j k)) := by rw [hk']; ring
    rw [hmul, smul_smul, pow_succ]
    congr 1
    ring

/-- When all eigenvalues $E_j$ are strictly positive and $\kappa_j \neq 0$, every
$\Theta_\rho(\vec{\kappa}) = \Theta_0(\vec{\kappa}) H^\rho$ defines an eligible positive-definite
metric making $H$ quasi-Hermitian. -/
theorem isQuasiHermitianWith_hamiltonianMetric_of_eigenpos {H : Matrix n n 𝕜} {ψ : n → n → 𝕜}
    {E κ : n → ℝ} (hψ : LinearIndependent 𝕜 ψ) (hκ : ∀ j, κ j ≠ 0) (hE : ∀ j, 0 < E j)
    (heig : ∀ j : n, Hᴴ *ᵥ ψ j = (E j : 𝕜) • ψ j) (ρ : ℕ) :
    H.IsQuasiHermitianWith
      (hamiltonianMetric (∑ j : n, ((κ j : 𝕜) ^ 2) • Matrix.vecMulVec (ψ j) (star (ψ j)))
        H ρ) := by
  let Θ₀ := ∑ j : n, ((κ j : 𝕜) ^ 2) • Matrix.vecMulVec (ψ j) (star (ψ j))
  have h_eq : hamiltonianMetric Θ₀ H ρ =
      ∑ j : n, ((κ j * (Real.sqrt (E j)) ^ ρ : ℝ) : 𝕜) ^ 2 •
        Matrix.vecMulVec (ψ j) (star (ψ j)) := by
    rw [hamiltonianMetric_eigenOuter_eq H ψ E (fun j ↦ (κ j : 𝕜) ^ 2) heig ρ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    norm_cast
    rw [mul_pow, ← pow_mul, mul_comm ρ 2, pow_mul, Real.sq_sqrt (le_of_lt (hE j))]
  rw [h_eq]
  refine isQuasiHermitianWith_sum_eigenOuter hψ ?_ heig
  intro j
  exact mul_ne_zero (hκ j) (pow_ne_zero ρ (Real.sqrt_ne_zero'.mpr (hE j)))

/-- If $H$ is $\Theta_0$-quasi-Hermitian and admits a linearly independent family of right
eigenvectors $b_j$ with pairwise distinct strictly positive eigenvalues $E_j > 0$, then for every
$\rho \in \mathbb{N}$ the Hamiltonian-generated metric $\Theta_\rho = \Theta_0 H^\rho$ is positive
definite and $H$ is $\Theta_\rho$-quasi-Hermitian. -/
theorem isQuasiHermitianWith_hamiltonianMetric_of_rightEigenbasis {H Θ₀ : Matrix n n 𝕜}
    {b : n → (n → 𝕜)} {E : n → ℝ} (hH : H.IsQuasiHermitianWith Θ₀)
    (hb : LinearIndependent 𝕜 b) (hE_inj : Function.Injective E)
    (hE_pos : ∀ j : n, 0 < E j) (heig : ∀ j : n, H *ᵥ b j = (E j : 𝕜) • b j) (ρ : ℕ) :
    H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H ρ) := by
  classical
  have hpow : ∀ r : ℕ, ∀ j : n, H ^ r *ᵥ b j = ((E j : 𝕜) ^ r) • b j := by
    intro r j
    induction r with
    | zero => simp
    | succ r ih =>
      calc (H ^ (r + 1)) *ᵥ b j
          = (H * H ^ r) *ᵥ b j := by rw [pow_succ']
        _ = H *ᵥ (H ^ r *ᵥ b j) := (mulVec_mulVec _ _ _).symm
        _ = H *ᵥ (((E j : 𝕜) ^ r) • b j) := by rw [ih]
        _ = ((E j : 𝕜) ^ r) • (H *ᵥ b j) := mulVec_smul _ _ _
        _ = ((E j : 𝕜) ^ r) • ((E j : 𝕜) • b j) := by rw [heig j]
        _ = ((E j : 𝕜) ^ (r + 1)) • b j := by rw [smul_smul, ← pow_succ]
  have hΘ_herm : (hamiltonianMetric Θ₀ H ρ).IsHermitian :=
    isHermitian_hamiltonianMetric hH.posDef_metric.isHermitian hH.conjTranspose_mul_eq ρ
  have hcross : ∀ i j : n, i ≠ j → star (b i) ⬝ᵥ (Θ₀ *ᵥ b j) = 0 := by
    intro i j hij
    have hL : star (b i) ⬝ᵥ (Hᴴ *ᵥ (Θ₀ *ᵥ b j)) = (E i : 𝕜) * (star (b i) ⬝ᵥ (Θ₀ *ᵥ b j)) := by
      rw [dotProduct_mulVec, ← Matrix.star_mulVec H (b i), heig i, star_smul, smul_dotProduct,
        RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul]
    have hR : star (b i) ⬝ᵥ ((Θ₀ * H) *ᵥ b j) = (E j : 𝕜) * (star (b i) ⬝ᵥ (Θ₀ *ᵥ b j)) := by
      rw [← mulVec_mulVec, heig j, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hdiff : ((E i : 𝕜) - (E j : 𝕜)) * (star (b i) ⬝ᵥ (Θ₀ *ᵥ b j)) = 0 := by
      have heq := congrArg (fun M : Matrix n n 𝕜 ↦ star (b i) ⬝ᵥ (M *ᵥ b j))
        hH.conjTranspose_mul_eq
      rw [← mulVec_mulVec, hL, hR] at heq
      linear_combination heq
    exact (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦
      hij (hE_inj (RCLike.ofReal_injective (sub_eq_zero.mp h0)))
  let B : Module.Basis n 𝕜 (n → 𝕜) := basisOfPiSpaceOfLinearIndependent hb
  refine isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq.mpr ⟨?_, ?_⟩
  · refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hΘ_herm, fun x hx ↦ ?_⟩
    let c : n → 𝕜 := fun j ↦ B.repr x j
    have hx_eq : x = ∑ j : n, c j • b j := by
      calc x = ∑ j : n, B.repr x j • B j := (B.sum_repr x).symm
        _ = ∑ j : n, c j • b j := by simp [B, c]
    have hmul : hamiltonianMetric Θ₀ H ρ *ᵥ x =
        ∑ j : n, (c j * (E j : 𝕜) ^ ρ) • (Θ₀ *ᵥ b j) := by
      rw [hx_eq, hamiltonianMetric_def, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul, ← mulVec_mulVec, hpow ρ j, mulVec_smul, smul_smul]
    have hstar : star x = ∑ i : n, star (c i) • star (b i) := by
      rw [hx_eq, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact star_smul (c i) (b i)
    let d : n → 𝕜 := fun i ↦ star (b i) ⬝ᵥ (Θ₀ *ᵥ b i)
    have hd_pos : ∀ i : n, 0 < d i := fun i ↦
      hH.posDef_metric.dotProduct_mulVec_pos (hb.ne_zero i)
    have hd_re : ∀ i : n, 0 < RCLike.re (d i) := fun i ↦ by
      simpa using (RCLike.lt_iff_re_im.mp (hd_pos i)).1
    have hd_im : ∀ i : n, RCLike.im (d i) = 0 := fun i ↦ by
      simpa using (RCLike.lt_iff_re_im.mp (hd_pos i)).2.symm
    have hdot_eq : star x ⬝ᵥ (hamiltonianMetric Θ₀ H ρ *ᵥ x) =
        ((∑ i : n, ‖c i‖ ^ 2 * E i ^ ρ * RCLike.re (d i) : ℝ) : 𝕜) := by
      have hsum_cast : (∑ i : n, ((‖c i‖ ^ 2 * E i ^ ρ * RCLike.re (d i) : ℝ) : 𝕜)) =
          ((∑ i : n, ‖c i‖ ^ 2 * E i ^ ρ * RCLike.re (d i) : ℝ) : 𝕜) := by
        norm_cast
      rw [hstar, hmul, sum_dotProduct, ← hsum_cast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
      have hsingle : (∑ j : n, star (b i) ⬝ᵥ ((c j * (E j : 𝕜) ^ ρ) • (Θ₀ *ᵥ b j))) =
          (c i * (E i : 𝕜) ^ ρ) * d i := by
        rw [Finset.sum_eq_single i]
        · rw [dotProduct_smul, smul_eq_mul]
        · intro j _ hji
          rw [dotProduct_smul, hcross i j hji.symm, smul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsingle]
      have hcc : star (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_mul]
        norm_cast
      have hdd : d i = ((RCLike.re (d i) : ℝ) : 𝕜) := by
        apply RCLike.ext <;> simp [hd_im i]
      have hepow : (E i : 𝕜) ^ ρ = ((E i ^ ρ : ℝ) : 𝕜) := by norm_cast
      have hmul' : star (c i) * ((c i * (E i : 𝕜) ^ ρ) * d i) =
          (star (c i) * c i) * (E i : 𝕜) ^ ρ * d i := by ring
      rw [hmul', hcc, hepow, hdd]
      norm_cast
    have hc_ne : ∃ i₀ : n, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      rw [hx_eq]
      simp [hall]
    rcases hc_ne with ⟨i₀, hi₀⟩
    have hterm_nonneg : ∀ i ∈ Finset.univ, 0 ≤ ‖c i‖ ^ 2 * E i ^ ρ * RCLike.re (d i) :=
      fun i _ ↦ by
        have hEi : 0 ≤ E i := (hE_pos i).le
        have hdi : 0 ≤ RCLike.re (d i) := (hd_re i).le
        positivity
    have hi₀_pos : 0 < ‖c i₀‖ ^ 2 * E i₀ ^ ρ * RCLike.re (d i₀) :=
      mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hi₀)) (pow_pos (hE_pos i₀) ρ))
        (hd_re i₀)
    have hsum_pos : 0 < ∑ i : n, ‖c i‖ ^ 2 * E i ^ ρ * RCLike.re (d i) :=
      lt_of_lt_of_le hi₀_pos
        (Finset.single_le_sum hterm_nonneg (Finset.mem_univ i₀))
    rw [hdot_eq]
    exact RCLike.lt_iff_re_im.mpr ⟨by simpa using hsum_pos, by simp⟩
  · exact conjTranspose_mul_hamiltonianMetric hH.conjTranspose_mul_eq ρ

/-- If $H$ is $\Theta_0$-quasi-Hermitian and its characteristic polynomial has pairwise distinct
strictly positive real roots $E_j > 0$ indexed by $j \in n$, then for every $\rho \in \mathbb{N}$
the Hamiltonian-generated metric $\Theta_\rho = \Theta_0 H^\rho$ defines an eligible
positive-definite metric making $H$ quasi-Hermitian. -/
theorem isQuasiHermitianWith_hamiltonianMetric_of_distinct_pos_charpoly {H Θ₀ : Matrix n n 𝕜}
    {E : n → ℝ} (hH : H.IsQuasiHermitianWith Θ₀) (hE_inj : Function.Injective E)
    (hE_pos : ∀ j : n, 0 < E j) (hroot : ∀ j : n, Polynomial.IsRoot H.charpoly (E j : 𝕜))
    (ρ : ℕ) :
    H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H ρ) := by
  classical
  have hex : ∀ j : n, ∃ v : n → 𝕜, v ≠ 0 ∧ H *ᵥ v = (E j : 𝕜) • v := by
    intro j
    have hdet : (Matrix.scalar n (E j : 𝕜) - H).det = 0 := by
      have hr := hroot j
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hr
      exact hr
    obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv, ?_⟩
    have hsub : (E j : 𝕜) • v - H *ᵥ v = 0 := by
      have hsc : Matrix.scalar n (E j : 𝕜) = (E j : 𝕜) • (1 : Matrix n n 𝕜) := by
        ext a b
        by_cases hab : a = b <;> simp [Matrix.scalar_apply, hab]
      rw [hsc, sub_mulVec, smul_mulVec, one_mulVec] at hmv
      exact hmv
    exact (sub_eq_zero.mp hsub).symm
  let b : n → (n → 𝕜) := fun j ↦ Classical.choose (hex j)
  have hbne : ∀ j : n, b j ≠ 0 := fun j ↦ (Classical.choose_spec (hex j)).1
  have heig : ∀ j : n, H *ᵥ b j = (E j : 𝕜) • b j := fun j ↦ (Classical.choose_spec (hex j)).2
  have hb_ind : LinearIndependent 𝕜 b :=
    Module.End.eigenvectors_linearIndependent' H.mulVecLin (fun j ↦ (E j : 𝕜))
      (fun _ _ h ↦ hE_inj (RCLike.ofReal_injective h)) b
      (fun j ↦ ⟨Module.End.mem_eigenspace_iff.mpr (heig j), hbne j⟩)
  exact isQuasiHermitianWith_hamiltonianMetric_of_rightEigenbasis hH hb_ind hE_inj hE_pos heig ρ

end HamiltonianMetricsRCLike

end Papers.arxiv_2408_02491
