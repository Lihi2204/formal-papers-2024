/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Improved regularity and analyticity of Cannone-Karch solutions
   of the three-dimensional Navier-Stokes equations on the torus", arXiv:2402.01038,
   https://arxiv.org/abs/2402.01038, DOI: https://doi.org/10.1007/s00605-024-02012-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Bilinear.Basic
public import PaperLib.Analysis.Fourier.Pseudomeasure.LatticeConv
public import PaperLib.Analysis.Fourier.Pseudomeasure.SpaceTime

/-!
# Preliminaries and Space-Time Function Spaces for Three-Dimensional Navier--Stokes

Formalization under standard Lean axioms of Sections 1 and 2 of David M. Ambrose,
Milton C. Lopes Filho, and Helena J. Nussenzveig Lopes, *Improved regularity and analyticity of
Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the torus*
(`arXiv:2402.01038v1`, `improved-regularity-ns-pm_-_Lopes2.tex`).

This module introduces the three-dimensional periodic spatial and space-time Banach-space
abbreviations in `namespace Papers.arxiv_2402_01038`, establishes the pseudomeasure norm
identities and critical-space separation between $PM^2(\mathbb{T}^3)$ and $X^{-1}(\mathbb{T}^3)$
from Section 1, and proves the lattice $\ell^2$/$\ell^\infty$ comparison, the three-dimensional
discrete lattice convolution decay estimate (Lemma 1), the abstract Banach-space bilinear
fixed-point theorem (Lemma 2), and the space-time norms on $\mathcal{PM}^b$, $\mathcal{Z}^c$, and
$X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ from Section 2.

## Main declarations

* `Papers.arxiv_2402_01038.Torus3`, `Papers.arxiv_2402_01038.Vec3C`,
  `Papers.arxiv_2402_01038.PeriodicDist3`, `Papers.arxiv_2402_01038.ScalarPM3`,
  `Papers.arxiv_2402_01038.VecPM3`, `Papers.arxiv_2402_01038.ZeroMeanVecPM3`,
  `Papers.arxiv_2402_01038.SpaceTimePM3`, `Papers.arxiv_2402_01038.SpaceTimeZ3`,
  `Papers.arxiv_2402_01038.SolutionSpaceX`: three-dimensional torus, complex Euclidean velocity
  space, periodic distributions, spatial pseudomeasure spaces $PM^a$ and $PM^a_0$, space-time
  spaces $\mathcal{PM}^b$ and $\mathcal{Z}^c$, and the two-norm parabolic solution space
  $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$.
* `Papers.arxiv_2402_01038.fourierCoeffDist_ofIntegrableFun_torus3`,
  `Papers.arxiv_2402_01038.ext_fourierCoeff_periodicDist3`,
  `Papers.arxiv_2402_01038.norm_scalarPM3_eq`, `Papers.arxiv_2402_01038.norm_vecPM3_eq`,
  `Papers.arxiv_2402_01038.completeSpace_scalarPM3`,
  `Papers.arxiv_2402_01038.completeSpace_vecPM3`,
  `Papers.arxiv_2402_01038.completeSpace_zeroMeanVecPM3`,
  `Papers.arxiv_2402_01038.norm_toPseudomeasure_zeroMeanVecPM3`,
  `Papers.arxiv_2402_01038.norm_zeroMeanVecPM3_eq_sSup_ne_zero`: Fourier coefficient
  characterization, Banach completeness, and zero-mean norm reduction on $PM^a(\mathbb{T}^3)$.
* `Papers.arxiv_2402_01038.exists_zeroMeanScalarPM3_two_not_wienerDeriv`,
  `Papers.arxiv_2402_01038.exists_wienerDeriv_scalar_not_memPseudomeasure_two`,
  `Papers.arxiv_2402_01038.exists_zeroMeanVecPM3_two_not_wienerDeriv`,
  `Papers.arxiv_2402_01038.exists_wienerDeriv_vec_not_memPseudomeasure_two`: mutual non-inclusion
  between $PM^2(\mathbb{T}^3)$ and the derivative-Wiener critical space $X^{-1}(\mathbb{T}^3)$.
* `Papers.arxiv_2402_01038.sqrt_three_div_three_mul_norm_intVec_le`,
  `Papers.arxiv_2402_01038.norm_le_norm_intVec`,
  `Papers.arxiv_2402_01038.norm_intVec_linfty_bounds`,
  `Papers.arxiv_2402_01038.norm_realVec3_linfty_bounds`: Euclidean versus $\ell^\infty$ norm
  comparison $(\sqrt{3}/3) |x| \le |x|_\infty \le |x|$ in three dimensions.
* `Papers.arxiv_2402_01038.key_lemma_explicit`, `Papers.arxiv_2402_01038.key_lemma`:
  summability and $O(|k|^{-1})$ decay of $\sum_{j \in \mathbb{Z}^3_* \setminus \{k\}} |j|^{-2}
  |k - j|^{-2}$.
* `Papers.arxiv_2402_01038.fixed_point_lemma`,
  `Papers.arxiv_2402_01038.fixed_point_lemma_complex`: abstract Banach-space quadratic
  fixed-point existence, open-ball uniqueness, and linear-scaling norm bound $\|x\| \le 2 \|x_0\|$.
* `Papers.arxiv_2402_01038.norm_spaceTimePM3_eq`,
  `Papers.arxiv_2402_01038.norm_spaceTimePM3_eq_sSup_slice`,
  `Papers.arxiv_2402_01038.completeSpace_spaceTimePM3`,
  `Papers.arxiv_2402_01038.norm_spaceTimeZ3_eq`,
  `Papers.arxiv_2402_01038.norm_solutionSpaceX_eq`,
  `Papers.arxiv_2402_01038.completeSpace_solutionSpaceX`,
  `Papers.arxiv_2402_01038.norm_toSpaceTimePM_le_solutionSpaceX`,
  `Papers.arxiv_2402_01038.norm_toSpaceTimeZ_le_solutionSpaceX`,
  `Papers.arxiv_2402_01038.cross_norm_mul_le_solutionSpaceX`: space-time norm formulas and
  bilinear product inequalities on $\mathcal{PM}^b$, $\mathcal{Z}^c$, and
  $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$.

## Source correspondence

Anchored to `improved-regularity-ns-pm_-_Lopes2.tex`
(`arXiv:2402.01038v1`):
* Equation (`\label{fourierSeries}`, lines 66–70): `Papers.arxiv_2402_01038.Torus3`,
  `Papers.arxiv_2402_01038.PeriodicDist3`,
  `Papers.arxiv_2402_01038.fourierCoeffDist_ofIntegrableFun_torus3`,
  `Papers.arxiv_2402_01038.ext_fourierCoeff_periodicDist3`.
* Definition 1 (`\label{PMa}`, lines 74–80) & Section 1 critical-space comparison (line 99):
  `Papers.arxiv_2402_01038.ScalarPM3`, `Papers.arxiv_2402_01038.VecPM3`,
  `Papers.arxiv_2402_01038.ZeroMeanVecPM3`, `Papers.arxiv_2402_01038.norm_scalarPM3_eq`,
  `Papers.arxiv_2402_01038.norm_vecPM3_eq`, `Papers.arxiv_2402_01038.completeSpace_scalarPM3`,
  `Papers.arxiv_2402_01038.completeSpace_vecPM3`,
  `Papers.arxiv_2402_01038.completeSpace_zeroMeanVecPM3`,
  `Papers.arxiv_2402_01038.norm_toPseudomeasure_zeroMeanVecPM3`,
  `Papers.arxiv_2402_01038.norm_zeroMeanVecPM3_eq_sSup_ne_zero`,
  `Papers.arxiv_2402_01038.exists_zeroMeanScalarPM3_two_not_wienerDeriv`,
  `Papers.arxiv_2402_01038.exists_wienerDeriv_scalar_not_memPseudomeasure_two`,
  `Papers.arxiv_2402_01038.exists_zeroMeanVecPM3_two_not_wienerDeriv`,
  `Papers.arxiv_2402_01038.exists_wienerDeriv_vec_not_memPseudomeasure_two`.
* Section 2 (`\label{preliminarySection}`, line 129):
  `Papers.arxiv_2402_01038.sqrt_three_div_three_mul_norm_intVec_le`,
  `Papers.arxiv_2402_01038.norm_le_norm_intVec`,
  `Papers.arxiv_2402_01038.norm_intVec_linfty_bounds`,
  `Papers.arxiv_2402_01038.norm_realVec3_linfty_bounds`.
* Lemma 1 (`\label{keyLemma}`, lines 132–137): `Papers.arxiv_2402_01038.key_lemma_explicit`,
  `Papers.arxiv_2402_01038.key_lemma`.
* Lemma 2 (`\label{fixedpoint}`, lines 179–185): `Papers.arxiv_2402_01038.fixed_point_lemma`,
  `Papers.arxiv_2402_01038.fixed_point_lemma_complex`.
* Definition 2 (`\label{calPMb}`, lines 194–199), Definition 3 (`\label{calZc}`, lines 203–208),
  and two-norm intersection $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ (lines 213–217):
  `Papers.arxiv_2402_01038.SpaceTimePM3`, `Papers.arxiv_2402_01038.SpaceTimeZ3`,
  `Papers.arxiv_2402_01038.SolutionSpaceX`, `Papers.arxiv_2402_01038.norm_spaceTimePM3_eq`,
  `Papers.arxiv_2402_01038.norm_spaceTimePM3_eq_sSup_slice`,
  `Papers.arxiv_2402_01038.completeSpace_spaceTimePM3`,
  `Papers.arxiv_2402_01038.norm_spaceTimeZ3_eq`,
  `Papers.arxiv_2402_01038.norm_solutionSpaceX_eq`,
  `Papers.arxiv_2402_01038.completeSpace_solutionSpaceX`,
  `Papers.arxiv_2402_01038.norm_toSpaceTimePM_le_solutionSpaceX`,
  `Papers.arxiv_2402_01038.norm_toSpaceTimeZ_le_solutionSpaceX`,
  `Papers.arxiv_2402_01038.cross_norm_mul_le_solutionSpaceX`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01038

/-! ### 1. Spatial and Space-Time Carrier Abbreviations -/

/-- The three-dimensional $2\pi$-periodic torus $\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$,
modeling $[0, 2\pi]^3$ with periodic boundary conditions. -/
abbrev Torus3 : Type := Fourier.TwoPiTorus 3

/-- Three-dimensional complex Euclidean space $\mathbb{C}^3$ equipped with the $\ell^2$ norm. -/
abbrev Vec3C : Type := Fourier.CVec 3

/-- Vector-valued periodic distributions $\mathcal{D}'(\mathbb{T}^3; E)$ on `Torus3`. -/
abbrev PeriodicDist3 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Fourier.PeriodicDist 3 E

/-- Scalar pseudomeasure Banach space $PM^a(\mathbb{T}^3; \mathbb{C})$ of order $a \in \mathbb{R}$
on `Torus3`. -/
abbrev ScalarPM3 (a : ℝ) : Type := Fourier.Pseudomeasure 3 ℂ a

/-- Three-dimensional vector-valued pseudomeasure Banach space $PM^a(\mathbb{T}^3; \mathbb{C}^3)$
of order $a \in \mathbb{R}$ on `Torus3`. -/
abbrev VecPM3 (a : ℝ) : Type := Fourier.Pseudomeasure 3 Vec3C a

/-- Zero-mean three-dimensional vector-valued pseudomeasure Banach space
$PM^a_0(\mathbb{T}^3; \mathbb{C}^3)$ of order $a \in \mathbb{R}$ on `Torus3`. -/
abbrev ZeroMeanVecPM3 (a : ℝ) : Type := Fourier.ZeroMeanPM 3 Vec3C a

/-- Zero-mean space-time pseudomeasure Banach space
$\mathcal{PM}^b([0, \infty) \times \mathbb{T}^3)$ with norm
$\sup_{k \neq 0} \sup_{t \ge 0} |k|^b |\hat{f}(t, k)|$. -/
abbrev SpaceTimePM3 (b : ℝ) : Type := Fourier.SpaceTimePM 3 Vec3C b

/-- Zero-mean time-integrated parabolic space $\mathcal{Z}^c([0, \infty) \times \mathbb{T}^3)$
with norm $\sup_{k \neq 0} \int_0^\infty |k|^c |\hat{f}(t, k)|\,\mathrm{d}t$. -/
abbrev SpaceTimeZ3 (c : ℝ) : Type := Fourier.SpaceTimeZ 3 Vec3C c

/-- The two-norm parabolic solution space $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ equipped with the
sum norm $\vertiii{f} = \|f\|_{\mathcal{PM}^2} + \|f\|_{\mathcal{Z}^4}$. -/
abbrev SolutionSpaceX : Type := Fourier.SpaceTimePMZ 3 Vec3C 2 4

/-! ### 2. Periodic Fourier Coefficients, $PM^a$ Norms, and Critical-Space Separation -/

section SpatialPseudomeasures

/-- Distributional Fourier coefficients of a Bochner-integrable function $f : \mathbb{T}^3 \to E$
agree with the classical Haar Fourier integrals
$\int_{\mathbb{T}^3} e^{-i k \cdot x} f(x)\,\mathrm{d}x$. -/
theorem fourierCoeffDist_ofIntegrableFun_torus3 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : Torus3 → E}
    (hf : MeasureTheory.Integrable f (Fourier.twoPiHaarMeasure 3)) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (Fourier.PeriodicDist.ofIntegrableFun hf : PeriodicDist3 E) k =
      ∫ x : Torus3, Fourier.twoPiChar (-k) x • f x ∂(Fourier.twoPiHaarMeasure 3) :=
  Fourier.fourierCoeffDist_ofIntegrableFun hf k

/-- Two periodic distributions in `PeriodicDist3 E` with identical Fourier coefficients at every
frequency $k \in \mathbb{Z}^3$ are equal. -/
theorem ext_fourierCoeff_periodicDist3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : PeriodicDist3 E}
    (h : ∀ k : Fin 3 → ℤ, Fourier.fourierCoeffDist u k = Fourier.fourierCoeffDist v k) :
    u = v :=
  Fourier.PeriodicDist.ext_fourierCoeff h

/-- Norm formula on the scalar pseudomeasure space `ScalarPM3 a`:
$\|f\|_{PM^a} = |\hat{f}(0)| + \sup_{k \in \mathbb{Z}^3} |k|^a |\hat{f}(k)|$. -/
theorem norm_scalarPM3_eq (a : ℝ) (f : ScalarPM3 a) :
    ‖f‖ = ‖Fourier.fourierCoeffDist f.toDist 0‖ +
      sSup (Set.range fun k : Fin 3 → ℤ ↦
        ‖Fourier.intVec k‖ ^ a * ‖Fourier.fourierCoeffDist f.toDist k‖) :=
  Fourier.Pseudomeasure.norm_def f

/-- Norm formula on the vector-valued pseudomeasure space `VecPM3 a`:
$\|f\|_{PM^a} = |\hat{f}(0)| + \sup_{k \in \mathbb{Z}^3} |k|^a |\hat{f}(k)|$. -/
theorem norm_vecPM3_eq (a : ℝ) (f : VecPM3 a) :
    ‖f‖ = ‖Fourier.fourierCoeffDist f.toDist 0‖ +
      sSup (Set.range fun k : Fin 3 → ℤ ↦
        ‖Fourier.intVec k‖ ^ a * ‖Fourier.fourierCoeffDist f.toDist k‖) :=
  Fourier.Pseudomeasure.norm_def f

/-- Banach completeness of `ScalarPM3 a` for every $a \in \mathbb{R}$. -/
theorem completeSpace_scalarPM3 (a : ℝ) : CompleteSpace (ScalarPM3 a) :=
  inferInstance

/-- Banach completeness of `VecPM3 a` for every $a \in \mathbb{R}$. -/
theorem completeSpace_vecPM3 (a : ℝ) : CompleteSpace (VecPM3 a) :=
  inferInstance

/-- Banach completeness of the zero-mean pseudomeasure space `ZeroMeanVecPM3 a` for every
$a \in \mathbb{R}$. -/
theorem completeSpace_zeroMeanVecPM3 (a : ℝ) : CompleteSpace (ZeroMeanVecPM3 a) :=
  inferInstance

/-- Isometric inclusion of `ZeroMeanVecPM3 a` into `VecPM3 a`: for distributions of zero mean,
omitting $|\hat{f}(0)|$ leaves the $PM^a$ norm unchanged. -/
theorem norm_toPseudomeasure_zeroMeanVecPM3 {a : ℝ} (f : ZeroMeanVecPM3 a) :
    ‖(f.toPseudomeasure : VecPM3 a)‖ = ‖f‖ :=
  Fourier.norm_toPseudomeasure f

/-- On `ZeroMeanVecPM3 a`, the $PM^a$ norm equals the supremum over nonzero lattice frequencies
$\sup_{k \in \mathbb{Z}^3 \setminus \{0\}} |k|^a |\hat{f}(k)|$. -/
theorem norm_zeroMeanVecPM3_eq_sSup_ne_zero {a : ℝ} (f : ZeroMeanVecPM3 a) :
    ‖f‖ = sSup {r : ℝ | ∃ k : Fin 3 → ℤ, k ≠ 0 ∧
      r = ‖Fourier.intVec k‖ ^ a * ‖Fourier.fourierCoeffDist f.toDist k‖} := by
  rw [Fourier.norm_zeroMeanPM_eq_sSup_ne_zero]
  congr 1
  ext r
  simp [exists_prop]

/-- Non-inclusion $PM^2(\mathbb{T}^3) \not\subset X^{-1}(\mathbb{T}^3)$ in the scalar case:
there exists a zero-mean scalar distribution $f$ with $\|f\|_{PM^2} = 1$ whose derivative-Wiener
Fourier series $\sum_{k \in \mathbb{Z}^3} |k|^{-1} |\hat{f}(k)|$ diverges. -/
theorem exists_zeroMeanScalarPM3_two_not_wienerDeriv :
    ∃ f : Fourier.ZeroMeanPM 3 ℂ 2,
      ‖(f.toPseudomeasure : ScalarPM3 2)‖ = 1 ∧
      ¬ Summable fun k : Fin 3 → ℤ ↦
        ‖Fourier.intVec k‖⁻¹ * ‖Fourier.fourierCoeffDist f.toDist k‖ := by
  obtain ⟨f, hf_norm, hf_not⟩ := Fourier.exists_zeroMeanPM_two_not_wienerDeriv
  exact ⟨f, by simpa using hf_norm, hf_not⟩

/-- Non-inclusion $X^{-1}(\mathbb{T}^3) \not\subset PM^2(\mathbb{T}^3)$ in the scalar case:
there exists a zero-mean scalar periodic distribution $u$ with summable derivative-Wiener series
$\sum_{k \in \mathbb{Z}^3} |k|^{-1} |\hat{u}(k)| < \infty$ that does not belong to $PM^2$. -/
theorem exists_wienerDeriv_scalar_not_memPseudomeasure_two :
    ∃ u : PeriodicDist3 ℂ,
      Fourier.fourierCoeffDist u 0 = 0 ∧
      (Summable fun k : Fin 3 → ℤ ↦ ‖Fourier.intVec k‖⁻¹ * ‖Fourier.fourierCoeffDist u k‖) ∧
      ¬ Fourier.MemPseudomeasure 2 u :=
  Fourier.exists_wienerDeriv_not_memPseudomeasure_two

/-- Non-inclusion $PM^2_0(\mathbb{T}^3; \mathbb{C}^3) \not\subset
X^{-1}(\mathbb{T}^3; \mathbb{C}^3)$ for three-dimensional velocity fields: there exists
$F \in PM^2_0(\mathbb{T}^3; \mathbb{C}^3)$ with $\|F\|_{PM^2} = 1$ failing the derivative-Wiener
summability condition. -/
theorem exists_zeroMeanVecPM3_two_not_wienerDeriv :
    ∃ F : ZeroMeanVecPM3 2,
      ‖F‖ = 1 ∧
      ¬ Summable fun k : Fin 3 → ℤ ↦
        ‖Fourier.intVec k‖⁻¹ * ‖Fourier.fourierCoeffDist F.toDist k‖ := by
  obtain ⟨f, hf_norm, hf_not⟩ := Fourier.exists_zeroMeanPM_two_not_wienerDeriv
  let e₀ : Vec3C := EuclideanSpace.single 0 1
  let c : (Fin 3 → ℤ) → Vec3C := fun k ↦ Fourier.fourierCoeffDist f.toDist k • e₀
  have hc0 : c 0 = 0 := by simp [c, f.mean_zero]
  have hc_norm (k : Fin 3 → ℤ) : ‖c k‖ = ‖Fourier.fourierCoeffDist f.toDist k‖ := by
    simp [c, e₀, norm_smul]
  have hc_bdd : ∀ k : Fin 3 → ℤ, k ≠ 0 → ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖c k‖ ≤ 1 := fun k hk ↦ by
    rw [hc_norm]
    exact (Fourier.mul_norm_fourierCoeff_le_norm f hk).trans_eq hf_norm
  let F : ZeroMeanVecPM3 2 :=
    Fourier.ZeroMeanPM.ofBoundedCoeffs (by positivity) c hc0 hc_bdd
  have hF_coeff (k : Fin 3 → ℤ) :
      ‖Fourier.fourierCoeffDist F.toDist k‖ = ‖Fourier.fourierCoeffDist f.toDist k‖ := by
    simp [F, hc_norm]
  refine ⟨F, ?_, ?_⟩
  · refine le_antisymm
      (Fourier.ZeroMeanPM.norm_ofBoundedCoeffs_le (by positivity) zero_le_one c hc0 hc_bdd) ?_
    rw [← hf_norm]
    refine (Fourier.norm_zeroMeanPM_le_iff (norm_nonneg F)).2 fun k hk ↦ ?_
    rw [← hF_coeff k]
    exact Fourier.mul_norm_fourierCoeff_le_norm F hk
  · simpa only [hF_coeff] using hf_not

/-- Non-inclusion $X^{-1}(\mathbb{T}^3; \mathbb{C}^3) \not\subset PM^2(\mathbb{T}^3; \mathbb{C}^3)$
for three-dimensional velocity fields: there exists a zero-mean vector distribution
$U \in \mathcal{D}'(\mathbb{T}^3; \mathbb{C}^3)$ with summable derivative-Wiener series that does
not belong to $PM^2$. -/
theorem exists_wienerDeriv_vec_not_memPseudomeasure_two :
    ∃ U : PeriodicDist3 Vec3C,
      Fourier.fourierCoeffDist U 0 = 0 ∧
      (Summable fun k : Fin 3 → ℤ ↦ ‖Fourier.intVec k‖⁻¹ * ‖Fourier.fourierCoeffDist U k‖) ∧
      ¬ Fourier.MemPseudomeasure 2 U := by
  obtain ⟨u, hu0, hu_sum, hu_not_pm⟩ := Fourier.exists_wienerDeriv_not_memPseudomeasure_two
  let L : ℂ →L[ℂ] Vec3C :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ))
  let U : PeriodicDist3 Vec3C := u.mapCLM L
  have hU_norm (k : Fin 3 → ℤ) :
      ‖Fourier.fourierCoeffDist U k‖ = ‖Fourier.fourierCoeffDist u k‖ := by
    simp [U, L, norm_smul]
  refine ⟨U, by simp [U, L, hu0], by simpa only [hU_norm] using hu_sum, ?_⟩
  rw [Fourier.memPseudomeasure_def] at hu_not_pm ⊢
  simpa only [hU_norm] using hu_not_pm

end SpatialPseudomeasures

/-! ### 3. Lattice Norm Comparison, Discrete Convolution Decay, and Bilinear Fixed-Point Lemma -/

section PreliminariesLemmas

/-- Lower comparison $(\sqrt{3}/3) |k| \le |k|_\infty$ on $\mathbb{Z}^3$. -/
theorem sqrt_three_div_three_mul_norm_intVec_le (k : Fin 3 → ℤ) :
    (Real.sqrt 3 / 3) * ‖Fourier.intVec k‖ ≤ ‖k‖ := by
  have hle : ‖Fourier.intVec k‖ ≤ Real.sqrt 3 * ‖k‖ := by
    simpa using Fourier.norm_intVec_le_sqrt_card_mul_norm k
  calc
    (Real.sqrt 3 / 3) * ‖Fourier.intVec k‖
        ≤ (Real.sqrt 3 / 3) * (Real.sqrt 3 * ‖k‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((Real.sqrt 3 * Real.sqrt 3) / 3) * ‖k‖ := by ring
    _ = ‖k‖ := by rw [Real.mul_self_sqrt (by positivity)]; ring

/-- Upper comparison $|k|_\infty \le |k|$ on $\mathbb{Z}^3$. -/
theorem norm_le_norm_intVec (k : Fin 3 → ℤ) :
    ‖k‖ ≤ ‖Fourier.intVec k‖ :=
  Fourier.norm_pi_le_norm_intVec k

/-- Two-sided $\ell^2$/$\ell^\infty$ lattice norm comparison
$(\sqrt{3}/3) |k| \le |k|_\infty \le |k|$ for all $k \in \mathbb{Z}^3$. -/
theorem norm_intVec_linfty_bounds (k : Fin 3 → ℤ) :
    (Real.sqrt 3 / 3) * ‖Fourier.intVec k‖ ≤ ‖k‖ ∧ ‖k‖ ≤ ‖Fourier.intVec k‖ :=
  ⟨sqrt_three_div_three_mul_norm_intVec_le k, norm_le_norm_intVec k⟩

/-- Two-sided $\ell^2$/$\ell^\infty$ norm comparison
$(\sqrt{3}/3) |x| \le |x|_\infty \le |x|$ for all $x \in \mathbb{R}^3$. -/
theorem norm_realVec3_linfty_bounds (x : EuclideanSpace ℝ (Fin 3)) :
    (Real.sqrt 3 / 3) * ‖x‖ ≤ ‖x.ofLp‖ ∧ ‖x.ofLp‖ ≤ ‖x‖ := by
  refine ⟨?_, (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ PiLp.norm_apply_le x i⟩
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * ‖x.ofLp‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      ∑ i : Fin 3, (x.ofLp i) ^ 2
          ≤ ∑ _i : Fin 3, ‖x.ofLp‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 <| by
            rw [abs_of_nonneg (norm_nonneg x.ofLp), ← Real.norm_eq_abs]
            exact norm_le_pi_norm x.ofLp i
      _ = 3 * ‖x.ofLp‖ ^ 2 := by simp
  have hle : ‖x‖ ≤ Real.sqrt 3 * ‖x.ofLp‖ :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  calc
    (Real.sqrt 3 / 3) * ‖x‖
        ≤ (Real.sqrt 3 / 3) * (Real.sqrt 3 * ‖x.ofLp‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((Real.sqrt 3 * Real.sqrt 3) / 3) * ‖x.ofLp‖ := by ring
    _ = ‖x.ofLp‖ := by rw [Real.mul_self_sqrt (by positivity)]; ring

/-- Quantitative three-dimensional discrete lattice convolution decay with the explicit constant
`Fourier.latticeConvThreeConst`: for every $k \in \mathbb{Z}^3 \setminus \{0\}$, the punctured sum
$\sum_{j \in \mathbb{Z}^3_* \setminus \{k\}} |j|^{-2} |k - j|^{-2}$ is summable and bounded by
`Fourier.latticeConvThreeConst / ‖Fourier.intVec k‖`. -/
theorem key_lemma_explicit {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    Summable (fun j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k} ↦
      1 / (‖Fourier.intVec j.1‖ ^ 2 * ‖Fourier.intVec (k - j.1)‖ ^ 2)) ∧
      (∑' j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k},
        1 / (‖Fourier.intVec j.1‖ ^ 2 * ‖Fourier.intVec (k - j.1)‖ ^ 2)) ≤
        Fourier.latticeConvThreeConst / ‖Fourier.intVec k‖ :=
  ⟨Fourier.summable_inv_norm_intVec_sq_mul_sub_sq k,
    Fourier.tsum_inv_norm_intVec_sq_mul_sub_sq_le hk⟩

/-- Three-dimensional discrete lattice convolution decay: there exists $c > 0$ such that for all
$k \in \mathbb{Z}^3 \setminus \{0\}$, the series
$\sum_{j \in \mathbb{Z}^3_* \setminus \{k\}} |j|^{-2} |k - j|^{-2}$ is summable and bounded by
$c / |k|$. -/
theorem key_lemma :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Fin 3 → ℤ, k ≠ 0 →
      Summable (fun j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k} ↦
        1 / (‖Fourier.intVec j.1‖ ^ 2 * ‖Fourier.intVec (k - j.1)‖ ^ 2)) ∧
      (∑' j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k},
        1 / (‖Fourier.intVec j.1‖ ^ 2 * ‖Fourier.intVec (k - j.1)‖ ^ 2)) ≤
        c / ‖Fourier.intVec k‖ :=
  ⟨Fourier.latticeConvThreeConst, Fourier.latticeConvThreeConst_pos,
    fun _ hk ↦ key_lemma_explicit hk⟩

/-- Abstract quadratic fixed-point theorem on a real Banach space $X$: if $B : X \toL[\mathbb{R}]
X \toL[\mathbb{R}] X$ satisfies $\|B\| \le \eta$ with $\eta > 0$ and $4 \eta \|x_0\| < 1$, then
there exists a unique $x \in X$ solving $x = x_0 + B(x, x)$ with $\|x\| < \frac{1}{2\eta}$, and
moreover $\|x\| \le 2 \|x_0\|$. -/
theorem fixed_point_lemma {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X →L[ℝ] X) {η : ℝ} (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X)
    (hx₀ : 4 * η * ‖x₀‖ < 1) :
    (∃! x : X, x = x₀ + B x x ∧ ‖x‖ < 1 / (2 * η)) ∧
      ∀ x : X, x = x₀ + B x x → ‖x‖ < 1 / (2 * η) → ‖x‖ ≤ 2 * ‖x₀‖ := by
  refine ⟨B.existsUnique_bilinearFixedPoint hη hB x₀ hx₀, fun x hx hnorm ↦ ?_⟩
  rw [B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ hx hnorm]
  exact B.norm_bilinearFixedPoint_le hη hB x₀ hx₀

/-- Abstract quadratic fixed-point theorem on a complex Banach space $X$: if
$B : X \toL[\mathbb{C}] X \toL[\mathbb{C}] X$ satisfies $\|B\| \le \eta$ with $\eta > 0$ and
$4 \eta \|x_0\| < 1$, then there exists a unique $x \in X$ solving $x = x_0 + B(x, x)$ with
$\|x\| < \frac{1}{2\eta}$, and moreover $\|x\| \le 2 \|x_0\|$. -/
theorem fixed_point_lemma_complex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (B : X →L[ℂ] X →L[ℂ] X) {η : ℝ} (hη : 0 < η) (hB : ‖B‖ ≤ η)
    (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    (∃! x : X, x = x₀ + B x x ∧ ‖x‖ < 1 / (2 * η)) ∧
      ∀ x : X, x = x₀ + B x x → ‖x‖ < 1 / (2 * η) → ‖x‖ ≤ 2 * ‖x₀‖ := by
  refine ⟨B.existsUnique_bilinearFixedPoint hη hB x₀ hx₀, fun x hx hnorm ↦ ?_⟩
  rw [B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ hx hnorm]
  exact B.norm_bilinearFixedPoint_le hη hB x₀ hx₀

end PreliminariesLemmas

/-! ### 4. Space-Time Norms on $\mathcal{PM}^b$, $\mathcal{Z}^c$, and $X$ -/

section SpaceTimeNorms

/-- Norm formula on the space-time pseudomeasure space `SpaceTimePM3 b`:
$\|f\|_{\mathcal{PM}^b} = \sup_{k \in \mathbb{Z}^3_*} \sup_{t \ge 0} |k|^b |\hat{f}(t, k)|$. -/
theorem norm_spaceTimePM3_eq (b : ℝ) (f : SpaceTimePM3 b) :
    ‖f‖ = sSup {r : ℝ | ∃ k : Fin 3 → ℤ, k ≠ 0 ∧ ∃ t : NNReal,
      r = ‖Fourier.intVec k‖ ^ b * ‖Fourier.fourierCoeffDist (f t) k‖} := by
  rw [Fourier.SpaceTimePM.norm_def]
  congr 1
  ext r
  simp [exists_prop]

/-- Interchange of suprema on `SpaceTimePM3 b`:
$\|f\|_{\mathcal{PM}^b} = \sup_{t \ge 0} \|f(t)\|_{PM^b_0}$. -/
theorem norm_spaceTimePM3_eq_sSup_slice (b : ℝ) (f : SpaceTimePM3 b) :
    ‖f‖ = sSup (Set.range fun t : NNReal ↦ ‖f.slice t‖) :=
  Fourier.SpaceTimePM.norm_eq_sSup_norm_slice f

/-- Banach completeness of `SpaceTimePM3 b` for every $b \in \mathbb{R}$. -/
theorem completeSpace_spaceTimePM3 (b : ℝ) : CompleteSpace (SpaceTimePM3 b) :=
  inferInstance

/-- Norm formula on the time-integrated parabolic space `SpaceTimeZ3 c`:
$\|f\|_{\mathcal{Z}^c} =
\sup_{k \in \mathbb{Z}^3_*} \int_0^\infty |k|^c |\hat{f}(t, k)|\,\mathrm{d}t$. -/
theorem norm_spaceTimeZ3_eq (c : ℝ) (f : SpaceTimeZ3 c) :
    ‖f‖ = sSup {r : ℝ | ∃ k : Fin 3 → ℤ, k ≠ 0 ∧
      r = ∫ t in Set.Ioi (0 : ℝ),
        ‖Fourier.intVec k‖ ^ c * ‖Fourier.fourierCoeffDist (f (Real.toNNReal t)) k‖} := by
  rw [Fourier.SpaceTimeZ.norm_def]
  congr 1
  ext r
  simp [exists_prop]

/-- Combined two-norm formula on `SolutionSpaceX` ($X = \mathcal{PM}^2 \cap \mathcal{Z}^4$):
$\vertiii{f} = \|f\|_{\mathcal{PM}^2} + \|f\|_{\mathcal{Z}^4}$. -/
theorem norm_solutionSpaceX_eq (f : SolutionSpaceX) :
    ‖f‖ = ‖f.toSpaceTimePM‖ + ‖f.toSpaceTimeZ‖ :=
  Fourier.SpaceTimePMZ.norm_def f

/-- Banach completeness of the parabolic intersection space `SolutionSpaceX`. -/
theorem completeSpace_solutionSpaceX : CompleteSpace SolutionSpaceX :=
  inferInstance

/-- Projection from `SolutionSpaceX` to `SpaceTimePM3 2` is norm-contractive. -/
theorem norm_toSpaceTimePM_le_solutionSpaceX (f : SolutionSpaceX) :
    ‖f.toSpaceTimePM‖ ≤ ‖f‖ :=
  Fourier.norm_toSpaceTimePM_le f

/-- Projection from `SolutionSpaceX` to `SpaceTimeZ3 4` is norm-contractive. -/
theorem norm_toSpaceTimeZ_le_solutionSpaceX (f : SolutionSpaceX) :
    ‖f.toSpaceTimeZ‖ ≤ ‖f‖ :=
  Fourier.norm_toSpaceTimeZ_le f

/-- Bilinear cross-norm inequality on `SolutionSpaceX`:
$\|F\|_{\mathcal{Z}^4} \|G\|_{\mathcal{PM}^2} + \|F\|_{\mathcal{PM}^2} \|G\|_{\mathcal{Z}^4}
\le \vertiii{F} \vertiii{G}$. -/
theorem cross_norm_mul_le_solutionSpaceX (F G : SolutionSpaceX) :
    ‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖ ≤
      ‖F‖ * ‖G‖ := by
  rw [norm_solutionSpaceX_eq F, norm_solutionSpaceX_eq G]
  nlinarith [norm_nonneg F.toSpaceTimePM, norm_nonneg F.toSpaceTimeZ,
    norm_nonneg G.toSpaceTimePM, norm_nonneg G.toSpaceTimeZ]

end SpaceTimeNorms

end Papers.arxiv_2402_01038
