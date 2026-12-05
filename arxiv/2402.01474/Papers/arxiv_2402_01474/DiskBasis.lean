module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v1, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamRoots
public import PaperLib.Analysis.Spectral.MagneticDirichletForm
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Explicit Eigenfunctions and `L²` Hilbert Basis of the Magnetic Dirichlet Disk

This module formalizes Section 2.1 of Matthias Baur and Timo Weidl (`arXiv:2402.01474v1`) on the
explicit solution of the constant-field magnetic Dirichlet eigenvalue problem on the open disk
`D_R = B(0, R) ⊆ ℝ²` (`R > 0`, `B > 0`):

1. **Cartesian-smooth separated eigenfunctions and Kummer radial PDE**:
   harmonic angular polynomials `angHarmonic`, Cartesian-smooth unnormalized eigenfunctions
   `diskEigenfunRaw` expressed via `Real.kummerM` and `Real.kummerParamRoot` with zero origin
   singularity, Dirichlet boundary vanishing on `∂B(0, R)`, the classical pointwise magnetic
   eigenvalue equation for `MagneticDirichlet.magLaplaceSmooth`, and strict `L²` positivity.
2. **Magnetic Sobolev form-domain lifting and weak eigenvalue equation**:
   radial smooth-cutoff approximation lifting `diskEigenfunRaw` into
   `MagneticDirichlet.FormDomain ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ B` (`diskEigenfunForm`),
   together with the weak variational eigenvalue identity against every test vector in
   `MagneticDirichlet.FormDomain`.
3. **Orthonormality, Sturm–Liouville completeness, and `L²(B(0, R); ℂ)` Hilbert basis**:
   normalized form-domain eigenvectors `diskEigenvecForm`, mutual orthogonality via polar
   integration and `Real.kummerM_green_identity`, weighted Kummer Sturm–Liouville completeness via
   compact self-adjoint Hilbert–Schmidt Green's operators, angular `AddCircle` Fourier completeness,
   and the `HilbertBasis` `diskHilbertBasis`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01474.DiskMode`, `Papers.arxiv_2402_01474.angHarmonic`,
  `Papers.arxiv_2402_01474.contDiff_angHarmonic`, `Papers.arxiv_2402_01474.angHarmonic_polar`,
  `Papers.arxiv_2402_01474.partialDeriv_sq_add_angHarmonic`,
  `Papers.arxiv_2402_01474.euler_angHarmonic`,
  `Papers.arxiv_2402_01474.angularMomentum_angHarmonic`.
* `Papers.arxiv_2402_01474.diskEigenfunRaw`,
  `Papers.arxiv_2402_01474.contDiff_diskEigenfunRaw`,
  `Papers.arxiv_2402_01474.diskEigenfunRaw_eq_zero_of_norm_eq`,
  `Papers.arxiv_2402_01474.magLaplaceSmooth_diskEigenfunRaw`,
  `Papers.arxiv_2402_01474.setIntegral_norm_sq_diskEigenfunRaw_pos`.
* `Papers.arxiv_2402_01474.diskEigenfunForm`,
  `Papers.arxiv_2402_01474.energyForm_diskEigenfunForm`,
  `Papers.arxiv_2402_01474.diskEigenvecForm`,
  `Papers.arxiv_2402_01474.orthonormal_diskEigenvecForm`,
  `Papers.arxiv_2402_01474.orthogonal_span_diskEigenvecForm_eq_bot`,
  `Papers.arxiv_2402_01474.diskHilbertBasis`.

## Source correspondence

* `arXiv:2402.01474v1` (`2024-02-02`), Section 2.1 (`sn-article.tex`, L212–275):
  - `\label{eq:magnetic_disk_radial_diffeq}`: `magLaplaceSmooth_diskEigenfunRaw`,
    `energyForm_diskEigenfunForm`.
  - `\label{eq:magnetic_disk_radial_diffeq_bndcond}`: `diskEigenfunRaw_eq_zero_of_norm_eq`,
    `diskEigenfunForm`.
  - `\label{eq:magnetic_disk_eigval_transcendental}`, `\label{eq:eigenvalue_lambda_a_m_relation}`:
    `diskEigenfunRaw`, `magLaplaceSmooth_diskEigenfunRaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

namespace Papers.arxiv_2402_01474

/-! ### Section 1: Harmonic Angular Polynomials and Smooth Kummer Disk Eigenfunctions -/

/-- Quantum-number index pair `(m, l) ∈ ℕ_{≥ 1} × ℤ` for magnetic Dirichlet disk eigenmodes. -/
abbrev DiskMode : Type := {m : ℕ // 1 ≤ m} × ℤ

private abbrev openBallDisk (R : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩

private lemma natAbs_cast_real (l : ℤ) : (l.natAbs : ℝ) = |(l : ℝ)| := by
  rw [← Int.cast_natCast (R := ℝ) l.natAbs]
  rcases le_or_gt 0 l with hl | hl
  · rw [Int.natAbs_of_nonneg hl, abs_of_nonneg (Int.cast_nonneg hl)]
  · rw [Int.ofNat_natAbs_of_nonpos hl.le, Int.cast_neg, abs_of_neg (Int.cast_lt_zero.mpr hl)]

/-- Homogeneous harmonic angular polynomial `(x₀ ± i x₁)^{|l|}` on `ℝ²`, equal in polar coordinates
to `r^{|l|} e^{i l θ}` with `C^∞` regularity across the origin. -/
def angHarmonic (l : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if 0 ≤ l then ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ l.natAbs
  else ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ l.natAbs

/-- Definitional unfolding of `angHarmonic`. -/
theorem angHarmonic_def (l : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    angHarmonic l x =
      if 0 ≤ l then ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ l.natAbs
      else ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ l.natAbs := by
  unfold angHarmonic; rfl

@[simp, grind =]
theorem angHarmonic_of_nonneg {l : ℤ} (hl : 0 ≤ l) (x : EuclideanSpace ℝ (Fin 2)) :
    angHarmonic l x = ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ l.natAbs := by
  rw [angHarmonic_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]

@[simp, grind =]
theorem angHarmonic_of_neg {l : ℤ} (hl : l < 0) (x : EuclideanSpace ℝ (Fin 2)) :
    angHarmonic l x = ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ l.natAbs := by
  rw [angHarmonic_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hl)]

private lemma contDiff_coord_complex (j : Fin 2) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x j : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- Smoothness of `angHarmonic l` on all of `ℝ²`. -/
theorem contDiff_angHarmonic (l : ℤ) : ContDiff ℝ ∞ (angHarmonic l) := by
  by_cases hl : 0 ≤ l
  · have heq : angHarmonic l = fun x ↦ ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ l.natAbs :=
      funext (angHarmonic_of_nonneg hl)
    rw [heq]
    exact ((contDiff_coord_complex 0).add (contDiff_const.mul (contDiff_coord_complex 1))).pow _
  · have heq : angHarmonic l = fun x ↦ ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ l.natAbs :=
      funext (angHarmonic_of_neg (not_le.mp hl))
    rw [heq]
    exact ((contDiff_coord_complex 0).sub (contDiff_const.mul (contDiff_coord_complex 1))).pow _

/-- Polar-coordinate representation `angHarmonic l (r cos θ, r sin θ) = r^{|l|} e^{i l θ}`. -/
theorem angHarmonic_polar (l : ℤ) (r θ : ℝ) :
    angHarmonic l (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      (r : ℂ) ^ l.natAbs * Complex.exp (Complex.I * (l : ℂ) * θ) := by
  set p := WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
  have hp0 : p 0 = r * Real.cos θ := rfl
  have hp1 : p 1 = r * Real.sin θ := rfl
  by_cases hl : 0 ≤ l
  · rw [angHarmonic_of_nonneg hl, hp0, hp1]
    have hexp : ((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; push_cast; ring
    rw [hexp, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    have hcast : (l : ℂ) = (l.natAbs : ℂ) := by
      have hZ : l = (l.natAbs : ℤ) := (Int.natAbs_of_nonneg hl).symm
      conv_lhs => rw [hZ]
      exact Int.cast_natCast _
    rw [hcast]; ring
  · have hlt : l < 0 := not_le.mp hl
    rw [angHarmonic_of_neg hlt, hp0, hp1]
    have hexp : ((r * Real.cos θ : ℝ) : ℂ) - Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
        (r : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    rw [hexp, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    have hcast : (l : ℂ) = -(l.natAbs : ℂ) := by
      have hZ : l = -(l.natAbs : ℤ) := by linarith [Int.ofNat_natAbs_of_nonpos hlt.le]
      conv_lhs => rw [hZ]
      simp
    rw [hcast]; ring

private lemma hasFDerivAt_coord_complex (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma partialDeriv_linear_pow (c : ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    MagneticDirichlet.partialDeriv 0
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n) x =
      (n : ℂ) * ((x 0 : ℂ) + c * (x 1 : ℂ)) ^ (n - 1) ∧
    MagneticDirichlet.partialDeriv 1
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n) x =
      c * ((n : ℂ) * ((x 0 : ℂ) + c * (x 1 : ℂ)) ^ (n - 1)) := by
  have hd_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 : ℂ) + c * (y 1 : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        c • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))
      x :=
    (hasFDerivAt_coord_complex 0 x).add ((hasFDerivAt_coord_complex 1 x).const_mul c)
  have hcomp := hd_lin.pow n
  constructor
  · rw [MagneticDirichlet.partialDeriv_def, hcomp.fderiv]
    simp
  · rw [MagneticDirichlet.partialDeriv_def, hcomp.fderiv]
    simp
    ring

/-- Harmonicity `Δ (angHarmonic l) = 0` on all of `ℝ²`. -/
theorem partialDeriv_sq_add_angHarmonic (l : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    MagneticDirichlet.partialDeriv 0 (MagneticDirichlet.partialDeriv 0 (angHarmonic l)) x +
      MagneticDirichlet.partialDeriv 1
        (MagneticDirichlet.partialDeriv 1 (angHarmonic l)) x = 0 := by
  suffices hgen : ∀ (c : ℂ) (hc : c ^ 2 = -1) (n : ℕ),
      MagneticDirichlet.partialDeriv 0
          (MagneticDirichlet.partialDeriv 0 (fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n)) x +
        MagneticDirichlet.partialDeriv 1
          (MagneticDirichlet.partialDeriv 1 (fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n)) x = 0 by
    by_cases hl : 0 ≤ l
    · have heq : angHarmonic l = fun y ↦ ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ l.natAbs :=
        funext (angHarmonic_of_nonneg hl)
      rw [heq]
      exact hgen Complex.I Complex.I_sq l.natAbs
    · have heq : angHarmonic l = fun y ↦ ((y 0 : ℂ) + (-Complex.I) * (y 1 : ℂ)) ^ l.natAbs := by
        ext y; simp [angHarmonic_of_neg (not_le.mp hl), sub_eq_add_neg, neg_mul]
      rw [heq]
      exact hgen (-Complex.I) (by simp [Complex.I_sq]) l.natAbs
  intro c hc n
  have hd0 : MagneticDirichlet.partialDeriv 0 (fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n) =
      fun y ↦ (n : ℂ) * ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1) :=
    funext fun y ↦ (partialDeriv_linear_pow c n y).1
  have hd1 : MagneticDirichlet.partialDeriv 1 (fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n) =
      fun y ↦ (c * (n : ℂ)) * ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1) :=
    funext fun y ↦ by rw [(partialDeriv_linear_pow c n y).2]; ring
  rw [hd0, hd1]
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1)) x :=
    (((contDiff_coord_complex 0).add (contDiff_const.mul (contDiff_coord_complex 1))).pow
      (n - 1)).differentiable (by simp) x
  have h00 : MagneticDirichlet.partialDeriv 0
      (fun y ↦ (n : ℂ) * ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1)) x =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * ((x 0 : ℂ) + c * (x 1 : ℂ)) ^ (n - 1 - 1) := by
    rw [MagneticDirichlet.partialDeriv_def,
      show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (n : ℂ) * ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1)) =
        (n : ℂ) • fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1) from rfl,
      fderiv_const_smul hdiff, smul_apply, ← MagneticDirichlet.partialDeriv_def,
      (partialDeriv_linear_pow c (n - 1) x).1, smul_eq_mul, mul_assoc]
  have h11 : MagneticDirichlet.partialDeriv 1
      (fun y ↦ (c * (n : ℂ)) * ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1)) x =
      c ^ 2 * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * ((x 0 : ℂ) + c * (x 1 : ℂ)) ^ (n - 1 - 1)) := by
    rw [MagneticDirichlet.partialDeriv_def,
      show (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (c * (n : ℂ)) * ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1)) =
        (c * (n : ℂ)) • fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ (n - 1) from rfl,
      fderiv_const_smul hdiff, smul_apply, ← MagneticDirichlet.partialDeriv_def,
      (partialDeriv_linear_pow c (n - 1) x).2, smul_eq_mul]
    ring
  rw [h00, h11, hc]
  ring

/-- Euler homogeneity identity `(x · ∇) (angHarmonic l) = |l| angHarmonic l` on `ℝ²`. -/
theorem euler_angHarmonic (l : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 : ℂ) * MagneticDirichlet.partialDeriv 0 (angHarmonic l) x +
      (x 1 : ℂ) * MagneticDirichlet.partialDeriv 1 (angHarmonic l) x =
      (l.natAbs : ℂ) * angHarmonic l x := by
  suffices hgen : ∀ (c : ℂ) (n : ℕ),
      (x 0 : ℂ) * MagneticDirichlet.partialDeriv 0
          (fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n) x +
        (x 1 : ℂ) * MagneticDirichlet.partialDeriv 1
          (fun y ↦ ((y 0 : ℂ) + c * (y 1 : ℂ)) ^ n) x =
        (n : ℂ) * ((x 0 : ℂ) + c * (x 1 : ℂ)) ^ n by
    by_cases hl : 0 ≤ l
    · have heq : angHarmonic l = fun y ↦ ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ l.natAbs :=
        funext (angHarmonic_of_nonneg hl)
      rw [heq]; exact hgen Complex.I l.natAbs
    · have heq : angHarmonic l = fun y ↦ ((y 0 : ℂ) + (-Complex.I) * (y 1 : ℂ)) ^ l.natAbs := by
        ext y; simp [angHarmonic_of_neg (not_le.mp hl), sub_eq_add_neg, neg_mul]
      rw [heq]; exact hgen (-Complex.I) l.natAbs
  intro c n
  rw [(partialDeriv_linear_pow c n x).1, (partialDeriv_linear_pow c n x).2]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Angular-momentum eigenfunction identity
`(x₀ ∂₁ - x₁ ∂₀) (angHarmonic l) = i l angHarmonic l`. -/
theorem angularMomentum_angHarmonic (l : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 : ℂ) * MagneticDirichlet.partialDeriv 1 (angHarmonic l) x -
      (x 1 : ℂ) * MagneticDirichlet.partialDeriv 0 (angHarmonic l) x =
      Complex.I * (l : ℂ) * angHarmonic l x := by
  by_cases hl : 0 ≤ l
  · have heq : angHarmonic l = fun y ↦ ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ l.natAbs :=
      funext (angHarmonic_of_nonneg hl)
    have hcast : (l : ℂ) = (l.natAbs : ℂ) := by
      have hZ : l = (l.natAbs : ℤ) := (Int.natAbs_of_nonneg hl).symm
      conv_lhs => rw [hZ]
      exact Int.cast_natCast _
    rw [heq, hcast, (partialDeriv_linear_pow Complex.I l.natAbs x).1,
      (partialDeriv_linear_pow Complex.I l.natAbs x).2]
    set n := l.natAbs
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(x 1 : ℂ) * ((k : ℕ) + 1 : ℂ) *
        ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ k * hI
  · have hlt : l < 0 := not_le.mp hl
    have heq : angHarmonic l = fun y ↦ ((y 0 : ℂ) + (-Complex.I) * (y 1 : ℂ)) ^ l.natAbs := by
      ext y; simp [angHarmonic_of_neg hlt, sub_eq_add_neg, neg_mul]
    have hcast : (l : ℂ) = -(l.natAbs : ℂ) := by
      have hZ : l = -(l.natAbs : ℤ) := by linarith [Int.ofNat_natAbs_of_nonpos hlt.le]
      conv_lhs => rw [hZ]
      simp
    rw [heq, hcast, (partialDeriv_linear_pow (-Complex.I) l.natAbs x).1,
      (partialDeriv_linear_pow (-Complex.I) l.natAbs x).2]
    set n := l.natAbs
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(x 1 : ℂ) * ((k : ℕ) + 1 : ℂ) *
        ((x 0 : ℂ) + -Complex.I * (x 1 : ℂ)) ^ k * hI

/-- Unnormalized Cartesian-smooth magnetic Dirichlet eigenfunction on the disk `B(0, R)` with
quantum numbers `idx = (m, l) : DiskMode`:
`ψ_{m, l}(x) = angHarmonic l x * exp(-B ‖x‖² / 4) * M(a_m(|l| + 1, B R² / 2), |l| + 1, B ‖x‖² / 2)`.
-/
def diskEigenfunRaw (R B : ℝ) (idx : DiskMode) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let m := idx.1.1
  let l := idx.2
  let b := (l.natAbs : ℝ) + 1
  let a := Real.kummerParamRoot b m (B * R ^ 2 / 2)
  angHarmonic l x *
    ((Real.exp (-B * ‖x‖ ^ 2 / 4) * Real.kummerM a b (B * ‖x‖ ^ 2 / 2) : ℝ) : ℂ)

/-- Definitional unfolding of `diskEigenfunRaw`. -/
theorem diskEigenfunRaw_def (R B : ℝ) (idx : DiskMode) :
    diskEigenfunRaw R B idx = fun x ↦
      angHarmonic idx.2 x *
        ((Real.exp (-B * ‖x‖ ^ 2 / 4) *
          Real.kummerM (Real.kummerParamRoot ((idx.2.natAbs : ℝ) + 1) idx.1.1 (B * R ^ 2 / 2))
            ((idx.2.natAbs : ℝ) + 1) (B * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) := by
  unfold diskEigenfunRaw; rfl

@[simp, grind =]
theorem diskEigenfunRaw_apply (R B : ℝ) (idx : DiskMode) (x : EuclideanSpace ℝ (Fin 2)) :
    diskEigenfunRaw R B idx x =
      angHarmonic idx.2 x *
        ((Real.exp (-B * ‖x‖ ^ 2 / 4) *
          Real.kummerM (Real.kummerParamRoot ((idx.2.natAbs : ℝ) + 1) idx.1.1 (B * R ^ 2 / 2))
            ((idx.2.natAbs : ℝ) + 1) (B * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) := by
  unfold diskEigenfunRaw; rfl

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_sq_fin2 :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 :=
    funext norm_sq_eq_coords
  rw [heq]
  exact (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).add
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2)

/-- `diskEigenfunRaw R B idx` is `C^∞`-smooth on all of `ℝ²` (including across the origin). -/
theorem contDiff_diskEigenfunRaw (R B : ℝ) (idx : DiskMode) :
    ContDiff ℝ ∞ (diskEigenfunRaw R B idx) := by
  rw [diskEigenfunRaw_def]
  set b : ℝ := (idx.2.natAbs : ℝ) + 1
  set a : ℝ := Real.kummerParamRoot b idx.1.1 (B * R ^ 2 / 2)
  have hb : 0 < b := by positivity
  have hrad_real : ContDiff ℝ (∞ : ℕ∞ω) (fun u : ℝ ↦
      Real.exp (-B * u / 4) * Real.kummerM a b (B * u / 2)) :=
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const 4)).mul
      ((Real.contDiff_kummerM_uncurry hb).comp
        (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).div_const 2)))
  exact (contDiff_angHarmonic idx.2).mul
    (Complex.ofRealCLM.contDiff.comp (hrad_real.comp contDiff_norm_sq_fin2))

/-- Dirichlet boundary vanishing on `∂B(0, R)`: for `0 < R`, `0 < B`, and `‖x‖ = R`,
`diskEigenfunRaw R B idx x = 0`. -/
theorem diskEigenfunRaw_eq_zero_of_norm_eq {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx : DiskMode) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = R) :
    diskEigenfunRaw R B idx x = 0 := by
  rw [diskEigenfunRaw_apply, hx,
    Real.kummerM_kummerParamRoot idx.1.2 (by positivity) (by positivity)]
  simp

private lemma partialDeriv_radial_comp {g : ℝ → ℝ} (hg : ContDiff ℝ (∞ : ℕ∞ω) g) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MagneticDirichlet.partialDeriv j (fun y : EuclideanSpace ℝ (Fin 2) ↦ (g (‖y‖ ^ 2) : ℂ)) x =
      ((2 * x j * deriv g (‖x‖ ^ 2) : ℝ) : ℂ) := by
  have hns : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ y 0 ^ 2 + y 1 ^ 2 :=
      funext norm_sq_eq_coords
    rw [heq]
    have h0 := ((hasStrictDerivAt_pow 2 (x 0)).hasDerivAt.hasFDerivAt.comp x
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
    have h1 := ((hasStrictDerivAt_pow 2 (x 1)).hasDerivAt.hasFDerivAt.comp x
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
    refine (h0.add h1).congr_fderiv ?_
    ext v; simp [pow_one]; ring
  have hg_d : HasDerivAt g (deriv g (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    (hg.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (g (‖y‖ ^ 2) : ℂ))
      (Complex.ofRealCLM.comp ((deriv g (‖x‖ ^ 2)) •
        ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hg_d.comp_hasFDerivAt x hns)
  rw [MagneticDirichlet.partialDeriv_def, hcomp.fderiv]
  fin_cases j
  · simp
    ring
  · simp
    ring

private lemma partialDeriv_mul_smooth {P G : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hP : ContDiff ℝ (∞ : ℕ∞ω) P) (hG : ContDiff ℝ (∞ : ℕ∞ω) G) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MagneticDirichlet.partialDeriv j (fun y ↦ P y * G y) x =
      MagneticDirichlet.partialDeriv j P x * G x + P x * MagneticDirichlet.partialDeriv j G x := by
  have hd := ((hP.differentiable (by simp) x).hasFDerivAt).mul
    ((hG.differentiable (by simp) x).hasFDerivAt)
  rw [MagneticDirichlet.partialDeriv_def, show (fun y ↦ P y * G y) = P * G from rfl, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← MagneticDirichlet.partialDeriv_def]
  ring

private lemma kummer_exp_ode_identity (B a b u : ℝ) (hb : 0 < b) :
    let g : ℝ → ℝ := fun t ↦ Real.exp (-B * t / 4) * Real.kummerM a b (B * t / 2)
    4 * (u * deriv (deriv g) u + b * deriv g u) =
      (2 * B * a - B * b + B ^ 2 / 4 * u) * g u := by
  intro g
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let h : ℝ → ℝ := fun z ↦ Real.exp (-z / 2) * Real.kummerM a b z
  have hh_cd : ContDiff ℝ (∞ : ℕ∞ω) h :=
    (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2)).mul (Real.contDiff_kummerM a hb_ne)
  have hh1 : ∀ z : ℝ, HasDerivAt h
      (Real.exp (-z / 2) * (deriv (Real.kummerM a b) z - 1 / 2 * Real.kummerM a b z)) z := by
    intro z
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-1 / 2 * Real.exp (-z / 2)) z := by
      simpa [neg_div, div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_id z).neg.div_const 2).exp
    have hm : HasDerivAt (Real.kummerM a b) (deriv (Real.kummerM a b) z) z :=
      (Real.hasDerivAt_kummerM a hb_ne z).differentiableAt.hasDerivAt
    exact (he.mul hm).congr_deriv (by ring)
  have hh1_eq : deriv h = fun z ↦
      Real.exp (-z / 2) * (deriv (Real.kummerM a b) z - 1 / 2 * Real.kummerM a b z) :=
    funext fun z ↦ (hh1 z).deriv
  have hh2 : ∀ z : ℝ, deriv (deriv h) z =
      Real.exp (-z / 2) * (deriv (deriv (Real.kummerM a b)) z - deriv (Real.kummerM a b) z +
        1 / 4 * Real.kummerM a b z) := by
    intro z
    rw [hh1_eq]
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-1 / 2 * Real.exp (-z / 2)) z := by
      simpa [neg_div, div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_id z).neg.div_const 2).exp
    have hm2 : HasDerivAt (fun t ↦ deriv (Real.kummerM a b) t - 1 / 2 * Real.kummerM a b t)
        (deriv (deriv (Real.kummerM a b)) z - 1 / 2 * deriv (Real.kummerM a b) z) z :=
      ((((Real.contDiff_kummerM a hb_ne).deriv' (n := (∞ : ℕ∞ω))).differentiable
          (by simp) z).hasDerivAt).sub
        (((Real.hasDerivAt_kummerM a hb_ne z).differentiableAt.hasDerivAt).const_mul (1 / 2))
    have hprod : HasDerivAt
        (fun t ↦ Real.exp (-t / 2) * (deriv (Real.kummerM a b) t - 1 / 2 * Real.kummerM a b t))
        (Real.exp (-z / 2) * (deriv (deriv (Real.kummerM a b)) z - deriv (Real.kummerM a b) z +
          1 / 4 * Real.kummerM a b z)) z :=
      (he.mul hm2).congr_deriv (by ring)
    exact hprod.deriv
  have hg_eq : g = fun t ↦ h (B * t / 2) := by
    ext t; dsimp [g, h]
    rw [show -(B * t / 2) / 2 = -B * t / 4 by ring]
  have hg1 : ∀ t : ℝ, HasDerivAt g (B / 2 * deriv h (B * t / 2)) t := fun t ↦ by
    rw [hg_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ B * s / 2) (B / 2) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul B).div_const 2
    have hd_h : HasDerivAt h (deriv h (B * t / 2)) (B * t / 2) :=
      (hh_cd.differentiable (by simp) (B * t / 2)).hasDerivAt
    exact (hd_h.scomp t hlin).congr_deriv (smul_eq_mul _ _)
  have hg1_eq : deriv g = fun t ↦ B / 2 * deriv h (B * t / 2) := funext fun t ↦ (hg1 t).deriv
  have hg2 : deriv (deriv g) u = (B / 2) ^ 2 * deriv (deriv h) (B * u / 2) := by
    rw [hg1_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ B * s / 2) (B / 2) u := by
      simpa [mul_div_assoc] using ((hasDerivAt_id u).const_mul B).div_const 2
    have hd_h' : HasDerivAt (deriv h) (deriv (deriv h) (B * u / 2)) (B * u / 2) :=
      (((hh_cd.deriv' (n := (∞ : ℕ∞ω))).differentiable (by simp)) (B * u / 2)).hasDerivAt
    have hd_comp : HasDerivAt (fun t ↦ B / 2 * deriv h (B * t / 2))
        ((B / 2) ^ 2 * deriv (deriv h) (B * u / 2)) u :=
      ((hd_h'.scomp u hlin).const_mul (B / 2)).congr_deriv (by simp [smul_eq_mul]; ring)
    exact hd_comp.deriv
  set z : ℝ := B * u / 2
  have hode := Real.kummerM_ode a hb_ne z
  have hg_val : g u = Real.exp (-z / 2) * Real.kummerM a b z := by rw [hg_eq]
  rw [hg2, hg1_eq, hh2 z, hh1_eq, hg_val]
  dsimp only
  linear_combination 2 * B * Real.exp (-z / 2) * hode

/-- Pointwise classical magnetic eigenvalue equation (`\label{eq:magnetic_disk_radial_diffeq}` and
`\label{eq:eigenvalue_lambda_a_m_relation}`) on all of `ℝ²`:
`(-i ∇ + A_B)² ψ_{m, l} = ((l + |l| + 1 - 2 a_m(|l| + 1, B R² / 2)) B) ψ_{m, l}`. -/
theorem magLaplaceSmooth_diskEigenfunRaw (R B : ℝ) (idx : DiskMode)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MagneticDirichlet.magLaplaceSmooth B (diskEigenfunRaw R B idx) x =
      (((idx.2 : ℝ) + |(idx.2 : ℝ)| + 1 -
          2 * Real.kummerParamRoot (|(idx.2 : ℝ)| + 1) idx.1.1 (B * R ^ 2 / 2)) * B : ℂ) *
        diskEigenfunRaw R B idx x := by
  set m := idx.1.1
  set l := idx.2
  have hcast_abs : (l.natAbs : ℝ) = |(l : ℝ)| := natAbs_cast_real l
  set b : ℝ := (l.natAbs : ℝ) + 1
  have hb : 0 < b := by positivity
  set a : ℝ := Real.kummerParamRoot b m (B * R ^ 2 / 2)
  let P : EuclideanSpace ℝ (Fin 2) → ℂ := angHarmonic l
  let g : ℝ → ℝ := fun t ↦ Real.exp (-B * t / 4) * Real.kummerM a b (B * t / 2)
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ (g (‖y‖ ^ 2) : ℂ)
  have hP_cd : ContDiff ℝ (∞ : ℕ∞ω) P := contDiff_angHarmonic l
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g :=
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const 4)).mul
      ((Real.contDiff_kummerM_uncurry hb).comp
        (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).div_const 2)))
  have hG_cd : ContDiff ℝ (∞ : ℕ∞ω) G :=
    Complex.ofRealCLM.contDiff.comp (hg_cd.comp contDiff_norm_sq_fin2)
  have hψ_eq : diskEigenfunRaw R B idx = fun y ↦ P y * G y := by
    ext y; simp [diskEigenfunRaw_apply, P, G, g, a, b, m, l]
  have hdG : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      MagneticDirichlet.partialDeriv j G y = ((2 * y j * deriv g (‖y‖ ^ 2) : ℝ) : ℂ) :=
    fun j y ↦ partialDeriv_radial_comp hg_cd j y
  have hd2G : ∀ j : Fin 2,
      MagneticDirichlet.partialDeriv j (MagneticDirichlet.partialDeriv j G) x =
        ((2 * deriv g (‖x‖ ^ 2) + 4 * x j ^ 2 * deriv (deriv g) (‖x‖ ^ 2) : ℝ) : ℂ) := by
    intro j
    rw [funext (hdG j)]
    have h1 : ContDiff ℝ (∞ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((2 * y j : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
    have h2 : ContDiff ℝ (∞ : ℕ∞ω)
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((deriv g (‖y‖ ^ 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hg_cd.deriv' (n := (∞ : ℕ∞ω))).comp contDiff_norm_sq_fin2)
    have hrew : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((2 * y j * deriv g (‖y‖ ^ 2) : ℝ) : ℂ)) =
        fun y ↦ ((2 * y j : ℝ) : ℂ) * ((deriv g (‖y‖ ^ 2) : ℝ) : ℂ) := by
      ext y; push_cast; rfl
    rw [hrew, partialDeriv_mul_smooth h1 h2 j x,
      partialDeriv_radial_comp (hg_cd.deriv' (n := (∞ : ℕ∞ω))) j x]
    have hd_coord : MagneticDirichlet.partialDeriv j
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((2 * y j : ℝ) : ℂ)) x = 2 := by
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((2 * y j : ℝ) : ℂ))
          (Complex.ofRealCLM.comp ((2 : ℝ) •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x
          (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).const_mul
            (2 : ℝ))
      rw [MagneticDirichlet.partialDeriv_def, hd.fderiv]
      fin_cases j
      · simp
      · simp
    rw [hd_coord]
    push_cast
    ring
  have hd2ψ : ∀ j : Fin 2,
      MagneticDirichlet.partialDeriv j
        (MagneticDirichlet.partialDeriv j (fun y ↦ P y * G y)) x =
        MagneticDirichlet.partialDeriv j (MagneticDirichlet.partialDeriv j P) x * G x +
          2 * MagneticDirichlet.partialDeriv j P x * MagneticDirichlet.partialDeriv j G x +
          P x * MagneticDirichlet.partialDeriv j (MagneticDirichlet.partialDeriv j G) x := by
    intro j
    have hp1 : ContDiff ℝ (∞ : ℕ∞ω) (MagneticDirichlet.partialDeriv j P) := by
      rw [show MagneticDirichlet.partialDeriv j P =
          fun y ↦ fderiv ℝ P y (EuclideanSpace.single j 1) from
        funext (MagneticDirichlet.partialDeriv_def j P)]
      exact (hP_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hg1 : ContDiff ℝ (∞ : ℕ∞ω) (MagneticDirichlet.partialDeriv j G) := by
      rw [show MagneticDirichlet.partialDeriv j G =
          fun y ↦ fderiv ℝ G y (EuclideanSpace.single j 1) from
        funext (MagneticDirichlet.partialDeriv_def j G)]
      exact (hG_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    rw [funext (partialDeriv_mul_smooth hP_cd hG_cd j)]
    have hsum : MagneticDirichlet.partialDeriv j
        (fun y ↦ MagneticDirichlet.partialDeriv j P y * G y +
          P y * MagneticDirichlet.partialDeriv j G y) x =
        MagneticDirichlet.partialDeriv j (fun y ↦ MagneticDirichlet.partialDeriv j P y * G y) x +
          MagneticDirichlet.partialDeriv j
            (fun y ↦ P y * MagneticDirichlet.partialDeriv j G y) x := by
      rw [MagneticDirichlet.partialDeriv_def,
        show (fun y ↦ MagneticDirichlet.partialDeriv j P y * G y +
            P y * MagneticDirichlet.partialDeriv j G y) =
          (fun y ↦ MagneticDirichlet.partialDeriv j P y * G y) +
            (fun y ↦ P y * MagneticDirichlet.partialDeriv j G y) from rfl,
        fderiv_add ((hp1.mul hG_cd).differentiable (by simp) x)
          ((hP_cd.mul hg1).differentiable (by simp) x),
        add_apply, ← MagneticDirichlet.partialDeriv_def, ← MagneticDirichlet.partialDeriv_def]
    rw [hsum, partialDeriv_mul_smooth hp1 hG_cd j x, partialDeriv_mul_smooth hP_cd hg1 j x]
    ring
  have hvp_sq : (((|B| / 2 * ‖x‖) ^ 2 : ℝ) : ℂ) = (B : ℂ) ^ 2 / 4 * (‖x‖ : ℂ) ^ 2 := by
    rw [mul_pow, div_pow, sq_abs]; push_cast; ring
  rw [hψ_eq, MagneticDirichlet.magLaplaceSmooth_eq_expanded B
      ((hP_cd.mul hG_cd).of_le (by simp)),
    Fin.sum_univ_two, Fin.sum_univ_two, hd2ψ 0, hd2ψ 1,
    partialDeriv_mul_smooth hP_cd hG_cd 0 x, partialDeriv_mul_smooth hP_cd hG_cd 1 x,
    hdG 0 x, hdG 1 x, hd2G 0, hd2G 1, MagneticDirichlet.vecPotential_apply_zero,
    MagneticDirichlet.vecPotential_apply_one, MagneticDirichlet.norm_vecPotential, hvp_sq]
  have hharm := partialDeriv_sq_add_angHarmonic l x
  have heuler := euler_angHarmonic l x
  have hang := angularMomentum_angHarmonic l x
  have hode := kummer_exp_ode_identity B a b (‖x‖ ^ 2) hb
  have hodeC : (((4 * (‖x‖ ^ 2 * deriv (deriv g) (‖x‖ ^ 2) + b * deriv g (‖x‖ ^ 2)) : ℝ)) : ℂ) =
      (((2 * B * a - B * b + B ^ 2 / 4 * ‖x‖ ^ 2) * g (‖x‖ ^ 2) : ℝ) : ℂ) :=
    congrArg Complex.ofReal hode
  have hns : ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) = (‖x‖ : ℂ) ^ 2 := by
    have h := congrArg Complex.ofReal (norm_sq_eq_coords x)
    push_cast at h
    exact h.symm
  have hb_eq : |(l : ℝ)| + 1 = b := by dsimp [b]; rw [hcast_abs]
  have hlam_eq : (((l : ℝ) + |(l : ℝ)| + 1 -
      2 * Real.kummerParamRoot (|(l : ℝ)| + 1) m (B * R ^ 2 / 2)) * B : ℂ) =
      ((l : ℂ) + (b : ℂ) - 2 * (a : ℂ)) * (B : ℂ) := by
    have h1 : ((|(l : ℝ)| : ℝ) : ℂ) + 1 = (b : ℂ) := by
      rw [← hb_eq]; push_cast; rfl
    have ha_eq : Real.kummerParamRoot b m (B * R ^ 2 / 2) = a := rfl
    rw [hb_eq, ha_eq]
    simp only [Complex.ofReal_intCast]
    linear_combination (B : ℂ) * h1
  rw [hlam_eq]
  have hnaC : (l.natAbs : ℂ) = (b : ℂ) - 1 := by
    dsimp [b]; push_cast; ring
  rw [hnaC] at heuler
  dsimp only [G] at hharm heuler hang ⊢
  push_cast at hodeC ⊢
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    -((g (‖x‖ ^ 2) : ℝ) : ℂ) * hharm -
    4 * ((deriv g (‖x‖ ^ 2) : ℝ) : ℂ) * heuler -
    4 * ((deriv (deriv g) (‖x‖ ^ 2) : ℝ) : ℂ) * P x * hns -
    P x * hodeC -
    Complex.I * (B : ℂ) * ((g (‖x‖ ^ 2) : ℝ) : ℂ) * hang -
    (B : ℂ) * (l : ℂ) * P x * ((g (‖x‖ ^ 2) : ℝ) : ℂ) * hI

/-- `diskEigenfunRaw R B idx` belongs to `L²(B(0, R); ℂ)`. -/
theorem memLp_diskEigenfunRaw (R B : ℝ) (idx : DiskMode) :
    MemLp (diskEigenfunRaw R B idx) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
  have hcont := (contDiff_diskEigenfunRaw R B idx).continuous
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hC x (ball_subset_closedBall hx))

/-- `magGrad B (diskEigenfunRaw R B idx)` belongs to `L²(B(0, R); ℂ²)`. -/
theorem memLp_magGrad_diskEigenfunRaw (R B : ℝ) (idx : DiskMode) :
    MemLp (MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
  have hψ : ContDiff ℝ (∞ : ℕ∞ω) (diskEigenfunRaw R B idx) := contDiff_diskEigenfunRaw R B idx
  have hcoord : ∀ j : Fin 2,
      ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx) x j) :=
    fun j ↦ by
      have hpd : ContDiff ℝ (∞ : ℕ∞ω)
          (MagneticDirichlet.partialDeriv j (diskEigenfunRaw R B idx)) := by
        rw [show MagneticDirichlet.partialDeriv j (diskEigenfunRaw R B idx) =
            fun y ↦ fderiv ℝ (diskEigenfunRaw R B idx) y (EuclideanSpace.single j 1) from
          funext (MagneticDirichlet.partialDeriv_def j (diskEigenfunRaw R B idx))]
        exact (hψ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
      have hvp : ContDiff ℝ (∞ : ℕ∞ω)
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (MagneticDirichlet.vecPotential B x j : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).comp
            (MagneticDirichlet.contDiff_vecPotential B))
      have heq : (fun x ↦ MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx) x j) =
          fun x ↦ -Complex.I * MagneticDirichlet.partialDeriv j (diskEigenfunRaw R B idx) x +
            (MagneticDirichlet.vecPotential B x j : ℂ) * diskEigenfunRaw R B idx x :=
        funext fun x ↦ MagneticDirichlet.magGrad_apply B _ x j
      rw [heq]
      exact (contDiff_const.mul hpd).add (hvp.mul hψ)
  have hcont : Continuous (MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx)) := by
    have heq : MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx) = fun x ↦
        MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx) x 0 •
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx) x 1 •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      funext x; ext j; fin_cases j <;> simp
    rw [heq]
    exact ((hcoord 0).continuous.smul continuous_const).add
      ((hcoord 1).continuous.smul continuous_const)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hC x (ball_subset_closedBall hx))

/-- Strict positivity of the `L²(B(0, R))` squared norm of `diskEigenfunRaw R B idx` for `0 < R`
and `0 < B`. -/
theorem setIntegral_norm_sq_diskEigenfunRaw_pos {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx : DiskMode) :
    0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ‖diskEigenfunRaw R B idx x‖ ^ 2 := by
  set b : ℝ := (idx.2.natAbs : ℝ) + 1
  set a : ℝ := Real.kummerParamRoot b idx.1.1 (B * R ^ 2 / 2)
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h0 : (0 : ℝ) ∈ {z : ℝ | Real.kummerM a b z ≠ 0} := by simp
  obtain ⟨δ, hδ, hball_M⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (Real.continuous_kummerM a hb_ne) continuous_const) 0 h0
  set r : ℝ := min (R / 2) (Real.sqrt (δ / B))
  have hr_pos : 0 < r := lt_min (half_pos hR) (Real.sqrt_pos.mpr (div_pos hδ hB))
  have hr_lt_R : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 r
  have hx₀_norm : ‖x₀‖ = r := by simp [x₀, Real.norm_of_nonneg hr_pos.le]
  have hx₀_mem : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by simp [hx₀_norm, hr_lt_R]
  have hx₀_ne : diskEigenfunRaw R B idx x₀ ≠ 0 := by
    rw [diskEigenfunRaw_apply, hx₀_norm]
    have hang_ne : angHarmonic idx.2 x₀ ≠ 0 := by
      have hx00 : x₀ 0 = r := by simp [x₀]
      have hx01 : x₀ 1 = 0 := by simp [x₀]
      by_cases hl : 0 ≤ idx.2
      · rw [angHarmonic_of_nonneg hl, hx00, hx01]; simp [hr_pos.ne']
      · rw [angHarmonic_of_neg (not_le.mp hl), hx00, hx01]; simp [hr_pos.ne']
    have hz_lt : dist (B * r ^ 2 / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hr_sq : r ^ 2 ≤ δ / B :=
        (pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2).trans_eq
          (Real.sq_sqrt (div_pos hδ hB).le)
      have hBr : B * r ^ 2 ≤ δ :=
        (mul_le_mul_of_nonneg_left hr_sq hB.le).trans_eq (mul_div_cancel₀ δ hB.ne')
      linarith
    have hM_ne : Real.kummerM a b (B * r ^ 2 / 2) ≠ 0 := hball_M hz_lt
    exact mul_ne_zero hang_ne (Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' hM_ne))
  have hcont : Continuous (fun x ↦ ‖diskEigenfunRaw R B idx x‖ ^ 2) :=
    ((contDiff_diskEigenfunRaw R B idx).continuous.norm).pow 2
  have hint : IntegrableOn (fun x ↦ ‖diskEigenfunRaw R B idx x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume :=
    (memLp_two_iff_integrable_sq_norm
      (contDiff_diskEigenfunRaw R B idx).continuous.aestronglyMeasurable).mp
      (memLp_diskEigenfunRaw R B idx)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) hint).mpr ?_
  have hU : IsOpen (Function.support (fun x ↦ ‖diskEigenfunRaw R B idx x‖ ^ 2) ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    (isOpen_ne_fun hcont continuous_const).inter Metric.isOpen_ball
  exact hU.measure_pos volume ⟨x₀, pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀_ne), hx₀_mem⟩

/-! ### Section 2: Magnetic Sobolev Form-Domain Lifting and Weak Eigenvalue Equation -/

private lemma exists_boundary_lipschitz_diskEigenfunRaw {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx : DiskMode) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ‖diskEigenfunRaw R B idx x‖ ≤ L * (R - ‖x‖) := by
  set b : ℝ := (idx.2.natAbs : ℝ) + 1
  set a : ℝ := Real.kummerParamRoot b idx.1.1 (B * R ^ 2 / 2)
  have hb : 0 < b := by positivity
  let f : ℝ → ℝ := fun t ↦ Real.kummerM a b (B * t / 2)
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f :=
    (Real.contDiff_kummerM_uncurry hb).comp
      (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).div_const 2))
  have hf_root : f (R ^ 2) = 0 := Real.kummerM_kummerParamRoot idx.1.2 hb (by positivity)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cd.continuous_deriv (by simp)).continuousOn (s := Icc 0 (R ^ 2))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, sq_nonneg R⟩)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    |>.exists_bound_of_continuousOn (contDiff_angHarmonic idx.2).continuous.continuousOn
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (mem_closedBall_self hR.le))
  refine ⟨M₀ * (2 * R * M₁), by positivity, fun x hx ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa using hx
  have hf_mvt : ‖f (‖x‖ ^ 2) - f (R ^ 2)‖ ≤ M₁ * ‖‖x‖ ^ 2 - R ^ 2‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ hf_cd.differentiable (by simp) t)
      (fun t ht ↦ hM₁ t ht) (convex_Icc 0 (R ^ 2))
      ⟨sq_nonneg R, le_rfl⟩ ⟨sq_nonneg ‖x‖, pow_le_pow_left₀ (norm_nonneg x) hxR 2⟩
  rw [hf_root, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hxR 2)), neg_sub] at hf_mvt
  have hdiff_sq : R ^ 2 - ‖x‖ ^ 2 ≤ 2 * R * (R - ‖x‖) := by
    rw [show R ^ 2 - ‖x‖ ^ 2 = (R + ‖x‖) * (R - ‖x‖) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg x]) (sub_nonneg.mpr hxR)
  have hexp_le : |Real.exp (-B * ‖x‖ ^ 2 / 4)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [mul_nonneg hB.le (sq_nonneg ‖x‖)]
  rw [diskEigenfunRaw_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc ‖angHarmonic idx.2 x‖ * (|Real.exp (-B * ‖x‖ ^ 2 / 4)| * |f (‖x‖ ^ 2)|)
      ≤ M₀ * (1 * (M₁ * (2 * R * (R - ‖x‖)))) := by
        refine mul_le_mul (hM₀ x hx) (mul_le_mul hexp_le
          (hf_mvt.trans (mul_le_mul_of_nonneg_left hdiff_sq hM₁_nn))
          (abs_nonneg _) zero_le_one) (by positivity) hM₀_nn
    _ = M₀ * (2 * R * M₁) * (R - ‖x‖) := by ring

private lemma norm_toLp_two_sq_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {s : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemLp f 2 (volume.restrict s)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := hf.toLp f))
  rw [RCLike.re_ofReal_pow] at h
  rw [← h, L2.inner_def, ← integral_re (L2.integrable_inner (hf.toLp f) (hf.toLp f))]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, inner_self_eq_norm_sq]

private theorem exists_seq_ofTestFun_tendsto_diskEigenfun {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (idx : DiskMode) :
    ∃ (φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ)
      (hφ : ∀ k, MagneticDirichlet.IsTestFunOn (openBallDisk R) (φ k)),
      Tendsto (fun k ↦ ((hφ k).memLp 2).toLp (φ k)) atTop
        (𝓝 ((memLp_diskEigenfunRaw R B idx).toLp (diskEigenfunRaw R B idx))) ∧
      Tendsto (fun k ↦ ((hφ k).memLp_magGrad B 2).toLp (MagneticDirichlet.magGrad B (φ k))) atTop
        (𝓝 ((memLp_magGrad_diskEigenfunRaw R B idx).toLp
          (MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx)))) := by
  set ψ := diskEigenfunRaw R B idx
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ := contDiff_diskEigenfunRaw R B idx
  obtain ⟨L, hL_nn, hL_lip⟩ := exists_boundary_lipschitz_diskEigenfunRaw hR hB idx
  obtain ⟨c_cut, hc_nn, hcut_all⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin 2))
  let r₁ : ℕ → ℝ := fun k ↦ R - 2 * R / ((k : ℝ) + 3)
  let r₂ : ℕ → ℝ := fun k ↦ R - R / ((k : ℝ) + 3)
  have hr₁_nn : ∀ k : ℕ, 0 ≤ r₁ k := fun k ↦ by
    have hdiv : 2 * R / ((k : ℝ) + 3) ≤ 2 * R / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [r₁]; linarith
  have hr₁₂ : ∀ k : ℕ, r₁ k < r₂ k := fun k ↦ by
    have hpos : 0 < R / ((k : ℝ) + 3) := div_pos hR (by positivity)
    dsimp [r₁, r₂]; rw [mul_div_assoc]; linarith
  have hr₂_lt : ∀ k : ℕ, r₂ k < R := fun k ↦ by
    have hpos : 0 < R / ((k : ℝ) + 3) := div_pos hR (by positivity)
    dsimp [r₂]; linarith
  have hex_χ : ∀ k : ℕ, ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      EqOn χ 1 (Metric.closedBall 0 (r₁ k)) ∧
      tsupport χ ⊆ Metric.closedBall 0 (r₂ k) ∧
      ∀ x, ‖gradient χ x‖ ≤ c_cut / (r₂ k - r₁ k) := fun k ↦ by
    obtain ⟨χ, h1, h2, h3, h4, h5, _⟩ := hcut_all 0 (hr₁_nn k) (hr₁₂ k)
    exact ⟨χ, h1, h2, h3, h4, h5⟩
  choose χ hχ_cd hχ_rng hχ_one hχ_supp hχ_grad using hex_χ
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun k x ↦ (χ k x : ℂ) * ψ x
  have hφ_cd : ∀ k : ℕ, ContDiff ℝ (∞ : ℕ∞ω) (φ k) :=
    fun k ↦ (Complex.ofRealCLM.contDiff.comp (hχ_cd k)).mul hψ_cd
  have hφ_test : ∀ k : ℕ, MagneticDirichlet.IsTestFunOn (openBallDisk R) (φ k) := fun k ↦ by
    rw [MagneticDirichlet.isTestFunOn_iff]
    refine ⟨hφ_cd k, ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r₂ k)) ?_
      intro x hx
      exact hχ_supp k (subset_tsupport (χ k) (mem_support.mpr fun h0 ↦
        mem_support.mp hx (by simp [φ, h0])))
    · refine tsupport_mul_subset_left.trans ?_
      have hts_real : tsupport (fun x ↦ (χ k x : ℂ)) ⊆ tsupport (χ k) :=
        closure_minimal (fun x hx ↦ subset_tsupport _ (mem_support.mpr fun h0 ↦
          mem_support.mp hx (by simp [h0]))) (isClosed_tsupport _)
      exact (hts_real.trans (hχ_supp k)).trans (closedBall_subset_ball (hr₂_lt k))
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    |>.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0 (mem_closedBall_self hR.le))
  have hG_cont : Continuous (MagneticDirichlet.magGrad B ψ) := by
    have hcoord : ∀ j : Fin 2, Continuous (fun x ↦ MagneticDirichlet.magGrad B ψ x j) := fun j ↦ by
      have hpd : Continuous (MagneticDirichlet.partialDeriv j ψ) := by
        rw [show MagneticDirichlet.partialDeriv j ψ =
            fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1) from
          funext (MagneticDirichlet.partialDeriv_def j ψ)]
        exact ((hψ_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply
          contDiff_const).continuous
      simp_rw [MagneticDirichlet.magGrad_apply]
      exact (continuous_const.mul hpd).add
        ((Complex.ofRealCLM.continuous.comp
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
            (MagneticDirichlet.contDiff_vecPotential B).continuous)).mul hψ_cd.continuous)
    have heq : MagneticDirichlet.magGrad B ψ = fun x ↦
        MagneticDirichlet.magGrad B ψ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        MagneticDirichlet.magGrad B ψ x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      funext x; ext j; fin_cases j <;> simp
    rw [heq]; exact ((hcoord 0).smul continuous_const).add ((hcoord 1).smul continuous_const)
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    |>.exists_bound_of_continuousOn hG_cont.continuousOn
  have hMG_nn : 0 ≤ MG := (norm_nonneg _).trans (hMG 0 (mem_closedBall_self hR.le))
  have hχ_01 : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ χ k x ∧ χ k x ≤ 1 :=
    fun k x ↦ hχ_rng k (mem_range_self x)
  have hmag_φ : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
      MagneticDirichlet.magGrad B (φ k) x j - MagneticDirichlet.magGrad B ψ x j =
        ((χ k x - 1 : ℝ) : ℂ) * MagneticDirichlet.magGrad B ψ x j -
          Complex.I * ((fderiv ℝ (χ k) x (EuclideanSpace.single j 1) : ℝ) : ℂ) * ψ x := by
    intro k x j
    have hχk_cd : ContDiff ℝ (∞ : ℕ∞ω) (χ k) := hχ_cd k
    have hd_χ : HasFDerivAt (fun y ↦ (χ k y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (χ k) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((hχk_cd.differentiable (by simp) x).hasFDerivAt)
    have hd_φ := hd_χ.mul ((hψ_cd.differentiable (by simp) x).hasFDerivAt)
    rw [MagneticDirichlet.magGrad_apply, MagneticDirichlet.magGrad_apply,
      MagneticDirichlet.partialDeriv_def, show φ k = (fun y ↦ (χ k y : ℂ)) * ψ from rfl,
      hd_φ.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Pi.mul_apply, smul_eq_mul, ← MagneticDirichlet.partialDeriv_def]
    push_cast; ring
  have h_on_r1 : ∀ (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ Metric.ball 0 (r₁ k) →
      φ k x - ψ x = 0 ∧
        MagneticDirichlet.magGrad B (φ k) x - MagneticDirichlet.magGrad B ψ x = 0 := by
    intro k x hx
    have hev : χ k =ᶠ[𝓝 x] 1 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx)
        fun y hy ↦ hχ_one k (ball_subset_closedBall hy)
    have hχx : χ k x = 1 := hev.eq_of_nhds
    have hdf : fderiv ℝ (χ k) x = 0 := by rw [hev.fderiv_eq]; simp
    refine ⟨by simp [φ, hχx], ?_⟩
    ext j; rw [PiLp.sub_apply, hmag_φ k x j, hχx, hdf]; simp
  have h_val_bound : ∀ (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ Metric.ball 0 R → ‖φ k x - ψ x‖ ≤ Mψ := by
    intro k x hx
    have h01 := hχ_01 k x
    have hle1 : |χ k x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖φ k x - ψ x‖ = |χ k x - 1| * ‖ψ x‖ := by
          rw [show φ k x - ψ x = ((χ k x - 1 : ℝ) : ℂ) * ψ x by simp [φ]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * Mψ := mul_le_mul hle1 (hMψ x (ball_subset_closedBall hx)) (norm_nonneg _) zero_le_one
      _ = Mψ := one_mul Mψ
  have h_grad_bound : ∀ (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ Metric.ball 0 R →
      ‖MagneticDirichlet.magGrad B (φ k) x - MagneticDirichlet.magGrad B ψ x‖ ≤
        MG + 4 * c_cut * L := by
    intro k x hx
    by_cases hxr : x ∈ Metric.ball 0 (r₁ k)
    · rw [(h_on_r1 k hxr).2, norm_zero]; positivity
    · have hge : r₁ k ≤ ‖x‖ := by simpa using hxr
      have hgap : r₂ k - r₁ k = R / ((k : ℝ) + 3) := by dsimp [r₁, r₂]; ring
      have hR_sub : R - ‖x‖ ≤ 2 * (r₂ k - r₁ k) := by rw [hgap]; dsimp [r₁] at hge; linarith
      have hgap_pos : 0 < r₂ k - r₁ k := sub_pos.mpr (hr₁₂ k)
      have hcoord_bd : ∀ j : Fin 2,
          ‖Complex.I * ((fderiv ℝ (χ k) x (EuclideanSpace.single j 1) : ℝ) : ℂ) * ψ x‖ ≤
            2 * c_cut * L := by
        intro j
        have hdf_le : |fderiv ℝ (χ k) x (EuclideanSpace.single j 1)| ≤ c_cut / (r₂ k - r₁ k) := by
          rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
          exact (abs_real_inner_le_norm _ _).trans
            (by simpa [PiLp.norm_single] using hχ_grad k x)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |fderiv ℝ (χ k) x (EuclideanSpace.single j 1)| * ‖ψ x‖
            ≤ (c_cut / (r₂ k - r₁ k)) * (L * (2 * (r₂ k - r₁ k))) :=
              mul_le_mul hdf_le ((hL_lip x (ball_subset_closedBall hx)).trans
                (mul_le_mul_of_nonneg_left hR_sub hL_nn)) (norm_nonneg _)
                (div_nonneg hc_nn hgap_pos.le)
          _ = 2 * c_cut * L := by field_simp [hgap_pos.ne']
      let v1 : EuclideanSpace ℂ (Fin 2) := ((χ k x - 1 : ℝ) : ℂ) • MagneticDirichlet.magGrad B ψ x
      let v2 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦
        -Complex.I * ((fderiv ℝ (χ k) x (EuclideanSpace.single j 1) : ℝ) : ℂ) * ψ x
      have hv_eq : MagneticDirichlet.magGrad B (φ k) x - MagneticDirichlet.magGrad B ψ x =
          v1 + v2 := by
        ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v1, v2]
        rw [hmag_φ k x j]; ring
      have hv1_le : ‖v1‖ ≤ MG := by
        have h01 := hχ_01 k x
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |χ k x - 1| * ‖MagneticDirichlet.magGrad B ψ x‖
            ≤ 1 * MG := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
              (hMG x (ball_subset_closedBall hx)) (norm_nonneg _) zero_le_one
          _ = MG := one_mul MG
      have hv2_le : ‖v2‖ ≤ 4 * c_cut * L := by
        have hsq : ‖v2‖ ^ 2 ≤ (4 * c_cut * L) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          have hn0 : ‖v2 0‖ ≤ 2 * c_cut * L := by
            simpa only [v2, neg_mul, norm_neg] using hcoord_bd 0
          have hn1 : ‖v2 1‖ ≤ 2 * c_cut * L := by
            simpa only [v2, neg_mul, norm_neg] using hcoord_bd 1
          nlinarith [norm_nonneg (v2 0), norm_nonneg (v2 1), hc_nn, hL_nn]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      rw [hv_eq]; exact (norm_add_le v1 v2).trans (add_le_add hv1_le hv2_le)
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hev_r1 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ᶠ k : ℕ in atTop, x ∈ Metric.ball 0 (r₁ k) := by
    intro x hx
    have hxR : ‖x‖ < R := by simpa using hx
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / (R - ‖x‖))
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    simp only [Metric.mem_ball, dist_zero_right, r₁]
    have hk_gt : 2 * R / (R - ‖x‖) < (k : ℝ) + 3 :=
      hN.trans_le (by linarith [(Nat.cast_le.mpr hk : (N : ℝ) ≤ k)])
    have hmul : 2 * R < (R - ‖x‖) * ((k : ℝ) + 3) := by
      linarith [(div_lt_iff₀ (sub_pos.mpr hxR)).mp hk_gt]
    have hdiv : 2 * R / ((k : ℝ) + 3) < R - ‖x‖ := (div_lt_iff₀ (by positivity)).mpr hmul
    linarith
  have htend_lp : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (f_seq : ℕ → EuclideanSpace ℝ (Fin 2) → E) (f_lim : EuclideanSpace ℝ (Fin 2) → E)
      (hf_seq : ∀ k, MemLp (f_seq k) 2 (volume.restrict (Metric.ball 0 R)))
      (hf_lim : MemLp f_lim 2 (volume.restrict (Metric.ball 0 R)))
      (C : ℝ) (hbd : ∀ k, ∀ x ∈ Metric.ball 0 R, ‖f_seq k x - f_lim x‖ ≤ C)
      (hzero : ∀ k, ∀ x ∈ Metric.ball 0 (r₁ k), f_seq k x - f_lim x = 0),
      Tendsto (fun k ↦ (hf_seq k).toLp (f_seq k)) atTop (𝓝 (hf_lim.toLp f_lim)) := by
    intro E _ _ f_seq f_lim hf_seq hf_lim C hbd hzero
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ ‖f_seq k x - f_lim x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := fun k ↦
      (((hf_seq k).aestronglyMeasurable.sub hf_lim.aestronglyMeasurable).norm.pow 2)
    have hlim0 : Tendsto
        (fun k : ℕ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ‖f_seq k x - f_lim x‖ ^ 2)
        atTop (𝓝 (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ C ^ 2) hmeas (integrable_const _)
        (fun k ↦ (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd k x hx) 2)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          tendsto_const_nhds.congr' ((hev_r1 x hx).mono fun k hk ↦ by simp [hzero k x hk]))
    have hlim_int : Tendsto
        (fun k : ℕ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ‖f_seq k x - f_lim x‖ ^ 2)
        atTop (𝓝 0) := by simpa using hlim0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ k, ‖(hf_seq k).toLp (f_seq k) - hf_lim.toLp f_lim‖ ^ 2 =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ‖f_seq k x - f_lim x‖ ^ 2 :=
      fun k ↦ by rw [← MemLp.toLp_sub, norm_toLp_two_sq_eq_setIntegral]; rfl
    simpa using ((Real.continuous_sqrt.tendsto 0).comp
      (hlim_int.congr fun k ↦ (hsq k).symm)).congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨φ, hφ_test,
    htend_lp φ ψ (fun k ↦ (hφ_test k).memLp 2) (memLp_diskEigenfunRaw R B idx) Mψ
      (fun k x hx ↦ h_val_bound k hx) (fun k x hx ↦ (h_on_r1 k hx).1),
    htend_lp (fun k ↦ MagneticDirichlet.magGrad B (φ k)) (MagneticDirichlet.magGrad B ψ)
      (fun k ↦ (hφ_test k).memLp_magGrad B 2) (memLp_magGrad_diskEigenfunRaw R B idx)
      (MG + 4 * c_cut * L) (fun k x hx ↦ h_grad_bound k hx) (fun k x hx ↦ (h_on_r1 k hx).2)⟩

private theorem exists_diskEigenfunForm {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    ∃ u : MagneticDirichlet.FormDomain (openBallDisk R) B,
      MagneticDirichlet.valueCLM (openBallDisk R) B u =
        (memLp_diskEigenfunRaw R B idx).toLp (diskEigenfunRaw R B idx) ∧
      MagneticDirichlet.magGradCLM (openBallDisk R) B u =
        (memLp_magGrad_diskEigenfunRaw R B idx).toLp
          (MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx)) := by
  obtain ⟨φ, hφ, hlim1, hlim2⟩ := exists_seq_ofTestFun_tendsto_diskEigenfun hR hB idx
  let seq : ℕ → MagneticDirichlet.FormDomain (openBallDisk R) B :=
    fun k ↦ MagneticDirichlet.ofTestFun B (φ k) (hφ k)
  have hc1 := hlim1.cauchySeq
  have hc2 := hlim2.cauchySeq
  rw [Metric.cauchySeq_iff] at hc1 hc2
  have hc_seq : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun j hj k hk ↦ ?_⟩
    have d1 := hN₁ j ((le_max_left _ _).trans hj) k ((le_max_left _ _).trans hk)
    have d2 := hN₂ j ((le_max_right _ _).trans hj) k ((le_max_right _ _).trans hk)
    rw [dist_eq_norm] at d1 d2 ⊢
    have hsq := MagneticDirichlet.norm_sq_formDomain (seq j - seq k)
    simp only [seq, map_sub, MagneticDirichlet.valueCLM_ofTestFun,
      MagneticDirichlet.magGradCLM_ofTestFun] at hsq
    have s1 := pow_lt_pow_left₀ d1 (norm_nonneg _) two_ne_zero
    have s2 := pow_lt_pow_left₀ d2 (norm_nonneg _) two_ne_zero
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by nlinarith)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc_seq
  refine ⟨u, ?_, ?_⟩
  · exact tendsto_nhds_unique
      (((MagneticDirichlet.valueCLM (openBallDisk R) B).continuous.tendsto u).comp hu)
      (hlim1.congr fun k ↦ (MagneticDirichlet.valueCLM_ofTestFun B (φ k) (hφ k)).symm)
  · exact tendsto_nhds_unique
      (((MagneticDirichlet.magGradCLM (openBallDisk R) B).continuous.tendsto u).comp hu)
      (hlim2.congr fun k ↦ (MagneticDirichlet.magGradCLM_ofTestFun B (φ k) (hφ k)).symm)

/-- Lifting of `diskEigenfunRaw R B idx` (`0 < R`, `0 < B`) into the magnetic Sobolev form domain
`MagneticDirichlet.FormDomain ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ B`. -/
def diskEigenfunForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    MagneticDirichlet.FormDomain
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B :=
  (exists_diskEigenfunForm hR hB idx).choose

theorem valueCLM_diskEigenfunForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    MagneticDirichlet.valueCLM
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
        (diskEigenfunForm R B hR hB idx) =
      (memLp_diskEigenfunRaw R B idx).toLp (diskEigenfunRaw R B idx) :=
  (exists_diskEigenfunForm hR hB idx).choose_spec.1

theorem magGradCLM_diskEigenfunForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    MagneticDirichlet.magGradCLM
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
        (diskEigenfunForm R B hR hB idx) =
      (memLp_magGrad_diskEigenfunRaw R B idx).toLp
        (MagneticDirichlet.magGrad B (diskEigenfunRaw R B idx)) :=
  (exists_diskEigenfunForm hR hB idx).choose_spec.2

/-- Strict positivity of `‖valueCLM _ B (diskEigenfunForm R B hR hB idx)‖` (`0 < R`, `0 < B`). -/
theorem norm_valueCLM_diskEigenfunForm_pos {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (idx : DiskMode) :
    0 < ‖MagneticDirichlet.valueCLM
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
      (diskEigenfunForm R B hR hB idx)‖ := by
  have hsq : 0 < ‖MagneticDirichlet.valueCLM
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
      (diskEigenfunForm R B hR hB idx)‖ ^ 2 := by
    rw [valueCLM_diskEigenfunForm, norm_toLp_two_sq_eq_setIntegral]
    exact setIntegral_norm_sq_diskEigenfunRaw_pos hR hB idx
  have hnn := norm_nonneg (MagneticDirichlet.valueCLM
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
    (diskEigenfunForm R B hR hB idx))
  exact lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0] at hsq; norm_num at hsq

private lemma magGrad_eq_of_eventuallyEq {B : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hev : f₁ =ᶠ[𝓝 x] f₂) :
    MagneticDirichlet.magGrad B f₁ x = MagneticDirichlet.magGrad B f₂ x := by
  ext j
  rw [MagneticDirichlet.magGrad_apply, MagneticDirichlet.magGrad_apply,
    MagneticDirichlet.partialDeriv_def, MagneticDirichlet.partialDeriv_def,
    hev.fderiv_eq, hev.eq_of_nhds]

private lemma magGrad_cutoff_eq_on {B : ℝ} {ψ g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ_int : tsupport g ⊆ interior (χ ⁻¹' {1}))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪MagneticDirichlet.magGrad B ψ x, MagneticDirichlet.magGrad B g x⟫_ℂ =
      ⟪MagneticDirichlet.magGrad B (fun y ↦ (χ y : ℂ) * ψ y) x,
        MagneticDirichlet.magGrad B g x⟫_ℂ := by
  by_cases hx : x ∈ tsupport g
  · rw [magGrad_eq_of_eventuallyEq (f₁ := ψ) (f₂ := fun y ↦ (χ y : ℂ) * ψ y)
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds (hχ_int hx)) fun y hy ↦ by
        dsimp only; rw [show χ y = 1 from interior_subset hy]; simp)]
  · have hg0 : MagneticDirichlet.magGrad B g x = 0 := by
      ext j
      simp [MagneticDirichlet.magGrad_apply, MagneticDirichlet.partialDeriv_def,
        (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq,
        image_eq_zero_of_notMem_tsupport hx]
    simp [hg0]

private lemma magLaplaceSmooth_cutoff_eq_on {B : ℝ} {ψ g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ_int : tsupport g ⊆ interior (χ ⁻¹' {1}))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪MagneticDirichlet.magLaplaceSmooth B (fun y ↦ (χ y : ℂ) * ψ y) x, g x⟫_ℂ =
      ⟪MagneticDirichlet.magLaplaceSmooth B ψ x, g x⟫_ℂ := by
  by_cases hx : x ∈ tsupport g
  · have hev : (fun y ↦ (χ y : ℂ) * ψ y) =ᶠ[𝓝 x] ψ :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds (hχ_int hx)) fun y hy ↦ by
        dsimp only; rw [show χ y = 1 from interior_subset hy]; simp
    have hev_mg : ∀ j : Fin 2,
        (fun y ↦ MagneticDirichlet.magGrad B (fun z ↦ (χ z : ℂ) * ψ z) y j) =ᶠ[𝓝 x]
          (fun y ↦ MagneticDirichlet.magGrad B ψ y j) := fun j ↦ by
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hev
      refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
      exact congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v j)
        (magGrad_eq_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_sub))
    have hlap : MagneticDirichlet.magLaplaceSmooth B (fun y ↦ (χ y : ℂ) * ψ y) x =
        MagneticDirichlet.magLaplaceSmooth B ψ x := by
      rw [MagneticDirichlet.magLaplaceSmooth_def, MagneticDirichlet.magLaplaceSmooth_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MagneticDirichlet.magGrad_apply B
            (fun y ↦ MagneticDirichlet.magGrad B (fun z ↦ (χ z : ℂ) * ψ z) y j) x j,
        MagneticDirichlet.magGrad_apply B (fun y ↦ MagneticDirichlet.magGrad B ψ y j) x j,
        MagneticDirichlet.partialDeriv_def, MagneticDirichlet.partialDeriv_def,
        (hev_mg j).fderiv_eq, (hev_mg j).eq_of_nhds]
    rw [hlap]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma energyForm_ofTestFun_smooth {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : MagneticDirichlet.FormDomain Ω B) {ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    {hG_lp : MemLp (MagneticDirichlet.magGrad B ψ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hu : MagneticDirichlet.magGradCLM Ω B u = hG_lp.toLp (MagneticDirichlet.magGrad B ψ))
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : MagneticDirichlet.IsTestFunOn Ω g) :
    MagneticDirichlet.energyForm Ω B u (MagneticDirichlet.ofTestFun B g hg) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪MagneticDirichlet.magLaplaceSmooth B ψ x, g x⟫_ℂ := by
  obtain ⟨_, hg_cs, hg_ts⟩ := MagneticDirichlet.isTestFunOn_iff.mp hg
  obtain ⟨χ, hχ_cd, _, hχ_int, hχ_cs, hχ_ts⟩ := hg_cs.exists_contDiff_cutoff Ω.isOpen hg_ts
  let ψ_cut : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (χ x : ℂ) * ψ x
  have hψ_cut : MagneticDirichlet.IsTestFunOn Ω ψ_cut := by
    rw [MagneticDirichlet.isTestFunOn_iff]
    refine ⟨(Complex.ofRealCLM.contDiff.comp hχ_cd).mul hψ_cd,
      HasCompactSupport.of_support_subset_isCompact hχ_cs fun x hx ↦
        subset_tsupport χ (mem_support.mpr fun h0 ↦ mem_support.mp hx (by simp [ψ_cut, h0])),
      tsupport_mul_subset_left.trans ?_⟩
    exact (closure_minimal (fun x hx ↦ subset_tsupport _ (mem_support.mpr fun h0 ↦
      mem_support.mp hx (by simp [h0]))) (isClosed_tsupport _)).trans hχ_ts
  rw [MagneticDirichlet.energyForm_def, hu, MagneticDirichlet.magGradCLM_ofTestFun]
  have hL : ⟪hG_lp.toLp (MagneticDirichlet.magGrad B ψ),
      (hg.memLp_magGrad B 2).toLp (MagneticDirichlet.magGrad B g)⟫_ℂ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪MagneticDirichlet.magGrad B ψ_cut x, MagneticDirichlet.magGrad B g x⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hG_lp.coeFn_toLp.and
      (hg.memLp_magGrad B 2).coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ ?_)
    dsimp only; rw [h1, h2, magGrad_cutoff_eq_on hχ_int x]
  rw [hL, ← MagneticDirichlet.integral_inner_magLaplaceSmooth_eq B hψ_cut hg]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦
    magLaplaceSmooth_cutoff_eq_on hχ_int x

private lemma inner_valueCLM_ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : MagneticDirichlet.FormDomain Ω B) {ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {hψ : MemLp ψ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hu : MagneticDirichlet.valueCLM Ω B u = hψ.toLp ψ) (c : ℂ) (hc : starRingEnd ℂ c = c)
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : MagneticDirichlet.IsTestFunOn Ω g) :
    c * ⟪MagneticDirichlet.valueCLM Ω B u,
        MagneticDirichlet.valueCLM Ω B (MagneticDirichlet.ofTestFun B g hg)⟫_ℂ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪c * ψ x, g x⟫_ℂ := by
  rw [hu, MagneticDirichlet.valueCLM_ofTestFun, L2.inner_def]
  have hR_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪(hψ.toLp ψ) x, ((hg.memLp 2).toLp g) x⟫_ℂ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪ψ x, g x⟫_ℂ := by
    refine integral_congr_ae ((hψ.coeFn_toLp.and (hg.memLp 2).coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦
      ?_)
    dsimp only; rw [h1, h2]
  rw [hR_int, ← integral_const_mul]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [show c * ψ x = c • ψ x from rfl, inner_smul_left, hc]

private lemma energyForm_eq_mul_inner_of_testFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    {u : MagneticDirichlet.FormDomain Ω B} {lam : ℂ}
    (htest : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : MagneticDirichlet.IsTestFunOn Ω g),
      MagneticDirichlet.energyForm Ω B u (MagneticDirichlet.ofTestFun B g hg) =
        lam * ⟪MagneticDirichlet.valueCLM Ω B u,
          MagneticDirichlet.valueCLM Ω B (MagneticDirichlet.ofTestFun B g hg)⟫_ℂ)
    (v : MagneticDirichlet.FormDomain Ω B) :
    MagneticDirichlet.energyForm Ω B u v =
      lam * ⟪MagneticDirichlet.valueCLM Ω B u, MagneticDirichlet.valueCLM Ω B v⟫_ℂ := by
  obtain ⟨g, hg, hlim⟩ := MagneticDirichlet.exists_seq_ofTestFun_tendsto v
  have hcont_L : Continuous (fun w : MagneticDirichlet.FormDomain Ω B ↦
      MagneticDirichlet.energyForm Ω B u w) := by
    have heq : (fun w ↦ MagneticDirichlet.energyForm Ω B u w) =
        MagneticDirichlet.sesqEnergyForm Ω B u :=
      funext fun w ↦ (MagneticDirichlet.sesqEnergyForm_apply u w).symm
    rw [heq]; exact (MagneticDirichlet.sesqEnergyForm Ω B u).continuous
  have hcont_R : Continuous (fun w : MagneticDirichlet.FormDomain Ω B ↦
      lam * ⟪MagneticDirichlet.valueCLM Ω B u, MagneticDirichlet.valueCLM Ω B w⟫_ℂ) :=
    continuous_const.mul
      (((innerSL ℂ (MagneticDirichlet.valueCLM Ω B u)).comp
        (MagneticDirichlet.valueCLM Ω B)).continuous)
  exact tendsto_nhds_unique ((hcont_L.tendsto v).comp hlim)
    (((hcont_R.tendsto v).comp hlim).congr fun k ↦ (htest (g k) (hg k)).symm)

/-- Weak variational eigenvalue equation for `diskEigenfunForm` against every test vector in
`MagneticDirichlet.FormDomain ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ B`. -/
theorem energyForm_diskEigenfunForm (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (idx : DiskMode)
    (v : MagneticDirichlet.FormDomain
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B) :
    MagneticDirichlet.energyForm
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
        (diskEigenfunForm R B hR hB idx) v =
      (((idx.2 : ℝ) + |(idx.2 : ℝ)| + 1 -
          2 * Real.kummerParamRoot (|(idx.2 : ℝ)| + 1) idx.1.1 (B * R ^ 2 / 2)) * B : ℂ) *
        ⟪MagneticDirichlet.valueCLM
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B
            (diskEigenfunForm R B hR hB idx),
          MagneticDirichlet.valueCLM
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ B v⟫_ℂ := by
  refine energyForm_eq_mul_inner_of_testFun (fun g hg ↦ ?_) v
  have hc : starRingEnd ℂ ((((idx.2 : ℝ) + |(idx.2 : ℝ)| + 1 -
      2 * Real.kummerParamRoot (|(idx.2 : ℝ)| + 1) idx.1.1 (B * R ^ 2 / 2)) * B : ℂ)) =
      (((idx.2 : ℝ) + |(idx.2 : ℝ)| + 1 -
        2 * Real.kummerParamRoot (|(idx.2 : ℝ)| + 1) idx.1.1 (B * R ^ 2 / 2)) * B : ℂ) := by
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_intCast,
      Complex.conj_ofReal, Complex.ofReal_intCast]
  rw [energyForm_ofTestFun_smooth (diskEigenfunForm R B hR hB idx)
      (contDiff_diskEigenfunRaw R B idx) (magGradCLM_diskEigenfunForm R B hR hB idx) g hg,
    inner_valueCLM_ofTestFun (diskEigenfunForm R B hR hB idx)
      (valueCLM_diskEigenfunForm R B hR hB idx) _ hc g hg]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
  rw [magLaplaceSmooth_diskEigenfunRaw R B idx x]

end Papers.arxiv_2402_01474
