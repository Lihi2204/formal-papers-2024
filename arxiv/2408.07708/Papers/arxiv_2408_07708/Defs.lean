module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A Zalik, "On the Hartree-Fock
   Eigenvalue Problem", arXiv:2408.07708, https://arxiv.org/abs/2408.07708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions for the Hartree–Fock Eigenvalue Problem

This module defines the Euclidean ambient space `Euclid3`, coordinate partial derivatives and the
coordinate Laplacian `coordLaplacian` (bridged to `InnerProductSpace.laplacian` `Δ`), second-order
divided differences `divDiff2` / `coordDivDiff2`, the Coulomb kernel `coulombKernel`, the
Hartree–Fock exchange and nuclear/Coulomb potentials (`exchangeKernel`, `nuclearPotential`,
`coulombPotential`), closed-shell orbital standing conditions `IsClosedShellOrbitals`, and the
Hartree–Fock eigenvalue equations `IsHartreeFockEq` (Eq. (1)).

## Main declarations

* `Papers.arxiv_2408_07708.Euclid3`, `dirVec`.
* `Papers.arxiv_2408_07708.partialDeriv`, `partialDeriv2`, `coordLaplacian`.
* `Papers.arxiv_2408_07708.PartialDifferentiableAt`, `SecondPartialDifferentiableAt`.
* `Papers.arxiv_2408_07708.divDiff2`, `coordDivDiff2`, `laplacianDivDiff2`.
* `Papers.arxiv_2408_07708.coulombKernel`, `coulombKernelShift`, `singularSet`,
  `nonsingularSet`, `exchangeKernel`, `nuclearPotential`, `coulombPotential`.
* `Papers.arxiv_2408_07708.IsClosedShellOrbitals`, `IsHartreeFockEq`,
  `IsReducedHartreeFockEq`, `IsPaperReducedHartreeFockEq`.

## Source correspondence

* `f.tex` (`arXiv:2408.07708`): Section 1 (Eq. (1)), Section 2, Section 3 (Eq. (2)), and
  Section 3 divided-difference notation.

## Formalization notes

* Eq. (2) (`f.tex:212`) omits the factor of `2` on `ε_a` relative to Eq. (1) (`f.tex:127-130`);
  `IsReducedHartreeFockEq` records the corrected `2 * ε a` coefficient, while
  `IsPaperReducedHartreeFockEq` records the literal printed formula for discrepancy proofs.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution ENNReal

namespace Papers.arxiv_2408_07708

/-- Three-dimensional Euclidean space `ℝ³` as `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The `j`-th standard basis vector `e_j` of `ℝ³`. -/
@[expose] def dirVec (j : Fin 3) : Euclid3 := EuclideanSpace.basisFun (Fin 3) ℝ j

@[simp]
theorem dirVec_apply (j k : Fin 3) : dirVec j k = if k = j then 1 else 0 := by
  simp [dirVec, EuclideanSpace.basisFun_apply]

theorem norm_dirVec (j : Fin 3) : ‖dirVec j‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one j

section PartialDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order coordinate partial derivative `∂_j f(x)` along `dirVec j`. -/
def partialDeriv (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) : F :=
  lineDeriv ℝ f x (dirVec j)

theorem partialDeriv_def (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    partialDeriv j f x = lineDeriv ℝ f x (dirVec j) := (rfl)

theorem partialDeriv_eq_deriv (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    partialDeriv j f x = deriv (fun t : ℝ ↦ f (x + t • dirVec j)) 0 := (rfl)

/-- Differentiability of `f` along the `j`-th coordinate direction at `x`. -/
def PartialDifferentiableAt (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) : Prop :=
  LineDifferentiableAt ℝ f x (dirVec j)

theorem partialDifferentiableAt_def (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    PartialDifferentiableAt j f x = LineDifferentiableAt ℝ f x (dirVec j) := (rfl)

@[simp]
theorem partialDifferentiableAt_iff (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    PartialDifferentiableAt j f x ↔
      DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • dirVec j)) 0 := Iff.rfl

theorem PartialDifferentiableAt.differentiableAt {j : Fin 3} {f : Euclid3 → F} {x : Euclid3}
    (h : PartialDifferentiableAt j f x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • dirVec j)) 0 :=
  (partialDifferentiableAt_iff j f x).1 h

theorem partialDeriv_line_eq_deriv (j : Fin 3) (f : Euclid3 → F) (t : ℝ) (x₀ : Euclid3) :
    partialDeriv j f (x₀ + t • dirVec j) = deriv (fun u : ℝ ↦ f (x₀ + u • dirVec j)) t := by
  rw [partialDeriv_eq_deriv]
  have hfun : (fun s : ℝ ↦ f ((x₀ + t • dirVec j) + s • dirVec j)) =
      fun s ↦ f (x₀ + (s + t) • dirVec j) := by
    ext s; rw [add_assoc, ← add_smul, add_comm t s]
  rw [hfun]
  have hcomp : (fun s : ℝ ↦ f (x₀ + (s + t) • dirVec j)) =
      (fun u : ℝ ↦ f (x₀ + u • dirVec j)) ∘ (· + t) := rfl
  rw [hcomp]
  by_cases hd : DifferentiableAt ℝ (fun u : ℝ ↦ f (x₀ + u • dirVec j)) t
  · have h1 := (hd.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id 0).add_const t) (zero_add t).symm).deriv
    simpa [Function.comp_def] using h1
  · have hnd : ¬ DifferentiableAt ℝ ((fun u : ℝ ↦ f (x₀ + u • dirVec j)) ∘ (· + t)) 0 := by
      intro hc
      apply hd
      have hc' : DifferentiableAt ℝ ((fun u ↦ f (x₀ + u • dirVec j)) ∘ (· + t)) (t - t) := by
        simpa [sub_self] using hc
      have hback := DifferentiableAt.comp (f := fun u : ℝ ↦ u - t) t hc'
        (differentiableAt_id.sub_const t)
      refine hback.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
      simp [Function.comp_def]
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

@[simp]
theorem partialDeriv_zero (j : Fin 3) (x : Euclid3) :
    partialDeriv j (0 : Euclid3 → F) x = 0 := by
  rw [partialDeriv_eq_deriv]
  simp

theorem partialDeriv_add {j : Fin 3} {f g : Euclid3 → F} {x : Euclid3}
    (hf : PartialDifferentiableAt j f x) (hg : PartialDifferentiableAt j g x) :
    partialDeriv j (f + g) x = partialDeriv j f x + partialDeriv j g x := by
  simp only [partialDeriv_eq_deriv, Pi.add_apply]
  exact deriv_add hf.differentiableAt hg.differentiableAt

theorem partialDeriv_sub {j : Fin 3} {f g : Euclid3 → F} {x : Euclid3}
    (hf : PartialDifferentiableAt j f x) (hg : PartialDifferentiableAt j g x) :
    partialDeriv j (f - g) x = partialDeriv j f x - partialDeriv j g x := by
  simp only [partialDeriv_eq_deriv, Pi.sub_apply]
  exact deriv_sub hf.differentiableAt hg.differentiableAt

theorem partialDeriv_smul {j : Fin 3} {f : Euclid3 → F} {x : Euclid3} (c : ℝ) :
    partialDeriv j (c • f) x = c • partialDeriv j f x := by
  simp only [partialDeriv_eq_deriv, Pi.smul_apply]
  exact deriv_const_smul_field c (fun t : ℝ ↦ f (x + t • dirVec j))

theorem partialDeriv_const_mul {j : Fin 3} {f : Euclid3 → ℂ} {x : Euclid3} (c : ℂ) :
    partialDeriv j (fun y ↦ c * f y) x = c * partialDeriv j f x := by
  simp only [partialDeriv_eq_deriv]
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • dirVec j)) 0
    · exact ((hd.hasDerivAt.const_mul c).deriv)
    · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ c * f (x + t • dirVec j)) 0 := fun h ↦ hd <| by
        simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- Second-order coordinate partial derivative `∂_j² f(x)`. -/
def partialDeriv2 (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) : F :=
  partialDeriv j (partialDeriv j f) x

theorem partialDeriv2_def (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    partialDeriv2 j f x = partialDeriv j (partialDeriv j f) x := (rfl)

theorem partialDeriv2_eq_deriv (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    partialDeriv2 j f x =
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ f (x + u • dirVec j)) t) 0 := by
  rw [partialDeriv2_def, partialDeriv_eq_deriv]
  congr 1 with t
  exact partialDeriv_line_eq_deriv j f t x

/-- Classical twice partial differentiability along `dirVec j` at `x`: `∂_j f` exists in a
1D neighborhood along `dirVec j`, and `∂_j f` is differentiable along `dirVec j` at `x`. -/
def SecondPartialDifferentiableAt (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) : Prop :=
  (∀ᶠ t : ℝ in 𝓝 0, PartialDifferentiableAt j f (x + t • dirVec j)) ∧
    PartialDifferentiableAt j (partialDeriv j f) x

theorem secondPartialDifferentiableAt_def (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    SecondPartialDifferentiableAt j f x =
      ((∀ᶠ t : ℝ in 𝓝 0, PartialDifferentiableAt j f (x + t • dirVec j)) ∧
        PartialDifferentiableAt j (partialDeriv j f) x) := (rfl)

@[simp]
theorem secondPartialDifferentiableAt_iff (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) :
    SecondPartialDifferentiableAt j f x ↔
      (∀ᶠ t : ℝ in 𝓝 0, PartialDifferentiableAt j f (x + t • dirVec j)) ∧
        PartialDifferentiableAt j (partialDeriv j f) x := Iff.rfl

theorem SecondPartialDifferentiableAt.partialDifferentiableAt {j : Fin 3} {f : Euclid3 → F}
    {x : Euclid3} (h : SecondPartialDifferentiableAt j f x) :
    PartialDifferentiableAt j f x := by
  simpa using h.1.self_of_nhds

theorem SecondPartialDifferentiableAt.eventually_line {j : Fin 3} {f : Euclid3 → F} {x : Euclid3}
    (h : SecondPartialDifferentiableAt j f x) :
    ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (fun u : ℝ ↦ f (x + u • dirVec j)) t := by
  refine h.1.mono fun t ht ↦ ?_
  rw [partialDifferentiableAt_iff] at ht
  have hcomp : (fun u : ℝ ↦ f (x + u • dirVec j)) =
      (fun s : ℝ ↦ f ((x + t • dirVec j) + s • dirVec j)) ∘ (fun u ↦ u - t) := by
    ext u; simp [add_assoc, sub_smul]
  rw [hcomp]
  refine DifferentiableAt.comp t ?_ (differentiableAt_id.sub_const t)
  simpa only [sub_self] using ht

theorem SecondPartialDifferentiableAt.deriv_differentiableAt {j : Fin 3} {f : Euclid3 → F}
    {x : Euclid3} (h : SecondPartialDifferentiableAt j f x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun u : ℝ ↦ f (x + u • dirVec j)) t) 0 := by
  have h2 := (partialDifferentiableAt_iff j (partialDeriv j f) x).1 h.2
  refine h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  exact (partialDeriv_line_eq_deriv j f t x).symm

theorem partialDeriv2_eq_fderiv_fderiv {j : Fin 3} {f : Euclid3 → F} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv2 j f x = fderiv ℝ (fun y ↦ fderiv ℝ f y (dirVec j)) x (dirVec j) := by
  have hfd_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hev : (fun y ↦ partialDeriv j f y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (dirVec j) :=
    hfd_ev.mono fun y hy ↦ by
      dsimp only
      rw [partialDeriv_def, (hy.hasFDerivAt.hasLineDerivAt (dirVec j)).lineDeriv]
  have hfd_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (dirVec j)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (dirVec j))
  rw [partialDeriv2_def, partialDeriv_def, hev.lineDeriv_eq,
    (hfd_diff.hasFDerivAt.hasLineDerivAt (dirVec j)).lineDeriv]

theorem ContDiffAt.secondPartialDifferentiableAt {j : Fin 3} {f : Euclid3 → F} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) : SecondPartialDifferentiableAt j f x := by
  have hfd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcont_line : ContinuousAt (fun t : ℝ ↦ x + t • dirVec j) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, PartialDifferentiableAt j f (x + t • dirVec j) := by
    refine (hcont_line.eventually (by simpa using hfd_ev)).mono fun t ht ↦ ?_
    rw [partialDifferentiableAt_def]
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt
      (dirVec j)).lineDifferentiableAt
  have hev : (fun y ↦ partialDeriv j f y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (dirVec j) :=
    (hfd_ev.mono fun y hy ↦ hy.differentiableAt (by simp)).mono fun y hy ↦ by
      dsimp only
      rw [partialDeriv_def, (hy.hasFDerivAt.hasLineDerivAt (dirVec j)).lineDeriv]
  have hfd_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (dirVec j)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (dirVec j))
  have h2 : PartialDifferentiableAt j (partialDeriv j f) x := by
    rw [partialDifferentiableAt_def]
    exact hev.lineDifferentiableAt_iff.2
      (hfd_diff.hasFDerivAt.hasLineDerivAt (dirVec j)).lineDifferentiableAt
  exact ⟨h1, h2⟩

theorem partialDeriv2_add {j : Fin 3} {f g : Euclid3 → F} {x : Euclid3}
    (hf : SecondPartialDifferentiableAt j f x) (hg : SecondPartialDifferentiableAt j g x) :
    partialDeriv2 j (f + g) x = partialDeriv2 j f x + partialDeriv2 j g x := by
  rw [partialDeriv2_eq_deriv, partialDeriv2_eq_deriv, partialDeriv2_eq_deriv]
  have hev : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (f + g) (x + u • dirVec j)) t) =ᶠ[𝓝 0]
      fun t ↦ deriv (fun u ↦ f (x + u • dirVec j)) t +
        deriv (fun u ↦ g (x + u • dirVec j)) t :=
    (hf.eventually_line.and hg.eventually_line).mono fun t ⟨hft, hgt⟩ ↦ deriv_add hft hgt
  rw [hev.deriv_eq]
  exact deriv_add hf.deriv_differentiableAt hg.deriv_differentiableAt

theorem partialDeriv2_sub {j : Fin 3} {f g : Euclid3 → F} {x : Euclid3}
    (hf : SecondPartialDifferentiableAt j f x) (hg : SecondPartialDifferentiableAt j g x) :
    partialDeriv2 j (f - g) x = partialDeriv2 j f x - partialDeriv2 j g x := by
  rw [partialDeriv2_eq_deriv, partialDeriv2_eq_deriv, partialDeriv2_eq_deriv]
  have hev : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (f - g) (x + u • dirVec j)) t) =ᶠ[𝓝 0]
      fun t ↦ deriv (fun u ↦ f (x + u • dirVec j)) t -
        deriv (fun u ↦ g (x + u • dirVec j)) t :=
    (hf.eventually_line.and hg.eventually_line).mono fun t ⟨hft, hgt⟩ ↦ deriv_sub hft hgt
  rw [hev.deriv_eq]
  exact deriv_sub hf.deriv_differentiableAt hg.deriv_differentiableAt

theorem partialDeriv2_smul {j : Fin 3} {f : Euclid3 → F} {x : Euclid3} (c : ℝ) :
    partialDeriv2 j (c • f) x = c • partialDeriv2 j f x := by
  rw [partialDeriv2_eq_deriv, partialDeriv2_eq_deriv]
  have h1 : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (c • f) (x + u • dirVec j)) t) =
      fun t ↦ c • deriv (fun u ↦ f (x + u • dirVec j)) t := by
    ext t; exact deriv_const_smul_field c (fun u ↦ f (x + u • dirVec j))
  rw [h1]
  exact deriv_const_smul_field c _

theorem partialDeriv2_const_mul {j : Fin 3} {f : Euclid3 → ℂ} {x : Euclid3} (c : ℂ) :
    partialDeriv2 j (fun y ↦ c * f y) x = c * partialDeriv2 j f x := by
  rw [partialDeriv2_eq_deriv, partialDeriv2_eq_deriv]
  have hconst_mul : ∀ g : ℝ → ℂ, ∀ t : ℝ,
      deriv (fun u ↦ c * g u) t = c * deriv g t := fun g t ↦ by
    by_cases hc : c = 0
    · subst hc; simp
    · by_cases hd : DifferentiableAt ℝ g t
      · exact (hd.hasDerivAt.const_mul c).deriv
      · have hnd : ¬ DifferentiableAt ℝ (fun u ↦ c * g u) t := fun h ↦ hd <| by
          simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]
  have h1 : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ c * f (x + u • dirVec j)) t) =
      fun t ↦ c * deriv (fun u ↦ f (x + u • dirVec j)) t := by
    ext t; exact hconst_mul (fun u ↦ f (x + u • dirVec j)) t
  rw [h1]
  exact hconst_mul (fun u ↦ deriv (fun v ↦ f (x + v • dirVec j)) u) 0

/-- Coordinate Laplacian `∇² f(x) = ∑_{j=1}^3 ∂_j² f(x)`. -/
def coordLaplacian (f : Euclid3 → F) (x : Euclid3) : F :=
  ∑ j : Fin 3, partialDeriv2 j f x

theorem coordLaplacian_def (f : Euclid3 → F) (x : Euclid3) :
    coordLaplacian f x = ∑ j : Fin 3, partialDeriv2 j f x := (rfl)

@[simp]
theorem coordLaplacian_zero (x : Euclid3) : coordLaplacian (0 : Euclid3 → F) x = 0 := by
  rw [coordLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [partialDeriv2_eq_deriv]
  simp

theorem coordLaplacian_eq_laplacian {f : Euclid3 → F} {x : Euclid3} (hf : ContDiffAt ℝ 2 f x) :
    coordLaplacian f x = Δ f x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd,
    coordLaplacian_def]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv2_eq_fderiv_fderiv hf

theorem coordLaplacian_add {f g : Euclid3 → F} {x : Euclid3}
    (hf : ∀ j : Fin 3, SecondPartialDifferentiableAt j f x)
    (hg : ∀ j : Fin 3, SecondPartialDifferentiableAt j g x) :
    coordLaplacian (f + g) x = coordLaplacian f x + coordLaplacian g x := by
  simp only [coordLaplacian_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv2_add (hf j) (hg j)

theorem coordLaplacian_sub {f g : Euclid3 → F} {x : Euclid3}
    (hf : ∀ j : Fin 3, SecondPartialDifferentiableAt j f x)
    (hg : ∀ j : Fin 3, SecondPartialDifferentiableAt j g x) :
    coordLaplacian (f - g) x = coordLaplacian f x - coordLaplacian g x := by
  simp only [coordLaplacian_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv2_sub (hf j) (hg j)

theorem coordLaplacian_smul (c : ℝ) (f : Euclid3 → F) (x : Euclid3) :
    coordLaplacian (c • f) x = c • coordLaplacian f x := by
  simp only [coordLaplacian_def, partialDeriv2_smul, Finset.smul_sum]

theorem coordLaplacian_const_mul (c : ℂ) (f : Euclid3 → ℂ) (x : Euclid3) :
    coordLaplacian (fun y ↦ c * f y) x = c * coordLaplacian f x := by
  simp only [coordLaplacian_def, partialDeriv2_const_mul, Finset.mul_sum]

end PartialDerivatives

section DividedDifferences

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order divided difference `g[0, η, 2η] = (g(0) - 2 g(η) + g(2η)) / (2η²)`. -/
def divDiff2 (g : ℝ → F) (η : ℝ) : F :=
  (2 * η ^ 2)⁻¹ • (g 0 - (2 : ℝ) • g η + g (2 * η))

theorem divDiff2_def (g : ℝ → F) (η : ℝ) :
    divDiff2 g η = (2 * η ^ 2)⁻¹ • (g 0 - (2 : ℝ) • g η + g (2 * η)) := (rfl)

theorem divDiff2_complex_eq (g : ℝ → ℂ) (η : ℝ) :
    divDiff2 g η = (g 0 - 2 * g η + g (2 * η)) / (2 * (η : ℂ) ^ 2) := by
  simp [divDiff2_def, Algebra.smul_def, div_eq_inv_mul]

/-- Coordinate second-order divided difference `f_j[x; 0, η, 2η]`. -/
def coordDivDiff2 (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) (η : ℝ) : F :=
  divDiff2 (fun t : ℝ ↦ f (x + t • dirVec j)) η

theorem coordDivDiff2_def (j : Fin 3) (f : Euclid3 → F) (x : Euclid3) (η : ℝ) :
    coordDivDiff2 j f x η = divDiff2 (fun t : ℝ ↦ f (x + t • dirVec j)) η := (rfl)

/-- Sum of coordinate second-order divided differences `f[x; 0, η, 2η] = ∑_j f_j[x; 0, η, 2η]`. -/
def laplacianDivDiff2 (f : Euclid3 → F) (x : Euclid3) (η : ℝ) : F :=
  ∑ j : Fin 3, coordDivDiff2 j f x η

theorem laplacianDivDiff2_def (f : Euclid3 → F) (x : Euclid3) (η : ℝ) :
    laplacianDivDiff2 f x η = ∑ j : Fin 3, coordDivDiff2 j f x η := (rfl)

end DividedDifferences

section HartreeFockObjects

/-- Coulomb kernel `h(x) = ‖x‖⁻¹` on `ℝ³`. -/
def coulombKernel (x : Euclid3) : ℝ := ‖x‖⁻¹

theorem coulombKernel_def (x : Euclid3) : coulombKernel x = ‖x‖⁻¹ := (rfl)

theorem coulombKernel_nonneg (x : Euclid3) : 0 ≤ coulombKernel x :=
  inv_nonneg.mpr (norm_nonneg x)

@[simp]
theorem coulombKernel_neg (x : Euclid3) : coulombKernel (-x) = coulombKernel x := by
  simp [coulombKernel_def]

theorem continuousAt_coulombKernel {x : Euclid3} (hx : x ≠ 0) :
    ContinuousAt coulombKernel x :=
  continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)

/-- Translated Coulomb kernel `h_c(x) = h(x - c) = ‖x - c‖⁻¹`. -/
def coulombKernelShift (c x : Euclid3) : ℝ := coulombKernel (x - c)

theorem coulombKernelShift_def (c x : Euclid3) :
    coulombKernelShift c x = coulombKernel (x - c) := (rfl)

theorem coulombKernelShift_nonneg (c x : Euclid3) : 0 ≤ coulombKernelShift c x :=
  coulombKernel_nonneg (x - c)

theorem continuousAt_coulombKernelShift {c x : Euclid3} (hx : x ≠ c) :
    ContinuousAt (coulombKernelShift c) x := by
  have heq : coulombKernelShift c = coulombKernel ∘ (fun y : Euclid3 ↦ y - c) := by
    ext y; exact coulombKernelShift_def c y
  rw [heq]
  have hc : ContinuousAt (fun y : Euclid3 ↦ y - c) x :=
    (continuous_id.sub continuous_const).continuousAt
  exact ContinuousAt.comp (f := fun y : Euclid3 ↦ y - c)
    (continuousAt_coulombKernel (sub_ne_zero.mpr hx)) hc

/-- Finite set of nuclear coordinates `{ξ₁, ..., ξ_n}`. -/
@[expose] def singularSet {n : ℕ} (ξ : Fin n → Euclid3) : Set Euclid3 := Set.range ξ

/-- Nonsingular domain `V = ℝ³ \ {ξ₁, ..., ξ_n}`. -/
@[expose] def nonsingularSet {n : ℕ} (ξ : Fin n → Euclid3) : Set Euclid3 := (Set.range ξ)ᶜ

theorem isClosed_singularSet {n : ℕ} (ξ : Fin n → Euclid3) : IsClosed (singularSet ξ) :=
  (Set.finite_range ξ).isClosed

theorem isOpen_nonsingularSet {n : ℕ} (ξ : Fin n → Euclid3) : IsOpen (nonsingularSet ξ) :=
  (isClosed_singularSet ξ).isOpen_compl

theorem ae_mem_nonsingularSet {n : ℕ} (ξ : Fin n → Euclid3) :
    ∀ᵐ x : Euclid3, x ∈ nonsingularSet ξ := by
  rw [ae_iff]
  simp only [nonsingularSet, Set.notMem_compl_iff]
  exact (Set.finite_range ξ).measure_zero volume

theorem nonsingularSet_dense {n : ℕ} (ξ : Fin n → Euclid3) : Dense (nonsingularSet ξ) := by
  refine Metric.dense_iff.2 fun x r hr ↦ ?_
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : Metric.ball x r ⊆ Set.range ξ := fun y hy ↦ by
    by_contra hy_not
    have hmem : y ∈ Metric.ball x r ∩ nonsingularSet ξ := ⟨hy, hy_not⟩
    rw [hne] at hmem
    exact hmem
  have hpos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr
  have hzero : volume (Metric.ball x r) = 0 :=
    measure_mono_null hsub ((Set.finite_range ξ).measure_zero volume)
  exact hpos.ne' hzero

/-- Exchange kernel `s_{a, c}(x) = ∫ ψ_c^*(s) ψ_a(s) h(x - s) ds`. -/
def exchangeKernel {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) (a c : Fin n) (x : Euclid3) : ℂ :=
  ((fun s : Euclid3 ↦ star (ψ c s) * ψ a s) ⋆[ContinuousLinearMap.mul ℝ ℂ]
    (fun s : Euclid3 ↦ (coulombKernel s : ℂ))) x

theorem exchangeKernel_def {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) (a c : Fin n) (x : Euclid3) :
    exchangeKernel ψ a c x =
      ∫ s : Euclid3, star (ψ c s) * ψ a s * (coulombKernel (x - s) : ℂ) := (rfl)

theorem exchangeKernel_diag_eq_real {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) (c : Fin n) (x : Euclid3) :
    exchangeKernel ψ c c x =
      (((∫ s : Euclid3, ‖ψ c s‖ ^ 2 * coulombKernel (x - s)) : ℝ) : ℂ) := by
  rw [exchangeKernel_def, ← Complex.ofRealCLM_apply]
  by_cases hint : Integrable (fun s : Euclid3 ↦ ‖ψ c s‖ ^ 2 * coulombKernel (x - s)) volume
  · rw [← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [Complex.conj_mul']
  · have hint_c : ¬ Integrable (fun s : Euclid3 ↦
        star (ψ c s) * ψ c s * (coulombKernel (x - s) : ℂ)) volume := by
      intro hc
      apply hint
      have hre : (fun s : Euclid3 ↦ ‖ψ c s‖ ^ 2 * coulombKernel (x - s)) =
          fun s ↦ (star (ψ c s) * ψ c s * (coulombKernel (x - s) : ℂ)).re := by
        ext s
        simp [Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hre]
      exact Complex.reCLM.integrable_comp hc
    rw [integral_undef hint, integral_undef hint_c, map_zero]

/-- Nuclear potential `p(x) = 2 ∑_{j=1}^n Z_j h(x - ξ_j)`. -/
def nuclearPotential {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3) (x : Euclid3) : ℝ :=
  2 * ∑ j : Fin n, Z j * coulombKernelShift (ξ j) x

theorem nuclearPotential_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3) (x : Euclid3) :
    nuclearPotential Z ξ x = 2 * ∑ j : Fin n, Z j * coulombKernelShift (ξ j) x := (rfl)

theorem continuousOn_nuclearPotential {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3) :
    ContinuousOn (nuclearPotential Z ξ) (nonsingularSet ξ) := by
  intro x hx
  have heq : nuclearPotential Z ξ = fun y ↦ 2 * ∑ j : Fin n, Z j * coulombKernelShift (ξ j) y := by
    ext y; exact nuclearPotential_def Z ξ y
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      ContinuousAt (fun y : Euclid3 ↦ ∑ j ∈ s, Z j * coulombKernelShift (ξ j) y) x := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using continuousAt_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuousAt_const.mul (continuousAt_coulombKernelShift fun hxa ↦
        hx ⟨a, hxa.symm⟩)).add ih
  exact (continuousAt_const.mul (hsum Finset.univ)).continuousWithinAt

/-- Coulomb direct potential `q(x) = 4 ∑_{c=1}^n s_{c, c}(x)`. -/
def coulombPotential {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  4 * ∑ c : Fin n, exchangeKernel ψ c c x

theorem coulombPotential_def {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) (x : Euclid3) :
    coulombPotential ψ x = 4 * ∑ c : Fin n, exchangeKernel ψ c c x := (rfl)

/-- Standing hypotheses on closed-shell spin orbitals (`f.tex` Section 1): continuous on `ℝ³`,
pointwise bounded by `1`, in `L²(ℝ³)`, and orthonormal in `L²(ℝ³)`. -/
def IsClosedShellOrbitals {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) : Prop :=
  (∀ a : Fin n, Continuous (ψ a)) ∧
    (∀ a : Fin n, ∀ x : Euclid3, ‖ψ a x‖ ≤ 1) ∧
    (∀ a : Fin n, MemLp (ψ a) 2 volume) ∧
    (∀ a b : Fin n, ∫ x : Euclid3, star (ψ a x) * ψ b x = if a = b then (1 : ℂ) else 0)

theorem isClosedShellOrbitals_def {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) :
    IsClosedShellOrbitals ψ =
      ((∀ a : Fin n, Continuous (ψ a)) ∧
        (∀ a : Fin n, ∀ x : Euclid3, ‖ψ a x‖ ≤ 1) ∧
        (∀ a : Fin n, MemLp (ψ a) 2 volume) ∧
        (∀ a b : Fin n, ∫ x : Euclid3, star (ψ a x) * ψ b x = if a = b then (1 : ℂ) else 0)) :=
  (rfl)

@[simp]
theorem isClosedShellOrbitals_iff {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) :
    IsClosedShellOrbitals ψ ↔
      (∀ a : Fin n, Continuous (ψ a)) ∧
        (∀ a : Fin n, ∀ x : Euclid3, ‖ψ a x‖ ≤ 1) ∧
        (∀ a : Fin n, MemLp (ψ a) 2 volume) ∧
        (∀ a b : Fin n, ∫ x : Euclid3, star (ψ a x) * ψ b x = if a = b then (1 : ℂ) else 0) :=
  Iff.rfl

/-- Closed-shell Hartree–Fock eigenvalue equations `\eqref{eq1}` on `V = nonsingularSet ξ`. -/
def IsHartreeFockEq {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) : Prop :=
  ∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
    -(1 / 2 : ℂ) * coordLaplacian (ψ a) x -
      (∑ j : Fin n, (Z j : ℂ) * (coulombKernelShift (ξ j) x : ℂ)) * ψ a x +
      2 * (∑ c : Fin n, exchangeKernel ψ c c x) * ψ a x -
      ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x = (ε a : ℂ) * ψ a x

theorem isHartreeFockEq_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) :
    IsHartreeFockEq Z ξ ψ ε =
      (∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
        -(1 / 2 : ℂ) * coordLaplacian (ψ a) x -
          (∑ j : Fin n, (Z j : ℂ) * (coulombKernelShift (ξ j) x : ℂ)) * ψ a x +
          2 * (∑ c : Fin n, exchangeKernel ψ c c x) * ψ a x -
          ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x = (ε a : ℂ) * ψ a x) := (rfl)

@[simp]
theorem isHartreeFockEq_iff {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) :
    IsHartreeFockEq Z ξ ψ ε ↔
      ∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
        -(1 / 2 : ℂ) * coordLaplacian (ψ a) x -
          (∑ j : Fin n, (Z j : ℂ) * (coulombKernelShift (ξ j) x : ℂ)) * ψ a x +
          2 * (∑ c : Fin n, exchangeKernel ψ c c x) * ψ a x -
          ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x = (ε a : ℂ) * ψ a x := Iff.rfl

/-- Corrected equivalent form of `\eqref{eq2}` with `- 2 * ε_a` obtained by multiplying
`\eqref{eq1}` by `-2`. -/
def IsReducedHartreeFockEq {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) : Prop :=
  ∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
    coordLaplacian (ψ a) x =
      (coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - 2 * (ε a : ℂ)) * ψ a x -
        2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x

theorem isReducedHartreeFockEq_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) :
    IsReducedHartreeFockEq Z ξ ψ ε =
      (∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
        coordLaplacian (ψ a) x =
          (coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - 2 * (ε a : ℂ)) * ψ a x -
            2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x) := (rfl)

@[simp]
theorem isReducedHartreeFockEq_iff {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) :
    IsReducedHartreeFockEq Z ξ ψ ε ↔
      ∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
        coordLaplacian (ψ a) x =
          (coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - 2 * (ε a : ℂ)) * ψ a x -
            2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x := Iff.rfl

/-- Equivalence of `\eqref{eq1}` (`IsHartreeFockEq`) and the corrected `\eqref{eq2}`
(`IsReducedHartreeFockEq`). -/
theorem isHartreeFockEq_iff_isReducedHartreeFockEq {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) :
    IsHartreeFockEq Z ξ ψ ε ↔ IsReducedHartreeFockEq Z ξ ψ ε := by
  refine forall₂_congr fun a x ↦ imp_congr_right fun _ ↦ ?_
  rw [coulombPotential_def, nuclearPotential_def]
  push_cast
  constructor <;> intro h
  · have hmul := congrArg (-2 * ·) h
    linear_combination hmul
  · have hmul := congrArg (-(1 / 2 : ℂ) * ·) h
    linear_combination hmul

/-- Literal printed form of Eq. (2) in `f.tex:212` (missing factor of `2` on `ε_a`),
recorded for discrepancy proofs. -/
def IsPaperReducedHartreeFockEq {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) : Prop :=
  ∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
    coordLaplacian (ψ a) x =
      (coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - (ε a : ℂ)) * ψ a x -
        2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x

theorem isPaperReducedHartreeFockEq_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) :
    IsPaperReducedHartreeFockEq Z ξ ψ ε =
      (∀ a : Fin n, ∀ x ∈ nonsingularSet ξ,
        coordLaplacian (ψ a) x =
          (coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - (ε a : ℂ)) * ψ a x -
            2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x) := (rfl)

end HartreeFockObjects

end Papers.arxiv_2408_07708
