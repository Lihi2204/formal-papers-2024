module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08714.DynamicRadonInversion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discretized Dynamic Filtered Backprojection and Phantom Motion Verification

This module formalizes under standard Lean axioms the discretized two-stage dynamic filtered
backprojection algorithm (sinogram discrete convolution followed by piecewise-linearly interpolated
dynamic backprojection) from Section 2.3 of `arXiv:2403.08714v1`, together with unconditional
verification of all single-covering dynamic Radon inversion hypotheses on both the non-rigid
horizontal-stretch phantom and the static/pure-shift phantom from Section 3.1.

## Main declarations

- `Papers.arxiv_2403_08714.discreteAngle`, `Papers.arxiv_2403_08714.discretePixelCoord`,
  `Papers.arxiv_2403_08714.discreteConvProfile`, `Papers.arxiv_2403_08714.discreteInterpIndex`,
  `Papers.arxiv_2403_08714.discreteInterpWeight`, `Papers.arxiv_2403_08714.discreteInterpEval`,
  `Papers.arxiv_2403_08714.discreteInterpBackproj`,
  `Papers.arxiv_2403_08714.discreteDynamicFBP`: discrete scan angles, pixel coordinates, sinogram
  convolution, linear interpolation index and `Int.fract` weight, exact affine reproduction
  (`discreteInterp_affine_exact`, `discreteInterpBackproj_affine_exact`), and two-stage discretized
  dynamic FBP with linearity (`discreteDynamicFBP_add_data`, `discreteDynamicFBP_const_mul_data`).
- `Papers.arxiv_2403_08714.continuousStretchMatrix`,
  `Papers.arxiv_2403_08714.continuousStretchMatrix_eq_syntheticStretchMatrix`,
  `Papers.arxiv_2403_08714.angularWronskian_continuousStretchMatrix_pos`,
  `Papers.arxiv_2403_08714.injOn_deformedPolarMap_continuousStretchMatrix`,
  `Papers.arxiv_2403_08714.volume_compl_image_deformedPolarMap_continuousStretchMatrix`,
  `Papers.arxiv_2403_08714.dynamicFBPRec_continuousStretchMatrix_eq_integral`,
  `Papers.arxiv_2403_08714.dynamicFBPRec_static_shift_eq_integral`: continuous horizontal-stretch
  phantom matching `syntheticStretchMatrix`, unconditional verification of smoothness, positive
  determinant, positive angular Wronskian, global injectivity, and full-measure image of
  `deformedPolarMap`, and unconditional mollified dynamic FBP recovery on both stretch and
  static/pure-shift motions.

## Source correspondence

From `SWM_arxiv.tex` (`arXiv:2403.08714v1`):
- Section 2.3 (lines 2629--2664, Listing 2): `discreteAngle`,
  `discretePixelCoord`, `discreteConvProfile`, `discreteInterpIndex`, `discreteInterpWeight`,
  `discreteInterpWeight_eq_fract`, `discreteInterp_affine_exact`, `discreteInterpBackproj`,
  `discreteInterpBackproj_affine_exact`, `discreteDynamicFBP`.
- Section 3.1 (lines 2681--2699): `continuousStretchMatrix`,
  `continuousStretchMatrix_eq_syntheticStretchMatrix`, `contDiff_continuousStretchMatrix_entry`,
  `angularWronskian_continuousStretchMatrix_pos`, `injOn_deformedPolarMap_continuousStretchMatrix`,
  `volume_compl_image_deformedPolarMap_continuousStretchMatrix`,
  `dynamicFBPRec_continuousStretchMatrix_eq_integral`,
  `dynamicFBPRec_static_shift_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08714

open MeasureTheory Filter Set
open scoped ENNReal Matrix Topology

/-! ### Discretized Dynamic Filtered Backprojection Algorithm & Phantom Motion Verification -/

section DiscretizedFBPAndPhantoms

/-- Discrete scan angle $\varphi_j = 2\pi j / M$ for projection index $j \in \mathbb{N}$ and
$M \in \mathbb{N}$ total angles. -/
noncomputable def discreteAngle (M j : ℕ) : ℝ :=
  (j : ℝ) * (2 * Real.pi / (M : ℝ))

lemma discreteAngle_def (M j : ℕ) :
    discreteAngle M j = (j : ℝ) * (2 * Real.pi / (M : ℝ)) := rfl

@[simp, grind =]
theorem discreteAngle_zero (M : ℕ) : discreteAngle M 0 = 0 := by simp [discreteAngle]

theorem discreteAngle_mono {M j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    discreteAngle M j₁ ≤ discreteAngle M j₂ := by
  rw [discreteAngle, discreteAngle]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

/-- Pixel spatial coordinate $x_k = x_{\min} + k\,\Delta x$ on a grid with spacing $\Delta x$. -/
def discretePixelCoord (xMin dx : ℝ) (k : ℕ) : ℝ :=
  xMin + (k : ℝ) * dx

lemma discretePixelCoord_def (xMin dx : ℝ) (k : ℕ) :
    discretePixelCoord xMin dx k = xMin + (k : ℝ) * dx := rfl

@[simp, grind =]
theorem discretePixelCoord_zero (xMin dx : ℝ) : discretePixelCoord xMin dx 0 = xMin := by
  simp [discretePixelCoord]

/-- Discretized filtered sinogram profile
$v_i(j) = \Delta s \sum_{n=0}^{N_s - 1} g(j, n)\,\psi_0(j, n - i)$ via discrete convolution at
angle index $j$ and detector sample index $i$. -/
def discreteConvProfile (Ns : ℕ) (Δs : ℝ) (g : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ)
    (j : ℕ) (i : ℤ) : ℝ :=
  Δs * ∑ n ∈ Finset.range Ns, g j n * ψ₀ j ((n : ℤ) - i)

lemma discreteConvProfile_def (Ns : ℕ) (Δs : ℝ) (g : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ)
    (j : ℕ) (i : ℤ) :
    discreteConvProfile Ns Δs g ψ₀ j i =
      Δs * ∑ n ∈ Finset.range Ns, g j n * ψ₀ j ((n : ℤ) - i) := rfl

@[simp, grind =]
theorem discreteConvProfile_zero_data (Ns : ℕ) (Δs : ℝ) (ψ₀ : ℕ → ℤ → ℝ) (j : ℕ) (i : ℤ) :
    discreteConvProfile Ns Δs (fun _ _ ↦ 0) ψ₀ j i = 0 := by
  simp [discreteConvProfile]

theorem discreteConvProfile_add (Ns : ℕ) (Δs : ℝ) (g₁ g₂ : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ)
    (j : ℕ) (i : ℤ) :
    discreteConvProfile Ns Δs (fun a b ↦ g₁ a b + g₂ a b) ψ₀ j i =
      discreteConvProfile Ns Δs g₁ ψ₀ j i + discreteConvProfile Ns Δs g₂ ψ₀ j i := by
  simp only [discreteConvProfile, add_mul, Finset.sum_add_distrib, mul_add]

theorem discreteConvProfile_const_mul (Ns : ℕ) (Δs c : ℝ) (g : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ)
    (j : ℕ) (i : ℤ) :
    discreteConvProfile Ns Δs (fun a b ↦ c * g a b) ψ₀ j i =
      c * discreteConvProfile Ns Δs g ψ₀ j i := by
  simp only [discreteConvProfile, mul_assoc, ← Finset.mul_sum]
  ring

/-- Floor detector index $k = \lfloor (s - s_0) / \Delta s \rfloor$ for linear interpolation on
uniform detector grid $s_n = s_0 + n\,\Delta s$. -/
noncomputable def discreteInterpIndex (s₀ Δs s : ℝ) : ℤ :=
  Int.floor ((s - s₀) / Δs)

lemma discreteInterpIndex_def (s₀ Δs s : ℝ) :
    discreteInterpIndex s₀ Δs s = Int.floor ((s - s₀) / Δs) := rfl

/-- Linear interpolation fraction weight
$\alpha = (s - (s_0 + k\,\Delta s)) / \Delta s \in [0, 1)$ relative to $k = \lfloor (s - s_0) /
\Delta s \rfloor$. -/
noncomputable def discreteInterpWeight (s₀ Δs s : ℝ) : ℝ :=
  (s - (s₀ + (discreteInterpIndex s₀ Δs s : ℝ) * Δs)) / Δs

lemma discreteInterpWeight_def (s₀ Δs s : ℝ) :
    discreteInterpWeight s₀ Δs s =
      (s - (s₀ + (discreteInterpIndex s₀ Δs s : ℝ) * Δs)) / Δs := rfl

/-- Exact equality `discreteInterpWeight s₀ Δs s = Int.fract ((s - s₀) / Δs)` when $\Delta s \neq
0$, guaranteeing $0 \le \alpha < 1$. -/
theorem discreteInterpWeight_eq_fract {s₀ Δs : ℝ} (hΔs : Δs ≠ 0) (s : ℝ) :
    discreteInterpWeight s₀ Δs s = Int.fract ((s - s₀) / Δs) := by
  rw [discreteInterpWeight_def, discreteInterpIndex_def]
  change (s - (s₀ + (⌊(s - s₀) / Δs⌋ : ℝ) * Δs)) / Δs = (s - s₀) / Δs - (⌊(s - s₀) / Δs⌋ : ℝ)
  field_simp [hΔs]; ring

theorem discreteInterpWeight_mem_Ico {s₀ Δs : ℝ} (hΔs : Δs ≠ 0) (s : ℝ) :
    discreteInterpWeight s₀ Δs s ∈ Set.Ico (0 : ℝ) 1 := by
  rw [discreteInterpWeight_eq_fract hΔs s]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Piecewise-linear interpolation $(1 - \alpha) v(k) + \alpha v(k + 1)$ of a discrete profile $v :
\mathbb{Z} \to \mathbb{R}$ at continuous detector position $s$. -/
noncomputable def discreteInterpEval (v : ℤ → ℝ) (s₀ Δs s : ℝ) : ℝ :=
  let k := discreteInterpIndex s₀ Δs s
  let α := discreteInterpWeight s₀ Δs s
  (1 - α) * v k + α * v (k + 1)

lemma discreteInterpEval_def (v : ℤ → ℝ) (s₀ Δs s : ℝ) :
    discreteInterpEval v s₀ Δs s =
      (1 - discreteInterpWeight s₀ Δs s) * v (discreteInterpIndex s₀ Δs s) +
        discreteInterpWeight s₀ Δs s * v (discreteInterpIndex s₀ Δs s + 1) := rfl

/-- Exact reproduction of affine functions $v(k) = a (s_0 + k\,\Delta s) + d$ by
`discreteInterpEval` when $\Delta s \neq 0$. -/
theorem discreteInterp_affine_exact {a d s₀ Δs : ℝ} (hΔs : Δs ≠ 0) (s : ℝ) :
    discreteInterpEval (fun k : ℤ ↦ a * (s₀ + (k : ℝ) * Δs) + d) s₀ Δs s = a * s + d := by
  rw [discreteInterpEval_def, discreteInterpWeight_eq_fract hΔs s, discreteInterpIndex_def]
  set u : ℝ := (s - s₀) / Δs
  have hfract : Int.fract u = u - (Int.floor u : ℝ) := rfl
  have hs : s = s₀ + u * Δs := by dsimp [u]; field_simp [hΔs]; ring
  rw [hfract, hs]
  push_cast
  ring

/-- Discretized linearly interpolated dynamic backprojection
$\Delta \varphi \sum_{j=0}^{M-1} \mathrm{interp}\!\left(v_j,\,
(C(\varphi_j)^{-1} x)^\top \theta(\varphi_j)\right)$. -/
noncomputable def discreteInterpBackproj (M : ℕ) (Δφ s₀ Δs : ℝ)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℕ → ℤ → ℝ) (x : ℝ × ℝ) : ℝ :=
  Δφ * ∑ j ∈ Finset.range M,
    discreteInterpEval (v j) s₀ Δs (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))

lemma discreteInterpBackproj_def (M : ℕ) (Δφ s₀ Δs : ℝ) (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (v : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteInterpBackproj M Δφ s₀ Δs C v x =
      Δφ * ∑ j ∈ Finset.range M,
        discreteInterpEval (v j) s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) := rfl

@[simp, grind =]
theorem discreteInterpBackproj_zero (M : ℕ) (Δφ s₀ Δs : ℝ) (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) :
    discreteInterpBackproj M Δφ s₀ Δs C (fun _ _ ↦ 0) x = 0 := by
  simp [discreteInterpBackproj, discreteInterpEval]

theorem discreteInterpBackproj_add (M : ℕ) (Δφ s₀ Δs : ℝ) (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteInterpBackproj M Δφ s₀ Δs C (fun j k ↦ v₁ j k + v₂ j k) x =
      discreteInterpBackproj M Δφ s₀ Δs C v₁ x + discreteInterpBackproj M Δφ s₀ Δs C v₂ x := by
  simp only [discreteInterpBackproj, discreteInterpEval]
  have hpt : ∀ j ∈ Finset.range M,
      (1 - discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) *
          (v₁ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) +
          v₂ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)))) +
        discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) *
          (v₁ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) + 1) +
          v₂ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) + 1)) =
      ((1 - discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) *
          v₁ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) +
        discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) *
          v₁ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) + 1)) +
      ((1 - discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) *
          v₂ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) +
        discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) *
          v₂ j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) + 1)) := fun j _ ↦ by
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, mul_add]

theorem discreteInterpBackproj_const_mul (M : ℕ) (Δφ s₀ Δs c : ℝ)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteInterpBackproj M Δφ s₀ Δs C (fun j k ↦ c * v j k) x =
      c * discreteInterpBackproj M Δφ s₀ Δs C v x := by
  simp only [discreteInterpBackproj, discreteInterpEval]
  have hpt : ∀ j ∈ Finset.range M,
      (1 - discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) *
          (c * v j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)))) +
        discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) *
          (c * v j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) + 1)) =
      c * ((1 - discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) *
          v j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j))) +
        discreteInterpWeight s₀ Δs
          (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) *
          v j (discreteInterpIndex s₀ Δs
            (linearInvProj (C (discreteAngle M j)) x (discreteAngle M j)) + 1)) := fun j _ ↦ by
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  ring

/-- Exact reproduction of angle-dependent affine detector profiles
$v_j(k) = a_j (s_0 + k\,\Delta s) + d_j$ by `discreteInterpBackproj`. -/
theorem discreteInterpBackproj_affine_exact (M : ℕ) (Δφ s₀ : ℝ) {Δs : ℝ} (hΔs : Δs ≠ 0)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a d : ℕ → ℝ) (x : ℝ × ℝ) :
    discreteInterpBackproj M Δφ s₀ Δs C
        (fun j k ↦ a j * (s₀ + (k : ℝ) * Δs) + d j) x =
      Δφ * ∑ j ∈ Finset.range M,
        (a j * linearInvProj (C (discreteAngle M j)) x (discreteAngle M j) + d j) := by
  rw [discreteInterpBackproj_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact discreteInterp_affine_exact hΔs _

/-- Full two-stage discretized dynamic filtered backprojection algorithm: discrete sinogram
convolution followed by linearly interpolated dynamic backprojection. -/
noncomputable def discreteDynamicFBP (M Ns : ℕ) (Δφ s₀ Δs : ℝ)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (g : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ) (x : ℝ × ℝ) : ℝ :=
  discreteInterpBackproj M Δφ s₀ Δs C (discreteConvProfile Ns Δs g ψ₀) x

lemma discreteDynamicFBP_def (M Ns : ℕ) (Δφ s₀ Δs : ℝ) (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (g : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteDynamicFBP M Ns Δφ s₀ Δs C g ψ₀ x =
      discreteInterpBackproj M Δφ s₀ Δs C (discreteConvProfile Ns Δs g ψ₀) x := rfl

@[simp, grind =]
theorem discreteDynamicFBP_zero_data (M Ns : ℕ) (Δφ s₀ Δs : ℝ)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ψ₀ : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteDynamicFBP M Ns Δφ s₀ Δs C (fun _ _ ↦ 0) ψ₀ x = 0 := by
  rw [discreteDynamicFBP_def]
  have hz : discreteConvProfile Ns Δs (fun _ _ ↦ 0) ψ₀ = fun _ _ ↦ 0 := by
    ext j i; exact discreteConvProfile_zero_data Ns Δs ψ₀ j i
  rw [hz, discreteInterpBackproj_zero]

theorem discreteDynamicFBP_add_data (M Ns : ℕ) (Δφ s₀ Δs : ℝ)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (g₁ g₂ : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteDynamicFBP M Ns Δφ s₀ Δs C (fun j n ↦ g₁ j n + g₂ j n) ψ₀ x =
      discreteDynamicFBP M Ns Δφ s₀ Δs C g₁ ψ₀ x +
        discreteDynamicFBP M Ns Δφ s₀ Δs C g₂ ψ₀ x := by
  rw [discreteDynamicFBP_def]
  have hadd : discreteConvProfile Ns Δs (fun j n ↦ g₁ j n + g₂ j n) ψ₀ =
      fun j i ↦ discreteConvProfile Ns Δs g₁ ψ₀ j i + discreteConvProfile Ns Δs g₂ ψ₀ j i := by
    ext j i; exact discreteConvProfile_add Ns Δs g₁ g₂ ψ₀ j i
  rw [hadd, discreteInterpBackproj_add]; rfl

theorem discreteDynamicFBP_const_mul_data (M Ns : ℕ) (Δφ s₀ Δs c : ℝ)
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (g : ℕ → ℕ → ℝ) (ψ₀ : ℕ → ℤ → ℝ) (x : ℝ × ℝ) :
    discreteDynamicFBP M Ns Δφ s₀ Δs C (fun j n ↦ c * g j n) ψ₀ x =
      c * discreteDynamicFBP M Ns Δφ s₀ Δs C g ψ₀ x := by
  rw [discreteDynamicFBP_def]
  have hmul : discreteConvProfile Ns Δs (fun j n ↦ c * g j n) ψ₀ =
      fun j i ↦ c * discreteConvProfile Ns Δs g ψ₀ j i := by
    ext j i; exact discreteConvProfile_const_mul Ns Δs c g ψ₀ j i
  rw [hmul, discreteInterpBackproj_const_mul]; rfl

/-- Continuous-angle horizontal stretch phantom trajectory
$C_{\mathrm{stretch}}(\varphi) = \mathrm{diag}(1 + \varphi / (2\pi), 1)$ matching the discrete
horizontal-stretch phantom `syntheticStretchMatrix` at every scan angle $\varphi_j = 2\pi j / M$.
-/
noncomputable def continuousStretchMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 + φ / (2 * Real.pi), 1]

lemma continuousStretchMatrix_def (φ : ℝ) :
    continuousStretchMatrix φ = Matrix.diagonal ![1 + φ / (2 * Real.pi), 1] := rfl

@[simp, grind =] theorem continuousStretchMatrix_zero_zero (φ : ℝ) :
    continuousStretchMatrix φ 0 0 = 1 + φ / (2 * Real.pi) := rfl
@[simp, grind =] theorem continuousStretchMatrix_zero_one (φ : ℝ) :
    continuousStretchMatrix φ 0 1 = 0 := rfl
@[simp, grind =] theorem continuousStretchMatrix_one_zero (φ : ℝ) :
    continuousStretchMatrix φ 1 0 = 0 := rfl
@[simp, grind =] theorem continuousStretchMatrix_one_one (φ : ℝ) :
    continuousStretchMatrix φ 1 1 = 1 := rfl

/-- Exact match between `continuousStretchMatrix` at $\varphi_j = 2\pi j / (N - 1)$ and the
discrete-step `syntheticStretchMatrix N j`. -/
theorem continuousStretchMatrix_eq_syntheticStretchMatrix {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    continuousStretchMatrix ((j : ℝ) * (2 * Real.pi / ((N : ℝ) - 1))) =
      syntheticStretchMatrix N j := by
  ext i k
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  fin_cases i <;> fin_cases k
  · change 1 + (j : ℝ) * (2 * Real.pi / ((N : ℝ) - 1)) / (2 * Real.pi) =
      1 + (j : ℝ) / ((N : ℝ) - 1) * (2 - 1)
    field_simp [h2pi, hN1]; ring
  · simp [syntheticStretchMatrix_def, constSpeedMatrix_apply]
  · simp [syntheticStretchMatrix_def, constSpeedMatrix_apply]
  · simp [syntheticStretchMatrix_def, constSpeedMatrix_apply]

theorem contDiff_continuousStretchMatrix_entry (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun φ : ℝ ↦ continuousStretchMatrix φ i j) := by
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ ⊤ (fun φ : ℝ ↦ 1 + φ / (2 * Real.pi)); fun_prop
  · change ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)); fun_prop
  · change ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)); fun_prop
  · change ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)); fun_prop

@[simp, grind =]
theorem det_continuousStretchMatrix (φ : ℝ) :
    (continuousStretchMatrix φ).det = 1 + φ / (2 * Real.pi) := by
  rw [Matrix.det_fin_two]; simp

theorem det_continuousStretchMatrix_pos {φ : ℝ} (hφ : 0 ≤ φ) :
    0 < (continuousStretchMatrix φ).det := by
  rw [det_continuousStretchMatrix]
  have hdiv : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφ Real.two_pi_pos.le
  linarith

/-- Deformed ray normal $C_{\theta(\varphi)}^{-*} \theta(\varphi)$ for `continuousStretchMatrix`. -/
@[grind =]
theorem invTransposeTheta_continuousStretchMatrix (φ : ℝ) :
    invTransposeTheta (continuousStretchMatrix φ) φ =
      (Real.cos φ / (1 + φ / (2 * Real.pi)), Real.sin φ) := by
  rw [invTransposeTheta_eq_cramer, det_continuousStretchMatrix]
  by_cases h : 1 + φ / (2 * Real.pi) = 0
  · ext
    · simp [h]
    · simp only [continuousStretchMatrix_zero_one, continuousStretchMatrix_zero_zero, neg_zero,
        zero_mul, zero_add]
      rw [h, div_zero]
      have hphi : φ = -(2 * Real.pi) := by
        have h1 : φ / (2 * Real.pi) = -1 := by linarith
        calc
          φ = (φ / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ φ Real.two_pi_pos.ne').symm
          _ = -1 * (2 * Real.pi) := by rw [h1]
          _ = -(2 * Real.pi) := by ring
      rw [hphi, Real.sin_neg, Real.sin_two_pi, neg_zero]
  · ext
    · simp
    · simp only [continuousStretchMatrix_zero_one, continuousStretchMatrix_zero_zero, neg_zero,
        zero_mul, zero_add]
      exact mul_div_cancel_left₀ (Real.sin φ) h

/-- Exact positive angular Wronskian $h(\varphi) > 0$ for `continuousStretchMatrix` on $[0, 2\pi]$,
proving the non-rigid deformation has strictly monotone deformed ray normal angle. -/
theorem angularWronskian_continuousStretchMatrix_pos {φ : ℝ}
    (hφ : φ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    0 < angularWronskian continuousStretchMatrix φ := by
  let a : ℝ → ℝ := fun ψ ↦ 1 + ψ / (2 * Real.pi)
  have ha_pos : 0 < a φ := by
    dsimp [a]; have : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφ.1 Real.two_pi_pos.le; linarith
  have ha_deriv : HasDerivAt a (1 / (2 * Real.pi)) φ := by
    change HasDerivAt (fun ψ : ℝ ↦ 1 + ψ / (2 * Real.pi)) (1 / (2 * Real.pi)) φ
    have hd := ((hasDerivAt_id' φ).div_const (2 * Real.pi)).const_add 1
    simpa [one_div] using hd
  have hf₁ : (fun ψ ↦ (invTransposeTheta (continuousStretchMatrix ψ) ψ).1) =
      fun ψ ↦ Real.cos ψ / a ψ := by
    ext ψ; exact congr_arg Prod.fst (invTransposeTheta_continuousStretchMatrix ψ)
  have hf₂ : (fun ψ ↦ (invTransposeTheta (continuousStretchMatrix ψ) ψ).2) = Real.sin := by
    ext ψ; exact congr_arg Prod.snd (invTransposeTheta_continuousStretchMatrix ψ)
  have hd₁ : HasDerivAt (fun ψ ↦ (invTransposeTheta (continuousStretchMatrix ψ) ψ).1)
      ((-Real.sin φ * a φ - Real.cos φ * (1 / (2 * Real.pi))) / a φ ^ 2) φ := by
    rw [hf₁]; exact (Real.hasDerivAt_cos φ).div ha_deriv ha_pos.ne'
  have hd₂ : HasDerivAt (fun ψ ↦ (invTransposeTheta (continuousStretchMatrix ψ) ψ).2)
      (Real.cos φ) φ := by
    rw [hf₂]; exact Real.hasDerivAt_sin φ
  rw [angularWronskian_eq_of_hasDerivAt hd₁ hd₂, invTransposeTheta_continuousStretchMatrix]
  change (Real.cos φ / a φ) * Real.cos φ -
      Real.sin φ * ((-Real.sin φ * a φ - Real.cos φ * (1 / (2 * Real.pi))) / a φ ^ 2) > 0
  have hnum : a φ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
      Real.sin φ * Real.cos φ * (1 / (2 * Real.pi)) > 0 := by
    rw [Real.cos_sq_add_sin_sq, mul_one]
    have hsc : -1 ≤ Real.sin φ * Real.cos φ := by
      nlinarith [sq_nonneg (Real.sin φ + Real.cos φ), Real.sin_sq_add_cos_sq φ]
    have hpi : (1 : ℝ) / (2 * Real.pi) < 1 / 2 := by
      have : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
      exact one_div_lt_one_div_of_lt zero_lt_two this
    have hprod : -(1 / 2 : ℝ) < Real.sin φ * Real.cos φ * (1 / (2 * Real.pi)) := by
      have hnonneg : 0 ≤ 1 / (2 * Real.pi) := by positivity
      have h1 : -(1 * (1 / (2 * Real.pi))) ≤ Real.sin φ * Real.cos φ * (1 / (2 * Real.pi)) := by
        nlinarith
      linarith
    have ha1 : 1 ≤ a φ := by
      dsimp [a]; have : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφ.1 Real.two_pi_pos.le; linarith
    linarith
  have hval : (Real.cos φ / a φ) * Real.cos φ -
      Real.sin φ * ((-Real.sin φ * a φ - Real.cos φ * (1 / (2 * Real.pi))) / a φ ^ 2) =
      (a φ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
        Real.sin φ * Real.cos φ * (1 / (2 * Real.pi))) / a φ ^ 2 := by
    field_simp [ha_pos.ne']; ring
  rw [hval]
  exact div_pos hnum (sq_pos_of_pos ha_pos)

private lemma continuousStretchMatrix_u₁_eq_zero_iff {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Real.cos φ / (1 + φ / (2 * Real.pi)) = 0 ↔ φ = Real.pi / 2 ∨ φ = 3 * Real.pi / 2 := by
  have ha_pos : 0 < 1 + φ / (2 * Real.pi) := by
    have : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφ.1.le Real.two_pi_pos.le; linarith
  rw [div_eq_zero_iff, or_iff_left ha_pos.ne']
  constructor
  · intro hcos
    rcases le_total φ Real.pi with hle | hge
    · left
      have hmem1 : φ ∈ Icc (0 : ℝ) Real.pi := ⟨hφ.1.le, hle⟩
      have hmem2 : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      exact Real.strictAntiOn_cos.injOn hmem1 hmem2 (hcos.trans Real.cos_pi_div_two.symm)
    · right
      have hmem1 : Real.pi - (φ - Real.pi) ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [hφ.2], by linarith⟩
      have hmem2 : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hcos_eq : Real.cos (Real.pi - (φ - Real.pi)) = Real.cos (Real.pi / 2) := by
        rw [show Real.pi - (φ - Real.pi) = 2 * Real.pi - φ by ring, Real.cos_two_pi_sub, hcos,
          Real.cos_pi_div_two]
      have hinj := Real.strictAntiOn_cos.injOn hmem1 hmem2 hcos_eq
      linarith
  · rintro (rfl | rfl)
    · exact Real.cos_pi_div_two
    · rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]

private lemma stretchRayParam_ratio_deriv_pos {φ : ℝ}
    (ha : 1 / 2 < 1 + φ / (2 * Real.pi)) (hcos : Real.cos φ ≠ 0) :
    HasDerivAt (fun ψ : ℝ ↦ Real.sin ψ * (1 + ψ / (2 * Real.pi)) / Real.cos ψ)
      (((Real.cos φ * (1 + φ / (2 * Real.pi)) + Real.sin φ * (1 / (2 * Real.pi))) * Real.cos φ -
        Real.sin φ * (1 + φ / (2 * Real.pi)) * (-Real.sin φ)) / Real.cos φ ^ 2) φ ∧
      0 < ((Real.cos φ * (1 + φ / (2 * Real.pi)) + Real.sin φ * (1 / (2 * Real.pi))) * Real.cos φ -
        Real.sin φ * (1 + φ / (2 * Real.pi)) * (-Real.sin φ)) / Real.cos φ ^ 2 := by
  have ha_d : HasDerivAt (fun ψ : ℝ ↦ 1 + ψ / (2 * Real.pi)) (1 / (2 * Real.pi)) φ := by
    have hd := ((hasDerivAt_id' φ).div_const (2 * Real.pi)).const_add 1
    simpa [one_div] using hd
  have hnum_d := (Real.hasDerivAt_sin φ).mul ha_d
  have hq_d := hnum_d.div (Real.hasDerivAt_cos φ) hcos
  have hsc : -(1 / 2 : ℝ) < Real.sin φ * Real.cos φ * (1 / (2 * Real.pi)) := by
    have h1 : -1 ≤ Real.sin φ * Real.cos φ := by
      nlinarith [sq_nonneg (Real.sin φ + Real.cos φ), Real.sin_sq_add_cos_sq φ]
    have hpi : 1 / (2 * Real.pi) < 1 / 2 :=
      one_div_lt_one_div_of_lt zero_lt_two (by linarith [Real.two_le_pi])
    have hnonneg : 0 ≤ 1 / (2 * Real.pi) := by positivity
    nlinarith
  have hnum_id : (Real.cos φ * (1 + φ / (2 * Real.pi)) + Real.sin φ * (1 / (2 * Real.pi))) *
      Real.cos φ - Real.sin φ * (1 + φ / (2 * Real.pi)) * (-Real.sin φ) =
      (1 + φ / (2 * Real.pi)) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
        Real.sin φ * Real.cos φ * (1 / (2 * Real.pi)) := by ring
  have hnum_pos : 0 < (Real.cos φ * (1 + φ / (2 * Real.pi)) + Real.sin φ * (1 / (2 * Real.pi))) *
      Real.cos φ - Real.sin φ * (1 + φ / (2 * Real.pi)) * (-Real.sin φ) := by
    rw [hnum_id, Real.cos_sq_add_sin_sq, mul_one]
    linarith
  exact ⟨hq_d, div_pos hnum_pos (sq_pos_of_ne_zero hcos)⟩

private lemma stretchRayParam_ratio_strictMonoOn_Ioo_left :
    StrictMonoOn (fun φ : ℝ ↦ Real.sin φ * (1 + φ / (2 * Real.pi)) / Real.cos φ)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  let f : ℝ → ℝ := fun φ ↦ Real.sin φ * (1 + φ / (2 * Real.pi)) / Real.cos φ
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (ContinuousOn.div (by fun_prop) Real.continuous_cos.continuousOn
      fun φ hφ ↦ (Real.cos_pos_of_mem_Ioo hφ).ne')
    fun φ hφ ↦ ?_
  rw [interior_Ioo] at hφ
  have ha : 1 / 2 < 1 + φ / (2 * Real.pi) := by
    have h1 : -1 / 4 < φ / (2 * Real.pi) := by
      rw [lt_div_iff₀ Real.two_pi_pos]; linarith [hφ.1, Real.pi_pos]
    linarith
  have h := stretchRayParam_ratio_deriv_pos ha (Real.cos_pos_of_mem_Ioo hφ).ne'
  rw [h.1.deriv]; exact h.2

private lemma stretchRayParam_ratio_strictMonoOn_Ioo_mid :
    StrictMonoOn (fun φ : ℝ ↦ Real.sin φ * (1 + φ / (2 * Real.pi)) / Real.cos φ)
      (Ioo (Real.pi / 2) (3 * Real.pi / 2)) := by
  let f : ℝ → ℝ := fun φ ↦ Real.sin φ * (1 + φ / (2 * Real.pi)) / Real.cos φ
  have hcos_neg : ∀ φ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2), Real.cos φ < 0 := fun φ hφ ↦ by
    have h1 : φ - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hp := Real.cos_pos_of_mem_Ioo h1
    rw [show φ - Real.pi = φ + Real.pi - 2 * Real.pi by ring, Real.cos_sub_two_pi,
      Real.cos_add_pi] at hp
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (ContinuousOn.div (by fun_prop) Real.continuous_cos.continuousOn
      fun φ hφ ↦ (hcos_neg φ hφ).ne)
    fun φ hφ ↦ ?_
  rw [interior_Ioo] at hφ
  have ha : 1 / 2 < 1 + φ / (2 * Real.pi) := by
    have : 0 ≤ φ / (2 * Real.pi) := div_nonneg (by linarith [hφ.1, Real.pi_pos]) Real.two_pi_pos.le
    linarith
  have h := stretchRayParam_ratio_deriv_pos ha (hcos_neg φ hφ).ne
  rw [h.1.deriv]; exact h.2

private lemma stretchRayParam_ratio_strictMonoOn_Ioo_right :
    StrictMonoOn (fun φ : ℝ ↦ Real.sin φ * (1 + φ / (2 * Real.pi)) / Real.cos φ)
      (Ioo (3 * Real.pi / 2) (5 * Real.pi / 2)) := by
  let f : ℝ → ℝ := fun φ ↦ Real.sin φ * (1 + φ / (2 * Real.pi)) / Real.cos φ
  have hcos_pos : ∀ φ ∈ Ioo (3 * Real.pi / 2) (5 * Real.pi / 2), 0 < Real.cos φ := fun φ hφ ↦ by
    have h1 : φ - 2 * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    simpa [Real.cos_sub_two_pi] using Real.cos_pos_of_mem_Ioo h1
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (ContinuousOn.div (by fun_prop) Real.continuous_cos.continuousOn
      fun φ hφ ↦ (hcos_pos φ hφ).ne')
    fun φ hφ ↦ ?_
  rw [interior_Ioo] at hφ
  have ha : 1 / 2 < 1 + φ / (2 * Real.pi) := by
    have : 0 ≤ φ / (2 * Real.pi) := div_nonneg (by linarith [hφ.1, Real.pi_pos]) Real.two_pi_pos.le
    linarith
  have h := stretchRayParam_ratio_deriv_pos ha (hcos_pos φ hφ).ne'
  rw [h.1.deriv]; exact h.2

/-- Global injectivity of `deformedPolarMap continuousStretchMatrix` on
$(0, \infty) \times (0, 2\pi)$. -/
theorem injOn_deformedPolarMap_continuousStretchMatrix :
    InjOn (deformedPolarMap continuousStretchMatrix)
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  rintro ⟨σ₁, φ₁⟩ h1 ⟨σ₂, φ₂⟩ h2 heq
  have hσ₁ : 0 < σ₁ := h1.1
  have hσ₂ : 0 < σ₂ := h2.1
  have hφ₁ : φ₁ ∈ Ioo 0 (2 * Real.pi) := h1.2
  have hφ₂ : φ₂ ∈ Ioo 0 (2 * Real.pi) := h2.2
  have heq1 := congr_arg Prod.fst heq
  have heq2 := congr_arg Prod.snd heq
  simp only [deformedPolarMap_apply, invTransposeTheta_continuousStretchMatrix] at heq1 heq2
  have hφ : φ₁ = φ₂ := by
    by_cases hc₁ : Real.cos φ₁ = 0
    · have h1_zero : Real.cos φ₁ / (1 + φ₁ / (2 * Real.pi)) = 0 := by simp [hc₁]
      have h2_zero : σ₂ * (Real.cos φ₂ / (1 + φ₂ / (2 * Real.pi))) = 0 := by
        rw [← heq1, h1_zero, mul_zero]
      have hcos2 : Real.cos φ₂ = 0 := by
        have h' := (mul_eq_zero.mp h2_zero).resolve_left hσ₂.ne'
        have ha2 : 1 + φ₂ / (2 * Real.pi) ≠ 0 := by
          have : 0 ≤ φ₂ / (2 * Real.pi) := div_nonneg hφ₂.1.le Real.two_pi_pos.le; linarith
        exact (div_eq_zero_iff.mp h').resolve_right ha2
      rcases (continuousStretchMatrix_u₁_eq_zero_iff hφ₁).mp h1_zero with rfl | rfl <;>
        rcases (continuousStretchMatrix_u₁_eq_zero_iff hφ₂).mp (by simp [hcos2]) with rfl | rfl
      · rfl
      · exfalso
        have hsin1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
        have hsin2 : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two]
        rw [hsin1, hsin2] at heq2
        linarith
      · exfalso
        have hsin1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
        have hsin2 : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two]
        rw [hsin1, hsin2] at heq2
        linarith
      · rfl
    · have ha₁ : 0 < 1 + φ₁ / (2 * Real.pi) := by
        have : 0 ≤ φ₁ / (2 * Real.pi) := div_nonneg hφ₁.1.le Real.two_pi_pos.le; linarith
      have ha₂ : 0 < 1 + φ₂ / (2 * Real.pi) := by
        have : 0 ≤ φ₂ / (2 * Real.pi) := div_nonneg hφ₂.1.le Real.two_pi_pos.le; linarith
      have hc₂ : Real.cos φ₂ ≠ 0 := by
        intro hc₂
        have h1z : σ₁ * (Real.cos φ₁ / (1 + φ₁ / (2 * Real.pi))) = 0 := by
          rw [heq1, hc₂, zero_div, mul_zero]
        exact hc₁ ((div_eq_zero_iff.mp ((mul_eq_zero.mp h1z).resolve_left hσ₁.ne')).resolve_right
          ha₁.ne')
      have hsgn : Real.cos φ₁ * Real.cos φ₂ > 0 := by
        have hsq : 0 < (σ₁ * (Real.cos φ₁ / (1 + φ₁ / (2 * Real.pi)))) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hσ₁.ne' (div_ne_zero hc₁ ha₁.ne'))
        have hfac : (σ₁ * (Real.cos φ₁ / (1 + φ₁ / (2 * Real.pi)))) *
            (σ₂ * (Real.cos φ₂ / (1 + φ₂ / (2 * Real.pi)))) =
            (σ₁ * σ₂ / ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi)))) *
              (Real.cos φ₁ * Real.cos φ₂) := by
          field_simp [ha₁.ne', ha₂.ne']
        have hprod : (σ₁ * σ₂ / ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi)))) *
            (Real.cos φ₁ * Real.cos φ₂) =
            (σ₁ * (Real.cos φ₁ / (1 + φ₁ / (2 * Real.pi)))) ^ 2 := by
          rw [← hfac, ← heq1, sq]
        rw [← hprod] at hsq
        exact pos_of_mul_pos_right hsq (by positivity)
      have hratio : Real.sin φ₁ * (1 + φ₁ / (2 * Real.pi)) / Real.cos φ₁ =
          Real.sin φ₂ * (1 + φ₂ / (2 * Real.pi)) / Real.cos φ₂ := by
        have hcross : (σ₁ * (Real.cos φ₁ / (1 + φ₁ / (2 * Real.pi)))) * (σ₂ * Real.sin φ₂) =
            (σ₂ * (Real.cos φ₂ / (1 + φ₂ / (2 * Real.pi)))) * (σ₁ * Real.sin φ₁) := by
          rw [heq1, heq2]
        have hcross' : Real.cos φ₁ * Real.sin φ₂ / (1 + φ₁ / (2 * Real.pi)) =
            Real.cos φ₂ * Real.sin φ₁ / (1 + φ₂ / (2 * Real.pi)) := by
          have hσ12 : σ₁ * σ₂ ≠ 0 := mul_ne_zero hσ₁.ne' hσ₂.ne'
          exact mul_left_cancel₀ hσ12 (by linear_combination hcross)
        have hsub : Real.cos φ₁ * Real.sin φ₂ * (1 + φ₂ / (2 * Real.pi)) =
            Real.cos φ₂ * Real.sin φ₁ * (1 + φ₁ / (2 * Real.pi)) := by
          have hmul := congr_arg (· * ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi)))) hcross'
          have hl : Real.cos φ₁ * Real.sin φ₂ / (1 + φ₁ / (2 * Real.pi)) *
              ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi))) =
              Real.cos φ₁ * Real.sin φ₂ * (1 + φ₂ / (2 * Real.pi)) := by
            calc
              Real.cos φ₁ * Real.sin φ₂ / (1 + φ₁ / (2 * Real.pi)) *
                  ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi))) =
                (Real.cos φ₁ * Real.sin φ₂ / (1 + φ₁ / (2 * Real.pi)) *
                  (1 + φ₁ / (2 * Real.pi))) * (1 + φ₂ / (2 * Real.pi)) := by ring
              _ = Real.cos φ₁ * Real.sin φ₂ * (1 + φ₂ / (2 * Real.pi)) := by
                rw [div_mul_cancel₀ _ ha₁.ne']
          have hr : Real.cos φ₂ * Real.sin φ₁ / (1 + φ₂ / (2 * Real.pi)) *
              ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi))) =
              Real.cos φ₂ * Real.sin φ₁ * (1 + φ₁ / (2 * Real.pi)) := by
            calc
              Real.cos φ₂ * Real.sin φ₁ / (1 + φ₂ / (2 * Real.pi)) *
                  ((1 + φ₁ / (2 * Real.pi)) * (1 + φ₂ / (2 * Real.pi))) =
                (Real.cos φ₂ * Real.sin φ₁ / (1 + φ₂ / (2 * Real.pi)) *
                  (1 + φ₂ / (2 * Real.pi))) * (1 + φ₁ / (2 * Real.pi)) := by ring
              _ = Real.cos φ₂ * Real.sin φ₁ * (1 + φ₁ / (2 * Real.pi)) := by
                rw [div_mul_cancel₀ _ ha₂.ne']
          rwa [hl, hr] at hmul
        calc
          Real.sin φ₁ * (1 + φ₁ / (2 * Real.pi)) / Real.cos φ₁ =
              (Real.cos φ₂ * Real.sin φ₁ * (1 + φ₁ / (2 * Real.pi))) /
                (Real.cos φ₁ * Real.cos φ₂) := by field_simp [hc₁, hc₂]
          _ = (Real.cos φ₁ * Real.sin φ₂ * (1 + φ₂ / (2 * Real.pi))) /
                (Real.cos φ₁ * Real.cos φ₂) := by rw [hsub]
          _ = Real.sin φ₂ * (1 + φ₂ / (2 * Real.pi)) / Real.cos φ₂ := by
            field_simp [hc₁, hc₂]
      have hc1_sign : 0 < Real.cos φ₁ ∧ 0 < Real.cos φ₂ ∨ Real.cos φ₁ < 0 ∧ Real.cos φ₂ < 0 := by
        rcases lt_or_gt_of_ne hc₁ with h1n | h1p
        · right; refine ⟨h1n, ?_⟩
          by_contra h2ge; push Not at h2ge; nlinarith
        · left; refine ⟨h1p, ?_⟩
          by_contra h2le; push Not at h2le; nlinarith
      rcases hc1_sign with ⟨hc1p, hc2p⟩ | ⟨hc1n, hc2n⟩
      · have hband : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), 0 < Real.cos φ →
            φ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∨ φ ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
          intro φ hφ hc
          rcases lt_trichotomy φ (Real.pi / 2) with hlt | rfl | hgt
          · exact Or.inl ⟨hφ.1, hlt⟩
          · exfalso; rw [Real.cos_pi_div_two] at hc; exact lt_irrefl 0 hc
          · rcases lt_trichotomy φ (3 * Real.pi / 2) with hmid | rfl | hrt
            · exfalso
              have hmem : φ - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
                ⟨by linarith, by linarith⟩
              have hp := Real.cos_pos_of_mem_Ioo hmem
              rw [show φ - Real.pi = φ + Real.pi - 2 * Real.pi by ring, Real.cos_sub_two_pi,
                Real.cos_add_pi] at hp
              linarith
            · exfalso
              have h3 : Real.cos (3 * Real.pi / 2) = 0 := by
                rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
                  Real.cos_pi_div_two, neg_zero]
              rw [h3] at hc; exact lt_irrefl 0 hc
            · exact Or.inr ⟨hrt, hφ.2⟩
        rcases hband φ₁ hφ₁ hc1p with h1a | h1b <;> rcases hband φ₂ hφ₂ hc2p with h2a | h2b
        · exact stretchRayParam_ratio_strictMonoOn_Ioo_left.injOn
            ⟨by linarith [Real.pi_pos, h1a.1], h1a.2⟩
            ⟨by linarith [Real.pi_pos, h2a.1], h2a.2⟩ hratio
        · exfalso
          have hs1 : 0 < Real.sin φ₁ :=
            Real.sin_pos_of_pos_of_lt_pi h1a.1 (by linarith [h1a.2, Real.pi_pos])
          have hs2 : Real.sin φ₂ < 0 := by
            have hp := Real.sin_pos_of_pos_of_lt_pi
              (show 0 < 2 * Real.pi - φ₂ by linarith [h2b.2])
              (show 2 * Real.pi - φ₂ < Real.pi by linarith [h2b.1, Real.pi_pos])
            rw [Real.sin_two_pi_sub] at hp; linarith
          have hp1 : 0 < σ₁ * Real.sin φ₁ := mul_pos hσ₁ hs1
          have hn2 : σ₂ * Real.sin φ₂ < 0 := mul_neg_of_pos_of_neg hσ₂ hs2
          linarith
        · exfalso
          have hs1 : Real.sin φ₁ < 0 := by
            have hp := Real.sin_pos_of_pos_of_lt_pi
              (show 0 < 2 * Real.pi - φ₁ by linarith [h1b.2])
              (show 2 * Real.pi - φ₁ < Real.pi by linarith [h1b.1, Real.pi_pos])
            rw [Real.sin_two_pi_sub] at hp; linarith
          have hs2 : 0 < Real.sin φ₂ :=
            Real.sin_pos_of_pos_of_lt_pi h2a.1 (by linarith [h2a.2, Real.pi_pos])
          have hn1 : σ₁ * Real.sin φ₁ < 0 := mul_neg_of_pos_of_neg hσ₁ hs1
          have hp2 : 0 < σ₂ * Real.sin φ₂ := mul_pos hσ₂ hs2
          linarith
        · exact stretchRayParam_ratio_strictMonoOn_Ioo_right.injOn
            ⟨h1b.1, by linarith [Real.pi_pos, h1b.2]⟩
            ⟨h2b.1, by linarith [Real.pi_pos, h2b.2]⟩ hratio
      · have hband : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), Real.cos φ < 0 →
            φ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
          intro φ hφ hc
          rcases lt_trichotomy φ (Real.pi / 2) with hlt | rfl | hgt
          · exfalso
            have hp := Real.cos_pos_of_mem_Ioo
              (⟨by linarith [Real.pi_pos, hφ.1], hlt⟩ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
            linarith
          · exfalso; rw [Real.cos_pi_div_two] at hc; exact lt_irrefl 0 hc
          · refine ⟨hgt, ?_⟩
            rcases lt_trichotomy φ (3 * Real.pi / 2) with hlt2 | rfl | hgt2
            · exact hlt2
            · exfalso
              have h3 : Real.cos (3 * Real.pi / 2) = 0 := by
                rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
                  Real.cos_pi_div_two, neg_zero]
              rw [h3] at hc; exact lt_irrefl 0 hc
            · exfalso
              have hmem : φ - 2 * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
                ⟨by linarith, by linarith [Real.pi_pos, hφ.2]⟩
              have hp := Real.cos_pos_of_mem_Ioo hmem
              rw [Real.cos_sub_two_pi] at hp
              linarith
        exact stretchRayParam_ratio_strictMonoOn_Ioo_mid.injOn
          (hband φ₁ hφ₁ hc1n) (hband φ₂ hφ₂ hc2n) hratio
  subst hφ
  have hnorm : invTransposeThetaNormSq (continuousStretchMatrix φ₁) φ₁ ≠ 0 :=
    (invTransposeThetaNormSq_pos (det_continuousStretchMatrix_pos hφ₁.1.le).ne' φ₁).ne'
  have hsq : σ₁ * invTransposeThetaNormSq (continuousStretchMatrix φ₁) φ₁ =
      σ₂ * invTransposeThetaNormSq (continuousStretchMatrix φ₁) φ₁ := by
    rw [invTransposeThetaNormSq_apply]
    have h1 := congr_arg (· * (invTransposeTheta (continuousStretchMatrix φ₁) φ₁).1) heq1
    have h2 := congr_arg (· * (invTransposeTheta (continuousStretchMatrix φ₁) φ₁).2) heq2
    simp only [invTransposeTheta_continuousStretchMatrix] at h1 h2 ⊢
    linear_combination h1 + h2
  exact Prod.ext (mul_right_cancel₀ hnorm hsq) rfl

private lemma volume_ray_zero_snd :
    volume {ξ : ℝ × ℝ | ξ.2 = 0} = 0 := by
  have hsub : {ξ : ℝ × ℝ | ξ.2 = 0} = (univ : Set ℝ) ×ˢ {(0 : ℝ)} := by ext ⟨x, y⟩; simp
  rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma stretchRayParam_eq_of_u₁_u₂ (ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : ξ₂ ≠ 0) :
    ∃ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      Real.sin φ * (ξ₁ * (1 + φ / (2 * Real.pi))) = Real.cos φ * ξ₂ ∧ 0 < ξ₂ * Real.sin φ := by
  let g : ℝ → ℝ := fun φ ↦ Real.sin φ * (ξ₁ * (1 + φ / (2 * Real.pi))) - Real.cos φ * ξ₂
  have hg_cont : Continuous g := by fun_prop
  rcases lt_or_gt_of_ne hξ₂ with hneg | hpos
  · have hg1 : g Real.pi < 0 := by simp [g, Real.sin_pi, Real.cos_pi]; linarith
    have hg2 : 0 < g (2 * Real.pi) := by simp [g, Real.sin_two_pi, Real.cos_two_pi]; linarith
    have hiv := intermediate_value_Ioo (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)
      hg_cont.continuousOn
    obtain ⟨φ, hφ_mem, hφ_eq⟩ := hiv ⟨hg1, hg2⟩
    have hφ_Ioo : φ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [Real.pi_pos, hφ_mem.1], hφ_mem.2⟩
    have hsin_neg : Real.sin φ < 0 := by
      have hp := Real.sin_pos_of_pos_of_lt_pi
        (show 0 < 2 * Real.pi - φ by linarith [hφ_mem.2])
        (show 2 * Real.pi - φ < Real.pi by linarith [hφ_mem.1])
      rw [Real.sin_two_pi_sub] at hp; linarith
    exact ⟨φ, hφ_Ioo, sub_eq_zero.mp hφ_eq, mul_pos_of_neg_of_neg hneg hsin_neg⟩
  · have hg0 : g 0 < 0 := by simp [g]; linarith
    have hgpi : 0 < g Real.pi := by simp [g, Real.sin_pi, Real.cos_pi]; linarith
    have hiv := intermediate_value_Ioo Real.pi_pos.le hg_cont.continuousOn
    obtain ⟨φ, hφ_mem, hφ_eq⟩ := hiv ⟨hg0, hgpi⟩
    have hφ_Ioo : φ ∈ Ioo 0 (2 * Real.pi) := ⟨hφ_mem.1, by linarith [Real.pi_pos, hφ_mem.2]⟩
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2
    exact ⟨φ, hφ_Ioo, sub_eq_zero.mp hφ_eq, mul_pos hpos hsin_pos⟩

/-- Full-measure image property for `deformedPolarMap continuousStretchMatrix`: the complement of
its image over $(0, \infty) \times (0, 2\pi)$ lies inside $\{\xi_2 = 0\}$, hence has Lebesgue
measure zero. -/
theorem volume_compl_image_deformedPolarMap_continuousStretchMatrix :
    volume ((deformedPolarMap continuousStretchMatrix ''
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))ᶜ) = 0 := by
  refine measure_mono_null (fun ξ hξ ↦ ?_) volume_ray_zero_snd
  change ξ.2 = 0
  by_contra hξ₂
  obtain ⟨φ, hφ, hcross, hprod_pos⟩ := stretchRayParam_eq_of_u₁_u₂ ξ.1 hξ₂
  have hsin_ne : Real.sin φ ≠ 0 := fun hs ↦ by
    rw [hs, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  have ha_pos : 0 < 1 + φ / (2 * Real.pi) := by
    have : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφ.1.le Real.two_pi_pos.le; linarith
  let σ : ℝ := ξ.2 / Real.sin φ
  have hσ_pos : 0 < σ := by
    have hsq_pos : 0 < Real.sin φ ^ 2 := sq_pos_of_ne_zero hsin_ne
    have h1 : 0 < (ξ.2 * Real.sin φ) / Real.sin φ ^ 2 := div_pos hprod_pos hsq_pos
    have heq : σ = (ξ.2 * Real.sin φ) / Real.sin φ ^ 2 := by
      dsimp [σ]; field_simp [hsin_ne]
    rwa [heq]
  apply hξ
  refine ⟨(σ, φ), ⟨hσ_pos, hφ⟩, ?_⟩
  ext
  · change σ * (invTransposeTheta (continuousStretchMatrix φ) φ).1 = ξ.1
    rw [invTransposeTheta_continuousStretchMatrix]
    dsimp [σ]
    have hdiv : (ξ.2 / Real.sin φ) * (Real.cos φ / (1 + φ / (2 * Real.pi))) =
        (Real.cos φ * ξ.2) / (Real.sin φ * (1 + φ / (2 * Real.pi))) := by
      rw [div_mul_div_comm, mul_comm ξ.2 (Real.cos φ)]
    have hid : (Real.sin φ * (ξ.1 * (1 + φ / (2 * Real.pi)))) /
        (Real.sin φ * (1 + φ / (2 * Real.pi))) = ξ.1 := by
      rw [mul_left_comm, mul_div_cancel_right₀ _ (mul_ne_zero hsin_ne ha_pos.ne')]
    rw [hdiv, ← hcross, hid]
  · change σ * (invTransposeTheta (continuousStretchMatrix φ) φ).2 = ξ.2
    rw [invTransposeTheta_continuousStretchMatrix]
    dsimp [σ]
    exact div_mul_cancel₀ ξ.2 hsin_ne

/-- Unconditional joint intended-domain non-vacuity on the non-rigid horizontal stretch phantom
`continuousStretchMatrix`: every single-covering hypothesis of
`dynamicFBPRec_gaussianRecKernel_eq_integral` holds unconditionally for `(continuousStretchMatrix,
b)`, so `dynamicFBPRec` with `gaussianRecKernel` recovers
$\int_{\mathbb{R} \times \mathbb{R}} f(y)\,\delta^\gamma(y, x)\,dy$ for any continuous shift $b$,
$\gamma > 0$, and compactly supported continuous $f$. -/
theorem dynamicFBPRec_continuousStretchMatrix_eq_integral {b : ℝ → ℝ × ℝ} (hb_cont : Continuous b)
    {γ : ℝ} (hγ : 0 < γ) {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (x : ℝ × ℝ) :
    dynamicFBPRec continuousStretchMatrix (gaussianRecKernel continuousStretchMatrix b γ)
        (dynamicPlanarRadon (fun θ ↦ planarAffineMap (continuousStretchMatrix θ) (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * gaussianMollifier2D γ y x :=
  dynamicFBPRec_gaussianRecKernel_eq_integral
    (fun i j ↦ (contDiff_continuousStretchMatrix_entry i j).of_le le_top)
    hb_cont
    (fun _ hφ ↦ (det_continuousStretchMatrix_pos hφ.1).ne')
    (fun _ hφ ↦ (angularWronskian_continuousStretchMatrix_pos ⟨hφ.1.le, hφ.2.le⟩).ne')
    injOn_deformedPolarMap_continuousStretchMatrix
    volume_compl_image_deformedPolarMap_continuousStretchMatrix
    hγ hf_cont hf_supp x

private lemma injOn_deformedPolarMap_const_one :
    InjOn (deformedPolarMap (fun _ ↦ 1)) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) := by
  rintro ⟨σ₁, φ₁⟩ h1 ⟨σ₂, φ₂⟩ h2 heq
  have heq1 := congr_arg Prod.fst heq
  have heq2 := congr_arg Prod.snd heq
  simp only [deformedPolarMap_apply, invTransposeTheta_one] at heq1 heq2
  have hsq : σ₁ ^ 2 = σ₂ ^ 2 := by
    calc
      σ₁ ^ 2 = (σ₁ * Real.cos φ₁) ^ 2 + (σ₁ * Real.sin φ₁) ^ 2 := by
        linear_combination -(σ₁ ^ 2 * Real.cos_sq_add_sin_sq φ₁)
      _ = (σ₂ * Real.cos φ₂) ^ 2 + (σ₂ * Real.sin φ₂) ^ 2 := by rw [heq1, heq2]
      _ = σ₂ ^ 2 := by linear_combination σ₂ ^ 2 * Real.cos_sq_add_sin_sq φ₂
  have hσ : σ₁ = σ₂ := by
    have hdiff : (σ₁ - σ₂) * (σ₁ + σ₂) = 0 := by linarith
    have hsum_pos : 0 < σ₁ + σ₂ := add_pos h1.1 h2.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_pos.ne')
  subst hσ
  have hcos : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ h1.1.ne' heq1
  have hsin : Real.sin φ₁ = Real.sin φ₂ := mul_left_cancel₀ h1.1.ne' heq2
  have hφ : φ₁ = φ₂ := by
    have he : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hk_eq : φ₁ - φ₂ = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.intCast_im, zero_mul, add_zero, mul_one, mul_zero,
        Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
      have hre2pi : (2 * Real.pi : ℂ).re = 2 * Real.pi := by norm_cast
      rw [hre2pi] at him
      linarith
    have hlt : -(2 * Real.pi) < φ₁ - φ₂ ∧ φ₁ - φ₂ < 2 * Real.pi :=
      ⟨by linarith [h1.2.1, h2.2.2], by linarith [h1.2.2, h2.2.1]⟩
    have hk_lt : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
      rw [hk_eq] at hlt
      exact ⟨by nlinarith [Real.two_pi_pos], by nlinarith [Real.two_pi_pos]⟩
    have hk_int : (-1 : ℤ) < k ∧ k < 1 := by
      exact_mod_cast hk_lt
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul] at hk_eq
    linarith
  exact Prod.ext rfl hφ

private lemma volume_compl_image_deformedPolarMap_const_one :
    volume ((deformedPolarMap (fun _ ↦ 1) '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))ᶜ) = 0 := by
  refine measure_mono_null (fun ξ hξ ↦ ?_) volume_ray_zero_snd
  change ξ.2 = 0
  by_contra hξ₂
  let r : ℝ := Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = ξ.1 ^ 2 + ξ.2 ^ 2 := Real.sq_sqrt (by positivity)
  have habs_lt : |ξ.1| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hξ₂])
  rcases lt_or_gt_of_ne hξ₂ with hneg | hpos
  · let c : ℝ := -ξ.1 / r
    have hc_mem : c ∈ Ioo (-1 : ℝ) 1 := by
      have hc_abs : |c| < 1 := by
        dsimp [c]; rw [abs_div, abs_neg, abs_of_pos hr_pos, div_lt_one hr_pos]; exact habs_lt
      exact abs_lt.mp hc_abs
    let α : ℝ := Real.arccos c
    have hα_pos : 0 < α := Real.arccos_pos.mpr hc_mem.2
    have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr hc_mem.1
    let φ : ℝ := α + Real.pi
    have hφ_mem : φ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos_φ : Real.cos φ = ξ.1 / r := by
      rw [show φ = α + Real.pi by rfl, Real.cos_add_pi, Real.cos_arccos hc_mem.1.le hc_mem.2.le]
      dsimp [c]; ring
    have hsin_φ : Real.sin φ = ξ.2 / r := by
      have hsin_α : Real.sin α = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
      have hsq : Real.sqrt (1 - c ^ 2) = -ξ.2 / r := by
        have h1 : 1 - c ^ 2 = (-ξ.2 / r) ^ 2 := by
          dsimp [c]; field_simp [hr_pos.ne']; linear_combination hr2
        rw [h1, Real.sqrt_sq (div_nonneg (neg_nonneg.mpr hneg.le) hr_pos.le)]
      rw [show φ = α + Real.pi by rfl, Real.sin_add_pi, hsin_α, hsq]
      ring
    apply hξ
    refine ⟨(r, φ), ⟨hr_pos, hφ_mem⟩, ?_⟩
    ext <;> simp [deformedPolarMap_apply, hcos_φ, hsin_φ, mul_div_cancel₀ _ hr_pos.ne']
  · let c : ℝ := ξ.1 / r
    have hc_mem : c ∈ Ioo (-1 : ℝ) 1 := by
      have hc_abs : |c| < 1 := by
        dsimp [c]; rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact habs_lt
      exact abs_lt.mp hc_abs
    let φ : ℝ := Real.arccos c
    have hφ_mem : φ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨Real.arccos_pos.mpr hc_mem.2, by linarith [Real.arccos_lt_pi.mpr hc_mem.1, Real.pi_pos]⟩
    have hcos_φ : Real.cos φ = ξ.1 / r := Real.cos_arccos hc_mem.1.le hc_mem.2.le
    have hsin_φ : Real.sin φ = ξ.2 / r := by
      rw [Real.sin_arccos c]
      have h1 : 1 - c ^ 2 = (ξ.2 / r) ^ 2 := by
        dsimp [c]; field_simp [hr_pos.ne']; linear_combination hr2
      rw [h1, Real.sqrt_sq (div_nonneg hpos.le hr_pos.le)]
    apply hξ
    refine ⟨(r, φ), ⟨hr_pos, hφ_mem⟩, ?_⟩
    ext <;> simp [deformedPolarMap_apply, hcos_φ, hsin_φ, mul_div_cancel₀ _ hr_pos.ne']

/-- Unconditional joint intended-domain non-vacuity on the static/pure-shift phantom
$(C(\varphi) = I_2, b)$: every single-covering hypothesis of
`dynamicFBPRec_gaussianRecKernel_eq_integral` holds unconditionally for `(fun _ ↦ 1, b)`. -/
theorem dynamicFBPRec_static_shift_eq_integral {b : ℝ → ℝ × ℝ} (hb_cont : Continuous b)
    {γ : ℝ} (hγ : 0 < γ) {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (x : ℝ × ℝ) :
    dynamicFBPRec (fun _ ↦ 1) (gaussianRecKernel (fun _ ↦ 1) b γ)
        (dynamicPlanarRadon (fun θ ↦ planarAffineMap 1 (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * gaussianMollifier2D γ y x := by
  have hcont1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    fun _ _ ↦ contDiff_const
  have hdet1 : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 :=
    fun _ _ ↦ by simp
  have hwr1 : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), angularWronskian (fun _ ↦ 1) φ ≠ 0 :=
    fun _ _ ↦ by simp
  exact dynamicFBPRec_gaussianRecKernel_eq_integral
    hcont1 hb_cont hdet1 hwr1 injOn_deformedPolarMap_const_one
    volume_compl_image_deformedPolarMap_const_one hγ hf_cont hf_supp x

end DiscretizedFBPAndPhantoms

end Papers.arxiv_2403_08714
