module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chiwere, Grady B. Wright,
   "Barycentric interpolation formulas for the sphere and the disk", arXiv:2410.05439,
   https://arxiv.org/abs/2410.05439, DOI: https://doi.org/10.1007/s10543-025-01055-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Compactness.Compact

/-!
# Spherical and Polar Parameterizations and DFS Extensions

This module provides the geometric carriers (`Sphere2`, `UnitDisk2`), spherical and polar
coordinate maps (`sphPoint`, `sphToSphere`, `sphPullback`, `polarPoint`, `polarToDisk`,
`diskPullback`), and repaired Double Fourier Sphere extensions (`dfsSphereExtend`,
`dfsDiskExtend`) from Section 2 of Michael Chiwere and
Grady B. Wright, *Barycentric interpolation formulas for the sphere and the disk*
(`arXiv:2410.05439`).

## Main declarations

* `Papers.arxiv_2410_05439.DoubleFourierSphere.Sphere2`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.UnitDisk2`:
  Euclidean unit $2$-sphere $S^2 \subset \mathbb{R}^3$ and closed unit disk
  $D^2 \subset \mathbb{R}^2$.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.sphPoint`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.sphToSphere`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.sphPullback`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.surjOn_sphToSphere_Icc`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.polarPoint`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.polarToDisk`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.diskPullback`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.surjOn_polarToDisk_Icc`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsBlockG`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsBlockH`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.modTwoPi`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.modTwoPiSymm`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsSphereExtend`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsSphereExtend_eq_self`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsSphereExtend_sphPullback`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsDiskExtend`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsDiskExtend_eq_self`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsDiskExtend_diskPullback`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.isQuotientMap_sphToSphere_Icc`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isQuotientMap_polarToDisk_Icc`.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{sec:dfs}`,
  `\label{eq:ftilde_disk}`.

## Formalization Notes

* In `paper.tex` (`arXiv:2410.05439`, line 424), the fourth branch writes $h(\phi + \phi,
  -\theta)$ on
  $[0, \pi] \times [-\pi, 0]$; under the stated glide reflection and $h(\phi, \theta) =
  f(\phi + \pi, \theta)$, this branch is `dfsBlockH Real.pi f φ (-θ)` (i.e.
  $h(\phi, -\theta) = f(\phi + \pi, -\theta)$).
* In `paper.tex` (`arXiv:2410.05439`, lines 461 and 463), the second branch writes $h(\phi -
  \theta, \rho)$ on
  $[\pi, 2\pi] \times [0, 1]$ (repaired to $h(\phi - \pi, \rho) = f(\phi, \rho)$) and the
  fourth branch writes $h(\phi + \pi, -\rho)$ on $[0, \pi] \times [-1, 0]$ (repaired to
  $h(\phi, -\rho) = f(\phi + \pi, -\rho)$).
-/

@[expose] public section

namespace Papers.arxiv_2410_05439.DoubleFourierSphere

open scoped Topology

/-! ### 1. Spherical and Polar Carriers -/

/-- The unit $2$-sphere $S^2 \subset \mathbb{R}^3$. -/
noncomputable abbrev Sphere2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

/-- The closed unit disk $D^2 \subset \mathbb{R}^2$. -/
noncomputable abbrev UnitDisk2 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Spherical parameterization $(\phi, \theta) \mapsto
(\cos \phi \sin \theta, \sin \phi \sin \theta, \cos \theta) \in \mathbb{R}^3$. -/
noncomputable def sphPoint (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ]

theorem sphPoint_def (φ θ : ℝ) :
    sphPoint φ θ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] :=
  rfl

@[simp, grind =]
theorem sphPoint_apply_zero (φ θ : ℝ) : sphPoint φ θ 0 = Real.cos φ * Real.sin θ := by
  simp [sphPoint_def, WithLp.equiv_symm_apply]

@[simp, grind =]
theorem sphPoint_apply_one (φ θ : ℝ) : sphPoint φ θ 1 = Real.sin φ * Real.sin θ := by
  simp [sphPoint_def, WithLp.equiv_symm_apply]

@[simp, grind =]
theorem sphPoint_apply_two (φ θ : ℝ) : sphPoint φ θ 2 = Real.cos θ := by
  simp [sphPoint_def, WithLp.equiv_symm_apply]

/-- Every point `sphPoint φ θ` has unit Euclidean norm. -/
theorem norm_sphPoint (φ θ : ℝ) : ‖sphPoint φ θ‖ = 1 := by
  have hsq : ‖sphPoint φ θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [sphPoint_apply_zero, sphPoint_apply_one, sphPoint_apply_two]
    calc
      (Real.cos φ * Real.sin θ) ^ 2 + (Real.sin φ * Real.sin θ) ^ 2 + Real.cos θ ^ 2
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 * Real.sin θ ^ 2 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [one_mul, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (sphPoint φ θ)]

/-- Every point `sphPoint φ θ` lies on `Sphere2`. -/
theorem sphPoint_mem_sphere2 (φ θ : ℝ) : sphPoint φ θ ∈ Sphere2 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_sphPoint φ θ

/-- Spherical parameterization into the unit $2$-sphere subtype `Sphere2`. -/
noncomputable def sphToSphere (φ θ : ℝ) : Sphere2 :=
  ⟨sphPoint φ θ, sphPoint_mem_sphere2 φ θ⟩

theorem sphToSphere_def (φ θ : ℝ) :
    sphToSphere φ θ = ⟨sphPoint φ θ, sphPoint_mem_sphere2 φ θ⟩ :=
  rfl

@[simp, grind =]
theorem coe_sphToSphere (φ θ : ℝ) :
    (sphToSphere φ θ : EuclideanSpace ℝ (Fin 3)) = sphPoint φ θ :=
  rfl

/-- Continuity of `(φ, θ) ↦ sphPoint φ θ`. -/
@[fun_prop]
theorem continuous_sphPoint : Continuous (fun p : ℝ × ℝ ↦ sphPoint p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ sphPoint p.1 p.2) =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ∘
        (fun p : ℝ × ℝ ↦ ![Real.cos p.1 * Real.sin p.2,
          Real.sin p.1 * Real.sin p.2, Real.cos p.2]) by
    funext p; rfl]
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.continuous_of_finiteDimensional.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

/-- Continuity of `(φ, θ) ↦ sphToSphere φ θ`. -/
@[fun_prop]
theorem continuous_sphToSphere : Continuous (fun p : ℝ × ℝ ↦ sphToSphere p.1 p.2) :=
  continuous_sphPoint.subtype_mk (fun p ↦ sphPoint_mem_sphere2 p.1 p.2)

/-- $2\pi$-periodicity of `sphPoint` in the azimuthal angle $\phi$. -/
@[simp, grind =]
theorem sphPoint_periodic_phi (φ θ : ℝ) : sphPoint (φ + 2 * Real.pi) θ = sphPoint φ θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- $2\pi$-periodicity of `sphPoint` in the polar angle $\theta$. -/
@[simp, grind =]
theorem sphPoint_periodic_theta (φ θ : ℝ) : sphPoint φ (θ + 2 * Real.pi) = sphPoint φ θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Glide reflection symmetry `sphPoint (φ - π) (-θ) = sphPoint φ θ`. -/
@[simp, grind =]
theorem sphPoint_glide_sub (φ θ : ℝ) : sphPoint (φ - Real.pi) (-θ) = sphPoint φ θ := by
  ext i
  fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi, Real.sin_neg, Real.cos_neg]

/-- Glide reflection symmetry `sphPoint (φ + π) (-θ) = sphPoint φ θ`. -/
@[simp, grind =]
theorem sphPoint_glide (φ θ : ℝ) : sphPoint (φ + Real.pi) (-θ) = sphPoint φ θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi, Real.sin_neg, Real.cos_neg]

/-- Evaluation of `sphPoint` at the north pole $\theta = 0$ (independent of $\phi$). -/
@[simp, grind =]
theorem sphPoint_zero (φ : ℝ) :
    sphPoint φ 0 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [WithLp.equiv_symm_apply]

/-- Evaluation of `sphPoint` at the south pole $\theta = \pi$ (independent of $\phi$). -/
@[simp, grind =]
theorem sphPoint_pi (φ : ℝ) :
    sphPoint φ Real.pi = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, -1] := by
  ext i
  fin_cases i <;> simp [WithLp.equiv_symm_apply]

/-- Surjectivity of `sphToSphere` from $[0, 2\pi] \times [0, \pi]$ onto `Sphere2`. -/
theorem surjOn_sphToSphere_Icc :
    Set.SurjOn (fun p : ℝ × ℝ ↦ sphToSphere p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi) Set.univ := by
  rintro ⟨p, hp⟩ -
  have hp_norm : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have hn : ‖p‖ = 1 := Metric.mem_sphere.mp hp |> fun h ↦ by simpa [dist_zero_right] using h
    have hsq : ‖p‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
    exact hsq
  have hp2_bounds : -1 ≤ p 2 ∧ p 2 ≤ 1 := by
    have hsq : p 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact ⟨by nlinarith, by nlinarith⟩
  let θ : ℝ := Real.arccos (p 2)
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_θ : Real.cos θ = p 2 := Real.cos_arccos hp2_bounds.1 hp2_bounds.2
  have hsin_θ_sq : Real.sin θ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, hp_norm, hcos_θ]
  have hsin_θ_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ_mem
  let z : ℂ := ⟨p 0, p 1⟩
  have hz_norm : ‖z‖ = Real.sin θ := by
    have hsq : ‖z‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change p 0 * p 0 + p 1 * p 1 = Real.sin θ ^ 2
      nlinarith [hsin_θ_sq]
    nlinarith [norm_nonneg z, hsin_θ_nonneg]
  let α : ℝ := Complex.arg z
  let φ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
  have hα_mem : α ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp only [φ]
    split_ifs with hα
    · exact ⟨hα, hα_mem.2.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [hα_mem.1], by linarith⟩
  refine ⟨(φ, θ), ⟨hφ_mem, hθ_mem⟩, Subtype.ext ?_⟩
  have hcos_φ : Real.cos φ = Real.cos α := by
    dsimp only [φ]; split_ifs <;> simp [Real.cos_add_two_pi]
  have hsin_φ : Real.sin φ = Real.sin α := by
    dsimp only [φ]; split_ifs <;> simp [Real.sin_add_two_pi]
  have hp0 : Real.cos φ * Real.sin θ = p 0 := by
    rw [hcos_φ, ← hz_norm, mul_comm]
    exact Complex.norm_mul_cos_arg z
  have hp1 : Real.sin φ * Real.sin θ = p 1 := by
    rw [hsin_φ, ← hz_norm, mul_comm]
    exact Complex.norm_mul_sin_arg z
  ext i
  fin_cases i
  · exact hp0
  · exact hp1
  · exact hcos_θ

/-- Pullback of a function `F : Sphere2 → E` to spherical coordinates `(φ, θ)`. -/
noncomputable def sphPullback {E : Type*} (F : Sphere2 → E) (φ θ : ℝ) : E :=
  F (sphToSphere φ θ)

theorem sphPullback_def {E : Type*} (F : Sphere2 → E) (φ θ : ℝ) :
    sphPullback F φ θ = F (sphToSphere φ θ) :=
  rfl

@[simp, grind =]
theorem sphPullback_periodic_phi {E : Type*} (F : Sphere2 → E) (φ θ : ℝ) :
    sphPullback F (φ + 2 * Real.pi) θ = sphPullback F φ θ := by
  simp [sphPullback_def, sphToSphere_def]

@[simp, grind =]
theorem sphPullback_periodic_theta {E : Type*} (F : Sphere2 → E) (φ θ : ℝ) :
    sphPullback F φ (θ + 2 * Real.pi) = sphPullback F φ θ := by
  simp [sphPullback_def, sphToSphere_def]

@[simp, grind =]
theorem sphPullback_glide {E : Type*} (F : Sphere2 → E) (φ θ : ℝ) :
    sphPullback F (φ + Real.pi) (-θ) = sphPullback F φ θ := by
  simp [sphPullback_def, sphToSphere_def]

@[simp, grind =]
theorem sphPullback_zero {E : Type*} (F : Sphere2 → E) (φ : ℝ) :
    sphPullback F φ 0 = sphPullback F 0 0 := by
  simp [sphPullback_def, sphToSphere_def]

@[simp, grind =]
theorem sphPullback_pi {E : Type*} (F : Sphere2 → E) (φ : ℝ) :
    sphPullback F φ Real.pi = sphPullback F 0 Real.pi := by
  simp [sphPullback_def, sphToSphere_def]

/-- Polar parameterization
$(\phi, \rho) \mapsto (\rho \cos \phi, \rho \sin \phi) \in \mathbb{R}^2$. -/
noncomputable def polarPoint (φ ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![ρ * Real.cos φ, ρ * Real.sin φ]

theorem polarPoint_def (φ ρ : ℝ) :
    polarPoint φ ρ =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![ρ * Real.cos φ, ρ * Real.sin φ] :=
  rfl

@[simp, grind =]
theorem polarPoint_apply_zero (φ ρ : ℝ) : polarPoint φ ρ 0 = ρ * Real.cos φ := by
  simp [polarPoint_def, WithLp.equiv_symm_apply]

@[simp, grind =]
theorem polarPoint_apply_one (φ ρ : ℝ) : polarPoint φ ρ 1 = ρ * Real.sin φ := by
  simp [polarPoint_def, WithLp.equiv_symm_apply]

/-- Euclidean norm of `polarPoint φ ρ` equals `|ρ|`. -/
theorem norm_polarPoint (φ ρ : ℝ) : ‖polarPoint φ ρ‖ = |ρ| := by
  have hsq : ‖polarPoint φ ρ‖ ^ 2 = |ρ| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [polarPoint_apply_zero, polarPoint_apply_one, sq_abs]
    calc
      (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
          = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (polarPoint φ ρ), abs_nonneg ρ]

/-- Whenever `|ρ| ≤ 1`, `polarPoint φ ρ` lies in `UnitDisk2`. -/
theorem polarPoint_mem_unitDisk2 {φ ρ : ℝ} (hρ : |ρ| ≤ 1) : polarPoint φ ρ ∈ UnitDisk2 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint]
  exact hρ

/-- Polar parameterization into the closed unit disk `UnitDisk2`. -/
noncomputable def polarToDisk (φ : ℝ) (ρ : Set.Icc (-1 : ℝ) 1) : UnitDisk2 :=
  ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 (abs_le.mpr ρ.2)⟩

theorem polarToDisk_def (φ : ℝ) (ρ : Set.Icc (-1 : ℝ) 1) :
    polarToDisk φ ρ = ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 (abs_le.mpr ρ.2)⟩ :=
  rfl

@[simp, grind =]
theorem coe_polarToDisk (φ : ℝ) (ρ : Set.Icc (-1 : ℝ) 1) :
    (polarToDisk φ ρ : EuclideanSpace ℝ (Fin 2)) = polarPoint φ ρ :=
  rfl

/-- Continuity of `(φ, ρ) ↦ polarPoint φ ρ`. -/
@[fun_prop]
theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘
        (fun p : ℝ × ℝ ↦ ![p.2 * Real.cos p.1, p.2 * Real.sin p.1]) by
    funext p; rfl]
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.continuous_of_finiteDimensional.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

/-- Continuity of `(φ, ρ) ↦ polarToDisk φ ρ`. -/
@[fun_prop]
theorem continuous_polarToDisk :
    Continuous (fun p : ℝ × Set.Icc (-1 : ℝ) 1 ↦ polarToDisk p.1 p.2) :=
  (continuous_polarPoint.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- $2\pi$-periodicity of `polarPoint` in the polar angle $\phi$. -/
@[simp, grind =]
theorem polarPoint_periodic_phi (φ ρ : ℝ) : polarPoint (φ + 2 * Real.pi) ρ = polarPoint φ ρ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Glide reflection symmetry `polarPoint (φ - π) (-ρ) = polarPoint φ ρ`. -/
@[simp, grind =]
theorem polarPoint_glide_sub (φ ρ : ℝ) : polarPoint (φ - Real.pi) (-ρ) = polarPoint φ ρ := by
  ext i
  fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

/-- Glide reflection symmetry `polarPoint (φ + π) (-ρ) = polarPoint φ ρ`. -/
@[simp, grind =]
theorem polarPoint_glide (φ ρ : ℝ) : polarPoint (φ + Real.pi) (-ρ) = polarPoint φ ρ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Evaluation of `polarPoint` at the origin $\rho = 0$. -/
@[simp, grind =]
theorem polarPoint_zero (φ : ℝ) : polarPoint φ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Pullback of a function `F : UnitDisk2 → E` to polar coordinates `(φ, ρ)`,
clamping `ρ` to `[-1, 1]` outside the unit disk so the extension is total. -/
noncomputable def diskPullback {E : Type*} (F : UnitDisk2 → E) (φ ρ : ℝ) : E :=
  F ⟨polarPoint φ (max (-1) (min 1 ρ)),
    polarPoint_mem_unitDisk2
      (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩

theorem diskPullback_def {E : Type*} (F : UnitDisk2 → E) (φ ρ : ℝ) :
    diskPullback F φ ρ =
      F ⟨polarPoint φ (max (-1) (min 1 ρ)),
        polarPoint_mem_unitDisk2
          (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩ :=
  rfl

/-- On `|ρ| ≤ 1`, `diskPullback F φ ρ` evaluates `F` at `⟨polarPoint φ ρ, ...⟩`. -/
@[simp, grind =]
theorem diskPullback_of_abs_le {E : Type*} (F : UnitDisk2 → E) (φ ρ : ℝ) (hρ : |ρ| ≤ 1) :
    diskPullback F φ ρ = F ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 hρ⟩ := by
  have h1 : (-1 : ℝ) ≤ ρ ∧ ρ ≤ 1 := abs_le.mp hρ
  have hclamp : max (-1) (min 1 ρ) = ρ := by
    rw [min_eq_right h1.2, max_eq_right h1.1]
  simp only [diskPullback_def, hclamp]

@[simp, grind =]
theorem diskPullback_periodic_phi {E : Type*} (F : UnitDisk2 → E) (φ ρ : ℝ) :
    diskPullback F (φ + 2 * Real.pi) ρ = diskPullback F φ ρ := by
  simp only [diskPullback_def, polarPoint_periodic_phi]

@[simp, grind =]
theorem diskPullback_glide {E : Type*} (F : UnitDisk2 → E) (φ ρ : ℝ) :
    diskPullback F (φ + Real.pi) (-ρ) = diskPullback F φ ρ := by
  have hclamp : max (-1) (min 1 (-ρ)) = -max (-1) (min 1 ρ) := by
    rcases le_total ρ (-1) with hle1 | hge1
    · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_left hle1,
        max_eq_right (by norm_num)]
      norm_num
    · rcases le_total ρ 1 with hle2 | hge2
      · rw [min_eq_right hle2, min_eq_right (by linarith), max_eq_right hge1,
          max_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), min_eq_left hge2, max_eq_left (by linarith),
          max_eq_right (by norm_num)]
  have hpt : polarPoint (φ + Real.pi) (max (-1) (min 1 (-ρ))) =
      polarPoint φ (max (-1) (min 1 ρ)) := by
    rw [hclamp, polarPoint_glide]
  simp only [diskPullback_def]
  congr 1
  exact Subtype.ext hpt

@[grind =]
theorem diskPullback_zero {E : Type*} (F : UnitDisk2 → E) (φ : ℝ) :
    diskPullback F φ 0 = diskPullback F 0 0 := by
  simp

/-- Surjectivity of `(φ, ρ) ↦ polarToDisk φ ⟨ρ, ...⟩` from `[0, 2π] × [0, 1]` onto `UnitDisk2`. -/
theorem surjOn_polarToDisk_Icc :
    Set.SurjOn (fun p : ℝ × ℝ ↦
        (⟨polarPoint p.1 (max (-1) (min 1 p.2)),
          polarPoint_mem_unitDisk2
            (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩ : UnitDisk2))
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 1) Set.univ := by
  rintro ⟨p, hp⟩ -
  have hp_norm_le : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    have hn : ‖p‖ ≤ 1 := Metric.mem_closedBall.mp hp |> fun h ↦ by simpa [dist_zero_right] using h
    have hsq : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    exact hsq
  let z : ℂ := ⟨p 0, p 1⟩
  let ρ : ℝ := ‖z‖
  have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change p 0 * p 0 + p 1 * p 1 = p 0 ^ 2 + p 1 ^ 2
    ring
  have hρ_mem : ρ ∈ Set.Icc 0 1 := ⟨norm_nonneg z, by nlinarith [norm_nonneg z]⟩
  let α : ℝ := Complex.arg z
  let φ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
  have hα_mem : α ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp only [φ]
    split_ifs with hα
    · exact ⟨hα, hα_mem.2.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [hα_mem.1], by linarith⟩
  refine ⟨(φ, ρ), ⟨hφ_mem, hρ_mem⟩, Subtype.ext ?_⟩
  have hclamp : max (-1) (min 1 ρ) = ρ := by
    rw [min_eq_right hρ_mem.2, max_eq_right (by linarith [hρ_mem.1])]
  dsimp only
  rw [hclamp]
  have hcos_φ : Real.cos φ = Real.cos α := by
    dsimp only [φ]; split_ifs <;> simp [Real.cos_add_two_pi]
  have hsin_φ : Real.sin φ = Real.sin α := by
    dsimp only [φ]; split_ifs <;> simp [Real.sin_add_two_pi]
  ext i
  fin_cases i
  · simp [hcos_φ, ρ, α, z]
  · simp [hsin_φ, ρ, α, z]

/-! ### 2. Repaired DFS Extensions -/

/-- Left-half block `g(φ, θ) = f(φ, θ)` in the DFS decomposition. -/
def dfsBlockG {E : Type*} (_a : ℝ) (f : ℝ → ℝ → E) (φ θ : ℝ) : E :=
  f φ θ

/-- Right-half shifted block `h(φ, θ) = f(φ + a, θ)` in the DFS decomposition. -/
def dfsBlockH {E : Type*} (a : ℝ) (f : ℝ → ℝ → E) (φ θ : ℝ) : E :=
  f (φ + a) θ

theorem dfsBlockG_def {E : Type*} (a : ℝ) (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsBlockG a f φ θ = f φ θ :=
  rfl

theorem dfsBlockH_def {E : Type*} (a : ℝ) (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsBlockH a f φ θ = f (φ + a) θ :=
  rfl

@[simp, grind =]
theorem dfsBlockG_apply {E : Type*} (a : ℝ) (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsBlockG a f φ θ = f φ θ :=
  rfl

@[simp, grind =]
theorem dfsBlockH_apply {E : Type*} (a : ℝ) (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsBlockH a f φ θ = f (φ + a) θ :=
  rfl

/-- Canonical representative of `φ` modulo `2 * π` in `[0, 2 * π)`. -/
noncomputable def modTwoPi (φ : ℝ) : ℝ :=
  Int.fract (φ / (2 * Real.pi)) * (2 * Real.pi)

/-- Canonical representative of `θ` modulo `2 * π` in `[-π, π)`. -/
noncomputable def modTwoPiSymm (θ : ℝ) : ℝ :=
  Int.fract ((θ + Real.pi) / (2 * Real.pi)) * (2 * Real.pi) - Real.pi

theorem modTwoPi_mem_Ico (φ : ℝ) : modTwoPi φ ∈ Set.Ico 0 (2 * Real.pi) :=
  Int.fract_div_mul_self_mem_Ico (2 * Real.pi) φ (by positivity)

theorem modTwoPi_eq_self {φ : ℝ} (h0 : 0 ≤ φ) (h2pi : φ < 2 * Real.pi) :
    modTwoPi φ = φ := by
  have hdiv : 0 ≤ φ / (2 * Real.pi) ∧ φ / (2 * Real.pi) < 1 :=
    ⟨div_nonneg h0 (by positivity), (div_lt_one (by positivity)).2 h2pi⟩
  rw [modTwoPi, Int.fract_eq_self.2 hdiv, div_mul_cancel₀ _ (by positivity)]

theorem modTwoPi_add_two_pi (φ : ℝ) : modTwoPi (φ + 2 * Real.pi) = modTwoPi φ := by
  have h : (φ + 2 * Real.pi) / (2 * Real.pi) = φ / (2 * Real.pi) + 1 := by
    rw [add_div, div_self (by positivity)]
  rw [modTwoPi, h, Int.fract_add_one]
  rfl

theorem modTwoPi_eq_sub_int (φ : ℝ) :
    ∃ k : ℤ, modTwoPi φ = φ - (k : ℝ) * (2 * Real.pi) := by
  refine ⟨⌊φ / (2 * Real.pi)⌋, ?_⟩
  rw [modTwoPi, Int.fract, sub_mul, div_mul_cancel₀ _ (by positivity)]

theorem modTwoPiSymm_mem_Ico (θ : ℝ) :
    modTwoPiSymm θ ∈ Set.Ico (-Real.pi) Real.pi := by
  have h := Int.fract_div_mul_self_mem_Ico (2 * Real.pi) (θ + Real.pi) (by positivity)
  rw [modTwoPiSymm]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem modTwoPiSymm_eq_self {θ : ℝ} (h0 : -Real.pi ≤ θ) (hpi : θ < Real.pi) :
    modTwoPiSymm θ = θ := by
  have hdiv : 0 ≤ (θ + Real.pi) / (2 * Real.pi) ∧ (θ + Real.pi) / (2 * Real.pi) < 1 :=
    ⟨div_nonneg (by linarith) (by positivity),
      (div_lt_one (by positivity)).2 (by linarith)⟩
  rw [modTwoPiSymm, Int.fract_eq_self.2 hdiv, div_mul_cancel₀ _ (by positivity)]
  ring

theorem modTwoPiSymm_add_two_pi (θ : ℝ) :
    modTwoPiSymm (θ + 2 * Real.pi) = modTwoPiSymm θ := by
  have h : (θ + 2 * Real.pi + Real.pi) / (2 * Real.pi) =
      (θ + Real.pi) / (2 * Real.pi) + 1 := by
    have ha : θ + 2 * Real.pi + Real.pi = (θ + Real.pi) + 2 * Real.pi := by ring
    rw [ha, add_div, div_self (by positivity)]
  rw [modTwoPiSymm, h, Int.fract_add_one]
  rfl

theorem modTwoPiSymm_eq_sub_int (θ : ℝ) :
    ∃ k : ℤ, modTwoPiSymm θ = θ - (k : ℝ) * (2 * Real.pi) := by
  refine ⟨⌊(θ + Real.pi) / (2 * Real.pi)⌋, ?_⟩
  rw [modTwoPiSymm, Int.fract, sub_mul, div_mul_cancel₀ _ (by positivity)]
  ring

/-- Integer-multiple shift invariance from `2π`-periodicity in the first variable. -/
theorem periodic_int_phi {E : Type*} (f : ℝ → ℝ → E)
    (hper : ∀ φ θ : ℝ, f (φ + 2 * Real.pi) θ = f φ θ) (k : ℤ) (x y : ℝ) :
    f (x + (k : ℝ) * (2 * Real.pi)) y = f x y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have ha : x + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (x + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [ha, hper]
    exact ih
  | pred k ih =>
    have ha : (x + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi)) + 2 * Real.pi =
        x + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have h1 := hper (x + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi)) y
    rw [ha] at h1
    rw [← h1]
    exact ih

/-- Integer-multiple shift invariance from `2π`-periodicity in the second variable. -/
theorem periodic_int_theta {E : Type*} (f : ℝ → ℝ → E)
    (hper : ∀ φ θ : ℝ, f φ (θ + 2 * Real.pi) = f φ θ) (k : ℤ) (x y : ℝ) :
    f x (y + (k : ℝ) * (2 * Real.pi)) = f x y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have ha : y + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (y + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [ha, hper]
    exact ih
  | pred k ih =>
    have ha : (y + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi)) + 2 * Real.pi =
        y + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have h1 := hper x (y + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi))
    rw [ha] at h1
    rw [← h1]
    exact ih

/-- Repaired Double Fourier Sphere extension $\tilde{f}$ on $\mathbb{R}^2$, reducing $\phi \bmod
2\pi$ to $[0, 2\pi)$ and $\theta \bmod 2\pi$ to
$[-\pi, \pi)$ and applying the four block-mirror branches. -/
noncomputable def dfsSphereExtend {E : Type*} (f : ℝ → ℝ → E) (φ θ : ℝ) : E :=
  let φ' := modTwoPi φ
  let θ' := modTwoPiSymm θ
  if 0 ≤ θ' then
    if φ' ≤ Real.pi then dfsBlockG Real.pi f φ' θ'
    else dfsBlockH Real.pi f (φ' - Real.pi) θ'
  else
    if φ' ≤ Real.pi then dfsBlockH Real.pi f φ' (-θ')
    else dfsBlockG Real.pi f (φ' - Real.pi) (-θ')

theorem dfsSphereExtend_def {E : Type*} (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsSphereExtend f φ θ =
      let φ' := modTwoPi φ
      let θ' := modTwoPiSymm θ
      if 0 ≤ θ' then
        if φ' ≤ Real.pi then dfsBlockG Real.pi f φ' θ'
        else dfsBlockH Real.pi f (φ' - Real.pi) θ'
      else
        if φ' ≤ Real.pi then dfsBlockH Real.pi f φ' (-θ')
        else dfsBlockG Real.pi f (φ' - Real.pi) (-θ') :=
  rfl

/-- $2\pi$-periodicity of `dfsSphereExtend` in $\phi$. -/
@[simp, grind =]
theorem dfsSphereExtend_periodic_phi {E : Type*} (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsSphereExtend f (φ + 2 * Real.pi) θ = dfsSphereExtend f φ θ := by
  simp only [dfsSphereExtend_def, modTwoPi_add_two_pi]

/-- $2\pi$-periodicity of `dfsSphereExtend` in $\theta$. -/
@[simp, grind =]
theorem dfsSphereExtend_periodic_theta {E : Type*} (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsSphereExtend f φ (θ + 2 * Real.pi) = dfsSphereExtend f φ θ := by
  simp only [dfsSphereExtend_def, modTwoPiSymm_add_two_pi]

/-- Quadrant 1 of `dfsSphereExtend` on `[0, π] × [0, π)` equals `dfsBlockG Real.pi f φ θ`. -/
theorem dfsSphereExtend_q1 {E : Type*} (f : ℝ → ℝ → E) {φ θ : ℝ}
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    dfsSphereExtend f φ θ = dfsBlockG Real.pi f φ θ := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self hφ0 (by linarith [Real.pi_pos])
  have hθ' : modTwoPiSymm θ = θ := modTwoPiSymm_eq_self (by linarith [Real.pi_pos]) hθpi
  simp [dfsSphereExtend_def, hφ', hθ', hθ0, hφpi]

/-- Quadrant 2 of `dfsSphereExtend` on `(π, 2π) × [0, π)` equals
`dfsBlockH Real.pi f (φ - π) θ`. -/
theorem dfsSphereExtend_q2 {E : Type*} (f : ℝ → ℝ → E) {φ θ : ℝ}
    (hφpi : Real.pi < φ) (hφ2pi : φ < 2 * Real.pi) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    dfsSphereExtend f φ θ = dfsBlockH Real.pi f (φ - Real.pi) θ := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self (by linarith [Real.pi_pos]) hφ2pi
  have hθ' : modTwoPiSymm θ = θ := modTwoPiSymm_eq_self (by linarith [Real.pi_pos]) hθpi
  have hnot : ¬ φ ≤ Real.pi := not_le_of_gt hφpi
  simp [dfsSphereExtend_def, hφ', hθ', hθ0, hnot]

/-- Quadrant 3 of `dfsSphereExtend` on `(π, 2π) × [-π, 0)` equals
`dfsBlockG Real.pi f (φ - π) (-θ)`. -/
theorem dfsSphereExtend_q3 {E : Type*} (f : ℝ → ℝ → E) {φ θ : ℝ}
    (hφpi : Real.pi < φ) (hφ2pi : φ < 2 * Real.pi) (hθ0 : -Real.pi ≤ θ) (hθneg : θ < 0) :
    dfsSphereExtend f φ θ = dfsBlockG Real.pi f (φ - Real.pi) (-θ) := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self (by linarith [Real.pi_pos]) hφ2pi
  have hθ' : modTwoPiSymm θ = θ := modTwoPiSymm_eq_self hθ0 (by linarith [Real.pi_pos])
  have hnot_θ : ¬ 0 ≤ θ := not_le_of_gt hθneg
  have hnot_φ : ¬ φ ≤ Real.pi := not_le_of_gt hφpi
  simp [dfsSphereExtend_def, hφ', hθ', hnot_θ, hnot_φ]

/-- Quadrant 4 of `dfsSphereExtend` on `[0, π] × [-π, 0)` equals
`dfsBlockH Real.pi f φ (-θ)`. -/
theorem dfsSphereExtend_q4 {E : Type*} (f : ℝ → ℝ → E) {φ θ : ℝ}
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) (hθ0 : -Real.pi ≤ θ) (hθneg : θ < 0) :
    dfsSphereExtend f φ θ = dfsBlockH Real.pi f φ (-θ) := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self hφ0 (by linarith [Real.pi_pos])
  have hθ' : modTwoPiSymm θ = θ := modTwoPiSymm_eq_self hθ0 (by linarith [Real.pi_pos])
  have hnot_θ : ¬ 0 ≤ θ := not_le_of_gt hθneg
  simp [dfsSphereExtend_def, hφ', hθ', hnot_θ, hφpi]

/-- Fixed-point theorem: if `f` is `2π`-periodic in both variables and glide-reflection invariant
`f (φ + π) (-θ) = f φ θ`, then `dfsSphereExtend f φ θ = f φ θ` everywhere. -/
theorem dfsSphereExtend_eq_self {E : Type*} (f : ℝ → ℝ → E)
    (hper_φ : ∀ φ θ : ℝ, f (φ + 2 * Real.pi) θ = f φ θ)
    (hper_θ : ∀ φ θ : ℝ, f φ (θ + 2 * Real.pi) = f φ θ)
    (hglide : ∀ φ θ : ℝ, f (φ + Real.pi) (-θ) = f φ θ) (φ θ : ℝ) :
    dfsSphereExtend f φ θ = f φ θ := by
  obtain ⟨kφ, hkφ⟩ := modTwoPi_eq_sub_int φ
  obtain ⟨kθ, hkθ⟩ := modTwoPiSymm_eq_sub_int θ
  have hf_shift : f (modTwoPi φ) (modTwoPiSymm θ) = f φ θ := by
    rw [hkφ, hkθ]
    have ha1 : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have ha2 : θ - (kθ : ℝ) * (2 * Real.pi) = θ + ((-kθ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [ha1, ha2, periodic_int_phi f hper_φ, periodic_int_theta f hper_θ]
  rw [dfsSphereExtend_def]
  dsimp only
  split_ifs with hθ hφ₁ hφ₂
  · rw [dfsBlockG_apply, hf_shift]
  · rw [dfsBlockH_apply]
    have hadd : modTwoPi φ - Real.pi + Real.pi = modTwoPi φ := by ring
    rw [hadd, hf_shift]
  · rw [dfsBlockH_apply, hglide, hf_shift]
  · rw [dfsBlockG_apply]
    have h1 : modTwoPi φ - Real.pi + Real.pi = modTwoPi φ := by ring
    have h2 := hglide (modTwoPi φ - Real.pi) (-modTwoPiSymm θ)
    rw [h1, neg_neg] at h2
    rw [← h2, hf_shift]

/-- `dfsSphereExtend (sphPullback F) = sphPullback F` for every function `F : Sphere2 → E`. -/
@[simp, grind =]
theorem dfsSphereExtend_sphPullback {E : Type*} (F : Sphere2 → E) :
    dfsSphereExtend (sphPullback F) = sphPullback F := by
  funext φ θ
  exact dfsSphereExtend_eq_self (sphPullback F)
    (sphPullback_periodic_phi F) (sphPullback_periodic_theta F) (sphPullback_glide F) φ θ

/-- Repaired Double Fourier Sphere extension $\tilde{f}$ for the disk on $\mathbb{R}^2$,
reducing $\phi \bmod 2\pi$ to $[0, 2\pi)$ and applying the four
block-mirror branches in $(\phi', \rho)$. -/
noncomputable def dfsDiskExtend {E : Type*} (f : ℝ → ℝ → E) (φ ρ : ℝ) : E :=
  let φ' := modTwoPi φ
  if 0 ≤ ρ then
    if φ' ≤ Real.pi then dfsBlockG Real.pi f φ' ρ
    else dfsBlockH Real.pi f (φ' - Real.pi) ρ
  else
    if φ' ≤ Real.pi then dfsBlockH Real.pi f φ' (-ρ)
    else dfsBlockG Real.pi f (φ' - Real.pi) (-ρ)

theorem dfsDiskExtend_def {E : Type*} (f : ℝ → ℝ → E) (φ ρ : ℝ) :
    dfsDiskExtend f φ ρ =
      let φ' := modTwoPi φ
      if 0 ≤ ρ then
        if φ' ≤ Real.pi then dfsBlockG Real.pi f φ' ρ
        else dfsBlockH Real.pi f (φ' - Real.pi) ρ
      else
        if φ' ≤ Real.pi then dfsBlockH Real.pi f φ' (-ρ)
        else dfsBlockG Real.pi f (φ' - Real.pi) (-ρ) :=
  rfl

/-- $2\pi$-periodicity of `dfsDiskExtend` in $\phi$. -/
@[simp, grind =]
theorem dfsDiskExtend_periodic_phi {E : Type*} (f : ℝ → ℝ → E) (φ ρ : ℝ) :
    dfsDiskExtend f (φ + 2 * Real.pi) ρ = dfsDiskExtend f φ ρ := by
  simp only [dfsDiskExtend_def, modTwoPi_add_two_pi]

/-- Quadrant 1 of `dfsDiskExtend` on `[0, π] × [0, ∞)` equals `dfsBlockG Real.pi f φ ρ`. -/
theorem dfsDiskExtend_q1 {E : Type*} (f : ℝ → ℝ → E) {φ ρ : ℝ}
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) (hρ0 : 0 ≤ ρ) :
    dfsDiskExtend f φ ρ = dfsBlockG Real.pi f φ ρ := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self hφ0 (by linarith [Real.pi_pos])
  simp [dfsDiskExtend_def, hφ', hρ0, hφpi]

/-- Quadrant 2 of `dfsDiskExtend` on `(π, 2π) × [0, ∞)` equals `dfsBlockH Real.pi f (φ - π) ρ`. -/
theorem dfsDiskExtend_q2 {E : Type*} (f : ℝ → ℝ → E) {φ ρ : ℝ}
    (hφpi : Real.pi < φ) (hφ2pi : φ < 2 * Real.pi) (hρ0 : 0 ≤ ρ) :
    dfsDiskExtend f φ ρ = dfsBlockH Real.pi f (φ - Real.pi) ρ := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self (by linarith [Real.pi_pos]) hφ2pi
  have hnot : ¬ φ ≤ Real.pi := not_le_of_gt hφpi
  simp [dfsDiskExtend_def, hφ', hρ0, hnot]

/-- Quadrant 3 of `dfsDiskExtend` on `(π, 2π) × (-∞, 0)` equals
`dfsBlockG Real.pi f (φ - π) (-ρ)`. -/
theorem dfsDiskExtend_q3 {E : Type*} (f : ℝ → ℝ → E) {φ ρ : ℝ}
    (hφpi : Real.pi < φ) (hφ2pi : φ < 2 * Real.pi) (hρneg : ρ < 0) :
    dfsDiskExtend f φ ρ = dfsBlockG Real.pi f (φ - Real.pi) (-ρ) := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self (by linarith [Real.pi_pos]) hφ2pi
  have hnot_ρ : ¬ 0 ≤ ρ := not_le_of_gt hρneg
  have hnot_φ : ¬ φ ≤ Real.pi := not_le_of_gt hφpi
  simp [dfsDiskExtend_def, hφ', hnot_ρ, hnot_φ]

/-- Quadrant 4 of `dfsDiskExtend` on `[0, π] × (-∞, 0)` equals `dfsBlockH Real.pi f φ (-ρ)`. -/
theorem dfsDiskExtend_q4 {E : Type*} (f : ℝ → ℝ → E) {φ ρ : ℝ}
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) (hρneg : ρ < 0) :
    dfsDiskExtend f φ ρ = dfsBlockH Real.pi f φ (-ρ) := by
  have hφ' : modTwoPi φ = φ := modTwoPi_eq_self hφ0 (by linarith [Real.pi_pos])
  have hnot_ρ : ¬ 0 ≤ ρ := not_le_of_gt hρneg
  simp [dfsDiskExtend_def, hφ', hnot_ρ, hφpi]

/-- Fixed-point theorem: if `f` is `2π`-periodic in `φ` and glide-reflection invariant
`f (φ + π) (-ρ) = f φ ρ`, then `dfsDiskExtend f φ ρ = f φ ρ` everywhere. -/
theorem dfsDiskExtend_eq_self {E : Type*} (f : ℝ → ℝ → E)
    (hper_φ : ∀ φ ρ : ℝ, f (φ + 2 * Real.pi) ρ = f φ ρ)
    (hglide : ∀ φ ρ : ℝ, f (φ + Real.pi) (-ρ) = f φ ρ) (φ ρ : ℝ) :
    dfsDiskExtend f φ ρ = f φ ρ := by
  obtain ⟨kφ, hkφ⟩ := modTwoPi_eq_sub_int φ
  have hf_shift : ∀ y : ℝ, f (modTwoPi φ) y = f φ y := by
    intro y
    rw [hkφ]
    have ha : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [ha, periodic_int_phi f hper_φ]
  rw [dfsDiskExtend_def]
  dsimp only
  split_ifs with hρ hφ₁ hφ₂
  · rw [dfsBlockG_apply, hf_shift]
  · rw [dfsBlockH_apply]
    have hadd : modTwoPi φ - Real.pi + Real.pi = modTwoPi φ := by ring
    rw [hadd, hf_shift]
  · rw [dfsBlockH_apply, hglide, hf_shift]
  · rw [dfsBlockG_apply]
    have h1 : modTwoPi φ - Real.pi + Real.pi = modTwoPi φ := by ring
    have h2 := hglide (modTwoPi φ - Real.pi) (-ρ)
    rw [h1, neg_neg] at h2
    rw [← h2, hf_shift]

/-- `dfsDiskExtend (diskPullback F) = diskPullback F` for every function `F : UnitDisk2 → E`. -/
@[simp, grind =]
theorem dfsDiskExtend_diskPullback {E : Type*} (F : UnitDisk2 → E) :
    dfsDiskExtend (diskPullback F) = diskPullback F := by
  funext φ ρ
  exact dfsDiskExtend_eq_self (diskPullback F)
    (diskPullback_periodic_phi F) (diskPullback_glide F) φ ρ

/-- The spherical parameterization restricted to the compact rectangle
`[0, 2π] × [0, π]` is a topological quotient map onto `Sphere2`. -/
theorem isQuotientMap_sphToSphere_Icc :
    Topology.IsQuotientMap
      (fun p : (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi) ↦
        sphToSphere p.1.1 p.1.2) := by
  have hcomp : CompactSpace (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ ?_
  · rintro ⟨y, hy⟩
    obtain ⟨⟨p1, p2⟩, hp, hpy⟩ := surjOn_sphToSphere_Icc (Set.mem_univ ⟨y, hy⟩)
    exact ⟨⟨(p1, p2), hp⟩, hpy⟩
  · exact continuous_sphToSphere.comp continuous_subtype_val

/-- The polar parameterization restricted to `[0, 2π] × [0, 1]` is a topological quotient map onto
`UnitDisk2`. -/
theorem isQuotientMap_polarToDisk_Icc :
    Topology.IsQuotientMap
      (fun p : (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) ↦
        (⟨polarPoint p.1.1 p.1.2,
          polarPoint_mem_unitDisk2 (abs_le.mpr ⟨by linarith [p.2.2.1], p.2.2.2⟩)⟩ :
          UnitDisk2)) := by
  have hcomp : CompactSpace (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ ?_
  · rintro ⟨y, hy⟩
    obtain ⟨⟨p1, p2⟩, hp, hpy⟩ := surjOn_polarToDisk_Icc (Set.mem_univ ⟨y, hy⟩)
    refine ⟨⟨(p1, p2), hp⟩, Subtype.ext ?_⟩
    have hclamp : max (-1) (min 1 p2) = p2 := by
      rw [min_eq_right hp.2.2, max_eq_right (by linarith [hp.2.1])]
    have hpy' := congrArg Subtype.val hpy
    dsimp only at hpy' ⊢
    rwa [hclamp] at hpy'
  · exact (continuous_polarPoint.comp continuous_subtype_val).subtype_mk _

/-! ### 4. Compiling Counterexamples for Section 2 Piecewise DFS Typos -/

/-- Counterexample for `\label{eq:ftilde_sph}` (`paper.tex`, line 424): for the continuous
coordinate function $F(x, y, z) = x$ on `Sphere2`, at $(\phi, \theta) = (\pi/2, -\pi/2) \in
[0, \pi] \times [-\pi, 0]$, the literal printed fourth branch $h(\phi + \phi, -\theta)$ evaluates
to $1$, disagreeing with the glide reflection $h(\phi, -\theta) = 0$. -/
theorem erratum_ftilde_sph_fourth_branch :
    let F : Sphere2 → ℂ := fun p ↦ ((p.1 0 : ℝ) : ℂ)
    let f : ℝ → ℝ → ℂ := sphPullback F
    let h : ℝ → ℝ → ℂ := dfsBlockH Real.pi f
    h (Real.pi / 2 + Real.pi / 2) (-(-Real.pi / 2)) ≠
      dfsSphereExtend f (Real.pi / 2) (-Real.pi / 2) := by
  dsimp only
  have h1 : dfsBlockH Real.pi (sphPullback fun p : Sphere2 ↦ ((p.1 0 : ℝ) : ℂ))
      (Real.pi / 2 + Real.pi / 2) (-(-Real.pi / 2)) = 1 := by
    simp only [dfsBlockH_apply, sphPullback_def, sphToSphere_def, sphPoint_apply_zero]
    have ha : Real.pi / 2 + Real.pi / 2 + Real.pi = 2 * Real.pi := by ring
    have hb : -(-Real.pi / 2) = Real.pi / 2 := by ring
    rw [ha, hb, Real.cos_two_pi, Real.sin_pi_div_two]
    norm_num
  have h2 : dfsSphereExtend (sphPullback fun p : Sphere2 ↦ ((p.1 0 : ℝ) : ℂ))
      (Real.pi / 2) (-Real.pi / 2) = 0 := by
    rw [dfsSphereExtend_sphPullback]
    simp only [sphPullback_def, sphToSphere_def, sphPoint_apply_zero, Real.cos_pi_div_two]
    norm_num
  rw [h1, h2]
  exact one_ne_zero

/-- Counterexample for `\label{eq:ftilde_disk}` (`paper.tex`, line 461): for the continuous
coordinate function $F(x, y) = x$ on `UnitDisk2`, at $(\phi, \rho) = (3\pi/2, 1) \in
[\pi, 2\pi] \times [0, 1]$, the literal printed second branch $h(\phi - \rho, \rho)$ evaluates to
$\sin 1 \ne 0$, disagreeing with $h(\phi - \pi, \rho) = 0$. -/
theorem erratum_ftilde_disk_second_branch :
    let F : UnitDisk2 → ℂ := fun p ↦ ((p.1 0 : ℝ) : ℂ)
    let f : ℝ → ℝ → ℂ := diskPullback F
    let h : ℝ → ℝ → ℂ := dfsBlockH Real.pi f
    h (3 * Real.pi / 2 - 1) 1 ≠ dfsDiskExtend f (3 * Real.pi / 2) 1 := by
  dsimp only
  have h1 : dfsBlockH Real.pi (diskPullback fun p : UnitDisk2 ↦ ((p.1 0 : ℝ) : ℂ))
      (3 * Real.pi / 2 - 1) 1 = (Real.sin 1 : ℂ) := by
    rw [dfsBlockH_apply, diskPullback_of_abs_le _ _ _ (by norm_num)]
    simp only [polarPoint_apply_zero]
    have ha : 3 * Real.pi / 2 - 1 + Real.pi = -(1 - Real.pi / 2) + 2 * Real.pi := by ring
    rw [ha, Real.cos_add_two_pi, Real.cos_neg, Real.cos_sub_pi_div_two]
    push_cast
    ring
  have h2 : dfsDiskExtend (diskPullback fun p : UnitDisk2 ↦ ((p.1 0 : ℝ) : ℂ))
      (3 * Real.pi / 2) 1 = 0 := by
    rw [dfsDiskExtend_diskPullback, diskPullback_of_abs_le _ _ _ (by norm_num)]
    simp only [polarPoint_apply_zero]
    have ha : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [ha, Real.cos_add_pi, Real.cos_pi_div_two]
    norm_num
  rw [h1, h2]
  intro hsin
  have hsin_r : Real.sin 1 = 0 := Complex.ofReal_eq_zero.mp hsin
  have hpos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

/-- Counterexample for `\label{eq:ftilde_disk}` (`paper.tex`, line 463): for the continuous
coordinate function $F(x, y) = x$ on `UnitDisk2`, at $(\phi, \rho) = (0, -1) \in
[0, \pi] \times [-1, 0]$, the literal printed fourth branch $h(\phi + \pi, -\rho)$ evaluates to
$1$, disagreeing with the glide reflection $h(\phi, -\rho) = -1$. -/
theorem erratum_ftilde_disk_fourth_branch :
    let F : UnitDisk2 → ℂ := fun p ↦ ((p.1 0 : ℝ) : ℂ)
    let f : ℝ → ℝ → ℂ := diskPullback F
    let h : ℝ → ℝ → ℂ := dfsBlockH Real.pi f
    h (0 + Real.pi) (-(-1 : ℝ)) ≠ dfsDiskExtend f 0 (-1) := by
  dsimp only
  have h1 : dfsBlockH Real.pi (diskPullback fun p : UnitDisk2 ↦ ((p.1 0 : ℝ) : ℂ))
      (0 + Real.pi) (-(-1 : ℝ)) = 1 := by
    rw [dfsBlockH_apply, diskPullback_of_abs_le _ _ _ (by norm_num)]
    simp only [polarPoint_apply_zero]
    have ha : 0 + Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [ha, Real.cos_two_pi]
    norm_num
  have h2 : dfsDiskExtend (diskPullback fun p : UnitDisk2 ↦ ((p.1 0 : ℝ) : ℂ)) 0 (-1) = -1 := by
    rw [dfsDiskExtend_diskPullback, diskPullback_of_abs_le _ _ _ (by norm_num)]
    simp only [polarPoint_apply_zero, Real.cos_zero]
    norm_num
  rw [h1, h2]
  norm_num

end Papers.arxiv_2410_05439.DoubleFourierSphere
