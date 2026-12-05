module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio Quarteroni, "Robust Radial Basis
Function Interpolation Based on Geodesic Distance for the Numerical Coupling of Multiphysics
Problems", arXiv:2403.03665, https://arxiv.org/abs/2403.03665 (DOI: 10.1137/24m1643888).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, algorithms, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Order.Star.Real

/-!
# Slit-Toroid Benchmark and Whole-Heart Cardiac Electromechanics Coupling

Formalization of the numerical benchmark geometries, discontinuous test fields, and multiphysics
cardiac electromechanics coupling operators from Michele Bucelli, Francesco Regazzoni, Luca Dede',
and Alfio Quarteroni, *Robust radial basis function interpolation based on geodesic distance for
the numerical coupling of multiphysics problems*
(`paper-rbf-geodesic.tex`).

1. **Idealized Slit-Toroid Benchmark (`Section 4.1`)**:
   - The open square-cross-section slit-toroid domain `Papers.«arxiv-2403.03665».slitToroidDomain`
     in
     `EuclideanSpace ℝ (Fin 3)`, its openness, nonemptiness, exclusion of the singular vertical
     axis `x = z = 0` when `halfSide ≤ rMajor`, and inclusion in the slit-plane complement when
     `0 ≤ slitHalfWidth`.
   - The five-branch four-quadrant angle field `Papers.«arxiv-2403.03665».atan2Benchmark`
     (`arctan_2(z, -x)`),
     its independence of `y`, its exact bridge
     `Papers.«arxiv-2403.03665».atan2Benchmark_eq_complex_arg` to
     `Complex.arg ⟨-p 0, p 2⟩` away from `p 0 = p 2 = 0`, its `(-π, π]` range, continuity on the
     slit complement and on `slitToroidDomain`, and its sharp `2π` jump discontinuity across the
     slit `{p | 0 < p 0 ∧ p 2 = 0}` as opposite slit-face points approach Euclidean distance `0`.

2. **Whole-Heart Cardiac Electromechanics Coupling (`Section 4.2` & `Appendix A`)**:
   - Deformation Jacobian `Papers.«arxiv-2403.03665».jacobianDet` bridged to
     `Matrix.deformationMatrix χ X = 1 + Matrix.displacementMatrix χ X` from
     `PaperLib.Analysis.Matrix.ContinuumStrain`.
   - Myocardial subdomain union `Papers.«arxiv-2403.03665».myocardialUnion`, regional
     ventricular/atrial field
     selector `Papers.«arxiv-2403.03665».piecewiseMyocardialField`, sarcomere length
     `Papers.«arxiv-2403.03665».sarcomereLength` with `O(3)` rotation invariance, and four-chamber
     3D–0D volume
     coupling `Papers.«arxiv-2403.03665».CardiacChamber` /
     `Papers.«arxiv-2403.03665».IsVolumeCoupled`.
   - Normalized outer-product tensor `Papers.«arxiv-2403.03665».unitDyad`, deformed orthotropic
     myocardial
     conductivity `Papers.«arxiv-2403.03665».myocardialConductivity`, and Lagrangian
     mechano-electric pullback
     `Papers.«arxiv-2403.03665».pullbackConductivity`, together with the reference-frame
     simplification formula,
     symmetry and `Matrix.PosDef` strict ellipticity, isotropic orthonormal identity, objective
     `SO(3)` frame-indifference, epicardial normal Robin operator
     `Papers.«arxiv-2403.03665».normalProjector` /
     `Papers.«arxiv-2403.03665».epicardialRobinTraction`, and concrete `[Nontrivial]` positive and
     negative
     witnesses on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `Papers.«arxiv-2403.03665».slitToroidDomain`, `Papers.«arxiv-2403.03665».isOpen_slitToroidDomain`,
  `Papers.«arxiv-2403.03665».nonempty_slitToroidDomain`,
  `Papers.«arxiv-2403.03665».ne_zero_xz_of_mem_slitToroidDomain`,
  `Papers.«arxiv-2403.03665».slitToroidDomain_subset_slitComplement`.
- `Papers.«arxiv-2403.03665».atan2Benchmark`,
  `Papers.«arxiv-2403.03665».atan2Benchmark_eq_complex_arg`,
  `Papers.«arxiv-2403.03665».atan2Benchmark_mem_Ioc`,
  `Papers.«arxiv-2403.03665».continuousAt_atan2Benchmark`,
  `Papers.«arxiv-2403.03665».continuousOn_atan2Benchmark_slitComplement`,
  `Papers.«arxiv-2403.03665».continuousOn_atan2Benchmark_slitToroidDomain`,
  `Papers.«arxiv-2403.03665».tendsto_atan2Benchmark_slit_upper`,
  `Papers.«arxiv-2403.03665».tendsto_atan2Benchmark_slit_lower`,
  `Papers.«arxiv-2403.03665».not_continuousAt_atan2Benchmark_slit`,
  `Papers.«arxiv-2403.03665».dist_slit_opposite_points`,
  `Papers.«arxiv-2403.03665».tendsto_atan2Benchmark_slit_jump_two_pi`.
- `Papers.«arxiv-2403.03665».jacobianDet`,
  `Papers.«arxiv-2403.03665».jacobianDet_deformationMatrix_eq_det_one_add`,
  `Papers.«arxiv-2403.03665».myocardialUnion`, `Papers.«arxiv-2403.03665».piecewiseMyocardialField`,
  `Papers.«arxiv-2403.03665».sarcomereLength`,
  `Papers.«arxiv-2403.03665».sarcomereLength_mul_of_mem_orthogonalGroup`,
  `Papers.«arxiv-2403.03665».CardiacChamber`, `Papers.«arxiv-2403.03665».IsVolumeCoupled`,
  `Papers.«arxiv-2403.03665».IsVolumeCoupled.sum_eq`.
- `Papers.«arxiv-2403.03665».unitDyad`, `Papers.«arxiv-2403.03665».myocardialConductivity`,
  `Papers.«arxiv-2403.03665».pullbackConductivity`,
  `Papers.«arxiv-2403.03665».pullbackConductivity_myocardialConductivity`,
  `Papers.«arxiv-2403.03665».posDef_myocardialConductivity`,
  `Papers.«arxiv-2403.03665».posDef_pullbackConductivity`,
  `Papers.«arxiv-2403.03665».posDef_pullbackConductivity_myocardialConductivity`,
  `Papers.«arxiv-2403.03665».myocardialConductivity_one_isotropic`,
  `Papers.«arxiv-2403.03665».myocardialConductivity_mul_of_mem_orthogonalGroup`,
  `Papers.«arxiv-2403.03665».pullbackConductivity_mul_of_mem_specialOrthogonalGroup`,
  `Papers.«arxiv-2403.03665».pullbackConductivity_specialOrthogonalGroup_mul`.
- `Papers.«arxiv-2403.03665».normalProjector`,
  `Papers.«arxiv-2403.03665».normalProjector_mul_self_of_norm_one`,
  `Papers.«arxiv-2403.03665».epicardialRobinTraction`,
  `Papers.«arxiv-2403.03665».inner_epicardialRobinTraction_damping_nonneg`,
  `Papers.«arxiv-2403.03665».exists_posDef_anisotropic_myocardialConductivity`,
  `Papers.«arxiv-2403.03665».exists_singular_not_posDef_myocardialConductivity`,
  `Papers.«arxiv-2403.03665».exists_neg_det_posDef_dm_not_posDef_pullback`.

## Source correspondence

- `paper-rbf-geodesic.tex`, Section 4.1 (`\label{sec:ring}`,
  lines 377–394, Figure 2(a) `\label{fig:ring-domain}`, Eq. (15)):
  `slitToroidDomain`, `isOpen_slitToroidDomain`, `ne_zero_xz_of_mem_slitToroidDomain`,
  `atan2Benchmark`, `atan2Benchmark_eq_complex_arg`, `continuousOn_atan2Benchmark_slitToroidDomain`,
  `tendsto_atan2Benchmark_slit_upper`, `tendsto_atan2Benchmark_slit_lower`,
  `not_continuousAt_atan2Benchmark_slit`, `tendsto_atan2Benchmark_slit_jump_two_pi`.
- `paper-rbf-geodesic.tex`, Section 4.2 (`\label{sec:heart}`,
  lines 483–505, $\mathbf{F} = \mathbf{I} + \nabla\mathbf{d}$, $J = \det\mathbf{F}$):
  `jacobianDet`, `jacobianDet_deformationMatrix_eq_det_one_add`,
  `jacobianDet_deformationMatrix_comp`.
- `paper-rbf-geodesic.tex`, Appendix A (`\label{app:em-model}`,
  lines 615, 634–662, 676–702, 712–716, Eqs. (A.1)–(A.10)):
  - Anatomical union $\Omega_{\mathrm{myo}} = \Omega_{\mathrm{LA}} \cup \Omega_{\mathrm{RA}} \cup
    \Omega_{\mathrm{V}}$ (line 615): `myocardialUnion`.
  - Monodomain conductivity $\mathbf{D}_{\mathrm{m}}$ & Lagrangian MEF pullback
    $J\mathbf{F}^{-1}\mathbf{D}_{\mathrm{m}}\mathbf{F}^{-T}$ (`\label{eq:monodomain}`,
    Eqs. (A.1)–(A.2), lines 634–653): `unitDyad`, `myocardialConductivity`, `pullbackConductivity`,
    `pullbackConductivity_myocardialConductivity`, `posDef_myocardialConductivity`,
    `posDef_pullbackConductivity_myocardialConductivity`,
    `myocardialConductivity_one_isotropic`,
    `pullbackConductivity_mul_of_mem_specialOrthogonalGroup`.
  - Regional ventricular/atrial $I_{\mathrm{ion}}$ and $[\mathrm{Ca}^{2+}]_{\mathrm{i}}$
    (Eqs. (A.3) & (A.6), lines 655–682): `piecewiseMyocardialField`.
  - Sarcomere length $\mathrm{SL} = \mathrm{SL}_0\|\mathbf{F}\mathbf{f}_0\|$ (line 690):
    `sarcomereLength`, `sarcomereLength_pos`, `sarcomereLength_mul_of_mem_orthogonalGroup`.
  - Epicardial normal Robin boundary term $(\mathbf{n}\otimes\mathbf{n})(\mathbf{K}_{\mathrm{epi}}
    \mathbf{d} + \mathbf{C}_{\mathrm{epi}}\partial_t\mathbf{d})$ (Eq. (A.8), line 696):
    `normalProjector`, `epicardialRobinTraction`,
    `inner_epicardialRobinTraction_damping_nonneg`.
  - Four-chamber 3D–0D volume constraints $V_i^{\mathrm{3D}}(t) = V_i^{\mathrm{0D}}(t)$
    (Eq. (A.10), lines 712–716): `CardiacChamber`, `IsVolumeCoupled`, `IsVolumeCoupled.sum_eq`.

## Formalization notes

- In Section 4.1, Eq. (15) (line 388), $f(x, y, z) = \mathrm{arctan}_2(z, -x)$ is declared
  `undefined` along the vertical axis $x = z = 0$. In `Papers.«arxiv-2403.03665».atan2Benchmark`,
  this singular
  branch is totalized to `0`, while `Papers.«arxiv-2403.03665».ne_zero_xz_of_mem_slitToroidDomain`
  proves that
  $x = z = 0$ is strictly excluded from `slitToroidDomain rMajor halfSide slitHalfWidth` whenever
  `halfSide ≤ rMajor`, and all analytic properties (`atan2Benchmark_eq_complex_arg`,
  `atan2Benchmark_mem_Ioc`) explicitly guard against `p 0 = 0 ∧ p 2 = 0` via
  `p 0 ≠ 0 ∨ p 2 ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2403_03665

open Filter Matrix Topology
open scoped InnerProductSpace Real

/-! ### Square-Cross-Section Slit-Toroid Benchmark Domain -/

/-- The open square-cross-section slit-toroid domain in `EuclideanSpace ℝ (Fin 3)` of major radius
`rMajor`, cross-section half-side `halfSide`, and slit half-width `slitHalfWidth` removing the
closed slab `0 ≤ p 0 ∧ |p 2| ≤ slitHalfWidth`. -/
def slitToroidDomain (rMajor halfSide slitHalfWidth : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |Real.sqrt (p 0 ^ 2 + p 2 ^ 2) - rMajor| < halfSide ∧ |p 1| < halfSide ∧
    ¬ (0 ≤ p 0 ∧ |p 2| ≤ slitHalfWidth)}

theorem slitToroidDomain_def (rMajor halfSide slitHalfWidth : ℝ) :
    slitToroidDomain rMajor halfSide slitHalfWidth =
      {p | |Real.sqrt (p 0 ^ 2 + p 2 ^ 2) - rMajor| < halfSide ∧ |p 1| < halfSide ∧
        ¬ (0 ≤ p 0 ∧ |p 2| ≤ slitHalfWidth)} := rfl

@[simp, grind =]
theorem mem_slitToroidDomain_iff {rMajor halfSide slitHalfWidth : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ slitToroidDomain rMajor halfSide slitHalfWidth ↔
      |Real.sqrt (p 0 ^ 2 + p 2 ^ 2) - rMajor| < halfSide ∧ |p 1| < halfSide ∧
        ¬ (0 ≤ p 0 ∧ |p 2| ≤ slitHalfWidth) := Iff.rfl

private lemma continuous_toLp_fin3 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun t ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

/-- `slitToroidDomain rMajor halfSide slitHalfWidth` is an open subset of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_slitToroidDomain (rMajor halfSide slitHalfWidth : ℝ) :
    IsOpen (slitToroidDomain rMajor halfSide slitHalfWidth) := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) := PiLp.continuous_apply 2 _ 2
  have hrad : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      |Real.sqrt (p 0 ^ 2 + p 2 ^ 2) - rMajor|) :=
    (((hc0.pow 2).add (hc2.pow 2)).sqrt.sub continuous_const).abs
  have hOpen1 : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
      |Real.sqrt (p 0 ^ 2 + p 2 ^ 2) - rMajor| < halfSide} :=
    isOpen_lt hrad continuous_const
  have hOpen2 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | |p 1| < halfSide} :=
    isOpen_lt hc1.abs continuous_const
  have hClosedSlit : IsClosed {p : EuclideanSpace ℝ (Fin 3) |
      0 ≤ p 0 ∧ |p 2| ≤ slitHalfWidth} :=
    (isClosed_le continuous_const hc0).and (isClosed_le hc2.abs continuous_const)
  exact hOpen1.and (hOpen2.and hClosedSlit.isOpen_compl)

/-- When `0 < rMajor` and `0 < halfSide`, the slit-toroid domain is nonempty (containing the point
`![-rMajor, 0, 0]` opposite the slit). -/
theorem nonempty_slitToroidDomain {rMajor halfSide slitHalfWidth : ℝ}
    (hr : 0 < rMajor) (hh : 0 < halfSide) :
    (slitToroidDomain rMajor halfSide slitHalfWidth).Nonempty := by
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-rMajor, 0, 0]
  refine ⟨p, ?_⟩
  rw [mem_slitToroidDomain_iff]
  have hp0 : p 0 = -rMajor := rfl
  have hp1 : p 1 = 0 := rfl
  have hp2 : p 2 = 0 := rfl
  rw [hp0, hp1, hp2]
  have hsq : Real.sqrt ((-rMajor) ^ 2 + 0 ^ 2) = rMajor := by
    rw [zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq hr.le]
  rw [hsq, sub_self, abs_zero]
  exact ⟨hh, hh, fun h ↦ by linarith [h.1]⟩

/-- Points on the slit midplane `![rMajor, 0, 0]` lie outside `slitToroidDomain` whenever
`0 ≤ rMajor` and `0 ≤ slitHalfWidth`. -/
theorem not_mem_slitToroidDomain_slitCenter {rMajor halfSide slitHalfWidth : ℝ}
    (hr : 0 ≤ rMajor) (hs : 0 ≤ slitHalfWidth) :
    (WithLp.toLp 2 ![rMajor, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      slitToroidDomain rMajor halfSide slitHalfWidth := by
  rw [mem_slitToroidDomain_iff]
  rintro ⟨-, -, hslit⟩
  exact hslit ⟨hr, by simp [hs]⟩

/-- When `halfSide ≤ rMajor`, every point of `slitToroidDomain rMajor halfSide slitHalfWidth`
avoids the vertical axis `p 0 = 0 ∧ p 2 = 0`. -/
theorem ne_zero_xz_of_mem_slitToroidDomain {rMajor halfSide slitHalfWidth : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hr : halfSide ≤ rMajor)
    (hp : p ∈ slitToroidDomain rMajor halfSide slitHalfWidth) :
    p 0 ≠ 0 ∨ p 2 ≠ 0 := by
  by_contra! hzero
  rcases hzero with ⟨h0, h2⟩
  have habs : |Real.sqrt (p 0 ^ 2 + p 2 ^ 2) - rMajor| < halfSide := hp.1
  rw [h0, h2] at habs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero,
    zero_sub, abs_neg] at habs
  linarith [le_abs_self rMajor]

/-- When `0 ≤ slitHalfWidth`, every point of `slitToroidDomain rMajor halfSide slitHalfWidth`
belongs to the open slit complement `{p | p 0 < 0 ∨ p 2 ≠ 0}`. -/
theorem slitToroidDomain_subset_slitComplement {rMajor halfSide slitHalfWidth : ℝ}
    (hs : 0 ≤ slitHalfWidth) :
    slitToroidDomain rMajor halfSide slitHalfWidth ⊆
      {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0 ∨ p 2 ≠ 0} := by
  intro p hp
  have hslit := hp.2.2
  rw [not_and_or, not_le, not_le] at hslit
  exact hslit.imp id fun hz ↦ abs_pos.mp (lt_of_le_of_lt hs hz)

/-! ### Four-Quadrant `atan2Benchmark`, Exact `Complex.arg` Bridge, and `2π` Slit Jump -/

/-- Four-quadrant benchmark angle field `arctan_2(p 2, -p 0)` on `EuclideanSpace ℝ (Fin 3)` with
five explicit trigonometric branches away from `p 0 = 0 ∧ p 2 = 0` (and totalized value `0` on the
axis `p 0 = 0 ∧ p 2 = 0`). -/
noncomputable def atan2Benchmark (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if p 0 < 0 then Real.arctan (-p 2 / p 0)
  else if 0 < p 0 then
    if 0 ≤ p 2 then Real.arctan (-p 2 / p 0) + Real.pi
    else Real.arctan (-p 2 / p 0) - Real.pi
  else if 0 < p 2 then Real.pi / 2
  else if p 2 < 0 then -Real.pi / 2
  else 0

theorem atan2Benchmark_def (p : EuclideanSpace ℝ (Fin 3)) :
    atan2Benchmark p =
      if p 0 < 0 then Real.arctan (-p 2 / p 0)
      else if 0 < p 0 then
        if 0 ≤ p 2 then Real.arctan (-p 2 / p 0) + Real.pi
        else Real.arctan (-p 2 / p 0) - Real.pi
      else if 0 < p 2 then Real.pi / 2
      else if p 2 < 0 then -Real.pi / 2
      else 0 := rfl

/-- Branch evaluation of `atan2Benchmark` in the half-space `p 0 < 0`. -/
theorem atan2Benchmark_of_lt_zero {p : EuclideanSpace ℝ (Fin 3)} (hx : p 0 < 0) :
    atan2Benchmark p = Real.arctan (-p 2 / p 0) := by
  rw [atan2Benchmark_def, ite_eq_left hx]

/-- Branch evaluation of `atan2Benchmark` in the quadrant `0 < p 0` and `0 ≤ p 2`. -/
theorem atan2Benchmark_of_gt_zero_nonneg {p : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < p 0) (hz : 0 ≤ p 2) :
    atan2Benchmark p = Real.arctan (-p 2 / p 0) + Real.pi := by
  rw [atan2Benchmark_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx, ite_eq_left hz]

/-- Branch evaluation of `atan2Benchmark` in the quadrant `0 < p 0` and `p 2 < 0`. -/
theorem atan2Benchmark_of_gt_zero_lt_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < p 0) (hz : p 2 < 0) :
    atan2Benchmark p = Real.arctan (-p 2 / p 0) - Real.pi := by
  rw [atan2Benchmark_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx,
    ite_eq_right (not_le_of_gt hz)]

/-- Branch evaluation of `atan2Benchmark` on the positive half-plane `p 0 = 0` and `0 < p 2`. -/
theorem atan2Benchmark_of_eq_zero_pos {p : EuclideanSpace ℝ (Fin 3)}
    (hx : p 0 = 0) (hz : 0 < p 2) :
    atan2Benchmark p = Real.pi / 2 := by
  rw [atan2Benchmark_def, hx, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0),
    ite_eq_left hz]

/-- Branch evaluation of `atan2Benchmark` on the negative half-plane `p 0 = 0` and `p 2 < 0`. -/
theorem atan2Benchmark_of_eq_zero_neg {p : EuclideanSpace ℝ (Fin 3)}
    (hx : p 0 = 0) (hz : p 2 < 0) :
    atan2Benchmark p = -Real.pi / 2 := by
  rw [atan2Benchmark_def, hx, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0),
    ite_eq_right (not_lt_of_gt hz), ite_eq_left hz]

/-- Totalized fallback value of `atan2Benchmark` on the singular vertical axis `p 0 = 0` and
`p 2 = 0`. -/
theorem atan2Benchmark_of_eq_zero_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hx : p 0 = 0) (hz : p 2 = 0) :
    atan2Benchmark p = 0 := by
  rw [atan2Benchmark_def, hx, hz]
  simp

/-- `atan2Benchmark` depends only on the horizontal coordinates `p 0` and `p 2` and is independent
of the vertical coordinate `p 1`. -/
theorem atan2Benchmark_indep_y {p q : EuclideanSpace ℝ (Fin 3)}
    (hx : p 0 = q 0) (hz : p 2 = q 2) :
    atan2Benchmark p = atan2Benchmark q := by
  simp only [atan2Benchmark_def, hx, hz]

private lemma complex_arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.arg w = Real.arctan (w.im / w.re) := by
  have habs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [abs_lt] at habs
  rw [← Complex.tan_arg w, Real.arctan_tan habs.1 habs.2]

/-- Exact bridge between the five-branch formula `atan2Benchmark p` and `Complex.arg ⟨-p 0, p 2⟩`
for every point `p` off the singular axis `p 0 = 0 ∧ p 2 = 0`. -/
theorem atan2Benchmark_eq_complex_arg {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ≠ 0 ∨ p 2 ≠ 0) :
    atan2Benchmark p = Complex.arg ⟨-p 0, p 2⟩ := by
  rcases lt_trichotomy (p 0) 0 with hx | hx | hx
  · rw [atan2Benchmark_of_lt_zero hx]
    have hre : 0 < (⟨-p 0, p 2⟩ : ℂ).re := neg_pos.mpr hx
    rw [complex_arg_eq_arctan_of_re_pos hre]
    simp [div_neg, neg_div]
  · rcases hp with hp0 | hp2
    · exact absurd hx hp0
    · rcases lt_or_gt_of_ne hp2 with hz | hz
      · rw [atan2Benchmark_of_eq_zero_neg hx hz]
        have harg : Complex.arg ⟨-p 0, p 2⟩ = -(Real.pi / 2) :=
          Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp [hx], hz⟩
        linarith
      · rw [atan2Benchmark_of_eq_zero_pos hx hz]
        exact (Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp [hx], hz⟩).symm
  · rcases le_or_gt 0 (p 2) with hz | hz
    · rw [atan2Benchmark_of_gt_zero_nonneg hx hz]
      rcases eq_or_lt_of_le hz with hz0 | hzpos
      · rw [← hz0]
        have harg : Complex.arg (⟨-p 0, 0⟩ : ℂ) = Real.pi :=
          Complex.arg_eq_pi_iff.mpr ⟨neg_lt_zero.mpr hx, rfl⟩
        simp [harg]
      · set u : ℂ := ⟨p 0, -p 2⟩
        have hneg : (-u : ℂ) = ⟨-p 0, p 2⟩ := Complex.ext (by simp [u]) (by simp [u])
        have him : u.im < 0 := neg_lt_zero.mpr hzpos
        have hre : 0 < u.re := hx
        rw [← hneg, Complex.arg_neg_eq_arg_add_pi_of_im_neg him,
          complex_arg_eq_arctan_of_re_pos hre]
    · rw [atan2Benchmark_of_gt_zero_lt_zero hx hz]
      set u : ℂ := ⟨p 0, -p 2⟩
      have hneg : (-u : ℂ) = ⟨-p 0, p 2⟩ := Complex.ext (by simp [u]) (by simp [u])
      have him : 0 < u.im := neg_pos.mpr hz
      have hre : 0 < u.re := hx
      rw [← hneg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him,
        complex_arg_eq_arctan_of_re_pos hre]

/-- Away from `p 0 = 0 ∧ p 2 = 0`, `atan2Benchmark p` takes values in `(-π, π]`. -/
theorem atan2Benchmark_mem_Ioc {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ≠ 0 ∨ p 2 ≠ 0) :
    atan2Benchmark p ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [atan2Benchmark_eq_complex_arg hp]
  exact Complex.arg_mem_Ioc _

/-- Uniform bound `|atan2Benchmark p| ≤ π` for all `p : EuclideanSpace ℝ (Fin 3)`. -/
theorem abs_atan2Benchmark_le_pi (p : EuclideanSpace ℝ (Fin 3)) :
    |atan2Benchmark p| ≤ Real.pi := by
  by_cases hp : p 0 = 0 ∧ p 2 = 0
  · rw [atan2Benchmark_of_eq_zero_eq_zero hp.1 hp.2, abs_zero]
    exact Real.pi_pos.le
  · rw [not_and_or, ← ne_eq, ← ne_eq] at hp
    rw [atan2Benchmark_eq_complex_arg hp]
    exact Complex.abs_arg_le_pi _

/-- `atan2Benchmark` is continuous at every point `p` in the slit complement
`p 0 < 0 ∨ p 2 ≠ 0`. -/
theorem continuousAt_atan2Benchmark {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 < 0 ∨ p 2 ≠ 0) :
    ContinuousAt atan2Benchmark p := by
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) := PiLp.continuous_apply 2 _ 0
  have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) := PiLp.continuous_apply 2 _ 2
  let φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun q ↦ ⟨-q 0, q 2⟩
  have hφ : Continuous φ := by
    have heq : φ = fun q ↦ ((-q 0 : ℝ) : ℂ) + ((q 2 : ℝ) : ℂ) * Complex.I := by
      funext q
      exact Complex.mk_eq_add_mul_I (-q 0) (q 2)
    rw [heq]
    exact (Complex.continuous_ofReal.comp hc0.neg).add
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const)
  have hslit : φ p ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact hp.imp neg_pos.mpr id
  have harg : ContinuousAt (Complex.arg ∘ φ) p :=
    ContinuousAt.comp (Complex.continuousAt_arg hslit) hφ.continuousAt
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 < 0 ∨ q 2 ≠ 0} :=
    (isOpen_lt hc0 continuous_const).union (isOpen_ne_fun hc2 continuous_const)
  have hev : (Complex.arg ∘ φ) =ᶠ[𝓝 p] atan2Benchmark := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (atan2Benchmark_eq_complex_arg (hq.imp ne_of_lt id)).symm
  exact harg.congr hev

/-- `atan2Benchmark` is continuous on the slit complement `{p | p 0 < 0 ∨ p 2 ≠ 0}`. -/
theorem continuousOn_atan2Benchmark_slitComplement :
    ContinuousOn atan2Benchmark {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0 ∨ p 2 ≠ 0} :=
  fun _ hp ↦ (continuousAt_atan2Benchmark hp).continuousWithinAt

/-- When `0 ≤ slitHalfWidth`, `atan2Benchmark` is continuous on
`slitToroidDomain rMajor halfSide slitHalfWidth`. -/
theorem continuousOn_atan2Benchmark_slitToroidDomain {rMajor halfSide slitHalfWidth : ℝ}
    (hs : 0 ≤ slitHalfWidth) :
    ContinuousOn atan2Benchmark (slitToroidDomain rMajor halfSide slitHalfWidth) :=
  continuousOn_atan2Benchmark_slitComplement.mono (slitToroidDomain_subset_slitComplement hs)

/-- Approaching the slit `{p | 0 < p 0 ∧ p 2 = 0}` from above (`ε → 0⁺`), `atan2Benchmark`
converges to `π`. -/
theorem tendsto_atan2Benchmark_slit_upper {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, ε]))
      (𝓝[Set.Ioi 0] 0) (𝓝 Real.pi) := by
  have hev : (fun ε : ℝ ↦ Real.arctan (-ε / x₀) + Real.pi) =ᶠ[𝓝[Set.Ioi 0] 0]
      fun ε : ℝ ↦ atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, ε]) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (atan2Benchmark_of_gt_zero_nonneg (p := WithLp.toLp 2 ![x₀, y₀, ε]) hx₀ hε.le).symm
  have hcont : Continuous (fun ε : ℝ ↦ Real.arctan (-ε / x₀) + Real.pi) :=
    (Real.continuous_arctan.comp (continuous_neg.div_const x₀)).add continuous_const
  have h0 : Tendsto (fun ε : ℝ ↦ Real.arctan (-ε / x₀) + Real.pi) (𝓝 0) (𝓝 Real.pi) := by
    simpa using hcont.tendsto (0 : ℝ)
  exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' hev

/-- Approaching the slit `{p | 0 < p 0 ∧ p 2 = 0}` from below (`-ε` with `ε → 0⁺`),
`atan2Benchmark` converges to `-π`. -/
theorem tendsto_atan2Benchmark_slit_lower {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, -ε]))
      (𝓝[Set.Ioi 0] 0) (𝓝 (-Real.pi)) := by
  have hev : (fun ε : ℝ ↦ Real.arctan (ε / x₀) - Real.pi) =ᶠ[𝓝[Set.Ioi 0] 0]
      fun ε : ℝ ↦ atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, -ε]) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hval := atan2Benchmark_of_gt_zero_lt_zero
      (p := WithLp.toLp 2 ![x₀, y₀, -ε]) hx₀ (neg_lt_zero.mpr hε)
    change atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, -ε]) = Real.arctan (-(-ε) / x₀) - Real.pi
      at hval
    rw [neg_neg] at hval
    exact hval.symm
  have hcont : Continuous (fun ε : ℝ ↦ Real.arctan (ε / x₀) - Real.pi) :=
    (Real.continuous_arctan.comp (continuous_id.div_const x₀)).sub continuous_const
  have h0 : Tendsto (fun ε : ℝ ↦ Real.arctan (ε / x₀) - Real.pi) (𝓝 0) (𝓝 (-Real.pi)) := by
    simpa using hcont.tendsto (0 : ℝ)
  exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' hev

/-- `atan2Benchmark` is discontinuous at every point `(x₀, y₀, 0)` on the slit half-plane
`0 < x₀`. -/
theorem not_continuousAt_atan2Benchmark_slit {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ : ℝ) :
    ¬ ContinuousAt atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, 0]) := by
  intro hc
  have hval0 : atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, 0]) = Real.pi := by
    have h := atan2Benchmark_of_gt_zero_nonneg (p := WithLp.toLp 2 ![x₀, y₀, 0]) hx₀ le_rfl
    change atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, 0]) = Real.arctan (-(0 : ℝ) / x₀) + Real.pi at h
    simpa using h
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε ↦ WithLp.toLp 2 ![x₀, y₀, -ε]
  have hγ : Continuous γ :=
    continuous_toLp_fin3 continuous_const continuous_const continuous_neg
  have hγ0 : γ 0 = WithLp.toLp 2 ![x₀, y₀, 0] := by simp [γ]
  have hcγ : ContinuousAt (atan2Benchmark ∘ γ) 0 :=
    ContinuousAt.comp (hγ0.symm ▸ hc) hγ.continuousAt
  rw [ContinuousAt, Function.comp_apply, hγ0, hval0] at hcγ
  have htend_pi : Tendsto (atan2Benchmark ∘ γ) (𝓝[Set.Ioi 0] 0) (𝓝 Real.pi) :=
    tendsto_nhdsWithin_of_tendsto_nhds hcγ
  have heq : Real.pi = -Real.pi :=
    tendsto_nhds_unique' (nhdsWithin_Ioi_neBot le_rfl) htend_pi
      (tendsto_atan2Benchmark_slit_lower hx₀ y₀)
  linarith [Real.pi_pos]

/-- Euclidean distance between opposite slit-offset points `![x₀, y₀, ε]` and `![x₀, y₀, -ε]` is
`2 * ε` for `0 ≤ ε`. -/
theorem dist_slit_opposite_points (x₀ y₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    dist (WithLp.toLp 2 ![x₀, y₀, ε] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![x₀, y₀, -ε]) = 2 * ε := by
  rw [dist_eq_norm]
  set d : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![x₀, y₀, ε] - WithLp.toLp 2 ![x₀, y₀, -ε]
  have hd0 : d 0 = 0 := sub_self x₀
  have hd1 : d 1 = 0 := sub_self y₀
  have hd2 : d 2 = 2 * ε := by change ε - -ε = 2 * ε; ring
  have hsq : ‖d‖ ^ 2 = (2 * ε) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hd0, hd1, hd2]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- As `ε → 0⁺`, the Euclidean distance between opposite slit-offset points `![x₀, y₀, ε]` and
`![x₀, y₀, -ε]` converges to `0`. -/
theorem tendsto_dist_slit_opposite_zero (x₀ y₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      dist (WithLp.toLp 2 ![x₀, y₀, ε] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![x₀, y₀, -ε]))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hev : (fun ε : ℝ ↦ 2 * ε) =ᶠ[𝓝[Set.Ioi 0] 0] fun ε : ℝ ↦
      dist (WithLp.toLp 2 ![x₀, y₀, ε] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![x₀, y₀, -ε]) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (dist_slit_opposite_points x₀ y₀ hε.le).symm
  have h0 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 0) (𝓝 (2 * (0 : ℝ))) :=
    (continuous_const.mul continuous_id').tendsto 0
  rw [mul_zero] at h0
  exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' hev

/-- As `ε → 0⁺`, while the Euclidean distance between `![x₀, y₀, ε]` and `![x₀, y₀, -ε]` vanishes,
the jump `atan2Benchmark ![x₀, y₀, ε] - atan2Benchmark ![x₀, y₀, -ε]` converges to `2 * π`. -/
theorem tendsto_atan2Benchmark_slit_jump_two_pi {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, ε]) -
        atan2Benchmark (WithLp.toLp 2 ![x₀, y₀, -ε]))
      (𝓝[Set.Ioi 0] 0) (𝓝 (2 * Real.pi)) := by
  have hsub := (tendsto_atan2Benchmark_slit_upper hx₀ y₀).sub
    (tendsto_atan2Benchmark_slit_lower hx₀ y₀)
  have htwo : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rwa [htwo] at hsub

/-! ### Continuum Kinematics Bridge, Anatomical Subdomains, Sarcomere Length & Volume Coupling -/

/-- Determinant Jacobian `J = det F` of a `3 × 3` deformation gradient matrix `F`. -/
def jacobianDet (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := F.det

theorem jacobianDet_def (F : Matrix (Fin 3) (Fin 3) ℝ) : jacobianDet F = F.det := rfl

@[simp, grind =]
theorem jacobianDet_one : jacobianDet 1 = 1 := det_one

@[simp, grind =]
theorem jacobianDet_zero : jacobianDet 0 = 0 := det_zero

/-- Multiplicativity of `jacobianDet` under matrix multiplication. -/
theorem jacobianDet_mul (F G : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobianDet (F * G) = jacobianDet F * jacobianDet G := det_mul F G

@[simp, grind =]
theorem jacobianDet_transpose (F : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobianDet Fᵀ = jacobianDet F := det_transpose F

/-- For a differentiable 3D deformation `χ`, the Jacobian determinant of `Matrix.deformationMatrix`
equals `det (1 + Matrix.displacementMatrix χ X)`. -/
theorem jacobianDet_deformationMatrix_eq_det_one_add
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {X : EuclideanSpace ℝ (Fin 3)}
    (hχ : DifferentiableAt ℝ χ X) :
    jacobianDet (Matrix.deformationMatrix χ X) = (1 + Matrix.displacementMatrix χ X).det := by
  rw [jacobianDet_def, Matrix.deformationMatrix_eq_add_one hχ]

/-- At the identity deformation `id`, `jacobianDet (Matrix.deformationMatrix id X) = 1`. -/
theorem jacobianDet_deformationMatrix_id (X : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet (Matrix.deformationMatrix id X) = 1 := by
  rw [Matrix.deformationMatrix_id, jacobianDet_one]

/-- Chain-rule multiplicativity of `jacobianDet (Matrix.deformationMatrix ...)` for composable
differentiable 3D deformations. -/
theorem jacobianDet_deformationMatrix_comp
    {χ₁ χ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {X : EuclideanSpace ℝ (Fin 3)}
    (h₁ : DifferentiableAt ℝ χ₁ (χ₂ X)) (h₂ : DifferentiableAt ℝ χ₂ X) :
    jacobianDet (Matrix.deformationMatrix (χ₁ ∘ χ₂) X) =
      jacobianDet (Matrix.deformationMatrix χ₁ (χ₂ X)) *
        jacobianDet (Matrix.deformationMatrix χ₂ X) := by
  rw [Matrix.deformationMatrix_comp h₁ h₂, jacobianDet_mul]

/-- The myocardial subdomain `ΩLA ∪ ΩRA ∪ ΩV` formed as the union of the left atrium, right
atrium, and ventricles. -/
def myocardialUnion {E : Type*} (ΩLA ΩRA ΩV : Set E) : Set E := ΩLA ∪ ΩRA ∪ ΩV

theorem myocardialUnion_def {E : Type*} (ΩLA ΩRA ΩV : Set E) :
    myocardialUnion ΩLA ΩRA ΩV = ΩLA ∪ ΩRA ∪ ΩV := rfl

@[simp, grind =]
theorem mem_myocardialUnion_iff {E : Type*} {ΩLA ΩRA ΩV : Set E} {x : E} :
    x ∈ myocardialUnion ΩLA ΩRA ΩV ↔ x ∈ ΩLA ∨ x ∈ ΩRA ∨ x ∈ ΩV := by
  simp [myocardialUnion, or_assoc]

theorem subset_myocardialUnion_left {E : Type*} (ΩLA ΩRA ΩV : Set E) :
    ΩLA ⊆ myocardialUnion ΩLA ΩRA ΩV := fun _ hx ↦ mem_myocardialUnion_iff.mpr (Or.inl hx)

theorem subset_myocardialUnion_middle {E : Type*} (ΩLA ΩRA ΩV : Set E) :
    ΩRA ⊆ myocardialUnion ΩLA ΩRA ΩV :=
  fun _ hx ↦ mem_myocardialUnion_iff.mpr (Or.inr (Or.inl hx))

theorem subset_myocardialUnion_right {E : Type*} (ΩLA ΩRA ΩV : Set E) :
    ΩV ⊆ myocardialUnion ΩLA ΩRA ΩV :=
  fun _ hx ↦ mem_myocardialUnion_iff.mpr (Or.inr (Or.inr hx))

/-- Regional myocardial field selector evaluating `fV` on the ventricular subdomain `ΩV`,
`fAtria` on the atrial complement `(ΩLA ∪ ΩRA) \ ΩV`, and `0` outside the myocardium. -/
noncomputable def piecewiseMyocardialField {E α : Type*} [Zero α]
    (ΩV ΩLA ΩRA : Set E) (fV fAtria : E → α) (x : E) : α :=
  @ite _ (x ∈ ΩV) (Classical.propDecidable _) (fV x)
    (@ite _ (x ∈ ΩLA ∪ ΩRA) (Classical.propDecidable _) (fAtria x) 0)

theorem piecewiseMyocardialField_def {E α : Type*} [Zero α]
    (ΩV ΩLA ΩRA : Set E) (fV fAtria : E → α) (x : E) :
    piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria x =
      @ite _ (x ∈ ΩV) (Classical.propDecidable _) (fV x)
        (@ite _ (x ∈ ΩLA ∪ ΩRA) (Classical.propDecidable _) (fAtria x) 0) := rfl

/-- On the ventricular subdomain `ΩV`, `piecewiseMyocardialField` evaluates to `fV x`. -/
theorem piecewiseMyocardialField_of_mem_ventricles {E α : Type*} [Zero α]
    {ΩV ΩLA ΩRA : Set E} (fV fAtria : E → α) {x : E} (hx : x ∈ ΩV) :
    piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria x = fV x := by
  rw [piecewiseMyocardialField_def, ite_eq_left hx]

/-- On `(ΩLA ∪ ΩRA) \ ΩV`, `piecewiseMyocardialField` evaluates to `fAtria x`. -/
theorem piecewiseMyocardialField_of_mem_atria_of_not_mem {E α : Type*} [Zero α]
    {ΩV ΩLA ΩRA : Set E} (fV fAtria : E → α) {x : E}
    (hxA : x ∈ ΩLA ∪ ΩRA) (hxV : x ∉ ΩV) :
    piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria x = fAtria x := by
  rw [piecewiseMyocardialField_def, ite_eq_right hxV, ite_eq_left hxA]

/-- When `ΩV` is disjoint from `ΩLA ∪ ΩRA`, `piecewiseMyocardialField` evaluates to `fAtria x` at
every point of `ΩLA ∪ ΩRA`. -/
theorem piecewiseMyocardialField_of_mem_atria {E α : Type*} [Zero α]
    {ΩV ΩLA ΩRA : Set E} (hdisj : Disjoint ΩV (ΩLA ∪ ΩRA))
    (fV fAtria : E → α) {x : E} (hx : x ∈ ΩLA ∪ ΩRA) :
    piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria x = fAtria x :=
  piecewiseMyocardialField_of_mem_atria_of_not_mem fV fAtria hx
    (Set.disjoint_right.mp hdisj hx)

/-- Exact restriction equality `EqOn` of `piecewiseMyocardialField` to `fV` on `ΩV`. -/
theorem eqOn_piecewiseMyocardialField_ventricles {E α : Type*} [Zero α]
    (ΩV ΩLA ΩRA : Set E) (fV fAtria : E → α) :
    Set.EqOn (piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria) fV ΩV :=
  fun _ hx ↦ piecewiseMyocardialField_of_mem_ventricles fV fAtria hx

/-- Exact restriction equality `EqOn` of `piecewiseMyocardialField` to `fAtria` on `ΩLA ∪ ΩRA`
when `Disjoint ΩV (ΩLA ∪ ΩRA)`. -/
theorem eqOn_piecewiseMyocardialField_atria {E α : Type*} [Zero α]
    {ΩV ΩLA ΩRA : Set E} (hdisj : Disjoint ΩV (ΩLA ∪ ΩRA)) (fV fAtria : E → α) :
    Set.EqOn (piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria) fAtria (ΩLA ∪ ΩRA) :=
  fun _ hx ↦ piecewiseMyocardialField_of_mem_atria hdisj fV fAtria hx

/-- Outside `myocardialUnion ΩLA ΩRA ΩV`, `piecewiseMyocardialField` vanishes. -/
theorem piecewiseMyocardialField_of_not_mem_myocardialUnion {E α : Type*} [Zero α]
    {ΩV ΩLA ΩRA : Set E} (fV fAtria : E → α) {x : E}
    (hx : x ∉ myocardialUnion ΩLA ΩRA ΩV) :
    piecewiseMyocardialField ΩV ΩLA ΩRA fV fAtria x = 0 := by
  rw [mem_myocardialUnion_iff] at hx
  push Not at hx
  have hnotA : x ∉ ΩLA ∪ ΩRA := fun hA ↦ hA.elim hx.1 hx.2.1
  rw [piecewiseMyocardialField_def, ite_eq_right hx.2.2, ite_eq_right hnotA]

/-- Deformed sarcomere length `sl0 * ‖F f0‖` from reference sarcomere length `sl0`, deformation
gradient `F`, and reference fiber direction `f0`. -/
noncomputable def sarcomereLength (sl0 : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sl0 * ‖Matrix.toEuclideanLin F f0‖

theorem sarcomereLength_def (sl0 : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3)) :
    sarcomereLength sl0 F f0 = sl0 * ‖Matrix.toEuclideanLin F f0‖ := rfl

@[simp, grind =]
theorem sarcomereLength_zero_left (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3)) :
    sarcomereLength 0 F f0 = 0 := by simp [sarcomereLength]

@[simp, grind =]
theorem sarcomereLength_zero_right (sl0 : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    sarcomereLength sl0 F 0 = 0 := by simp [sarcomereLength]

theorem sarcomereLength_one (sl0 : ℝ) (f0 : EuclideanSpace ℝ (Fin 3)) :
    sarcomereLength sl0 1 f0 = sl0 * ‖f0‖ := by simp [sarcomereLength, Matrix.toEuclideanLin]

@[simp]
theorem sarcomereLength_one_of_norm_one (sl0 : ℝ) {f0 : EuclideanSpace ℝ (Fin 3)}
    (hf0 : ‖f0‖ = 1) :
    sarcomereLength sl0 1 f0 = sl0 := by rw [sarcomereLength_one, hf0, mul_one]

private lemma toEuclideanLin_injective_of_isUnit_det {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUnit F.det) :
    Function.Injective (Matrix.toEuclideanLin F) := by
  intro u v huv
  have hmul : F *ᵥ u.ofLp = F *ᵥ v.ofLp := congrArg WithLp.ofLp huv
  have hinj : Function.Injective F.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF)
  exact WithLp.ofLp_injective 2 (hinj hmul)

/-- Strict positivity of deformed sarcomere length when `0 < sl0`, `IsUnit F.det`, and `f0 ≠ 0`. -/
theorem sarcomereLength_pos {sl0 : ℝ} {F : Matrix (Fin 3) (Fin 3) ℝ}
    {f0 : EuclideanSpace ℝ (Fin 3)} (hsl0 : 0 < sl0) (hF : IsUnit F.det) (hf0 : f0 ≠ 0) :
    0 < sarcomereLength sl0 F f0 := by
  rw [sarcomereLength_def]
  refine mul_pos hsl0 (norm_pos_iff.mpr fun hzero ↦ hf0 ?_)
  exact toEuclideanLin_injective_of_isUnit_det hF (by simpa using hzero)

/-- Squared sarcomere length expressed via the right Cauchy–Green strain tensor `Fᵀ * F`. -/
theorem sarcomereLength_sq_eq_inner_rightCauchyGreen (sl0 : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 3)) :
    sarcomereLength sl0 F f0 ^ 2 =
      sl0 ^ 2 * ⟪f0, (Matrix.rightCauchyGreen F).toEuclideanLin f0⟫_ℝ := by
  rw [sarcomereLength_def, mul_pow, Matrix.inner_rightCauchyGreen_toEuclideanLin]

private lemma norm_toEuclideanLin_mul_of_mem_orthogonalGroup {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (Q * F) v‖ = ‖Matrix.toEuclideanLin F v‖ := by
  have hsq : ‖Matrix.toEuclideanLin (Q * F) v‖ ^ 2 = ‖Matrix.toEuclideanLin F v‖ ^ 2 := by
    rw [← Matrix.inner_rightCauchyGreen_toEuclideanLin,
      Matrix.rightCauchyGreen_mul_of_mem_orthogonalGroup hQ F,
      Matrix.inner_rightCauchyGreen_toEuclideanLin]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frame-indifference (`O(3)` left-invariance) of sarcomere length: `SL(Q * F) = SL(F)` for every
orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem sarcomereLength_mul_of_mem_orthogonalGroup (sl0 : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (f0 : EuclideanSpace ℝ (Fin 3)) :
    sarcomereLength sl0 (Q * F) f0 = sarcomereLength sl0 F f0 := by
  rw [sarcomereLength_def, sarcomereLength_def,
    norm_toEuclideanLin_mul_of_mem_orthogonalGroup hQ F f0]

/-- The four cardiac chambers in the whole-heart 3D mechanics and 0D circulation coupling. -/
inductive CardiacChamber where
  /-- Left atrium. -/
  | LA
  /-- Left ventricle. -/
  | LV
  /-- Right atrium. -/
  | RA
  /-- Right ventricle. -/
  | RV
  deriving DecidableEq

/-- Enumeration of the four cardiac chambers (`LA`, `LV`, `RA`, `RV`). -/
instance instFintypeCardiacChamber : Fintype CardiacChamber where
  elems := {.LA, .LV, .RA, .RV}
  complete x := by cases x <;> decide

/-- `CardiacChamber` is a nontrivial four-element type. -/
instance instNontrivialCardiacChamber : Nontrivial CardiacChamber :=
  ⟨⟨.LA, .LV, by decide⟩⟩

@[simp]
theorem card_cardiacChamber : Fintype.card CardiacChamber = 4 := by decide

/-- Four-chamber volume coupling predicate imposing `v3D i t = v0D i t` across all
`i : CardiacChamber` and all times `t ∈ T`. -/
def IsVolumeCoupled (v3D v0D : CardiacChamber → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ i : CardiacChamber, ∀ t ∈ T, v3D i t = v0D i t

theorem isVolumeCoupled_def (v3D v0D : CardiacChamber → ℝ → ℝ) (T : Set ℝ) :
    IsVolumeCoupled v3D v0D T = (∀ i : CardiacChamber, ∀ t ∈ T, v3D i t = v0D i t) := rfl

@[simp, grind =]
theorem isVolumeCoupled_iff {v3D v0D : CardiacChamber → ℝ → ℝ} {T : Set ℝ} :
    IsVolumeCoupled v3D v0D T ↔ ∀ i : CardiacChamber, ∀ t ∈ T, v3D i t = v0D i t := Iff.rfl

theorem IsVolumeCoupled.refl (v : CardiacChamber → ℝ → ℝ) (T : Set ℝ) :
    IsVolumeCoupled v v T := fun _ _ _ ↦ rfl

theorem IsVolumeCoupled.symm {v3D v0D : CardiacChamber → ℝ → ℝ} {T : Set ℝ}
    (h : IsVolumeCoupled v3D v0D T) : IsVolumeCoupled v0D v3D T :=
  fun i t ht ↦ (h i t ht).symm

theorem IsVolumeCoupled.trans {v₁ v₂ v₃ : CardiacChamber → ℝ → ℝ} {T : Set ℝ}
    (h₁₂ : IsVolumeCoupled v₁ v₂ T) (h₂₃ : IsVolumeCoupled v₂ v₃ T) :
    IsVolumeCoupled v₁ v₃ T :=
  fun i t ht ↦ (h₁₂ i t ht).trans (h₂₃ i t ht)

theorem IsVolumeCoupled.mono {v3D v0D : CardiacChamber → ℝ → ℝ} {S T : Set ℝ}
    (h : IsVolumeCoupled v3D v0D T) (hST : S ⊆ T) :
    IsVolumeCoupled v3D v0D S :=
  fun i t ht ↦ h i t (hST ht)

/-- Under four-chamber volume coupling on `T`, the total 3D mechanical chamber volume equals the
total 0D lumped-parameter circulation chamber volume at every `t ∈ T`. -/
theorem IsVolumeCoupled.sum_eq {v3D v0D : CardiacChamber → ℝ → ℝ} {T : Set ℝ}
    (h : IsVolumeCoupled v3D v0D T) {t : ℝ} (ht : t ∈ T) :
    ∑ i : CardiacChamber, v3D i t = ∑ i : CardiacChamber, v0D i t :=
  Finset.sum_congr rfl fun i _ ↦ h i t ht

/-- Positive witness of distinct chamber-dependent time-varying profiles satisfying
`IsVolumeCoupled` on `Set.Ioo 0 1`. -/
theorem exists_isVolumeCoupled :
    ∃ v3D v0D : CardiacChamber → ℝ → ℝ,
      v3D .LA 0.5 ≠ v3D .LV 0.5 ∧ IsVolumeCoupled v3D v0D (Set.Ioo 0 1) := by
  let v : CardiacChamber → ℝ → ℝ := fun i t ↦
    match i with
    | .LA => 60 + 10 * t
    | .LV => 120 + 20 * t
    | .RA => 55 + 10 * t
    | .RV => 115 + 20 * t
  refine ⟨v, v, ?_, IsVolumeCoupled.refl v (Set.Ioo 0 1)⟩
  norm_num [v]

/-- Negative witness of chamber volume profiles failing `IsVolumeCoupled` on `Set.Ioo 0 1`. -/
theorem exists_not_isVolumeCoupled :
    ∃ v3D v0D : CardiacChamber → ℝ → ℝ, ¬ IsVolumeCoupled v3D v0D (Set.Ioo 0 1) := by
  refine ⟨fun _ _ ↦ 120, fun _ _ ↦ 100, fun h ↦ ?_⟩
  have heq := h .LV (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at heq

/-! ### Deformed Myocardial Conductivity Tensor and Lagrangian Mechano-Electric Pullback -/

/-- Rank-one normalized outer-product tensor `(‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v v` of
`v : EuclideanSpace ℝ (Fin n)` (totalized to `0` at `v = 0` via `0⁻¹ = 0`). -/
noncomputable def unitDyad {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v v

theorem unitDyad_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    unitDyad v = (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v v := rfl

@[simp, grind =]
theorem unitDyad_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    unitDyad v i j = (‖v‖ ^ 2)⁻¹ * (v i * v j) := by
  simp [unitDyad, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem unitDyad_zero {n : ℕ} : unitDyad (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j; simp [unitDyad]

/-- `unitDyad v` is symmetric for every `v : EuclideanSpace ℝ (Fin n)`. -/
theorem isSymm_unitDyad {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : (unitDyad v).IsSymm := by
  rw [Matrix.IsSymm, unitDyad_def, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- `unitDyad v` is positive semidefinite for every `v : EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_unitDyad {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : (unitDyad v).PosSemidef := by
  rw [unitDyad_def]
  have hpsd : (Matrix.vecMulVec (v : Fin n → ℝ) (v : Fin n → ℝ)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (v : Fin n → ℝ)
  exact hpsd.smul (inv_nonneg.mpr (sq_nonneg ‖v‖))

/-- For any nonzero vector `v ≠ 0`, `trace (unitDyad v) = 1`. -/
theorem trace_unitDyad {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    (unitDyad v).trace = 1 := by
  have hsum : ∑ i : Fin n, v i * v i = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  simp only [Matrix.trace, Matrix.diag_apply, unitDyad_apply, ← Finset.mul_sum, hsum]
  exact inv_mul_cancel₀ hne

/-- Scale-invariance of `unitDyad`: `unitDyad (c • v) = unitDyad v` for every nonzero scalar
`c ≠ 0`. -/
theorem unitDyad_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    unitDyad (c • v) = unitDyad v := by
  ext i j
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnorm : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [unitDyad_apply, PiLp.smul_apply, smul_eq_mul, hnorm, mul_inv]
  calc
    (c ^ 2)⁻¹ * (‖v‖ ^ 2)⁻¹ * (c * v i * (c * v j))
      = ((c ^ 2)⁻¹ * c ^ 2) * ((‖v‖ ^ 2)⁻¹ * (v i * v j)) := by ring
    _ = (‖v‖ ^ 2)⁻¹ * (v i * v j) := by rw [inv_mul_cancel₀ hc2, one_mul]

private lemma conj_vecMulVec_transpose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    A * Matrix.vecMulVec x y * Bᵀ = Matrix.vecMulVec (A *ᵥ x) (B *ᵥ y) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

private lemma unitDyad_orthogonal_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    unitDyad (Matrix.toEuclideanLin Q v) = Q * unitDyad v * Qᵀ := by
  have hnorm : ‖Matrix.toEuclideanLin Q v‖ = ‖v‖ := by
    simpa [Matrix.toEuclideanLin] using norm_toEuclideanLin_mul_of_mem_orthogonalGroup hQ 1 v
  rw [unitDyad_def, unitDyad_def, hnorm, Matrix.mul_smul, Matrix.smul_mul,
    conj_vecMulVec_transpose]
  rfl

/-- Deformed orthotropic myocardial conductivity tensor
`σf • unitDyad (F f0) + σs • unitDyad (F s0) + σn • unitDyad (F n0)` from deformation gradient
`F`, reference fiber-sheet-normal directions `f0, s0, n0`, and longitudinal, sheet, and
cross-sheet conductivities `σf, σs, σn`. -/
noncomputable def myocardialConductivity (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σf • unitDyad (Matrix.toEuclideanLin F f0) +
    σs • unitDyad (Matrix.toEuclideanLin F s0) +
    σn • unitDyad (Matrix.toEuclideanLin F n0)

theorem myocardialConductivity_def (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) :
    myocardialConductivity F f0 s0 n0 σf σs σn =
      σf • unitDyad (Matrix.toEuclideanLin F f0) +
        σs • unitDyad (Matrix.toEuclideanLin F s0) +
        σn • unitDyad (Matrix.toEuclideanLin F n0) := rfl

/-- `myocardialConductivity` is symmetric for all `F`, directions `f0, s0, n0`, and scalars
`σf, σs, σn`. -/
theorem isSymm_myocardialConductivity (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) :
    (myocardialConductivity F f0 s0 n0 σf σs σn).IsSymm :=
  (((isSymm_unitDyad _).smul σf).add ((isSymm_unitDyad _).smul σs)).add
    ((isSymm_unitDyad _).smul σn)

/-- `myocardialConductivity` is positive semidefinite whenever `0 ≤ σf`, `0 ≤ σs`, and
`0 ≤ σn`. -/
theorem posSemidef_myocardialConductivity (F : Matrix (Fin 3) (Fin 3) ℝ)
    (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) {σf σs σn : ℝ}
    (hσf : 0 ≤ σf) (hσs : 0 ≤ σs) (hσn : 0 ≤ σn) :
    (myocardialConductivity F f0 s0 n0 σf σs σn).PosSemidef :=
  (((posSemidef_unitDyad _).smul hσf).add ((posSemidef_unitDyad _).smul hσs)).add
    ((posSemidef_unitDyad _).smul hσn)

/-- Lagrangian mechano-electric pullback conductivity tensor `F.det • (F⁻¹ * Dm * (F⁻¹)ᵀ)`. -/
noncomputable def pullbackConductivity (F Dm : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  F.det • (F⁻¹ * Dm * (F⁻¹)ᵀ)

theorem pullbackConductivity_def (F Dm : Matrix (Fin 3) (Fin 3) ℝ) :
    pullbackConductivity F Dm = F.det • (F⁻¹ * Dm * (F⁻¹)ᵀ) := rfl

@[simp, grind =]
theorem pullbackConductivity_one (Dm : Matrix (Fin 3) (Fin 3) ℝ) :
    pullbackConductivity 1 Dm = Dm := by simp [pullbackConductivity]

@[simp, grind =]
theorem pullbackConductivity_zero_right (F : Matrix (Fin 3) (Fin 3) ℝ) :
    pullbackConductivity F 0 = 0 := by simp [pullbackConductivity]

/-- If `Dm` is symmetric, then `pullbackConductivity F Dm` is symmetric for every `F`. -/
theorem isSymm_pullbackConductivity (F : Matrix (Fin 3) (Fin 3) ℝ)
    {Dm : Matrix (Fin 3) (Fin 3) ℝ} (hDm : Dm.IsSymm) :
    (pullbackConductivity F Dm).IsSymm := by
  rw [Matrix.IsSymm, pullbackConductivity_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hDm.eq, Matrix.mul_assoc]

/-- Lagrangian reference-frame simplification of `pullbackConductivity F (myocardialConductivity F
f0 s0 n0 σf σs σn)` when `IsUnit F.det`, canceling `F⁻¹ * F` on each rank-one fiber/sheet/normal
dyad while retaining the stretch-squared weights `‖F f0‖ ^ 2`, `‖F s0‖ ^ 2`, `‖F n0‖ ^ 2`. -/
theorem pullbackConductivity_myocardialConductivity {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F.det) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) :
    pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn) =
      F.det • ((σf / ‖Matrix.toEuclideanLin F f0‖ ^ 2) • Matrix.vecMulVec f0 f0 +
        (σs / ‖Matrix.toEuclideanLin F s0‖ ^ 2) • Matrix.vecMulVec s0 s0 +
        (σn / ‖Matrix.toEuclideanLin F n0‖ ^ 2) • Matrix.vecMulVec n0 n0) := by
  have term_pullback : ∀ (σ : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      F⁻¹ * (σ • unitDyad (Matrix.toEuclideanLin F v)) * (F⁻¹)ᵀ =
        (σ / ‖Matrix.toEuclideanLin F v‖ ^ 2) • Matrix.vecMulVec v v := by
    intro σ v
    rw [unitDyad_def, smul_smul, Matrix.mul_smul, Matrix.smul_mul, conj_vecMulVec_transpose]
    have hmul : F⁻¹ *ᵥ (Matrix.toEuclideanLin F v : Fin 3 → ℝ) = (v : Fin 3 → ℝ) := by
      change F⁻¹ *ᵥ (F *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F hF, Matrix.one_mulVec]
    rw [hmul, div_eq_mul_inv]
  rw [pullbackConductivity_def, myocardialConductivity_def]
  simp only [Matrix.mul_add, Matrix.add_mul, term_pullback]

private lemma vecMulVec_self_mulVec {n : ℕ} (w x : Fin n → ℝ) :
    Matrix.vecMulVec w w *ᵥ x = (w ⬝ᵥ x) • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : Fin n, w i * w j * x j = w i * ∑ j : Fin n, w j * x j := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = (∑ j : Fin n, w j * x j) * w i := mul_comm _ _

private lemma dotProduct_vecMulVec_mulVec {n : ℕ} (w x : Fin n → ℝ) :
    star x ⬝ᵥ (Matrix.vecMulVec w w *ᵥ x) = (x ⬝ᵥ w) ^ 2 := by
  rw [star_trivial, vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm w x, sq]

private lemma posDef_weighted_three_dyads {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![v₀, v₁, v₂]) {c₀ c₁ c₂ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (c₀ • Matrix.vecMulVec v₀ v₀ + c₁ • Matrix.vecMulVec v₁ v₁ +
      c₂ • Matrix.vecMulVec v₂ v₂).PosDef := by
  have p0 : (Matrix.vecMulVec (v₀ : Fin 3 → ℝ) v₀).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (v₀ : Fin 3 → ℝ)
  have p1 : (Matrix.vecMulVec (v₁ : Fin 3 → ℝ) v₁).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (v₁ : Fin 3 → ℝ)
  have p2 : (Matrix.vecMulVec (v₂ : Fin 3 → ℝ) v₂).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (v₂ : Fin 3 → ℝ)
  have hpsd := ((p0.smul hc₀.le).add (p1.smul hc₁.le)).add (p2.smul hc₂.le)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_vecMulVec_mulVec]
  by_contra! hle
  have ht0 := mul_nonneg hc₀.le (sq_nonneg (x ⬝ᵥ (v₀ : Fin 3 → ℝ)))
  have ht1 := mul_nonneg hc₁.le (sq_nonneg (x ⬝ᵥ (v₁ : Fin 3 → ℝ)))
  have ht2 := mul_nonneg hc₂.le (sq_nonneg (x ⬝ᵥ (v₂ : Fin 3 → ℝ)))
  have hz0 : c₀ * (x ⬝ᵥ (v₀ : Fin 3 → ℝ)) ^ 2 = 0 := by linarith
  have hz1 : c₁ * (x ⬝ᵥ (v₁ : Fin 3 → ℝ)) ^ 2 = 0 := by linarith
  have hz2 : c₂ * (x ⬝ᵥ (v₂ : Fin 3 → ℝ)) ^ 2 = 0 := by linarith
  have hd0 : x ⬝ᵥ (v₀ : Fin 3 → ℝ) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left hc₀.ne')
  have hd1 : x ⬝ᵥ (v₁ : Fin 3 → ℝ) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hc₁.ne')
  have hd2 : x ⬝ᵥ (v₂ : Fin 3 → ℝ) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hc₂.ne')
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j ↦ (![v₀, v₁, v₂] k) j
  have hV_vecMul : Function.Injective V.vecMul := by
    intro g₁ g₂ hgg
    have hsum : ∑ k : Fin 3, (g₁ - g₂) k • (![v₀, v₁, v₂] k) = 0 := by
      ext j
      have hj : (g₁ ᵥ* V) j = (g₂ ᵥ* V) j := congrFun hgg j
      simp only [V, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hj
      rw [Fin.sum_univ_three]
      simp only [Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      linarith
    ext k
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (g₁ - g₂) hsum k)
  have hV_mulVec : Function.Injective V.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.vecMul_injective_iff_isUnit.mp hV_vecMul)
  have hVx : V *ᵥ x = 0 := by
    ext k; fin_cases k
    · simpa [V, Matrix.mulVec, dotProduct_comm] using hd0
    · simpa [V, Matrix.mulVec, dotProduct_comm] using hd1
    · simpa [V, Matrix.mulVec, dotProduct_comm] using hd2
  exact hx (hV_mulVec (hVx.trans (Matrix.mulVec_zero V).symm))

/-- Strict positive definiteness (`Matrix.PosDef`) of `myocardialConductivity` whenever
`IsUnit F.det`, `0 < σf`, `0 < σs`, `0 < σn`, and `![f0, s0, n0]` is linearly independent. -/
theorem posDef_myocardialConductivity {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F.det)
    {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)} (hli : LinearIndependent ℝ ![f0, s0, n0])
    {σf σs σn : ℝ} (hσf : 0 < σf) (hσs : 0 < σs) (hσn : 0 < σn) :
    (myocardialConductivity F f0 s0 n0 σf σs σn).PosDef := by
  have hker : LinearMap.ker (Matrix.toEuclideanLin F) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (toEuclideanLin_injective_of_isUnit_det hF)
  have hcomp : (Matrix.toEuclideanLin F ∘ ![f0, s0, n0]) =
      ![Matrix.toEuclideanLin F f0, Matrix.toEuclideanLin F s0, Matrix.toEuclideanLin F n0] := by
    ext i; fin_cases i <;> rfl
  have hliF : LinearIndependent ℝ
      ![Matrix.toEuclideanLin F f0, Matrix.toEuclideanLin F s0, Matrix.toEuclideanLin F n0] :=
    hcomp ▸ hli.map' (Matrix.toEuclideanLin F) hker
  have hcf : 0 < σf * (‖Matrix.toEuclideanLin F f0‖ ^ 2)⁻¹ :=
    mul_pos hσf (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hliF.ne_zero 0)) 2))
  have hcs : 0 < σs * (‖Matrix.toEuclideanLin F s0‖ ^ 2)⁻¹ :=
    mul_pos hσs (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hliF.ne_zero 1)) 2))
  have hcn : 0 < σn * (‖Matrix.toEuclideanLin F n0‖ ^ 2)⁻¹ :=
    mul_pos hσn (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hliF.ne_zero 2)) 2))
  simpa only [myocardialConductivity_def, unitDyad_def, smul_smul] using
    posDef_weighted_three_dyads hliF hcf hcs hcn

/-- Orthonormal specialization: `myocardialConductivity` is `Matrix.PosDef` whenever `IsUnit F.det`,
`0 < σf`, `0 < σs`, `0 < σn`, and `Orthonormal ℝ ![f0, s0, n0]`. -/
theorem posDef_myocardialConductivity_of_orthonormal {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F.det) {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ ![f0, s0, n0])
    {σf σs σn : ℝ} (hσf : 0 < σf) (hσs : 0 < σs) (hσn : 0 < σn) :
    (myocardialConductivity F f0 s0 n0 σf σs σn).PosDef :=
  posDef_myocardialConductivity hF horth.linearIndependent hσf hσs hσn

/-- For any `PosDef` conductivity tensor `Dm` and orientation-preserving deformation gradient
`0 < F.det`, `pullbackConductivity F Dm` is `Matrix.PosDef`. -/
theorem posDef_pullbackConductivity {F Dm : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) (hDm : Dm.PosDef) :
    (pullbackConductivity F Dm).PosDef := by
  have hunitDet : IsUnit F.det := isUnit_iff_ne_zero.mpr hF.ne'
  have hunitInv : IsUnit F⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det F).mpr hunitDet)
  have hinj : Function.Injective F⁻¹.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hunitInv
  have hconj : (F⁻¹ * Dm * (F⁻¹)ᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hDm.mul_mul_conjTranspose_same hinj
  exact hconj.smul hF

/-- Strict positive definiteness (`Matrix.PosDef`) of the Lagrangian pullback myocardial
conductivity `pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)` when
`0 < F.det`, `0 < σf`, `0 < σs`, `0 < σn`, and `LinearIndependent ℝ ![f0, s0, n0]`. -/
theorem posDef_pullbackConductivity_myocardialConductivity {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![f0, s0, n0])
    {σf σs σn : ℝ} (hσf : 0 < σf) (hσs : 0 < σs) (hσn : 0 < σn) :
    (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)).PosDef :=
  posDef_pullbackConductivity hF
    (posDef_myocardialConductivity (isUnit_iff_ne_zero.mpr hF.ne') hli hσf hσs hσn)

/-- Orthonormal specialization of `posDef_pullbackConductivity_myocardialConductivity`. -/
theorem posDef_pullbackConductivity_of_orthonormal {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ ![f0, s0, n0])
    {σf σs σn : ℝ} (hσf : 0 < σf) (hσs : 0 < σs) (hσn : 0 < σn) :
    (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)).PosDef :=
  posDef_pullbackConductivity_myocardialConductivity hF horth.linearIndependent hσf hσs hσn

/-- Strict monodomain PDE ellipticity: for every nonzero potential gradient `g ≠ 0`,
`0 < star g ⬝ᵥ (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn) *ᵥ g)`. -/
theorem pullbackConductivity_quadratic_pos {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![f0, s0, n0])
    {σf σs σn : ℝ} (hσf : 0 < σf) (hσs : 0 < σs) (hσn : 0 < σn)
    {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    0 < star g ⬝ᵥ
      (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn) *ᵥ g) :=
  (posDef_pullbackConductivity_myocardialConductivity hF hli hσf hσs hσn).dotProduct_mulVec_pos hg

/-- Positive determinant of the Lagrangian pullback myocardial conductivity under `0 < F.det`,
positive principal conductivities, and linearly independent fiber-sheet-normal directions. -/
theorem det_pullbackConductivity_pos {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![f0, s0, n0])
    {σf σs σn : ℝ} (hσf : 0 < σf) (hσs : 0 < σs) (hσn : 0 < σn) :
    0 < (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)).det :=
  (posDef_pullbackConductivity_myocardialConductivity hF hli hσf hσs hσn).det_pos

/-- Completeness resolution of the `3 × 3` identity: for any orthonormal triplet
`Orthonormal ℝ ![f0, s0, n0]` in `EuclideanSpace ℝ (Fin 3)`,
`vecMulVec f0 f0 + vecMulVec s0 s0 + vecMulVec n0 n0 = 1`. -/
theorem vecMulVec_sum_eq_one_of_orthonormal {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ ![f0, s0, n0]) :
    Matrix.vecMulVec (f0 : Fin 3 → ℝ) f0 +
      Matrix.vecMulVec (s0 : Fin 3 → ℝ) s0 +
      Matrix.vecMulVec (n0 : Fin 3 → ℝ) n0 = 1 := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k ↦ (![f0, s0, n0] k) j
  have hUtU : Uᵀ * U = 1 := by
    ext k l
    have hinner : ∑ j : Fin 3, (![f0, s0, n0] k) j * (![f0, s0, n0] l) j =
        ⟪![f0, s0, n0] l, ![f0, s0, n0] k⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hinner,
      orthonormal_iff_ite.mp horth l k, Matrix.one_apply, eq_comm]
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  ext i j
  simpa [U, Matrix.mul_apply, Function.swap, Fin.sum_univ_three, Matrix.vecMulVec_apply,
    add_assoc] using congrFun (congrFun hUUt i) j

/-- Isotropic orthonormal identity: when `Orthonormal ℝ ![f0, s0, n0]`, `F = 1`, and
`σf = σs = σn = σ`, `myocardialConductivity 1 f0 s0 n0 σ σ σ = σ • 1`. -/
theorem myocardialConductivity_one_isotropic {f0 s0 n0 : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ ![f0, s0, n0]) (σ : ℝ) :
    myocardialConductivity 1 f0 s0 n0 σ σ σ = σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hf : ‖f0‖ = 1 := horth.1 0
  have hs : ‖s0‖ = 1 := horth.1 1
  have hn : ‖n0‖ = 1 := horth.1 2
  rw [myocardialConductivity_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, unitDyad_def,
    hf, hs, hn, one_pow, inv_one, one_smul, ← smul_add, vecMulVec_sum_eq_one_of_orthonormal horth]

/-- Orthogonal covariance of the Eulerian deformed conductivity tensor:
`myocardialConductivity (Q * F) ... = Q * myocardialConductivity F ... * Qᵀ` for every
`Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem myocardialConductivity_mul_of_mem_orthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) :
    myocardialConductivity (Q * F) f0 s0 n0 σf σs σn =
      Q * myocardialConductivity F f0 s0 n0 σf σs σn * Qᵀ := by
  have hmap : ∀ v : EuclideanSpace ℝ (Fin 3),
      Matrix.toEuclideanLin (Q * F) v = Matrix.toEuclideanLin Q (Matrix.toEuclideanLin F v) :=
    fun v ↦ by simp [Matrix.toEuclideanLin]
  rw [myocardialConductivity_def, myocardialConductivity_def, hmap f0, hmap s0, hmap n0,
    unitDyad_orthogonal_mul hQ, unitDyad_orthogonal_mul hQ, unitDyad_orthogonal_mul hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Objective `SO(3)` frame-indifference of the Lagrangian pullback myocardial conductivity:
for every `Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` and invertible `F`,
`pullbackConductivity (Q * F) (myocardialConductivity (Q * F) ...) =
pullbackConductivity F (myocardialConductivity F ...)`. -/
theorem pullbackConductivity_mul_of_mem_specialOrthogonalGroup
    {Q F : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF : IsUnit F.det) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) :
    pullbackConductivity (Q * F) (myocardialConductivity (Q * F) f0 s0 n0 σf σs σn) =
      pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn) := by
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hQ with ⟨hQorth, hQdet⟩
  have hdetQF : (Q * F).det = F.det := by rw [det_mul, hQdet, one_mul]
  have hF' : IsUnit (Q * F).det := hdetQF ▸ hF
  rw [pullbackConductivity_myocardialConductivity hF',
    pullbackConductivity_myocardialConductivity hF, hdetQF,
    norm_toEuclideanLin_mul_of_mem_orthogonalGroup hQorth F f0,
    norm_toEuclideanLin_mul_of_mem_orthogonalGroup hQorth F s0,
    norm_toEuclideanLin_mul_of_mem_orthogonalGroup hQorth F n0]

/-- Submonoid-element form of objective `SO(3)` frame-indifference for
`Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem pullbackConductivity_specialOrthogonalGroup_mul
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F.det) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ) :
    pullbackConductivity (Q.1 * F) (myocardialConductivity (Q.1 * F) f0 s0 n0 σf σs σn) =
      pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn) :=
  pullbackConductivity_mul_of_mem_specialOrthogonalGroup Q.2 hF f0 s0 n0 σf σs σn

/-! ### Epicardial Normal Robin Operator and Concrete `[Nontrivial]` Witnesses -/

/-- Epicardial normal outer-product projector `n ⊗ n = Matrix.vecMulVec n n`. -/
def normalProjector (n : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec n n

theorem normalProjector_def (n : EuclideanSpace ℝ (Fin 3)) :
    normalProjector n = Matrix.vecMulVec n n := rfl

@[simp, grind =]
theorem normalProjector_apply (n : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    normalProjector n i j = n i * n j := rfl

@[simp, grind =]
theorem normalProjector_zero : normalProjector 0 = 0 := by ext i j; simp [normalProjector]

/-- `normalProjector n` is symmetric for every `n : EuclideanSpace ℝ (Fin 3)`. -/
theorem isSymm_normalProjector (n : EuclideanSpace ℝ (Fin 3)) : (normalProjector n).IsSymm := by
  rw [Matrix.IsSymm, normalProjector_def, Matrix.transpose_vecMulVec]

/-- `normalProjector n` is positive semidefinite for every `n : EuclideanSpace ℝ (Fin 3)`. -/
theorem posSemidef_normalProjector (n : EuclideanSpace ℝ (Fin 3)) :
    (normalProjector n).PosSemidef := by
  rw [normalProjector_def]
  simpa using Matrix.posSemidef_vecMulVec_self_star (n : Fin 3 → ℝ)

/-- When `‖n‖ = 1`, `normalProjector n` is an orthogonal projection (`P * P = P`). -/
theorem normalProjector_mul_self_of_norm_one {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    normalProjector n * normalProjector n = normalProjector n := by
  rw [normalProjector_def, Matrix.vecMulVec_mul_vecMulVec]
  have hdot : (n : Fin 3 → ℝ) ⬝ᵥ (n : Fin 3 → ℝ) = 1 := by
    have hsq : ∑ i : Fin 3, n i * n i = ‖n‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    simpa [dotProduct, hn] using hsq
  rw [hdot, one_smul]

/-- Epicardial normal Robin boundary traction `(n ⊗ n) (Kepi d + Cepi v)` for boundary normal `n`,
stiffness tensor `Kepi`, damping tensor `Cepi`, displacement `d`, and velocity `v`. -/
noncomputable def epicardialRobinTraction (n : EuclideanSpace ℝ (Fin 3))
    (Kepi Cepi : Matrix (Fin 3) (Fin 3) ℝ) (d v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (normalProjector n)
    (Matrix.toEuclideanLin Kepi d + Matrix.toEuclideanLin Cepi v)

theorem epicardialRobinTraction_def (n : EuclideanSpace ℝ (Fin 3))
    (Kepi Cepi : Matrix (Fin 3) (Fin 3) ℝ) (d v : EuclideanSpace ℝ (Fin 3)) :
    epicardialRobinTraction n Kepi Cepi d v =
      Matrix.toEuclideanLin (normalProjector n)
        (Matrix.toEuclideanLin Kepi d + Matrix.toEuclideanLin Cepi v) := rfl

@[simp, grind =]
theorem epicardialRobinTraction_zero_normal (Kepi Cepi : Matrix (Fin 3) (Fin 3) ℝ)
    (d v : EuclideanSpace ℝ (Fin 3)) :
    epicardialRobinTraction 0 Kepi Cepi d v = 0 := by simp [epicardialRobinTraction]

/-- Exact power dissipation formula for scalar-isotropic epicardial damping `Cepi = c • 1` at zero
displacement: `⟪v, epicardialRobinTraction n Kepi (c • 1) 0 v⟫_ℝ = c * ⟪n, v⟫_ℝ ^ 2`. -/
theorem inner_epicardialRobinTraction_damping_eq (n : EuclideanSpace ℝ (Fin 3))
    (Kepi : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, epicardialRobinTraction n Kepi (c • 1) 0 v⟫_ℝ = c * ⟪n, v⟫_ℝ ^ 2 := by
  rw [epicardialRobinTraction_def, map_zero, zero_add]
  have hlin : Matrix.toEuclideanLin (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v = c • v := by
    simp [Matrix.toEuclideanLin]
  rw [hlin, map_smul, inner_smul_right]
  have hproj : ⟪v, Matrix.toEuclideanLin (normalProjector n) v⟫_ℝ = ⟪n, v⟫_ℝ ^ 2 := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hmv : (Matrix.toEuclideanLin (normalProjector n) v : Fin 3 → ℝ) =
        ((n : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) • (n : Fin 3 → ℝ) :=
      vecMulVec_self_mulVec (n : Fin 3 → ℝ) (v : Fin 3 → ℝ)
    change ∑ i : Fin 3, (Matrix.toEuclideanLin (normalProjector n) v : Fin 3 → ℝ) i * v i =
      (∑ i : Fin 3, v i * n i) ^ 2
    rw [hmv]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
    calc
      ∑ i : Fin 3, (∑ j : Fin 3, n j * v j) * n i * v i
        = (∑ j : Fin 3, n j * v j) * ∑ i : Fin 3, n i * v i := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = (∑ i : Fin 3, v i * n i) ^ 2 := by
          have hcomm : ∑ j : Fin 3, n j * v j = ∑ j : Fin 3, v j * n j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [hcomm, sq]
  rw [hproj]

/-- Nonnegativity of scalar-isotropic epicardial damping dissipation for `0 ≤ c`. -/
theorem inner_epicardialRobinTraction_damping_nonneg (n : EuclideanSpace ℝ (Fin 3))
    (Kepi : Matrix (Fin 3) (Fin 3) ℝ) {c : ℝ} (hc : 0 ≤ c) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ⟪v, epicardialRobinTraction n Kepi (c • 1) 0 v⟫_ℝ := by
  rw [inner_epicardialRobinTraction_damping_eq]
  exact mul_nonneg hc (sq_nonneg _)

private lemma orthonormal_canonical_fin3 :
    Orthonormal ℝ ![EuclideanSpace.basisFun (Fin 3) ℝ 0,
      EuclideanSpace.basisFun (Fin 3) ℝ 1,
      EuclideanSpace.basisFun (Fin 3) ℝ 2] := by
  have heq : ![EuclideanSpace.basisFun (Fin 3) ℝ 0,
      EuclideanSpace.basisFun (Fin 3) ℝ 1,
      EuclideanSpace.basisFun (Fin 3) ℝ 2] = ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal

private lemma toEuclideanLin_diagonal_basisFun (d : Fin 3 → ℝ) (k : Fin 3) :
    Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      d k • EuclideanSpace.basisFun (Fin 3) ℝ k := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [Matrix.toEuclideanLin]

/-- Concrete `[Nontrivial]` positive witness on `EuclideanSpace ℝ (Fin 3)`: under uniaxial stretch
`F = diagonal ![2, 1, 1]` and strictly anisotropic conductivities `3 > 2 > 1 > 0` on the canonical
orthonormal frame, both `myocardialConductivity` and `pullbackConductivity` are `Matrix.PosDef` and
non-scalar (`≠ c • 1` for every `c : ℝ`). -/
theorem exists_posDef_anisotropic_myocardialConductivity :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ),
      0 < F.det ∧ Orthonormal ℝ ![f0, s0, n0] ∧ 0 < σn ∧ σn < σs ∧ σs < σf ∧
        (myocardialConductivity F f0 s0 n0 σf σs σn).PosDef ∧
        (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)).PosDef ∧
        (∀ c : ℝ, myocardialConductivity F f0 s0 n0 σf σs σn ≠ c • 1) ∧
        (∀ c : ℝ,
          pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn) ≠ c • 1) := by
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet : F.det = 2 := by simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  have hdet_pos : 0 < F.det := by linarith
  have horth : Orthonormal ℝ ![b 0, b 1, b 2] := orthonormal_canonical_fin3
  have hposDm : (myocardialConductivity F (b 0) (b 1) (b 2) 3 2 1).PosDef :=
    posDef_myocardialConductivity_of_orthonormal (isUnit_iff_ne_zero.mpr hdet_pos.ne')
      horth (by norm_num) (by norm_num) (by norm_num)
  have hposPb :
      (pullbackConductivity F (myocardialConductivity F (b 0) (b 1) (b 2) 3 2 1)).PosDef :=
    posDef_pullbackConductivity_of_orthonormal hdet_pos horth
      (by norm_num) (by norm_num) (by norm_num)
  have hFf0 : Matrix.toEuclideanLin F (b 0) = (2 : ℝ) • b 0 :=
    toEuclideanLin_diagonal_basisFun ![2, 1, 1] 0
  have hFs0 : Matrix.toEuclideanLin F (b 1) = b 1 :=
    (toEuclideanLin_diagonal_basisFun ![2, 1, 1] 1).trans (one_smul ℝ (b 1))
  have hFn0 : Matrix.toEuclideanLin F (b 2) = b 2 :=
    (toEuclideanLin_diagonal_basisFun ![2, 1, 1] 2).trans (one_smul ℝ (b 2))
  refine ⟨F, b 0, b 1, b 2, 3, 2, 1, hdet_pos, horth,
    by norm_num, by norm_num, by norm_num, hposDm, hposPb, ?_, ?_⟩
  · intro c hc
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    rw [myocardialConductivity_def, hFf0, hFs0, hFn0, unitDyad_smul (by norm_num : (2 : ℝ) ≠ 0)]
      at h00 h11
    simp [b] at h00 h11
    linarith
  · intro c hc
    have hpb := pullbackConductivity_myocardialConductivity
      (isUnit_iff_ne_zero.mpr hdet_pos.ne') (b 0) (b 1) (b 2) 3 2 1
    rw [hpb, hdet, hFf0, hFs0, hFn0] at hc
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [b, norm_smul, Matrix.vecMulVec_apply] at h00 h11
    linarith

/-- Negative singular-deformation witness (`F.det = 0`): for `F = diagonal ![0, 1, 1]`, even with
an orthonormal fiber-sheet-normal frame and positive conductivities `3 > 2 > 1 > 0`, neither
`myocardialConductivity` nor `pullbackConductivity` is `Matrix.PosDef`. -/
theorem exists_singular_not_posDef_myocardialConductivity :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ),
      F.det = 0 ∧ Orthonormal ℝ ![f0, s0, n0] ∧ 0 < σn ∧ σn < σs ∧ σs < σf ∧
        ¬ (myocardialConductivity F f0 s0 n0 σf σs σn).PosDef ∧
        ¬ (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)).PosDef := by
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet : F.det = 0 := by simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  have horth : Orthonormal ℝ ![b 0, b 1, b 2] := orthonormal_canonical_fin3
  have hFf0 : Matrix.toEuclideanLin F (b 0) = 0 :=
    (toEuclideanLin_diagonal_basisFun ![0, 1, 1] 0).trans (zero_smul ℝ (b 0))
  have hFs0 : Matrix.toEuclideanLin F (b 1) = b 1 :=
    (toEuclideanLin_diagonal_basisFun ![0, 1, 1] 1).trans (one_smul ℝ (b 1))
  have hFn0 : Matrix.toEuclideanLin F (b 2) = b 2 :=
    (toEuclideanLin_diagonal_basisFun ![0, 1, 1] 2).trans (one_smul ℝ (b 2))
  refine ⟨F, b 0, b 1, b 2, 3, 2, 1, hdet, horth,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro hpd
    have hdiag : 0 < (myocardialConductivity F (b 0) (b 1) (b 2) 3 2 1) 0 0 := hpd.diag_pos
    rw [myocardialConductivity_def, hFf0, hFs0, hFn0, unitDyad_zero] at hdiag
    simp [b] at hdiag
  · intro hpd
    have hdiag : 0 <
        (pullbackConductivity F (myocardialConductivity F (b 0) (b 1) (b 2) 3 2 1)) 0 0 :=
      hpd.diag_pos
    rw [pullbackConductivity_def, hdet, zero_smul] at hdiag
    simp at hdiag

/-- Sharpness of orientation preservation (`0 < F.det` vs `IsUnit F.det`): for the reflection
`F = diagonal ![-1, 1, 1]` (`F.det = -1 < 0`), `myocardialConductivity` is `Matrix.PosDef`, whereas
`pullbackConductivity` is negative definite and hence fails `Matrix.PosDef`. -/
theorem exists_neg_det_posDef_dm_not_posDef_pullback :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (f0 s0 n0 : EuclideanSpace ℝ (Fin 3)) (σf σs σn : ℝ),
      IsUnit F.det ∧ F.det < 0 ∧ Orthonormal ℝ ![f0, s0, n0] ∧ 0 < σf ∧ 0 < σs ∧ 0 < σn ∧
        (myocardialConductivity F f0 s0 n0 σf σs σn).PosDef ∧
        ¬ (pullbackConductivity F (myocardialConductivity F f0 s0 n0 σf σs σn)).PosDef := by
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet : F.det = -1 := by simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  have hunit : IsUnit F.det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have horth : Orthonormal ℝ ![b 0, b 1, b 2] := orthonormal_canonical_fin3
  have hposDm : (myocardialConductivity F (b 0) (b 1) (b 2) 3 2 1).PosDef :=
    posDef_myocardialConductivity_of_orthonormal hunit horth
      (by norm_num) (by norm_num) (by norm_num)
  have hFf0 : Matrix.toEuclideanLin F (b 0) = (-1 : ℝ) • b 0 :=
    toEuclideanLin_diagonal_basisFun ![-1, 1, 1] 0
  have hFs0 : Matrix.toEuclideanLin F (b 1) = b 1 :=
    (toEuclideanLin_diagonal_basisFun ![-1, 1, 1] 1).trans (one_smul ℝ (b 1))
  have hFn0 : Matrix.toEuclideanLin F (b 2) = b 2 :=
    (toEuclideanLin_diagonal_basisFun ![-1, 1, 1] 2).trans (one_smul ℝ (b 2))
  refine ⟨F, b 0, b 1, b 2, 3, 2, 1, hunit, by linarith, horth,
    by norm_num, by norm_num, by norm_num, hposDm, ?_⟩
  intro hpd
  have hdiag : 0 <
      (pullbackConductivity F (myocardialConductivity F (b 0) (b 1) (b 2) 3 2 1)) 0 0 :=
    hpd.diag_pos
  rw [pullbackConductivity_myocardialConductivity hunit, hdet, hFf0, hFs0, hFn0] at hdiag
  simp [b, Matrix.vecMulVec_apply] at hdiag
  norm_num at hdiag

end Papers.arxiv_2403_03665

end
