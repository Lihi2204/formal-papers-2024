module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v1, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02206.KirzhnitsNonSymmetric
public import Papers.arxiv_2402_02206.KirzhnitsSymmetrization
public import Papers.arxiv_2402_02206.WignerKirkwoodODM
public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Three-Way Unification, Low-Dimensional Formulas, Diagonal Limits, and Hermiticity

Completes `arXiv:2402.02206v1` under standard Lean axioms across four parts:
1. **Unification**: `semiclassical_odm_unification`, `semiclassical_odm_unification_cartesian`,
   `gvodm_eq_directionalHessian`.
2. **Low dimensions ($d = 1, 2, 3, 4$)**: `gvodm_one_dim`--`gvodm_four_dim`.
3. **Diagonal limits**: `localDensityTF`, `nhdsNE_zero_neBot`, `tendsto_kodmA0_diag`,
   `localDensityGV` (`localDensityGV_one_dim`--`localDensityGV_four_dim`), `tendsto_gvodm_diag`,
   `tendsto_gvodm_diag_uniform`.
4. **Hermiticity vs. non-Hermiticity**: `gvodmCartesian_hermitian`, `kodmSymm_cartesian_hermitian`,
   `wkodmSymm_cartesian_hermitian`, `joint_nonvacuity_anisotropic_harmonic`.

## Source correspondence
* `section_Introduction.tex:15, 23-24, 31-40`
* `section_KODM.tex:20-21, 141-151`, `section_WKODM.tex:98-100`,
  `section_Summary.tex:3-6`

## Formalization Notes
* Diagonal limit (`section_KODM.tex:20-21`): for inhomogeneous $V$ in $d \neq 2$, `gvodm` tends
  to `localDensityGV` ($\Delta(k_F^2)$ for $d \neq 2$, $\|\nabla(k_F^2)\|^2$ for $d \neq 2, 4$,
  vanishing at the Gamma-pole dimensions $d \in \{0, 2\}$ and $d \in \{0, 2, 4\}$ explicitly
  guarded in `localDensityGV`, and for constant $V$ in `tendsto_gvodm_diag_uniform`), whereas
  `kodmA0` tends to `localDensityTF`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Filter InnerProductSpace Laplacian
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Three-Way Unification Theorem -/

/-- **Three-way semiclassical ODM unification** in symmetric coordinates $(\mathbf{R}, \mathbf{s})$:
for $m > 0$, $\hbar > 0$, $\mathbf{s} \neq 0$, $V(\mathbf{R}) < \mu$, and $V$ of class $C^2$ at
$\mathbf{R}$, `wkodmSymm`, `kodmSymm`, the inverse-Laplace sum, and `gvodm` all coincide. -/
theorem semiclassical_odm_unification (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV : V R < μ) (hV_cd : ContDiffAt ℝ 2 V R) :
    wkodmSymm d g m ħ μ V R s = (kodmSymm d g m ħ μ V R s : ℂ) ∧
      (kodmSymm d g m ħ μ V R s : ℂ) = (gvodm d g m ħ μ V R s : ℂ) ∧
      (symmXa d g m ħ μ V R s + symmXb d g m ħ μ V R s + symmXc d g m ħ μ V R s) +
        (symmYa d g m ħ μ V R s + symmYb d g m ħ μ V R s + symmYc d g m ħ μ V R s) +
        symmA2InvLaplace d g m ħ μ V R s = (gvodm d g m ħ μ V R s : ℂ) :=
  ⟨wkodmSymm_eq_kodmSymm d g hm hħ hs hV hV_cd,
    congrArg Complex.ofReal (kodmSymm_eq_gvodm d g m ħ μ V R s),
    symmInvLaplace_sum_eq_gvodm d g hm hħ hs hV hV_cd⟩

/-- Cartesian $(\mathbf{r}, \mathbf{r}')$ form of the three-way semiclassical ODM unification. -/
theorem semiclassical_odm_unification_cartesian (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') (hV : V (symmCenter r r') < μ)
    (hV_cd : ContDiffAt ℝ 2 V (symmCenter r r')) :
    wkodmSymm d g m ħ μ V (symmCenter r r') (symmRel r r') =
        (kodmSymm d g m ħ μ V (symmCenter r r') (symmRel r r') : ℂ) ∧
      (kodmSymm d g m ħ μ V (symmCenter r r') (symmRel r r') : ℂ) =
        gvodmCartesian d g m ħ μ V r r' ∧
      (symmXa d g m ħ μ V (symmCenter r r') (symmRel r r') +
          symmXb d g m ħ μ V (symmCenter r r') (symmRel r r') +
          symmXc d g m ħ μ V (symmCenter r r') (symmRel r r')) +
        (symmYa d g m ħ μ V (symmCenter r r') (symmRel r r') +
          symmYb d g m ħ μ V (symmCenter r r') (symmRel r r') +
          symmYc d g m ħ μ V (symmCenter r r') (symmRel r r')) +
        symmA2InvLaplace d g m ħ μ V (symmCenter r r') (symmRel r r') =
        gvodmCartesian d g m ħ μ V r r' := by
  have hs : symmRel r r' ≠ 0 := by rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  simpa only [gvodmCartesian_apply] using semiclassical_odm_unification d g hm hħ hs hV hV_cd

/-- Rewrites the fourth term of `gvodm` using `directionalHessian` when $V$ is $C^2$. -/
theorem gvodm_eq_directionalHessian (d : ℕ) (g m ħ μ : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) (s : EuclideanSpace ℝ (Fin d)) :
    gvodm d g m ħ μ V R s =
      (g * fermiWavenumber m ħ μ V R ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
        besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          Δ (fermiWavenumberSq m ħ μ V) R +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          directionalHessian (fermiWavenumberSq m ħ μ V) R (‖s‖⁻¹ • s) := by
  have hkF2 : ContDiffAt ℝ 2 (fermiWavenumberSq m ħ μ V) R := by
    rw [fermiWavenumberSq_def]; exact contDiffAt_const.mul (contDiffAt_const.sub hV)
  rw [gvodm_apply, inner_gradient_inner_gradient_const_eq_directionalHessian hkF2]

/-! ### 2. Low-Dimensional Specializations ($d = 1, 2, 3, 4$) -/

private lemma besselJ_neg_three_halves {z : ℝ} (hz : 0 < z) :
    Real.besselJ (-(3 / 2 : ℝ)) z =
      -Real.sqrt (2 / (Real.pi * z)) * (Real.sin z + Real.cos z / z) := by
  have h := besselJ_sub_two_eq (ν := (1 / 2 : ℝ)) hz.ne'
  rw [show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
    Real.besselJ_neg_one_half hz, Real.besselJ_one_half hz] at h
  rw [h]; field_simp [hz.ne']; ring

private lemma besselJ_neg_five_halves {z : ℝ} (hz : 0 < z) :
    Real.besselJ (-(5 / 2 : ℝ)) z = Real.sqrt (2 / (Real.pi * z)) *
        (3 * Real.sin z / z + 3 * Real.cos z / z ^ 2 - Real.cos z) := by
  have h := besselJ_sub_two_eq (ν := -(1 / 2 : ℝ)) hz.ne'
  rw [show -(1 / 2 : ℝ) - 2 = -(5 / 2 : ℝ) by norm_num,
    show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, show -(1 / 2 : ℝ) = -1 / 2 by ring,
    besselJ_neg_three_halves hz, Real.besselJ_neg_one_half hz] at h
  rw [h]; field_simp [hz.ne']

private lemma besselJ_neg_two (z : ℝ) : Real.besselJ ((-2 : ℤ) : ℝ) z = Real.besselJ 2 z := by
  simpa using Real.besselJ_neg_int 2 z

private lemma rpow_two_pi_one_half {z : ℝ} (hz : 0 < z) :
    (2 * Real.pi * z) ^ ((1 : ℝ) / 2) = Real.pi * z * Real.sqrt (2 / (Real.pi * z)) := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    show 2 * Real.pi * z = 2 * (Real.pi * z) by ring, Real.sqrt_mul (by norm_num)]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity)]; exact Real.sq_sqrt (by positivity)

private lemma rpow_two_pi_three_halves {z : ℝ} (hz : 0 < z) :
    (2 * Real.pi * z) ^ ((3 : ℝ) / 2) =
      2 * Real.pi ^ 2 * z ^ 2 * Real.sqrt (2 / (Real.pi * z)) := by
  rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, rpow_two_pi_one_half hz]; ring

/-- One-dimensional specialization ($d = 1$) of `gvodm` in terms of $\sin z$ and $\cos z$. -/
theorem gvodm_one_dim (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin 1) → ℝ}
    {R s : EuclideanSpace ℝ (Fin 1)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) (hs : s ≠ 0) :
    let kF := fermiWavenumber m ħ μ V R; let z := kF * ‖s‖; let u := ‖s‖⁻¹ • s
    gvodm 1 g m ħ μ V R s = g * Real.sin z / (Real.pi * ‖s‖) -
        (g / (24 * Real.pi * kF ^ 3)) * (z * Real.sin z + Real.cos z) *
          Δ (fermiWavenumberSq m ħ μ V) R +
        (g / (96 * Real.pi * kF ^ 5)) * (3 * z * Real.sin z + 3 * Real.cos z -
          z ^ 2 * Real.cos z) * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        (g * ‖s‖ ^ 2 / (48 * Real.pi * kF)) * Real.cos z *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', u⟫_ℝ) R, u⟫_ℝ := by
  intro kF z u; dsimp only [kF, z, u]
  have hz := mul_pos (fermiWavenumber_pos hm hħ hV) (norm_pos_iff.mpr hs)
  have hsq : Real.sqrt (2 / (Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖))) ≠ 0 := by positivity
  simp only [gvodm_apply, besselPrefactor_apply]
  rw [Nat.cast_one, show (1 : ℝ) / 2 - 2 = -(3 / 2 : ℝ) by norm_num,
    show (1 / 2 : ℝ) - 3 = -(5 / 2 : ℝ) by norm_num, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
    show ((1 : ℕ) : ℤ) - 4 = -(3 : ℕ) by norm_num, show ((1 : ℕ) : ℤ) - 6 = -(5 : ℕ) by norm_num,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_one, Real.besselJ_one_half hz,
    besselJ_neg_three_halves hz, besselJ_neg_five_halves hz, Real.besselJ_neg_one_half hz,
    rpow_two_pi_one_half hz]
  field_simp [(fermiWavenumber_pos hm hħ hV).ne', (norm_pos_iff.mpr hs).ne', Real.pi_ne_zero, hsq]
  ring

/-- Two-dimensional specialization ($d = 2$) of `gvodm` in terms of $J_0, J_1, J_2$. -/
theorem gvodm_two_dim (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R s : EuclideanSpace ℝ (Fin 2)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) (hs : s ≠ 0) :
    let kF := fermiWavenumber m ħ μ V R; let z := kF * ‖s‖; let u := ‖s‖⁻¹ • s
    gvodm 2 g m ħ μ V R s = (g * kF / (2 * Real.pi * ‖s‖)) * Real.besselJ 1 z -
        (g * ‖s‖ / (48 * Real.pi * kF)) * Real.besselJ 1 z * Δ (fermiWavenumberSq m ħ μ V) R +
        (g * ‖s‖ ^ 2 / (192 * Real.pi * kF ^ 2)) * Real.besselJ 2 z *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        (g * ‖s‖ ^ 2 / (96 * Real.pi)) * Real.besselJ 0 z *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', u⟫_ℝ) R, u⟫_ℝ := by
  intro kF z u; dsimp only [kF, z, u]; simp only [gvodm_apply, besselPrefactor_apply]
  rw [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) - 3 = ((-2 : ℤ) : ℝ) by norm_num,
    show (1 : ℝ) - 1 = 0 by norm_num, show ((2 : ℕ) : ℤ) - 4 = -(2 : ℕ) by norm_num,
    show ((2 : ℕ) : ℤ) - 6 = -(4 : ℕ) by norm_num, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    Real.besselJ_neg_one _, besselJ_neg_two _]
  field_simp [(fermiWavenumber_pos hm hħ hV).ne', (norm_pos_iff.mpr hs).ne', Real.pi_ne_zero]
  ring

/-- Three-dimensional specialization ($d = 3$) of `gvodm` in terms of $\sin z$ and $\cos z$. -/
theorem gvodm_three_dim (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {R s : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) (hs : s ≠ 0) :
    let kF := fermiWavenumber m ħ μ V R; let z := kF * ‖s‖; let u := ‖s‖⁻¹ • s
    gvodm 3 g m ħ μ V R s = (g / (2 * Real.pi ^ 2 * ‖s‖ ^ 3)) * (Real.sin z - z * Real.cos z) +
        (g * Real.cos z / (48 * Real.pi ^ 2 * kF)) * Δ (fermiWavenumberSq m ħ μ V) R -
        (g / (192 * Real.pi ^ 2 * kF ^ 3)) * (z * Real.sin z + Real.cos z) *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        (g * ‖s‖ * Real.sin z / (96 * Real.pi ^ 2)) *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', u⟫_ℝ) R, u⟫_ℝ := by
  intro kF z u; dsimp only [kF, z, u]
  have hz := mul_pos (fermiWavenumber_pos hm hħ hV) (norm_pos_iff.mpr hs)
  have hsq : Real.sqrt (2 / (Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖))) ≠ 0 := by positivity
  simp only [gvodm_apply, besselPrefactor_apply]
  rw [Nat.cast_ofNat, show (3 : ℝ) / 2 - 2 = -1 / 2 by norm_num,
    show (3 / 2 : ℝ) - 3 = -(3 / 2 : ℝ) by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    show ((3 : ℕ) : ℤ) - 4 = -(1 : ℕ) by norm_num, show ((3 : ℕ) : ℤ) - 6 = -(3 : ℕ) by norm_num,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_one, Real.besselJ_three_halves hz,
    Real.besselJ_neg_one_half hz, besselJ_neg_three_halves hz, Real.besselJ_one_half hz,
    rpow_two_pi_three_halves hz]
  field_simp [(fermiWavenumber_pos hm hħ hV).ne', (norm_pos_iff.mpr hs).ne', Real.pi_ne_zero, hsq]
  ring

/-- Four-dimensional specialization ($d = 4$) of `gvodm` in terms of $J_0, J_1, J_2$. -/
theorem gvodm_four_dim (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin 4) → ℝ}
    {R s : EuclideanSpace ℝ (Fin 4)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) (hs : s ≠ 0) :
    let kF := fermiWavenumber m ħ μ V R; let z := kF * ‖s‖; let u := ‖s‖⁻¹ • s
    gvodm 4 g m ħ μ V R s = (g * kF ^ 2 / (4 * Real.pi ^ 2 * ‖s‖ ^ 2)) * Real.besselJ 2 z +
        (g / (96 * Real.pi ^ 2)) * Real.besselJ 0 z * Δ (fermiWavenumberSq m ħ μ V) R -
        (g * ‖s‖ / (384 * Real.pi ^ 2 * kF)) * Real.besselJ 1 z *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        (g * kF * ‖s‖ / (192 * Real.pi ^ 2)) * Real.besselJ 1 z *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', u⟫_ℝ) R, u⟫_ℝ := by
  intro kF z u; dsimp only [kF, z, u]; simp only [gvodm_apply, besselPrefactor_apply]
  rw [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two,
    show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) - 3 = -1 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, show ((4 : ℕ) : ℤ) - 4 = 0 by norm_num,
    show ((4 : ℕ) : ℤ) - 6 = -(2 : ℕ) by norm_num, zpow_zero, zpow_neg, zpow_natCast,
    Real.besselJ_neg_one _]
  field_simp [(fermiWavenumber_pos hm hħ hV).ne', (norm_pos_iff.mpr hs).ne', Real.pi_ne_zero]
  ring

/-! ### 3. Diagonal / Local-Density ($\mathbf{s} \to 0$) Limits -/

/-- Thomas--Fermi local particle density $\frac{g k_F(\mathbf{R})^d}{(4\pi)^{d/2} \Gamma(d/2 + 1)}$.
-/
def localDensityTF (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g * fermiWavenumber m ħ μ V R ^ d / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))

theorem localDensityTF_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    localDensityTF d g m ħ μ V = fun R ↦ g * fermiWavenumber m ħ μ V R ^ d /
      ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) := by rfl

@[simp, grind =] theorem localDensityTF_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : EuclideanSpace ℝ (Fin d)) :
    localDensityTF d g m ħ μ V R = g * fermiWavenumber m ħ μ V R ^ d /
      ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) := by rfl

/-- Exact diagonal ($\mathbf{s} \to 0$) limit of `gvodm`, retaining the $\Delta(k_F^2)$ and
$\|\nabla(k_F^2)\|^2$ Kirzhnits corrections (explicitly guarded at the Gamma-pole dimensions
$d \in \{0, 2\}$ for $\Delta(k_F^2)$ and $d \in \{0, 2, 4\}$ for $\|\nabla(k_F^2)\|^2$, where those
coefficients vanish analytically). -/
def localDensityGV (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  localDensityTF d g m ħ μ V R +
    (if d = 0 ∨ d = 2 then 0 else
      (g * fermiWavenumber m ħ μ V R ^ ((d : ℤ) - 4) / (6 * (4 * Real.pi) ^ ((d : ℝ) / 2) *
        Real.Gamma ((d : ℝ) / 2 - 1))) * Δ (fermiWavenumberSq m ħ μ V) R) +
    (if d = 0 ∨ d = 2 ∨ d = 4 then 0 else
      (g * fermiWavenumber m ħ μ V R ^ ((d : ℤ) - 6) / (12 * (4 * Real.pi) ^ ((d : ℝ) / 2) *
        Real.Gamma ((d : ℝ) / 2 - 2))) * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2)

theorem localDensityGV_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    localDensityGV d g m ħ μ V = fun R ↦ localDensityTF d g m ħ μ V R +
      (if d = 0 ∨ d = 2 then 0 else
        (g * fermiWavenumber m ħ μ V R ^ ((d : ℤ) - 4) / (6 * (4 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.Gamma ((d : ℝ) / 2 - 1))) * Δ (fermiWavenumberSq m ħ μ V) R) +
      (if d = 0 ∨ d = 2 ∨ d = 4 then 0 else
        (g * fermiWavenumber m ħ μ V R ^ ((d : ℤ) - 6) / (12 * (4 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.Gamma ((d : ℝ) / 2 - 2))) * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2) := by rfl

@[simp, grind =] theorem localDensityGV_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : EuclideanSpace ℝ (Fin d)) :
    localDensityGV d g m ħ μ V R = localDensityTF d g m ħ μ V R +
      (if d = 0 ∨ d = 2 then 0 else
        (g * fermiWavenumber m ħ μ V R ^ ((d : ℤ) - 4) / (6 * (4 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.Gamma ((d : ℝ) / 2 - 1))) * Δ (fermiWavenumberSq m ħ μ V) R) +
      (if d = 0 ∨ d = 2 ∨ d = 4 then 0 else
        (g * fermiWavenumber m ħ μ V R ^ ((d : ℤ) - 6) / (12 * (4 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.Gamma ((d : ℝ) / 2 - 2))) * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2) := by rfl

private lemma gamma_half_vals :
    Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 ∧
      Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi ∧
      Real.Gamma (-(3 / 2 : ℝ)) = 4 / 3 * Real.sqrt Real.pi ∧
      Real.Gamma ((5 : ℝ) / 2) = 3 / 4 * Real.sqrt Real.pi := by
  have h3 : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hn1 : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
    have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h; linarith
  have hn3 : Real.Gamma (-(3 / 2 : ℝ)) = 4 / 3 * Real.sqrt Real.pi := by
    have h := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
    rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, hn1] at h; linarith
  exact ⟨h3, hn1, hn3, by rw [show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), h3]; ring⟩

private lemma gamma_sub_one_eq_zero_iff (d : ℕ) :
    Real.Gamma ((d : ℝ) / 2 - 1) = 0 ↔ d = 0 ∨ d = 2 := by
  rcases d with _ | _ | _ | d
  · rw [show ((0 : ℕ) : ℝ) / 2 - 1 = -((1 : ℕ) : ℝ) by norm_num, Real.Gamma_neg_nat_eq_zero]
    simp
  · rw [show ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, gamma_half_vals.2.1]
    exact iff_of_false (mul_ne_zero (by norm_num) (by positivity)) (by decide)
  · simp
  · have hpos : (0 : ℝ) < (((d + 3 : ℕ) : ℝ) / 2 - 1) := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast; linarith
    exact iff_of_false (Real.Gamma_pos_of_pos hpos).ne' (by omega)

private lemma gamma_sub_two_eq_zero_iff (d : ℕ) :
    Real.Gamma ((d : ℝ) / 2 - 2) = 0 ↔ d = 0 ∨ d = 2 ∨ d = 4 := by
  rcases d with _ | _ | _ | _ | _ | d
  · rw [show ((0 : ℕ) : ℝ) / 2 - 2 = -((2 : ℕ) : ℝ) by norm_num, Real.Gamma_neg_nat_eq_zero]
    simp
  · rw [show ((1 : ℕ) : ℝ) / 2 - 2 = -(3 / 2 : ℝ) by norm_num, gamma_half_vals.2.2.1]
    exact iff_of_false (by positivity) (by decide)
  · rw [show ((2 : ℕ) : ℝ) / 2 - 2 = -((1 : ℕ) : ℝ) by norm_num, Real.Gamma_neg_nat_eq_zero]
    simp
  · rw [show ((3 : ℕ) : ℝ) / 2 - 2 = -(1 / 2 : ℝ) by norm_num, gamma_half_vals.2.1]
    exact iff_of_false (mul_ne_zero (by norm_num) (by positivity)) (by decide)
  · rw [show ((4 : ℕ) : ℝ) / 2 - 2 = 0 by norm_num, Real.Gamma_zero]
    simp
  · have hpos : (0 : ℝ) < (((d + 5 : ℕ) : ℝ) / 2 - 2) := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast; linarith
    exact iff_of_false (Real.Gamma_pos_of_pos hpos).ne' (by omega)

private lemma rpow_four_pi_one_half : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Explicit $d = 1$ evaluation of `localDensityGV` inside the classically allowed region
($V(\mathbf{R}) < \mu$). -/
theorem localDensityGV_one_dim (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin 1) → ℝ}
    {R : EuclideanSpace ℝ (Fin 1)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) :
    let kF := fermiWavenumber m ħ μ V R
    localDensityGV 1 g m ħ μ V R = g * kF / Real.pi -
        (g / (24 * Real.pi * kF ^ 3)) * Δ (fermiWavenumberSq m ħ μ V) R +
        (g / (32 * Real.pi * kF ^ 5)) * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 := by
  intro kF; dsimp only [kF]
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [localDensityGV_apply, localDensityTF_apply, ite_eq_right (by decide),
    ite_eq_right (by decide), Nat.cast_one, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num,
    show ((1 : ℕ) : ℤ) - 4 = -(3 : ℕ) by norm_num, show ((1 : ℕ) : ℤ) - 6 = -(5 : ℕ) by norm_num,
    pow_one, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, rpow_four_pi_one_half,
    gamma_half_vals.1, gamma_half_vals.2.1, gamma_half_vals.2.2.1]
  field_simp [hsqrt, hkF.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- Explicit $d = 2$ evaluation of `localDensityGV` (guarded gradient terms vanish at the $d = 2$
Gamma-pole dimensions). -/
theorem localDensityGV_two_dim (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : EuclideanSpace ℝ (Fin 2)) :
    localDensityGV 2 g m ħ μ V R = g * fermiWavenumber m ħ μ V R ^ 2 / (4 * Real.pi) := by
  rw [localDensityGV_apply, localDensityTF_apply, ite_eq_left (by decide),
    ite_eq_left (by decide), Nat.cast_ofNat,
    show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_nat_eq_factorial]
  norm_num

/-- Explicit $d = 3$ evaluation of `localDensityGV` inside the classically allowed region
($V(\mathbf{R}) < \mu$). -/
theorem localDensityGV_three_dim (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {R : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) :
    let kF := fermiWavenumber m ħ μ V R
    localDensityGV 3 g m ħ μ V R = g * kF ^ 3 / (6 * Real.pi ^ 2) +
        (g / (48 * Real.pi ^ 2 * kF)) * Δ (fermiWavenumberSq m ħ μ V) R -
        (g / (192 * Real.pi ^ 2 * kF ^ 3)) * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 := by
  intro kF; dsimp only [kF]
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [localDensityGV_apply, localDensityTF_apply, ite_eq_right (by decide),
    ite_eq_right (by decide), Nat.cast_ofNat, show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num,
    show ((3 : ℕ) : ℤ) - 4 = -(1 : ℕ) by norm_num, show ((3 : ℕ) : ℤ) - 6 = -(3 : ℕ) by norm_num,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_one,
    show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    rpow_four_pi_one_half, gamma_half_vals.2.2.2, Real.Gamma_one_half_eq, gamma_half_vals.2.1]
  field_simp [hsqrt, hkF.ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- Explicit $d = 4$ evaluation of `localDensityGV` (the $\|\nabla(k_F^2)\|^2$ term vanishes at the
guarded $d = 4$ Gamma-pole dimension). -/
theorem localDensityGV_four_dim (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin 4) → ℝ)
    (R : EuclideanSpace ℝ (Fin 4)) :
    localDensityGV 4 g m ħ μ V R = g * fermiWavenumber m ħ μ V R ^ 4 / (32 * Real.pi ^ 2) +
        (g / (96 * Real.pi ^ 2)) * Δ (fermiWavenumberSq m ħ μ V) R := by
  rw [localDensityGV_apply, localDensityTF_apply, ite_eq_right (by decide),
    ite_eq_left (by decide), Nat.cast_ofNat,
    show (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, show (4 : ℝ) / 2 - 1 = 1 by norm_num,
    show (4 : ℝ) / 2 = 2 by norm_num, show ((4 : ℕ) : ℤ) - 4 = 0 by norm_num, zpow_zero,
    Real.rpow_two, Real.Gamma_nat_eq_factorial, Real.Gamma_one]
  norm_num; ring

/-- For every dimension $d \ge 1$, the punctured neighborhood filter $\mathcal{N}[\neq](0)$ on
$\mathbb{R}^d$ is non-trivial (`NeBot`), certifying that diagonal $\mathbf{s} \to 0$ limits are
non-vacuous. -/
theorem nhdsNE_zero_neBot {d : ℕ} (hd : 1 ≤ d) :
    (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))).NeBot := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin d) ↦ f ⟨0, hd⟩) h
      simp at h0⟩⟩
  exact Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin d)) 0

private lemma tendsto_mul_norm_nhdsGT_zero {d : ℕ} {kF : ℝ} (hkF : 0 < kF) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦ kF * ‖s‖) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun s : EuclideanSpace ℝ (Fin d) ↦ kF * ‖s‖) :=
      continuous_const.mul continuous_norm
    simpa only [norm_zero, mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    exact mul_pos hkF (norm_pos_iff.mpr hs)

private lemma tendsto_besselPrefactor_nhdsWithin_zero (d : ℕ) (p : ℤ) (q k : ℕ) (c ν g : ℝ)
    {kF : ℝ} (hkF : 0 < kF) (hq : (q : ℝ) = (d : ℝ) / 2 - ν + (k : ℝ)) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦ besselPrefactor d p q c ν g kF ‖s‖)
      (𝓝[≠] 0)
      (𝓝 ((g * kF ^ ((d : ℤ) - p) / (c * (2 * Real.pi) ^ ((d : ℝ) / 2))) *
        ((0 : ℝ) ^ k * ((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹))) := by
  let C : ℝ := g * kF ^ ((d : ℤ) - p) / (c * (2 * Real.pi) ^ ((d : ℝ) / 2))
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦
    C * ((kF * ‖s‖) ^ k * ((kF * ‖s‖) ^ (-ν) * Real.besselJ ν (kF * ‖s‖)))
  have hz := tendsto_mul_norm_nhdsGT_zero (d := d) hkF
  have hF_lim : Tendsto F (𝓝[≠] 0)
      (𝓝 (C * ((0 : ℝ) ^ k * ((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹))) :=
    (((hz.mono_right nhdsWithin_le_nhds).pow k).mul
      ((Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν).comp hz)).const_mul C
  refine hF_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have hzs : 0 < kF * ‖s‖ := mul_pos hkF (norm_pos_iff.mpr hs)
  have hzr : (kF * ‖s‖) ^ q / (kF * ‖s‖) ^ ((d : ℝ) / 2) = (kF * ‖s‖) ^ k * (kF * ‖s‖) ^ (-ν) := by
    rw [← Real.rpow_natCast (kF * ‖s‖) q, ← Real.rpow_natCast (kF * ‖s‖) k,
      ← Real.rpow_sub hzs, ← Real.rpow_add hzs]
    congr 1; linarith [hq]
  rw [besselPrefactor_apply, Real.mul_rpow (by positivity) hzs.le]
  dsimp only [F, C]; rw [← mul_assoc ((kF * ‖s‖) ^ k), ← hzr]; ring

private lemma tendsto_besselPrefactor_diag (d : ℕ) (p : ℤ) (n : ℕ) (c g : ℝ)
    {kF : ℝ} (hkF : 0 < kF) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦
        besselPrefactor d p n c ((d : ℝ) / 2 - (n : ℝ)) g kF ‖s‖)
      (𝓝[≠] 0)
      (𝓝 (if Real.Gamma ((d : ℝ) / 2 - (n : ℝ) + 1) = 0 then 0 else
        g * kF ^ ((d : ℤ) - p) / ((c / 2 ^ n) * (4 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.Gamma ((d : ℝ) / 2 - (n : ℝ) + 1)))) := by
  have ht :=
    tendsto_besselPrefactor_nhdsWithin_zero d p n 0 c ((d : ℝ) / 2 - (n : ℝ)) g hkF (by ring)
  convert ht using 2
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ)) = (2 : ℝ) ^ ((d : ℝ) / 2) / 2 ^ n := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
  have h4pi : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) =
      (4 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by norm_num), show 2 * Real.pi * 2 = 4 * Real.pi by ring]
  rw [pow_zero, one_mul]
  by_cases hG : Real.Gamma ((d : ℝ) / 2 - (n : ℝ) + 1) = 0
  · simp [hG]
  · rw [ite_eq_right hG, h2, ← h4pi]
    have h2d : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    have h2pi : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    rcases eq_or_ne c 0 with rfl | hc <;> [simp; field_simp]

private lemma tendsto_kodmA0_diag_aux {d : ℕ} (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦
        (g * fermiWavenumber m ħ μ V R ^ d /
            (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
          Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖))
      (𝓝[≠] 0) (𝓝 (localDensityTF d g m ħ μ V R)) := by
  have ht := tendsto_besselPrefactor_diag d 0 0 1 g (fermiWavenumber_pos hm hħ hV)
  have hG : Real.Gamma ((d : ℝ) / 2 - ((0 : ℕ) : ℝ) + 1) ≠ 0 := by
    simp only [Nat.cast_zero, sub_zero]
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [ite_eq_right hG] at ht
  simp only [Nat.cast_zero, sub_zero, pow_zero, div_one, one_mul, zpow_natCast,
    ← localDensityTF_apply] at ht
  simpa only [besselPrefactor_apply, sub_zero, zpow_natCast, pow_zero, mul_one, one_mul] using ht

/-- Diagonal ($\mathbf{s} \to 0$) Thomas--Fermi limit of `kodmA0` for $d \ge 1$ inside the
classically allowed region ($V(\mathbf{R}) < \mu$), with explicit non-vacuity (`NeBot`). -/
theorem tendsto_kodmA0_diag {d : ℕ} (hd : 1 ≤ d) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) :
    (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))).NeBot ∧
      Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦ kodmA0 d g m ħ μ V R (R - s))
        (𝓝[≠] 0) (𝓝 (localDensityTF d g m ħ μ V R)) := by
  refine ⟨nhdsNE_zero_neBot hd, ?_⟩
  simpa only [kodmA0_apply, symmRel_def, sub_sub_cancel] using tendsto_kodmA0_diag_aux g hm hħ hV

/-- Diagonal ($\mathbf{s} \to 0$) limit of `gvodm` for $d \ge 1$, $m > 0$, $\hbar > 0$,
$V(\mathbf{R}) < \mu$, and $V$ of class $C^2$ at $\mathbf{R}$, with explicit non-vacuity
(`NeBot`). -/
theorem tendsto_gvodm_diag {d : ℕ} (hd : 1 ≤ d) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) (hV_cd : ContDiffAt ℝ 2 V R) :
    (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))).NeBot ∧
      Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦ gvodm d g m ħ μ V R s)
        (𝓝[≠] 0) (𝓝 (localDensityGV d g m ħ μ V R)) := by
  let kF := fermiWavenumber m ħ μ V R; have hkF : 0 < kF := fermiWavenumber_pos hm hħ hV
  have h0 := tendsto_kodmA0_diag_aux g hm hħ hV (V := V) (R := R)
  have ht1 := tendsto_besselPrefactor_diag d 4 2 24 g hkF
  rw [Nat.cast_ofNat, show (24 : ℝ) / 2 ^ 2 = 6 by norm_num,
    show (d : ℝ) / 2 - 2 + 1 = (d : ℝ) / 2 - 1 by ring] at ht1
  simp only [gamma_sub_one_eq_zero_iff d] at ht1
  have ht2 := tendsto_besselPrefactor_diag d 6 3 96 g hkF
  rw [Nat.cast_ofNat, show (96 : ℝ) / 2 ^ 3 = 12 by norm_num,
    show (d : ℝ) / 2 - 3 + 1 = (d : ℝ) / 2 - 2 by ring] at ht2
  simp only [gamma_sub_two_eq_zero_iff d] at ht2
  have ht3 := tendsto_besselPrefactor_nhdsWithin_zero d 4 3 2 48 ((d : ℝ) / 2 - 1) g hkF (by ring)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at ht3
  let B := fderiv ℝ (fderiv ℝ (fermiWavenumberSq m ħ μ V)) R
  have h3 : Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦
      besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g kF ‖s‖ *
        directionalHessian (fermiWavenumberSq m ħ μ V) R (‖s‖⁻¹ • s)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s ↦ |besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g kF ‖s‖| *
        ‖B‖) ?_ (by simpa using ht3.abs.mul_const ‖B‖)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hu : ‖‖s‖⁻¹ • s‖ = 1 := by
      have hp := norm_pos_iff.mpr hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_two_apply]
    simpa [B, Real.norm_eq_abs, hu] using B.le_opNorm₂ (‖s‖⁻¹ • s) (‖s‖⁻¹ • s)
  have h1' := ht1.mul_const (Δ (fermiWavenumberSq m ħ μ V) R)
  have h2' := ht2.mul_const (‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2)
  rw [ite_mul, zero_mul] at h1' h2'
  have hsum := ((h0.add h1').add h2').add h3
  rw [add_zero] at hsum; rw [localDensityGV_apply]
  exact ⟨nhdsNE_zero_neBot hd,
    hsum.congr (fun s ↦ (gvodm_eq_directionalHessian d g m ħ μ hV_cd s).symm)⟩

/-- Uniform-potential diagonal limit: for $d \ge 1$ and $V \equiv V_0 < \mu$, `gvodm` tends to
`localDensityTF`, with explicit non-vacuity (`NeBot`). -/
theorem tendsto_gvodm_diag_uniform {d : ℕ} (hd : 1 ≤ d) (g : ℝ) {m ħ μ V₀ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hV : V₀ < μ) (R : EuclideanSpace ℝ (Fin d)) :
    (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))).NeBot ∧
      Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦ gvodm d g m ħ μ (fun _ ↦ V₀) R s)
        (𝓝[≠] 0) (𝓝 (localDensityTF d g m ħ μ (fun _ ↦ V₀) R)) := by
  have hkF_const : fermiWavenumberSq m ħ μ (fun _ : EuclideanSpace ℝ (Fin d) ↦ V₀) =
      fun _ ↦ (2 * m / ħ ^ 2) * (μ - V₀) := by rw [fermiWavenumberSq_def]
  have hgrad0 : ∇ (fermiWavenumberSq m ħ μ (fun _ : EuclideanSpace ℝ (Fin d) ↦ V₀)) R = 0 := by
    rw [hkF_const]; exact gradient_const R _
  refine ⟨nhdsNE_zero_neBot hd,
    (tendsto_kodmA0_diag_aux g hm hħ hV (V := fun _ ↦ V₀) (R := R)).congr fun s ↦ ?_⟩
  rw [gvodm_eq_directionalHessian d g m ħ μ contDiffAt_const s, hgrad0, hkF_const,
    congrFun InnerProductSpace.laplacian_const R, Pi.zero_apply,
    directionalHessian_const _ R _, norm_zero]
  ring

/-! ### 4. Hermiticity vs. Non-Hermiticity & 3D Anisotropic Harmonic Joint Non-Vacuity -/

/-- Manifest Hermiticity of the Cartesian Grammaticos--Voros kernel:
$\rho_{GV}^{\mathrm{cart}}(\mathbf{r}', \mathbf{r}) =
(\rho_{GV}^{\mathrm{cart}}(\mathbf{r}, \mathbf{r}'))^*$. -/
theorem gvodmCartesian_hermitian (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    gvodmCartesian d g m ħ μ V r' r = star (gvodmCartesian d g m ħ μ V r r') := by
  simp only [gvodmCartesian_apply, Complex.star_def, Complex.conj_ofReal]
  rw [symmCenter_comm, symmRel_swap, gvodm_neg_rel]

/-- Manifest symmetry/Hermiticity of `kodmSymm` under particle exchange. -/
theorem kodmSymm_cartesian_hermitian (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmSymm d g m ħ μ V (symmCenter r' r) (symmRel r' r) =
      kodmSymm d g m ħ μ V (symmCenter r r') (symmRel r r') := by
  rw [kodmSymm_eq_gvodm, kodmSymm_eq_gvodm, symmCenter_comm, symmRel_swap, gvodm_neg_rel]

/-- Hermiticity of the symmetric Wigner--Kirkwood ODM `wkodmSymm` under particle exchange. -/
theorem wkodmSymm_cartesian_hermitian (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') (hV : V (symmCenter r r') < μ)
    (hV_cd : ContDiffAt ℝ 2 V (symmCenter r r')) :
    wkodmSymm d g m ħ μ V (symmCenter r' r) (symmRel r' r) =
      star (wkodmSymm d g m ħ μ V (symmCenter r r') (symmRel r r')) := by
  have hs : symmRel r r' ≠ 0 := by rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  have hs' : symmRel r' r ≠ 0 := by rw [symmRel_def]; exact sub_ne_zero.mpr hrr'.symm
  have hV' : V (symmCenter r' r) < μ := by simpa only [symmCenter_comm] using hV
  have hV_cd' : ContDiffAt ℝ 2 V (symmCenter r' r) := by simpa only [symmCenter_comm] using hV_cd
  rw [wkodmSymm_eq_gvodm d g hm hħ hs' hV' hV_cd', wkodmSymm_eq_gvodm d g hm hħ hs hV hV_cd]
  simpa only [gvodmCartesian_apply] using gvodmCartesian_hermitian d g m ħ μ V r r'

/-- Three-dimensional anisotropic harmonic oscillator potential
$V(\mathbf{x}) = \frac{1}{2}(\omega_0^2 x_0^2 + \omega_1^2 x_1^2 + \omega_2^2 x_2^2)$. -/
def anisotropicHarmonic3D (ω₀ ω₁ ω₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (ω₀ ^ 2 * x 0 ^ 2 + ω₁ ^ 2 * x 1 ^ 2 + ω₂ ^ 2 * x 2 ^ 2)

theorem anisotropicHarmonic3D_def (ω₀ ω₁ ω₂ : ℝ) : anisotropicHarmonic3D ω₀ ω₁ ω₂ = fun x ↦
    (1 / 2 : ℝ) * (ω₀ ^ 2 * x 0 ^ 2 + ω₁ ^ 2 * x 1 ^ 2 + ω₂ ^ 2 * x 2 ^ 2) := by rfl

@[simp, grind =] theorem anisotropicHarmonic3D_apply (ω₀ ω₁ ω₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : anisotropicHarmonic3D ω₀ ω₁ ω₂ x =
    (1 / 2 : ℝ) * (ω₀ ^ 2 * x 0 ^ 2 + ω₁ ^ 2 * x 1 ^ 2 + ω₂ ^ 2 * x 2 ^ 2) := by rfl

/-- Smoothness ($C^\infty$) of `anisotropicHarmonic3D ω₀ ω₁ ω₂`. -/
theorem contDiff_anisotropicHarmonic3D (ω₀ ω₁ ω₂ : ℝ) :
    ContDiff ℝ ∞ (anisotropicHarmonic3D ω₀ ω₁ ω₂) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i ^ 2) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2
  rw [anisotropicHarmonic3D_def]
  exact contDiff_const.mul
    (((contDiff_const.mul (hp 0)).add (contDiff_const.mul (hp 1))).add (contDiff_const.mul (hp 2)))

private lemma fderiv_anisotropicHarmonic3D (ω₀ ω₁ ω₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x =
      (ω₀ ^ 2 * x 0) • EuclideanSpace.proj 0 + (ω₁ ^ 2 * x 1) • EuclideanSpace.proj 1 +
        (ω₂ ^ 2 * x 2) • EuclideanSpace.proj 2 := by
  let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hsq : ∀ (c : ℝ) (q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      HasFDerivAt (fun y ↦ c * (q y) ^ 2) ((2 * c * q x) • q) x := fun c q ↦
    ((q.hasFDerivAt.pow 2).const_mul c).congr_fderiv (by
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
  refine ((((hsq (ω₀ ^ 2) (p 0)).add (hsq (ω₁ ^ 2) (p 1))).add
    (hsq (ω₂ ^ 2) (p 2))).const_mul (1 / 2 : ℝ)).fderiv.trans ?_
  ext v; simp only [p, FunLike.coe_smul, add_apply, Pi.smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]; ring

private lemma sndFDeriv_anisotropicHarmonic3D (ω₀ ω₁ ω₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (anisotropicHarmonic3D ω₀ ω₁ ω₂)) x =
      (ω₀ ^ 2 • EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
        (ω₁ ^ 2 • EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
        (ω₂ ^ 2 • EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) := by
  let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [show fderiv ℝ (anisotropicHarmonic3D ω₀ ω₁ ω₂) = fun y ↦
      (ω₀ ^ 2 * p 0 y) • p 0 + (ω₁ ^ 2 * p 1 y) • p 1 + (ω₂ ^ 2 * p 2 y) • p 2 from
    funext (fderiv_anisotropicHarmonic3D ω₀ ω₁ ω₂)]
  have hlin : ∀ (c : ℝ) (q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      HasFDerivAt (fun y ↦ (c * q y) • q) ((c • q).smulRight q) x := fun c q ↦
    ((q.hasFDerivAt.const_mul c).smul_const q).congr_fderiv (by
      ext u v; simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul])
  exact (((hlin (ω₀ ^ 2) (p 0)).add (hlin (ω₁ ^ 2) (p 1))).add (hlin (ω₂ ^ 2) (p 2))).fderiv

private lemma grad_sq_and_laplacian_anisotropicHarmonic3D (ω₀ ω₁ ω₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪∇ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x, EuclideanSpace.single 0 1⟫_ℝ = ω₀ ^ 2 * x 0 ∧
      ‖∇ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x‖ ^ 2 =
        (ω₀ ^ 2 * x 0) ^ 2 + (ω₁ ^ 2 * x 1) ^ 2 + (ω₂ ^ 2 * x 2) ^ 2 ∧
      Δ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x = ω₀ ^ 2 + ω₁ ^ 2 + ω₂ ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (anisotropicHarmonic3D ω₀ ω₁ ω₂) x :=
    (contDiff_anisotropicHarmonic3D ω₀ ω₁ ω₂).contDiffAt.of_le (by simp)
  have hcomp : ∀ i : Fin 3, ∇ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x i =
      (if i = 0 then ω₀ ^ 2 * x 0 else if i = 1 then ω₁ ^ 2 * x 1 else ω₂ ^ 2 * x 2) := fun i ↦ by
    have hi : ⟪∇ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x, EuclideanSpace.single i 1⟫_ℝ =
        fderiv ℝ (anisotropicHarmonic3D ω₀ ω₁ ω₂) x (EuclideanSpace.single i 1) :=
      inner_gradient_left
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      fderiv_anisotropicHarmonic3D] at hi
    fin_cases i <;> simpa [EuclideanSpace.single] using hi
  refine ⟨by rw [EuclideanSpace.inner_single_right]; simp [hcomp 0], ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hcomp 0, hcomp 1, hcomp 2]; norm_num
  · rw [← sum_directionalHessian_single_eq_laplacian hcd, Fin.sum_univ_three]
    simp [directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_two_apply, sndFDeriv_anisotropicHarmonic3D, EuclideanSpace.single]

private lemma anisotropic_witness_props :
    let V := anisotropicHarmonic3D 1 2 3
    let r : EuclideanSpace ℝ (Fin 3) := (3 / Real.pi - Real.pi / 2) • EuclideanSpace.single 0 1
    let r' : EuclideanSpace ℝ (Fin 3) := (3 / Real.pi + Real.pi / 2) • EuclideanSpace.single 0 1
    let μ := 4 + (1 / 2 : ℝ) * (3 / Real.pi - Real.pi / 2) ^ 2
    r ≠ r' ∧ V r < μ ∧ V r' < μ ∧ V (symmCenter r r') < μ ∧ ∇ V (symmCenter r r') ≠ 0 ∧
      fermiWavenumber (1 / 2) 1 μ V r = 2 ∧ fermiWavenumber (1 / 2) 1 μ V r' = 1 ∧
      ‖symmRel r r'‖ = Real.pi ∧ symmRel r r' = (-Real.pi) • EuclideanSpace.single 0 (1 : ℝ) := by
  intro V r r' μ; have hpi := Real.pi_pos
  have hVr : V r = (1 / 2 : ℝ) * (3 / Real.pi - Real.pi / 2) ^ 2 := by
    simp [V, r, EuclideanSpace.single]
  have hVr' : V r' = (1 / 2 : ℝ) * (3 / Real.pi + Real.pi / 2) ^ 2 := by
    simp [V, r', EuclideanSpace.single]
  have hsq_diff : (3 / Real.pi + Real.pi / 2) ^ 2 - (3 / Real.pi - Real.pi / 2) ^ 2 = 6 := by
    field_simp [hpi.ne']; ring
  have hR0 : symmCenter r r' 0 = 3 / Real.pi ∧ symmCenter r r' 1 = 0 ∧ symmCenter r r' 2 = 0 :=
    ⟨by simp [symmCenter_apply, r, r', EuclideanSpace.single]; ring,
     by simp [symmCenter_apply, r, r', EuclideanSpace.single],
     by simp [symmCenter_apply, r, r', EuclideanSpace.single]⟩
  have hVR_lt : V (symmCenter r r') < μ := by
    have hVR : V (symmCenter r r') = 9 / (2 * Real.pi ^ 2) := by
      dsimp only [V]; rw [anisotropicHarmonic3D_apply, hR0.1, hR0.2.1, hR0.2.2]; ring
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h9 : 9 / (2 * Real.pi ^ 2) < 4 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hsq : 0 ≤ (3 / Real.pi - Real.pi / 2) ^ 2 := sq_nonneg _
    dsimp only [μ]; linarith
  have hgrad_ne : ∇ V (symmCenter r r') ≠ 0 := fun h0 ↦ by
    have hc := (grad_sq_and_laplacian_anisotropicHarmonic3D 1 2 3 (symmCenter r r')).1
    rw [h0, inner_zero_left, hR0.1] at hc; norm_num at hc
    exact hpi.ne' ((div_eq_zero_iff.mp hc.symm).resolve_left (by norm_num))
  have hsub_r : μ - V r = 4 := by dsimp only [μ]; rw [hVr]; ring
  have hsub_r' : μ - V r' = 1 := by dsimp only [μ]; rw [hVr']; linarith [hsq_diff]
  have hkF_r : fermiWavenumber (1 / 2) 1 μ V r = 2 := by
    rw [fermiWavenumber_apply, fermiWavenumberSq_apply, hsub_r,
      show (2 : ℝ) * (1 / 2) / 1 ^ 2 * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkF_r' : fermiWavenumber (1 / 2) 1 μ V r' = 1 := by
    rw [fermiWavenumber_apply, fermiWavenumberSq_apply, hsub_r']; norm_num
  have hs_eq : symmRel r r' = (-Real.pi) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [r, r', EuclideanSpace.single]; ring
  have hs_norm : ‖symmRel r r'‖ = Real.pi := by
    rw [hs_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpi]; simp
  have hrr' : r ≠ r' := fun h ↦ by
    rw [h, symmRel_self, norm_zero] at hs_norm; exact hpi.ne hs_norm
  exact ⟨hrr', by linarith, by linarith, hVR_lt, hgrad_ne, hkF_r, hkF_r', hs_norm, hs_eq⟩

private lemma witness_bessel_vals :
    Real.besselJ (1 / 2) Real.pi = 0 ∧ Real.besselJ (1 / 2) (2 * Real.pi) = 0 ∧
      Real.besselJ ((3 : ℝ) / 2) Real.pi = Real.sqrt 2 / Real.pi ∧
      Real.besselJ ((3 : ℝ) / 2) (2 * Real.pi) = -(1 / Real.pi) ∧
      Real.besselJ (-1 / 2) Real.pi = -(Real.sqrt 2 / Real.pi) ∧
      Real.besselJ (-1 / 2) (2 * Real.pi) = 1 / Real.pi ∧
      Real.besselJ (-(3 / 2 : ℝ)) Real.pi = Real.sqrt 2 / Real.pi ^ 2 ∧
      Real.besselJ (-(3 / 2 : ℝ)) (2 * Real.pi) = -(1 / (2 * Real.pi ^ 2)) ∧
      (2 * Real.pi * Real.pi) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 * Real.pi ^ 3 ∧
      (2 * Real.pi * (2 * Real.pi)) ^ ((3 : ℝ) / 2) = 8 * Real.pi ^ 3 := by
  have hp := Real.pi_pos; have h2p : 0 < 2 * Real.pi := by positivity
  have hsq1 : Real.sqrt (2 / (Real.pi * Real.pi)) = Real.sqrt 2 / Real.pi := by
    rw [show 2 / (Real.pi * Real.pi) = 2 * (1 / Real.pi) ^ 2 by field_simp [hp.ne'],
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  have hsq2 : Real.sqrt (2 / (Real.pi * (2 * Real.pi))) = 1 / Real.pi := by
    rw [show 2 / (Real.pi * (2 * Real.pi)) = (1 / Real.pi) ^ 2 by field_simp [hp.ne'],
      Real.sqrt_sq (by positivity)]
  refine ⟨by rw [Real.besselJ_one_half hp, Real.sin_pi, mul_zero],
    by rw [Real.besselJ_one_half h2p, Real.sin_two_pi, mul_zero],
    by rw [Real.besselJ_three_halves hp, Real.sin_pi, Real.cos_pi, hsq1]; ring,
    by rw [Real.besselJ_three_halves h2p, Real.sin_two_pi, Real.cos_two_pi, hsq2]; ring,
    by rw [Real.besselJ_neg_one_half hp, Real.cos_pi, hsq1]; ring,
    by rw [Real.besselJ_neg_one_half h2p, Real.cos_two_pi, hsq2]; ring,
    by rw [besselJ_neg_three_halves hp, Real.sin_pi, Real.cos_pi, hsq1]; ring,
    by rw [besselJ_neg_three_halves h2p, Real.sin_two_pi, Real.cos_two_pi, hsq2]; ring,
    by rw [rpow_two_pi_three_halves hp, hsq1]; field_simp [hp.ne'],
    by rw [rpow_two_pi_three_halves h2p, hsq2]; field_simp [hp.ne']; norm_num⟩

private lemma kodmNonSymm_aniso_axis {μ c kF α : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hs : symmRel (c • EuclideanSpace.single 0 1) y = α • EuclideanSpace.single 0 (1 : ℝ))
    (hsn : ‖symmRel (c • EuclideanSpace.single 0 1) y‖ = Real.pi)
    (hαn : |α| = Real.pi) (hα : α ≠ 0)
    (hkF : fermiWavenumber (1 / 2) 1 μ (anisotropicHarmonic3D 1 2 3)
      (c • EuclideanSpace.single 0 1) = kF)
    (hj0 : Real.besselJ (1 / 2) (kF * Real.pi) = 0) :
    kodmNonSymm 3 1 (1 / 2) 1 μ (anisotropicHarmonic3D 1 2 3) (c • EuclideanSpace.single 0 1) y =
      1 * kF ^ 3 / (2 * Real.pi * (kF * Real.pi)) ^ ((3 : ℝ) / 2) *
          Real.besselJ ((3 : ℝ) / 2) (kF * Real.pi) +
        (-14 * (1 * kF ^ (-1 : ℤ) * (kF * Real.pi) ^ 2 / (24 * (2 * Real.pi *
            (kF * Real.pi)) ^ ((3 : ℝ) / 2)) * Real.besselJ (-1 / 2) (kF * Real.pi)) +
          c ^ 2 * (1 * kF ^ (-3 : ℤ) * (kF * Real.pi) ^ 3 / (96 * (2 * Real.pi *
            (kF * Real.pi)) ^ ((3 : ℝ) / 2)) * Real.besselJ (-(3 / 2 : ℝ)) (kF * Real.pi)) +
          c ^ 2 * (1 * kF ^ (-3 : ℤ) * (kF * Real.pi) ^ 4 / (32 * (2 * Real.pi *
            (kF * Real.pi)) ^ ((3 : ℝ) / 2)) * Real.besselJ (-1 / 2) (kF * Real.pi))) := by
  let V := anisotropicHarmonic3D 1 2 3
  let x : EuclideanSpace ℝ (Fin 3) := c • EuclideanSpace.single 0 1
  have hVcd : ContDiffAt ℝ 2 V x :=
    (contDiff_anisotropicHarmonic3D 1 2 3).contDiffAt.of_le (by simp)
  have heq : ∇ (fermiWavenumberSq (1 / 2) 1 μ V) x = -(1 : ℝ) • ∇ V x := by
    rw [gradient_fermiWavenumberSq (hVcd.differentiableAt (by simp))]; norm_num
  have hΔ : Δ (fermiWavenumberSq (1 / 2) 1 μ V) x = -14 := by
    rw [laplacian_fermiWavenumberSq hVcd,
      (grad_sq_and_laplacian_anisotropicHarmonic3D 1 2 3 x).2.2]; norm_num
  have hn : ‖∇ (fermiWavenumberSq (1 / 2) 1 μ V) x‖ ^ 2 = c ^ 2 := by
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul,
      (grad_sq_and_laplacian_anisotropicHarmonic3D 1 2 3 x).2.1]; simp [x, EuclideanSpace.single]
  have hd : ⟪∇ (fermiWavenumberSq (1 / 2) 1 μ V) x, ‖symmRel x y‖⁻¹ • symmRel x y⟫_ℝ ^ 2 =
      c ^ 2 := by
    rw [heq, hsn, ← hαn, hs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      (grad_sq_and_laplacian_anisotropicHarmonic3D 1 2 3 x).1]
    have hx0 : x 0 = c := by simp [x, EuclideanSpace.single]
    rw [hx0, mul_pow, mul_pow, mul_pow, inv_pow, sq_abs]; field_simp [hα]
  simp only [kodmNonSymm_apply, kodmA0_apply, kodmA1_apply, kodmA2_apply, besselPrefactor_apply]
  rw [hkF, hd, hsn, hΔ, hn, Nat.cast_ofNat, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
    show (3 : ℝ) / 2 - 2 = -1 / 2 by norm_num,
    show (3 : ℝ) / 2 - 3 = -(3 / 2 : ℝ) by norm_num, show ((3 : ℕ) : ℤ) - 3 = 0 by norm_num,
    show ((3 : ℕ) : ℤ) - 4 = -1 by norm_num, show ((3 : ℕ) : ℤ) - 6 = -3 by norm_num, hj0]
  ring

private lemma witness_poly_ne_zero :
    1 / (2 * Real.pi ^ 4) + 7 / (24 * Real.pi ^ 2) +
        (1 / (192 * Real.pi ^ 2) - 1 / 64) * (3 / Real.pi + Real.pi / 2) ^ 2 ≠
      -(1 / Real.pi ^ 4) - 7 / (48 * Real.pi ^ 2) +
        (1 / 128 - 1 / (1536 * Real.pi ^ 2)) * (3 / Real.pi - Real.pi / 2) ^ 2 := by
  have hid : ∀ x : ℝ, x ≠ 0 → 1536 * x ^ 4 * ((1 / (2 * x ^ 4) + 7 / (24 * x ^ 2) +
      (1 / (192 * x ^ 2) - 1 / 64) * (3 / x + x / 2) ^ 2) - (-(1 / x ^ 4) - 7 / (48 * x ^ 2) +
      (1 / 128 - 1 / (1536 * x ^ 2)) * (3 / x - x / 2) ^ 2)) =
      2385 - x ^ 2 * (9 * x ^ 4 + (135 / 4 : ℝ) * x ^ 2 - 369) := fun x hx ↦ by
    field_simp [hx]; ring
  intro heq
  have h0 : 2385 - Real.pi ^ 2 * (9 * Real.pi ^ 4 + (135 / 4 : ℝ) * Real.pi ^ 2 - 369) = 0 := by
    rw [← hid Real.pi Real.pi_ne_zero, heq, sub_self, mul_zero]
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hquad : 663 < 9 * Real.pi ^ 4 + (135 / 4 : ℝ) * Real.pi ^ 2 - 369 := by nlinarith only [hpi2]
  nlinarith only [h0, hpi2, hquad]

/-- **Explicit non-Hermiticity of `kodmNonSymm`** on `anisotropicHarmonic3D 1 2 3`. -/
theorem kodmNonSymm_not_hermitian_anisotropicHarmonic3D :
    let V := anisotropicHarmonic3D 1 2 3; let r₀ := 3 / Real.pi - Real.pi / 2
    let r₁ := 3 / Real.pi + Real.pi / 2; let μ := 4 + (1 / 2 : ℝ) * r₀ ^ 2
    let r : EuclideanSpace ℝ (Fin 3) := r₀ • EuclideanSpace.single 0 1
    let r' : EuclideanSpace ℝ (Fin 3) := r₁ • EuclideanSpace.single 0 1
    kodmNonSymm 3 1 (1 / 2) 1 μ V r' r ≠ kodmNonSymm 3 1 (1 / 2) 1 μ V r r' := by
  intro V r₀ r₁ μ r r'
  obtain ⟨_, _, _, _, _, hkF_r, hkF_r', hs_norm, hs_eq⟩ := anisotropic_witness_props
  have hs_norm' : ‖symmRel r' r‖ = Real.pi := by rw [← norm_symmRel_comm, hs_norm]
  have hs_eq' : symmRel r' r = Real.pi • EuclideanSpace.single 0 (1 : ℝ) := by
    rw [symmRel_swap, hs_eq, neg_smul, neg_neg]
  obtain ⟨hj0_pi, hj0_2pi, hj3_pi, hj3_2pi, hjn1_pi, hjn1_2pi, hjn3_pi, hjn3_2pi, hrp_pi,
    hrp_2pi⟩ := witness_bessel_vals
  have hval_r : kodmNonSymm 3 1 (1 / 2) 1 μ V r r' = -(1 / Real.pi ^ 4) - 7 / (48 * Real.pi ^ 2) +
      (1 / 128 - 1 / (1536 * Real.pi ^ 2)) * r₀ ^ 2 := by
    rw [kodmNonSymm_aniso_axis hs_eq hs_norm (by rw [abs_neg, abs_of_pos Real.pi_pos])
      (neg_ne_zero.mpr Real.pi_ne_zero) hkF_r hj0_2pi, hj3_2pi, hjn1_2pi, hjn3_2pi, hrp_2pi]
    dsimp only [r₀]; norm_num; field_simp [Real.pi_ne_zero]; ring
  have hval_r' : kodmNonSymm 3 1 (1 / 2) 1 μ V r' r = 1 / (2 * Real.pi ^ 4) +
      7 / (24 * Real.pi ^ 2) + (1 / (192 * Real.pi ^ 2) - 1 / 64) * r₁ ^ 2 := by
    rw [kodmNonSymm_aniso_axis hs_eq' hs_norm' (abs_of_pos Real.pi_pos) Real.pi_ne_zero hkF_r'
      (by simpa using hj0_pi)]
    simp only [one_mul]; rw [hj3_pi, hjn1_pi, hjn3_pi, hrp_pi]
    dsimp only [r₁]; norm_num; have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hsq2]; ring
  intro heq; rw [hval_r', hval_r] at heq; exact witness_poly_ne_zero heq

/-- **Explicit non-Hermiticity of `wkodmNonSymm`** on `anisotropicHarmonic3D 1 2 3`. -/
theorem wkodmNonSymm_not_hermitian_anisotropicHarmonic3D :
    let V := anisotropicHarmonic3D 1 2 3; let r₀ := 3 / Real.pi - Real.pi / 2
    let r₁ := 3 / Real.pi + Real.pi / 2; let μ := 4 + (1 / 2 : ℝ) * r₀ ^ 2
    let r : EuclideanSpace ℝ (Fin 3) := r₀ • EuclideanSpace.single 0 1
    let r' : EuclideanSpace ℝ (Fin 3) := r₁ • EuclideanSpace.single 0 1
    wkodmNonSymm 1 (1 / 2) 1 μ V r' r ≠ star (wkodmNonSymm 1 (1 / 2) 1 μ V r r') := by
  intro V r₀ r₁ μ r r' heq
  obtain ⟨hrr', hVr, hVr', _, _, _, _, _, _⟩ := anisotropic_witness_props
  have hcd_r : ContDiffAt ℝ 2 V r :=
    (contDiff_anisotropicHarmonic3D 1 2 3).contDiffAt.of_le (by simp)
  have hcd_r' : ContDiffAt ℝ 2 V r' :=
    (contDiff_anisotropicHarmonic3D 1 2 3).contDiffAt.of_le (by simp)
  rw [wkodmNonSymm_eq_kodmNonSymm 1 hcd_r' (by norm_num) one_pos hrr'.symm hVr',
    wkodmNonSymm_eq_kodmNonSymm 1 hcd_r (by norm_num) one_pos hrr' hVr,
    Complex.star_def, Complex.conj_ofReal] at heq
  exact kodmNonSymm_not_hermitian_anisotropicHarmonic3D (Complex.ofReal_injective heq)

/-- **Joint non-vacuity on the 3D anisotropic harmonic trap**: simultaneously certifies smoothness,
off-diagonality, classically allowed points with non-vanishing center-of-mass gradient, exact
Fermi wavenumbers, three-way unification (`wkodmSymm = kodmSymm = gvodmCartesian`), Hermiticity of
both `gvodmCartesian` and `wkodmSymm`, and explicit non-Hermiticity of both `kodmNonSymm` and
`wkodmNonSymm` on the same physical trap. -/
theorem joint_nonvacuity_anisotropic_harmonic :
    let V := anisotropicHarmonic3D 1 2 3; let r₀ := 3 / Real.pi - Real.pi / 2
    let r₁ := 3 / Real.pi + Real.pi / 2; let μ := 4 + (1 / 2 : ℝ) * r₀ ^ 2
    let r : EuclideanSpace ℝ (Fin 3) := r₀ • EuclideanSpace.single 0 1
    let r' : EuclideanSpace ℝ (Fin 3) := r₁ • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧ r ≠ r' ∧ V r < μ ∧ V r' < μ ∧ V (symmCenter r r') < μ ∧
      ∇ V (symmCenter r r') ≠ 0 ∧
      fermiWavenumber (1 / 2) 1 μ V r = 2 ∧ fermiWavenumber (1 / 2) 1 μ V r' = 1 ∧
      ‖symmRel r r'‖ = Real.pi ∧
      (wkodmSymm 3 1 (1 / 2) 1 μ V (symmCenter r r') (symmRel r r') =
          (kodmSymm 3 1 (1 / 2) 1 μ V (symmCenter r r') (symmRel r r') : ℂ) ∧
        (kodmSymm 3 1 (1 / 2) 1 μ V (symmCenter r r') (symmRel r r') : ℂ) =
          gvodmCartesian 3 1 (1 / 2) 1 μ V r r') ∧
      gvodmCartesian 3 1 (1 / 2) 1 μ V r' r = star (gvodmCartesian 3 1 (1 / 2) 1 μ V r r') ∧
      wkodmSymm 3 1 (1 / 2) 1 μ V (symmCenter r' r) (symmRel r' r) =
        star (wkodmSymm 3 1 (1 / 2) 1 μ V (symmCenter r r') (symmRel r r')) ∧
      kodmNonSymm 3 1 (1 / 2) 1 μ V r' r ≠ kodmNonSymm 3 1 (1 / 2) 1 μ V r r' ∧
      wkodmNonSymm 1 (1 / 2) 1 μ V r' r ≠ star (wkodmNonSymm 1 (1 / 2) 1 μ V r r') := by
  intro V r₀ r₁ μ r r'
  obtain ⟨hrr', hVr, hVr', hVR, hgrad_ne, hkF_r, hkF_r', hs_norm, _⟩ := anisotropic_witness_props
  have hV_cd : ContDiff ℝ ∞ V := contDiff_anisotropicHarmonic3D 1 2 3
  have hVR_cd : ContDiffAt ℝ 2 V (symmCenter r r') := hV_cd.contDiffAt.of_le (by simp)
  have hunif := semiclassical_odm_unification_cartesian 3 1 (m := 1 / 2) (ħ := 1)
    (by norm_num) one_pos hrr' hVR hVR_cd
  exact ⟨hV_cd, hrr', hVr, hVr', hVR, hgrad_ne, hkF_r, hkF_r', hs_norm, ⟨hunif.1, hunif.2.1⟩,
    gvodmCartesian_hermitian 3 1 (1 / 2) 1 μ V r r',
    wkodmSymm_cartesian_hermitian 3 1 (m := 1 / 2) (ħ := 1) (by norm_num) one_pos hrr' hVR hVR_cd,
    kodmNonSymm_not_hermitian_anisotropicHarmonic3D,
    wkodmNonSymm_not_hermitian_anisotropicHarmonic3D⟩

end Papers.arxiv_2402_02206

end
