module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2406_12855.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Spin Field, Connection, and Gauss–Codazzi–Ricci Curvatures for $S^3 \times \mathbb{R}$

This module formalizes the first part of the explicit
$S^3 \times \mathbb{R} \subset \mathbb{R}^{1,9}$ example from Subsubsection 3.1.1 of
`arXiv:2406.12855v1`, verifying:

- the spin field $\psi_{\mathrm{ex}}(x)$ and its normalization
  $\tilde{\psi}_{\mathrm{ex}}\psi_{\mathrm{ex}} = 1$;
- the extrinsic curvature $H_\alpha{}^{\mu i}$, Levi-Civita connection $\omega_\alpha{}^{\mu\nu}$,
  and satisfaction of the Killing spin field PDE
  $\partial_\alpha \psi_{\mathrm{ex}} = \Omega_\alpha \psi_{\mathrm{ex}}$;
- the intrinsic curvature components
  $R_{12}{}^{12} = R_{13}{}^{13} = R_{23}{}^{23} = -4/(1+r^2)^2$ (all other independent
  components zero) and vanishing of the Gauss, Codazzi, and Ricci residuals.

## Main declarations

- `spatialRadiusSq`: squared spatial radius $r^2 = x_1^2 + x_2^2 + x_3^2$.
- `sphereSpinField`: explicit spin field $\psi_{\mathrm{ex}}(x) \in Cl_{1,9}$.
- `sphereExtrinsic`, `sphereConnection`: extrinsic curvature and tangent spin connection.
- `sphereSpinField_solves_killingSpinEq`: proof that $\psi_{\mathrm{ex}}$ satisfies the Killing
  spin field equation.
- `sphere_intrinsicCurvature_eq`, `sphere_intrinsicCurvature_12`, `sphere_intrinsicCurvature_13`,
  `sphere_intrinsicCurvature_23`, `sphere_intrinsicCurvature_other`: intrinsic curvature tensor.
- `sphere_gaussResidual_eq_zero`, `sphere_codazziResidual_eq_zero`,
  `sphere_ricciResidual_eq_zero`: vanishing of the Gauss–Codazzi–Ricci residuals.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Subsubsection 3.1.1 ("Example"), lines 480–524, `arXiv:2406.12855v1`.

## Formalization notes

None in the spin field, connection, Killing spin field PDE, or Gauss–Codazzi–Ricci curvature
identities formalized in this module.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-! ### 1. Spatial radius and explicit spin field $\psi_{\mathrm{ex}}$ -/

/-- Squared spatial radius $r^2 = x_1^2 + x_2^2 + x_3^2$ on $\mathbb{R}^{1,3}$. -/
def spatialRadiusSq (x : Fin 4 → ℝ) : ℝ :=
  x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

theorem spatialRadiusSq_def (x : Fin 4 → ℝ) :
    spatialRadiusSq x = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  unfold spatialRadiusSq; rfl

theorem spatialRadiusSq_nonneg (x : Fin 4 → ℝ) : 0 ≤ spatialRadiusSq x := by
  rw [spatialRadiusSq_def]; positivity

theorem one_add_spatialRadiusSq_pos (x : Fin 4 → ℝ) : 0 < 1 + spatialRadiusSq x := by
  linarith [spatialRadiusSq_nonneg x]

theorem one_add_spatialRadiusSq_ne_zero (x : Fin 4 → ℝ) : 1 + spatialRadiusSq x ≠ 0 :=
  (one_add_spatialRadiusSq_pos x).ne'

theorem sqrt_one_add_spatialRadiusSq_pos (x : Fin 4 → ℝ) :
    0 < Real.sqrt (1 + spatialRadiusSq x) := Real.sqrt_pos.mpr (one_add_spatialRadiusSq_pos x)

theorem sqrt_one_add_spatialRadiusSq_ne_zero (x : Fin 4 → ℝ) :
    Real.sqrt (1 + spatialRadiusSq x) ≠ 0 := (sqrt_one_add_spatialRadiusSq_pos x).ne'

theorem sq_sqrt_one_add_spatialRadiusSq (x : Fin 4 → ℝ) :
    Real.sqrt (1 + spatialRadiusSq x) ^ 2 = 1 + spatialRadiusSq x :=
  Real.sq_sqrt (one_add_spatialRadiusSq_pos x).le

/-- Explicit spin field $\psi_{\mathrm{ex}}(x) \in Cl_{1,9}$ generating the $S^3 \times \mathbb{R}$
immersion:
$$\psi_{\mathrm{ex}}(x) = \frac{1}{\sqrt{1+r^2}} - \frac{x_1}{\sqrt{1+r^2}}\hat{e}_1\hat{e}_5
- \frac{x_2}{\sqrt{1+r^2}}\hat{e}_2\hat{e}_5 - \frac{x_3}{\sqrt{1+r^2}}\hat{e}_3\hat{e}_5.$$ -/
noncomputable def sphereSpinField (x : Fin 4 → ℝ) : Cl19 :=
  let s := Real.sqrt (1 + spatialRadiusSq x)
  algebraMap ℝ Cl19 (1 / s) -
    (x 1 / s) • (eHat (tangentIdx 1) * eHat (normalIdx 1)) -
    (x 2 / s) • (eHat (tangentIdx 2) * eHat (normalIdx 1)) -
    (x 3 / s) • (eHat (tangentIdx 3) * eHat (normalIdx 1))

theorem sphereSpinField_def (x : Fin 4 → ℝ) :
    sphereSpinField x =
      let s := Real.sqrt (1 + spatialRadiusSq x)
      algebraMap ℝ Cl19 (1 / s) -
        (x 1 / s) • (eHat (tangentIdx 1) * eHat (normalIdx 1)) -
        (x 2 / s) • (eHat (tangentIdx 2) * eHat (normalIdx 1)) -
        (x 3 / s) • (eHat (tangentIdx 3) * eHat (normalIdx 1)) := by
  unfold sphereSpinField; rfl

section BivectorAlgebra

private lemma eta_t1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
private lemma eta_t2 : eta (tangentIdx 2) = 1 := eta_tangentIdx_succ 1
private lemma eta_t3 : eta (tangentIdx 3) = 1 := eta_tangentIdx_succ 2

/-- The bivector $\hat{e}_1 \hat{e}_5 \in Cl_{1,9}$. -/
noncomputable def biv15 : Cl19 := eHat (tangentIdx 1) * eHat (normalIdx 1)

/-- The bivector $\hat{e}_2 \hat{e}_5 \in Cl_{1,9}$. -/
noncomputable def biv25 : Cl19 := eHat (tangentIdx 2) * eHat (normalIdx 1)

/-- The bivector $\hat{e}_3 \hat{e}_5 \in Cl_{1,9}$. -/
noncomputable def biv35 : Cl19 := eHat (tangentIdx 3) * eHat (normalIdx 1)

theorem biv15_def : biv15 = eHat (tangentIdx 1) * eHat (normalIdx 1) := by
  unfold biv15; rfl

theorem biv25_def : biv25 = eHat (tangentIdx 2) * eHat (normalIdx 1) := by
  unfold biv25; rfl

theorem biv35_def : biv35 = eHat (tangentIdx 3) * eHat (normalIdx 1) := by
  unfold biv35; rfl

theorem biv15_sq : biv15 * biv15 = -1 := by
  rw [biv15_def, eHat_mul_eHat_sq_of_ne (tangentIdx_ne_normalIdx 1 1), eta_normalIdx, eta_t1]; simp

theorem biv25_sq : biv25 * biv25 = -1 := by
  rw [biv25_def, eHat_mul_eHat_sq_of_ne (tangentIdx_ne_normalIdx 2 1), eta_normalIdx, eta_t2]; simp

theorem biv35_sq : biv35 * biv35 = -1 := by
  rw [biv35_def, eHat_mul_eHat_sq_of_ne (tangentIdx_ne_normalIdx 3 1), eta_normalIdx, eta_t3]; simp

private lemma biv_anticomm {a b : Fin 4} (hab : a ≠ b) :
    (eHat (tangentIdx a) * eHat (normalIdx 1)) *
      (eHat (tangentIdx b) * eHat (normalIdx 1)) =
    -((eHat (tangentIdx b) * eHat (normalIdx 1)) *
      (eHat (tangentIdx a) * eHat (normalIdx 1))) := by
  have ha5 : tangentIdx a ≠ normalIdx 1 := tangentIdx_ne_normalIdx a 1
  have hb5 : tangentIdx b ≠ normalIdx 1 := tangentIdx_ne_normalIdx b 1
  have hab' : tangentIdx a ≠ tangentIdx b := tangentIdx_injective.ne hab
  calc
    (eHat (tangentIdx a) * eHat (normalIdx 1)) * (eHat (tangentIdx b) * eHat (normalIdx 1))
      = eHat (tangentIdx a) * (eHat (normalIdx 1) * eHat (tangentIdx b)) * eHat (normalIdx 1) := by
          simp only [mul_assoc]
    _ = -(eHat (tangentIdx a) * eHat (tangentIdx b) *
          (eHat (normalIdx 1) * eHat (normalIdx 1))) := by
          rw [eHat_mul_eHat_of_ne hb5.symm]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = eHat (tangentIdx b) * (eHat (tangentIdx a) * eHat (normalIdx 1)) * eHat (normalIdx 1) := by
          rw [eHat_mul_eHat_of_ne hab']; simp only [neg_mul, neg_neg, mul_assoc]
    _ = -((eHat (tangentIdx b) * eHat (normalIdx 1)) *
          (eHat (tangentIdx a) * eHat (normalIdx 1))) := by
          conv_lhs => rw [eHat_mul_eHat_of_ne ha5]
          simp only [mul_neg, neg_mul, mul_assoc]

theorem biv25_mul_biv15 : biv25 * biv15 = -(biv15 * biv25) := biv_anticomm (by decide)
theorem biv35_mul_biv15 : biv35 * biv15 = -(biv15 * biv35) := biv_anticomm (by decide)
theorem biv35_mul_biv25 : biv35 * biv25 = -(biv25 * biv35) := biv_anticomm (by decide)

/-- Quaternion-type linear combination $c_0 + c_1 \hat{e}_1\hat{e}_5 + c_2 \hat{e}_2\hat{e}_5 +
c_3 \hat{e}_3\hat{e}_5 \in Cl_{1,9}$. -/
noncomputable def linCombBiv (c0 c1 c2 c3 : ℝ) : Cl19 :=
  algebraMap ℝ Cl19 c0 + c1 • biv15 + c2 • biv25 + c3 • biv35

theorem linCombBiv_def (c0 c1 c2 c3 : ℝ) :
    linCombBiv c0 c1 c2 c3 =
      algebraMap ℝ Cl19 c0 + c1 • biv15 + c2 • biv25 + c3 • biv35 := by
  unfold linCombBiv; rfl

/-- Span of the three bivectors $\hat{e}_a\hat{e}_5$ and their pairwise products in $Cl_{1,9}$. -/
noncomputable def biv2Span (d1 d2 d3 d12 d13 d23 : ℝ) : Cl19 :=
  d1 • biv15 + d2 • biv25 + d3 • biv35 +
    d12 • (biv15 * biv25) + d13 • (biv15 * biv35) + d23 • (biv25 * biv35)

theorem biv2Span_def (d1 d2 d3 d12 d13 d23 : ℝ) :
    biv2Span d1 d2 d3 d12 d13 d23 =
      d1 • biv15 + d2 • biv25 + d3 • biv35 +
        d12 • (biv15 * biv25) + d13 • (biv15 * biv35) + d23 • (biv25 * biv35) := by
  unfold biv2Span; rfl

theorem biv2Span_mul_linCombBiv (d1 d2 d3 d12 d13 d23 b0 b1 b2 b3 : ℝ) :
    biv2Span d1 d2 d3 d12 d13 d23 * linCombBiv b0 b1 b2 b3 =
      linCombBiv
        (-d1 * b1 - d2 * b2 - d3 * b3)
        (d1 * b0 - d12 * b2 - d13 * b3)
        (d2 * b0 + d12 * b1 - d23 * b3)
        (d3 * b0 + d13 * b1 + d23 * b2) +
      (d1 * b2 - d2 * b1 + d12 * b0) • (biv15 * biv25) +
      (d1 * b3 - d3 * b1 + d13 * b0) • (biv15 * biv35) +
      (d2 * b3 - d3 * b2 + d23 * b0) • (biv25 * biv35) +
      (d12 * b3 - d13 * b2 + d23 * b1) • (biv15 * biv25 * biv35) := by
  have h123 : (biv15 * biv35) * biv25 = -(biv15 * biv25 * biv35) := by
    rw [mul_assoc, biv35_mul_biv25, mul_neg, mul_assoc]
  have h231 : (biv25 * biv35) * biv15 = biv15 * biv25 * biv35 := by
    rw [mul_assoc, biv35_mul_biv15, mul_neg, ← mul_assoc, biv25_mul_biv15, neg_mul, neg_neg,
      mul_assoc]
  have haba : ∀ {a b : Cl19}, a * a = -1 → b * a = -(a * b) → (a * b) * a = b := fun ha hba ↦ by
    rw [mul_assoc, hba, mul_neg, ← mul_assoc, ha, neg_mul, one_mul, neg_neg]
  have habb : ∀ {a b : Cl19}, b * b = -1 → (a * b) * b = -a := fun hb ↦ by
    rw [mul_assoc, hb, mul_neg_one]
  have h121 := haba biv15_sq biv25_mul_biv15
  have h122 := habb biv25_sq (a := biv15)
  have h131 := haba biv15_sq biv35_mul_biv15
  have h133 := habb biv35_sq (a := biv15)
  have h232 := haba biv25_sq biv35_mul_biv25
  have h233 := habb biv35_sq (a := biv25)
  unfold biv2Span linCombBiv
  simp only [add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
    mul_one, biv15_sq, biv25_sq, biv35_sq, biv25_mul_biv15, biv35_mul_biv15,
    biv35_mul_biv25, h123, h231, h121, h122, h131, h133, h232, h233]
  module

theorem linCombBiv_mul (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    linCombBiv a0 a1 a2 a3 * linCombBiv b0 b1 b2 b3 =
      linCombBiv
        (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3)
        (a0 * b1 + a1 * b0)
        (a0 * b2 + a2 * b0)
        (a0 * b3 + a3 * b0) +
      (a1 * b2 - a2 * b1) • (biv15 * biv25) +
      (a1 * b3 - a3 * b1) • (biv15 * biv35) +
      (a2 * b3 - a3 * b2) • (biv25 * biv35) := by
  have hsplit : linCombBiv a0 a1 a2 a3 =
      algebraMap ℝ Cl19 a0 + biv2Span a1 a2 a3 0 0 0 := by
    simp [linCombBiv, biv2Span, add_assoc]
  rw [hsplit, add_mul, biv2Span_mul_linCombBiv]
  unfold linCombBiv
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_add]
  module

end BivectorAlgebra

theorem reverse_sphereSpinField (x : Fin 4 → ℝ) :
    reverse (sphereSpinField x) =
      let s := Real.sqrt (1 + spatialRadiusSq x)
      algebraMap ℝ Cl19 (1 / s) +
        (x 1 / s) • (eHat (tangentIdx 1) * eHat (normalIdx 1)) +
        (x 2 / s) • (eHat (tangentIdx 2) * eHat (normalIdx 1)) +
        (x 3 / s) • (eHat (tangentIdx 3) * eHat (normalIdx 1)) := by
  rw [sphereSpinField_def]
  simp only [map_sub, reverse.commutes, map_smul,
    reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx _ 1), smul_neg, sub_neg_eq_add]

theorem reverse_sphereSpinField_mul_self (x : Fin 4 → ℝ) :
    reverse (sphereSpinField x) * sphereSpinField x = 1 := by
  let s := Real.sqrt (1 + spatialRadiusSq x)
  have hrev : reverse (sphereSpinField x) =
      linCombBiv (1 / s) (x 1 / s) (x 2 / s) (x 3 / s) := by
    rw [reverse_sphereSpinField]; simp only [linCombBiv, biv15, biv25, biv35, s]
  have hpsi : sphereSpinField x =
      linCombBiv (1 / s) (-(x 1 / s)) (-(x 2 / s)) (-(x 3 / s)) := by
    rw [sphereSpinField_def]
    simp only [linCombBiv, biv15, biv25, biv35, neg_smul, sub_eq_add_neg, s]
  rw [hrev, hpsi, linCombBiv_mul]
  have hsq : s ^ 2 = 1 + spatialRadiusSq x := sq_sqrt_one_add_spatialRadiusSq x
  have hc0 : (1 / s) * (1 / s) - (x 1 / s) * (-(x 1 / s)) -
      (x 2 / s) * (-(x 2 / s)) - (x 3 / s) * (-(x 3 / s)) = 1 := by
    calc
      (1 / s) * (1 / s) - (x 1 / s) * (-(x 1 / s)) -
          (x 2 / s) * (-(x 2 / s)) - (x 3 / s) * (-(x 3 / s))
        = (1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / s ^ 2 := by ring
      _ = 1 := by
          rw [hsq, spatialRadiusSq_def]; field_simp [one_add_spatialRadiusSq_ne_zero x]; ring
  have hc1 : (1 / s) * (-(x 1 / s)) + (x 1 / s) * (1 / s) = 0 := by ring
  have hc2 : (1 / s) * (-(x 2 / s)) + (x 2 / s) * (1 / s) = 0 := by ring
  have hc3 : (1 / s) * (-(x 3 / s)) + (x 3 / s) * (1 / s) = 0 := by ring
  have hc12 : (x 1 / s) * (-(x 2 / s)) - (x 2 / s) * (-(x 1 / s)) = 0 := by ring
  have hc13 : (x 1 / s) * (-(x 3 / s)) - (x 3 / s) * (-(x 1 / s)) = 0 := by ring
  have hc23 : (x 2 / s) * (-(x 3 / s)) - (x 3 / s) * (-(x 2 / s)) = 0 := by ring
  rw [hc0, hc1, hc2, hc3, hc12, hc13, hc23]
  simp [linCombBiv]

theorem sphereSpinField_mem_even (x : Fin 4 → ℝ) :
    sphereSpinField x ∈ evenOdd minkowskiForm 0 := by
  have heHat_odd : ∀ I : Fin 10, eHat I ∈ evenOdd minkowskiForm 1 := fun I ↦ by
    rw [eHat_def]
    exact ι_mem_evenOdd_one minkowskiForm _
  have hbiv_even : ∀ a : Fin 4,
      eHat (tangentIdx a) * eHat (normalIdx 1) ∈ evenOdd minkowskiForm 0 := fun a ↦
    SetLike.GradedMul.mul_mem (heHat_odd (tangentIdx a)) (heHat_odd (normalIdx 1))
  rw [sphereSpinField_def]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
  · exact Submodule.smul_mem _ _ (hbiv_even 1)
  · exact Submodule.smul_mem _ _ (hbiv_even 2)
  · exact Submodule.smul_mem _ _ (hbiv_even 3)

/-! ### 2. Extrinsic curvature, spin connection, Killing spin equation, and curvatures -/

/-- Extrinsic curvature $H_\alpha{}^{\mu i}$ for the $S^3 \times \mathbb{R}$ immersion:
$H_\mu{}^{\mu 5} = \frac{-2}{1+r^2}$ for $\mu \in \{1,2,3\}$ (with $i = 1$ indexing $\hat{e}_5$)
and $0$ otherwise. -/
noncomputable def sphereExtrinsic (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) : ℝ :=
  if i = 1 ∧ alpha = mu ∧ alpha ≠ 0 then -2 / (1 + spatialRadiusSq x) else 0

theorem sphereExtrinsic_def (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) :
    sphereExtrinsic x alpha mu i =
      if i = 1 ∧ alpha = mu ∧ alpha ≠ 0 then -2 / (1 + spatialRadiusSq x) else 0 := by
  unfold sphereExtrinsic; rfl

/-- Tangent Levi-Civita spin connection $\omega_\alpha{}^{\mu\nu}$ for the $S^3 \times \mathbb{R}$
immersion: $\omega_\alpha{}^{\mu\nu} = \frac{2}{1+r^2}(\delta_{\alpha\mu} x_\nu -
\delta_{\alpha\nu} x_\mu)$ for $\alpha,\mu,\nu \in \{1,2,3\}$, and $0$ when any index is $0$. -/
noncomputable def sphereConnection (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if alpha = 0 ∨ mu = 0 ∨ nu = 0 then 0
  else
    ((if alpha = mu then 2 * x nu else 0) - (if alpha = nu then 2 * x mu else 0)) /
      (1 + spatialRadiusSq x)

theorem sphereConnection_def (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    sphereConnection x alpha mu nu =
      if alpha = 0 ∨ mu = 0 ∨ nu = 0 then 0
      else
        ((if alpha = mu then 2 * x nu else 0) - (if alpha = nu then 2 * x mu else 0)) /
          (1 + spatialRadiusSq x) := by
  unfold sphereConnection; rfl

theorem sphereConnection_antisymm (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    sphereConnection x alpha mu nu = -sphereConnection x alpha nu mu := by
  rw [sphereConnection_def, sphereConnection_def]
  by_cases h0 : alpha = 0 ∨ mu = 0 ∨ nu = 0
  · have h0' : alpha = 0 ∨ nu = 0 ∨ mu = 0 := by tauto
    simp [h0, h0']
  · have h0' : ¬(alpha = 0 ∨ nu = 0 ∨ mu = 0) := by tauto
    simp only [h0, h0', ↓reduceIte]
    ring

section CalculusHelpers

/-- Coordinate-wise partial derivative specification on $\mathbb{R}^{1,3}$. -/
def HasPartialDerivs (f : (Fin 4 → ℝ) → ℝ) (df : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  ∀ x, HasFDerivAt f (∑ mu : Fin 4, df x mu • ContinuousLinearMap.proj (R := ℝ) mu) x

theorem HasPartialDerivs.differentiableAt {f : (Fin 4 → ℝ) → ℝ}
    {df : (Fin 4 → ℝ) → Fin 4 → ℝ} (hf : HasPartialDerivs f df) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ f x := (hf x).differentiableAt

theorem HasPartialDerivs.fderiv_single {f : (Fin 4 → ℝ) → ℝ}
    {df : (Fin 4 → ℝ) → Fin 4 → ℝ} (hf : HasPartialDerivs f df) (x : Fin 4 → ℝ)
    (alpha : Fin 4) : fderiv ℝ f x (Pi.single alpha 1) = df x alpha := by
  rw [(hf x).fderiv]; simp [Pi.single_apply]

theorem HasPartialDerivs.congr {f f' : (Fin 4 → ℝ) → ℝ} {df df' : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (h : HasPartialDerivs f df) (hf : ∀ y, f' y = f y) (hdf : ∀ x alpha, df' x alpha = df x alpha) :
    HasPartialDerivs f' df' := by
  have h1 : f' = f := funext hf
  have h2 : df' = df := funext fun x ↦ funext (hdf x)
  rwa [h1, h2]

theorem hasPartialDerivs_const (c : ℝ) : HasPartialDerivs (fun _ ↦ c) (fun _ _ ↦ 0) :=
  fun x ↦ by simpa using hasFDerivAt_const c x

theorem hasPartialDerivs_coord (i : Fin 4) :
    HasPartialDerivs (fun x : Fin 4 → ℝ ↦ x i) (fun _ alpha ↦ if alpha = i then 1 else 0) := by
  intro x
  change HasFDerivAt (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)) _ x
  convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt using 1
  ext v; simp

theorem HasPartialDerivs.add {f g : (Fin 4 → ℝ) → ℝ} {df dg : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf : HasPartialDerivs f df) (hg : HasPartialDerivs g dg) :
    HasPartialDerivs (fun x ↦ f x + g x) (fun x alpha ↦ df x alpha + dg x alpha) := fun x ↦ by
  convert (hf x).add (hg x) using 1
  simp only [add_smul, Finset.sum_add_distrib]

theorem HasPartialDerivs.const_mul (c : ℝ) {f : (Fin 4 → ℝ) → ℝ}
    {df : (Fin 4 → ℝ) → Fin 4 → ℝ} (hf : HasPartialDerivs f df) :
    HasPartialDerivs (fun x ↦ c * f x) (fun x alpha ↦ c * df x alpha) := fun x ↦ by
  convert (hf x).const_mul c using 1
  simp only [mul_smul, Finset.smul_sum]

private lemma HasPartialDerivs.mul {f g : (Fin 4 → ℝ) → ℝ} {df dg : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf : HasPartialDerivs f df) (hg : HasPartialDerivs g dg) :
    HasPartialDerivs (fun x ↦ f x * g x)
      (fun x alpha ↦ df x alpha * g x + f x * dg x alpha) := by
  intro x
  convert (hf x).mul (hg x) using 1
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_; ring

private lemma HasPartialDerivs.inv_of_ne_zero {g : (Fin 4 → ℝ) → ℝ}
    {dg : (Fin 4 → ℝ) → Fin 4 → ℝ} (hg : HasPartialDerivs g dg) (hg0 : ∀ x, g x ≠ 0) :
    HasPartialDerivs (fun x ↦ (g x)⁻¹) (fun x alpha ↦ -dg x alpha / g x ^ 2) := by
  intro x
  convert (hasDerivAt_inv (hg0 x)).comp_hasFDerivAt x (hg x) using 1
  · rfl
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [smul_smul]; congr 1; ring

private lemma HasPartialDerivs.div_of_ne_zero {f g : (Fin 4 → ℝ) → ℝ}
    {df dg : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf : HasPartialDerivs f df) (hg : HasPartialDerivs g dg) (hg0 : ∀ x, g x ≠ 0) :
    HasPartialDerivs (fun x ↦ f x / g x)
      (fun x alpha ↦ (df x alpha * g x - f x * dg x alpha) / g x ^ 2) :=
  (hf.mul (hg.inv_of_ne_zero hg0)).congr
    (fun y ↦ div_eq_mul_inv (f y) (g y))
    (fun x alpha ↦ by field_simp [hg0 x]; ring)

private lemma hasPartialDerivs_one_add_r2 :
    HasPartialDerivs (fun y : Fin 4 → ℝ ↦ 1 + spatialRadiusSq y)
      (fun x alpha ↦ if alpha = 0 then 0 else 2 * x alpha) := by
  have hsq : ∀ k : Fin 4, HasPartialDerivs (fun y : Fin 4 → ℝ ↦ y k ^ 2)
      (fun x alpha ↦ if alpha = k then 2 * x k else 0) := fun k ↦
    ((hasPartialDerivs_coord k).mul (hasPartialDerivs_coord k)).congr
      (fun y ↦ sq (y k))
      (fun x alpha ↦ by by_cases h : alpha = k <;> simp [h]; ring)
  exact (((hasPartialDerivs_const 1).add (hsq 1)).add (hsq 2)).add (hsq 3) |>.congr
    (fun y ↦ by simp [spatialRadiusSq_def]; ring)
    (fun x alpha ↦ by fin_cases alpha <;> simp)

theorem hasPartialDerivs_inv_denom :
    HasPartialDerivs (fun y : Fin 4 → ℝ ↦ 1 / (1 + spatialRadiusSq y))
      (fun x alpha ↦ (if alpha = 0 then 0 else -2 * x alpha) / (1 + spatialRadiusSq x) ^ 2) :=
  ((hasPartialDerivs_const 1).div_of_ne_zero hasPartialDerivs_one_add_r2
    one_add_spatialRadiusSq_ne_zero).congr
    (fun _ ↦ rfl)
    (fun x alpha ↦ by by_cases h : alpha = 0 <;> simp [h])

theorem hasPartialDerivs_coord_div_denom (k : Fin 4) :
    HasPartialDerivs (fun y : Fin 4 → ℝ ↦ y k / (1 + spatialRadiusSq y))
      (fun x alpha ↦
        ((if alpha = k then 1 + spatialRadiusSq x else 0) -
          x k * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2) :=
  ((hasPartialDerivs_coord k).div_of_ne_zero hasPartialDerivs_one_add_r2
    one_add_spatialRadiusSq_ne_zero).congr
    (fun _ ↦ rfl)
    (fun x alpha ↦ by
      by_cases hk : alpha = k <;> by_cases h0 : alpha = 0 <;> simp [hk, h0])

theorem hasPartialDerivs_coord_mul_div_denom (j k : Fin 4) :
    HasPartialDerivs (fun y : Fin 4 → ℝ ↦ (y j * y k) / (1 + spatialRadiusSq y))
      (fun x alpha ↦
        (((if alpha = j then x k else 0) + (if alpha = k then x j else 0)) *
          (1 + spatialRadiusSq x) -
          (x j * x k) * (if alpha = 0 then 0 else 2 * x alpha)) /
          (1 + spatialRadiusSq x) ^ 2) :=
  (((hasPartialDerivs_coord j).mul (hasPartialDerivs_coord k)).div_of_ne_zero
    hasPartialDerivs_one_add_r2 one_add_spatialRadiusSq_ne_zero).congr
    (fun _ ↦ rfl)
    (fun x alpha ↦ by
      by_cases hj : alpha = j <;> by_cases hk : alpha = k <;> by_cases h0 : alpha = 0 <;>
        simp [hj, hk, h0])

private lemma hasPartialDerivs_inv_sqrt_denom :
    HasPartialDerivs (fun y ↦ 1 / Real.sqrt (1 + spatialRadiusSq y))
      (fun x alpha ↦ -(if alpha = 0 then 0 else x alpha) /
        ((1 + spatialRadiusSq x) * Real.sqrt (1 + spatialRadiusSq x))) := by
  have hden := hasPartialDerivs_one_add_r2
  have hsqrt : HasPartialDerivs (fun y ↦ Real.sqrt (1 + spatialRadiusSq y))
      (fun x alpha ↦ (if alpha = 0 then 0 else x alpha) / Real.sqrt (1 + spatialRadiusSq x)) := by
    intro x
    have hcomp :=
      (Real.hasDerivAt_sqrt (one_add_spatialRadiusSq_ne_zero x)).comp_hasFDerivAt x (hden x)
    convert hcomp using 1
    · rfl
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [smul_smul]; congr 1
      fin_cases mu <;> simp <;> ring
  have hdiv := (hasPartialDerivs_const 1).div_of_ne_zero hsqrt sqrt_one_add_spatialRadiusSq_ne_zero
  exact hdiv.congr (fun _ ↦ rfl) fun x alpha ↦ by
    have hsq := sq_sqrt_one_add_spatialRadiusSq x
    have hs_ne := sqrt_one_add_spatialRadiusSq_ne_zero x
    have hd_ne := one_add_spatialRadiusSq_ne_zero x
    fin_cases alpha <;> simp <;> field_simp [hs_ne, hd_ne] <;> rw [hsq]

private lemma hasPartialDerivs_coord_div_sqrt_denom (k : Fin 4) :
    HasPartialDerivs (fun y ↦ y k / Real.sqrt (1 + spatialRadiusSq y))
      (fun x alpha ↦
        ((if alpha = k then 1 else 0) * (1 + spatialRadiusSq x) -
          x k * (if alpha = 0 then 0 else x alpha)) /
          ((1 + spatialRadiusSq x) * Real.sqrt (1 + spatialRadiusSq x))) := by
  have hmul := (hasPartialDerivs_coord k).mul hasPartialDerivs_inv_sqrt_denom
  exact hmul.congr (fun y ↦ by rw [div_eq_mul_inv, one_div]) fun x alpha ↦ by
    have hs_ne := sqrt_one_add_spatialRadiusSq_ne_zero x
    have hd_ne := one_add_spatialRadiusSq_ne_zero x
    fin_cases alpha <;> fin_cases k <;> simp <;> field_simp [hs_ne, hd_ne] <;> ring

private lemma differentiableClAt_of_linCombBiv {f0 f1 f2 f3 : (Fin 4 → ℝ) → ℝ}
    {df0 df1 df2 df3 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf0 : HasPartialDerivs f0 df0) (hf1 : HasPartialDerivs f1 df1)
    (hf2 : HasPartialDerivs f2 df2) (hf3 : HasPartialDerivs f3 df3) (x : Fin 4 → ℝ) :
    DifferentiableClAt (fun y ↦ linCombBiv (f0 y) (f1 y) (f2 y) (f3 y)) x := by
  rw [differentiableClAt_iff]
  unfold linCombBiv
  have hcoords : (fun y ↦ multivectorCoords
      (algebraMap ℝ Cl19 (f0 y) + f1 y • biv15 + f2 y • biv25 + f3 y • biv35)) =
      fun y ↦ f0 y • multivectorCoords 1 + f1 y • multivectorCoords biv15 +
        f2 y • multivectorCoords biv25 + f3 y • multivectorCoords biv35 := by
    ext y s; simp [Algebra.algebraMap_eq_smul_one]
  rw [hcoords]
  refine (((differentiableAt_pi.mpr fun s ↦ (hf0.differentiableAt x).mul_const _).add
    (differentiableAt_pi.mpr fun s ↦ (hf1.differentiableAt x).mul_const _)).add
    (differentiableAt_pi.mpr fun s ↦ (hf2.differentiableAt x).mul_const _)).add
    (differentiableAt_pi.mpr fun s ↦ (hf3.differentiableAt x).mul_const _)

private lemma partialCl_of_linCombBiv {f0 f1 f2 f3 : (Fin 4 → ℝ) → ℝ}
    {df0 df1 df2 df3 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf0 : HasPartialDerivs f0 df0) (hf1 : HasPartialDerivs f1 df1)
    (hf2 : HasPartialDerivs f2 df2) (hf3 : HasPartialDerivs f3 df3)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    partialCl alpha (fun y ↦ linCombBiv (f0 y) (f1 y) (f2 y) (f3 y)) x =
      linCombBiv (df0 x alpha) (df1 x alpha) (df2 x alpha) (df3 x alpha) := by
  rw [partialCl_def]
  have hd : ∀ (f : (Fin 4 → ℝ) → ℝ) (df : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (hf : HasPartialDerivs f df) (E : Cl19),
      DifferentiableAt ℝ (fun y ↦ f y • multivectorCoords E) x := fun f df hf _ ↦
    differentiableAt_pi.mpr fun _ ↦ (hf.differentiableAt x).mul_const _
  have hterm : ∀ (f : (Fin 4 → ℝ) → ℝ) (df : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (hf : HasPartialDerivs f df) (E : Cl19),
      fderiv ℝ (fun y ↦ f y • multivectorCoords E) x (Pi.single alpha 1) =
        df x alpha • multivectorCoords E := fun f df hf E ↦ by
    rw [fderiv_smul_const (hf.differentiableAt x) (multivectorCoords E),
      ContinuousLinearMap.smulRight_apply, hf.fderiv_single x alpha]
  have hcoords : (fun y ↦ multivectorCoords (linCombBiv (f0 y) (f1 y) (f2 y) (f3 y))) =
      (((fun y ↦ f0 y • multivectorCoords 1) + (fun y ↦ f1 y • multivectorCoords biv15)) +
        (fun y ↦ f2 y • multivectorCoords biv25)) + (fun y ↦ f3 y • multivectorCoords biv35) := by
    ext y s; simp [linCombBiv, Algebra.algebraMap_eq_smul_one]
  rw [hcoords,
    fderiv_add (((hd f0 df0 hf0 1).add (hd f1 df1 hf1 biv15)).add (hd f2 df2 hf2 biv25))
      (hd f3 df3 hf3 biv35),
    fderiv_add ((hd f0 df0 hf0 1).add (hd f1 df1 hf1 biv15)) (hd f2 df2 hf2 biv25),
    fderiv_add (hd f0 df0 hf0 1) (hd f1 df1 hf1 biv15)]
  simp only [add_apply, hterm f0 df0 hf0 1, hterm f1 df1 hf1 biv15,
    hterm f2 df2 hf2 biv25, hterm f3 df3 hf3 biv35, map_add, map_smul,
    LinearEquiv.symm_apply_apply]
  simp [linCombBiv, Algebra.algebraMap_eq_smul_one]

end CalculusHelpers

/-- The spin field $\psi_{\mathrm{ex}}$ solves the Killing spin field PDE
$\partial_\alpha \psi_{\mathrm{ex}} = \Omega_\alpha \psi_{\mathrm{ex}}$ on all of
$\mathbb{R}^{1,3}$ for `sphereConnection`, `sphereExtrinsic`, and vanishing normal gauge field. -/
theorem sphereSpinField_solves_killingSpinEq :
    SatisfiesKillingSpinEq Set.univ sphereSpinField sphereConnection sphereExtrinsic 0 := by
  rw [satisfiesKillingSpinEq_iff]
  have hpsi_eq : sphereSpinField = fun y ↦
      linCombBiv (1 / Real.sqrt (1 + spatialRadiusSq y))
        (-(y 1 / Real.sqrt (1 + spatialRadiusSq y)))
        (-(y 2 / Real.sqrt (1 + spatialRadiusSq y)))
        (-(y 3 / Real.sqrt (1 + spatialRadiusSq y))) := by
    ext y; rw [sphereSpinField_def]; simp [linCombBiv, biv15, biv25, biv35, sub_eq_add_neg]
  have hf0 := hasPartialDerivs_inv_sqrt_denom
  have hf1 : HasPartialDerivs (fun y ↦ -(y 1 / Real.sqrt (1 + spatialRadiusSq y)))
      (fun x alpha ↦ -(((if alpha = 1 then 1 else 0) * (1 + spatialRadiusSq x) -
        x 1 * (if alpha = 0 then 0 else x alpha)) /
        ((1 + spatialRadiusSq x) * Real.sqrt (1 + spatialRadiusSq x)))) := by
    simpa only [neg_one_mul] using (hasPartialDerivs_coord_div_sqrt_denom 1).const_mul (-1)
  have hf2 : HasPartialDerivs (fun y ↦ -(y 2 / Real.sqrt (1 + spatialRadiusSq y)))
      (fun x alpha ↦ -(((if alpha = 2 then 1 else 0) * (1 + spatialRadiusSq x) -
        x 2 * (if alpha = 0 then 0 else x alpha)) /
        ((1 + spatialRadiusSq x) * Real.sqrt (1 + spatialRadiusSq x)))) := by
    simpa only [neg_one_mul] using (hasPartialDerivs_coord_div_sqrt_denom 2).const_mul (-1)
  have hf3 : HasPartialDerivs (fun y ↦ -(y 3 / Real.sqrt (1 + spatialRadiusSq y)))
      (fun x alpha ↦ -(((if alpha = 3 then 1 else 0) * (1 + spatialRadiusSq x) -
        x 3 * (if alpha = 0 then 0 else x alpha)) /
        ((1 + spatialRadiusSq x) * Real.sqrt (1 + spatialRadiusSq x)))) := by
    simpa only [neg_one_mul] using (hasPartialDerivs_coord_div_sqrt_denom 3).const_mul (-1)
  refine ⟨fun x _ ↦ ?_, fun x _ alpha ↦ ?_⟩
  · rw [hpsi_eq]; exact differentiableClAt_of_linCombBiv hf0 hf1 hf2 hf3 x
  · rw [hpsi_eq, partialCl_of_linCombBiv hf0 hf1 hf2 hf3 x alpha]
    have hb12 : eHat (tangentIdx 1) * eHat (tangentIdx 2) = -(biv15 * biv25) := by
      simp only [biv15, biv25, mul_assoc]
      rw [← mul_assoc (eHat (normalIdx 1)), eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 2)]
      simp [mul_assoc, eHat_mul_self]
    have hb13 : eHat (tangentIdx 1) * eHat (tangentIdx 3) = -(biv15 * biv35) := by
      simp only [biv15, biv35, mul_assoc]
      rw [← mul_assoc (eHat (normalIdx 1)), eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 3)]
      simp [mul_assoc, eHat_mul_self]
    have hb23 : eHat (tangentIdx 2) * eHat (tangentIdx 3) = -(biv25 * biv35) := by
      simp only [biv25, biv35, mul_assoc]
      rw [← mul_assoc (eHat (normalIdx 1)), eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 3)]
      simp [mul_assoc, eHat_mul_self]
    have hb21 : eHat (tangentIdx 2) * eHat (tangentIdx 1) = biv15 * biv25 := by
      rw [eHat_mul_eHat_of_ne (tangentIdx_injective.ne (by decide)), hb12, neg_neg]
    have hb31 : eHat (tangentIdx 3) * eHat (tangentIdx 1) = biv15 * biv35 := by
      rw [eHat_mul_eHat_of_ne (tangentIdx_injective.ne (by decide)), hb13, neg_neg]
    have hb32 : eHat (tangentIdx 3) * eHat (tangentIdx 2) = biv25 * biv35 := by
      rw [eHat_mul_eHat_of_ne (tangentIdx_injective.ne (by decide)), hb23, neg_neg]
    let d := 1 + spatialRadiusSq x
    let s := Real.sqrt d
    have hd_ne : d ≠ 0 := one_add_spatialRadiusSq_ne_zero x
    have hs_ne : s ≠ 0 := sqrt_one_add_spatialRadiusSq_ne_zero x
    have hsq : s ^ 2 = d := sq_sqrt_one_add_spatialRadiusSq x
    fin_cases alpha <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl]
      simp [killingBivector_def, sphereConnection_def, sphereExtrinsic_def, linCombBiv]
    · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl]
      have hK1 : killingBivector sphereConnection sphereExtrinsic 0 x 1 =
          biv2Span (-1 / d) 0 0 (-(x 2 / d)) (-(x 3 / d)) 0 := by
        rw [killingBivector_def]
        simp only [Fin.sum_univ_four, Fin.sum_univ_six, sphereConnection_def, sphereExtrinsic_def,
          Pi.zero_apply, hb12, hb13, hb21, hb31, biv2Span, d]
        norm_num [biv15]; module
      rw [hK1, biv2Span_mul_linCombBiv]
      have ha : (-1 / d * -(x 2 / s) - 0 * -(x 1 / s) + -(x 2 / d) * (1 / s)) = 0 := by ring
      have hb : (-1 / d * -(x 3 / s) - 0 * -(x 1 / s) + -(x 3 / d) * (1 / s)) = 0 := by ring
      have hc : (0 * -(x 3 / s) - 0 * -(x 2 / s) + 0 * (1 / s)) = 0 := by ring
      have hd : (-(x 2 / d) * -(x 3 / s) - -(x 3 / d) * -(x 2 / s) + 0 * -(x 1 / s)) = 0 := by ring
      rw [ha, hb, hc, hd]; simp only [zero_smul, add_zero, d]
      congr 1
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]; ring
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
    · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
      have hK2 : killingBivector sphereConnection sphereExtrinsic 0 x 2 =
          biv2Span 0 (-1 / d) 0 (x 1 / d) 0 (-(x 3 / d)) := by
        rw [killingBivector_def]
        simp only [Fin.sum_univ_four, Fin.sum_univ_six, sphereConnection_def, sphereExtrinsic_def,
          Pi.zero_apply, hb12, hb21, hb23, hb32, biv2Span, d]
        norm_num [biv25]; module
      rw [hK2, biv2Span_mul_linCombBiv]
      have ha : (0 * -(x 2 / s) - -1 / d * -(x 1 / s) + x 1 / d * (1 / s)) = 0 := by ring
      have hb : (0 * -(x 3 / s) - 0 * -(x 1 / s) + 0 * (1 / s)) = 0 := by ring
      have hc : (-1 / d * -(x 3 / s) - 0 * -(x 2 / s) + -(x 3 / d) * (1 / s)) = 0 := by ring
      have hd : (x 1 / d * -(x 3 / s) - 0 * -(x 2 / s) + -(x 3 / d) * -(x 1 / s)) = 0 := by ring
      rw [ha, hb, hc, hd]; simp only [zero_smul, add_zero, d]
      congr 1
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]; ring
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
    · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
      have hK3 : killingBivector sphereConnection sphereExtrinsic 0 x 3 =
          biv2Span 0 0 (-1 / d) 0 (x 1 / d) (x 2 / d) := by
        rw [killingBivector_def]
        simp only [Fin.sum_univ_four, Fin.sum_univ_six, sphereConnection_def, sphereExtrinsic_def,
          Pi.zero_apply, hb13, hb31, hb23, hb32, biv2Span, d]
        norm_num [biv35]; module
      rw [hK3, biv2Span_mul_linCombBiv]
      have ha : (0 * -(x 2 / s) - 0 * -(x 1 / s) + 0 * (1 / s)) = 0 := by ring
      have hb : (0 * -(x 3 / s) - -1 / d * -(x 1 / s) + x 1 / d * (1 / s)) = 0 := by ring
      have hc : (0 * -(x 3 / s) - -1 / d * -(x 2 / s) + x 2 / d * (1 / s)) = 0 := by ring
      have hd : (0 * -(x 3 / s) - x 1 / d * -(x 2 / s) + x 2 / d * -(x 1 / s)) = 0 := by ring
      rw [ha, hb, hc, hd]; simp only [zero_smul, add_zero, d]
      congr 1
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]
      · simp [spatialRadiusSq_def]; field_simp [hd_ne, hs_ne]; ring

section CurvatureHelpers

private noncomputable def dCoordDenomNum (x : Fin 4 → ℝ) (alpha k : Fin 4) : ℝ :=
  (if alpha = k then 1 + spatialRadiusSq x else 0) - x k * (if alpha = 0 then 0 else 2 * x alpha)

private lemma fderiv_coord_div_denom_mul_sq (x : Fin 4 → ℝ) (alpha k : Fin 4) :
    fderiv ℝ (fun y ↦ y k / (1 + spatialRadiusSq y)) x (Pi.single alpha 1) *
      (1 + spatialRadiusSq x) ^ 2 = dCoordDenomNum x alpha k := by
  rw [(hasPartialDerivs_coord_div_denom k).fderiv_single x alpha]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (one_add_spatialRadiusSq_ne_zero x))

private noncomputable def connDerivNum (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) : ℝ :=
  if beta = 0 ∨ mu = 0 ∨ nu = 0 then 0
  else
    (if beta = mu then 2 else 0) * dCoordDenomNum x alpha nu -
    (if beta = nu then 2 else 0) * dCoordDenomNum x alpha mu

private lemma fderiv_sphereConnection_mul_sq (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    fderiv ℝ (fun y ↦ sphereConnection y beta mu nu) x (Pi.single alpha 1) *
      (1 + spatialRadiusSq x) ^ 2 = connDerivNum x alpha beta mu nu := by
  by_cases h0 : beta = 0 ∨ mu = 0 ∨ nu = 0
  · have hfn : (fun y ↦ sphereConnection y beta mu nu) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [sphereConnection_def, h0]
    rw [hfn, fderiv_const_apply]; simp [connDerivNum, h0]
  · let c1 : ℝ := if beta = mu then 2 else 0
    let c2 : ℝ := if beta = nu then 2 else 0
    have hfn : (fun y ↦ sphereConnection y beta mu nu) = fun y ↦
        c1 * (y nu / (1 + spatialRadiusSq y)) + (-c2) * (y mu / (1 + spatialRadiusSq y)) :=
      funext fun y ↦ by
        simp only [sphereConnection_def, h0, ↓reduceIte, c1, c2]
        split_ifs <;> ring
    have hd := ((hasPartialDerivs_coord_div_denom nu).const_mul c1).add
      ((hasPartialDerivs_coord_div_denom mu).const_mul (-c2))
    rw [hfn, hd.fderiv_single x alpha]
    simp only [connDerivNum, h0, ↓reduceIte, dCoordDenomNum, c1, c2, add_mul, mul_div_assoc',
      div_mul_cancel₀ _ (pow_ne_zero 2 (one_add_spatialRadiusSq_ne_zero x))]
    ring

private lemma sphereConnection_mul_sq (x : Fin 4 → ℝ) (a1 m1 n1 a2 m2 n2 : Fin 4) :
    sphereConnection x a1 m1 n1 * sphereConnection x a2 m2 n2 * (1 + spatialRadiusSq x) ^ 2 =
      (if a1 = 0 ∨ m1 = 0 ∨ n1 = 0 then 0
       else (if a1 = m1 then 2 * x n1 else 0) - (if a1 = n1 then 2 * x m1 else 0)) *
      (if a2 = 0 ∨ m2 = 0 ∨ n2 = 0 then 0
       else (if a2 = m2 then 2 * x n2 else 0) - (if a2 = n2 then 2 * x m2 else 0)) := by
  simp only [sphereConnection_def, ite_mul, mul_ite, zero_mul, mul_zero, div_mul_div_comm, ← sq]
  split_ifs <;> simp [div_mul_cancel₀ _ (pow_ne_zero 2 (one_add_spatialRadiusSq_ne_zero x))]

private lemma intrinsicCurvature_sphere_mul_sq (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    intrinsicCurvature sphereConnection x alpha beta mu nu * (1 + spatialRadiusSq x) ^ 2 =
      connDerivNum x alpha beta mu nu - connDerivNum x beta alpha mu nu -
      ∑ sigma : Fin 4, eta (tangentIdx sigma) *
        (sphereConnection x alpha mu sigma * sphereConnection x beta sigma nu *
          (1 + spatialRadiusSq x) ^ 2 -
         sphereConnection x beta mu sigma * sphereConnection x alpha sigma nu *
          (1 + spatialRadiusSq x) ^ 2) := by
  rw [intrinsicCurvature_def]
  simp only [sub_mul, fderiv_sphereConnection_mul_sq, Finset.sum_mul, mul_assoc]

end CurvatureHelpers

/-- Closed-form intrinsic curvature tensor $R_{\alpha\beta}{}^{\mu\nu}$ for the
$S^3 \times \mathbb{R}$ connection. -/
theorem sphere_intrinsicCurvature_eq (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    intrinsicCurvature sphereConnection x alpha beta mu nu =
      if alpha ≠ 0 ∧ beta ≠ 0 ∧ alpha ≠ beta then
        if alpha = mu ∧ beta = nu then -4 / (1 + spatialRadiusSq x) ^ 2
        else if alpha = nu ∧ beta = mu then 4 / (1 + spatialRadiusSq x) ^ 2
        else 0
      else 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [← mul_left_inj' (pow_ne_zero 2 hd_ne), intrinsicCurvature_sphere_mul_sq]
  by_cases ha0 : alpha = 0
  · subst ha0
    simp only [connDerivNum, dCoordDenomNum, sphereConnection_mul_sq, Fin.isValue, ne_eq,
      not_true_eq_false, false_and, ↓reduceIte, zero_mul, true_or, sub_self, mul_zero,
      Finset.sum_const_zero, sub_zero]
    split_ifs <;> simp_all
  by_cases hb0 : beta = 0
  · subst hb0
    simp only [connDerivNum, dCoordDenomNum, sphereConnection_mul_sq, Fin.isValue, ne_eq,
      not_true_eq_false, false_and, and_false, ↓reduceIte, zero_mul, true_or, sub_self,
      mul_zero, Finset.sum_const_zero, sub_zero]
    split_ifs <;> simp_all
  by_cases hab : alpha = beta
  · subst hab
    simp
  by_cases hmn : mu = 0 ∨ nu = 0
  · rcases hmn with rfl | rfl <;>
      simp [ha0, hb0, connDerivNum, sphereConnection_mul_sq]
  push Not at hmn
  rcases hmn with ⟨hm0, hn0⟩
  simp only [Fin.sum_univ_four, sphereConnection_mul_sq, eta_t1, eta_t2, eta_t3]
  fin_cases alpha <;> try exact absurd rfl ha0
  all_goals fin_cases beta <;> try exact absurd rfl hb0
  all_goals try exact absurd rfl hab
  all_goals fin_cases mu <;> try exact absurd rfl hm0
  all_goals fin_cases nu <;> try exact absurd rfl hn0
  all_goals simp [connDerivNum, dCoordDenomNum, spatialRadiusSq_def]
  all_goals field_simp [hd_ne]
  all_goals ring

theorem sphere_intrinsicCurvature_12 (x : Fin 4 → ℝ) :
    intrinsicCurvature sphereConnection x 1 2 1 2 = -4 / (1 + spatialRadiusSq x) ^ 2 := by
  simp [sphere_intrinsicCurvature_eq]

theorem sphere_intrinsicCurvature_13 (x : Fin 4 → ℝ) :
    intrinsicCurvature sphereConnection x 1 3 1 3 = -4 / (1 + spatialRadiusSq x) ^ 2 := by
  simp [sphere_intrinsicCurvature_eq]

theorem sphere_intrinsicCurvature_23 (x : Fin 4 → ℝ) :
    intrinsicCurvature sphereConnection x 2 3 2 3 = -4 / (1 + spatialRadiusSq x) ^ 2 := by
  simp [sphere_intrinsicCurvature_eq]

theorem sphere_intrinsicCurvature_other (x : Fin 4 → ℝ) {alpha beta mu nu : Fin 4}
    (hab : alpha < beta) (hmn : mu < nu)
    (h12 : ¬(alpha = 1 ∧ beta = 2 ∧ mu = 1 ∧ nu = 2))
    (h13 : ¬(alpha = 1 ∧ beta = 3 ∧ mu = 1 ∧ nu = 3))
    (h23 : ¬(alpha = 2 ∧ beta = 3 ∧ mu = 2 ∧ nu = 3)) :
    intrinsicCurvature sphereConnection x alpha beta mu nu = 0 := by
  rw [sphere_intrinsicCurvature_eq]
  fin_cases alpha <;> fin_cases beta <;> fin_cases mu <;> fin_cases nu <;> simp_all

private lemma gauss_extrinsic_term_mul_sq (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    (∑ i : Fin 6,
      (sphereExtrinsic x alpha mu i * sphereExtrinsic x beta nu i -
       sphereExtrinsic x beta mu i * sphereExtrinsic x alpha nu i)) *
      (1 + spatialRadiusSq x) ^ 2 =
    (if alpha = mu ∧ alpha ≠ 0 ∧ beta = nu ∧ beta ≠ 0 then 4 else 0) -
    (if alpha = nu ∧ alpha ≠ 0 ∧ beta = mu ∧ beta ≠ 0 then 4 else 0) := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [Finset.sum_eq_single (1 : Fin 6)]
  · simp only [sphereExtrinsic_def, true_and, sub_mul, ite_mul, mul_ite,
      zero_mul, mul_zero, ← sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    fin_cases alpha <;> fin_cases beta <;> fin_cases mu <;> fin_cases nu <;> simp <;> norm_num
  · intro i _ hi; simp [sphereExtrinsic_def, hi]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Vanishing of the Gauss equation residual for the $S^3 \times \mathbb{R}$ data. -/
theorem sphere_gaussResidual_eq_zero (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    gaussResidual sphereConnection sphereExtrinsic x alpha beta mu nu = 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [← mul_left_inj' (pow_ne_zero 2 hd_ne), zero_mul, gaussResidual_def, add_mul,
    sphere_intrinsicCurvature_eq, gauss_extrinsic_term_mul_sq]
  simp only [ite_mul, zero_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
  fin_cases alpha <;> fin_cases beta <;> fin_cases mu <;> fin_cases nu <;> simp

private lemma sphereExtrinsic_fderiv_mul_sq (x : Fin 4 → ℝ) (a b m : Fin 4) (i : Fin 6) :
    fderiv ℝ (fun y ↦ sphereExtrinsic y b m i) x (Pi.single a 1) *
      (1 + spatialRadiusSq x) ^ 2 =
      (if i = 1 ∧ b = m ∧ b ≠ 0 then -2 else 0) * (if a = 0 then 0 else -2 * x a) := by
  let c : ℝ := if i = 1 ∧ b = m ∧ b ≠ 0 then -2 else 0
  have hfn : (fun y ↦ sphereExtrinsic y b m i) = fun y ↦ c * (1 / (1 + spatialRadiusSq y)) :=
    funext fun y ↦ by simp only [sphereExtrinsic_def, c]; split_ifs <;> ring
  rw [hfn, (hasPartialDerivs_inv_denom.const_mul c).fderiv_single x a]
  simp only [c, mul_div_assoc',
    div_mul_cancel₀ _ (pow_ne_zero 2 (one_add_spatialRadiusSq_ne_zero x))]

private lemma codazzi_term_mul_sq (x : Fin 4 → ℝ) (a b m : Fin 4) :
    (∑ sigma : Fin 4, eta (tangentIdx sigma) *
      (sphereConnection x a m sigma * sphereExtrinsic x b sigma 1 -
       sphereConnection x b m sigma * sphereExtrinsic x a sigma 1)) *
      (1 + spatialRadiusSq x) ^ 2 =
    ((if a = 0 ∨ m = 0 ∨ b = 0 then 0 else
      (if a = m then 2 * x b else 0) - (if a = b then 2 * x m else 0)) * (-2 : ℝ)) -
    ((if b = 0 ∨ m = 0 ∨ a = 0 then 0 else
      (if b = m then 2 * x a else 0) - (if b = a then 2 * x m else 0)) * (-2 : ℝ)) := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  have hsingle : ∀ u v : Fin 4,
      (∑ sigma : Fin 4, eta (tangentIdx sigma) *
        (sphereConnection x u m sigma * sphereExtrinsic x v sigma 1)) *
        (1 + spatialRadiusSq x) ^ 2 =
      (if u = 0 ∨ m = 0 ∨ v = 0 then 0 else
        (if u = m then 2 * x v else 0) - (if u = v then 2 * x m else 0)) * (-2 : ℝ) := by
    intro u v
    by_cases hv0 : v = 0
    · subst hv0; simp [sphereExtrinsic_def]
    · rw [Finset.sum_eq_single v]
      · have hev : eta (tangentIdx v) = 1 := by
          fin_cases v <;> simp_all [eta_t1, eta_t2, eta_t3]
        simp only [hev, one_mul, sphereConnection_def, sphereExtrinsic_def, true_and, hv0,
          mul_ite, mul_zero]
        by_cases hu : u = 0 ∨ m = 0
        · simp [hu]
        · simp [hu, hv0]
          field_simp [hd_ne]
      · intro s _ hsv; simp [sphereExtrinsic_def, Ne.symm hsv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
  rw [hsingle a b, hsingle b a]

/-- Vanishing of the Codazzi equation residual for the $S^3 \times \mathbb{R}$ data. -/
theorem sphere_codazziResidual_eq_zero (x : Fin 4 → ℝ) (alpha beta mu : Fin 4) (j : Fin 6) :
    codazziResidual sphereConnection sphereExtrinsic 0 x alpha beta mu j = 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [← mul_left_inj' (pow_ne_zero 2 hd_ne), zero_mul, codazziResidual_def]
  simp only [Pi.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero, sub_mul,
    sphereExtrinsic_fderiv_mul_sq]
  by_cases hj : j = 1
  · subst hj
    rw [codazzi_term_mul_sq]
    fin_cases alpha <;> fin_cases beta <;> fin_cases mu <;> simp <;> ring
  · simp [hj, sphereExtrinsic_def]

/-- Vanishing of the Ricci equation residual for the $S^3 \times \mathbb{R}$ data. -/
theorem sphere_ricciResidual_eq_zero (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) :
    ricciResidual sphereExtrinsic 0 x alpha beta i j = 0 := by
  rw [ricciResidual_def, normalCurvature_def]
  simp only [Fin.sum_univ_four, Pi.zero_apply, sub_zero, mul_zero,
    Finset.sum_const_zero, sphereExtrinsic_def]
  fin_cases alpha <;> fin_cases beta <;> fin_cases i <;> fin_cases j <;> simp

end

end Papers.arxiv_2406_12855
