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

public import Papers.arxiv_2406_12855.SphereCurvature
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Deformed Moving Frame and Isometric Immersion for $S^3 \times \mathbb{R}$

This module completes the explicit $S^3 \times \mathbb{R} \subset \mathbb{R}^{1,9}$ example from
Subsubsection 3.1.1 of `arXiv:2406.12855v1` (re-exporting the spin field, connection, extrinsic
curvature, Killing spin field PDE, and Gauss–Codazzi–Ricci curvature verifications from
`Papers.arxiv_2406_12855.SphereCurvature`), verifying:

- the deformed orthonormal moving frame
  $\mathbf{e}_I = \tilde{\psi}_{\mathrm{ex}}\hat{e}_I\psi_{\mathrm{ex}}$ and the sign
  discrepancy in the printed $\hat{e}_2$-component of $\mathbf{e}_3$ (line 531);
- the isometric immersion $\mathbf{q}(x)$ and coframe vielbein $\vartheta_\alpha{}^\mu$;
- Cartan's moving frame differential equations (`isMovingFrame_sphereImmersion`) and the induced
  metric $g_{\mu\nu} = \mathrm{diag}(-1, (1+r^2)^{-2}, (1+r^2)^{-2}, (1+r^2)^{-2})$.

## Main declarations

- `sphereFrameVec`: deformed moving frame $\mathbf{e}_I(x) \in \mathbb{R}^{1,9}$.
- `reverse_sphereSpinField_mul_eHat_mul_sphereSpinField`, `deformedFrame_sphereSpinField`:
  Clifford conjugation identity $\tilde{\psi}_{\mathrm{ex}}\hat{e}_I\psi_{\mathrm{ex}} =
  \iota(\mathbf{e}_I(x))$.
- `sphereFrameVec_e3_sign_erratum`: counterexample to the printed `+` sign in $\mathbf{e}_3$.
- `isSpinField_sphereSpinField`: verification that $\psi_{\mathrm{ex}}$ is a valid spin field.
- `sphereImmersion`, `sphereVielbein`, `isMovingFrame_sphereImmersion`: isometric immersion map,
  vielbein, and Cartan moving frame equations.
- `sphereInducedMetric`, `sphereInducedMetric_eq`: induced metric on $\mathbb{R}^{1,3}$.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Subsubsection 3.1.1 ("Example"), lines 524–538, `arXiv:2406.12855v1`.

## Formalization notes

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Subsubsection 3.1.1, line 531 (`arXiv:2406.12855v1`): the displayed $\hat{e}_2$-component of
  $\mathbf{e}_3 = \tilde{\psi}\hat{e}_3\psi$ has a sign typo (`+ \frac{2x_2 x_3}{1+r^2}` instead
  of `- \frac{2x_2 x_3}{1+r^2}`). With the printed `+` sign, $\mathbf{e}_2 \cdot \mathbf{e}_3 =
  4/9 \neq 0$ at $x = (0, 0, 1, 1)$ (see `sphereFrameVec_e3_sign_erratum`). `sphereFrameVec` uses
  the true Clifford conjugation coefficient `-(2 * x 2 * x 3) / (1 + spatialRadiusSq x)`.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

private lemma eta_t1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
private lemma eta_t2 : eta (tangentIdx 2) = 1 := eta_tangentIdx_succ 1
private lemma eta_t3 : eta (tangentIdx 3) = 1 := eta_tangentIdx_succ 2

/-! ### 1. Deformed moving frame, isometric immersion, and induced metric -/

/-- Explicit ambient frame vectors $\mathbf{e}_I(x) \in \mathbb{R}^{1,9}$ obtained by rotating
$\hat{e}_I$ via $\tilde{\psi}_{\mathrm{ex}}(x) \hat{e}_I \psi_{\mathrm{ex}}(x)$. -/
noncomputable def sphereFrameVec (x : Fin 4 → ℝ) (I : Fin 10) : Fin 10 → ℝ :=
  let d := 1 + spatialRadiusSq x
  match I with
  | 0 => Pi.single 0 1
  | 1 => fun K ↦ match K with
      | 1 => (1 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / d
      | 2 => -(2 * x 1 * x 2) / d | 3 => -(2 * x 1 * x 3) / d | 5 => -(2 * x 1) / d | _ => 0
  | 2 => fun K ↦ match K with
      | 1 => -(2 * x 1 * x 2) / d
      | 2 => (1 + x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2) / d
      | 3 => -(2 * x 2 * x 3) / d | 5 => -(2 * x 2) / d | _ => 0
  | 3 => fun K ↦ match K with
      | 1 => -(2 * x 1 * x 3) / d | 2 => -(2 * x 2 * x 3) / d
      | 3 => (1 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / d | 5 => -(2 * x 3) / d | _ => 0
  | 5 => fun K ↦ match K with
      | 1 => (2 * x 1) / d | 2 => (2 * x 2) / d | 3 => (2 * x 3) / d
      | 5 => 2 / d - 1 | _ => 0
  | _ => Pi.single I 1

theorem sphereFrameVec_def (x : Fin 4 → ℝ) (I : Fin 10) :
    sphereFrameVec x I =
      let d := 1 + spatialRadiusSq x
      match I with
      | 0 => Pi.single 0 1
      | 1 => fun K ↦ match K with
          | 1 => (1 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / d
          | 2 => -(2 * x 1 * x 2) / d | 3 => -(2 * x 1 * x 3) / d | 5 => -(2 * x 1) / d | _ => 0
      | 2 => fun K ↦ match K with
          | 1 => -(2 * x 1 * x 2) / d
          | 2 => (1 + x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2) / d
          | 3 => -(2 * x 2 * x 3) / d | 5 => -(2 * x 2) / d | _ => 0
      | 3 => fun K ↦ match K with
          | 1 => -(2 * x 1 * x 3) / d | 2 => -(2 * x 2 * x 3) / d
          | 3 => (1 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / d | 5 => -(2 * x 3) / d | _ => 0
      | 5 => fun K ↦ match K with
          | 1 => (2 * x 1) / d | 2 => (2 * x 2) / d | 3 => (2 * x 3) / d
          | 5 => 2 / d - 1 | _ => 0
      | _ => Pi.single I 1 := by
  unfold sphereFrameVec; rfl

section FrameAlgebra

private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ I : Fin 10, f I =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma iota_vec_eq_sum (v : Fin 10 → ℝ) :
    ι minkowskiForm v = ∑ K : Fin 10, v K • eHat K := by
  have hv : v = ∑ K : Fin 10, v K • Pi.single K (1 : ℝ) := by
    ext J; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, eHat_def]

private lemma eHat_comm_biv_of_other (x : Fin 4 → ℝ) {I : Fin 10}
    (hI1 : I ≠ 1) (hI2 : I ≠ 2) (hI3 : I ≠ 3) (hI5 : I ≠ 5) :
    eHat I * sphereSpinField x = sphereSpinField x * eHat I := by
  have h1 : tangentIdx 1 = 1 := Fin.ext (tangentIdx_val 1)
  have h2 : tangentIdx 2 = 2 := Fin.ext (tangentIdx_val 2)
  have h3 : tangentIdx 3 = 3 := Fin.ext (tangentIdx_val 3)
  have hcomm : ∀ a : Fin 4, a ≠ 0 →
      eHat I * (eHat (tangentIdx a) * eHat (normalIdx 1)) =
        (eHat (tangentIdx a) * eHat (normalIdx 1)) * eHat I := by
    intro a ha0
    have hIa : I ≠ tangentIdx a := by
      fin_cases a <;> dsimp only
      · exact absurd rfl ha0
      · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h1]; exact hI1
      · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2]; exact hI2
      · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h3]; exact hI3
    have hI5' : I ≠ normalIdx 1 := by
      rw [show normalIdx 1 = 5 from Fin.ext (normalIdx_val 1)]; exact hI5
    calc
      eHat I * (eHat (tangentIdx a) * eHat (normalIdx 1))
        = (eHat I * eHat (tangentIdx a)) * eHat (normalIdx 1) := by simp only [mul_assoc]
      _ = (-(eHat (tangentIdx a) * eHat I)) * eHat (normalIdx 1) := by
          rw [eHat_mul_eHat_of_ne hIa]
      _ = -(eHat (tangentIdx a) * (eHat I * eHat (normalIdx 1))) := by
          simp only [neg_mul, mul_assoc]
      _ = -(eHat (tangentIdx a) * (-(eHat (normalIdx 1) * eHat I))) := by
          rw [eHat_mul_eHat_of_ne hI5']
      _ = (eHat (tangentIdx a) * eHat (normalIdx 1)) * eHat I := by
          simp only [mul_neg, neg_neg, mul_assoc]
  rw [sphereSpinField_def]
  simp only [mul_sub, sub_mul, Algebra.commutes, smul_mul_assoc, mul_smul_comm]
  rw [hcomm 1 (by decide), hcomm 2 (by decide), hcomm 3 (by decide)]

private lemma eHat5_mul_sphereSpinField (x : Fin 4 → ℝ) :
    eHat (normalIdx 1) * sphereSpinField x =
      reverse (sphereSpinField x) * eHat (normalIdx 1) := by
  have h5 : ∀ a : Fin 4,
      eHat (normalIdx 1) * (eHat (tangentIdx a) * eHat (normalIdx 1)) =
        -((eHat (tangentIdx a) * eHat (normalIdx 1)) * eHat (normalIdx 1)) := by
    intro a
    rw [← mul_assoc, eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 a), neg_mul]
  rw [reverse_sphereSpinField, sphereSpinField_def]
  simp only [mul_sub, add_mul, Algebra.commutes, smul_mul_assoc, mul_smul_comm,
    h5 1, h5 2, h5 3, smul_neg, sub_neg_eq_add]

private lemma biv_mul_eHat5 (a : Fin 4) :
    (eHat (tangentIdx a) * eHat (normalIdx 1)) * eHat (normalIdx 1) = eHat (tangentIdx a) := by
  rw [mul_assoc, eHat_mul_self, eta_normalIdx, map_one, mul_one]

private lemma linCombBiv_mul_biv2Span (b0 b1 b2 b3 d1 d2 d3 d12 d13 d23 : ℝ) :
    linCombBiv b0 b1 b2 b3 * biv2Span d1 d2 d3 d12 d13 d23 =
      linCombBiv
        (-b1 * d1 - b2 * d2 - b3 * d3)
        (b0 * d1 + b2 * d12 + b3 * d13)
        (b0 * d2 - b1 * d12 + b3 * d23)
        (b0 * d3 - b1 * d13 - b2 * d23) +
      (b0 * d12 + b1 * d2 - b2 * d1) • (biv15 * biv25) +
      (b0 * d13 + b1 * d3 - b3 * d1) • (biv15 * biv35) +
      (b0 * d23 + b2 * d3 - b3 * d2) • (biv25 * biv35) +
      (b1 * d23 - b2 * d13 + b3 * d12) • (biv15 * biv25 * biv35) := by
  have h123 : biv15 * (biv25 * biv35) = biv15 * biv25 * biv35 := (mul_assoc _ _ _).symm
  have h213 : biv25 * (biv15 * biv35) = -(biv15 * biv25 * biv35) := by
    rw [← mul_assoc, biv25_mul_biv15, neg_mul]
  have h312 : biv35 * (biv15 * biv25) = biv15 * biv25 * biv35 := by
    rw [← mul_assoc, biv35_mul_biv15, neg_mul, mul_assoc, biv35_mul_biv25, mul_neg, neg_neg,
      ← mul_assoc]
  have haba : ∀ {a b : Cl19}, a * a = -1 → a * (a * b) = -b := fun ha ↦ by
    rw [← mul_assoc, ha, neg_one_mul]
  have haba2 : ∀ {a b : Cl19}, b * b = -1 → b * a = -(a * b) → b * (a * b) = a := fun hb hba ↦ by
    rw [← mul_assoc, hba, neg_mul, mul_assoc, hb, mul_neg_one, neg_neg]
  have h112 := haba biv15_sq (b := biv25)
  have h113 := haba biv15_sq (b := biv35)
  have h212 := haba2 biv25_sq biv25_mul_biv15
  have h223 := haba biv25_sq (b := biv35)
  have h313 := haba2 biv35_sq biv35_mul_biv15
  have h323 := haba2 biv35_sq biv35_mul_biv25
  simp only [linCombBiv_def, biv2Span_def]
  simp only [add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
    one_mul, biv15_sq, biv25_sq, biv35_sq, biv25_mul_biv15, biv35_mul_biv15,
    biv35_mul_biv25]
  rw [h123, h213, h312, h112, h113, h212, h223, h313, h323]
  module

private lemma conj_biv_eHat5 (x : Fin 4 → ℝ) (e1 e2 e3 : ℝ) :
    (reverse (sphereSpinField x) * biv2Span e1 e2 e3 0 0 0 * reverse (sphereSpinField x)) *
      eHat (normalIdx 1) =
    let s := Real.sqrt (1 + spatialRadiusSq x)
    let c0 := 1 / s; let c1 := x 1 / s; let c2 := x 2 / s; let c3 := x 3 / s
    let d1 := -e1 * c1 - e2 * c2 - e3 * c3
    let d2 := e1 * c0; let d3 := e2 * c0; let d4 := e3 * c0
    let d12 := e1 * c2 - e2 * c1; let d13 := e1 * c3 - e3 * c1; let d23 := e2 * c3 - e3 * c2
    (c0 * d1 - c1 * d2 - c2 * d3 - c3 * d4) • eHat (normalIdx 1) +
    (c0 * d2 + c1 * d1 + c2 * d12 + c3 * d13) • eHat (tangentIdx 1) +
    (c0 * d3 + c2 * d1 - c1 * d12 + c3 * d23) • eHat (tangentIdx 2) +
    (c0 * d4 + c3 * d1 - c1 * d13 - c2 * d23) • eHat (tangentIdx 3) +
    (c0 * d12 + c1 * d3 - c2 * d2) • ((biv15 * biv25) * eHat (normalIdx 1)) +
    (c0 * d13 + c1 * d4 - c3 * d2) • ((biv15 * biv35) * eHat (normalIdx 1)) +
    (c0 * d23 + c2 * d4 - c3 * d3) • ((biv25 * biv35) * eHat (normalIdx 1)) +
    (c1 * d23 - c2 * d13 + c3 * d12) • ((biv15 * biv25 * biv35) * eHat (normalIdx 1)) := by
  have hrev : reverse (sphereSpinField x) =
      linCombBiv (1 / Real.sqrt (1 + spatialRadiusSq x))
        (x 1 / Real.sqrt (1 + spatialRadiusSq x))
        (x 2 / Real.sqrt (1 + spatialRadiusSq x))
        (x 3 / Real.sqrt (1 + spatialRadiusSq x)) := by
    rw [reverse_sphereSpinField]; simp only [linCombBiv_def, biv15_def, biv25_def, biv35_def]
  rw [hrev, mul_assoc _ (biv2Span _ _ _ _ _ _), biv2Span_mul_linCombBiv]
  have h0 : (0 * (x 3 / Real.sqrt (1 + spatialRadiusSq x)) -
      0 * (x 2 / Real.sqrt (1 + spatialRadiusSq x)) +
      0 * (x 1 / Real.sqrt (1 + spatialRadiusSq x))) = 0 := by ring
  have hsplit : ∀ (q0 q1 q2 q3 q12 q13 q23 : ℝ),
      linCombBiv q0 q1 q2 q3 + q12 • (biv15 * biv25) + q13 • (biv15 * biv35) +
        q23 • (biv25 * biv35) + (0 : ℝ) • (biv15 * biv25 * biv35) =
      algebraMap ℝ Cl19 q0 + biv2Span q1 q2 q3 q12 q13 q23 := by
    intro q0 q1 q2 q3 q12 q13 q23
    simp only [linCombBiv_def, biv2Span_def, zero_smul, add_zero]; abel
  rw [h0, hsplit, mul_add, linCombBiv_mul_biv2Span]
  simp only [linCombBiv_def, add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  simp only [biv15_def, biv25_def, biv35_def, biv_mul_eHat5 1, biv_mul_eHat5 2, biv_mul_eHat5 3]
  module

private lemma conj_biv_eHat5_reduce (x : Fin 4 → ℝ) (e1 e2 e3 : ℝ)
    (ha : (1 / Real.sqrt (1 + spatialRadiusSq x)) *
        (e1 * (x 2 / Real.sqrt (1 + spatialRadiusSq x)) -
          e2 * (x 1 / Real.sqrt (1 + spatialRadiusSq x))) +
        (x 1 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e2 * (1 / Real.sqrt (1 + spatialRadiusSq x))) -
        (x 2 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e1 * (1 / Real.sqrt (1 + spatialRadiusSq x))) = 0)
    (hb : (1 / Real.sqrt (1 + spatialRadiusSq x)) *
        (e1 * (x 3 / Real.sqrt (1 + spatialRadiusSq x)) -
          e3 * (x 1 / Real.sqrt (1 + spatialRadiusSq x))) +
        (x 1 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e3 * (1 / Real.sqrt (1 + spatialRadiusSq x))) -
        (x 3 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e1 * (1 / Real.sqrt (1 + spatialRadiusSq x))) = 0)
    (hc : (1 / Real.sqrt (1 + spatialRadiusSq x)) *
        (e2 * (x 3 / Real.sqrt (1 + spatialRadiusSq x)) -
          e3 * (x 2 / Real.sqrt (1 + spatialRadiusSq x))) +
        (x 2 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e3 * (1 / Real.sqrt (1 + spatialRadiusSq x))) -
        (x 3 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e2 * (1 / Real.sqrt (1 + spatialRadiusSq x))) = 0)
    (hd : (x 1 / Real.sqrt (1 + spatialRadiusSq x)) *
        (e2 * (x 3 / Real.sqrt (1 + spatialRadiusSq x)) -
          e3 * (x 2 / Real.sqrt (1 + spatialRadiusSq x))) -
        (x 2 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e1 * (x 3 / Real.sqrt (1 + spatialRadiusSq x)) -
            e3 * (x 1 / Real.sqrt (1 + spatialRadiusSq x))) +
        (x 3 / Real.sqrt (1 + spatialRadiusSq x)) *
          (e1 * (x 2 / Real.sqrt (1 + spatialRadiusSq x)) -
            e2 * (x 1 / Real.sqrt (1 + spatialRadiusSq x))) = 0) :
    reverse (sphereSpinField x) *
        ((e1 • biv15 + e2 • biv25 + e3 • biv35) * eHat (normalIdx 1)) * sphereSpinField x =
      let s := Real.sqrt (1 + spatialRadiusSq x)
      let c0 := 1 / s; let c1 := x 1 / s; let c2 := x 2 / s; let c3 := x 3 / s
      let d1 := -e1 * c1 - e2 * c2 - e3 * c3
      let d2 := e1 * c0; let d3 := e2 * c0; let d4 := e3 * c0
      let d12 := e1 * c2 - e2 * c1; let d13 := e1 * c3 - e3 * c1; let d23 := e2 * c3 - e3 * c2
      (c0 * d1 - c1 * d2 - c2 * d3 - c3 * d4) • eHat 5 +
      (c0 * d2 + c1 * d1 + c2 * d12 + c3 * d13) • eHat 1 +
      (c0 * d3 + c2 * d1 - c1 * d12 + c3 * d23) • eHat 2 +
      (c0 * d4 + c3 * d1 - c1 * d13 - c2 * d23) • eHat 3 := by
  have h1 : tangentIdx 1 = 1 := Fin.ext (tangentIdx_val 1)
  have h2 : tangentIdx 2 = 2 := Fin.ext (tangentIdx_val 2)
  have h3 : tangentIdx 3 = 3 := Fin.ext (tangentIdx_val 3)
  have h5 : normalIdx 1 = 5 := Fin.ext (normalIdx_val 1)
  have hconj : reverse (sphereSpinField x) *
      ((e1 • biv15 + e2 • biv25 + e3 • biv35) * eHat (normalIdx 1)) * sphereSpinField x =
      (reverse (sphereSpinField x) * biv2Span e1 e2 e3 0 0 0 * reverse (sphereSpinField x)) *
        eHat (normalIdx 1) := by
    rw [mul_assoc (reverse (sphereSpinField x)) ((e1 • biv15 + e2 • biv25 + e3 • biv35) *
        eHat (normalIdx 1)),
      mul_assoc (e1 • biv15 + e2 • biv25 + e3 • biv35), eHat5_mul_sphereSpinField,
      ← mul_assoc, ← mul_assoc]
    simp [biv2Span_def, mul_assoc]
  rw [hconj, conj_biv_eHat5]
  dsimp only
  rw [ha, hb, hc, hd, h1, h2, h3, h5]
  simp only [zero_smul, add_zero]

private lemma cl19_five_coords_eq (v : Fin 10 → ℝ) (a5 a1 a2 a3 : ℝ)
    (h0 : v 0 = 0) (h4 : v 4 = 0) (h6 : v 6 = 0) (h7 : v 7 = 0) (h8 : v 8 = 0) (h9 : v 9 = 0)
    (c5 : a5 = v 5) (c1 : a1 = v 1) (c2 : a2 = v 2) (c3 : a3 = v 3) :
    a5 • eHat 5 + a1 • eHat 1 + a2 • eHat 2 + a3 • eHat 3 = ι minkowskiForm v := by
  rw [iota_vec_eq_sum]
  simp only [sum_fin10, h0, h4, h6, h7, h8, h9, zero_smul, add_zero, zero_add, c5, c1, c2, c3]
  abel

end FrameAlgebra

/-- Clifford conjugation identity $\tilde{\psi}_{\mathrm{ex}}(x) \hat{e}_I \psi_{\mathrm{ex}}(x) =
\iota(\mathbf{e}_I(x))$ relating the spin field to the explicit deformed moving frame. -/
theorem reverse_sphereSpinField_mul_eHat_mul_sphereSpinField (x : Fin 4 → ℝ) (I : Fin 10) :
    reverse (sphereSpinField x) * eHat I * sphereSpinField x =
      ι minkowskiForm (sphereFrameVec x I) := by
  let s := Real.sqrt (1 + spatialRadiusSq x)
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  have hs_ne : s ≠ 0 := sqrt_one_add_spatialRadiusSq_ne_zero x
  have hsq' : Real.sqrt (1 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) ^ 2 =
      1 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := Real.sq_sqrt (by positivity)
  have h1 : tangentIdx 1 = 1 := Fin.ext (tangentIdx_val 1)
  have h2 : tangentIdx 2 = 2 := Fin.ext (tangentIdx_val 2)
  have h3 : tangentIdx 3 = 3 := Fin.ext (tangentIdx_val 3)
  have h5 : normalIdx 1 = 5 := Fin.ext (normalIdx_val 1)
  have hother : ∀ {J : Fin 10}, J ≠ 1 → J ≠ 2 → J ≠ 3 → J ≠ 5 →
      sphereFrameVec x J = Pi.single J 1 →
      reverse (sphereSpinField x) * eHat J * sphereSpinField x =
        ι minkowskiForm (sphereFrameVec x J) := by
    intro J hJ1 hJ2 hJ3 hJ5 hvec
    rw [mul_assoc, eHat_comm_biv_of_other x hJ1 hJ2 hJ3 hJ5, ← mul_assoc,
      reverse_sphereSpinField_mul_self, one_mul, hvec]
    simp [eHat_def]
  have h5c : ∀ (J : Fin 10) (a5 a1 a2 a3 : ℝ),
      (J = 1 ∨ J = 2 ∨ J = 3 ∨ J = 5) →
      a5 = sphereFrameVec x J 5 → a1 = sphereFrameVec x J 1 →
      a2 = sphereFrameVec x J 2 → a3 = sphereFrameVec x J 3 →
      a5 • eHat 5 + a1 • eHat 1 + a2 • eHat 2 + a3 • eHat 3 =
        ι minkowskiForm (sphereFrameVec x J) := by
    intro J a5 a1 a2 a3 hJ c5 c1 c2 c3
    rcases hJ with rfl | rfl | rfl | rfl <;>
      exact cl19_five_coords_eq _ _ _ _ _ (by simp [sphereFrameVec_def])
        (by simp [sphereFrameVec_def]) (by simp [sphereFrameVec_def])
        (by simp [sphereFrameVec_def]) (by simp [sphereFrameVec_def])
        (by simp [sphereFrameVec_def]) c5 c1 c2 c3
  fin_cases I <;> dsimp only
  · exact hother (by decide) (by decide) (by decide) (by decide) (by simp [sphereFrameVec_def])
  · rw [show (⟨1, by decide⟩ : Fin 10) = 1 from rfl]
    have he1 : eHat 1 = ((1 : ℝ) • biv15 + (0 : ℝ) • biv25 + (0 : ℝ) • biv35) *
        eHat (normalIdx 1) := by rw [← h1]; simpa [biv15_def] using (biv_mul_eHat5 1).symm
    rw [he1, conj_biv_eHat5_reduce x 1 0 0
      (by field_simp [hd_ne, hs_ne]; ring) (by field_simp [hd_ne, hs_ne]; ring)
      (by field_simp [hd_ne, hs_ne]; ring) (by field_simp [hd_ne, hs_ne]; ring)]
    refine h5c 1 _ _ _ _ (Or.inl rfl) ?_ ?_ ?_ ?_ <;>
      (simp only [sphereFrameVec_def, spatialRadiusSq_def]; field_simp [hd_ne, hs_ne];
        rw [hsq']; ring)
  · rw [show (⟨2, by decide⟩ : Fin 10) = 2 from rfl]
    have he2 : eHat 2 = ((0 : ℝ) • biv15 + (1 : ℝ) • biv25 + (0 : ℝ) • biv35) *
        eHat (normalIdx 1) := by rw [← h2]; simpa [biv25_def] using (biv_mul_eHat5 2).symm
    rw [he2, conj_biv_eHat5_reduce x 0 1 0
      (by field_simp [hd_ne, hs_ne]; ring) (by field_simp [hd_ne, hs_ne]; ring)
      (by field_simp [hd_ne, hs_ne]; ring) (by field_simp [hd_ne, hs_ne]; ring)]
    refine h5c 2 _ _ _ _ (Or.inr (Or.inl rfl)) ?_ ?_ ?_ ?_ <;>
      (simp only [sphereFrameVec_def, spatialRadiusSq_def]; field_simp [hd_ne, hs_ne];
        rw [hsq']; ring)
  · rw [show (⟨3, by decide⟩ : Fin 10) = 3 from rfl]
    have he3 : eHat 3 = ((0 : ℝ) • biv15 + (0 : ℝ) • biv25 + (1 : ℝ) • biv35) *
        eHat (normalIdx 1) := by rw [← h3]; simpa [biv35_def] using (biv_mul_eHat5 3).symm
    rw [he3, conj_biv_eHat5_reduce x 0 0 1
      (by field_simp [hd_ne, hs_ne]; ring) (by field_simp [hd_ne, hs_ne]; ring)
      (by field_simp [hd_ne, hs_ne]; ring) (by field_simp [hd_ne, hs_ne]; ring)]
    refine h5c 3 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) ?_ ?_ ?_ ?_ <;>
      (simp only [sphereFrameVec_def, spatialRadiusSq_def]; field_simp [hd_ne, hs_ne];
        rw [hsq']; ring)
  · exact hother (by decide) (by decide) (by decide) (by decide) (by simp [sphereFrameVec_def])
  · rw [show (⟨5, by decide⟩ : Fin 10) = 5 from rfl]
    have hb15 : biv15 * eHat 5 = eHat 1 := by
      rw [biv15_def, ← h1, ← h5]; exact biv_mul_eHat5 1
    have hb25 : biv25 * eHat 5 = eHat 2 := by
      rw [biv25_def, ← h2, ← h5]; exact biv_mul_eHat5 2
    have hb35 : biv35 * eHat 5 = eHat 3 := by
      rw [biv35_def, ← h3, ← h5]; exact biv_mul_eHat5 3
    have hrev : reverse (sphereSpinField x) =
        linCombBiv (1 / s) (x 1 / s) (x 2 / s) (x 3 / s) := by
      rw [reverse_sphereSpinField]; simp only [linCombBiv_def, biv15_def, biv25_def, biv35_def, s]
    have hconj : reverse (sphereSpinField x) * eHat 5 * sphereSpinField x =
        (reverse (sphereSpinField x) * reverse (sphereSpinField x)) * eHat (normalIdx 1) := by
      rw [← h5, mul_assoc, eHat5_mul_sphereSpinField, ← mul_assoc]
    have hc12 : x 1 / s * (x 2 / s) - x 2 / s * (x 1 / s) = 0 := by ring
    have hc13 : x 1 / s * (x 3 / s) - x 3 / s * (x 1 / s) = 0 := by ring
    have hc23 : x 2 / s * (x 3 / s) - x 3 / s * (x 2 / s) = 0 := by ring
    rw [hconj, hrev, linCombBiv_mul, hc12, hc13, hc23]
    simp only [linCombBiv_def, zero_smul, add_zero, add_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, h5, hb15, hb25, hb35]
    refine h5c 5 _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) ?_ ?_ ?_ ?_ <;>
      (simp only [sphereFrameVec_def, spatialRadiusSq_def, s]; field_simp [hd_ne, hs_ne];
        rw [hsq']; ring)
  · exact hother (by decide) (by decide) (by decide) (by decide) (by simp [sphereFrameVec_def])
  · exact hother (by decide) (by decide) (by decide) (by decide) (by simp [sphereFrameVec_def])
  · exact hother (by decide) (by decide) (by decide) (by decide) (by simp [sphereFrameVec_def])
  · exact hother (by decide) (by decide) (by decide) (by decide) (by simp [sphereFrameVec_def])

/-- The deformed moving frame of $\psi_{\mathrm{ex}}$ coincides with `sphereFrameVec`. -/
theorem deformedFrame_sphereSpinField (x : Fin 4 → ℝ) (I : Fin 10) :
    deformedFrame sphereSpinField x I = sphereFrameVec x I := by
  rw [deformedFrame_def, reverse_sphereSpinField_mul_eHat_mul_sphereSpinField]
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact ιInv_ι minkowskiForm (sphereFrameVec x I)

/-- Counterexample witnessing the sign typo in the printed $\hat{e}_2$-component of $\mathbf{e}_3$
on line 531 of `arXiv:2406.12855v1`: at $x = (0, 0, 1, 1)$, replacing the true coefficient
$-2x_2 x_3 / (1 + r^2) = -2/3$ with the printed $+2x_2 x_3 / (1 + r^2) = 2/3$ violates
orthogonality $\mathbf{e}_2 \cdot \mathbf{e}_3 = 0$, giving $4/9 \neq 0$. -/
theorem sphereFrameVec_e3_sign_erratum :
    let x : Fin 4 → ℝ := ![0, 0, 1, 1]
    let e3Printed : Fin 10 → ℝ :=
      Function.update (sphereFrameVec x 3) 2 ((2 * x 2 * x 3) / (1 + spatialRadiusSq x))
    minkowskiInner (sphereFrameVec x 2) e3Printed = 4 / 9 ∧
      minkowskiInner (sphereFrameVec x 2) e3Printed ≠ 0 := by
  intro x e3Printed
  have hr : spatialRadiusSq x = 2 := by
    simp [spatialRadiusSq_def, x]; norm_num
  have hinner : minkowskiInner (sphereFrameVec x 2) e3Printed = 4 / 9 := by
    simp only [minkowskiInner_def, sum_fin10, e3Printed, Function.update_apply,
      sphereFrameVec_def, hr, x]
    norm_num
  exact ⟨hinner, by rw [hinner]; norm_num⟩

/-- $\psi_{\mathrm{ex}}$ is a valid even-grade vector-preserving normalized spin field on all of
$\mathbb{R}^{1,3}$. -/
theorem isSpinField_sphereSpinField : IsSpinField Set.univ sphereSpinField := by
  rw [isSpinField_iff]
  exact ⟨fun x _ ↦ sphereSpinField_mem_even x, fun x _ ↦ reverse_sphereSpinField_mul_self x,
    fun x _ I ↦
      ⟨sphereFrameVec x I, (reverse_sphereSpinField_mul_eHat_mul_sphereSpinField x I).symm⟩⟩

/-- Explicit isometric immersion $\mathbf{q} : \mathbb{R}^{1,3} \to \mathbb{R}^{1,9}$ of
$S^3 \times \mathbb{R}$:
$$\mathbf{q}(x) = x_0 \hat{e}_0 + \frac{x_1}{1+r^2}\hat{e}_1 + \frac{x_2}{1+r^2}\hat{e}_2 +
\frac{x_3}{1+r^2}\hat{e}_3 + \frac{1}{1+r^2}\hat{e}_5.$$ -/
noncomputable def sphereImmersion (x : Fin 4 → ℝ) : Fin 10 → ℝ :=
  let d := 1 + spatialRadiusSq x
  fun K ↦ match K with
    | 0 => x 0 | 1 => x 1 / d | 2 => x 2 / d | 3 => x 3 / d | 5 => 1 / d | _ => 0

theorem sphereImmersion_def (x : Fin 4 → ℝ) :
    sphereImmersion x =
      let d := 1 + spatialRadiusSq x
      fun K ↦ match K with
        | 0 => x 0 | 1 => x 1 / d | 2 => x 2 / d | 3 => x 3 / d | 5 => 1 / d | _ => 0 := by
  unfold sphereImmersion; rfl

/-- Diagonal vielbein $\vartheta_\alpha{}^\mu = \mathrm{diag}(1, \frac{1}{1+r^2},
\frac{1}{1+r^2}, \frac{1}{1+r^2})$ for the $S^3 \times \mathbb{R}$ immersion. -/
noncomputable def sphereVielbein (x : Fin 4 → ℝ) (alpha mu : Fin 4) : ℝ :=
  if alpha = mu then (if alpha = 0 then 1 else 1 / (1 + spatialRadiusSq x)) else 0

theorem sphereVielbein_def (x : Fin 4 → ℝ) (alpha mu : Fin 4) :
    sphereVielbein x alpha mu =
      if alpha = mu then (if alpha = 0 then 1 else 1 / (1 + spatialRadiusSq x)) else 0 := by
  unfold sphereVielbein; rfl

section MovingFrameHelpers

private def frameRowK (K : Fin 10) (y : Fin 4 → ℝ) : ℝ :=
  match K with | 1 => y 1 | 2 => y 2 | 3 => y 3 | 5 => 1 | _ => 0

private noncomputable def dFrameRowKDivDenom (K : Fin 10) (x : Fin 4 → ℝ) (alpha : Fin 4) : ℝ :=
  match K with
  | 1 => ((if alpha = 1 then 1 + spatialRadiusSq x else 0) -
      x 1 * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | 2 => ((if alpha = 2 then 1 + spatialRadiusSq x else 0) -
      x 2 * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | 3 => ((if alpha = 3 then 1 + spatialRadiusSq x else 0) -
      x 3 * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | 5 => (if alpha = 0 then 0 else -2 * x alpha) / (1 + spatialRadiusSq x) ^ 2
  | _ => 0

private lemma hasPartialDerivs_frameRowK_div_denom (K : Fin 10) :
    HasPartialDerivs (fun y ↦ frameRowK K y / (1 + spatialRadiusSq y))
      (dFrameRowKDivDenom K) := by
  fin_cases K
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ zero_div _) (fun _ _ ↦ rfl)
  · exact hasPartialDerivs_coord_div_denom 1
  · exact hasPartialDerivs_coord_div_denom 2
  · exact hasPartialDerivs_coord_div_denom 3
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ zero_div _) (fun _ _ ↦ rfl)
  · exact hasPartialDerivs_inv_denom
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ zero_div _) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ zero_div _) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ zero_div _) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ zero_div _) (fun _ _ ↦ rfl)

private noncomputable def dCoordMulFrameRowKDivDenom
    (j : Fin 4) (K : Fin 10) (x : Fin 4 → ℝ) (alpha : Fin 4) : ℝ :=
  match K with
  | 1 => (((if alpha = j then x 1 else 0) + (if alpha = 1 then x j else 0)) *
      (1 + spatialRadiusSq x) -
      (x j * x 1) * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | 2 => (((if alpha = j then x 2 else 0) + (if alpha = 2 then x j else 0)) *
      (1 + spatialRadiusSq x) -
      (x j * x 2) * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | 3 => (((if alpha = j then x 3 else 0) + (if alpha = 3 then x j else 0)) *
      (1 + spatialRadiusSq x) -
      (x j * x 3) * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | 5 => ((if alpha = j then 1 + spatialRadiusSq x else 0) -
      x j * (if alpha = 0 then 0 else 2 * x alpha)) / (1 + spatialRadiusSq x) ^ 2
  | _ => 0

private lemma hasPartialDerivs_coord_mul_frameRowK_div_denom (j : Fin 4) (K : Fin 10) :
    HasPartialDerivs (fun y ↦ (y j * frameRowK K y) / (1 + spatialRadiusSq y))
      (dCoordMulFrameRowKDivDenom j K) := by
  fin_cases K
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)
  · exact hasPartialDerivs_coord_mul_div_denom j 1
  · exact hasPartialDerivs_coord_mul_div_denom j 2
  · exact hasPartialDerivs_coord_mul_div_denom j 3
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_coord_div_denom j).congr
      (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)
  · exact (hasPartialDerivs_const 0).congr (fun _ ↦ by simp [frameRowK]) (fun _ _ ↦ rfl)

private lemma sphereFrameVec_spatial_eq (y : Fin 4 → ℝ) {I₀ : Fin 10} {j : Fin 4}
    (hIj : (I₀ = 1 ∧ j = 1) ∨ (I₀ = 2 ∧ j = 2) ∨ (I₀ = 3 ∧ j = 3)) (K : Fin 10) :
    sphereFrameVec y I₀ K =
      (if K = I₀ then 1 else 0) + (-2) * ((y j * frameRowK K y) / (1 + spatialRadiusSq y)) := by
  have hd_ne : 1 + spatialRadiusSq y ≠ 0 := one_add_spatialRadiusSq_ne_zero y
  rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    { fin_cases K <;> simp [sphereFrameVec_def, frameRowK, spatialRadiusSq_def]
      all_goals field_simp [hd_ne]
      ring }

private lemma sphereFrameVec_5_eq (y : Fin 4 → ℝ) (K : Fin 10) :
    sphereFrameVec y 5 K =
      (if K = 5 then -1 else 0) + 2 * (frameRowK K y / (1 + spatialRadiusSq y)) := by
  fin_cases K <;> simp [sphereFrameVec_def, frameRowK] <;> ring

private lemma differentiableAt_sphereFrameVec (x : Fin 4 → ℝ) (I : Fin 10) :
    DifferentiableAt ℝ (fun y ↦ sphereFrameVec y I) x := by
  refine differentiableAt_pi.mpr fun K ↦ ?_
  have hsp : ∀ {I₀ : Fin 10} {j : Fin 4},
      (I₀ = 1 ∧ j = 1) ∨ (I₀ = 2 ∧ j = 2) ∨ (I₀ = 3 ∧ j = 3) →
      DifferentiableAt ℝ (fun y ↦ sphereFrameVec y I₀ K) x := fun {I₀ j} hIj ↦ by
    have hfn : (fun y ↦ sphereFrameVec y I₀ K) = fun y ↦
        (if K = I₀ then 1 else 0) + (-2) * ((y j * frameRowK K y) / (1 + spatialRadiusSq y)) :=
      funext fun y ↦ sphereFrameVec_spatial_eq y hIj K
    rw [hfn]
    exact ((hasPartialDerivs_const _).add
      ((hasPartialDerivs_coord_mul_frameRowK_div_denom j K).const_mul (-2))).differentiableAt x
  fin_cases I
  · exact differentiableAt_const _
  · exact hsp (Or.inl ⟨rfl, rfl⟩)
  · exact hsp (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hsp (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact differentiableAt_const _
  · rw [show (⟨5, by decide⟩ : Fin 10) = 5 from rfl]
    have hfn : (fun y ↦ sphereFrameVec y 5 K) = fun y ↦
        (if K = 5 then -1 else 0) + 2 * (frameRowK K y / (1 + spatialRadiusSq y)) :=
      funext fun y ↦ sphereFrameVec_5_eq y K
    rw [hfn]
    exact ((hasPartialDerivs_const _).add
      ((hasPartialDerivs_frameRowK_div_denom K).const_mul 2)).differentiableAt x
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _

private lemma fderiv_sphereFrameVec_spatial_coord (x : Fin 4 → ℝ) (alpha : Fin 4)
    {I₀ : Fin 10} {j : Fin 4}
    (hIj : (I₀ = 1 ∧ j = 1) ∨ (I₀ = 2 ∧ j = 2) ∨ (I₀ = 3 ∧ j = 3)) (K : Fin 10) :
    fderiv ℝ (fun y ↦ sphereFrameVec y I₀) x (Pi.single alpha 1) K =
      (-2) * dCoordMulFrameRowKDivDenom j K x alpha := by
  have hfn : (fun y ↦ sphereFrameVec y I₀ K) = fun y ↦
      (if K = I₀ then 1 else 0) + (-2) * ((y j * frameRowK K y) / (1 + spatialRadiusSq y)) :=
    funext fun y ↦ sphereFrameVec_spatial_eq y hIj K
  rw [fderiv_pi (fun K' ↦ differentiableAt_pi.mp (differentiableAt_sphereFrameVec x I₀) K')]
  simp only [ContinuousLinearMap.pi_apply, hfn]
  have hd := (hasPartialDerivs_const (if K = I₀ then (1 : ℝ) else 0)).add
    ((hasPartialDerivs_coord_mul_frameRowK_div_denom j K).const_mul (-2))
  rw [hd.fderiv_single x alpha]; ring

private lemma fderiv_sphereFrameVec_5_coord (x : Fin 4 → ℝ) (alpha : Fin 4) (K : Fin 10) :
    fderiv ℝ (fun y ↦ sphereFrameVec y 5) x (Pi.single alpha 1) K =
      2 * dFrameRowKDivDenom K x alpha := by
  have hfn : (fun y ↦ sphereFrameVec y 5 K) = fun y ↦
      (if K = 5 then -1 else 0) + 2 * (frameRowK K y / (1 + spatialRadiusSq y)) :=
    funext fun y ↦ sphereFrameVec_5_eq y K
  rw [fderiv_pi (fun K' ↦ differentiableAt_pi.mp (differentiableAt_sphereFrameVec x 5) K')]
  simp only [ContinuousLinearMap.pi_apply, hfn]
  have hd := (hasPartialDerivs_const (if K = 5 then (-1 : ℝ) else 0)).add
    ((hasPartialDerivs_frameRowK_div_denom K).const_mul 2)
  rw [hd.fderiv_single x alpha]; ring

private lemma hasPartialDerivs_sphereImmersion (K : Fin 10) :
    HasPartialDerivs (fun y ↦ sphereImmersion y K)
      (fun x alpha ↦
        (if K = 0 then (if alpha = 0 then 1 else 0) else 0) + dFrameRowKDivDenom K x alpha) := by
  have h0 : HasPartialDerivs (fun y : Fin 4 → ℝ ↦ if K = 0 then y 0 else 0)
      (fun _ alpha ↦ if K = 0 then (if alpha = 0 then 1 else 0) else 0) := by
    by_cases hK : K = 0
    · subst hK; simpa using hasPartialDerivs_coord 0
    · simpa [hK] using hasPartialDerivs_const 0
  refine (h0.add (hasPartialDerivs_frameRowK_div_denom K)).congr (fun y ↦ ?_) (fun _ _ ↦ rfl)
  fin_cases K <;> simp [sphereImmersion_def, frameRowK]

private lemma fullConnection_sphere_eval (x : Fin 4 → ℝ) (alpha : Fin 4) (I J : Fin 10) :
    fullConnection sphereConnection sphereExtrinsic 0 x alpha I J =
      match I, J with
      | 1, 2 => sphereConnection x alpha 1 2
      | 1, 3 => sphereConnection x alpha 1 3
      | 1, 5 => sphereExtrinsic x alpha 1 1
      | 2, 1 => sphereConnection x alpha 2 1
      | 2, 3 => sphereConnection x alpha 2 3
      | 2, 5 => sphereExtrinsic x alpha 2 1
      | 3, 1 => sphereConnection x alpha 3 1
      | 3, 2 => sphereConnection x alpha 3 2
      | 3, 5 => sphereExtrinsic x alpha 3 1
      | 5, 1 => -sphereExtrinsic x alpha 1 1
      | 5, 2 => -sphereExtrinsic x alpha 2 1
      | 5, 3 => -sphereExtrinsic x alpha 3 1
      | _, _ => 0 := by
  have ht0 : tangentIdx 0 = ⟨0, by decide⟩ := Fin.ext (tangentIdx_val 0)
  have ht1 : tangentIdx 1 = ⟨1, by decide⟩ := Fin.ext (tangentIdx_val 1)
  have ht2 : tangentIdx 2 = ⟨2, by decide⟩ := Fin.ext (tangentIdx_val 2)
  have ht3 : tangentIdx 3 = ⟨3, by decide⟩ := Fin.ext (tangentIdx_val 3)
  have hn0 : normalIdx 0 = ⟨4, by decide⟩ := Fin.ext (normalIdx_val 0)
  have hn1 : normalIdx 1 = ⟨5, by decide⟩ := Fin.ext (normalIdx_val 1)
  have hn2 : normalIdx 2 = ⟨6, by decide⟩ := Fin.ext (normalIdx_val 2)
  have hn3 : normalIdx 3 = ⟨7, by decide⟩ := Fin.ext (normalIdx_val 3)
  have hn4 : normalIdx 4 = ⟨8, by decide⟩ := Fin.ext (normalIdx_val 4)
  have hn5 : normalIdx 5 = ⟨9, by decide⟩ := Fin.ext (normalIdx_val 5)
  fin_cases I <;> fin_cases J <;>
    (conv_lhs =>
      simp only [← ht0, ← ht1, ← ht2, ← ht3, ← hn0, ← hn1, ← hn2, ← hn3, ← hn4, ← hn5,
        fullConnection_tangent_tangent, fullConnection_tangent_normal,
        fullConnection_normal_tangent, fullConnection_normal_normal]) <;>
    simp [eta_t1, eta_t2, eta_t3, sphereConnection_def, sphereExtrinsic_def]

private lemma sphereFrameVec_orthonorm (x : Fin 4 → ℝ) (I J : Fin 10) :
    minkowskiInner (sphereFrameVec x I) (sphereFrameVec x J) = if I = J then eta I else 0 := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [minkowskiInner_def, sum_fin10]
  fin_cases I <;> fin_cases J <;>
    simp [sphereFrameVec_def, spatialRadiusSq_def] <;>
    field_simp [hd_ne] <;> ring

private lemma sphereImmersion_fderiv_eq (x : Fin 4 → ℝ) (alpha : Fin 4) (K : Fin 10) :
    fderiv ℝ (fun y ↦ sphereImmersion y K) x (Pi.single alpha 1) =
      ∑ mu : Fin 4, sphereVielbein x alpha mu * sphereFrameVec x (tangentIdx mu) K := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  have ht0 : tangentIdx 0 = ⟨0, by decide⟩ := Fin.ext (tangentIdx_val 0)
  have ht1 : tangentIdx 1 = ⟨1, by decide⟩ := Fin.ext (tangentIdx_val 1)
  have ht2 : tangentIdx 2 = ⟨2, by decide⟩ := Fin.ext (tangentIdx_val 2)
  have ht3 : tangentIdx 3 = ⟨3, by decide⟩ := Fin.ext (tangentIdx_val 3)
  rw [(hasPartialDerivs_sphereImmersion K).fderiv_single x alpha, Fin.sum_univ_four]
  fin_cases alpha <;> fin_cases K <;> dsimp only <;>
    simp [dFrameRowKDivDenom, sphereVielbein_def, sphereFrameVec_def, ht0, ht1, ht2, ht3,
      spatialRadiusSq_def] <;>
    field_simp [hd_ne] <;> ring

private lemma sphereFrameVec_deriv_spatial_setup (x : Fin 4 → ℝ) (alpha : Fin 4) {I₀ : Fin 10}
    {j : Fin 4} (hIj : (I₀ = 1 ∧ j = 1) ∨ (I₀ = 2 ∧ j = 2) ∨ (I₀ = 3 ∧ j = 3))
    (hmain : ∀ K : Fin 10, alpha ≠ 0 → (K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 5) →
      (-2) * dCoordMulFrameRowKDivDenom j K x alpha =
        ∑ J : Fin 10,
          fullConnection sphereConnection sphereExtrinsic 0 x alpha I₀ J * sphereFrameVec x J K) :
    fderiv ℝ (fun y ↦ sphereFrameVec y I₀) x (Pi.single alpha 1) =
      ∑ J : Fin 10, fullConnection sphereConnection sphereExtrinsic 0 x alpha I₀ J •
        sphereFrameVec x J := by
  ext K
  rw [fderiv_sphereFrameVec_spatial_coord x alpha hIj, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases ha0 : alpha = 0
  · subst ha0
    rw [sum_fin10]
    simp only [fullConnection_sphere_eval, zero_mul, add_zero, zero_add]
    rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases K <;> simp [dCoordMulFrameRowKDivDenom, sphereConnection_def, sphereExtrinsic_def]
  · fin_cases K
    · rw [sum_fin10]; rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dCoordMulFrameRowKDivDenom, fullConnection_sphere_eval, sphereFrameVec_def]
    · exact hmain 1 ha0 (Or.inl rfl)
    · exact hmain 2 ha0 (Or.inr (Or.inl rfl))
    · exact hmain 3 ha0 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [sum_fin10]; rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dCoordMulFrameRowKDivDenom, fullConnection_sphere_eval, sphereFrameVec_def]
    · exact hmain 5 ha0 (Or.inr (Or.inr (Or.inr rfl)))
    · rw [sum_fin10]; rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dCoordMulFrameRowKDivDenom, fullConnection_sphere_eval, sphereFrameVec_def]
    · rw [sum_fin10]; rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dCoordMulFrameRowKDivDenom, fullConnection_sphere_eval, sphereFrameVec_def]
    · rw [sum_fin10]; rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dCoordMulFrameRowKDivDenom, fullConnection_sphere_eval, sphereFrameVec_def]
    · rw [sum_fin10]; rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dCoordMulFrameRowKDivDenom, fullConnection_sphere_eval, sphereFrameVec_def]

private lemma sphereFrameVec_deriv_spatial (x : Fin 4 → ℝ) (alpha : Fin 4) {I₀ : Fin 10}
    {j : Fin 4} (hIj : (I₀ = 1 ∧ j = 1) ∨ (I₀ = 2 ∧ j = 2) ∨ (I₀ = 3 ∧ j = 3)) :
    fderiv ℝ (fun y ↦ sphereFrameVec y I₀) x (Pi.single alpha 1) =
      ∑ J : Fin 10, fullConnection sphereConnection sphereExtrinsic 0 x alpha I₀ J •
        sphereFrameVec x J := by
  refine sphereFrameVec_deriv_spatial_setup x alpha hIj fun K ha0 hK ↦ ?_
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  rw [sum_fin10]
  rcases hIj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    { simp only [fullConnection_sphere_eval, zero_mul, add_zero, zero_add]
      rcases hK with rfl | rfl | rfl | rfl <;>
        (fin_cases alpha <;> try exact absurd rfl ha0) <;>
        simp [dCoordMulFrameRowKDivDenom, sphereFrameVec_def, sphereConnection_def,
          sphereExtrinsic_def, spatialRadiusSq_def] <;>
        field_simp [hd_ne] <;> ring }

private lemma sphereFrameVec_deriv_5 (x : Fin 4 → ℝ) (alpha : Fin 4) :
    fderiv ℝ (fun y ↦ sphereFrameVec y 5) x (Pi.single alpha 1) =
      ∑ J : Fin 10, fullConnection sphereConnection sphereExtrinsic 0 x alpha 5 J •
        sphereFrameVec x J := by
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  ext K
  rw [fderiv_sphereFrameVec_5_coord, Finset.sum_apply, sum_fin10]
  simp only [Pi.smul_apply, smul_eq_mul, fullConnection_sphere_eval, zero_mul, add_zero, zero_add,
    neg_mul]
  by_cases ha0 : alpha = 0
  · subst ha0
    fin_cases K <;> simp [dFrameRowKDivDenom, sphereExtrinsic_def]
  · (fin_cases alpha <;> try exact absurd rfl ha0) <;>
      { fin_cases K <;>
          simp [dFrameRowKDivDenom, sphereFrameVec_def, sphereExtrinsic_def, spatialRadiusSq_def]
        all_goals field_simp [hd_ne]
        ring }

private lemma sphereFrameVec_deriv_const (x : Fin 4 → ℝ) (alpha : Fin 4) {I : Fin 10}
    (hI : I ≠ 1 ∧ I ≠ 2 ∧ I ≠ 3 ∧ I ≠ 5) :
    fderiv ℝ (fun y ↦ sphereFrameVec y I) x (Pi.single alpha 1) =
      ∑ J : Fin 10, fullConnection sphereConnection sphereExtrinsic 0 x alpha I J •
        sphereFrameVec x J := by
  have hfn : (fun y ↦ sphereFrameVec y I) = fun _ ↦ Pi.single I (1 : ℝ) :=
    funext fun y ↦ by fin_cases I <;> simp_all [sphereFrameVec_def]
  rw [hfn]
  fin_cases I <;> simp_all [fullConnection_sphere_eval]

end MovingFrameHelpers

/-- The pair $(\mathbf{q}, \mathbf{e})$ generated by $\psi_{\mathrm{ex}}$ solves Cartan's moving
frame differential system on all of $\mathbb{R}^{1,3}$ with `sphereVielbein`,
`sphereConnection`, `sphereExtrinsic`, and vanishing normal gauge field. -/
theorem isMovingFrame_sphereImmersion :
    IsMovingFrame Set.univ sphereImmersion (deformedFrame sphereSpinField)
      sphereVielbein sphereConnection sphereExtrinsic 0 := by
  rw [isMovingFrame_iff]
  have he_eq : deformedFrame sphereSpinField = sphereFrameVec := by
    ext x I K; rw [deformedFrame_sphereSpinField]
  rw [he_eq]
  refine ⟨fun x _ I J ↦ sphereFrameVec_orthonorm x I J,
    fun x _ ↦ differentiableAt_pi.mpr fun K ↦
      (hasPartialDerivs_sphereImmersion K).differentiableAt x,
    fun x _ alpha K ↦ sphereImmersion_fderiv_eq x alpha K,
    fun x _ I ↦ differentiableAt_sphereFrameVec x I,
    fun x _ alpha I ↦ ?_⟩
  fin_cases I <;>
    first
    | exact sphereFrameVec_deriv_spatial x alpha (Or.inl ⟨rfl, rfl⟩)
    | exact sphereFrameVec_deriv_spatial x alpha (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact sphereFrameVec_deriv_spatial x alpha (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | exact sphereFrameVec_deriv_5 x alpha
    | exact sphereFrameVec_deriv_const x alpha (by decide)

/-- Induced metric $g_{\mu\nu}(x) = \partial_\mu \mathbf{q}(x) \cdot \partial_\nu \mathbf{q}(x)$
on $\mathbb{R}^{1,3}$ pulled back via the isometric immersion `sphereImmersion`. -/
noncomputable def sphereInducedMetric (x : Fin 4 → ℝ) (alpha beta : Fin 4) : ℝ :=
  minkowskiInner
    (fun K ↦ fderiv ℝ (fun y ↦ sphereImmersion y K) x (Pi.single alpha 1))
    (fun K ↦ fderiv ℝ (fun y ↦ sphereImmersion y K) x (Pi.single beta 1))

theorem sphereInducedMetric_def (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    sphereInducedMetric x alpha beta =
      minkowskiInner
        (fun K ↦ fderiv ℝ (fun y ↦ sphereImmersion y K) x (Pi.single alpha 1))
        (fun K ↦ fderiv ℝ (fun y ↦ sphereImmersion y K) x (Pi.single beta 1)) := by
  unfold sphereInducedMetric; rfl

/-- Verification that the induced metric of `sphereImmersion` is
$g_{\mu\nu} = \mathrm{diag}\left(-1, \frac{1}{(1+r^2)^2}, \frac{1}{(1+r^2)^2},
\frac{1}{(1+r^2)^2}\right)$. -/
theorem sphereInducedMetric_eq (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    sphereInducedMetric x alpha beta =
      if alpha = beta then (if alpha = 0 then -1 else 1 / (1 + spatialRadiusSq x) ^ 2)
      else 0 := by
  simp only [sphereInducedMetric_def, sphereImmersion_fderiv_eq, Fin.sum_univ_four,
    minkowskiInner_def, sum_fin10, sphereVielbein_def, sphereFrameVec_def,
    show tangentIdx 0 = ⟨0, by decide⟩ from Fin.ext (tangentIdx_val 0),
    show tangentIdx 1 = ⟨1, by decide⟩ from Fin.ext (tangentIdx_val 1),
    show tangentIdx 2 = ⟨2, by decide⟩ from Fin.ext (tangentIdx_val 2),
    show tangentIdx 3 = ⟨3, by decide⟩ from Fin.ext (tangentIdx_val 3)]
  have hd_ne : 1 + spatialRadiusSq x ≠ 0 := one_add_spatialRadiusSq_ne_zero x
  fin_cases alpha <;> fin_cases beta <;>
    simp [spatialRadiusSq_def] <;>
    field_simp [hd_ne] <;> ring

end

end Papers.arxiv_2406_12855
