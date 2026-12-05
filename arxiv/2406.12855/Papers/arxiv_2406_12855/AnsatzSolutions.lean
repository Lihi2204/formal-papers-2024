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

public import Papers.arxiv_2406_12855.AnsatzCore
public import Papers.arxiv_2406_12855.TypeOneAnsatz

/-!
# Ansatz Solutions of the Killing Spin Field Equation (Section 3, 3.1, and 3.2)

This module re-exports the discrete normal volume-element symmetry and plane rotation solutions
(`AnsatzCore`) and the Type 1 ansatz results (`TypeOneAnsatz`), and formalizes the Type 2 spin
field ansatz $\psi = f + \sum_{k=4}^9 f^{1k} \hat{e}_1 \hat{e}_k$ in $Cl_{1,9}$ from Section 3.2
of Shou-Jyun Zou, *Moving frame and spin field representations of submanifolds in flat space*.

## Main declarations

- `type2SpinField`, `type2Extrinsic`, `type2NormalConnection`: the Type 2 spin field ansatz
  $\psi = f + \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$, its induced extrinsic curvature
  $H_\alpha{}^{1k} = 2 f^2 \partial_\alpha(f^{1k}/f)$, and its normal bundle connection
  $A_\alpha{}^{ij} = f^{-1}(H_{\alpha 1}{}^i f^{1j} - H_{\alpha 1}{}^j f^{1i})$.
- `reverse_type2SpinField_mul_self`, `type2SpinField_isSpinField`: norm identity and spin-field
  verification.
- `type2SpinField_solves_killingSpinEq`: constructive proof that normalized differentiable Type 2
  spin fields solve the Killing spin field equation with flat tangent connection $\omega = 0$.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`
  Section 3, Section 3.1, and Section 3.2, `arXiv:2406.12855v1`.

## Formalization notes

None in Sections 3 (intro), 3.1, or 3.2.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

private theorem sum_univ_congr {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ h i

/-! ### Type 2 Spin Field Ansatz (Section 3.2) -/

/-- Type 2 spin field ansatz $\psi = f + \sum_{k=4}^9 f^{1k} \hat{e}_1 \hat{e}_k$ in
$Cl_{1,9}$ (`tangentIdx 1` corresponds to ambient index $1$). -/
noncomputable def type2SpinField (f : ℝ) (f1 : Fin 6 → ℝ) : Cl19 :=
  algebraMap ℝ Cl19 f + ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k))

/-- Defining formula for `type2SpinField`. -/
theorem type2SpinField_def (f : ℝ) (f1 : Fin 6 → ℝ) :
    type2SpinField f f1 =
      algebraMap ℝ Cl19 f + ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k)) := by
  unfold type2SpinField; rfl

/-- Spinor norm identity $\tilde{\psi}\psi = f^2 + \sum_{k=4}^9 (f^{1k})^2$ for a Type 2 spin
field. -/
theorem reverse_type2SpinField_mul_self (f : ℝ) (f1 : Fin 6 → ℝ) :
    reverse (type2SpinField f f1) * type2SpinField f f1 =
      algebraMap ℝ Cl19 (f ^ 2 + ∑ k : Fin 6, f1 k ^ 2) := by
  rw [type2SpinField_def, map_add, reverse.commutes, map_sum]
  have hrev : ∀ k : Fin 6, reverse (f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k))) =
        -(f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k))) := fun k ↦ by
    rw [map_smul, reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx 1 k), smul_neg]
  simp only [hrev, Finset.sum_neg_distrib]
  set B : Cl19 := ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k))
  have hu1 : eHat (tangentIdx 1) * eHat (tangentIdx 1) = 1 := by
    have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
    rw [eHat_mul_self, h1, eta_tangentIdx_succ, map_one]
  have hmul : B * B = -algebraMap ℝ Cl19 (∑ k : Fin 6, 1 * f1 k * f1 k) -
        (1 / 2 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
          (f1 i * f1 j - f1 j * f1 i) • (eHat (normalIdx i) * eHat (normalIdx j)) :=
    ansatzBivectorMulBivector hu1 (fun k ↦ eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx k 1))
      (fun k ↦ by rw [eHat_mul_self, eta_normalIdx])
      (fun i j hne ↦ eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hne)) f1 f1
  have h0 : ∀ i j : Fin 6, f1 i * f1 j - f1 j * f1 i = 0 := fun i j ↦
    sub_eq_zero.mpr (mul_comm _ _)
  rw [ansatzScalarSubMulScalarAdd, hmul]
  simp only [h0, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero, sub_neg_eq_add, ← map_add,
    one_mul, sq]

/-- A normalized Type 2 spin field is an even-grade vector-preserving `IsSpinField`. -/
theorem type2SpinField_isSpinField {U : Set (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {f1 : (Fin 4 → ℝ) → Fin 6 → ℝ}
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ k : Fin 6, (f1 x k) ^ 2 = 1) :
    IsSpinField U (fun x ↦ type2SpinField (f x) (f1 x)) := by
  refine ansatzIsSpinFieldOfScalarAddIotaMulIota (f := f) (a := fun _ ↦ Pi.single (tangentIdx 1) 1)
    (b := fun x ↦ ∑ k : Fin 6, f1 x k • Pi.single (normalIdx k) 1) ?_ ?_ ?_
  · intro x _; rw [type2SpinField_def, map_sum, Finset.mul_sum]; congr 1
    exact sum_univ_congr fun k ↦ by
      rw [map_smul, eHat_def, eHat_def, Algebra.mul_smul_comm]
  · intro x _
    exact (ansatzIsOrthoSumSingleLeft (f1 x) normalIdx (tangentIdx 1)
      fun k ↦ normalIdx_ne_tangentIdx k 1).symm
  · intro x hx; rw [reverse_type2SpinField_mul_self, hnorm x hx, map_one]

/-- Extrinsic curvature $H_\alpha{}^{\mu k}$ induced by a Type 2 spin field:
$H_\alpha{}^{1k} = 2 f^2 \partial_\alpha(f^{1k}/f)$ and $H_\alpha{}^{\mu k} = 0$ for
$\mu \neq 1$. -/
noncomputable def type2Extrinsic (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (k : Fin 6) : ℝ :=
  if mu = 1 then 2 * (f x) ^ 2 * fderiv ℝ (fun y ↦ f1 y k / f y) x (Pi.single alpha 1) else 0

/-- Defining formula for `type2Extrinsic`. -/
theorem type2Extrinsic_def (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (k : Fin 6) :
    type2Extrinsic f f1 x alpha mu k =
      if mu = 1 then 2 * (f x) ^ 2 * fderiv ℝ (fun y ↦ f1 y k / f y) x (Pi.single alpha 1)
      else 0 := by
  unfold type2Extrinsic; rfl

/-- Normal bundle connection $A_\alpha{}^{ij} =
\frac{1}{f}(H_{\alpha 1}{}^i f^{1j} - H_{\alpha 1}{}^j f^{1i})$ induced by a Type 2 spin
field. -/
noncomputable def type2NormalConnection (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) : ℝ :=
  (1 / f x) * (type2Extrinsic f f1 x alpha 1 i * f1 x j -
    type2Extrinsic f f1 x alpha 1 j * f1 x i)

/-- Defining formula for `type2NormalConnection`. -/
theorem type2NormalConnection_def (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) :
    type2NormalConnection f f1 x alpha i j =
      (1 / f x) * (type2Extrinsic f f1 x alpha 1 i * f1 x j -
        type2Extrinsic f f1 x alpha 1 j * f1 x i) := by
  unfold type2NormalConnection; rfl

/-- Type 2 Existence Theorem (Section 3.2): every normalized differentiable Type 2 spin field
with $f \neq 0$ on an open set $U$ is an `IsSpinField` solving the Killing spin field equation
with $\omega = 0$, `type2Extrinsic`, and `type2NormalConnection`. -/
theorem type2SpinField_solves_killingSpinEq {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {f : (Fin 4 → ℝ) → ℝ} {f1 : (Fin 4 → ℝ) → Fin 6 → ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf1 : ∀ x ∈ U, ∀ k : Fin 6, DifferentiableAt ℝ (fun y ↦ f1 y k) x)
    (hf_ne : ∀ x ∈ U, f x ≠ 0)
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ k : Fin 6, (f1 x k) ^ 2 = 1) :
    IsSpinField U (fun x ↦ type2SpinField (f x) (f1 x)) ∧
      SatisfiesKillingSpinEq U (fun x ↦ type2SpinField (f x) (f1 x))
        0 (type2Extrinsic f f1) (type2NormalConnection f f1) := by
  refine ⟨type2SpinField_isSpinField hnorm, ?_⟩; rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx alpha ↦ ?_⟩
  · simp only [type2SpinField_def]
    exact ansatzDifferentiableClAtAdd (ansatzDifferentiableClAtAlgebraMap (hf x hx))
      (ansatzDifferentiableClAtSum Finset.univ fun k _ ↦
        ansatzDifferentiableClAtSmulConst _ (hf1 x hx k))
  · have hfn : f x ≠ 0 := hf_ne x hx
    have hH1 : ∀ k : Fin 6, type2Extrinsic f f1 x alpha 1 k =
        2 * (f x * fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1) -
          f1 x k * fderiv ℝ f x (Pi.single alpha 1)) := fun k ↦ by
      simp only [type2Extrinsic_def, ↓reduceIte,
        ansatzFderivDivSingle alpha (hf1 x hx k) (hf x hx) hfn]
      field_simp [hfn]
    have hkb : killingBivector 0 (type2Extrinsic f f1) (type2NormalConnection f f1) x alpha =
        ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
          ((1 / f x) * (type2Extrinsic f f1 x alpha 1 i * f1 x j -
            type2Extrinsic f f1 x alpha 1 j * f1 x i)) •
            (eHat (normalIdx i) * eHat (normalIdx j))) +
        ((1 / 2 : ℝ) • ∑ k : Fin 6, type2Extrinsic f f1 x alpha 1 k •
          (eHat (tangentIdx 1) * eHat (normalIdx k))) := by
      rw [killingBivector_def]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, zero_add, add_comm]
      congr 1
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · intro mu _ hmu; simp [type2Extrinsic_def, hmu]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    have hu1 : eHat (tangentIdx 1) * eHat (tangentIdx 1) = 1 := by
      have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
      rw [eHat_mul_self, h1, eta_tangentIdx_succ, map_one]
    have hmain := ansatzKillingRhsEq hu1
      (fun k ↦ eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx k 1))
      (fun k ↦ by rw [eHat_mul_self, eta_normalIdx])
      (fun i j hne ↦ eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hne))
      (f := f x) (df := fderiv ℝ f x (Pi.single alpha 1))
      (g := f1 x)
      (dg := fun k ↦ fderiv ℝ (fun y ↦ f1 y k) x (Pi.single alpha 1))
      (H := fun k ↦ type2Extrinsic f f1 x alpha 1 k) hfn
      (by simpa using hnorm x hx) hH1
      (by
        have hd := ansatzFderivNormSumEqZero hU hf hf1 (w := fun _ : Fin 6 ↦ (1 : ℝ))
          (by simpa using hnorm) hx alpha
        simpa using hd)
    simp only [type2SpinField_def]
    rw [ansatzPartialClScalarAddSumSmul _ (hf x hx) (hf1 x hx) alpha, hkb]
    rw [add_comm ((1 / 4 : ℝ) • _)] at hmain ⊢; exact hmain.symm

end

end Papers.arxiv_2406_12855
