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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2406_12855.AnsatzCore
public import Papers.arxiv_2406_12855.TypeOneAnsatz
public import Papers.arxiv_2406_12855.AnsatzSolutions
public import Papers.arxiv_2406_12855.TypeOneProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_12855.SphereCurvature

/-!
# Discrete Symmetries, Tangent Rotations/Boosts, and General Decomposition (Section 3.3)

This module formalizes the remaining Section 2.2, Section 3, and Section 3.3 results of
Shou-Jyun Zou, *Moving frame and spin field representations of submanifolds in flat space*
(`arXiv:2406.12855v1`):

1. **Planar rotation conjugation** (Section 2.2): explicit conjugation
   $\tilde{R}_{IJ}(\theta)\hat{e}_I R_{IJ}(\theta) = \cos\theta\,\hat{e}_I + \sin\theta\,\hat{e}_J$.
2. **Normal volume-element symmetry** (Section 3): multiplying any spin field on the left by
   $\hat{e}_4\hat{e}_5\cdots\hat{e}_9$ preserves `IsSpinField`.
3. **Tangent-plane rotations and Lorentz boosts** (Sections 3 and 3.3): local spacelike tangent
   rotations and timelike Lorentz boosts $\exp(\frac{1}{2}\theta\hat{e}_0\hat{e}_{\nu_0})$ solve
   the Killing spin field equation with $H = 0$, $A = 0$, and flat intrinsic curvature $R = 0$.
4. **General decomposition conjecture and constructive converse** (Section 3.3): general-index
   Type 1 and Type 2 spin fields, all five elementary spin factor families, the open
   `GeneralSolutionDecompositionConjecture`, its unconditional constructive converse
   `prod_elementarySpinFactors_isSpinField`, and a non-degenerate witness containing all five
   factor families.

## Main declarations

- `reverse_planeRotationSpin_mul_eHat_mul_planeRotationSpin`: planar rotation conjugation formula.
- `normalVolumeElement_mul_isSpinField`: `IsSpinField` preservation under `normalVolumeElement`.
- `tangentPlaneRotationOmega`, `tangentPlaneRotation_solves_killingSpinEq`,
  `tangentPlaneRotation_intrinsicCurvature_eq_zero`: spacelike tangent-plane rotations.
- `tangentBoostSpin`, `reverse_tangentBoostSpin_mul_self`, `tangentBoostSpin_isSpinField`,
  `tangentBoostOmega`, `tangentBoostSpin_solves_killingSpinEq`,
  `tangentBoost_intrinsicCurvature_eq_zero`: timelike tangent Lorentz boosts.
- `generalType1SpinField`, `generalType2SpinField`, `planeRotationSpin_isSpinField`,
  `IsElementarySpinFactor`, `GeneralSolutionDecompositionConjecture`,
  `prod_elementarySpinFactors_isSpinField`, `prod_elementarySpinFactors_nonvacuity`,
  `type1SpinFieldOp_mul_nonvacuity`, `type1SpinFieldOp_mul_H1_nonvacuity`:
  Section 3.3 decomposition conjecture, constructive converse, and non-vacuity witnesses.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`
  Section 2.2 (line 296), Section 3 (lines 404–412), and Section 3.3 (lines 723–740),
  `arXiv:2406.12855v1`.

## Formalization notes

None in the results formalized here; the Section 3.3 decomposition statement is recorded as an
explicit named `Prop` definition (`GeneralSolutionDecompositionConjecture`), while the
constructive converse (`prod_elementarySpinFactors_isSpinField`) is proved unconditionally.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

private theorem sum_univ_congr {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ h i

private theorem isSymm_snd_fderiv_eq {θ : (Fin 4 → ℝ) → ℝ}
    (hθ : ∀ x, ContDiffAt ℝ 2 θ x) (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    fderiv ℝ (fun y ↦ fderiv ℝ θ y (Pi.single beta 1)) x (Pi.single alpha 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ θ y (Pi.single alpha 1)) x (Pi.single beta 1) := by
  have hs : IsSymmSndFDerivAt ℝ θ x := (hθ x).isSymmSndFDerivAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ θ) x :=
    ((hθ x).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpt (v : Fin 4 → ℝ) :
      fderiv ℝ (fun y ↦ fderiv ℝ θ y v) x = (fderiv ℝ (fderiv ℝ θ) x).flip v := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [hpt, hpt]; exact hs.eq (Pi.single alpha 1) (Pi.single beta 1)

private theorem partialCl_scalar_add_smul {c₁ c₂ : (Fin 4 → ℝ) → ℝ} (B : Cl19)
    {x : Fin 4 → ℝ} (hc₁ : DifferentiableAt ℝ c₁ x) (hc₂ : DifferentiableAt ℝ c₂ x)
    (alpha : Fin 4) :
    partialCl alpha (fun y ↦ algebraMap ℝ Cl19 (c₁ y) + c₂ y • B) x =
      algebraMap ℝ Cl19 (fderiv ℝ c₁ x (Pi.single alpha 1)) +
        fderiv ℝ c₂ x (Pi.single alpha 1) • B := by
  have h1 : (fun y ↦ algebraMap ℝ Cl19 (c₁ y)) = fun y ↦ c₁ y • (1 : Cl19) := by
    ext y; rw [Algebra.algebraMap_eq_smul_one]
  rw [partialCl_add alpha (ansatzDifferentiableClAtAlgebraMap hc₁)
    (ansatzDifferentiableClAtSmulConst B hc₂), h1,
    partialCl_smul alpha hc₁ (differentiableClAt_const (1 : Cl19) x),
    partialCl_smul alpha hc₂ (differentiableClAt_const B x),
    partialCl_const, partialCl_const, smul_zero, zero_add, smul_zero, zero_add,
    Algebra.algebraMap_eq_smul_one]

/-! ### Section 2.2: Planar Rotation Conjugation -/

/-- Planar rotation conjugation identity (Section 2.2):
$\tilde{R}_{IJ}(\theta)\hat{e}_I R_{IJ}(\theta) = \cos\theta\,\hat{e}_I + \sin\theta\,\hat{e}_J$
for any orthogonal spacelike plane ($I \neq J$, $\eta_{II} = \eta_{JJ} = 1$). -/
theorem reverse_planeRotationSpin_mul_eHat_mul_planeRotationSpin
    {I J : Fin 10} (hIJ : I ≠ J) (hI : eta I = 1) (hJ : eta J = 1) (θ : ℝ) :
    reverse (planeRotationSpin I J θ) * eHat I * planeRotationSpin I J θ =
      Real.cos θ • eHat I + Real.sin θ • eHat J := by
  set c : ℝ := Real.cos (θ / 2)
  set s : ℝ := Real.sin (θ / 2)
  set B : Cl19 := eHat I * eHat J
  have heI_sq : eHat I * eHat I = 1 := by rw [eHat_mul_self, hI, map_one]
  have heJ_sq : eHat J * eHat J = 1 := by rw [eHat_mul_self, hJ, map_one]
  have heIB : eHat I * B = eHat J := by
    rw [show B = eHat I * eHat J from rfl, ← mul_assoc, heI_sq, one_mul]
  have hBeI : B * eHat I = -eHat J := by
    rw [show B = eHat I * eHat J from rfl, mul_assoc, eHat_mul_eHat_of_ne hIJ.symm,
      mul_neg, ← mul_assoc, heI_sq, one_mul]
  have hBeJ : B * eHat J = eHat I := by
    rw [show B = eHat I * eHat J from rfl, mul_assoc, heJ_sq, mul_one]
  have hrev : reverse (planeRotationSpin I J θ) = algebraMap ℝ Cl19 c - s • B := by
    rw [planeRotationSpin_def, map_add, map_smul, reverse.commutes,
      reverse_eHat_mul_eHat_of_ne hIJ, smul_neg, sub_eq_add_neg]
  rw [hrev, planeRotationSpin_def]
  have hR : eHat I * (algebraMap ℝ Cl19 c + s • B) = c • eHat I + s • eHat J := by
    rw [mul_add, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
      one_mul, Algebra.mul_smul_comm, heIB]
  rw [mul_assoc, hR, sub_mul, mul_add, mul_add]
  simp only [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, smul_smul, hBeI, hBeJ, smul_neg]
  have hcos : c * c - s * s = Real.cos θ := by
    have h1 : Real.cos θ = 2 * c ^ 2 - 1 := by
      simpa [c, show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
    linarith [Real.cos_sq_add_sin_sq (θ / 2), show c * c = c ^ 2 by ring,
      show s * s = s ^ 2 by ring]
  have hsin : c * s + s * c = Real.sin θ := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  rw [← hcos, ← hsin, sub_smul, add_smul]
  abel

/-! ### Section 3: Normal Volume Element Spin-Field Preservation -/

private theorem normalVolumeElement_mem_even :
    normalVolumeElement ∈ evenOdd minkowskiForm 0 := by
  have heven (i j : Fin 6) : eHat (normalIdx i) * eHat (normalIdx j) ∈ evenOdd minkowskiForm 0 := by
    rw [eHat_def, eHat_def]; exact ι_mul_ι_mem_evenOdd_zero (Q := minkowskiForm) _ _
  have h0 : (0 : ZMod 2) + 0 = 0 := by decide
  have hmul {a b : Cl19} (ha : a ∈ evenOdd minkowskiForm 0)
      (hb : b ∈ evenOdd minkowskiForm 0) : a * b ∈ evenOdd minkowskiForm 0 := by
    rw [← h0]; exact evenOdd_mul_le minkowskiForm 0 0 (Submodule.mul_mem_mul ha hb)
  have hgroup : normalVolumeElement = (eHat (normalIdx 0) * eHat (normalIdx 1)) *
      ((eHat (normalIdx 2) * eHat (normalIdx 3)) * (eHat (normalIdx 4) * eHat (normalIdx 5))) := by
    rw [normalVolumeElement_def]; simp only [mul_assoc]
  rw [hgroup]
  exact hmul (heven 0 1) (hmul (heven 2 3) (heven 4 5))

private theorem reverse_normalVolumeElement_mul_self :
    reverse normalVolumeElement * normalVolumeElement = 1 := by
  let l : List (Fin 10 → ℝ) := (List.finRange 6).map (fun i ↦ Pi.single (normalIdx i) 1)
  have hl_len : l.length = 6 := by simp [l]
  have hl_ortho : l.Pairwise minkowskiForm.IsOrtho := by
    have hidx : (List.finRange 6).Pairwise (· ≠ ·) :=
      List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 6)
    simp only [l, List.pairwise_map]
    exact hidx.imp fun {a b} hab ↦ minkowskiForm_isOrtho_single (normalIdx_inj.ne.mpr hab)
  have hprod : (l.map (ι minkowskiForm)).prod = normalVolumeElement := by
    simp only [l, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [normalVolumeElement_def]; simp only [eHat_def, mul_assoc]; rfl
  have hchoose : Nat.choose 6 2 = 15 := by decide
  have hrev : reverse normalVolumeElement = -normalVolumeElement := by
    rw [← hprod, reverse_prod_map_ι_of_pairwise_isOrtho hl_ortho, hl_len, hchoose]
    norm_num [neg_one_smul]
  have hsq : normalVolumeElement * normalVolumeElement = -1 := by
    rw [← hprod, prod_map_ι_sq_scalar hl_ortho, hl_len, hchoose]
    have hq : (l.map minkowskiForm).prod = 1 := by
      simp only [l, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, minkowskiForm_single, eta_normalIdx, mul_one]
    rw [hq]; norm_num
  rw [hrev, neg_mul, hsq, neg_neg]

/-- Left multiplication by `normalVolumeElement` preserves `IsSpinField`. -/
theorem normalVolumeElement_mul_isSpinField {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    (hψ : IsSpinField U ψ) : IsSpinField U (fun x ↦ normalVolumeElement * ψ x) := by
  have hs := (isSpinField_iff U ψ).mp hψ
  rw [isSpinField_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h0 : (0 : ZMod 2) + 0 = 0 := by decide
    rw [← h0]
    exact evenOdd_mul_le minkowskiForm 0 0
      (Submodule.mul_mem_mul normalVolumeElement_mem_even (hs.1 x hx))
  · intro x hx
    calc reverse (normalVolumeElement * ψ x) * (normalVolumeElement * ψ x)
        = reverse (ψ x) * (reverse normalVolumeElement * normalVolumeElement) * ψ x := by
            rw [reverse.map_mul]; noncomm_ring
      _ = reverse (ψ x) * 1 * ψ x := by rw [reverse_normalVolumeElement_mul_self]
      _ = 1 := by rw [mul_one, hs.2.1 x hx]
  · intro x hx I
    have hconj : reverse (normalVolumeElement * ψ x) * eHat I * (normalVolumeElement * ψ x) =
        reverse (ψ x) * (reverse normalVolumeElement * eHat I * normalVolumeElement) * ψ x := by
      rw [reverse.map_mul]; noncomm_ring
    rw [hconj]
    rcases eq_tangentIdx_or_normalIdx I with ⟨mu, rfl⟩ | ⟨i, rfl⟩
    · have hconj_t : reverse normalVolumeElement * eHat (tangentIdx mu) * normalVolumeElement =
          eHat (tangentIdx mu) := by
        rw [mul_assoc, ← normalVolumeElement_mul_eHat_tangent, ← mul_assoc,
          reverse_normalVolumeElement_mul_self, one_mul]
      rw [hconj_t]
      exact hs.2.2 x hx (tangentIdx mu)
    · have hconj_n : reverse normalVolumeElement * eHat (normalIdx i) * normalVolumeElement =
          -eHat (normalIdx i) := by
        calc reverse normalVolumeElement * eHat (normalIdx i) * normalVolumeElement
            = reverse normalVolumeElement * (eHat (normalIdx i) * normalVolumeElement) := by
                noncomm_ring
          _ = reverse normalVolumeElement * -(normalVolumeElement * eHat (normalIdx i)) := by
                rw [normalVolumeElement_mul_eHat_normal, neg_neg]
          _ = -((reverse normalVolumeElement * normalVolumeElement) * eHat (normalIdx i)) := by
                noncomm_ring
          _ = -eHat (normalIdx i) := by rw [reverse_normalVolumeElement_mul_self, one_mul]
      rw [hconj_n, mul_neg, neg_mul]
      exact Submodule.neg_mem _ (hs.2.2 x hx (normalIdx i))

/-! ### Section 3 & 3.3: Tangent-Plane Rotations and Lorentz Boosts -/

/-- Tangent spin connection $\omega_\alpha{}^{\mu\nu}$ induced by a planar rotation angle
$\theta(x)$ in a spacelike tangent plane $(\hat{e}_{\mu_0}, \hat{e}_{\nu_0})$:
$\omega_\alpha{}^{\mu_0\nu_0} = \partial_\alpha \theta$,
$\omega_\alpha{}^{\nu_0\mu_0} = -\partial_\alpha \theta$, and $0$ otherwise. -/
noncomputable def tangentPlaneRotationOmega (mu₀ nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if mu = mu₀ ∧ nu = nu₀ then fderiv ℝ θ x (Pi.single alpha 1)
  else if mu = nu₀ ∧ nu = mu₀ then -(fderiv ℝ θ x (Pi.single alpha 1))
  else 0

/-- Defining formula for `tangentPlaneRotationOmega`. -/
theorem tangentPlaneRotationOmega_def (mu₀ nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    tangentPlaneRotationOmega mu₀ nu₀ θ x alpha mu nu =
      if mu = mu₀ ∧ nu = nu₀ then fderiv ℝ θ x (Pi.single alpha 1)
      else if mu = nu₀ ∧ nu = mu₀ then -(fderiv ℝ θ x (Pi.single alpha 1))
      else 0 := by
  unfold tangentPlaneRotationOmega; rfl

/-- A spacelike tangent-plane rotation
$\psi(x) = \exp(\frac{1}{2}\theta(x)\hat{e}_{\mu_0}\hat{e}_{\nu_0})$ ($\mu_0 \neq \nu_0$,
$\mu_0, \nu_0 \neq 0$) solves the Killing spin field equation with
$\omega = \mathrm{tangentPlaneRotationOmega}(\mu_0, \nu_0, \theta)$, $H = 0$, and $A = 0$. -/
theorem tangentPlaneRotation_solves_killingSpinEq {U : Set (Fin 4 → ℝ)}
    {mu₀ nu₀ : Fin 4} (hne : mu₀ ≠ nu₀) (hm0 : mu₀ ≠ 0) (hn0 : nu₀ ≠ 0)
    {θ : (Fin 4 → ℝ) → ℝ} (hθ : ∀ x ∈ U, DifferentiableAt ℝ θ x) :
    SatisfiesKillingSpinEq U
      (fun x ↦ planeRotationSpin (tangentIdx mu₀) (tangentIdx nu₀) (θ x))
      (tangentPlaneRotationOmega mu₀ nu₀ θ) 0 0 := by
  rcases Fin.exists_succ_eq.mpr hm0 with ⟨a, rfl⟩
  rcases Fin.exists_succ_eq.mpr hn0 with ⟨b, rfl⟩
  have hhalf (x : Fin 4 → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ θ y / 2) x := by
    simpa only [div_eq_mul_inv] using (hθ x hx).mul_const (2⁻¹ : ℝ)
  have hcos (x : Fin 4 → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ Real.cos (θ y / 2)) x :=
    Real.differentiable_cos.differentiableAt.comp x (hhalf x hx)
  have hsin (x : Fin 4 → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ Real.sin (θ y / 2)) x :=
    Real.differentiable_sin.differentiableAt.comp x (hhalf x hx)
  rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx alpha ↦ ?_⟩
  · simp only [planeRotationSpin_def]
    exact ansatzDifferentiableClAtAdd (ansatzDifferentiableClAtAlgebraMap (hcos x hx))
      (ansatzDifferentiableClAtSmulConst _ (hsin x hx))
  · let B : Cl19 := eHat (tangentIdx a.succ) * eHat (tangentIdx b.succ)
    have hIJ : tangentIdx a.succ ≠ tangentIdx b.succ := tangentIdx_inj.ne.mpr hne
    have hBsq : B * B = -1 := by
      simp only [B]
      rw [eHat_mul_eHat_sq_of_ne hIJ, eta_tangentIdx_succ, eta_tangentIdx_succ, mul_one, map_one]
    have hhalf_fd : HasFDerivAt (fun y ↦ θ y / 2) ((1 / 2 : ℝ) • fderiv ℝ θ x) x := by
      simpa only [div_eq_mul_inv, one_mul] using (hθ x hx).hasFDerivAt.mul_const (2⁻¹ : ℝ)
    have hcos_d : fderiv ℝ (fun y ↦ Real.cos (θ y / 2)) x (Pi.single alpha 1) =
        -(1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2)) := by
      have hc := (Real.hasDerivAt_cos (θ x / 2)).comp_hasFDerivAt x hhalf_fd
      change fderiv ℝ (Real.cos ∘ fun y ↦ θ y / 2) x (Pi.single alpha 1) = _
      rw [hc.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hsin_d : fderiv ℝ (fun y ↦ Real.sin (θ y / 2)) x (Pi.single alpha 1) =
        1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2) := by
      have hs := (Real.hasDerivAt_sin (θ x / 2)).comp_hasFDerivAt x hhalf_fd
      change fderiv ℝ (Real.sin ∘ fun y ↦ θ y / 2) x (Pi.single alpha 1) = _
      rw [hs.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hlhs : partialCl alpha (fun y ↦ planeRotationSpin (tangentIdx a.succ) (tangentIdx b.succ)
        (θ y)) x =
        algebraMap ℝ Cl19 (-(1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2))) +
          (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2)) • B := by
      simp only [planeRotationSpin_def]
      rw [partialCl_scalar_add_smul B (hcos x hx) (hsin x hx) alpha, hcos_d, hsin_d]
    have hkb : killingBivector (tangentPlaneRotationOmega a.succ b.succ θ) 0 0 x alpha =
        (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1)) • B := by
      rw [killingBivector_def]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
      have hterm (mu nu : Fin 4) :
          tangentPlaneRotationOmega a.succ b.succ θ x alpha mu nu •
            (eHat (tangentIdx mu) * eHat (tangentIdx nu)) =
          (if mu = a.succ ∧ nu = b.succ then (1 : ℝ)
           else if mu = b.succ ∧ nu = a.succ then -1 else 0) •
            (fderiv ℝ θ x (Pi.single alpha 1) • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) := by
        simp only [tangentPlaneRotationOmega_def]; split_ifs <;> simp [neg_smul]
      rw [Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ hterm mu nu,
        ansatzSumPairAntidiagSmul hne]
      simp only [B, eHat_mul_eHat_of_ne hIJ.symm, smul_neg, sub_neg_eq_add, ← two_smul ℝ,
        smul_smul]
      congr 1; ring
    rw [hlhs, hkb, planeRotationSpin_def]
    calc algebraMap ℝ Cl19 (-(1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2))) +
          (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2)) • B
        = (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2)) • (B * B) +
            (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2)) • B := by
          rw [hBsq, Algebra.algebraMap_eq_smul_one]; module
      _ = (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1)) • B *
            (algebraMap ℝ Cl19 (Real.cos (θ x / 2)) + Real.sin (θ x / 2) • B) := by
          simp only [Algebra.algebraMap_eq_smul_one, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul, mul_one]; rw [add_comm]; congr 1 <;> congr 1 <;> ring

/-- The intrinsic curvature $R_{\alpha\beta}{}^{\mu\nu}$ of a tangent-plane rotation vanishes
identically when $\theta$ is $C^2$. -/
theorem tangentPlaneRotation_intrinsicCurvature_eq_zero
    {mu₀ nu₀ : Fin 4} (hne : mu₀ ≠ nu₀) {θ : (Fin 4 → ℝ) → ℝ}
    (hθ : ∀ x, ContDiffAt ℝ 2 θ x) (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    intrinsicCurvature (tangentPlaneRotationOmega mu₀ nu₀ θ) x alpha beta mu nu = 0 := by
  rw [intrinsicCurvature_def]
  have hsymm := isSymm_snd_fderiv_eq hθ x alpha beta
  have hderiv_eq :
      fderiv ℝ (fun y ↦ tangentPlaneRotationOmega mu₀ nu₀ θ y beta mu nu) x (Pi.single alpha 1) =
        fderiv ℝ (fun y ↦ tangentPlaneRotationOmega mu₀ nu₀ θ y alpha mu nu) x
          (Pi.single beta 1) := by
    simp only [tangentPlaneRotationOmega_def]; split_ifs with h1 h2
    · exact hsymm
    · have hneg (w : Fin 4 → ℝ) :
          (fun y ↦ -(fderiv ℝ θ y w)) = -(fun y ↦ fderiv ℝ θ y w) := rfl
      rw [hneg, hneg, fderiv_neg, fderiv_neg]
      simp only [FunLike.coe_neg, Pi.neg_apply, hsymm]
    · simp
  have hquad : ∑ sigma : Fin 4, eta (tangentIdx sigma) *
      (tangentPlaneRotationOmega mu₀ nu₀ θ x alpha mu sigma *
         tangentPlaneRotationOmega mu₀ nu₀ θ x beta sigma nu -
       tangentPlaneRotationOmega mu₀ nu₀ θ x beta mu sigma *
         tangentPlaneRotationOmega mu₀ nu₀ θ x alpha sigma nu) = 0 :=
    Finset.sum_eq_zero fun sigma _ ↦ by
      simp only [tangentPlaneRotationOmega_def]; split_ifs <;> simp_all [mul_comm]
  rw [hderiv_eq, hquad, sub_self, sub_zero]

/-- Timelike tangent Lorentz boost spin field
$\exp(\frac{1}{2}\theta \hat{e}_0 \hat{e}_{\nu_0}) =
\cosh(\theta/2) + \sinh(\theta/2)\,\hat{e}_0\hat{e}_{\nu_0}$ in a $(0, \nu_0)$ boost plane
($\nu_0 \neq 0$). -/
noncomputable def tangentBoostSpin (nu₀ : Fin 4) (θ : ℝ) : Cl19 :=
  algebraMap ℝ Cl19 (Real.cosh (θ / 2)) +
    Real.sinh (θ / 2) • (eHat (tangentIdx 0) * eHat (tangentIdx nu₀))

/-- Defining formula for `tangentBoostSpin`. -/
theorem tangentBoostSpin_def (nu₀ : Fin 4) (θ : ℝ) :
    tangentBoostSpin nu₀ θ =
      algebraMap ℝ Cl19 (Real.cosh (θ / 2)) +
        Real.sinh (θ / 2) • (eHat (tangentIdx 0) * eHat (tangentIdx nu₀)) := by
  unfold tangentBoostSpin; rfl

/-- Normalization $\tilde{\psi}\psi = 1$ for a timelike tangent Lorentz boost ($\nu_0 \neq 0$). -/
theorem reverse_tangentBoostSpin_mul_self {nu₀ : Fin 4} (hn0 : nu₀ ≠ 0) (θ : ℝ) :
    reverse (tangentBoostSpin nu₀ θ) * tangentBoostSpin nu₀ θ = 1 := by
  rcases Fin.exists_succ_eq.mpr hn0 with ⟨b, rfl⟩
  have hIJ : tangentIdx 0 ≠ tangentIdx b.succ := tangentIdx_inj.ne.mpr (Fin.succ_ne_zero b).symm
  rw [tangentBoostSpin_def, map_add, map_smul, reverse.commutes,
    reverse_eHat_mul_eHat_of_ne hIJ, smul_neg, ansatzScalarSubMulScalarAdd]
  have hsq : (eHat (tangentIdx 0) * eHat (tangentIdx b.succ)) *
      (eHat (tangentIdx 0) * eHat (tangentIdx b.succ)) = 1 := by
    rw [eHat_mul_eHat_sq_of_ne hIJ, eta_tangentIdx_zero, eta_tangentIdx_succ]; norm_num
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq,
    ← Algebra.algebraMap_eq_smul_one, ← map_sub, ← sq, Real.cosh_sq_sub_sinh_sq, map_one]

/-- Every timelike tangent Lorentz boost ($\nu_0 \neq 0$) defines an `IsSpinField`. -/
theorem tangentBoostSpin_isSpinField (U : Set (Fin 4 → ℝ)) {nu₀ : Fin 4} (hn0 : nu₀ ≠ 0)
    (θ : (Fin 4 → ℝ) → ℝ) : IsSpinField U (fun x ↦ tangentBoostSpin nu₀ (θ x)) := by
  refine ansatzIsSpinFieldOfScalarAddIotaMulIota (f := fun x ↦ Real.cosh (θ x / 2))
    (a := fun x ↦ Real.sinh (θ x / 2) • Pi.single (tangentIdx 0) 1)
    (b := fun _ ↦ Pi.single (tangentIdx nu₀) 1)
    (fun x _ ↦ by
      rw [tangentBoostSpin_def, map_smul, eHat_def, eHat_def, Algebra.smul_mul_assoc])
    ?_ (fun x _ ↦ reverse_tangentBoostSpin_mul_self hn0 (θ x))
  intro x _
  rw [QuadraticMap.isOrtho_def, minkowskiForm_apply, minkowskiForm_apply, minkowskiForm_apply,
    ← Finset.sum_add_distrib]
  refine sum_univ_congr fun K ↦ ?_; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hK : K = tangentIdx 0
  · subst hK; rw [Pi.single_eq_of_ne (tangentIdx_inj.ne.mpr hn0.symm)]; ring
  · rw [Pi.single_eq_of_ne hK]; ring

/-- Tangent spin connection $\omega_\alpha{}^{\mu\nu}$ induced by a Lorentz boost rapidity
$\theta(x)$ in the $(0, \nu_0)$ plane. -/
noncomputable def tangentBoostOmega (nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) : ℝ :=
  tangentPlaneRotationOmega 0 nu₀ θ x alpha mu nu

/-- Defining formula for `tangentBoostOmega`. -/
theorem tangentBoostOmega_def (nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    tangentBoostOmega nu₀ θ x alpha mu nu =
      tangentPlaneRotationOmega 0 nu₀ θ x alpha mu nu := by
  unfold tangentBoostOmega; rfl

/-- A timelike tangent Lorentz boost $\psi(x) = \exp(\frac{1}{2}\theta(x)\hat{e}_0\hat{e}_{\nu_0})$
($\nu_0 \neq 0$) solves the Killing spin field equation with $\omega = \mathrm{tangentBoostOmega}$,
$H = 0$, and $A = 0$. -/
theorem tangentBoostSpin_solves_killingSpinEq {U : Set (Fin 4 → ℝ)}
    {nu₀ : Fin 4} (hn0 : nu₀ ≠ 0) {θ : (Fin 4 → ℝ) → ℝ}
    (hθ : ∀ x ∈ U, DifferentiableAt ℝ θ x) :
    SatisfiesKillingSpinEq U (fun x ↦ tangentBoostSpin nu₀ (θ x))
      (tangentBoostOmega nu₀ θ) 0 0 := by
  rcases Fin.exists_succ_eq.mpr hn0 with ⟨b, rfl⟩
  have hhalf (x : Fin 4 → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ θ y / 2) x := by
    simpa only [div_eq_mul_inv] using (hθ x hx).mul_const (2⁻¹ : ℝ)
  have hcosh (x : Fin 4 → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ Real.cosh (θ y / 2)) x :=
    Real.differentiable_cosh.differentiableAt.comp x (hhalf x hx)
  have hsinh (x : Fin 4 → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ Real.sinh (θ y / 2)) x :=
    Real.differentiable_sinh.differentiableAt.comp x (hhalf x hx)
  rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx alpha ↦ ?_⟩
  · simp only [tangentBoostSpin_def]
    exact ansatzDifferentiableClAtAdd (ansatzDifferentiableClAtAlgebraMap (hcosh x hx))
      (ansatzDifferentiableClAtSmulConst _ (hsinh x hx))
  · let B : Cl19 := eHat (tangentIdx 0) * eHat (tangentIdx b.succ)
    have hIJ : tangentIdx 0 ≠ tangentIdx b.succ := tangentIdx_inj.ne.mpr (Fin.succ_ne_zero b).symm
    have hBsq : B * B = 1 := by
      simp only [B]
      rw [eHat_mul_eHat_sq_of_ne hIJ, eta_tangentIdx_zero, eta_tangentIdx_succ]; norm_num
    have hhalf_fd : HasFDerivAt (fun y ↦ θ y / 2) ((1 / 2 : ℝ) • fderiv ℝ θ x) x := by
      simpa only [div_eq_mul_inv, one_mul] using (hθ x hx).hasFDerivAt.mul_const (2⁻¹ : ℝ)
    have hcosh_d : fderiv ℝ (fun y ↦ Real.cosh (θ y / 2)) x (Pi.single alpha 1) =
        1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sinh (θ x / 2) := by
      have hc := (Real.hasDerivAt_cosh (θ x / 2)).comp_hasFDerivAt x hhalf_fd
      change fderiv ℝ (Real.cosh ∘ fun y ↦ θ y / 2) x (Pi.single alpha 1) = _
      rw [hc.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hsinh_d : fderiv ℝ (fun y ↦ Real.sinh (θ y / 2)) x (Pi.single alpha 1) =
        1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cosh (θ x / 2) := by
      have hs := (Real.hasDerivAt_sinh (θ x / 2)).comp_hasFDerivAt x hhalf_fd
      change fderiv ℝ (Real.sinh ∘ fun y ↦ θ y / 2) x (Pi.single alpha 1) = _
      rw [hs.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hlhs : partialCl alpha (fun y ↦ tangentBoostSpin b.succ (θ y)) x =
        algebraMap ℝ Cl19 (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sinh (θ x / 2)) +
          (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cosh (θ x / 2)) • B := by
      simp only [tangentBoostSpin_def]
      rw [partialCl_scalar_add_smul B (hcosh x hx) (hsinh x hx) alpha, hcosh_d, hsinh_d]
    have hkb : killingBivector (tangentBoostOmega b.succ θ) 0 0 x alpha =
        (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1)) • B := by
      rw [killingBivector_def]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
      have hterm (mu nu : Fin 4) :
          tangentBoostOmega b.succ θ x alpha mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) =
          (if mu = 0 ∧ nu = b.succ then (1 : ℝ)
           else if mu = b.succ ∧ nu = 0 then -1 else 0) •
            (fderiv ℝ θ x (Pi.single alpha 1) • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) := by
        simp only [tangentBoostOmega_def,
          tangentPlaneRotationOmega_def]; split_ifs <;> simp [neg_smul]
      rw [Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ hterm mu nu,
        ansatzSumPairAntidiagSmul (Fin.succ_ne_zero b).symm]
      simp only [B, eHat_mul_eHat_of_ne hIJ.symm, smul_neg, sub_neg_eq_add, ← two_smul ℝ,
        smul_smul]
      congr 1; ring
    rw [hlhs, hkb, tangentBoostSpin_def]
    calc algebraMap ℝ Cl19 (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sinh (θ x / 2)) +
          (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cosh (θ x / 2)) • B
        = (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sinh (θ x / 2)) • (B * B) +
            (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cosh (θ x / 2)) • B := by
          rw [hBsq, Algebra.algebraMap_eq_smul_one]
      _ = (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1)) • B *
            (algebraMap ℝ Cl19 (Real.cosh (θ x / 2)) + Real.sinh (θ x / 2) • B) := by
          simp only [Algebra.algebraMap_eq_smul_one, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul, mul_one]; rw [add_comm]; congr 1 <;> congr 1 <;> ring

/-- The intrinsic curvature $R_{\alpha\beta}{}^{\mu\nu}$ of a Lorentz boost vanishes identically
when $\theta$ is $C^2$. -/
theorem tangentBoost_intrinsicCurvature_eq_zero
    {nu₀ : Fin 4} (hn0 : nu₀ ≠ 0) {θ : (Fin 4 → ℝ) → ℝ}
    (hθ : ∀ x, ContDiffAt ℝ 2 θ x) (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    intrinsicCurvature (tangentBoostOmega nu₀ θ) x alpha beta mu nu = 0 := by
  have hfun : tangentBoostOmega nu₀ θ = tangentPlaneRotationOmega 0 nu₀ θ := by
    ext y a m n; exact tangentBoostOmega_def nu₀ θ y a m n
  rw [hfun]; exact tangentPlaneRotation_intrinsicCurvature_eq_zero hn0.symm hθ x alpha beta mu nu

/-! ### Section 3.3: General-Index Type 1/2 Spin Fields, Conjecture, and Converse -/

/-- General-index Type 1 spin field
$\psi = f + \sum_{\mu=0}^3 f^{\mu i_0}\hat{e}_\mu\hat{e}_{i_0}$ associated with any fixed
normal direction $i_0 \in \{0,\dots,5\}$ (ambient index $4 + i_0$). -/
noncomputable def generalType1SpinField (i₀ : Fin 6) (f : ℝ) (fi : Fin 4 → ℝ) : Cl19 :=
  algebraMap ℝ Cl19 f + ∑ mu : Fin 4, fi mu • (eHat (tangentIdx mu) * eHat (normalIdx i₀))

/-- Defining formula for `generalType1SpinField`. -/
theorem generalType1SpinField_def (i₀ : Fin 6) (f : ℝ) (fi : Fin 4 → ℝ) :
    generalType1SpinField i₀ f fi = algebraMap ℝ Cl19 f +
      ∑ mu : Fin 4, fi mu • (eHat (tangentIdx mu) * eHat (normalIdx i₀)) := by
  unfold generalType1SpinField; rfl

/-- Spinor norm identity $\tilde{\psi}\psi = f^2 + \sum_{\mu=0}^3 \eta_{\mu\mu} (f^{\mu i_0})^2$
for a general-index Type 1 spin field. -/
theorem reverse_generalType1SpinField_mul_self (i₀ : Fin 6) (f : ℝ) (fi : Fin 4 → ℝ) :
    reverse (generalType1SpinField i₀ f fi) * generalType1SpinField i₀ f fi =
      algebraMap ℝ Cl19 (f ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * fi mu ^ 2) := by
  rw [generalType1SpinField_def, map_add, reverse.commutes, map_sum]
  have hrev (mu : Fin 4) : reverse (fi mu • (eHat (tangentIdx mu) * eHat (normalIdx i₀))) =
      -(fi mu • (eHat (tangentIdx mu) * eHat (normalIdx i₀))) := by
    rw [map_smul, reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu i₀), smul_neg]
  simp only [hrev, Finset.sum_neg_distrib]
  set B : Cl19 := ∑ mu : Fin 4, fi mu • (eHat (tangentIdx mu) * eHat (normalIdx i₀))
  have hui : eHat (normalIdx i₀) * eHat (normalIdx i₀) = 1 := by
    rw [eHat_mul_self, eta_normalIdx, map_one]
  have hmul : B * B = -algebraMap ℝ Cl19 (∑ mu : Fin 4, eta (tangentIdx mu) * fi mu * fi mu) -
      (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (fi mu * fi nu - fi nu * fi mu) • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
    rw [show B = ∑ mu : Fin 4, (-fi mu) • (eHat (normalIdx i₀) * eHat (tangentIdx mu)) from
        sum_univ_congr fun mu ↦ by
          rw [eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu i₀), smul_neg, neg_smul],
      ansatzBivectorMulBivector hui (fun mu ↦ eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu i₀))
        (fun mu ↦ eHat_mul_self _)
        (fun mu nu hne ↦ eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr hne))]
    simp [neg_mul, mul_neg]
  rw [ansatzScalarSubMulScalarAdd, hmul]
  simp only [fun mu nu ↦ sub_eq_zero.mpr (mul_comm (fi mu) (fi nu)), zero_smul,
    Finset.sum_const_zero, smul_zero, sub_zero, sub_neg_eq_add, ← map_add, sq]
  congr 2; exact sum_univ_congr fun mu ↦ by ring

/-- A normalized general-index Type 1 spin field is an even-grade vector-preserving
`IsSpinField`. -/
theorem generalType1SpinField_isSpinField {U : Set (Fin 4 → ℝ)} (i₀ : Fin 6)
    {f : (Fin 4 → ℝ) → ℝ} {fi : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (fi x mu) ^ 2 = 1) :
    IsSpinField U (fun x ↦ generalType1SpinField i₀ (f x) (fi x)) := by
  refine ansatzIsSpinFieldOfScalarAddIotaMulIota (f := f)
    (a := fun x ↦ ∑ mu : Fin 4, fi x mu • Pi.single (tangentIdx mu) 1)
    (b := fun _ ↦ Pi.single (normalIdx i₀) 1) ?_
    (fun x _ ↦ ansatzIsOrthoSumSingleLeft (fi x) tangentIdx (normalIdx i₀)
      fun mu ↦ tangentIdx_ne_normalIdx mu i₀)
    (fun x hx ↦ by rw [reverse_generalType1SpinField_mul_self, hnorm x hx, map_one])
  intro x _; rw [generalType1SpinField_def, map_sum, Finset.sum_mul]; congr 1
  exact sum_univ_congr fun mu ↦ by rw [map_smul, eHat_def, eHat_def, Algebra.smul_mul_assoc]

/-- General-index Type 2 spin field
$\psi = f + \sum_{k=4}^9 f^{\mu_0 k}\hat{e}_{\mu_0}\hat{e}_k$ associated with any fixed
tangent direction $\mu_0 \in \{0,1,2,3\}$. -/
noncomputable def generalType2SpinField (mu₀ : Fin 4) (f : ℝ) (fmu : Fin 6 → ℝ) : Cl19 :=
  algebraMap ℝ Cl19 f + ∑ k : Fin 6, fmu k • (eHat (tangentIdx mu₀) * eHat (normalIdx k))

/-- Defining formula for `generalType2SpinField`. -/
theorem generalType2SpinField_def (mu₀ : Fin 4) (f : ℝ) (fmu : Fin 6 → ℝ) :
    generalType2SpinField mu₀ f fmu = algebraMap ℝ Cl19 f +
      ∑ k : Fin 6, fmu k • (eHat (tangentIdx mu₀) * eHat (normalIdx k)) := by
  unfold generalType2SpinField; rfl

/-- Spinor norm identity $\tilde{\psi}\psi = f^2 + \eta_{\mu_0\mu_0}\sum_{k=4}^9 (f^{\mu_0 k})^2$
for a general-index Type 2 spin field. -/
theorem reverse_generalType2SpinField_mul_self (mu₀ : Fin 4) (f : ℝ) (fmu : Fin 6 → ℝ) :
    reverse (generalType2SpinField mu₀ f fmu) * generalType2SpinField mu₀ f fmu =
      algebraMap ℝ Cl19 (f ^ 2 + eta (tangentIdx mu₀) * ∑ k : Fin 6, fmu k ^ 2) := by
  rw [generalType2SpinField_def, map_add, reverse.commutes, map_sum]
  have hrev (k : Fin 6) : reverse (fmu k • (eHat (tangentIdx mu₀) * eHat (normalIdx k))) =
      -(fmu k • (eHat (tangentIdx mu₀) * eHat (normalIdx k))) := by
    rw [map_smul, reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu₀ k), smul_neg]
  simp only [hrev, Finset.sum_neg_distrib]
  set bVec : Fin 10 → ℝ := ∑ k : Fin 6, fmu k • Pi.single (normalIdx k) 1
  set B : Cl19 := eHat (tangentIdx mu₀) * ι minkowskiForm bVec
  have hB : ∑ k : Fin 6, fmu k • (eHat (tangentIdx mu₀) * eHat (normalIdx k)) = B := by
    simp only [B, bVec, map_sum, map_smul, Finset.mul_sum, Algebra.mul_smul_comm, eHat_def]
  have hortho : minkowskiForm.IsOrtho (Pi.single (tangentIdx mu₀) 1) bVec :=
    (ansatzIsOrthoSumSingleLeft fmu normalIdx (tangentIdx mu₀)
      fun k ↦ normalIdx_ne_tangentIdx k mu₀).symm
  have hQ : minkowskiForm bVec = ∑ k : Fin 6, fmu k ^ 2 := by
    simp only [bVec, minkowskiForm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hdiag (I : Fin 10) :
        (∑ k : Fin 6, fmu k * (Pi.single (normalIdx k) (1 : ℝ) : Fin 10 → ℝ) I) *
        (∑ k : Fin 6, fmu k * (Pi.single (normalIdx k) (1 : ℝ) : Fin 10 → ℝ) I) =
        ∑ k : Fin 6, fmu k ^ 2 * (Pi.single (normalIdx k) (1 : ℝ) : Fin 10 → ℝ) I := by
      by_cases hI : ∃ k : Fin 6, I = normalIdx k
      · rcases hI with ⟨k, rfl⟩
        have hsum (k₀ : Fin 6) : (∑ j : Fin 6, fmu j *
            (Pi.single (normalIdx j) (1 : ℝ) : Fin 10 → ℝ) (normalIdx k₀)) = fmu k₀ := by
          rw [Finset.sum_eq_single k₀]
          · simp
          · intro j _ hj; simp [normalIdx_inj.ne.mpr hj.symm]
          · intro hk; exact absurd (Finset.mem_univ _) hk
        rw [hsum k, Finset.sum_eq_single k]
        · simp [sq]
        · intro j _ hj; simp [normalIdx_inj.ne.mpr hj.symm]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      · push Not at hI
        have h0 : ∀ j : Fin 6, (Pi.single (M := fun _ ↦ ℝ) (normalIdx j) (1 : ℝ)) I = 0 :=
          fun j ↦ Pi.single_eq_of_ne (hI j) 1
        simp [h0]
    simp only [hdiag, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_univ_congr fun k ↦ ?_
    rw [Finset.sum_eq_single (normalIdx k)]
    · simp
    · intro I _ hI; simp [hI]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hmul : B * B = -algebraMap ℝ Cl19 (eta (tangentIdx mu₀) * ∑ k : Fin 6, fmu k ^ 2) := by
    simp only [B, eHat_def]
    rw [ι_mul_ι_mul_self_of_isOrtho hortho, minkowskiForm_single, mul_one, mul_one, hQ]
  rw [hB, ansatzScalarSubMulScalarAdd, hmul, sub_neg_eq_add, ← map_add]

/-- A normalized general-index Type 2 spin field is an even-grade vector-preserving
`IsSpinField`. -/
theorem generalType2SpinField_isSpinField {U : Set (Fin 4 → ℝ)} (mu₀ : Fin 4)
    {f : (Fin 4 → ℝ) → ℝ} {fmu : (Fin 4 → ℝ) → Fin 6 → ℝ}
    (hnorm : ∀ x ∈ U, (f x) ^ 2 + eta (tangentIdx mu₀) * ∑ k : Fin 6, (fmu x k) ^ 2 = 1) :
    IsSpinField U (fun x ↦ generalType2SpinField mu₀ (f x) (fmu x)) := by
  refine ansatzIsSpinFieldOfScalarAddIotaMulIota (f := f)
    (a := fun _ ↦ Pi.single (tangentIdx mu₀) 1)
    (b := fun x ↦ ∑ k : Fin 6, fmu x k • Pi.single (normalIdx k) 1) ?_
    (fun x _ ↦ (ansatzIsOrthoSumSingleLeft (fmu x) normalIdx (tangentIdx mu₀)
      fun k ↦ normalIdx_ne_tangentIdx k mu₀).symm)
    (fun x hx ↦ by rw [reverse_generalType2SpinField_mul_self, hnorm x hx, map_one])
  intro x _; rw [generalType2SpinField_def, map_sum, Finset.mul_sum]; congr 1
  exact sum_univ_congr fun k ↦ by rw [map_smul, eHat_def, eHat_def, Algebra.mul_smul_comm]

/-- A planar rotation in any orthogonal spacelike plane ($I \neq J$, $\eta_{II} = \eta_{JJ} = 1$)
defines an even-grade vector-preserving `IsSpinField`. -/
theorem planeRotationSpin_isSpinField (U : Set (Fin 4 → ℝ)) {I J : Fin 10} (hIJ : I ≠ J)
    (hI : eta I = 1) (hJ : eta J = 1) (θ : (Fin 4 → ℝ) → ℝ) :
    IsSpinField U (fun x ↦ planeRotationSpin I J (θ x)) := by
  refine ansatzIsSpinFieldOfScalarAddIotaMulIota (f := fun x ↦ Real.cos (θ x / 2))
    (a := fun x ↦ Real.sin (θ x / 2) • Pi.single I 1) (b := fun _ ↦ Pi.single J 1)
    (fun x _ ↦ by
      rw [planeRotationSpin_def, map_smul, eHat_def, eHat_def, Algebra.smul_mul_assoc])
    ?_ (fun x _ ↦ reverse_planeRotationSpin_mul_self hIJ hI hJ (θ x))
  intro x _; rw [QuadraticMap.isOrtho_def, minkowskiForm_apply, minkowskiForm_apply,
    minkowskiForm_apply, ← Finset.sum_add_distrib]
  refine sum_univ_congr fun K ↦ ?_; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hKI : K = I
  · subst hKI; rw [Pi.single_eq_of_ne hIJ]; ring
  · rw [Pi.single_eq_of_ne hKI]; ring

/-- Elementary local spin field factor families from Section 3.3 (lines 727–732):
(i) spacelike tangent-plane rotations,
(ii) timelike tangent Lorentz boosts,
(iii) normal-plane rotations,
(iv) normalized general-index Type 2 spin fields, and
(v) normalized general-index Type 1 spin fields. -/
def IsElementarySpinFactor (U : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) → Cl19) : Prop :=
  (∃ (mu₀ nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ), mu₀ ≠ nu₀ ∧ mu₀ ≠ 0 ∧ nu₀ ≠ 0 ∧
    φ = fun x ↦ planeRotationSpin (tangentIdx mu₀) (tangentIdx nu₀) (θ x)) ∨
  (∃ (nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ), nu₀ ≠ 0 ∧
    φ = fun x ↦ tangentBoostSpin nu₀ (θ x)) ∨
  (∃ (i₀ j₀ : Fin 6) (θ : (Fin 4 → ℝ) → ℝ), i₀ ≠ j₀ ∧
    φ = fun x ↦ planeRotationSpin (normalIdx i₀) (normalIdx j₀) (θ x)) ∨
  (∃ (mu₀ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (fmu : (Fin 4 → ℝ) → Fin 6 → ℝ),
    (∀ x ∈ U, (f x) ^ 2 + eta (tangentIdx mu₀) * ∑ k : Fin 6, (fmu x k) ^ 2 = 1) ∧
    φ = fun x ↦ generalType2SpinField mu₀ (f x) (fmu x)) ∨
  (∃ (i₀ : Fin 6) (f : (Fin 4 → ℝ) → ℝ) (fi : (Fin 4 → ℝ) → Fin 4 → ℝ),
    (∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (fi x mu) ^ 2 = 1) ∧
    φ = fun x ↦ generalType1SpinField i₀ (f x) (fi x))

/-- Unfolding equivalence for `IsElementarySpinFactor`. -/
@[simp]
theorem isElementarySpinFactor_iff (U : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) → Cl19) :
    IsElementarySpinFactor U φ ↔
      (∃ (mu₀ nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ), mu₀ ≠ nu₀ ∧ mu₀ ≠ 0 ∧ nu₀ ≠ 0 ∧
        φ = fun x ↦ planeRotationSpin (tangentIdx mu₀) (tangentIdx nu₀) (θ x)) ∨
      (∃ (nu₀ : Fin 4) (θ : (Fin 4 → ℝ) → ℝ), nu₀ ≠ 0 ∧
        φ = fun x ↦ tangentBoostSpin nu₀ (θ x)) ∨
      (∃ (i₀ j₀ : Fin 6) (θ : (Fin 4 → ℝ) → ℝ), i₀ ≠ j₀ ∧
        φ = fun x ↦ planeRotationSpin (normalIdx i₀) (normalIdx j₀) (θ x)) ∨
      (∃ (mu₀ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (fmu : (Fin 4 → ℝ) → Fin 6 → ℝ),
        (∀ x ∈ U, (f x) ^ 2 + eta (tangentIdx mu₀) * ∑ k : Fin 6, (fmu x k) ^ 2 = 1) ∧
        φ = fun x ↦ generalType2SpinField mu₀ (f x) (fmu x)) ∨
      (∃ (i₀ : Fin 6) (f : (Fin 4 → ℝ) → ℝ) (fi : (Fin 4 → ℝ) → Fin 4 → ℝ),
        (∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (fi x mu) ^ 2 = 1) ∧
        φ = fun x ↦ generalType1SpinField i₀ (f x) (fi x)) := by
  unfold IsElementarySpinFactor; rfl

/-- Every elementary spin factor on $U$ is an `IsSpinField` on $U$. -/
theorem isElementarySpinFactor_isSpinField {U : Set (Fin 4 → ℝ)} {φ : (Fin 4 → ℝ) → Cl19}
    (hφ : IsElementarySpinFactor U φ) : IsSpinField U φ := by
  rcases hφ with ⟨mu₀, nu₀, θ, hne, hm0, hn0, rfl⟩ | ⟨nu₀, θ, hn0, rfl⟩ |
    ⟨i₀, j₀, θ, hne, rfl⟩ | ⟨mu₀, f, fmu, hnorm, rfl⟩ | ⟨i₀, f, fi, hnorm, rfl⟩
  · rcases Fin.exists_succ_eq.mpr hm0 with ⟨a, rfl⟩
    rcases Fin.exists_succ_eq.mpr hn0 with ⟨b, rfl⟩
    exact planeRotationSpin_isSpinField U (tangentIdx_inj.ne.mpr hne)
      (eta_tangentIdx_succ a) (eta_tangentIdx_succ b) θ
  · exact tangentBoostSpin_isSpinField U hn0 θ
  · exact planeRotationSpin_isSpinField U (normalIdx_inj.ne.mpr hne)
      (eta_normalIdx i₀) (eta_normalIdx j₀) θ
  · exact generalType2SpinField_isSpinField mu₀ hnorm
  · exact generalType1SpinField_isSpinField i₀ hnorm

/-- General-Solution Decomposition Conjecture (Section 3.3): every local solution $\psi$ of the
Killing spin field equation on an open domain $U \subseteq \mathbb{R}^4$ can be factored on an
open neighborhood $V \subseteq U$ of any point $x_0 \in U$ as a finite Clifford product of
elementary spacelike tangent rotations, timelike tangent Lorentz boosts, normal rotations,
general-index Type 2 spin fields, and general-index Type 1 spin fields. -/
def GeneralSolutionDecompositionConjecture : Prop :=
  ∀ (U : Set (Fin 4 → ℝ)) (x₀ : Fin 4 → ℝ) (ψ : (Fin 4 → ℝ) → Cl19)
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ),
    IsOpen U → x₀ ∈ U → IsSpinField U ψ → SatisfiesKillingSpinEq U ψ omega H A →
      ∃ (V : Set (Fin 4 → ℝ)) (factors : List ((Fin 4 → ℝ) → Cl19)),
        IsOpen V ∧ V ⊆ U ∧ x₀ ∈ V ∧
          (∀ φ ∈ factors, IsElementarySpinFactor V φ) ∧
          ∀ x ∈ V, ψ x = (factors.map (fun φ ↦ φ x)).prod

/-- Unconditional Constructive Converse (Section 3.3): the pointwise Clifford product of any
finite list of elementary spin factors on $U$ is an even-grade, normalized, vector-preserving
`IsSpinField` on $U$. -/
theorem prod_elementarySpinFactors_isSpinField {U : Set (Fin 4 → ℝ)}
    (factors : List ((Fin 4 → ℝ) → Cl19))
    (hfactors : ∀ φ ∈ factors, IsElementarySpinFactor U φ) :
    IsSpinField U (fun x ↦ (factors.map (fun φ ↦ φ x)).prod) := by
  induction factors with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact ansatzIsSpinFieldOfScalarAddIotaMulIota (f := fun _ ↦ 1) (a := fun _ ↦ 0)
      (b := fun _ ↦ 0) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [QuadraticMap.isOrtho_def])
      (fun _ _ ↦ by simp)
  | cons φ rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact spinField_mul_isSpinField
      (isElementarySpinFactor_isSpinField (hfactors φ (List.mem_cons_self ..)))
      (ih fun ψ hψ ↦ hfactors ψ (List.mem_cons_of_mem φ hψ))

/-- Non-vacuity witness for `prod_elementarySpinFactors_isSpinField`: on the open ball
$U = \{x \mid x_1^2 < 1/4\}$, a concrete 5-element list containing non-constant representatives of
all five elementary factor families produces a valid `IsSpinField` on $U$. -/
theorem prod_elementarySpinFactors_nonvacuity :
    ∃ (U : Set (Fin 4 → ℝ)) (factors : List ((Fin 4 → ℝ) → Cl19)),
      IsOpen U ∧ U.Nonempty ∧ factors.length = 5 ∧
        (∀ φ ∈ factors, IsElementarySpinFactor U φ) ∧
        (∀ φ ∈ factors, ∃ x ∈ U, ∃ y ∈ U, φ x ≠ φ y) ∧
        IsSpinField U (fun x ↦ (factors.map (fun φ ↦ φ x)).prod) := by
  let U : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | (x 1) ^ 2 < 1 / 4}
  let θ₁ : (Fin 4 → ℝ) → ℝ := fun x ↦ x 1
  let θ₂ : (Fin 4 → ℝ) → ℝ := fun x ↦ x 1
  let θ₃ : (Fin 4 → ℝ) → ℝ := fun x ↦ x 1
  let f : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.sqrt (1 - (x 1) ^ 2)
  let fmu : (Fin 4 → ℝ) → Fin 6 → ℝ := fun x ↦ Pi.single 0 (x 1)
  let fi : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x ↦ Pi.single 1 (x 1)
  let φ₁ : (Fin 4 → ℝ) → Cl19 := fun x ↦ planeRotationSpin (tangentIdx 1) (tangentIdx 2) (θ₁ x)
  let φ₂ : (Fin 4 → ℝ) → Cl19 := fun x ↦ tangentBoostSpin 1 (θ₂ x)
  let φ₃ : (Fin 4 → ℝ) → Cl19 := fun x ↦ planeRotationSpin (normalIdx 0) (normalIdx 1) (θ₃ x)
  let φ₄ : (Fin 4 → ℝ) → Cl19 := fun x ↦ generalType2SpinField 1 (f x) (fmu x)
  let φ₅ : (Fin 4 → ℝ) → Cl19 := fun x ↦ generalType1SpinField 0 (f x) (fi x)
  let factors : List ((Fin 4 → ℝ) → Cl19) := [φ₁, φ₂, φ₃, φ₄, φ₅]
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply (1 : Fin 4)).pow 2) continuous_const
  let p0 : Fin 4 → ℝ := 0
  let p1 : Fin 4 → ℝ := Pi.single 1 (1 / 4 : ℝ)
  have hp0 : p0 ∈ U := by simp [U, p0]
  have hp1 : p1 ∈ U := by simp [U, p1]; norm_num
  have hnorm_f2 : ∀ x ∈ U, (f x) ^ 2 + eta (tangentIdx 1) * ∑ k : Fin 6, (fmu x k) ^ 2 = 1 := by
    intro x hx
    have hnonneg : 0 ≤ 1 - (x 1) ^ 2 := by
      have : (x 1) ^ 2 < 1 / 4 := hx
      linarith
    have hsum : ∑ k : Fin 6, (fmu x k) ^ 2 = (x 1) ^ 2 := by
      simp [fmu, Fin.sum_univ_six]
    have he1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
    rw [he1, one_mul, hsum, show (f x) ^ 2 = 1 - (x 1) ^ 2 from Real.sq_sqrt hnonneg]
    ring
  have hnorm_f1 : ∀ x ∈ U, (f x) ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * (fi x mu) ^ 2 = 1 := by
    intro x hx
    have hnonneg : 0 ≤ 1 - (x 1) ^ 2 := by
      have : (x 1) ^ 2 < 1 / 4 := hx
      linarith
    have hsum : ∑ mu : Fin 4, eta (tangentIdx mu) * (fi x mu) ^ 2 = (x 1) ^ 2 := by
      rw [Fin.sum_univ_four]
      have he1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
      simp [fi, he1]
    rw [hsum, show (f x) ^ 2 = 1 - (x 1) ^ 2 from Real.sq_sqrt hnonneg]
    ring
  have hmem : ∀ φ ∈ factors, IsElementarySpinFactor U φ := by
    intro φ hφ
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, 2, θ₁, by decide, by decide, by decide, rfl⟩
    · exact Or.inr (Or.inl ⟨1, θ₂, by decide, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨0, 1, θ₃, by decide, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, f, fmu, hnorm_f2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, f, fi, hnorm_f1, rfl⟩)))
  have hcoord0 {a b : ℝ} {I J : Fin 10} (hIJ : I < J) :
      multivectorCoords (algebraMap ℝ Cl19 a + b • (eHat I * eHat J)) ∅ = a := by
    rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, ansatzMultivectorCoordsOne,
      ansatzMultivectorCoordsEHatMulEHatOfLt hIJ]
    simp
  have hcoord_alg (a : ℝ) : multivectorCoords (algebraMap ℝ Cl19 a) ∅ = a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, ansatzMultivectorCoordsOne]
    simp
  have hne_rot (I J : Fin 10) (hIJ : I < J) :
      planeRotationSpin I J (0 : ℝ) ≠ planeRotationSpin I J (1 / 4 : ℝ) := by
    intro heq
    have h := congrArg (fun z ↦ multivectorCoords z ∅) heq
    simp only [planeRotationSpin_def, hcoord0 hIJ] at h
    have hlt : Real.cos ((1 / 4 : ℝ) / 2) < 1 := by
      have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := Set.left_mem_Icc.mpr Real.pi_pos.le
      have hx : (1 / 4 : ℝ) / 2 ∈ Set.Icc 0 Real.pi :=
        ⟨by norm_num, by linarith [Real.two_le_pi]⟩
      simpa using Real.strictAntiOn_cos h0 hx (by norm_num)
    simp at h; linarith
  have hnonconst : ∀ φ ∈ factors, ∃ x ∈ U, ∃ y ∈ U, φ x ≠ φ y := by
    intro φ hφ
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · refine ⟨p0, hp0, p1, hp1, ?_⟩
      simpa [φ₁, θ₁, p0, p1] using hne_rot (tangentIdx 1) (tangentIdx 2) (by simp [Fin.lt_def])
    · refine ⟨p0, hp0, p1, hp1, ?_⟩
      intro heq
      have h := congrArg (fun z ↦ multivectorCoords z ∅) heq
      have hlt : tangentIdx 0 < tangentIdx 1 := by simp [Fin.lt_def]
      simp only [φ₂, tangentBoostSpin_def, θ₂, p0, p1, Pi.zero_apply, Pi.single_eq_same,
        hcoord0 hlt] at h
      have h1lt : 1 < Real.cosh ((1 / 4 : ℝ) / 2) := Real.one_lt_cosh.mpr (by norm_num)
      norm_num at h; linarith
    · refine ⟨p0, hp0, p1, hp1, ?_⟩
      simpa [φ₃, θ₃, p0, p1] using hne_rot (normalIdx 0) (normalIdx 1) (by simp [Fin.lt_def])
    · refine ⟨p0, hp0, p1, hp1, ?_⟩
      intro heq
      have h := congrArg (fun z ↦ multivectorCoords z ∅) heq
      have hlt : tangentIdx 1 < normalIdx 0 := by simp [Fin.lt_def]
      have hfmu_p0 : ∑ k : Fin 6, fmu p0 k • (eHat (tangentIdx 1) * eHat (normalIdx k)) = 0 := by
        simp [fmu, p0]
      have hfmu_p1 : ∑ k : Fin 6, fmu p1 k • (eHat (tangentIdx 1) * eHat (normalIdx k)) =
          (1 / 4 : ℝ) • (eHat (tangentIdx 1) * eHat (normalIdx 0)) := by
        rw [Finset.sum_eq_single 0]
        · simp [fmu, p1]
        · intro k _ hk; simp [fmu, p1, hk]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      simp only [φ₄, generalType2SpinField_def, hfmu_p0, hfmu_p1, add_zero, hcoord0 hlt,
        hcoord_alg] at h
      have hsq := congrArg (· ^ 2) h
      rw [show f p0 = 1 by simp [f, p0], one_pow,
        show f p1 = Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) by simp [f, p1],
        Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    · refine ⟨p0, hp0, p1, hp1, ?_⟩
      intro heq
      have h := congrArg (fun z ↦ multivectorCoords z ∅) heq
      have hlt : tangentIdx 1 < normalIdx 0 := by simp [Fin.lt_def]
      have hfi_p0 : ∑ mu : Fin 4, fi p0 mu • (eHat (tangentIdx mu) * eHat (normalIdx 0)) = 0 := by
        simp [fi, p0]
      have hfi_p1 : ∑ mu : Fin 4, fi p1 mu • (eHat (tangentIdx mu) * eHat (normalIdx 0)) =
          (1 / 4 : ℝ) • (eHat (tangentIdx 1) * eHat (normalIdx 0)) := by
        rw [Finset.sum_eq_single 1]
        · simp [fi, p1]
        · intro mu _ hmu; simp [fi, p1, hmu]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      simp only [φ₅, generalType1SpinField_def, hfi_p0, hfi_p1, add_zero, hcoord0 hlt,
        hcoord_alg] at h
      have hsq := congrArg (· ^ 2) h
      rw [show f p0 = 1 by simp [f, p0], one_pow,
        show f p1 = Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) by simp [f, p1],
        Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
  exact ⟨U, factors, hU_open, ⟨p0, hp0⟩, rfl, hmem, hnonconst,
    prod_elementarySpinFactors_isSpinField factors hmem⟩

/-- Unconditional non-degenerate witness for `type1SpinFieldOp_mul_solves_killingSpinEq` and
`type1SpinField_solves_killingSpinEq`: multiplying a boosted $f = 0$ Type 1 spin field
$(\sinh x_1 \hat{e}_0 + \cosh x_1 \hat{e}_1)\hat{e}_5$ on the left with a non-constant Type 1
spin field $\cos x_2 + \sin x_2 \hat{e}_2\hat{e}_5$ on the right yields a Killing spin field
solution on an open set $U$ with nonzero $\omega^{(1)}$ and nonzero $H^{(2)}$. -/
theorem type1SpinFieldOp_mul_nonvacuity :
    ∃ (U : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (ψ₂ : (Fin 4 → ℝ) → Cl19)
      (omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
      (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
      (x₀ : Fin 4 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
        SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x))
          omega₁ H₁ (fun _ _ _ _ ↦ 0) ∧
        (∀ x alpha mu i, i ≠ 1 → H₁ x alpha mu i = 0) ∧
        SatisfiesKillingSpinEq U ψ₂ omega₂ H₂ A₂ ∧
        (∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu) ∧
        (∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i) ∧
        (∀ x ∈ U, f x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2 = 1) ∧
        SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x) * ψ₂ x)
          (type1ProdOmega f f5 omega₁ omega₂ H₂)
          (type1ProdH f f5 omega₂ H₁ H₂ A₂)
          (type1ProdA f f5 H₂ A₂) ∧
        omega₁ x₀ 1 0 1 ≠ 0 ∧ H₂ x₀ 2 2 1 ≠ 0 := by
  let U : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | |x 2| < 1 / 2}
  let f₁ : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
  let f5₁ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x mu ↦
    if mu = 0 then Real.sinh (x 1) else if mu = 1 then Real.cosh (x 1) else 0
  let omega₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ alpha mu nu ↦
    if alpha = 1 then (if mu = 0 ∧ nu = 1 then 2 else if mu = 1 ∧ nu = 0 then -2 else 0)
    else 0
  let H₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
  let f₂ : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.cos (x 2)
  let f5₂ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x mu ↦ if mu = 2 then Real.sin (x 2) else 0
  let x₀ : Fin 4 → ℝ := ![0, 0, 1 / 4, 0]
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const
  have hx₀ : x₀ ∈ U := by change |(1 / 4 : ℝ)| < 1 / 2; norm_num
  have hcos_pos : ∀ y : ℝ, |y| < 1 / 2 → 0 < Real.cos y := fun y hy ↦ by
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hlt : -(Real.pi / 2) < y ∧ y < Real.pi / 2 := by
      have hab := abs_lt.mp hy; constructor <;> linarith
    exact Real.cos_pos_of_mem_Ioo hlt
  have hnorm₁ : ∀ x ∈ U,
      f₁ x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5₁ x gamma ^ 2 = 1 := fun x _ ↦ by
    rw [Fin.sum_univ_four]
    have h0 : eta (tangentIdx 0) = -1 := eta_tangentIdx_zero
    have h1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
    simp only [f₁, f5₁, Fin.isValue, h0, h1]
    norm_num
    linarith [Real.cosh_sq_sub_sinh_sq (x 1)]
  have hp1 : ∀ x : Fin 4 → ℝ,
      HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1) (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x :=
    fun x ↦ hasFDerivAt_apply (1 : Fin 4) x
  have hsinh_diff : ∀ x, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Real.sinh (y 1)) x := fun x ↦
    Real.differentiable_sinh.differentiableAt.comp x (differentiableAt_apply 1 x)
  have hcosh_diff : ∀ x, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Real.cosh (y 1)) x := fun x ↦
    Real.differentiable_cosh.differentiableAt.comp x (differentiableAt_apply 1 x)
  have hks₁ : SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f₁ x) (f5₁ x))
      omega₁ H₁ (fun _ _ _ _ ↦ 0) := by
    rw [satisfiesKillingSpinEq_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ alpha ↦ ?_⟩
    · have hfn : (fun y ↦ type1SpinFieldOp (f₁ y) (f5₁ y)) =
          fun y ↦ Real.sinh (y 1) • (eHat (tangentIdx 0) * eHat (normalIdx 1)) +
            Real.cosh (y 1) • (eHat (tangentIdx 1) * eHat (normalIdx 1)) := by
        ext y; simp only [type1SpinFieldOp_def, f₁, map_zero, zero_add, Fin.sum_univ_four, f5₁,
          Fin.isValue]
        norm_num
      rw [hfn]
      exact differentiableClAt_add (ansatzDifferentiableClAtSmulConst _ (hsinh_diff x))
        (ansatzDifferentiableClAtSmulConst _ (hcosh_diff x))
    · have hfn : (fun y ↦ type1SpinFieldOp (f₁ y) (f5₁ y)) =
          fun y ↦ Real.sinh (y 1) • (eHat (tangentIdx 0) * eHat (normalIdx 1)) +
            Real.cosh (y 1) • (eHat (tangentIdx 1) * eHat (normalIdx 1)) := by
        ext y; simp only [type1SpinFieldOp_def, f₁, map_zero, zero_add, Fin.sum_univ_four, f5₁,
          Fin.isValue]
        norm_num
      have hfd_s : fderiv ℝ (fun y : Fin 4 → ℝ ↦ Real.sinh (y 1)) x (Pi.single alpha 1) =
          if alpha = 1 then Real.cosh (x 1) else 0 := by
        have hcomp : (fun y : Fin 4 → ℝ ↦ Real.sinh (y 1)) = Real.sinh ∘ fun y ↦ y 1 := rfl
        rw [hcomp, ((Real.hasDerivAt_sinh (x 1)).comp_hasFDerivAt x (hp1 x)).fderiv]
        by_cases ha : alpha = 1 <;> simp [ha]
      have hfd_c : fderiv ℝ (fun y : Fin 4 → ℝ ↦ Real.cosh (y 1)) x (Pi.single alpha 1) =
          if alpha = 1 then Real.sinh (x 1) else 0 := by
        have hcomp : (fun y : Fin 4 → ℝ ↦ Real.cosh (y 1)) = Real.cosh ∘ fun y ↦ y 1 := rfl
        rw [hcomp, ((Real.hasDerivAt_cosh (x 1)).comp_hasFDerivAt x (hp1 x)).fderiv]
        by_cases ha : alpha = 1 <;> simp [ha]
      rw [hfn, partialCl_add alpha (ansatzDifferentiableClAtSmulConst _ (hsinh_diff x))
          (ansatzDifferentiableClAtSmulConst _ (hcosh_diff x)),
        partialCl_smul alpha (hsinh_diff x) (differentiableClAt_const _ x),
        partialCl_smul alpha (hcosh_diff x) (differentiableClAt_const _ x),
        partialCl_const, partialCl_const, smul_zero, zero_add, smul_zero, zero_add,
        hfd_s, hfd_c]
      have hkb : killingBivector omega₁ H₁ (fun _ _ _ _ ↦ 0) x alpha =
          (if alpha = 1 then (1 : ℝ) else 0) • (eHat (tangentIdx 0) * eHat (tangentIdx 1)) := by
        rw [killingBivector_def]
        simp only [H₁, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
        by_cases ha : alpha = 1
        · subst ha
          rw [Fin.sum_univ_four]
          simp only [omega₁, ↓reduceIte, Fin.sum_univ_four, Fin.isValue, zero_ne_one, one_ne_zero]
          norm_num
          rw [eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr (by decide : (1 : Fin 4) ≠ 0))]
          module
        · simp [omega₁, ha]
      rw [hkb]
      have h00 : eHat (tangentIdx 0) * eHat (tangentIdx 0) = -1 := by
        rw [eHat_mul_self, eta_tangentIdx_zero, map_neg, map_one]
      have h11 : eHat (tangentIdx 1) * eHat (tangentIdx 1) = 1 := by
        rw [eHat_mul_self, show (1 : Fin 4) = Fin.succ 0 from rfl, eta_tangentIdx_succ, map_one]
      have hmul0 : (eHat (tangentIdx 0) * eHat (tangentIdx 1)) *
          (eHat (tangentIdx 0) * eHat (normalIdx 1)) =
          eHat (tangentIdx 1) * eHat (normalIdx 1) := by
        calc (eHat (tangentIdx 0) * eHat (tangentIdx 1)) *
              (eHat (tangentIdx 0) * eHat (normalIdx 1))
            = -(eHat (tangentIdx 0) * eHat (tangentIdx 0)) *
                (eHat (tangentIdx 1) * eHat (normalIdx 1)) := by
              rw [mul_assoc (eHat (tangentIdx 0)),
                ← mul_assoc (eHat (tangentIdx 1)) (eHat (tangentIdx 0)),
                eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr (by decide : (1 : Fin 4) ≠ 0))]
              noncomm_ring
          _ = eHat (tangentIdx 1) * eHat (normalIdx 1) := by rw [h00]; noncomm_ring
      have hmul1 : (eHat (tangentIdx 0) * eHat (tangentIdx 1)) *
          (eHat (tangentIdx 1) * eHat (normalIdx 1)) =
          eHat (tangentIdx 0) * eHat (normalIdx 1) := by
        rw [mul_assoc, ← mul_assoc (eHat (tangentIdx 1)) (eHat (tangentIdx 1)), h11, one_mul]
      by_cases ha : alpha = 1
      · subst ha
        rw [congrFun hfn x]
        simp only [↓reduceIte, one_smul, mul_add, mul_smul_comm, hmul0, hmul1]
        abel
      · simp [ha]
  have hf2_diff : ∀ x, DifferentiableAt ℝ f₂ x := fun x ↦
    Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 2 x)
  have hf52_diff : ∀ x (mu : Fin 4), DifferentiableAt ℝ (fun y ↦ f5₂ y mu) x := fun x mu ↦ by
    by_cases hm : mu = 2
    · subst hm; exact Real.differentiable_sin.differentiableAt.comp x (differentiableAt_apply 2 x)
    · simp [f5₂, hm]
  have hf2_ne : ∀ x ∈ U, f₂ x ≠ 0 := fun x hx ↦ (hcos_pos (x 2) hx).ne'
  have hnorm₂ : ∀ x ∈ U,
      f₂ x ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * f5₂ x mu ^ 2 = 1 := fun x _ ↦ by
    rw [Fin.sum_univ_four]
    have h2 : eta (tangentIdx 2) = 1 := eta_tangentIdx_succ 1
    simp only [f₂, f5₂, Fin.isValue, h2]
    norm_num
  have hks₂ := (type1SpinField_solves_killingSpinEq hU (fun x _ ↦ hf2_diff x)
    (fun x _ mu ↦ hf52_diff x mu) hf2_ne hnorm₂).2
  have homega₂ : ∀ x alpha mu nu,
      type1Connection f₂ f5₂ x alpha mu nu = -type1Connection f₂ f5₂ x alpha nu mu := by
    intro x alpha mu nu; simp only [type1Connection_def]; ring
  have hH₁_only5 : ∀ (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6), i ≠ 1 → H₁ x alpha mu i = 0 :=
    fun _ _ _ _ _ ↦ rfl
  have hmul := type1SpinFieldOp_mul_solves_killingSpinEq hks₁ hH₁_only5 hks₂ homega₂
    (fun _ _ _ _ ↦ by simp) hnorm₁
  have hH₂_ne : type1Extrinsic f₂ f5₂ x₀ 2 2 1 ≠ 0 := by
    have hp2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2)
        (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x₀ :=
      hasFDerivAt_apply (2 : Fin 4) x₀
    have hd_f2 : fderiv ℝ f₂ x₀ (Pi.single 2 1) = -(Real.sin (1 / 4)) := by
      have hcomp : f₂ = Real.cos ∘ fun y : Fin 4 → ℝ ↦ y 2 := rfl
      rw [hcomp, ((Real.hasDerivAt_cos (x₀ 2)).comp_hasFDerivAt x₀ hp2).fderiv]
      simp [x₀]
    have hd_f52 : fderiv ℝ (fun y ↦ f5₂ y 2) x₀ (Pi.single 2 1) = Real.cos (1 / 4) := by
      have hcomp : (fun y : Fin 4 → ℝ ↦ f5₂ y 2) = Real.sin ∘ fun y ↦ y 2 :=
        funext fun y ↦ by simp [f5₂]
      rw [hcomp, ((Real.hasDerivAt_sin (x₀ 2)).comp_hasFDerivAt x₀ hp2).fderiv]
      simp [x₀]
    have hc_ne : Real.cos (1 / 4) ≠ 0 := (hcos_pos (1 / 4) (by norm_num)).ne'
    simp only [type1Extrinsic_def, ↓reduceIte]
    rw [ansatzFderivDivSingle 2 (hf52_diff x₀ 2) (hf2_diff x₀) (hf2_ne x₀ hx₀), hd_f2, hd_f52]
    have hf0 : f₂ x₀ = Real.cos (1 / 4) := by simp [f₂, x₀]
    have hg0 : f5₂ x₀ 2 = Real.sin (1 / 4) := by simp [f5₂, x₀]
    rw [hf0, hg0]
    have hval : 2 * Real.cos (1 / 4) ^ 2 * ((Real.cos (1 / 4) * Real.cos (1 / 4) -
        Real.sin (1 / 4) * -Real.sin (1 / 4)) / Real.cos (1 / 4) ^ 2) = 2 := by
      field_simp [hc_ne]
      nlinarith [Real.cos_sq_add_sin_sq (1 / 4 : ℝ)]
    rw [hval]
    norm_num
  exact ⟨U, f₁, f5₁, (fun x ↦ type1SpinField (f₂ x) (f5₂ x)), omega₁, type1Connection f₂ f5₂,
    H₁, type1Extrinsic f₂ f5₂, 0, x₀, hU, hx₀, hks₁, hH₁_only5, hks₂, homega₂,
    (fun _ _ _ _ ↦ by simp), hnorm₁, hmul, (by simp [omega₁]), hH₂_ne⟩

/-- Unconditional non-degenerate witness for `type1SpinFieldOp_mul_solves_killingSpinEq` with
nonzero $H^{(1)}$: multiplying two Type 1 spin fields (both with nonzero extrinsic curvature and
connection) on an open neighborhood yields a Killing spin field solution with both
$\omega^{(1)} \neq 0$, $H^{(1)} \neq 0$, and $H^{(2)} \neq 0$. -/
theorem type1SpinFieldOp_mul_H1_nonvacuity :
    ∃ (U : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (ψ₂ : (Fin 4 → ℝ) → Cl19)
      (omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
      (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
      (x₀ : Fin 4 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
        SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x))
          omega₁ H₁ (fun _ _ _ _ ↦ 0) ∧
        (∀ x alpha mu i, i ≠ 1 → H₁ x alpha mu i = 0) ∧
        SatisfiesKillingSpinEq U ψ₂ omega₂ H₂ A₂ ∧
        (∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu) ∧
        (∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i) ∧
        (∀ x ∈ U, f x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2 = 1) ∧
        SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x) * ψ₂ x)
          (type1ProdOmega f f5 omega₁ omega₂ H₂)
          (type1ProdH f f5 omega₂ H₁ H₂ A₂)
          (type1ProdA f f5 H₂ A₂) ∧
        H₁ x₀ 1 1 1 ≠ 0 ∧ omega₁ x₀ 1 1 2 ≠ 0 ∧ H₂ x₀ 2 2 1 ≠ 0 := by
  obtain ⟨U, f, f5, x₀, hU, hx₀, hspin₁, hks₁_raw, hH₁_ne, hW₁_ne⟩ := type1SpinField_nonvacuity
  have hop : (fun x ↦ type1SpinFieldOp (f x) (f5 x)) = fun x ↦ type1SpinField (f x) (f5 x) :=
    funext fun x ↦ by rw [type1SpinFieldOp_def, type1SpinField_def]
  have hks₁ : SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x))
      (type1Connection f f5) (type1Extrinsic f f5) (fun _ _ _ _ ↦ 0) := by
    rw [hop]; exact hks₁_raw
  have hH₁_only5 : ∀ (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6), i ≠ 1 →
      type1Extrinsic f f5 x alpha mu i = 0 := fun _ _ _ _ hi ↦ by simp [type1Extrinsic_def, hi]
  have hnorm₁ : ∀ x ∈ U, f x ^ 2 + ∑ mu : Fin 4, eta (tangentIdx mu) * f5 x mu ^ 2 = 1 := by
    intro x hx
    have hf1 := ((isSpinField_iff U (fun y ↦ type1SpinField (f y) (f5 y))).mp hspin₁).2.1 x hx
    rw [reverse_type1SpinField_mul_self] at hf1
    have hinj := RingHom.injective (algebraMap ℝ Cl19)
    rw [← map_one (algebraMap ℝ Cl19)] at hf1
    exact hinj hf1
  have hks₂_raw := (satisfiesKillingSpinEq_iff Set.univ sphereSpinField
    sphereConnection sphereExtrinsic 0).mp sphereSpinField_solves_killingSpinEq
  have hks₂ : SatisfiesKillingSpinEq U sphereSpinField sphereConnection sphereExtrinsic 0 :=
    (satisfiesKillingSpinEq_iff U sphereSpinField sphereConnection sphereExtrinsic 0).mpr
      ⟨fun x _ ↦ hks₂_raw.1 x trivial, fun x _ alpha ↦ hks₂_raw.2 x trivial alpha⟩
  have hmul := type1SpinFieldOp_mul_solves_killingSpinEq hks₁ hH₁_only5 hks₂
    (fun x alpha mu nu ↦ sphereConnection_antisymm x alpha mu nu)
    (fun _ _ _ _ ↦ by simp) hnorm₁
  have hHs : sphereExtrinsic x₀ 2 2 1 ≠ 0 := by
    rw [sphereExtrinsic_def]
    simp only [Fin.isValue]
    exact div_ne_zero (by norm_num) (one_add_spatialRadiusSq_ne_zero x₀)
  exact ⟨U, f, f5, sphereSpinField, type1Connection f f5, sphereConnection,
    type1Extrinsic f f5, sphereExtrinsic, 0, x₀, hU, hx₀, hks₁, hH₁_only5, hks₂,
    (fun x alpha mu nu ↦ sphereConnection_antisymm x alpha mu nu),
    (fun _ _ _ _ ↦ by simp), hnorm₁, hmul, hH₁_ne, hW₁_ne, hHs⟩

end

end Papers.arxiv_2406_12855
