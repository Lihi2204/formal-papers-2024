module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualQRTPlanar
public import Papers.arxiv_2409_00406.DualQRTForms
public import Papers.arxiv_2409_00406.DualQRTBrackets
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dual QRT First Integrals, Involution, and 4D Liouville Integrability

Formalization under standard Lean axioms of the 4D bi-Hamiltonian first integrals `J^{(0)}` and
`J^{(1)}`, their conservation under `dualQRTMap4D`, Poisson involution `{J^{(0)}, J^{(1)}}_ζ = 0`
for all `ζ ∈ ℂ`, gradient linear independence, and 4D Liouville integrability (Theorem 6.2 /
`\label{pbze}`) from Section 6 of Harrow and Hone, *Casting more light in the shadows: dual
Somos-5 sequences* (`arXiv:2409.00406v1`). (The planar 2-form, extended 4D 2-forms, and Poisson
matrix/Jacobi infrastructure are proved in `DualQRTPlanar.lean`, `DualQRTForms.lean`, and
`DualQRTBrackets.lean`; Remark 6.3 Hamiltonian vector fields, and Figures 1–2 are
formalized in `DualQRTHamiltonian.lean`.)

## Main declarations

* `dualQRTInvariantJ0`, `dualQRTInvariantJ1`, `qrtInvariantJ_dualNumber_eq_dualQRTInvariant`,
  `dualQRTInvariant_volterraSub_eq_dualJ`: the 4D first integrals `J^{(0)}`, `J^{(1)}` and their
  `DualNumber ℂ` and Volterra-ratio correspondence.
* `dualQRTInvariantJ0_dualQRTMap4D`, `dualQRTInvariantJ1_dualQRTMap4D`: conservation of `J^{(0)}`
  and `J^{(1)}` under `dualQRTMap4D`.
* `contDiffAt_dualQRTInvariantJ0`, `contDiffAt_dualQRTInvariantJ1`, `grad4D_dualQRTInvariantJ0`,
  `grad4D_dualQRTInvariantJ1`: local analyticity (`ContDiffAt`) and explicit 4D gradients.
* `dualPoissonBracket_dualQRTInvariant`, `linearIndependent_grad4D_dualQRTInvariant_iff`:
  bi-Hamiltonian involution `{J^{(0)}, J^{(1)}}_ζ = 0` for all `ζ ∈ ℂ` and functional
  independence characterization of `∇J^{(0)}, ∇J^{(1)}`.
* `dualQRTMap4D_liouville_integrable`, `dualQRTMap4D_liouville_integrable_witness`: bundled
  Theorem 6.2 4D Liouville integrability and an explicit witness on
  `baseSomos5Seq`.

## Source correspondence

* `S5shadows.tex` `\label{pbze}`, `\label{jints}` (`S5shadows.tex:1208–1245`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt Matrix
open scoped Matrix ContDiff

private lemma hasFDerivAt_proj4 (i : Fin 4) (x : Fin 4 → ℂ) :
    HasFDerivAt (fun y : Fin 4 → ℂ ↦ y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt

private lemma hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • f') x := by
  refine ((hasFDerivAt_inv' (𝕜 := ℂ) hx).comp x hf).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_sq_inv_proj (i : Fin 4) {x : Fin 4 → ℂ} (hx : x i ≠ 0) :
    HasFDerivAt (fun y : Fin 4 → ℂ ↦ (y i)⁻¹ ^ 2)
      ((-2 * (x i)⁻¹ ^ 3) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i) x := by
  have hi := hasFDerivAt_inv_comp (hasFDerivAt_proj4 i x) hx
  have hsq : HasFDerivAt (fun y : Fin 4 → ℂ ↦ (y i)⁻¹ ^ 2) _ x :=
    (hi.mul hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ sq ((y i)⁻¹))
  refine hsq.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hx]
  ring

private lemma contDiffAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ∞ω} {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ r f x) (hx : f x ≠ 0) :
    ContDiffAt ℂ r (fun y ↦ (f y)⁻¹) x := by
  simpa [Ring.inverse_eq_inv] using hf.inverse (isUnit_iff_ne_zero.mpr hx)

private lemma dualNumber_inv_parts (z : DualNumber ℂ) (hz : z.fst ≠ 0) :
    IsUnit z ∧ (Ring.inverse z).fst = (z.fst)⁻¹ ∧
      (Ring.inverse z).snd = -((z.fst)⁻¹ ^ 2 * z.snd) := by
  have hmul : z * dualUnitInv (z.fst)⁻¹ z.snd = 1 := by
    have hm := mul_dualUnitInv (y := z.snd) (mul_inv_cancel₀ hz)
    have hzeq : inl z.fst + inr z.snd = z := by ext <;> simp
    rwa [hzeq] at hm
  let u : (DualNumber ℂ)ˣ :=
    ⟨z, dualUnitInv (z.fst)⁻¹ z.snd, hmul, by rw [mul_comm]; exact hmul⟩
  have hinv : Ring.inverse z = dualUnitInv (z.fst)⁻¹ z.snd := Ring.inverse_unit u
  exact ⟨⟨u, rfl⟩, by simp [hinv, dualUnitInv_def], by simp [hinv, dualUnitInv_def]⟩

/-- Even (`ε⁰`) 4D QRT first integral `J^{(0)}(q) = w₁ + w₂ + α₀(w₁⁻¹ + w₂⁻¹) + β₀(w₁ w₂)⁻¹`
(`\label{jints}`, `S5shadows.tex:1233`). -/
noncomputable def dualQRTInvariantJ0 (α₀ β₀ : ℂ) (q : Fin 4 → ℂ) : ℂ :=
  q 0 + q 1 + α₀ * ((q 0)⁻¹ + (q 1)⁻¹) + β₀ * (q 0 * q 1)⁻¹

theorem dualQRTInvariantJ0_def (α₀ β₀ : ℂ) (q : Fin 4 → ℂ) :
    dualQRTInvariantJ0 α₀ β₀ q =
      q 0 + q 1 + α₀ * ((q 0)⁻¹ + (q 1)⁻¹) + β₀ * (q 0 * q 1)⁻¹ := by rfl

@[simp, grind =]
theorem dualQRTInvariantJ0_apply (α₀ β₀ : ℂ) (q : Fin 4 → ℂ) :
    dualQRTInvariantJ0 α₀ β₀ q =
      q 0 + q 1 + α₀ * ((q 0)⁻¹ + (q 1)⁻¹) + β₀ * (q 0 * q 1)⁻¹ := by rfl

/-- Odd (`ε¹`) 4D QRT first integral `J^{(1)}(q)` (`\label{jints}`, `S5shadows.tex:1234–1239`). -/
noncomputable def dualQRTInvariantJ1 (α₀ β₀ α₁ β₁ : ℂ) (q : Fin 4 → ℂ) : ℂ :=
  (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) * q 2 +
    (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) * q 3 +
    α₁ * ((q 0)⁻¹ + (q 1)⁻¹) + β₁ * (q 0 * q 1)⁻¹

theorem dualQRTInvariantJ1_def (α₀ β₀ α₁ β₁ : ℂ) (q : Fin 4 → ℂ) :
    dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q =
      (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) * q 2 +
        (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) * q 3 +
        α₁ * ((q 0)⁻¹ + (q 1)⁻¹) + β₁ * (q 0 * q 1)⁻¹ := by rfl

@[simp, grind =]
theorem dualQRTInvariantJ1_apply (α₀ β₀ α₁ β₁ : ℂ) (q : Fin 4 → ℂ) :
    dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q =
      (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) * q 2 +
        (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) * q 3 +
        α₁ * ((q 0)⁻¹ + (q 1)⁻¹) + β₁ * (q 0 * q 1)⁻¹ := by rfl

/-- Even/odd decomposition `J(W₁, W₂) = J^{(0)}(q) + ε J^{(1)}(q)` of `qrtInvariantJ` over
`DualNumber ℂ` (`S5shadows.tex:1228–1240`). -/
theorem qrtInvariantJ_dualNumber_eq_dualQRTInvariant (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    qrtInvariantJ (inl α₀ + inr α₁ : DualNumber ℂ) (inl β₀ + inr β₁)
        (inl (q 0) + inr (q 2), inl (q 1) + inr (q 3)) =
      inl (dualQRTInvariantJ0 α₀ β₀ q) + inr (dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q) := by
  set W₁ : DualNumber ℂ := inl (q 0) + inr (q 2)
  set W₂ : DualNumber ℂ := inl (q 1) + inr (q 3)
  obtain ⟨_, hi1_fst, hi1_snd⟩ := dualNumber_inv_parts W₁ (by simpa [W₁] using hq₀)
  obtain ⟨_, hi2_fst, hi2_snd⟩ := dualNumber_inv_parts W₂ (by simpa [W₂] using hq₁)
  obtain ⟨_, hip_fst, hip_snd⟩ :=
    dualNumber_inv_parts (W₁ * W₂) (by simpa [W₁, W₂] using mul_ne_zero hq₀ hq₁)
  simp only [W₁, W₂, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    at hi1_fst hi1_snd hi2_fst hi2_snd hip_fst hip_snd
  rw [qrtInvariantJ_apply]
  ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, hi1_fst, hi2_fst, hip_fst, dualQRTInvariantJ0_apply, W₁, W₂]
    ring
  · simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, hi1_fst, hi1_snd, hi2_fst, hi2_snd, hip_fst, hip_snd,
      dualQRTInvariantJ1_apply, W₁, W₂, inv_pow]
    field_simp [hq₀, hq₁]
    ring

/-- Rewriting the 5-point dual Somos-5 invariants `dualJ0` and `dualJ1` in 4D phase-space
coordinates `(w_{n-1}, w_n, v_{n-1}, v_n)` (`S5shadows.tex:1241–1242`). -/
theorem dualQRTInvariant_volterraSub_eq_dualJ (α₀ β₀ α₁ β₁ : ℂ) (X : ℤ → DualNumber ℂ)
    (hx : ∀ m : ℤ, (X m).fst ≠ 0) (n : ℤ) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    let q : Fin 4 → ℂ :=
      ![volterraSub x (n - 1), volterraSub x n, dualShadowV x y (n - 1), dualShadowV x y n]
    dualQRTInvariantJ0 α₀ β₀ q = dualJ0 α₀ β₀ x (n - 2) ∧
      dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q = dualJ1 α₀ β₀ α₁ β₁ x y (n - 2) := by
  intro x y q
  have hux : ∀ m : ℤ, IsUnit (x m) := fun m ↦ isUnit_iff_ne_zero.mpr (hx m)
  have huX : ∀ m : ℤ, IsUnit (X m) := fun m ↦ (dualNumber_inv_parts (X m) (hx m)).1
  have hq₀ : q 0 ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_volterraSub hux (n - 1))
  have hq₁ : q 1 ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_volterraSub hux n)
  obtain ⟨hf_m1, hs_m1⟩ := volterraSub_dualNumber X (n - 1) (hux (n - 1))
    (by simpa only [sub_add_cancel] using hux n)
  obtain ⟨hf_0, hs_0⟩ := volterraSub_dualNumber X n (hux n) (hux (n + 1))
  have hW1 : volterraSub X (n - 1) = inl (q 0) + inr (q 2) := by
    ext
    · rw [hf_m1]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl
    · rw [hs_m1]
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rfl
  have hW2 : volterraSub X n = inl (q 1) + inr (q 3) := by
    ext
    · rw [hf_0]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl
    · rw [hs_0]
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rfl
  have hJ := qrtInvariantJ_volterraSub (inl α₀ + inr α₁) (inl β₀ + inr β₁) huX n
  rw [hW1, hW2, qrtInvariantJ_dualNumber_eq_dualQRTInvariant α₀ β₀ α₁ β₁ hq₀ hq₁] at hJ
  obtain ⟨hJ0, hJ1⟩ := somos5InvariantJ_dualNumber (inl α₀ + inr α₁) (inl β₀ + inr β₁) X (n - 2)
    (fun j ↦ hux (n - 2 + j))
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hJ0 hJ1
  have hJ_fst : dualQRTInvariantJ0 α₀ β₀ q =
      (somos5InvariantJ (inl α₀ + inr α₁) (inl β₀ + inr β₁) X (n - 2)).fst := by
    simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      using congrArg TrivSqZeroExt.fst hJ
  have hJ_snd : dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q =
      (somos5InvariantJ (inl α₀ + inr α₁) (inl β₀ + inr β₁) X (n - 2)).snd := by
    simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      using congrArg TrivSqZeroExt.snd hJ
  exact ⟨hJ_fst.trans hJ0, hJ_snd.trans hJ1⟩

private lemma dualQRTInvariant_somos5QRTMap_step (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    inl (dualQRTInvariantJ0 α₀ β₀ (φ q)) + inr (dualQRTInvariantJ1 α₀ β₀ α₁ β₁ (φ q)) =
      inl (dualQRTInvariantJ0 α₀ β₀ q) + inr (dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q) := by
  intro φ
  have hφ₀ : φ q 0 ≠ 0 := by simpa [φ] using hq₁
  have hφ₁ : φ q 1 ≠ 0 := by
    simp only [φ, dualQRTMap4D_apply_one, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hq₀) (inv_ne_zero hq₁)) hden
  let α : DualNumber ℂ := inl α₀ + inr α₁
  let β : DualNumber ℂ := inl β₀ + inr β₁
  let p : DualNumber ℂ × DualNumber ℂ := (inl (q 0) + inr (q 2), inl (q 1) + inr (q 3))
  obtain ⟨huW₁, _, _⟩ := dualNumber_inv_parts p.1 (by simpa [p] using hq₀)
  obtain ⟨huW₂, _, _⟩ := dualNumber_inv_parts p.2 (by simpa [p] using hq₁)
  obtain ⟨hu3, _, _⟩ := dualNumber_inv_parts (α * p.2 + β) (by simpa [α, β, p] using hden)
  have hcon := qrtInvariantJ_somos5QRTMap α β huW₁ huW₂ hu3
  have hmap := somos5QRTMap_dualNumber_eq_dualQRTMap4D α₀ β₀ α₁ β₁ q
    (isUnit_iff_ne_zero.mpr hq₀) (isUnit_iff_ne_zero.mpr hq₁)
  rw [show somos5QRTMap α β p = (inl (φ q 0) + inr (φ q 2), inl (φ q 1) + inr (φ q 3)) from hmap,
    qrtInvariantJ_dualNumber_eq_dualQRTInvariant α₀ β₀ α₁ β₁ hφ₀ hφ₁,
    qrtInvariantJ_dualNumber_eq_dualQRTInvariant α₀ β₀ α₁ β₁ hq₀ hq₁] at hcon
  exact hcon

/-- Conservation of `dualQRTInvariantJ0` under `dualQRTMap4D`. -/
theorem dualQRTInvariantJ0_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    dualQRTInvariantJ0 α₀ β₀ (dualQRTMap4D α₀ β₀ α₁ β₁ q) = dualQRTInvariantJ0 α₀ β₀ q := by
  simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] using
    congrArg TrivSqZeroExt.fst (dualQRTInvariant_somos5QRTMap_step α₀ β₀ α₁ β₁ hq₀ hq₁ hden)

/-- Conservation of `dualQRTInvariantJ1` under `dualQRTMap4D`. -/
theorem dualQRTInvariantJ1_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    dualQRTInvariantJ1 α₀ β₀ α₁ β₁ (dualQRTMap4D α₀ β₀ α₁ β₁ q) =
      dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q := by
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] using
    congrArg TrivSqZeroExt.snd (dualQRTInvariant_somos5QRTMap_step α₀ β₀ α₁ β₁ hq₀ hq₁ hden)

/-- Local smoothness (`ContDiffAt ℂ r`) of `dualQRTInvariantJ0 α₀ β₀` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`.
-/
theorem contDiffAt_dualQRTInvariantJ0 (α₀ β₀ : ℂ) {r : ℕ∞ω} {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    ContDiffAt ℂ r (dualQRTInvariantJ0 α₀ β₀) q := by
  have hp (i : Fin 4) : ContDiffAt ℂ r (fun y : Fin 4 → ℂ ↦ y i) q :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).contDiff.contDiffAt
  have hi0 := contDiffAt_inv_comp (hp 0) hq₀
  have hi1 := contDiffAt_inv_comp (hp 1) hq₁
  have hip := contDiffAt_inv_comp ((hp 0).mul (hp 1)) (mul_ne_zero hq₀ hq₁)
  exact (((hp 0).add (hp 1)).add ((contDiffAt_const (c := α₀)).mul (hi0.add hi1))).add
    ((contDiffAt_const (c := β₀)).mul hip)

/-- Local smoothness (`ContDiffAt ℂ r`) of `dualQRTInvariantJ1 α₀ β₀ α₁ β₁` on
`{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem contDiffAt_dualQRTInvariantJ1 (α₀ β₀ α₁ β₁ : ℂ) {r : ℕ∞ω} {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    ContDiffAt ℂ r (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q := by
  have hp (i : Fin 4) : ContDiffAt ℂ r (fun y : Fin 4 → ℂ ↦ y i) q :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).contDiff.contDiffAt
  have hi0 := contDiffAt_inv_comp (hp 0) hq₀
  have hi1 := contDiffAt_inv_comp (hp 1) hq₁
  have hip := contDiffAt_inv_comp ((hp 0).mul (hp 1)) (mul_ne_zero hq₀ hq₁)
  have h0sq := contDiffAt_inv_comp ((hp 0).pow 2) (pow_ne_zero 2 hq₀)
  have h1sq := contDiffAt_inv_comp ((hp 1).pow 2) (pow_ne_zero 2 hq₁)
  have h001 := contDiffAt_inv_comp (((hp 0).pow 2).mul (hp 1))
    (mul_ne_zero (pow_ne_zero 2 hq₀) hq₁)
  have h011 := contDiffAt_inv_comp ((hp 0).mul ((hp 1).pow 2))
    (mul_ne_zero hq₀ (pow_ne_zero 2 hq₁))
  have hc2 := (((contDiffAt_const (c := (1 : ℂ))).sub
    ((contDiffAt_const (c := α₀)).mul h0sq)).sub ((contDiffAt_const (c := β₀)).mul h001)).mul (hp 2)
  have hc3 := (((contDiffAt_const (c := (1 : ℂ))).sub
    ((contDiffAt_const (c := α₀)).mul h1sq)).sub ((contDiffAt_const (c := β₀)).mul h011)).mul (hp 3)
  have heq : dualQRTInvariantJ1 α₀ β₀ α₁ β₁ = fun y ↦
      ((1 - α₀ * (y 0 ^ 2)⁻¹ - β₀ * (y 0 ^ 2 * y 1)⁻¹) * y 2 +
        (1 - α₀ * (y 1 ^ 2)⁻¹ - β₀ * (y 0 * y 1 ^ 2)⁻¹) * y 3) +
      α₁ * ((y 0)⁻¹ + (y 1)⁻¹) + β₁ * (y 0 * y 1)⁻¹ := by
    ext y; simp [dualQRTInvariantJ1_apply, div_eq_mul_inv]
  rw [heq]
  exact ((hc2.add hc3).add ((contDiffAt_const (c := α₁)).mul (hi0.add hi1))).add
    ((contDiffAt_const (c := β₁)).mul hip)

/-- Explicit 4D complex gradient `∇J^{(0)}(q)` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem grad4D_dualQRTInvariantJ0 (α₀ β₀ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    grad4D (dualQRTInvariantJ0 α₀ β₀) q =
      ![1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1),
        1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2),
        0, 0] := by
  have hp0 := hasFDerivAt_proj4 0 q
  have hp1 := hasFDerivAt_proj4 1 q
  have hi0 := hasFDerivAt_inv_comp hp0 hq₀
  have hi1 := hasFDerivAt_inv_comp hp1 hq₁
  have hip := hasFDerivAt_inv_comp (hp0.mul hp1) (mul_ne_zero hq₀ hq₁)
  have hd : HasFDerivAt (dualQRTInvariantJ0 α₀ β₀) _ q :=
    (((hp0.add hp1).add ((hi0.add hi1).const_mul α₀)).add (hip.const_mul β₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [dualQRTInvariantJ0_apply])
  ext i
  rw [grad4D_apply, TauCeti.partialDeriv_apply, hd.fderiv]
  simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> simp <;> field_simp [hq₀, hq₁] <;> ring

/-- Explicit 4D complex gradient `∇J^{(1)}(q)` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem grad4D_dualQRTInvariantJ1 (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    grad4D (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q =
      ![(2 * α₀ * (q 0)⁻¹ ^ 3 + 2 * β₀ * (q 0)⁻¹ ^ 3 * (q 1)⁻¹) * q 2 +
          β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 3 -
          α₁ * (q 0)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹,
        β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 2 +
          (2 * α₀ * (q 1)⁻¹ ^ 3 + 2 * β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 3) * q 3 -
          α₁ * (q 1)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2,
        1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1),
        1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)] := by
  have hp (k : Fin 4) := hasFDerivAt_proj4 k q
  have hi0 := hasFDerivAt_inv_comp (hp 0) hq₀
  have hi1 := hasFDerivAt_inv_comp (hp 1) hq₁
  have hsq0 := hasFDerivAt_sq_inv_proj 0 hq₀
  have hsq1 := hasFDerivAt_sq_inv_proj 1 hq₁
  have hip := hasFDerivAt_inv_comp ((hp 0).mul (hp 1)) (mul_ne_zero hq₀ hq₁)
  have hc2 := (((hasFDerivAt_const (𝕜 := ℂ) 1 q).sub (hsq0.const_mul α₀)).sub
    ((hsq0.mul hi1).const_mul β₀)).mul (hp 2)
  have hc3 := (((hasFDerivAt_const (𝕜 := ℂ) 1 q).sub (hsq1.const_mul α₀)).sub
    ((hi0.mul hsq1).const_mul β₀)).mul (hp 3)
  have hd : HasFDerivAt (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) _ q :=
    (((hc2.add hc3).add ((hi0.add hi1).const_mul α₁)).add
      (hip.const_mul β₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [dualQRTInvariantJ1_apply, div_eq_mul_inv, inv_pow]; ring)
  ext i
  rw [grad4D_apply, TauCeti.partialDeriv_apply, hd.fderiv]
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
  fin_cases i <;> simp <;> field_simp [hq₀, hq₁] <;> ring

/-- Involution `{J^{(0)}, J^{(1)}}_ζ = 0` for EVERY `ζ ∈ ℂ` (`S5shadows.tex:1243`). -/
theorem dualPoissonBracket_dualQRTInvariant (ζ α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    dualPoissonBracket ζ (dualQRTInvariantJ0 α₀ β₀) (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q = 0 := by
  rw [dualPoissonBracket_eq_explicit, grad4D_dualQRTInvariantJ0 α₀ β₀ hq₀ hq₁,
    grad4D_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  change -(q 0 * q 1) *
        ((1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) * (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) -
          0 * _) +
      (q 0 * q 1) *
        ((1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) * (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)) -
          0 * _) +
      (q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2) *
        (0 * (1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) -
          0 * (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1))) = 0
  ring

/-- Functional independence characterization: on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`, the complex gradients
`∇J^{(0)}(q)` and `∇J^{(1)}(q)` are `ℂ`-linearly independent if and only if `(q 0, q 1)` is not a
critical point of the planar invariant `J^{(0)}`. -/
theorem linearIndependent_grad4D_dualQRTInvariant_iff (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    LinearIndependent ℂ
        ![grad4D (dualQRTInvariantJ0 α₀ β₀) q, grad4D (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q] ↔
      (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1),
       1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) ≠ (0, 0) := by
  rw [LinearIndependent.pair_iff, grad4D_dualQRTInvariantJ0 α₀ β₀ hq₀ hq₁,
    grad4D_dualQRTInvariantJ1 α₀ β₀ α₁ β₁ hq₀ hq₁]
  set A := 1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1)
  set B := 1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)
  constructor
  · intro hli hab
    have hA : A = 0 := (Prod.ext_iff.mp hab).1
    have hB : B = 0 := (Prod.ext_iff.mp hab).2
    have hz : (1 : ℂ) • ![A, B, 0, 0] + (0 : ℂ) •
        ![(2 * α₀ * (q 0)⁻¹ ^ 3 + 2 * β₀ * (q 0)⁻¹ ^ 3 * (q 1)⁻¹) * q 2 +
            β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 3 -
            α₁ * (q 0)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹,
          β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 2 +
            (2 * α₀ * (q 1)⁻¹ ^ 3 + 2 * β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 3) * q 3 -
            α₁ * (q 1)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2, A, B] = 0 := by
      ext i; fin_cases i <;> simp [hA, hB]
    exact one_ne_zero (hli 1 0 hz).1
  · intro hab s t hst
    have h2 : t * A = 0 := by
      have h := congrFun hst 2
      simpa using h
    have h3 : t * B = 0 := by
      have h := congrFun hst 3
      simpa using h
    have ht : t = 0 := by
      by_contra ht0
      exact hab (Prod.ext (mul_left_cancel₀ ht0 (h2.trans (mul_zero t).symm))
        (mul_left_cancel₀ ht0 (h3.trans (mul_zero t).symm)))
    have h0 : s * A = 0 := by
      have h := congrFun hst 0
      simpa [ht] using h
    have h1 : s * B = 0 := by
      have h := congrFun hst 1
      simpa [ht] using h
    have hs : s = 0 := by
      by_contra hs0
      exact hab (Prod.ext (mul_left_cancel₀ hs0 (h0.trans (mul_zero s).symm))
        (mul_left_cancel₀ hs0 (h1.trans (mul_zero s).symm)))
    exact ⟨hs, ht⟩

/-- **Theorem 6.2** (`\label{pbze}`, `S5shadows.tex:1208–1245`): Bundled 4D bi-Hamiltonian
Poisson invariance and Liouville integrability of `dualQRTMap4D α₀ β₀ α₁ β₁`. -/
theorem dualQRTMap4D_liouville_integrable (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0)
    (hreg : (1 - α₀ / q 0 ^ 2 - β₀ / (q 0 ^ 2 * q 1),
             1 - α₀ / q 1 ^ 2 - β₀ / (q 0 * q 1 ^ 2)) ≠ (0, 0)) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    (∀ ζ : ℂ,
        dualSymplecticMatrix ζ q * dualPoissonMatrix ζ q = 1 ∧
        (dualSymplecticMatrix ζ q).det ≠ 0 ∧
        extDeriv (dualSymplecticPencil ζ) q = 0 ∧
        (dualSymplecticPencil ζ (φ q)).compContinuousLinearMap (fderiv ℂ φ q) =
          dualSymplecticPencil ζ q ∧
        dualQRTJacobian α₀ β₀ α₁ β₁ q * dualPoissonMatrix ζ q *
          (dualQRTJacobian α₀ β₀ α₁ β₁ q)ᵀ = dualPoissonMatrix ζ (φ q) ∧
        dualPoissonBracket ζ (dualQRTInvariantJ0 α₀ β₀)
          (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q = 0) ∧
      dualQRTInvariantJ0 α₀ β₀ (φ q) = dualQRTInvariantJ0 α₀ β₀ q ∧
      dualQRTInvariantJ1 α₀ β₀ α₁ β₁ (φ q) = dualQRTInvariantJ1 α₀ β₀ α₁ β₁ q ∧
      LinearIndependent ℂ
        ![grad4D (dualQRTInvariantJ0 α₀ β₀) q, grad4D (dualQRTInvariantJ1 α₀ β₀ α₁ β₁) q] :=
  ⟨fun ζ ↦
    ⟨dualSymplecticMatrix_mul_dualPoissonMatrix ζ hq₀ hq₁,
     det_dualSymplecticMatrix_ne_zero ζ hq₀ hq₁,
     extDeriv_dualSymplecticPencil ζ hq₀ hq₁,
     dualSymplecticPencil_pullback_dualQRTMap4D ζ α₀ β₀ α₁ β₁ hq₀ hq₁ hden,
     dualQRTJacobian_mul_dualPoissonMatrix ζ α₀ β₀ α₁ β₁ hq₀ hq₁ hden,
     dualPoissonBracket_dualQRTInvariant ζ α₀ β₀ α₁ β₁ hq₀ hq₁⟩,
   dualQRTInvariantJ0_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁ hden,
   dualQRTInvariantJ1_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁ hden,
   (linearIndependent_grad4D_dualQRTInvariant_iff α₀ β₀ α₁ β₁ hq₀ hq₁).mpr hreg⟩

/-- Non-vacuity witness instantiating `dualQRTMap4D_liouville_integrable` on the distinct
Volterra pair `(w₂, w₃) = (1, 2)` of the classical `baseSomos5Seq` orbit (`α₀ = β₀ = 1`). -/
theorem dualQRTMap4D_liouville_integrable_witness (α₁ β₁ v₁ v₂ : ℂ) :
    let x : ℤ → ℂ := fun m ↦ (baseSomos5Seq m : ℂ)
    let q : Fin 4 → ℂ := ![volterraSub x 2, volterraSub x 3, v₁, v₂]
    q 0 = 1 ∧ q 1 = 2 ∧
      LinearIndependent ℂ
        ![grad4D (dualQRTInvariantJ0 1 1) q, grad4D (dualQRTInvariantJ1 1 1 α₁ β₁) q] ∧
      ∀ ζ : ℂ,
        dualPoissonBracket ζ (dualQRTInvariantJ0 1 1) (dualQRTInvariantJ1 1 1 α₁ β₁) q = 0 ∧
        dualQRTInvariantJ0 1 1 (dualQRTMap4D 1 1 α₁ β₁ q) = dualQRTInvariantJ0 1 1 q ∧
        dualQRTInvariantJ1 1 1 α₁ β₁ (dualQRTMap4D 1 1 α₁ β₁ q) =
          dualQRTInvariantJ1 1 1 α₁ β₁ q := by
  intro x q
  have hx1 : x 1 = 1 := by simp [x, baseSomos5Seq_def]
  have hx2 : x 2 = 1 := by simp [x, baseSomos5Seq_def]
  have hx3 : x 3 = 1 := by simp [x, baseSomos5Seq_def]
  have hx4 : x 4 = 1 := by simp [x, baseSomos5Seq_def]
  have hx5 : x 5 = 2 := by simp [x, baseSomos5Seq_def, baseSomos5Nat_five]
  have hq0 : q 0 = 1 := by
    change volterraSub x 2 = 1
    rw [volterraSub_apply, show (2 : ℤ) + 2 = 4 by ring, show (2 : ℤ) - 1 = 1 by ring,
      show (2 : ℤ) + 1 = 3 by ring, hx4, hx1, hx3, hx2, Ring.inverse_eq_inv]
    norm_num
  have hq1 : q 1 = 2 := by
    change volterraSub x 3 = 2
    rw [volterraSub_apply, show (3 : ℤ) + 2 = 5 by ring, show (3 : ℤ) - 1 = 2 by ring,
      show (3 : ℤ) + 1 = 4 by ring, hx5, hx2, hx4, hx3, Ring.inverse_eq_inv]
    norm_num
  have hq₀ : q 0 ≠ 0 := by rw [hq0]; norm_num
  have hq₁ : q 1 ≠ 0 := by rw [hq1]; norm_num
  have hden : (1 : ℂ) * q 1 + 1 ≠ 0 := by rw [hq1]; norm_num
  have hreg : (1 - (1 : ℂ) / q 0 ^ 2 - 1 / (q 0 ^ 2 * q 1),
      1 - (1 : ℂ) / q 1 ^ 2 - 1 / (q 0 * q 1 ^ 2)) ≠ (0, 0) := by
    rw [hq0, hq1]; norm_num
  have hmain := dualQRTMap4D_liouville_integrable 1 1 α₁ β₁ hq₀ hq₁ hden hreg
  exact ⟨hq0, hq1, hmain.2.2.2, fun ζ ↦ ⟨(hmain.1 ζ).2.2.2.2.2, hmain.2.1, hmain.2.2.1⟩⟩

end Papers.arxiv_2409_00406

end
