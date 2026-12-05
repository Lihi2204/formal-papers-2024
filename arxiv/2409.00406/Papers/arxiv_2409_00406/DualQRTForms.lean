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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extended 4D Symplectic Forms and Dual QRT Pullback

Formalization under standard Lean axioms of the extended 4D differential 2-forms `ω^{(0)}`,
`ω^{(1)}` and symplectic pencil `ω_ζ = ζ ω^{(0)} + ω^{(1)}` (`ζ ∈ ℂ`), their `DualNumber ℂ`
wedge decomposition, closedness, and pullback invariance under `dualQRTMap4D` from Section 6 of
Harrow and Hone, *Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `dualSymplecticForm0`, `dualSymplecticForm1`, `dualSymplecticPencil`: the extended 4D
  differential 2-forms `ω^{(0)}`, `ω^{(1)}` and pencil `ω_ζ = ζ ω^{(0)} + ω^{(1)}`.
* `dualSymplecticForm_dualNumber_wedge`: `DualNumber ℂ` wedge decomposition.
* `extDeriv_dualSymplecticForm0`, `extDeriv_dualSymplecticForm1`, `extDeriv_dualSymplecticPencil`:
  closedness `dω^{(0)} = 0`, `dω^{(1)} = 0`, and `dω_ζ = 0` for all `ζ ∈ ℂ`.
* `dualQRTJacobian`, `fderiv_dualQRTMap4D_eq_mulVec`, `differentiableAt_dualQRTMap4D`: explicit
  `4 × 4` complex Jacobian matrix and Fréchet derivative of `dualQRTMap4D`.
* `dualSymplecticForm0_pullback_dualQRTMap4D`, `dualSymplecticForm1_pullback_dualQRTMap4D`,
  `dualSymplecticPencil_pullback_dualQRTMap4D`: pullback invariance `φ_{dual}^*(ω_ζ) = ω_ζ`.

## Source correspondence

* `S5shadows.tex` `\label{bigom}` (`S5shadows.tex:1175–1207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt Matrix
open scoped Matrix Topology

private lemma hasFDerivAt_proj4 (i : Fin 4) (x : Fin 4 → ℂ) :
    HasFDerivAt (fun y : Fin 4 → ℂ ↦ y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt

private lemma hasFDerivAt_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (c : ℂ) :
    HasFDerivAt (fun y ↦ f y * c) (c • f') x := by
  simpa only [mul_comm c] using hf.const_mul c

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

/-- Even (`ε⁰`) 4D differential 2-form `ω^{(0)} = (dw₁ ∧ dw₂) / (w₁ w₂)` in coordinates
`q = ![w₁, w₂, v₁, v₂]`. -/
noncomputable def dualSymplecticForm0 (q : Fin 4 → ℂ) : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  (q 0 * q 1)⁻¹ • coordWedge2 0 1

theorem dualSymplecticForm0_def (q : Fin 4 → ℂ) :
    dualSymplecticForm0 q = (q 0 * q 1)⁻¹ • coordWedge2 0 1 := by rfl

@[simp, grind =]
theorem dualSymplecticForm0_apply (q : Fin 4 → ℂ) (u : Fin 2 → (Fin 4 → ℂ)) :
    dualSymplecticForm0 q u = (q 0 * q 1)⁻¹ * (u 0 0 * u 1 1 - u 1 0 * u 0 1) := by
  simp [dualSymplecticForm0_def]

/-- Odd (`ε¹`) 4D differential 2-form
`ω^{(1)} = -(v₁/w₁ + v₂/w₂) ω^{(0)} + (w₁ w₂)⁻¹ (dv₁ ∧ dw₂ + dw₁ ∧ dv₂)`. -/
noncomputable def dualSymplecticForm1 (q : Fin 4 → ℂ) : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  -((q 2 / q 0 + q 3 / q 1) * (q 0 * q 1)⁻¹) • coordWedge2 0 1 +
    (q 0 * q 1)⁻¹ • (coordWedge2 2 1 + coordWedge2 0 3)

theorem dualSymplecticForm1_def (q : Fin 4 → ℂ) :
    dualSymplecticForm1 q =
      -((q 2 / q 0 + q 3 / q 1) * (q 0 * q 1)⁻¹) • coordWedge2 0 1 +
        (q 0 * q 1)⁻¹ • (coordWedge2 2 1 + coordWedge2 0 3) := by rfl

@[simp, grind =]
theorem dualSymplecticForm1_apply (q : Fin 4 → ℂ) (u : Fin 2 → (Fin 4 → ℂ)) :
    dualSymplecticForm1 q u =
      -((q 2 / q 0 + q 3 / q 1) * (q 0 * q 1)⁻¹) * (u 0 0 * u 1 1 - u 1 0 * u 0 1) +
        (q 0 * q 1)⁻¹ * ((u 0 2 * u 1 1 - u 1 2 * u 0 1) + (u 0 0 * u 1 3 - u 1 0 * u 0 3)) := by
  simp [dualSymplecticForm1_def]
  ring

/-- Symplectic 2-form pencil `ω_ζ = ζ ω^{(0)} + ω^{(1)}` (`ζ ∈ ℂ`). -/
noncomputable def dualSymplecticPencil (ζ : ℂ) (q : Fin 4 → ℂ) :
    (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  ζ • dualSymplecticForm0 q + dualSymplecticForm1 q

theorem dualSymplecticPencil_def (ζ : ℂ) (q : Fin 4 → ℂ) :
    dualSymplecticPencil ζ q = ζ • dualSymplecticForm0 q + dualSymplecticForm1 q := by rfl

@[simp, grind =]
theorem dualSymplecticPencil_apply (ζ : ℂ) (q : Fin 4 → ℂ) (u : Fin 2 → (Fin 4 → ℂ)) :
    dualSymplecticPencil ζ q u =
      ζ * dualSymplecticForm0 q u + dualSymplecticForm1 q u := by
  simp [dualSymplecticPencil_def]

/-- Algebraic `DualNumber ℂ` wedge decomposition: for `W₁ = w₁ + ε v₁`,
`W₂ = w₂ + ε v₂` (`w₁, w₂ ≠ 0`) and dual tangent vectors `U = (u₀ + ε u₂, u₁ + ε u₃)`,
`U' = (u'₀ + ε u'₂, u'₁ + ε u'₃)`, the dual 2-form `(W₁ W₂)⁻¹ (U₁ U'₂ - U₂ U'₁)` decomposes into
`dualSymplecticForm0` (`ε⁰`) and `dualSymplecticForm1` (`ε¹`). -/
theorem dualSymplecticForm_dualNumber_wedge {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0)
    (u u' : Fin 4 → ℂ) :
    let W₁ : DualNumber ℂ := inl (q 0) + inr (q 2)
    let W₂ : DualNumber ℂ := inl (q 1) + inr (q 3)
    let U₁ : DualNumber ℂ := inl (u 0) + inr (u 2)
    let U₂ : DualNumber ℂ := inl (u 1) + inr (u 3)
    let U'₁ : DualNumber ℂ := inl (u' 0) + inr (u' 2)
    let U'₂ : DualNumber ℂ := inl (u' 1) + inr (u' 3)
    Ring.inverse (W₁ * W₂) * (U₁ * U'₂ - U₂ * U'₁) =
      inl (dualSymplecticForm0 q ![u, u']) + inr (dualSymplecticForm1 q ![u, u']) := by
  intro W₁ W₂ U₁ U₂ U'₁ U'₂
  have hprod : (W₁ * W₂).fst = q 0 * q 1 := by simp [W₁, W₂]
  obtain ⟨_, hifst, hisnd⟩ := dualNumber_inv_parts (W₁ * W₂) (hprod ▸ mul_ne_zero hq₀ hq₁)
  rw [hprod] at hifst hisnd
  ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, hifst, dualSymplecticForm0_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, U₁, U₂, U'₁, U'₂]
    ring
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, hifst, hisnd, dualSymplecticForm1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, W₁, W₂, U₁, U₂, U'₁, U'₂]
    field_simp [hq₀, hq₁]
    ring

private lemma differentiableAt_dualSymplecticForm0 {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0)
    (hq₁ : q 1 ≠ 0) : DifferentiableAt ℂ dualSymplecticForm0 q := by
  have hc : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ (y 0 * y 1)⁻¹) q :=
    ((differentiableAt_apply 0 q).mul (differentiableAt_apply 1 q)).inv (mul_ne_zero hq₀ hq₁)
  exact hc.smul (differentiableAt_const (coordWedge2 0 1))

private lemma differentiableAt_dualSymplecticForm1 {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0)
    (hq₁ : q 1 ≠ 0) : DifferentiableAt ℂ dualSymplecticForm1 q := by
  have hp0 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ y 0) q := differentiableAt_apply 0 q
  have hp1 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ y 1) q := differentiableAt_apply 1 q
  have hp2 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ y 2) q := differentiableAt_apply 2 q
  have hp3 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ y 3) q := differentiableAt_apply 3 q
  have hinv : DifferentiableAt ℂ (fun y : Fin 4 → ℂ ↦ (y 0 * y 1)⁻¹) q :=
    (hp0.mul hp1).inv (mul_ne_zero hq₀ hq₁)
  have hc1 : DifferentiableAt ℂ
      (fun y : Fin 4 → ℂ ↦ -((y 2 / y 0 + y 3 / y 1) * (y 0 * y 1)⁻¹)) q := by
    simp only [div_eq_mul_inv]
    exact (((hp2.mul (hp0.inv hq₀)).add (hp3.mul (hp1.inv hq₁))).mul hinv).neg
  exact (hc1.smul (differentiableAt_const (coordWedge2 0 1))).add
    (hinv.smul (differentiableAt_const (coordWedge2 2 1 + coordWedge2 0 3)))

/-- Closedness (`dω^{(0)} = 0`) of `dualSymplecticForm0` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem extDeriv_dualSymplecticForm0 {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    extDeriv dualSymplecticForm0 q = 0 := by
  ext v
  change extDeriv dualSymplecticForm0 q v = 0
  rw [extDeriv_apply (differentiableAt_dualSymplecticForm0 hq₀ hq₁) v]
  have hfd (u : Fin 2 → (Fin 4 → ℂ)) (δ : Fin 4 → ℂ) :
      fderiv ℂ (fun y ↦ dualSymplecticForm0 y u) q δ =
        -((q 0 * q 1) ^ 2)⁻¹ * (q 0 * δ 1 + δ 0 * q 1) * (u 0 0 * u 1 1 - u 1 0 * u 0 1) := by
    have h := hasFDerivAt_mul_const
      (hasFDerivAt_inv_comp ((hasFDerivAt_proj4 0 q).mul (hasFDerivAt_proj4 1 q))
        (mul_ne_zero hq₀ hq₁))
      (u 0 0 * u 1 1 - u 1 0 * u 0 1)
    have h' : HasFDerivAt (fun y ↦ dualSymplecticForm0 y u) _ q :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ dualSymplecticForm0_apply y u)
    rw [h'.fderiv]
    simp only [smul_apply, add_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [Fin.sum_univ_three, hfd, hfd, hfd]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℤ) ^ 2 = 1 by decide, one_smul, neg_one_smul, Fin.removeNth_apply]
  change -((q 0 * q 1) ^ 2)⁻¹ * (q 0 * v 0 1 + v 0 0 * q 1) * (v 1 0 * v 2 1 - v 2 0 * v 1 1) +
      -(-((q 0 * q 1) ^ 2)⁻¹ * (q 0 * v 1 1 + v 1 0 * q 1) * (v 0 0 * v 2 1 - v 2 0 * v 0 1)) +
      -((q 0 * q 1) ^ 2)⁻¹ * (q 0 * v 2 1 + v 2 0 * q 1) * (v 0 0 * v 1 1 - v 1 0 * v 0 1) = 0
  ring

/-- Closedness (`dω^{(1)} = 0`) of `dualSymplecticForm1` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem extDeriv_dualSymplecticForm1 {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    extDeriv dualSymplecticForm1 q = 0 := by
  ext v
  change extDeriv dualSymplecticForm1 q v = 0
  rw [extDeriv_apply (differentiableAt_dualSymplecticForm1 hq₀ hq₁) v]
  have hfd (u : Fin 2 → (Fin 4 → ℂ)) (δ : Fin 4 → ℂ) :
      fderiv ℂ (fun y ↦ dualSymplecticForm1 y u) q δ =
        (-(((δ 2 * (q 0)⁻¹ + q 2 * (-(q 0 ^ 2)⁻¹ * δ 0)) +
            (δ 3 * (q 1)⁻¹ + q 3 * (-(q 1 ^ 2)⁻¹ * δ 1))) * (q 0 * q 1)⁻¹ +
          (q 2 * (q 0)⁻¹ + q 3 * (q 1)⁻¹) * (-(q 0 * q 1) ^ 2)⁻¹ * (q 0 * δ 1 + δ 0 * q 1))) *
          (u 0 0 * u 1 1 - u 1 0 * u 0 1) +
        (-(q 0 * q 1) ^ 2)⁻¹ * (q 0 * δ 1 + δ 0 * q 1) *
          ((u 0 2 * u 1 1 - u 1 2 * u 0 1) + (u 0 0 * u 1 3 - u 1 0 * u 0 3)) := by
    have hi0 := hasFDerivAt_inv_comp (hasFDerivAt_proj4 0 q) hq₀
    have hi1 := hasFDerivAt_inv_comp (hasFDerivAt_proj4 1 q) hq₁
    have hip := hasFDerivAt_inv_comp ((hasFDerivAt_proj4 0 q).mul (hasFDerivAt_proj4 1 q))
      (mul_ne_zero hq₀ hq₁)
    have hq20 := (hasFDerivAt_proj4 2 q).mul hi0
    have hq31 := (hasFDerivAt_proj4 3 q).mul hi1
    have hterm1 := hasFDerivAt_mul_const (((hq20.add hq31).mul hip).neg)
      (u 0 0 * u 1 1 - u 1 0 * u 0 1)
    have hterm2 := hasFDerivAt_mul_const hip
      ((u 0 2 * u 1 1 - u 1 2 * u 0 1) + (u 0 0 * u 1 3 - u 1 0 * u 0 3))
    have hall : HasFDerivAt (fun y ↦ dualSymplecticForm1 y u) _ q :=
      (hterm1.add hterm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [dualSymplecticForm1_apply, div_eq_mul_inv])
    rw [hall.fderiv]
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.add_apply, Pi.mul_apply]
    ring
  rw [Fin.sum_univ_three, hfd, hfd, hfd]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℤ) ^ 2 = 1 by decide, one_smul, neg_one_smul, Fin.removeNth_apply]
  have hs00 : (0 : Fin 3).succAbove 0 = 1 := rfl; have hs01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  have hs10 : (1 : Fin 3).succAbove 0 = 0 := rfl; have hs11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have hs20 : (2 : Fin 3).succAbove 0 = 0 := rfl; have hs21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  simp only [hs00, hs01, hs10, hs11, hs20, hs21]
  field_simp [hq₀, hq₁]
  ring

/-- Closedness (`dω_ζ = 0`) of the entire symplectic pencil `dualSymplecticPencil ζ` (`ζ ∈ ℂ`)
on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem extDeriv_dualSymplecticPencil (ζ : ℂ) {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    extDeriv (dualSymplecticPencil ζ) q = 0 := by
  have heq : dualSymplecticPencil ζ = ζ • dualSymplecticForm0 + dualSymplecticForm1 := rfl
  rw [heq, extDeriv_add ((differentiableAt_dualSymplecticForm0 hq₀ hq₁).const_smul ζ)
    (differentiableAt_dualSymplecticForm1 hq₀ hq₁),
    extDeriv_smul, extDeriv_dualSymplecticForm0 hq₀ hq₁,
    extDeriv_dualSymplecticForm1 hq₀ hq₁, smul_zero, add_zero]

/-- Explicit `4 × 4` complex Jacobian matrix of `dualQRTMap4D α₀ β₀ α₁ β₁` on the open locus
`q 0 ≠ 0 ∧ q 1 ≠ 0`. -/
noncomputable def dualQRTJacobian (α₀ β₀ α₁ β₁ : ℂ) (q : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let w₁ := q 0
  let w₂ := q 1
  let v₁ := q 2
  let v₂ := q 3
  let dw₃0 := -(α₀ * w₁⁻¹ ^ 2 + β₀ * w₁⁻¹ ^ 2 * w₂⁻¹)
  let dw₃1 := -β₀ * w₁⁻¹ * w₂⁻¹ ^ 2
  let dv₃0 := 2 * w₁⁻¹ ^ 3 * (α₀ + β₀ * w₂⁻¹) * v₁ + β₀ * w₁⁻¹ ^ 2 * w₂⁻¹ ^ 2 * v₂ -
    α₁ * w₁⁻¹ ^ 2 - β₁ * w₁⁻¹ ^ 2 * w₂⁻¹
  let dv₃1 := β₀ * w₁⁻¹ ^ 2 * w₂⁻¹ ^ 2 * v₁ + 2 * β₀ * w₁⁻¹ * w₂⁻¹ ^ 3 * v₂ -
    β₁ * w₁⁻¹ * w₂⁻¹ ^ 2
  !![0, 1, 0, 0;
     dw₃0, dw₃1, 0, 0;
     0, 0, 0, 1;
     dv₃0, dv₃1, dw₃0, dw₃1]

theorem dualQRTJacobian_def (α₀ β₀ α₁ β₁ : ℂ) (q : Fin 4 → ℂ) :
    dualQRTJacobian α₀ β₀ α₁ β₁ q =
      let w₁ := q 0
      let w₂ := q 1
      let v₁ := q 2
      let v₂ := q 3
      let dw₃0 := -(α₀ * w₁⁻¹ ^ 2 + β₀ * w₁⁻¹ ^ 2 * w₂⁻¹)
      let dw₃1 := -β₀ * w₁⁻¹ * w₂⁻¹ ^ 2
      let dv₃0 := 2 * w₁⁻¹ ^ 3 * (α₀ + β₀ * w₂⁻¹) * v₁ + β₀ * w₁⁻¹ ^ 2 * w₂⁻¹ ^ 2 * v₂ -
        α₁ * w₁⁻¹ ^ 2 - β₁ * w₁⁻¹ ^ 2 * w₂⁻¹
      let dv₃1 := β₀ * w₁⁻¹ ^ 2 * w₂⁻¹ ^ 2 * v₁ + 2 * β₀ * w₁⁻¹ * w₂⁻¹ ^ 3 * v₂ -
        β₁ * w₁⁻¹ * w₂⁻¹ ^ 2
      !![0, 1, 0, 0;
         dw₃0, dw₃1, 0, 0;
         0, 0, 0, 1;
         dv₃0, dv₃1, dw₃0, dw₃1] := by rfl

private noncomputable def matrixCLM4D (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 4, M i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) j

private lemma matrixCLM4D_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (δ : Fin 4 → ℂ) :
    matrixCLM4D M δ = M *ᵥ δ := by
  ext i
  simp [matrixCLM4D, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    HasFDerivAt (dualQRTMap4D α₀ β₀ α₁ β₁) (matrixCLM4D (dualQRTJacobian α₀ β₀ α₁ β₁ q)) q := by
  have hopen : IsOpen {y : Fin 4 → ℂ | y 0 ≠ 0 ∧ y 1 ≠ 0} :=
    (isOpen_ne.preimage (continuous_apply 0)).inter (isOpen_ne.preimage (continuous_apply 1))
  have hmem : {y : Fin 4 → ℂ | y 0 ≠ 0 ∧ y 1 ≠ 0} ∈ 𝓝 q := hopen.mem_nhds ⟨hq₀, hq₁⟩
  let g : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun y ↦
    ![y 1,
      α₀ * (y 0)⁻¹ + β₀ * ((y 0)⁻¹ * (y 1)⁻¹),
      y 3,
      -((y 0)⁻¹ ^ 2 * (α₀ + β₀ * (y 1)⁻¹) * y 2) -
        β₀ * ((y 0)⁻¹ * (y 1)⁻¹ ^ 2 * y 3) +
        α₁ * (y 0)⁻¹ + β₁ * ((y 0)⁻¹ * (y 1)⁻¹)]
  have hev : dualQRTMap4D α₀ β₀ α₁ β₁ =ᶠ[𝓝 q] g := by
    filter_upwards [hmem] with y ⟨hy₀, hy₁⟩
    ext i
    fin_cases i
    · change dualQRTMap4D α₀ β₀ α₁ β₁ y 0 = g y 0; simp [g]
    · change dualQRTMap4D α₀ β₀ α₁ β₁ y 1 = g y 1
      have hg1 : g y 1 = α₀ * (y 0)⁻¹ + β₀ * ((y 0)⁻¹ * (y 1)⁻¹) := rfl
      rw [dualQRTMap4D_apply_one, hg1, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
      field_simp [hy₀, hy₁]
    · change dualQRTMap4D α₀ β₀ α₁ β₁ y 2 = g y 2; simp [g]
    · change dualQRTMap4D α₀ β₀ α₁ β₁ y 3 = g y 3
      have hg3 : g y 3 = -((y 0)⁻¹ ^ 2 * (α₀ + β₀ * (y 1)⁻¹) * y 2) -
          β₀ * ((y 0)⁻¹ * (y 1)⁻¹ ^ 2 * y 3) +
          α₁ * (y 0)⁻¹ + β₁ * ((y 0)⁻¹ * (y 1)⁻¹) := rfl
      rw [dualQRTMap4D_apply_three, hg3, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
      field_simp [hy₀, hy₁]; ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  dsimp only [matrixCLM4D]
  rw [hasFDerivAt_pi (𝕜 := ℂ)]
  intro i
  have hi0 := hasFDerivAt_inv_comp (hasFDerivAt_proj4 0 q) hq₀
  have hi1 := hasFDerivAt_inv_comp (hasFDerivAt_proj4 1 q) hq₁
  have hsq0 := hasFDerivAt_sq_inv_proj 0 hq₀
  have hsq1 := hasFDerivAt_sq_inv_proj 1 hq₁
  fin_cases i
  · change HasFDerivAt (fun y ↦ g y 0)
      (∑ j : Fin 4, dualQRTJacobian α₀ β₀ α₁ β₁ q 0 j • _) q
    refine (hasFDerivAt_proj4 1 q).congr_fderiv ?_
    ext v; rw [sum_apply, Fin.sum_univ_four]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hj0 : dualQRTJacobian α₀ β₀ α₁ β₁ q 0 0 = 0 := rfl
    have hj1 : dualQRTJacobian α₀ β₀ α₁ β₁ q 0 1 = 1 := rfl
    have hj2 : dualQRTJacobian α₀ β₀ α₁ β₁ q 0 2 = 0 := rfl
    have hj3 : dualQRTJacobian α₀ β₀ α₁ β₁ q 0 3 = 0 := rfl
    rw [hj0, hj1, hj2, hj3]; ring
  · change HasFDerivAt (fun y ↦ g y 1)
      (∑ j : Fin 4, dualQRTJacobian α₀ β₀ α₁ β₁ q 1 j • _) q
    have h1 : HasFDerivAt (fun y ↦ g y 1) _ q :=
      (hi0.const_mul α₀).add ((hi0.mul hi1).const_mul β₀)
    refine h1.congr_fderiv ?_
    ext v; rw [sum_apply, Fin.sum_univ_four]
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hj0 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 0 =
        -(α₀ * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹) := rfl
    have hj1 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 1 = -β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2 := rfl
    have hj2 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 2 = 0 := rfl
    have hj3 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 3 = 0 := rfl
    rw [hj0, hj1, hj2, hj3]; field_simp [hq₀, hq₁]; ring
  · change HasFDerivAt (fun y ↦ g y 2)
      (∑ j : Fin 4, dualQRTJacobian α₀ β₀ α₁ β₁ q 2 j • _) q
    refine (hasFDerivAt_proj4 3 q).congr_fderiv ?_
    ext v; rw [sum_apply, Fin.sum_univ_four]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hj0 : dualQRTJacobian α₀ β₀ α₁ β₁ q 2 0 = 0 := rfl
    have hj1 : dualQRTJacobian α₀ β₀ α₁ β₁ q 2 1 = 0 := rfl
    have hj2 : dualQRTJacobian α₀ β₀ α₁ β₁ q 2 2 = 0 := rfl
    have hj3 : dualQRTJacobian α₀ β₀ α₁ β₁ q 2 3 = 1 := rfl
    rw [hj0, hj1, hj2, hj3]; ring
  · change HasFDerivAt (fun y ↦ g y 3)
      (∑ j : Fin 4, dualQRTJacobian α₀ β₀ α₁ β₁ q 3 j • _) q
    have ht1 := ((hsq0.mul ((hasFDerivAt_const (𝕜 := ℂ) α₀ q).add (hi1.const_mul β₀))).mul
      (hasFDerivAt_proj4 2 q)).neg
    have ht2 := ((hi0.mul hsq1).mul (hasFDerivAt_proj4 3 q)).const_mul β₀
    have ht3 := (hi0.const_mul α₁).add ((hi0.mul hi1).const_mul β₁)
    have h3 : HasFDerivAt (fun y ↦ g y 3) _ q :=
      ((ht1.sub ht2).add ht3).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [g]; ring)
    refine h3.congr_fderiv ?_
    ext v; rw [sum_apply, Fin.sum_univ_four]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, zero_apply, Pi.add_apply, Pi.mul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hj0 : dualQRTJacobian α₀ β₀ α₁ β₁ q 3 0 =
        2 * (q 0)⁻¹ ^ 3 * (α₀ + β₀ * (q 1)⁻¹) * q 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 3 -
          α₁ * (q 0)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ := rfl
    have hj1 : dualQRTJacobian α₀ β₀ α₁ β₁ q 3 1 =
        β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 2 + 2 * β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 3 * q 3 -
          β₁ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2 := rfl
    have hj2 : dualQRTJacobian α₀ β₀ α₁ β₁ q 3 2 =
        -(α₀ * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹) := rfl
    have hj3 : dualQRTJacobian α₀ β₀ α₁ β₁ q 3 3 = -β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2 := rfl
    rw [hj0, hj1, hj2, hj3]; field_simp [hq₀, hq₁]; ring

/-- Differentiability of `dualQRTMap4D α₀ β₀ α₁ β₁` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem differentiableAt_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    DifferentiableAt ℂ (dualQRTMap4D α₀ β₀ α₁ β₁) q :=
  (hasFDerivAt_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁).differentiableAt

/-- The Fréchet derivative of `dualQRTMap4D α₀ β₀ α₁ β₁` at `q` (`q 0 ≠ 0`, `q 1 ≠ 0`) acts as
matrix-vector multiplication by `dualQRTJacobian α₀ β₀ α₁ β₁ q`. -/
theorem fderiv_dualQRTMap4D_eq_mulVec (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (δ : Fin 4 → ℂ) :
    fderiv ℂ (dualQRTMap4D α₀ β₀ α₁ β₁) q δ = dualQRTJacobian α₀ β₀ α₁ β₁ q *ᵥ δ := by
  rw [(hasFDerivAt_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁).fderiv, matrixCLM4D_apply]

private lemma dualQRTJacobian_dualNumber_pushforward (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (u : Fin 4 → ℂ) :
    let W₁ : DualNumber ℂ := inl (q 0) + inr (q 2)
    let W₂ : DualNumber ℂ := inl (q 1) + inr (q 3)
    let α : DualNumber ℂ := inl α₀ + inr α₁
    let β : DualNumber ℂ := inl β₀ + inr β₁
    let U₁ : DualNumber ℂ := inl (u 0) + inr (u 2)
    let U₂ : DualNumber ℂ := inl (u 1) + inr (u 3)
    let u' := dualQRTJacobian α₀ β₀ α₁ β₁ q *ᵥ u
    inl (u' 0) + inr (u' 2) = U₂ ∧
      inl (u' 1) + inr (u' 3) =
        -(Ring.inverse W₁ ^ 2 * (α + β * Ring.inverse W₂)) * U₁ -
          β * Ring.inverse W₁ * Ring.inverse W₂ ^ 2 * U₂ := by
  intro W₁ W₂ α β U₁ U₂ u'
  obtain ⟨_, hi1_fst, hi1_snd⟩ := dualNumber_inv_parts W₁ (by simpa [W₁] using hq₀)
  obtain ⟨_, hi2_fst, hi2_snd⟩ := dualNumber_inv_parts W₂ (by simpa [W₂] using hq₁)
  have hw1f : W₁.fst = q 0 := by simp [W₁]
  have hw1s : W₁.snd = q 2 := by simp [W₁]
  have hw2f : W₂.fst = q 1 := by simp [W₂]
  have hw2s : W₂.snd = q 3 := by simp [W₂]
  rw [hw1f] at hi1_fst; rw [hw1f, hw1s] at hi1_snd
  rw [hw2f] at hi2_fst; rw [hw2f, hw2s] at hi2_snd
  have hu'0 : u' 0 = u 1 := by
    dsimp [u']; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change 0 * u 0 + 1 * u 1 + 0 * u 2 + 0 * u 3 = u 1; ring
  have hu'2 : u' 2 = u 3 := by
    dsimp [u']; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change 0 * u 0 + 0 * u 1 + 0 * u 2 + 1 * u 3 = u 3; ring
  have hu'1 : u' 1 = -(α₀ * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹) * u 0 +
      (-β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2) * u 1 := by
    dsimp [u']; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h0 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 0 =
        -(α₀ * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹) := rfl
    have h1 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 1 = -β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2 := rfl
    have h2 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 2 = 0 := rfl
    have h3 : dualQRTJacobian α₀ β₀ α₁ β₁ q 1 3 = 0 := rfl
    rw [h0, h1, h2, h3]; ring
  have hu'3 : u' 3 =
      (2 * (q 0)⁻¹ ^ 3 * (α₀ + β₀ * (q 1)⁻¹) * q 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 3 -
          α₁ * (q 0)⁻¹ ^ 2 - β₁ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹) * u 0 +
        (β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹ ^ 2 * q 2 + 2 * β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 3 * q 3 -
          β₁ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2) * u 1 +
        (-(α₀ * (q 0)⁻¹ ^ 2 + β₀ * (q 0)⁻¹ ^ 2 * (q 1)⁻¹)) * u 2 +
        (-β₀ * (q 0)⁻¹ * (q 1)⁻¹ ^ 2) * u 3 := by
    dsimp [u']; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rfl
  refine ⟨by rw [hu'0, hu'2], ?_⟩
  rw [sq (Ring.inverse W₁), sq (Ring.inverse W₂)]
  ext
  · simp only [hu'1, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      hi1_fst, hi2_fst, α, β, U₁, U₂]
    ring
  · simp only [hu'3, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_neg, DualNumber.snd_mul,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, hi1_fst, hi1_snd,
      hi2_fst, hi2_snd, α, β, U₁, U₂]
    ring

private lemma dualSymplecticForm_pullback_dualNumber_eq (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) (u w : Fin 4 → ℂ) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    inl (dualSymplecticForm0 (φ q) ![fderiv ℂ φ q u, fderiv ℂ φ q w]) +
        inr (dualSymplecticForm1 (φ q) ![fderiv ℂ φ q u, fderiv ℂ φ q w]) =
      inl (dualSymplecticForm0 q ![u, w]) + inr (dualSymplecticForm1 q ![u, w]) := by
  intro φ
  have hφ0 : φ q 0 ≠ 0 := by simpa [φ] using hq₁
  have hφ1 : φ q 1 ≠ 0 := by
    simp only [φ, dualQRTMap4D_apply_one, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hq₀) (inv_ne_zero hq₁)) hden
  rw [← dualSymplecticForm_dualNumber_wedge hφ0 hφ1, ← dualSymplecticForm_dualNumber_wedge hq₀ hq₁,
    fderiv_dualQRTMap4D_eq_mulVec α₀ β₀ α₁ β₁ hq₀ hq₁ u,
    fderiv_dualQRTMap4D_eq_mulVec α₀ β₀ α₁ β₁ hq₀ hq₁ w]
  set W₁ : DualNumber ℂ := inl (q 0) + inr (q 2)
  set W₂ : DualNumber ℂ := inl (q 1) + inr (q 3)
  set α : DualNumber ℂ := inl α₀ + inr α₁
  set β : DualNumber ℂ := inl β₀ + inr β₁
  set W'₁ : DualNumber ℂ := inl (φ q 0) + inr (φ q 2)
  set W'₂ : DualNumber ℂ := inl (φ q 1) + inr (φ q 3)
  have hmap := somos5QRTMap_dualNumber_eq_dualQRTMap4D α₀ β₀ α₁ β₁ q
    (isUnit_iff_ne_zero.mpr hq₀) (isUnit_iff_ne_zero.mpr hq₁)
  have hW'₁ : W'₁ = W₂ := by
    simpa only [somos5QRTMap_fst] using (Prod.ext_iff.mp hmap).1.symm
  have hW'₂ : W'₂ = Ring.inverse W₁ * (α + β * Ring.inverse W₂) := by
    simpa only [somos5QRTMap_snd] using (Prod.ext_iff.mp hmap).2.symm
  obtain ⟨hu1, hu2⟩ := dualQRTJacobian_dualNumber_pushforward α₀ β₀ α₁ β₁ hq₀ hq₁ u
  obtain ⟨hw1, hw2⟩ := dualQRTJacobian_dualNumber_pushforward α₀ β₀ α₁ β₁ hq₀ hq₁ w
  rw [hu1, hu2, hw1, hw2, hW'₁]
  obtain ⟨huW₁, _, _⟩ := dualNumber_inv_parts W₁ (by simpa [W₁] using hq₀)
  obtain ⟨huW₂, _, _⟩ := dualNumber_inv_parts W₂ (by simpa [W₂] using hq₁)
  obtain ⟨huW'₂, _, _⟩ := dualNumber_inv_parts W'₂ (by simpa [W'₂] using hφ1)
  have hkey : Ring.inverse W₁ ^ 2 * (α + β * Ring.inverse W₂) = Ring.inverse W₁ * W'₂ := by
    rw [hW'₂]; ring
  rw [hkey]
  apply ((huW₂.mul huW'₂).mul (huW₁.mul huW₂)).mul_right_cancel
  have hc1 : Ring.inverse (W₂ * W'₂) * (W₂ * W'₂) = 1 :=
    Ring.inverse_mul_cancel _ (huW₂.mul huW'₂)
  have hc2 : Ring.inverse (W₁ * W₂) * (W₁ * W₂) = 1 :=
    Ring.inverse_mul_cancel _ (huW₁.mul huW₂)
  have hc3 : Ring.inverse W₁ * W₁ = 1 := Ring.inverse_mul_cancel _ huW₁
  set U₁ : DualNumber ℂ := inl (u 0) + inr (u 2)
  set U₂ : DualNumber ℂ := inl (u 1) + inr (u 3)
  set V₁ : DualNumber ℂ := inl (w 0) + inr (w 2)
  set V₂ : DualNumber ℂ := inl (w 1) + inr (w 3)
  calc
    Ring.inverse (W₂ * W'₂) *
        (U₂ * (-(Ring.inverse W₁ * W'₂) * V₁ - β * Ring.inverse W₁ * Ring.inverse W₂ ^ 2 * V₂) -
          (-(Ring.inverse W₁ * W'₂) * U₁ - β * Ring.inverse W₁ * Ring.inverse W₂ ^ 2 * U₂) * V₂) *
        (W₂ * W'₂ * (W₁ * W₂))
      = (Ring.inverse (W₂ * W'₂) * (W₂ * W'₂)) * (Ring.inverse W₁ * W₁) * W'₂ * W₂ *
          (U₁ * V₂ - U₂ * V₁) := by ring
    _ = 1 * 1 * W'₂ * W₂ * (U₁ * V₂ - U₂ * V₁) := by rw [hc1, hc3]
    _ = (Ring.inverse (W₁ * W₂) * (W₁ * W₂)) * W'₂ * W₂ * (U₁ * V₂ - U₂ * V₁) := by rw [hc2]; ring
    _ = Ring.inverse (W₁ * W₂) * (U₁ * V₂ - U₂ * V₁) * (W₂ * W'₂ * (W₁ * W₂)) := by ring

/-- Pullback invariance `φ_{dual}^*(ω^{(0)}) = ω^{(0)}` of `dualSymplecticForm0` under
`dualQRTMap4D α₀ β₀ α₁ β₁` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ α₀ * q 1 + β₀ ≠ 0}`. -/
theorem dualSymplecticForm0_pullback_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    (dualSymplecticForm0 (φ q)).compContinuousLinearMap (fderiv ℂ φ q) =
      dualSymplecticForm0 q := by
  intro φ; ext u
  have hu : u = ![u 0, u 1] := by ext k a; fin_cases k <;> rfl
  have hcomp : fderiv ℂ φ q ∘ u = ![fderiv ℂ φ q (u 0), fderiv ℂ φ q (u 1)] := by
    ext k a; fin_cases k <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp]
  conv_rhs => rw [hu]
  simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] using
    congrArg TrivSqZeroExt.fst
      (dualSymplecticForm_pullback_dualNumber_eq α₀ β₀ α₁ β₁ hq₀ hq₁ hden (u 0) (u 1))

/-- Pullback invariance `φ_{dual}^*(ω^{(1)}) = ω^{(1)}` of `dualSymplecticForm1` under
`dualQRTMap4D α₀ β₀ α₁ β₁` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ α₀ * q 1 + β₀ ≠ 0}`. -/
theorem dualSymplecticForm1_pullback_dualQRTMap4D (α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    (dualSymplecticForm1 (φ q)).compContinuousLinearMap (fderiv ℂ φ q) =
      dualSymplecticForm1 q := by
  intro φ; ext u
  have hu : u = ![u 0, u 1] := by ext k a; fin_cases k <;> rfl
  have hcomp : fderiv ℂ φ q ∘ u = ![fderiv ℂ φ q (u 0), fderiv ℂ φ q (u 1)] := by
    ext k a; fin_cases k <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp]
  conv_rhs => rw [hu]
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] using
    congrArg TrivSqZeroExt.snd
      (dualSymplecticForm_pullback_dualNumber_eq α₀ β₀ α₁ β₁ hq₀ hq₁ hden (u 0) (u 1))

/-- Pullback invariance `φ_{dual}^*(ω_ζ) = ω_ζ` of the entire symplectic pencil
`dualSymplecticPencil ζ` (`ζ ∈ ℂ`) under `dualQRTMap4D α₀ β₀ α₁ β₁`. -/
theorem dualSymplecticPencil_pullback_dualQRTMap4D (ζ α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    (dualSymplecticPencil ζ (φ q)).compContinuousLinearMap (fderiv ℂ φ q) =
      dualSymplecticPencil ζ q := by
  intro φ; ext u
  have h0 := congrArg (fun η ↦ η u)
    (dualSymplecticForm0_pullback_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁ hden)
  have h1 := congrArg (fun η ↦ η u)
    (dualSymplecticForm1_pullback_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁ hden)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h0 h1 ⊢
  rw [dualSymplecticPencil_apply, dualSymplecticPencil_apply, h0, h1]

end Papers.arxiv_2409_00406

end
