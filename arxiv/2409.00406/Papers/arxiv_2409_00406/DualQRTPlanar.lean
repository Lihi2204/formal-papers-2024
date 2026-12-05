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

public import Papers.arxiv_2409_00406.DualQRTBiHamiltonian
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.Basic

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar Log-Canonical Symplectic Form for the Somos-5 QRT Map

Formalization under standard Lean axioms of the coordinate 2-form basis `dx_i ∧ dx_j`, the planar
Somos-5 QRT map `qrtMap2D`, and closedness and pullback invariance of the planar log-canonical
symplectic 2-form `ω = (dw₁ ∧ dw₂) / (w₁ w₂)` from Section 6 of Harrow and Hone, *Casting more
light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `coordWedge2`, `coordWedge2_apply`, `coordWedge2_apply_pair`: canonical basis 2-forms
  `dx_i ∧ dx_j` on `Fin n → ℂ`.
* `qrtMap2D`, `qrtMap2D_eq_somos5QRTMap`: coordinate realization of `somos5QRTMap` on `Fin 2 → ℂ`.
* `qrtSymplecticForm2D`, `extDeriv_qrtSymplecticForm2D`, `qrtSymplecticForm2D_pullback_qrtMap2D`:
  the planar log-canonical 2-form `ω = (dw₁ ∧ dw₂)/(w₁ w₂)`, its closedness `dω = 0`, and
  pullback invariance `φ^*(ω) = ω` on the birational torus locus.

## Source correspondence

* `S5shadows.tex` `\label{s5qrt}` (`S5shadows.tex:1075–1105`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open scoped Matrix

private lemma hasFDerivAt_proj {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    HasFDerivAt (fun y : Fin n → ℂ ↦ y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt

private lemma hasFDerivAt_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ c * f y) (c • f') x :=
  hf.const_mul c

private lemma hasFDerivAt_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {f' g' : E →L[ℂ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y) (f x • g' + g x • f') x :=
  hf.mul hg

private lemma hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • f') x := by
  refine ((hasFDerivAt_inv' (𝕜 := ℂ) hx).comp x hf).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  ring

/-- Canonical coordinate wedge 2-form `dx_i ∧ dx_j` on `Fin n → ℂ`, sending `![u, v]` to
`u i * v j - u j * v i`. -/
noncomputable def coordWedge2 {n : ℕ} (i j : Fin n) : (Fin n → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.proj i).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)
        (ContinuousLinearMap.proj j)))

theorem coordWedge2_def {n : ℕ} (i j : Fin n) :
    coordWedge2 i j =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousLinearMap.proj i).smulRight
          (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)
            (ContinuousLinearMap.proj j))) := by
  rfl

@[simp, grind =]
theorem coordWedge2_apply {n : ℕ} (i j : Fin n) (u : Fin 2 → (Fin n → ℂ)) :
    coordWedge2 i j u = u 0 i * u 1 j - u 1 i * u 0 j := by
  have hu : u = ![u 0, u 1] := by
    ext k a
    fin_cases k <;> rfl
  rw [hu, coordWedge2_def, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
  simp

theorem coordWedge2_apply_pair {n : ℕ} (i j : Fin n) (u v : Fin n → ℂ) :
    coordWedge2 i j ![u, v] = u i * v j - u j * v i := by
  rw [coordWedge2_apply]
  simp
  ring

/-- Planar coordinate realization on `Fin 2 → ℂ` of `somos5QRTMap α β`. -/
noncomputable def qrtMap2D (α β : ℂ) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(somos5QRTMap α β (w 0, w 1)).1, (somos5QRTMap α β (w 0, w 1)).2]

theorem qrtMap2D_def (α β : ℂ) (w : Fin 2 → ℂ) :
    qrtMap2D α β w = ![(somos5QRTMap α β (w 0, w 1)).1, (somos5QRTMap α β (w 0, w 1)).2] := by
  rfl

@[simp, grind =]
theorem qrtMap2D_apply_zero (α β : ℂ) (w : Fin 2 → ℂ) :
    qrtMap2D α β w 0 = w 1 := by
  simp [qrtMap2D_def]

@[simp, grind =]
theorem qrtMap2D_apply_one (α β : ℂ) (w : Fin 2 → ℂ) :
    qrtMap2D α β w 1 = (w 0)⁻¹ * (α + β * (w 1)⁻¹) := by
  simp [qrtMap2D_def, Ring.inverse_eq_inv]

theorem qrtMap2D_eq_somos5QRTMap (α β : ℂ) (w : Fin 2 → ℂ) :
    (qrtMap2D α β w 0, qrtMap2D α β w 1) = somos5QRTMap α β (w 0, w 1) := by
  rw [somos5QRTMap_def]
  simp [Ring.inverse_eq_inv]

/-- The planar log-canonical 2-form `ω = (dw₁ ∧ dw₂) / (w₁ w₂)` on `Fin 2 → ℂ`. -/
noncomputable def qrtSymplecticForm2D (w : Fin 2 → ℂ) : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  (w 0 * w 1)⁻¹ • coordWedge2 0 1

theorem qrtSymplecticForm2D_def (w : Fin 2 → ℂ) :
    qrtSymplecticForm2D w = (w 0 * w 1)⁻¹ • coordWedge2 0 1 := by
  rfl

@[simp, grind =]
theorem qrtSymplecticForm2D_apply (w : Fin 2 → ℂ) (u : Fin 2 → (Fin 2 → ℂ)) :
    qrtSymplecticForm2D w u = (w 0 * w 1)⁻¹ * (u 0 0 * u 1 1 - u 1 0 * u 0 1) := by
  simp [qrtSymplecticForm2D_def]

private lemma alternating3_fin2_eq_zero (η : (Fin 2 → ℂ) [⋀^Fin 3]→L[ℂ] ℂ) : η = 0 := by
  ext v
  have hv : v = fun k ↦ v k 0 • (Pi.single 0 1 : Fin 2 → ℂ) +
      v k 1 • (Pi.single 1 1 : Fin 2 → ℂ) := by
    ext k j
    fin_cases j <;> simp
  rw [hv]
  have h01 :
      η ![Pi.single 0 1, Pi.single 0 1, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 1)
  have h11 :
      η ![Pi.single 1 1, Pi.single 1 1, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 1)
  have h020 : η ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 2)
  have h021 : η ![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 3) ≠ 2)
  have h120 : η ![Pi.single 1 1, Pi.single 0 1, Pi.single 0 1] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 3) ≠ 2)
  have h121 : η ![Pi.single 1 1, Pi.single 0 1, Pi.single 1 1] = 0 :=
    η.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 2)
  have hexp (a b : Fin 2 → ℂ) :
      η ![a, b, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] =
        v 2 0 * η ![a, b, Pi.single 0 1] + v 2 1 * η ![a, b, Pi.single 1 1] := by
    have hupd : (![a, b, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] : Fin 3 → Fin 2 → ℂ) =
        Function.update ![a, b, 0] 2 (v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1) := by
      ext k; fin_cases k <;> rfl
    rw [hupd, η.map_update_add, η.map_update_smul, η.map_update_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    · congr 2; ext k; fin_cases k <;> rfl
    · congr 2; ext k; fin_cases k <;> rfl
  have hexp1 (a : Fin 2 → ℂ) :
      η ![a, v 1 0 • Pi.single 0 1 + v 1 1 • Pi.single 1 1,
          v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] =
        v 1 0 * η ![a, Pi.single 0 1, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] +
        v 1 1 * η ![a, Pi.single 1 1, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] := by
    have hupd : (![a, v 1 0 • Pi.single 0 1 + v 1 1 • Pi.single 1 1,
        v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] : Fin 3 → Fin 2 → ℂ) =
        Function.update ![a, 0, v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] 1
          (v 1 0 • Pi.single 0 1 + v 1 1 • Pi.single 1 1) := by
      ext k; fin_cases k <;> rfl
    rw [hupd, η.map_update_add, η.map_update_smul, η.map_update_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    · congr 2; ext k; fin_cases k <;> rfl
    · congr 2; ext k; fin_cases k <;> rfl
  have hexp0 :
      η (fun k ↦ v k 0 • Pi.single 0 1 + v k 1 • Pi.single 1 1) =
        v 0 0 * η ![Pi.single 0 1, v 1 0 • Pi.single 0 1 + v 1 1 • Pi.single 1 1,
          v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] +
        v 0 1 * η ![Pi.single 1 1, v 1 0 • Pi.single 0 1 + v 1 1 • Pi.single 1 1,
          v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] := by
    have hupd : (fun k : Fin 3 ↦ v k 0 • (Pi.single 0 1 : Fin 2 → ℂ) + v k 1 • Pi.single 1 1) =
        Function.update ![0, v 1 0 • Pi.single 0 1 + v 1 1 • Pi.single 1 1,
          v 2 0 • Pi.single 0 1 + v 2 1 • Pi.single 1 1] 0
          (v 0 0 • Pi.single 0 1 + v 0 1 • Pi.single 1 1) := by
      ext k; fin_cases k <;> rfl
    rw [hupd, η.map_update_add, η.map_update_smul, η.map_update_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    · congr 2; ext k; fin_cases k <;> rfl
    · congr 2; ext k; fin_cases k <;> rfl
  rw [hexp0, hexp1, hexp1, h01, h11, hexp, hexp, h020, h021, h120, h121]
  simp

/-- The planar log-canonical 2-form `qrtSymplecticForm2D` is closed (`dω = 0`). -/
theorem extDeriv_qrtSymplecticForm2D (w : Fin 2 → ℂ) :
    extDeriv qrtSymplecticForm2D w = 0 :=
  alternating3_fin2_eq_zero _

/-- Pullback invariance `φ^*(ω) = ω` of `qrtSymplecticForm2D` under `qrtMap2D α β` on the open
birational torus locus `w 0 ≠ 0`, `w 1 ≠ 0`, `α * w 1 + β ≠ 0`. -/
theorem qrtSymplecticForm2D_pullback_qrtMap2D (α β : ℂ) {w : Fin 2 → ℂ}
    (hw₀ : w 0 ≠ 0) (hw₁ : w 1 ≠ 0) (hden : α * w 1 + β ≠ 0) :
    (qrtSymplecticForm2D (qrtMap2D α β w)).compContinuousLinearMap
      (fderiv ℂ (qrtMap2D α β) w) = qrtSymplecticForm2D w := by
  have hd0 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ qrtMap2D α β y 0)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) w := by
    simpa only [qrtMap2D_apply_zero] using hasFDerivAt_proj 1 w
  have hp0 := hasFDerivAt_inv_comp (hasFDerivAt_proj 0 w) hw₀
  have hp1 := hasFDerivAt_inv_comp (hasFDerivAt_proj 1 w) hw₁
  have hd1 := hasFDerivAt_mul hp0
    ((hasFDerivAt_const (𝕜 := ℂ) α w).add (hasFDerivAt_const_mul β hp1))
  have hd1' : HasFDerivAt (fun y : Fin 2 → ℂ ↦ qrtMap2D α β y 1) _ w :=
    hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ qrtMap2D_apply_one α β y)
  have hdf : HasFDerivAt (qrtMap2D α β)
      (ContinuousLinearMap.pi
        ![ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1,
          (w 0)⁻¹ • (0 + β • (-(w 1 ^ 2)⁻¹ •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)) +
            (α + β * (w 1)⁻¹) • (-(w 0 ^ 2)⁻¹ •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)]) w := by
    rw [hasFDerivAt_pi (𝕜 := ℂ)]
    intro i
    fin_cases i
    · simpa using hd0
    · simpa [Pi.add_apply] using hd1'
  rw [hdf.fderiv]
  ext u
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    qrtSymplecticForm2D_apply, qrtMap2D_apply_zero, qrtMap2D_apply_one,
    ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hden' : w 1 * α + β ≠ 0 := by rwa [mul_comm]
  field_simp [hw₀, hw₁, hden']
  ring

end Papers.arxiv_2409_00406

end
