module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.HahnSeries.Addition
public import Mathlib.RingTheory.HahnSeries.Basic
public import Papers.arxiv_2411_19499.WeierstrassTimelike

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Timelike Paracomplex Weierstrass Data and Explicit Family `ℰ_t(n, m)` (Section 4.2)

Formalization of the explicit timelike paracomplex Weierstrass data, the global family
$\mathcal{E}_t(n, m)$, exact Hahn-series Laurent residues and pole orders, Enneper and catenoid
identifications, Remark 3.10's Weierstrass data for the second timelike Enneper surface, and all
three Section 4.2 worked examples from Seher Kaya and Rafael López, *On intrinsic rotational
surfaces in the Lorentz-Minkowski space* (`arXiv:2411.19499v1`).

## Main declarations

- **Exponential timelike Björling-to-Weierstrass match**: `thm38BaseCurveDeriv`,
  `thm38BaseNormal`, `thm38BjorlingPhi`, `thm38_weierstrass_match`.
- **Timelike family `ℰ_t(n, m)`, global minimality, and residues**: `enneperTimelikePhi`,
  `enneperTimelikePhi_eq_weierstrassPhi`, `splitExpIntegral`, `enneperTimelikeF`,
  `enneperTimelikeParam`, `enneperTimelikeParam_firstFundForm_and_isMinimal`,
  `enneperTimelikeLaurent`, `enneperTimelike_residue`.
- **Enneper, catenoid, and second Enneper identifications**: `timelikeEnneperFormula`,
  `timelikeCatenoidFormula`, `enneperTimelike_one_two_eq_timelikeEnneper`,
  `enneperTimelike_one_zero_eq_timelikeCatenoid`, `secondTimelikeEnneperFormula`,
  `secondTimelikeEnneperWeierstrass_match`.
- **Section 4.2 worked examples**: `line1060Formula`, `example_Et_two_one`, `line1068Formula`,
  `example_Et_one_neg_one`, `example_Et_one_one`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Remark 3.10 (`\label{ent2}`, lines 899–912) and Section 4.2 (`\label{sec42}`, lines 1044–1084),
  referencing `\label{t38}`, and `\label{bs-t}`.

## Formalization Notes

- Sign `-τ/2` on the third component of `thm38BjorlingPhi` relative to line 1043
  (`thm38_weierstrass_match`, `secondTimelikeEnneperWeierstrass_match`).
- Line 1060 prints `ℰ_t(1, 2)` rather than `ℰ_t(2, 1)` (`example_Et_two_one`).
- Lines 1066–1072 print `ℰ_t(1, 1)` for `ℰ_t(1, -1)` (`example_Et_one_neg_one`).
- `ℰ_t(1, 1)` has `φ₁ dz = dz` with vanishing residue, while `φ₃ dz` carries the real period
  (`example_Et_one_one`).
-/

public section

open Matrix PseudoEuclidean
open scoped Real Topology QuadraticAlgebra

namespace Papers.arxiv_2411_19499

private lemma split_half : (1 / 2 : SplitComplex ℝ) = ⟨1 / 2, 0⟩ := by
  apply QuadraticAlgebra.ext <;> simp [SplitComplex.norm_eq_re_sq_sub_im_sq]; norm_num

private lemma split_omega_half : (QuadraticAlgebra.omega / 2 : SplitComplex ℝ) = ⟨0, 1 / 2⟩ := by
  apply QuadraticAlgebra.ext <;> simp [SplitComplex.norm_eq_re_sq_sub_im_sq]; norm_num

private lemma real_exp_int_mul (x : ℝ) (k : ℤ) : Real.exp x ^ k = Real.exp ((k : ℝ) * x) := by
  rcases k with n | n
  · simp [Real.exp_nat_mul]
  · simp only [zpow_negSucc]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring

/-! ### 1. Exponential Timelike Paracomplex Björling Data -/

section ExponentialTimelikeData

/-- Paracomplex extension of the timelike base curve derivative `c'(z) = ρ(z) E₁(z)`. -/
noncomputable def thm38BaseCurveDeriv (A B a : ℝ) (z : SplitComplex ℝ) :
    Fin 3 → SplitComplex ℝ :=
  ![QuadraticAlgebra.C B⁻¹ * splitExp ((2 * a : ℝ) • z), QuadraticAlgebra.C (2 * A * B)⁻¹ *
    (splitExp ((2 * a - B : ℝ) • z) -
      QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * a + B : ℝ) • z)), 0]

/-- Definitional unfolding of `thm38BaseCurveDeriv`. -/
theorem thm38BaseCurveDeriv_def (A B a : ℝ) (z : SplitComplex ℝ) :
    thm38BaseCurveDeriv A B a z =
      ![QuadraticAlgebra.C B⁻¹ * splitExp ((2 * a : ℝ) • z), QuadraticAlgebra.C (2 * A * B)⁻¹ *
        (splitExp ((2 * a - B : ℝ) • z) -
          QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * a + B : ℝ) • z)), 0] := by rfl

/-- Paracomplex extension of the timelike base spacelike unit normal `E₃(z)`. -/
noncomputable def thm38BaseNormal (A B : ℝ) (z : SplitComplex ℝ) : Fin 3 → SplitComplex ℝ :=
  splitZPow (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)) (-1) •
    ![1 - QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z),
      QuadraticAlgebra.C (-(2 * A)) * splitExp ((B : ℝ) • z), 0]

/-- Definitional unfolding of `thm38BaseNormal`. -/
theorem thm38BaseNormal_def (A B : ℝ) (z : SplitComplex ℝ) :
    thm38BaseNormal A B z =
      splitZPow (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)) (-1) •
        ![1 - QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z),
          QuadraticAlgebra.C (-(2 * A)) * splitExp ((B : ℝ) • z), 0] := by rfl

/-- Paracomplex Björling vector `c'(z) + τ (E₃(z) ×_L c'(z))`. -/
noncomputable def thm38BjorlingPhi (A B a : ℝ) (z : SplitComplex ℝ) : Fin 3 → SplitComplex ℝ :=
  thm38BaseCurveDeriv A B a z + (QuadraticAlgebra.omega : SplitComplex ℝ) •
    lorentzCrossSplit (thm38BaseNormal A B z) (thm38BaseCurveDeriv A B a z)

/-- Definitional unfolding of `thm38BjorlingPhi`. -/
theorem thm38BjorlingPhi_def (A B a : ℝ) (z : SplitComplex ℝ) :
    thm38BjorlingPhi A B a z =
      thm38BaseCurveDeriv A B a z + (QuadraticAlgebra.omega : SplitComplex ℝ) •
        lorentzCrossSplit (thm38BaseNormal A B z) (thm38BaseCurveDeriv A B a z) := by rfl

private lemma toNullCoords_splitExp_smul (c : ℝ) (z : SplitComplex ℝ) :
    SplitComplex.toNullCoordsFieldAlgEquiv (splitExp (c • z)) =
      (Real.exp (c * (z.re - z.im)), Real.exp (c * (z.re + z.im))) := by
  rw [toNullCoords_splitExp]; simp [mul_sub, mul_add]

/-- The paracomplex Björling vector matches `(g f, (1 - g²) f / 2, -τ (1 + g²) f / 2)` for
`g(z) = A exp(B z)` and `f(z) = (A B)⁻¹ exp((2a - B) z)`, reflecting the `-φ₃` sign relative to
`timelikeWeierstrassPhi`. -/
theorem thm38_weierstrass_match {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) {z : SplitComplex ℝ}
    (hden : IsUnit (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z))) :
    let g : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ QuadraticAlgebra.C A * splitExp ((B : ℝ) • w)
    let f : SplitComplex ℝ → SplitComplex ℝ :=
      fun w ↦ QuadraticAlgebra.C (A * B)⁻¹ * splitExp ((2 * a - B : ℝ) • w)
    thm38BjorlingPhi A B a z =
      ![timelikeWeierstrassPhi g f z 0, timelikeWeierstrassPhi g f z 1,
        -timelikeWeierstrassPhi g f z 2] := by
  intro g f
  have hnc_C (r : ℝ) :
      SplitComplex.toNullCoordsFieldAlgEquiv (QuadraticAlgebra.C r : SplitComplex ℝ) =
        (r, r) := by ext <;> simp
  have hnc_om :
      SplitComplex.toNullCoordsFieldAlgEquiv (QuadraticAlgebra.omega : SplitComplex ℝ) =
        (-1, 1) := by ext <;> simp [SplitComplex.toNullCoordsFieldAlgEquiv_apply]
  have hnc_half :
      SplitComplex.toNullCoordsFieldAlgEquiv (1 / 2 : SplitComplex ℝ) = (1 / 2, 1 / 2) := by
    rw [split_half]; exact hnc_C _
  have hnc_om_half :
      SplitComplex.toNullCoordsFieldAlgEquiv (QuadraticAlgebra.omega / 2 : SplitComplex ℝ) =
        (-1 / 2, 1 / 2) := by
    rw [split_omega_half]; ext <;> simp [SplitComplex.toNullCoordsFieldAlgEquiv_apply]; norm_num
  have hden_nc : SplitComplex.toNullCoordsFieldAlgEquiv
      (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)) =
      (1 + A ^ 2 * Real.exp (2 * B * (z.re - z.im)),
        1 + A ^ 2 * Real.exp (2 * B * (z.re + z.im))) := by
    simp only [map_add, map_one, map_mul, hnc_C, toNullCoords_splitExp_smul]; rfl
  have hden12 := (SplitComplex.isUnit_iff_sub_and_add_isUnit _).mp hden
  have hden_sub : (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)).re -
      (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)).im =
      1 + A ^ 2 * Real.exp (2 * B * (z.re - z.im)) := congrArg Prod.fst hden_nc
  have hden_add : (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)).re +
      (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)).im =
      1 + A ^ 2 * Real.exp (2 * B * (z.re + z.im)) := congrArg Prod.snd hden_nc
  have hd1 : 1 + A ^ 2 * Real.exp (2 * B * (z.re - z.im)) ≠ 0 := by
    rw [← hden_sub]; exact hden12.1.ne_zero
  have hd2 : 1 + A ^ 2 * Real.exp (2 * B * (z.re + z.im)) ≠ 0 := by
    rw [← hden_add]; exact hden12.2.ne_zero
  have heb1 : Real.exp (B * (z.re - z.im)) ≠ 0 := (Real.exp_pos _).ne'
  have heb2 : Real.exp (B * (z.re + z.im)) ≠ 0 := (Real.exp_pos _).ne'
  have he2b1 : Real.exp (2 * B * (z.re - z.im)) = Real.exp (B * (z.re - z.im)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have he2b2 : Real.exp (2 * B * (z.re + z.im)) = Real.exp (B * (z.re + z.im)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hep1 : Real.exp ((2 * a + B) * (z.re - z.im)) =
      Real.exp (2 * a * (z.re - z.im)) * Real.exp (B * (z.re - z.im)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hep2 : Real.exp ((2 * a + B) * (z.re + z.im)) =
      Real.exp (2 * a * (z.re + z.im)) * Real.exp (B * (z.re + z.im)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hem1 : Real.exp ((2 * a - B) * (z.re - z.im)) =
      Real.exp (2 * a * (z.re - z.im)) * (Real.exp (B * (z.re - z.im)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp ((2 * a - B) * (z.re + z.im)) =
      Real.exp (2 * a * (z.re + z.im)) * (Real.exp (B * (z.re + z.im)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hsp : SplitComplex.toNullCoordsFieldAlgEquiv
      (splitZPow (1 + QuadraticAlgebra.C (A ^ 2) * splitExp ((2 * B : ℝ) • z)) (-1)) =
      ((1 + A ^ 2 * Real.exp (2 * B * (z.re - z.im)))⁻¹,
        (1 + A ^ 2 * Real.exp (2 * B * (z.re + z.im)))⁻¹) := by
    rw [toNullCoords_splitZPow, hden_sub, hden_add, _root_.zpow_neg_one, _root_.zpow_neg_one]
  have hfin : thm38BjorlingPhi A B a z 0 = timelikeWeierstrassPhi g f z 0 ∧
      thm38BjorlingPhi A B a z 1 = timelikeWeierstrassPhi g f z 1 ∧
      thm38BjorlingPhi A B a z 2 = -timelikeWeierstrassPhi g f z 2 →
      thm38BjorlingPhi A B a z = ![timelikeWeierstrassPhi g f z 0,
        timelikeWeierstrassPhi g f z 1, -timelikeWeierstrassPhi g f z 2] := fun ⟨h0, h1, h2⟩ ↦ by
    funext k; fin_cases k <;> assumption
  refine hfin ⟨?_, ?_, ?_⟩
  · apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    simp only [thm38BjorlingPhi_def, thm38BaseCurveDeriv_def, thm38BaseNormal_def,
      lorentzCrossSplit_zero, timelikeWeierstrassPhi_zero, g, f, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul, map_zero, hnc_C, hnc_om,
      toNullCoords_splitExp_smul]
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, zero_mul, sub_zero, add_zero, hep1,
      hep2, hem1, hem2] <;> field_simp [hA, hB, heb1, heb2]
  · apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    simp only [thm38BjorlingPhi_def, thm38BaseCurveDeriv_def, thm38BaseNormal_def,
      lorentzCrossSplit_one, timelikeWeierstrassPhi_one, g, f, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul, map_one, map_zero, hnc_C,
      hnc_om, hnc_half, toNullCoords_splitExp_smul, sq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_mul,
      Prod.snd_mul, Prod.fst_one, Prod.snd_one, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero,
      hep1, hep2, hem1, hem2, he2b1, he2b2] <;>
      field_simp [hA, hB, heb1, heb2, he2b1, he2b2] <;> ring
  · apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    simp only [thm38BjorlingPhi_def, thm38BaseCurveDeriv_def, thm38BaseNormal_def,
      lorentzCrossSplit_two, timelikeWeierstrassPhi_two, g, f, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul, map_neg, map_one, map_zero,
      hnc_C, hnc_om, hnc_om_half, toNullCoords_splitExp_smul, hsp]
    simp only [sq, map_mul, hnc_C, toNullCoords_splitExp_smul]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_mul,
      Prod.snd_mul, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one, Prod.fst_zero,
      Prod.snd_zero, hep1, hep2, hem1, hem2, he2b1, he2b2] <;>
      field_simp [hA, hB, heb1, heb2, hd1, hd2, he2b1, he2b2] <;> ring

end ExponentialTimelikeData

/-! ### 2. Timelike Family `ℰ_t(n, m)`, Parametrization, Residues, and Examples -/

section TimelikeEnneperFamily

/-- Paracomplex Weierstrass vector `φ` of `ℰ_t(n, m)` (`g(z) = z^n`, `ω = z^{-(n - m + 1)} dz`). -/
noncomputable def enneperTimelikePhi (n m : ℤ) (z : SplitComplex ℝ) : Fin 3 → SplitComplex ℝ :=
  ![splitZPow z (m - 1),
    (1 / 2 : SplitComplex ℝ) * (splitZPow z (m - n - 1) - splitZPow z (m + n - 1)),
    (QuadraticAlgebra.omega / 2) * (splitZPow z (m - n - 1) + splitZPow z (m + n - 1))]

/-- Definitional unfolding of `enneperTimelikePhi`. -/
theorem enneperTimelikePhi_def (n m : ℤ) (z : SplitComplex ℝ) :
    enneperTimelikePhi n m z =
      ![splitZPow z (m - 1),
        (1 / 2 : SplitComplex ℝ) * (splitZPow z (m - n - 1) - splitZPow z (m + n - 1)),
        (QuadraticAlgebra.omega / 2) * (splitZPow z (m - n - 1) + splitZPow z (m + n - 1))] := by
  rfl

/-- Agreement of `enneperTimelikePhi n m` with `timelikeWeierstrassPhi (z^n) (z^{-(n-m+1)})` on
units `z` of `SplitComplex ℝ`. -/
theorem enneperTimelikePhi_eq_weierstrassPhi (n m : ℤ) {z : SplitComplex ℝ} (hz : IsUnit z) :
    enneperTimelikePhi n m z =
      timelikeWeierstrassPhi (fun w ↦ splitZPow w n) (fun w ↦ splitZPow w (-(n - m + 1))) z := by
  have h1 : splitZPow z (m - n - 1) = splitZPow z (-(n - m + 1)) := by congr 1; ring
  have h2 : splitZPow z (m + n - 1) = splitZPow z n ^ 2 * splitZPow z (-(n - m + 1)) := by
    rw [sq, ← splitZPow_add hz, ← splitZPow_add hz]; congr 1; ring
  have h3 : splitZPow z (m - 1) = splitZPow z n * splitZPow z (-(n - m + 1)) := by
    rw [← splitZPow_add hz]; congr 1; ring
  funext k
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp [enneperTimelikePhi_def, h3]
  · simp only [enneperTimelikePhi_def, timelikeWeierstrassPhi_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, h1, h2, split_half]
    ext <;> simp <;> ring
  · simp only [enneperTimelikePhi_def, timelikeWeierstrassPhi_two, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h1, h2, split_omega_half]
    ext <;> simp <;> ring

/-- Paracomplex primitive of `e^{k(u + τ v)} d(u + τ v)`. -/
noncomputable def splitExpIntegral (k : ℤ) (u v : ℝ) : SplitComplex ℝ :=
  if k = 0 then ⟨u, v⟩ else (k : ℝ)⁻¹ • splitExp ⟨(k : ℝ) * u, (k : ℝ) * v⟩

/-- Definitional unfolding of `splitExpIntegral`. -/
theorem splitExpIntegral_def (k : ℤ) (u v : ℝ) :
    splitExpIntegral k u v =
      if k = 0 then ⟨u, v⟩ else (k : ℝ)⁻¹ • splitExp ⟨(k : ℝ) * u, (k : ℝ) * v⟩ := by rfl

/-- Full paracomplex primitive `F(u, v)` of `e^{u + τ v} · enneperTimelikePhi n m (e^{u + τ v})`. -/
noncomputable def enneperTimelikeF (n m : ℤ) (u v : ℝ) : Fin 3 → SplitComplex ℝ :=
  ![splitExpIntegral m u v,
    (1 / 2 : SplitComplex ℝ) * (splitExpIntegral (m - n) u v - splitExpIntegral (m + n) u v),
    (QuadraticAlgebra.omega / 2) * (splitExpIntegral (m - n) u v + splitExpIntegral (m + n) u v)]

/-- Definitional unfolding of `enneperTimelikeF`. -/
theorem enneperTimelikeF_def (n m : ℤ) (u v : ℝ) :
    enneperTimelikeF n m u v =
      ![splitExpIntegral m u v,
        (1 / 2 : SplitComplex ℝ) * (splitExpIntegral (m - n) u v - splitExpIntegral (m + n) u v),
        (QuadraticAlgebra.omega / 2) *
          (splitExpIntegral (m - n) u v + splitExpIntegral (m + n) u v)] := by rfl

/-- Explicit global parametrization `X(u, v) = Re F(u, v)` of `ℰ_t(n, m)` on `ℝ²`. -/
noncomputable def enneperTimelikeParam (n m : ℤ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ (enneperTimelikeF n m (p 0) (p 1) k).re

/-- Definitional unfolding of `enneperTimelikeParam`. -/
theorem enneperTimelikeParam_def (n m : ℤ) (p : Fin 2 → ℝ) :
    enneperTimelikeParam n m p = fun k ↦ (enneperTimelikeF n m (p 0) (p 1) k).re := by rfl

private lemma hasDerivAt_splitExpIntegral_all (k : ℤ) (u v : ℝ) :
    HasDerivAt (fun t ↦ (splitExpIntegral k t v).re)
        ((splitExp ⟨(k : ℝ) * u, (k : ℝ) * v⟩).re) u ∧
      HasDerivAt (fun t ↦ (splitExpIntegral k t v).im)
        ((splitExp ⟨(k : ℝ) * u, (k : ℝ) * v⟩).im) u ∧
      HasDerivAt (fun t ↦ (splitExpIntegral k u t).re)
        ((splitExp ⟨(k : ℝ) * u, (k : ℝ) * v⟩).im) v ∧
      HasDerivAt (fun t ↦ (splitExpIntegral k u t).im)
        ((splitExp ⟨(k : ℝ) * u, (k : ℝ) * v⟩).re) v := by
  by_cases hk : k = 0
  · subst hk; simp [splitExpIntegral_def, hasDerivAt_id', hasDerivAt_const]
  · have hkc : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((k : ℝ) * t))
        ((k : ℝ) * Real.exp ((k : ℝ) * u)) u :=
      ((Real.hasDerivAt_exp ((k : ℝ) * u)).scomp u
        ((hasDerivAt_id u).const_mul (k : ℝ))).congr_deriv (by ring)
    have hch : HasDerivAt (fun t : ℝ ↦ Real.cosh ((k : ℝ) * t))
        ((k : ℝ) * Real.sinh ((k : ℝ) * v)) v :=
      ((Real.hasDerivAt_cosh ((k : ℝ) * v)).scomp v
        ((hasDerivAt_id v).const_mul (k : ℝ))).congr_deriv (by ring)
    have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh ((k : ℝ) * t))
        ((k : ℝ) * Real.cosh ((k : ℝ) * v)) v :=
      ((Real.hasDerivAt_sinh ((k : ℝ) * v)).scomp v
        ((hasDerivAt_id v).const_mul (k : ℝ))).congr_deriv (by ring)
    simp only [splitExpIntegral_def, hk, ↓reduceIte, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul, re_splitExp, im_splitExp, smul_eq_mul]
    refine ⟨((he.mul_const _).const_mul (k : ℝ)⁻¹).congr_deriv (by field_simp [hkc]),
      ((he.mul_const _).const_mul (k : ℝ)⁻¹).congr_deriv (by field_simp [hkc]),
      ((hch.const_mul _).const_mul (k : ℝ)⁻¹).congr_deriv (by field_simp [hkc]),
      ((hsh.const_mul _).const_mul (k : ℝ)⁻¹).congr_deriv (by field_simp [hkc])⟩

private lemma hasDerivAt_splitExp_uv (r : ℤ) (u v : ℝ) :
    HasDerivAt (fun t ↦ (splitExp ⟨(r : ℝ) * t, (r : ℝ) * v⟩).re)
        ((r : ℝ) * (splitExp ⟨(r : ℝ) * u, (r : ℝ) * v⟩).re) u ∧
      HasDerivAt (fun t ↦ (splitExp ⟨(r : ℝ) * t, (r : ℝ) * v⟩).im)
        ((r : ℝ) * (splitExp ⟨(r : ℝ) * u, (r : ℝ) * v⟩).im) u ∧
      HasDerivAt (fun t ↦ (splitExp ⟨(r : ℝ) * u, (r : ℝ) * t⟩).im)
        ((r : ℝ) * (splitExp ⟨(r : ℝ) * u, (r : ℝ) * v⟩).re) v ∧
      HasDerivAt (fun t ↦ (splitExp ⟨(r : ℝ) * u, (r : ℝ) * t⟩).re)
        ((r : ℝ) * (splitExp ⟨(r : ℝ) * u, (r : ℝ) * v⟩).im) v := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) ((r : ℝ) * Real.exp ((r : ℝ) * u)) u :=
    ((Real.hasDerivAt_exp ((r : ℝ) * u)).scomp u
      ((hasDerivAt_id u).const_mul (r : ℝ))).congr_deriv (by ring)
  have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh ((r : ℝ) * t))
      ((r : ℝ) * Real.cosh ((r : ℝ) * v)) v :=
    ((Real.hasDerivAt_sinh ((r : ℝ) * v)).scomp v
      ((hasDerivAt_id v).const_mul (r : ℝ))).congr_deriv (by ring)
  have hch : HasDerivAt (fun t : ℝ ↦ Real.cosh ((r : ℝ) * t))
      ((r : ℝ) * Real.sinh ((r : ℝ) * v)) v :=
    ((Real.hasDerivAt_cosh ((r : ℝ) * v)).scomp v
      ((hasDerivAt_id v).const_mul (r : ℝ))).congr_deriv (by ring)
  exact ⟨by simpa [re_splitExp, mul_assoc] using he.mul_const (Real.cosh ((r : ℝ) * v)),
    by simpa [im_splitExp, mul_assoc] using he.mul_const (Real.sinh ((r : ℝ) * v)),
    by simpa [re_splitExp, im_splitExp, mul_left_comm] using hsh.const_mul (Real.exp ((r : ℝ) * u)),
    by simpa [re_splitExp, im_splitExp, mul_left_comm] using hch.const_mul (Real.exp ((r : ℝ) * u))⟩

/-- Every `ℰ_t(n, m)` (`n, m : ℤ`) is a global paraconformal timelike zero mean curvature surface on
all of `ℝ²` with first fundamental form `(1/4) e^{2(m-n)u} (1 + e^{2nu})² (du² - dv²)`. -/
theorem enneperTimelikeParam_firstFundForm_and_isMinimal (n m : ℤ) :
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (enneperTimelikeParam n m) p =
      Matrix.diagonal ![(1 / 4 : ℝ) * Real.exp (2 * ((m - n : ℤ) : ℝ) * p 0) *
          (1 + Real.exp (2 * (n : ℝ) * p 0)) ^ 2,
        -(1 / 4 : ℝ) * Real.exp (2 * ((m - n : ℤ) : ℝ) * p 0) *
          (1 + Real.exp (2 * (n : ℝ) * p 0)) ^ 2]) ∧
      IsMinimalHypersurfaceOn minkowski3Sign (enneperTimelikeParam n m)
        (weierstrassUnitNormal (enneperTimelikeParam n m)) Set.univ := by
  let g : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ splitZPow w n
  let f : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ splitZPow w (m - n)
  let zmap : (Fin 2 → ℝ) → SplitComplex ℝ := fun p ↦ splitExp ⟨p 0, p 1⟩
  let φ : (Fin 2 → ℝ) → Fin 3 → SplitComplex ℝ := fun p ↦ timelikeWeierstrassPhi g f (zmap p)
  let ψ : (Fin 2 → ℝ) → Fin 3 → SplitComplex ℝ := fun p k ↦
    let z := zmap p
    match k with
    | 0 => QuadraticAlgebra.C (m : ℝ) * splitZPow z m
    | 1 => (1 / 2 : SplitComplex ℝ) * (QuadraticAlgebra.C ((m - n : ℤ) : ℝ) * splitZPow z (m - n) -
        QuadraticAlgebra.C ((m + n : ℤ) : ℝ) * splitZPow z (m + n))
    | 2 => (QuadraticAlgebra.omega / 2 : SplitComplex ℝ) * (QuadraticAlgebra.C ((m - n : ℤ) : ℝ) *
        splitZPow z (m - n) + QuadraticAlgebra.C ((m + n : ℤ) : ℝ) * splitZPow z (m + n))
  have hφ_exp (p : Fin 2 → ℝ) :
      φ p 0 = splitExp ⟨(m : ℝ) * p 0, (m : ℝ) * p 1⟩ ∧
      φ p 1 = (1 / 2 : SplitComplex ℝ) *
        (splitExp ⟨((m - n : ℤ) : ℝ) * p 0, ((m - n : ℤ) : ℝ) * p 1⟩ -
          splitExp ⟨((m + n : ℤ) : ℝ) * p 0, ((m + n : ℤ) : ℝ) * p 1⟩) ∧
      φ p 2 = (QuadraticAlgebra.omega / 2) *
        (splitExp ⟨((m - n : ℤ) : ℝ) * p 0, ((m - n : ℤ) : ℝ) * p 1⟩ +
          splitExp ⟨((m + n : ℤ) : ℝ) * p 0, ((m + n : ℤ) : ℝ) * p 1⟩) := by
    have hz := isUnit_splitExp ⟨p 0, p 1⟩
    have hp (r : ℤ) : splitZPow (zmap p) r = splitExp ⟨(r : ℝ) * p 0, (r : ℝ) * p 1⟩ :=
      splitZPow_splitExp ⟨p 0, p 1⟩ r
    have h0 : g (zmap p) * f (zmap p) = splitZPow (zmap p) m := by
      simpa [g, f, add_sub_cancel] using (splitZPow_add hz n (m - n)).symm
    have h2 : g (zmap p) ^ 2 * f (zmap p) = splitZPow (zmap p) (m + n) := by
      rw [sq, mul_assoc, ← splitZPow_add hz, ← splitZPow_add hz]; congr 1; ring
    refine ⟨by simp [φ, h0, hp], ?_, ?_⟩
    · simp only [φ, timelikeWeierstrassPhi_one]
      rw [show (1 / 2 : SplitComplex ℝ) * (1 - g (zmap p) ^ 2) * f (zmap p) =
        (1 / 2 : SplitComplex ℝ) * (f (zmap p) - g (zmap p) ^ 2 * f (zmap p)) by ring,
        h2, ← hp (m - n), ← hp (m + n)]
    · simp only [φ, timelikeWeierstrassPhi_two]
      rw [show (QuadraticAlgebra.omega / 2) * (1 + g (zmap p) ^ 2) * f (zmap p) =
        (QuadraticAlgebra.omega / 2) * (f (zmap p) + g (zmap p) ^ 2 * f (zmap p)) by ring,
        h2, ← hp (m - n), ← hp (m + n)]
  have hXu : ∀ p ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ k,
      HasDerivAt (fun t ↦ enneperTimelikeParam n m (Function.update p 0 t) k) ((φ p k).re) (p 0) :=
    fun p _ k ↦ by
      have d1 := hasDerivAt_splitExpIntegral_all m (p 0) (p 1)
      have d2 := hasDerivAt_splitExpIntegral_all (m - n) (p 0) (p 1)
      have d3 := hasDerivAt_splitExpIntegral_all (m + n) (p 0) (p 1)
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact d1.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          simp [enneperTimelikeParam_def, enneperTimelikeF_def])
          |>.congr_deriv (by rw [(hφ_exp p).1])
      · exact ((d2.1.sub d3.1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [enneperTimelikeParam_def, enneperTimelikeF_def, split_half])
          |>.congr_deriv (by rw [(hφ_exp p).2.1, split_half]; simp)
      · exact ((d2.2.1.add d3.2.1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [enneperTimelikeParam_def, enneperTimelikeF_def, split_omega_half])
          |>.congr_deriv (by rw [(hφ_exp p).2.2, split_omega_half]; simp)
  have hXv : ∀ p ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ k,
      HasDerivAt (fun t ↦ enneperTimelikeParam n m (Function.update p 1 t) k) ((φ p k).im) (p 1) :=
    fun p _ k ↦ by
      have d1 := hasDerivAt_splitExpIntegral_all m (p 0) (p 1)
      have d2 := hasDerivAt_splitExpIntegral_all (m - n) (p 0) (p 1)
      have d3 := hasDerivAt_splitExpIntegral_all (m + n) (p 0) (p 1)
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact d1.2.2.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          simp [enneperTimelikeParam_def, enneperTimelikeF_def])
          |>.congr_deriv (by rw [(hφ_exp p).1])
      · exact ((d2.2.2.1.sub d3.2.2.1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [enneperTimelikeParam_def, enneperTimelikeF_def, split_half])
          |>.congr_deriv (by rw [(hφ_exp p).2.1, split_half]; simp)
      · exact ((d2.2.2.2.add d3.2.2.2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by
            simp [enneperTimelikeParam_def, enneperTimelikeF_def, split_omega_half])
          |>.congr_deriv (by rw [(hφ_exp p).2.2, split_omega_half]; simp)
  have hφu : ∀ p ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ k,
      HasDerivAt (fun t ↦ (φ (Function.update p 0 t) k).re) ((ψ p k).re) (p 0) :=
    fun p _ k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact (hasDerivAt_splitExp_uv m (p 0) (p 1)).1.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by rw [(hφ_exp (Function.update p 0 t)).1]; simp)
          |>.congr_deriv (by simp [ψ, zmap, splitZPow_splitExp])
      · exact (((hasDerivAt_splitExp_uv (m - n) (p 0) (p 1)).1.sub
          (hasDerivAt_splitExp_uv (m + n) (p 0) (p 1)).1).const_mul (1 / 2 : ℝ))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            rw [(hφ_exp (Function.update p 0 t)).2.1, split_half]; simp)
          |>.congr_deriv (by simp [ψ, zmap, splitZPow_splitExp, split_half])
      · exact (((hasDerivAt_splitExp_uv (m - n) (p 0) (p 1)).2.1.add
          (hasDerivAt_splitExp_uv (m + n) (p 0) (p 1)).2.1).const_mul (1 / 2 : ℝ))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            rw [(hφ_exp (Function.update p 0 t)).2.2, split_omega_half]; simp)
          |>.congr_deriv (by simp [ψ, zmap, splitZPow_splitExp, split_omega_half])
  have hφv : ∀ p ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ k,
      HasDerivAt (fun t ↦ (φ (Function.update p 1 t) k).im)
        ((QuadraticAlgebra.omega * ψ p k).im) (p 1) :=
    fun p _ k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact (hasDerivAt_splitExp_uv m (p 0) (p 1)).2.2.1.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by rw [(hφ_exp (Function.update p 1 t)).1]; simp)
          |>.congr_deriv (by simp [ψ, zmap, splitZPow_splitExp])
      · exact (((hasDerivAt_splitExp_uv (m - n) (p 0) (p 1)).2.2.1.sub
          (hasDerivAt_splitExp_uv (m + n) (p 0) (p 1)).2.2.1).const_mul (1 / 2 : ℝ))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            rw [(hφ_exp (Function.update p 1 t)).2.1, split_half]; simp)
          |>.congr_deriv (by simp [ψ, zmap, splitZPow_splitExp, split_half])
      · exact (((hasDerivAt_splitExp_uv (m - n) (p 0) (p 1)).2.2.2.add
          (hasDerivAt_splitExp_uv (m + n) (p 0) (p 1)).2.2.2).const_mul (1 / 2 : ℝ))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            rw [(hφ_exp (Function.update p 1 t)).2.2, split_omega_half]; simp)
          |>.congr_deriv (by simp [ψ, zmap, splitZPow_splitExp, split_omega_half])
  obtain ⟨hff, hmin⟩ := timelikeWeierstrass_firstFundForm_and_minimal isOpen_univ hXu hXv hφu hφv
    fun _ _ ↦ rfl
  refine ⟨fun p ↦ ?_, hmin.mono fun p _ ↦ ?_⟩
  · have hnorm_f : QuadraticAlgebra.norm (f (zmap p)) = Real.exp (2 * ((m - n : ℤ) : ℝ) * p 0) := by
      simp only [f, zmap, norm_splitZPow, norm_splitExp, real_exp_int_mul]; congr 1; ring
    have hnorm_g : QuadraticAlgebra.norm (g (zmap p)) = Real.exp (2 * (n : ℝ) * p 0) := by
      simp only [g, zmap, norm_splitZPow, norm_splitExp, real_exp_int_mul]; congr 1; ring
    simpa [hnorm_f, hnorm_g] using hff p trivial
  · refine ⟨trivial, ?_, ?_⟩
    · simp only [f, zmap, norm_splitZPow, norm_splitExp]; exact (zpow_pos (Real.exp_pos _) _).ne'
    · simp only [g, zmap, norm_splitZPow, norm_splitExp]
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (zpow_pos (Real.exp_pos _) _).le)

/-- Formal Laurent series in `HahnSeries ℤ (SplitComplex ℝ)` for `ℰ_t(n, m)`. -/
noncomputable def enneperTimelikeLaurent (n m : ℤ) : Fin 3 → HahnSeries ℤ (SplitComplex ℝ)
  | 0 => HahnSeries.single (m - 1) 1
  | 1 => HahnSeries.single (m - n - 1) (1 / 2 : SplitComplex ℝ) -
      HahnSeries.single (m + n - 1) (1 / 2 : SplitComplex ℝ)
  | 2 => HahnSeries.single (m - n - 1) (QuadraticAlgebra.omega / 2) +
      HahnSeries.single (m + n - 1) (QuadraticAlgebra.omega / 2)

@[simp, grind =] theorem enneperTimelikeLaurent_zero (n m : ℤ) :
    enneperTimelikeLaurent n m 0 = HahnSeries.single (m - 1) 1 := by rfl

@[simp, grind =] theorem enneperTimelikeLaurent_one (n m : ℤ) :
    enneperTimelikeLaurent n m 1 = HahnSeries.single (m - n - 1) (1 / 2 : SplitComplex ℝ) -
      HahnSeries.single (m + n - 1) (1 / 2 : SplitComplex ℝ) := by rfl

@[simp, grind =] theorem enneperTimelikeLaurent_two (n m : ℤ) :
    enneperTimelikeLaurent n m 2 = HahnSeries.single (m - n - 1) (QuadraticAlgebra.omega / 2) +
      HahnSeries.single (m + n - 1) (QuadraticAlgebra.omega / 2) := by rfl

/-- Exact Laurent residue (`z⁻¹` coefficient) of `ℰ_t(n, m)`. -/
theorem enneperTimelike_residue (n m : ℤ) :
    ((enneperTimelikeLaurent n m 0).coeff (-1) = if m = 0 then 1 else 0) ∧
      ((enneperTimelikeLaurent n m 1).coeff (-1) =
        (1 / 2 : SplitComplex ℝ) * ((if n - m = 0 then (1 : SplitComplex ℝ) else 0) -
          (if n + m = 0 then 1 else 0))) ∧
      ((enneperTimelikeLaurent n m 2).coeff (-1) =
        (QuadraticAlgebra.omega / 2) * ((if n - m = 0 then (1 : SplitComplex ℝ) else 0) +
          (if n + m = 0 then 1 else 0))) ∧
      ((enneperTimelikeLaurent n m 0).coeff (-1)).im = 0 ∧
      ((enneperTimelikeLaurent n m 1).coeff (-1)).im = 0 ∧
      (((enneperTimelikeLaurent n m 2).coeff (-1)).im ≠ 0 ↔ n - m = 0 ∨ n + m = 0) := by
  have h1 : (-1 = m - 1) ↔ m = 0 := by omega
  have h2 : (-1 = m - n - 1) ↔ n - m = 0 := by omega
  have h3 : (-1 = m + n - 1) ↔ n + m = 0 := by omega
  have hc0 : (enneperTimelikeLaurent n m 0).coeff (-1) = if m = 0 then 1 else 0 := by
    simp only [enneperTimelikeLaurent_zero, HahnSeries.coeff_single, h1]
  have hc1 : (enneperTimelikeLaurent n m 1).coeff (-1) =
      (1 / 2 : SplitComplex ℝ) * ((if n - m = 0 then (1 : SplitComplex ℝ) else 0) -
        (if n + m = 0 then 1 else 0)) := by
    simp only [enneperTimelikeLaurent_one, HahnSeries.coeff_sub, HahnSeries.coeff_single, h2, h3]
    split_ifs <;> ring
  have hc2 : (enneperTimelikeLaurent n m 2).coeff (-1) =
      (QuadraticAlgebra.omega / 2) * ((if n - m = 0 then (1 : SplitComplex ℝ) else 0) +
        (if n + m = 0 then 1 else 0)) := by
    simp only [enneperTimelikeLaurent_two, HahnSeries.coeff_add, HahnSeries.coeff_single, h2, h3]
    split_ifs <;> ring
  refine ⟨hc0, hc1, hc2, ?_, ?_, ?_⟩
  · rw [hc0]; split_ifs <;> simp
  · rw [hc1, split_half]; split_ifs <;> simp
  · rw [hc2, split_omega_half]
    by_cases ha : n - m = 0 <;> by_cases hb : n + m = 0 <;> simp [ha, hb]

/-- Standard parametrization of the timelike Enneper surface in paraconformal coordinates. -/
noncomputable def timelikeEnneperFormula (u v : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (2 * u) * Real.cosh (2 * v),
    Real.exp u * ((3 * Real.cosh v - Real.exp (2 * u) * Real.cosh (3 * v)) / 3),
    Real.exp u * ((3 * Real.sinh v + Real.exp (2 * u) * Real.sinh (3 * v)) / 3)]

/-- Definitional unfolding of `timelikeEnneperFormula`. -/
theorem timelikeEnneperFormula_def (u v : ℝ) :
    timelikeEnneperFormula u v =
      ![Real.exp (2 * u) * Real.cosh (2 * v),
        Real.exp u * ((3 * Real.cosh v - Real.exp (2 * u) * Real.cosh (3 * v)) / 3),
        Real.exp u * ((3 * Real.sinh v + Real.exp (2 * u) * Real.sinh (3 * v)) / 3)] := by rfl

/-- Standard parametrization of the timelike catenoid `(u, -cosh u cosh v, -cosh u sinh v)`. -/
noncomputable def timelikeCatenoidFormula (u v : ℝ) : Fin 3 → ℝ :=
  ![u, -Real.cosh u * Real.cosh v, -Real.cosh u * Real.sinh v]

/-- Definitional unfolding of `timelikeCatenoidFormula`. -/
theorem timelikeCatenoidFormula_def (u v : ℝ) :
    timelikeCatenoidFormula u v =
      ![u, -Real.cosh u * Real.cosh v, -Real.cosh u * Real.sinh v] := by rfl

/-- `ℰ_t(1, 2)` equals `(1/2) • timelikeEnneperFormula`. -/
theorem enneperTimelike_one_two_eq_timelikeEnneper (u v : ℝ) :
    enneperTimelikeParam 1 2 (uvVec u v) = (1 / 2 : ℝ) • timelikeEnneperFormula u v := by
  have he : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  ext k
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
      timelikeEnneperFormula_def]
  · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
      timelikeEnneperFormula_def, split_half]
    norm_num [← he]; ring
  · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
      timelikeEnneperFormula_def, split_omega_half]
    norm_num [← he]; ring

/-- `ℰ_t(1, 0)` recovers `timelikeCatenoidFormula` via `v ↦ -v` (or `x₃`-reflection). -/
theorem enneperTimelike_one_zero_eq_timelikeCatenoid (u v : ℝ) :
    enneperTimelikeParam 1 0 (uvVec u (-v)) = timelikeCatenoidFormula u v ∧
      ∀ k, enneperTimelikeParam 1 0 (uvVec u v) k =
        ![(1 : ℝ), 1, -1] k * timelikeCatenoidFormula u v k := by
  constructor
  · ext k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
        timelikeCatenoidFormula_def]
    · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
        timelikeCatenoidFormula_def, Real.cosh_eq, split_half]; ring
    · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
        timelikeCatenoidFormula_def, Real.cosh_eq, split_omega_half]; ring
  · intro k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
        timelikeCatenoidFormula_def]
    · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
        timelikeCatenoidFormula_def, Real.cosh_eq, split_half]; ring
    · simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
        timelikeCatenoidFormula_def, Real.cosh_eq, split_omega_half]; ring

/-- Parametrization of the second timelike Enneper surface (`E₁` timelike, `E₂` spacelike). -/
noncomputable def secondTimelikeEnneperFormula (u v : ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * Real.exp (2 * u) * Real.cosh (2 * v),
    -(1 / 6 : ℝ) * Real.exp u * (Real.exp (2 * u) * Real.sinh (3 * v) - 3 * Real.sinh v),
    -(1 / 6 : ℝ) * Real.exp u * (Real.exp (2 * u) * Real.cosh (3 * v) + 3 * Real.cosh v)]

/-- Definitional unfolding of `secondTimelikeEnneperFormula`. -/
theorem secondTimelikeEnneperFormula_def (u v : ℝ) :
    secondTimelikeEnneperFormula u v =
      ![(1 / 2 : ℝ) * Real.exp (2 * u) * Real.cosh (2 * v),
        -(1 / 6 : ℝ) * Real.exp u * (Real.exp (2 * u) * Real.sinh (3 * v) - 3 * Real.sinh v),
        -(1 / 6 : ℝ) * Real.exp u * (Real.exp (2 * u) * Real.cosh (3 * v) + 3 * Real.cosh v)] := by
  rfl

/-- Paracomplex Weierstrass verification for the second timelike Enneper surface with
`g(z) = τ z` and `ω = τ dz`: under `z = exp(u + τ v)`, the Weierstrass 1-form equals
`(e^{2w}, (τ/2)(e^w - e^{3w}), (1/2)(e^w + e^{3w}))`, its primitive's real part recovers
`secondTimelikeEnneperFormula` up to `x₃`-reflection, and the metric factor is
`-(1/4) e^{2u} (1 - e^{2u})²` (degenerating precisely at `u = 0`). -/
theorem secondTimelikeEnneperWeierstrass_match :
    let g : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ QuadraticAlgebra.omega * splitExp w
    let f : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ QuadraticAlgebra.omega * splitExp w
    let F : ℝ → ℝ → Fin 3 → SplitComplex ℝ := fun u v ↦
      ![(1 / 2 : SplitComplex ℝ) * splitExp ⟨2 * u, 2 * v⟩,
        (QuadraticAlgebra.omega / 2) *
          (splitExp ⟨u, v⟩ - QuadraticAlgebra.C (1 / 3 : ℝ) * splitExp ⟨3 * u, 3 * v⟩),
        (1 / 2 : SplitComplex ℝ) *
          (splitExp ⟨u, v⟩ + QuadraticAlgebra.C (1 / 3 : ℝ) * splitExp ⟨3 * u, 3 * v⟩)]
    (∀ w : SplitComplex ℝ,
      timelikeWeierstrassPhi g f w =
        ![splitExp ((2 : ℝ) • w),
          (QuadraticAlgebra.omega / 2) * (splitExp w - splitExp ((3 : ℝ) • w)),
          (1 / 2 : SplitComplex ℝ) * (splitExp w + splitExp ((3 : ℝ) • w))]) ∧
      (∀ (u v : ℝ) (k : Fin 3),
        (F u v k).re = ![(1 : ℝ), 1, -1] k * secondTimelikeEnneperFormula u v k) ∧
      (∀ u v : ℝ,
        (1 / 4 : ℝ) * QuadraticAlgebra.norm (f ⟨u, v⟩) *
            (1 + QuadraticAlgebra.norm (g ⟨u, v⟩)) ^ 2 =
          -(1 / 4 : ℝ) * Real.exp (2 * u) * (1 - Real.exp (2 * u)) ^ 2) := by
  intro g f F
  refine ⟨fun w ↦ ?_, fun u v k ↦ ?_, fun u v ↦ ?_⟩
  · have h2w : splitExp w * splitExp w = splitExp ((2 : ℝ) • w) := by
      rw [← splitExp_add]; congr 1; ext <;> simp <;> ring
    have h3w : splitExp w * splitExp w * splitExp w = splitExp ((3 : ℝ) • w) := by
      rw [← splitExp_add, ← splitExp_add]; congr 1; ext <;> simp <;> ring
    have hg2 : g w ^ 2 = splitExp ((2 : ℝ) • w) := by
      simp only [g, sq]
      calc (QuadraticAlgebra.omega * splitExp w) * (QuadraticAlgebra.omega * splitExp w)
          = (QuadraticAlgebra.omega * QuadraticAlgebra.omega) * (splitExp w * splitExp w) := by ring
        _ = splitExp ((2 : ℝ) • w) := by rw [SplitComplex.omega_mul_omega, one_mul, h2w]
    have hgf : g w * f w = splitExp ((2 : ℝ) • w) := by
      simpa only [f, sq] using hg2
    have h21 : splitExp ((2 : ℝ) • w) * splitExp w = splitExp ((3 : ℝ) • w) := by
      rw [← h2w, h3w]
    funext k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [timelikeWeierstrassPhi_zero, Matrix.cons_val_zero, hgf]
    · simp only [timelikeWeierstrassPhi_one, Matrix.cons_val_one, Matrix.cons_val_zero, hg2, f]
      calc (1 / 2 : SplitComplex ℝ) * (1 - splitExp ((2 : ℝ) • w)) *
            (QuadraticAlgebra.omega * splitExp w)
          = (QuadraticAlgebra.omega / 2) *
              (splitExp w - splitExp ((2 : ℝ) • w) * splitExp w) := by
            ext <;> simp [split_half, split_omega_half] <;> ring
        _ = (QuadraticAlgebra.omega / 2) * (splitExp w - splitExp ((3 : ℝ) • w)) := by rw [h21]
    · simp only [timelikeWeierstrassPhi_two, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hg2, f]
      calc (QuadraticAlgebra.omega / 2) * (1 + splitExp ((2 : ℝ) • w)) *
            (QuadraticAlgebra.omega * splitExp w)
          = (1 / 2 : SplitComplex ℝ) * (QuadraticAlgebra.omega * QuadraticAlgebra.omega) *
              (splitExp w + splitExp ((2 : ℝ) • w) * splitExp w) := by
            ext <;> simp [split_half, split_omega_half] <;> ring
        _ = (1 / 2 : SplitComplex ℝ) * (splitExp w + splitExp ((3 : ℝ) • w)) := by
            rw [SplitComplex.omega_mul_omega, mul_one, h21]
  · have he : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp [F, split_half, secondTimelikeEnneperFormula_def]; ring
    · simp [F, split_omega_half, secondTimelikeEnneperFormula_def, ← he]; ring
    · simp [F, split_half, secondTimelikeEnneperFormula_def, ← he]; ring
  · have hnorm : QuadraticAlgebra.norm (QuadraticAlgebra.omega * splitExp ⟨u, v⟩) =
        -Real.exp (2 * u) := by
      rw [map_mul, SplitComplex.norm_omega, norm_splitExp]; simp
    simp only [f, g, hnorm]
    ring

private lemma orderTop_single_add {a b : ℤ} (hab : a < b) {c d : SplitComplex ℝ} (hc : c ≠ 0) :
    (HahnSeries.single a c + HahnSeries.single b d).orderTop = (a : WithTop ℤ) := by
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support]; simp [hab.ne, hc]
  · intro g hg; rw [HahnSeries.mem_support] at hg
    by_contra hlt; push Not at hlt; exact hg (by simp [show g ≠ a by omega, show g ≠ b by omega])

private lemma orderTop_single_sub {a b : ℤ} (hab : a < b) {c d : SplitComplex ℝ} (hc : c ≠ 0) :
    (HahnSeries.single a c - HahnSeries.single b d).orderTop = (a : WithTop ℤ) := by
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support]; simp [hab.ne, hc]
  · intro g hg; rw [HahnSeries.mem_support] at hg
    by_contra hlt; push Not at hlt; exact hg (by simp [show g ≠ a by omega, show g ≠ b by omega])

/-- Explicit parametrization matching `ℰ_t(1, 2)` (printed alongside `ℰ_t(2, 1)`). -/
noncomputable def line1060Formula (u v : ℝ) : Fin 3 → ℝ :=
  ![(1 / 6 : ℝ) * Real.exp u * (3 * Real.exp u * Real.cosh (2 * v)),
    (1 / 6 : ℝ) * Real.exp u * (-Real.exp (2 * u) * Real.cosh (3 * v) + 3 * Real.cosh v),
    (1 / 6 : ℝ) * Real.exp u * (Real.exp (2 * u) * Real.sinh (3 * v) + 3 * Real.sinh v)]

/-- Definitional unfolding of `line1060Formula`. -/
theorem line1060Formula_def (u v : ℝ) :
    line1060Formula u v =
      ![(1 / 6 : ℝ) * Real.exp u * (3 * Real.exp u * Real.cosh (2 * v)),
        (1 / 6 : ℝ) * Real.exp u * (-Real.exp (2 * u) * Real.cosh (3 * v) + 3 * Real.cosh v),
        (1 / 6 : ℝ) * Real.exp u * (Real.exp (2 * u) * Real.sinh (3 * v) + 3 * Real.sinh v)] := by
  rfl

/-- Pole orders `(0, -2, -2)` at `z = 0`, local non-injectivity of `z ↦ z²` on units near `0`,
and exact identification of `line1060Formula` with `ℰ_t(1, 2)` (distinct from `ℰ_t(2, 1)`). -/
theorem example_Et_two_one :
    ((enneperTimelikeLaurent 2 1 0).orderTop = (0 : ℤ) ∧
      (enneperTimelikeLaurent 2 1 1).orderTop = (-2 : ℤ) ∧
      (enneperTimelikeLaurent 2 1 2).orderTop = (-2 : ℤ)) ∧
      (∀ {r : ℝ}, 0 < r → ∃ z₁ z₂ : SplitComplex ℝ,
        IsUnit z₁ ∧ IsUnit z₂ ∧ z₁.re ^ 2 + z₁.im ^ 2 < r ^ 2 ∧
          z₂.re ^ 2 + z₂.im ^ 2 < r ^ 2 ∧ z₁ ≠ z₂ ∧ z₁ ^ 2 = z₂ ^ 2) ∧
      (∀ u v, line1060Formula u v = enneperTimelikeParam 1 2 (uvVec u v)) ∧
      (line1060Formula 0 0 0 ≠ enneperTimelikeParam 2 1 (uvVec 0 0) 0 ∧
        firstFundForm minkowski3Sign (fun p ↦ line1060Formula (p 0) (p 1)) (uvVec 1 0) 0 0 ≠
          firstFundForm minkowski3Sign (enneperTimelikeParam 2 1) (uvVec 1 0) 0 0) := by
  have heq : ∀ u v, line1060Formula u v = enneperTimelikeParam 1 2 (uvVec u v) := fun u v ↦ by
    rw [enneperTimelike_one_two_eq_timelikeEnneper]
    have he2 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add]; congr 1; ring
    ext k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [line1060Formula_def, timelikeEnneperFormula_def, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      linear_combination (1 / 2 : ℝ) * Real.cosh (2 * v) * he2
    · simp only [line1060Formula_def, timelikeEnneperFormula_def, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · simp only [line1060Formula_def, timelikeEnneperFormula_def, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, heq, ?_, ?_⟩
  · simp [enneperTimelikeLaurent_zero]
  · exact orderTop_single_sub (a := -2) (b := 2) (by norm_num) (c := (1 / 2 : SplitComplex ℝ))
      (by rw [split_half]; norm_num [QuadraticAlgebra.ext_iff])
  · exact orderTop_single_add (a := -2) (b := 2) (by norm_num)
      (c := (QuadraticAlgebra.omega / 2 : SplitComplex ℝ))
      (by rw [split_omega_half]; norm_num [QuadraticAlgebra.ext_iff])
  · intro r hr
    refine ⟨((r / 2 : ℝ) • (1 : SplitComplex ℝ)), -((r / 2 : ℝ) • (1 : SplitComplex ℝ)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
      simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
        smul_eq_mul]
      exact (pow_ne_zero 2 (div_ne_zero hr.ne' two_ne_zero)).isUnit
    · rw [SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, mul_one,
        mul_zero, neg_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, smul_eq_mul, neg_sq]
      exact (pow_ne_zero 2 (div_ne_zero hr.ne' two_ne_zero)).isUnit
    · simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, smul_eq_mul, mul_one, mul_zero]; nlinarith
    · simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, smul_eq_mul,
        mul_one, mul_zero]; nlinarith
    · intro h; have hre := congrArg QuadraticAlgebra.re h; simp at hre; linarith
    · simp
  · simp [line1060Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
      splitExpIntegral_def]
    norm_num
  · have h1 : (fun p ↦ line1060Formula (p 0) (p 1)) = enneperTimelikeParam 1 2 := by
      ext p k; simpa [uvVec_eq] using congrFun (heq (p 0) (p 1)) k
    rw [h1, (enneperTimelikeParam_firstFundForm_and_isMinimal 1 2).1,
      (enneperTimelikeParam_firstFundForm_and_isMinimal 2 1).1]
    simp only [uvVec_zero, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    have hm2 : Real.exp (-2 : ℝ) < Real.exp 2 := Real.exp_strictMono (by norm_num)
    have h24 : Real.exp (2 : ℝ) < Real.exp 4 := Real.exp_strictMono (by norm_num)
    have hlhs : Real.exp (2 * 1 * 1) * (1 + Real.exp (2 * 1 * 1)) ^ 2 =
        Real.exp 2 + 2 * Real.exp 4 + Real.exp 6 := by
      rw [show (2 * (1 : ℝ) * 1) = (2 : ℝ) by norm_num]
      calc Real.exp (2 : ℝ) * (1 + Real.exp 2) ^ 2
          = Real.exp 2 + 2 * (Real.exp 2 * Real.exp 2) +
              Real.exp 2 * (Real.exp 2 * Real.exp 2) := by ring
        _ = Real.exp 2 + 2 * Real.exp 4 + Real.exp 6 := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hrhs : Real.exp (2 * -1 * 1) * (1 + Real.exp (2 * 2 * 1)) ^ 2 =
        Real.exp (-2 : ℝ) + 2 * Real.exp 2 + Real.exp 6 := by
      rw [show (2 * (-1 : ℝ) * 1) = (-2 : ℝ) by norm_num,
        show (2 * (2 : ℝ) * 1) = (4 : ℝ) by norm_num]
      calc Real.exp (-2 : ℝ) * (1 + Real.exp 4) ^ 2
          = Real.exp (-2) + 2 * (Real.exp (-2) * Real.exp 4) +
              Real.exp (-2) * (Real.exp 4 * Real.exp 4) := by ring
        _ = Real.exp (-2 : ℝ) + 2 * Real.exp 2 + Real.exp 6 := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
    intro heq2; push_cast at heq2
    rw [mul_assoc (1 / 4 : ℝ), mul_assoc (1 / 4 : ℝ), hlhs, hrhs] at heq2; linarith

/-- Explicit global parametrization matching `ℰ_t(1, 1)` (congruent to `ℰ_t(1, -1)` via
`(u, v) ↦ (-u, -v)` and reflection `diag(-1, 1, -1)`). -/
noncomputable def line1068Formula (u v : ℝ) : Fin 3 → ℝ :=
  ![Real.exp u * Real.cosh v, (1 / 4 : ℝ) * (2 * u - Real.exp (2 * u) * Real.cosh (2 * v)),
    (1 / 2 : ℝ) * (Real.exp (2 * u) * Real.sinh v * Real.cosh v + v)]

/-- Definitional unfolding of `line1068Formula`. -/
theorem line1068Formula_def (u v : ℝ) :
    line1068Formula u v =
      ![Real.exp u * Real.cosh v, (1 / 4 : ℝ) * (2 * u - Real.exp (2 * u) * Real.cosh (2 * v)),
        (1 / 2 : ℝ) * (Real.exp (2 * u) * Real.sinh v * Real.cosh v + v)] := by rfl

/-- Exact identification of `line1068Formula` with `ℰ_t(1, 1)`, isometry relation to `ℰ_t(1, -1)`,
first fundamental form and global minimality, and witness that `ℰ_t(1, -1)` has a different `φ₃`
from `(τ/2)(z + z⁻¹)`. -/
theorem example_Et_one_neg_one :
    (∀ u v, line1068Formula u v = enneperTimelikeParam 1 1 (uvVec u v)) ∧
      (∀ u v k, line1068Formula u v k =
        ![(-1 : ℝ), 1, -1] k * enneperTimelikeParam 1 (-1) (uvVec (-u) (-v)) k) ∧
      (∀ p, firstFundForm minkowski3Sign (fun q ↦ line1068Formula (q 0) (q 1)) p =
        Matrix.diagonal ![(1 / 4 : ℝ) * (1 + Real.exp (2 * p 0)) ^ 2,
          -(1 / 4 : ℝ) * (1 + Real.exp (2 * p 0)) ^ 2]) ∧
      IsMinimalHypersurfaceOn minkowski3Sign (fun q ↦ line1068Formula (q 0) (q 1))
        (weierstrassUnitNormal (fun q ↦ line1068Formula (q 0) (q 1))) Set.univ ∧
      enneperTimelikePhi 1 (-1) ⟨2, 0⟩ 2 ≠
        (QuadraticAlgebra.omega / 2) * (⟨2, 0⟩ + splitZPow ⟨2, 0⟩ (-1)) := by
  have heq : ∀ u v, line1068Formula u v = enneperTimelikeParam 1 1 (uvVec u v) := fun u v ↦ by
    have hsh := Real.sinh_two_mul v
    ext k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp [line1068Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
        splitExpIntegral_def]
    · simp [line1068Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
        splitExpIntegral_def, split_half]; ring
    · simp [line1068Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
        splitExpIntegral_def, split_omega_half, hsh]; ring
  have heq_fun : (fun q ↦ line1068Formula (q 0) (q 1)) = enneperTimelikeParam 1 1 := by
    ext q k; simpa [uvVec_eq] using congrFun (heq (q 0) (q 1)) k
  refine ⟨heq, fun u v k ↦ ?_, ?_, ?_, ?_⟩
  · have hsh := Real.sinh_two_mul v
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp [line1068Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
        splitExpIntegral_def]
    · simp [line1068Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
        splitExpIntegral_def, split_half]; ring
    · simp [line1068Formula_def, enneperTimelikeParam_def, enneperTimelikeF_def,
        splitExpIntegral_def, split_omega_half, hsh]; ring
  · intro p; rw [heq_fun, (enneperTimelikeParam_firstFundForm_and_isMinimal 1 1).1]; simp
  · rw [heq_fun]; exact (enneperTimelikeParam_firstFundForm_and_isMinimal 1 1).2
  · intro h; have him := congrArg QuadraticAlgebra.im h
    simp [enneperTimelikePhi_def, splitZPow_def, split_omega_half] at him; norm_num at him

/-- Pole orders `(0, -1, -1)` at `z = 0`, residue `(1/2) τ` in `φ₃`, vanishing residue in `φ₁`
(`φ₁ ≡ 1`), and explicit coordinate formulas for `ℰ_t(1, 1)`. -/
theorem example_Et_one_one :
    ((enneperTimelikeLaurent 1 1 0).orderTop = (0 : ℤ) ∧
      (enneperTimelikeLaurent 1 1 1).orderTop = (-1 : ℤ) ∧
      (enneperTimelikeLaurent 1 1 2).orderTop = (-1 : ℤ)) ∧
      ((enneperTimelikeLaurent 1 1 2).coeff (-1)).im = (1 / 2 : ℝ) ∧
      ((enneperTimelikeLaurent 1 1 0).coeff (-1) = 0 ∧
        (∀ z : SplitComplex ℝ, enneperTimelikePhi 1 1 z 0 = 1) ∧
        (∀ u v, enneperTimelikeParam 1 1 (uvVec u v) 0 = Real.exp u * Real.cosh v) ∧
        (∀ u v, enneperTimelikeParam 1 1 (uvVec u v) 2 =
          (1 / 2 : ℝ) * (Real.exp (2 * u) * Real.sinh v * Real.cosh v + v))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [enneperTimelikeLaurent_zero]
  · exact orderTop_single_sub (a := -1) (b := 1) (by norm_num) (c := (1 / 2 : SplitComplex ℝ))
      (by rw [split_half]; norm_num [QuadraticAlgebra.ext_iff])
  · exact orderTop_single_add (a := -1) (b := 1) (by norm_num)
      (c := (QuadraticAlgebra.omega / 2 : SplitComplex ℝ))
      (by rw [split_omega_half]; norm_num [QuadraticAlgebra.ext_iff])
  · rw [(enneperTimelike_residue 1 1).2.2.1, split_omega_half]; norm_num
  · rw [(enneperTimelike_residue 1 1).1]; norm_num
  · intro z; simp [enneperTimelikePhi_def]
  · intro u v; simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def]
  · intro u v; have hsh := Real.sinh_two_mul v
    simp [enneperTimelikeParam_def, enneperTimelikeF_def, splitExpIntegral_def,
      split_omega_half, hsh]; ring

end TimelikeEnneperFamily

end Papers.arxiv_2411_19499
