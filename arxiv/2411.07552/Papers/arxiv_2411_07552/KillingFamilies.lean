module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07552.ModularPotentials
public import Papers.arxiv_2411_07552.ContinuedFractions

/-!
# Restricted `SL(2, ℝ)` Transformations and New Killing Coordinate Families

Formalization of Section 7.1 (`MM01111.tex`, lines 771–880) of *Landscape of Modular Cosmology*
(`arXiv:2411.07552v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Restricted `SL(2, ℝ)` transformations**: `bottomSqSum`, `crossDot`, `restrictedUpperMatrix`,
  `restrictedLowerMatrix`, verifying Choice I and Choice II coordinate transformations,
  `restrictedUpperMatrix_smul_I`, and the `SO(2)` stabilizer decomposition.
* **Killing coordinate families**: `killingFamilyPos` (`τ⁺`) and `killingFamilyNeg` (`τ⁻`), with
  explicit complex expansions `killingFamilyPos_coe`, `killingFamilyNeg_coe`, and
  `killingFamilyNeg_eq_killingFamilyPos_neg`.
* **Inversion erratum disproof and sharp conjugation repair**: `omegaMatrix`,
  `matrix_relation_I_eq_Omega_II_false`, `constraints_I_II_inconsistent`, and the repaired
  `SL(2, ℤ)` conjugation `conjOmega` satisfying `restrictedUpperMatrix_conj_omega` and
  `killingFamilyPos_neg_eq_smul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open Bundle Complex Filter Manifold ModularForm Real Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

section RestrictedSL2R

private theorem sl2Z_coe_smul (g : SL(2, ℤ)) (τ : ℍ) :
    (g : SL(2, ℝ)) • τ = g • τ := by
  rw [← Matrix.SpecialLinearGroup.mapGL_smul, ModularGroup.sl_moeb]
  congr 1

private theorem sl2R_smul_assoc_conj (M : SL(2, ℝ)) (γ : SL(2, ℤ)) (τ : ℍ) :
    M • (γ • τ) = (M * (γ : SL(2, ℝ)) * M⁻¹) • (M • τ) := by
  rw [← sl2Z_coe_smul γ τ, ← mul_smul, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]

/-- Sum of squares `c² + d²` of the bottom row of `g : SL(2, ℤ)`. -/
def bottomSqSum (g : SL(2, ℤ)) : ℝ :=
  (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2

theorem bottomSqSum_def :
    bottomSqSum = fun g : SL(2, ℤ) ↦ (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2 := by
  rfl

@[simp]
theorem bottomSqSum_apply (g : SL(2, ℤ)) :
    bottomSqSum g = (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2 := by
  rfl

theorem one_le_bottomSqSum (g : SL(2, ℤ)) : (1 : ℝ) ≤ bottomSqSum g := by
  rw [bottomSqSum_apply]
  exact_mod_cast one_le_bottom_row_sq_sum g

theorem bottomSqSum_pos (g : SL(2, ℤ)) : 0 < bottomSqSum g :=
  lt_of_lt_of_le one_pos (one_le_bottomSqSum g)

theorem bottomSqSum_ne_zero (g : SL(2, ℤ)) : bottomSqSum g ≠ 0 :=
  (bottomSqSum_pos g).ne'

theorem sqrt_bottomSqSum_pos (g : SL(2, ℤ)) : 0 < Real.sqrt (bottomSqSum g) :=
  Real.sqrt_pos.mpr (bottomSqSum_pos g)

theorem sqrt_bottomSqSum_ne_zero (g : SL(2, ℤ)) : Real.sqrt (bottomSqSum g) ≠ 0 :=
  (sqrt_bottomSqSum_pos g).ne'

/-- Cross inner product `b * d + a * c` of the rows of `g : SL(2, ℤ)`. -/
def crossDot (g : SL(2, ℤ)) : ℝ :=
  (g 0 1 : ℝ) * g 1 1 + (g 0 0 : ℝ) * g 1 0

theorem crossDot_def :
    crossDot = fun g : SL(2, ℤ) ↦ (g 0 1 : ℝ) * g 1 1 + (g 0 0 : ℝ) * g 1 0 := by
  rfl

@[simp]
theorem crossDot_apply (g : SL(2, ℤ)) :
    crossDot g = (g 0 1 : ℝ) * g 1 1 + (g 0 0 : ℝ) * g 1 0 := by
  rfl

/-- Restricted upper-triangular `SL(2, ℝ)` matrix mapping `i` to `g • i`. -/
def restrictedUpperMatrix (g : SL(2, ℤ)) : SL(2, ℝ) :=
  ⟨!![(Real.sqrt (bottomSqSum g))⁻¹, crossDot g / Real.sqrt (bottomSqSum g);
      0, Real.sqrt (bottomSqSum g)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, sub_zero]
    exact inv_mul_cancel₀ (sqrt_bottomSqSum_ne_zero g)⟩

theorem restrictedUpperMatrix_def (g : SL(2, ℤ)) :
    (restrictedUpperMatrix g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(Real.sqrt (bottomSqSum g))⁻¹, crossDot g / Real.sqrt (bottomSqSum g);
        0, Real.sqrt (bottomSqSum g)] := by
  rfl

@[simp]
theorem restrictedUpperMatrix_coe (g : SL(2, ℤ)) :
    (restrictedUpperMatrix g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(Real.sqrt (bottomSqSum g))⁻¹, crossDot g / Real.sqrt (bottomSqSum g);
        0, Real.sqrt (bottomSqSum g)] := by
  rfl

/-- Restricted `SL(2, ℝ)` constraints (`MM01111.tex:817–818`): `γ = 0`, `α δ = 1`, `δ² = c² + d²`,
and `β δ = bd + ac`. -/
theorem restrictedUpperMatrix_constraints (g : SL(2, ℤ)) :
    let M := restrictedUpperMatrix g
    M 1 0 = 0 ∧ M 0 0 * M 1 1 = 1 ∧ M 1 1 ^ 2 = bottomSqSum g ∧
      M 0 1 * M 1 1 = crossDot g := by
  have hs : Real.sqrt (bottomSqSum g) ≠ 0 := sqrt_bottomSqSum_ne_zero g
  have hcoe := restrictedUpperMatrix_coe g
  have h00 : restrictedUpperMatrix g 0 0 = (Real.sqrt (bottomSqSum g))⁻¹ :=
    congrFun (congrFun hcoe 0) 0
  have h01 : restrictedUpperMatrix g 0 1 = crossDot g / Real.sqrt (bottomSqSum g) :=
    congrFun (congrFun hcoe 0) 1
  have h10 : restrictedUpperMatrix g 1 0 = 0 := congrFun (congrFun hcoe 1) 0
  have h11 : restrictedUpperMatrix g 1 1 = Real.sqrt (bottomSqSum g) :=
    congrFun (congrFun hcoe 1) 1
  refine ⟨h10, ?_, ?_, ?_⟩
  · rw [h00, h11, inv_mul_cancel₀ hs]
  · rw [h11, Real.sq_sqrt (bottomSqSum_pos g).le]
  · rw [h01, h11, div_mul_cancel₀ _ hs]

/-- Choice I derivation (`MM01111.tex:806–808`): any upper-triangular `M : SL(2, ℝ)` acts on `ℍ`
as `τ / δ² + β δ / δ²`. -/
theorem choiceI_smul_coe {M : SL(2, ℝ)} (hγ : M 1 0 = 0) (τ : ℍ) :
    ((M • τ : ℍ) : ℂ) =
      (τ : ℂ) / (M 1 1 : ℂ) ^ 2 + (M 0 1 * M 1 1 : ℂ) / (M 1 1 : ℂ) ^ 2 := by
  have hdet : (M 0 0 : ℂ) * M 1 1 = 1 := by
    have hd := M.det_coe
    rw [Matrix.det_fin_two, hγ, mul_zero, sub_zero] at hd
    exact_mod_cast hd
  have h11 : (M 1 1 : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero hγ τ]
  field_simp [h11]
  linear_combination ((M 0 0 : ℂ) * M 1 1 + 1) * (τ : ℂ) * hdet +
    (M 0 1 : ℂ) * M 1 1 * hdet

/-- Explicit Möbius action of `restrictedUpperMatrix g` on `ℍ`. -/
theorem restrictedUpperMatrix_smul_coe (g : SL(2, ℤ)) (τ : ℍ) :
    ((restrictedUpperMatrix g • τ : ℍ) : ℂ) =
      (τ : ℂ) / (bottomSqSum g : ℂ) + (crossDot g : ℂ) / (bottomSqSum g : ℂ) := by
  have hc := (restrictedUpperMatrix_constraints g).1
  have hsq : (restrictedUpperMatrix g 1 1 : ℂ) ^ 2 = (bottomSqSum g : ℂ) := by
    exact_mod_cast (restrictedUpperMatrix_constraints g).2.2.1
  have hcd : (restrictedUpperMatrix g 0 1 * restrictedUpperMatrix g 1 1 : ℂ) =
      (crossDot g : ℂ) := by
    exact_mod_cast (restrictedUpperMatrix_constraints g).2.2.2
  rw [choiceI_smul_coe hc τ, hsq, hcd]

/-- `restrictedUpperMatrix g` maps `i` to the rational saddle point `g • i`. -/
theorem restrictedUpperMatrix_smul_I (g : SL(2, ℤ)) :
    restrictedUpperMatrix g • UpperHalfPlane.I = g • UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [restrictedUpperMatrix_smul_coe, sl2Z_smul_I_coe, UpperHalfPlane.coe_I]
  simp only [bottomSqSum_apply, crossDot_apply]
  push_cast
  ring

/-- The mismatch `(restrictedUpperMatrix g)⁻¹ * g` lies in the stabilizer `SO(2)` of `i`. -/
theorem restrictedUpperMatrix_inv_mul_smul_I (g : SL(2, ℤ)) :
    ((restrictedUpperMatrix g)⁻¹ * (g : SL(2, ℝ))) • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [mul_smul, sl2Z_coe_smul, ← restrictedUpperMatrix_smul_I, inv_smul_smul]

private theorem restrictedUpperMatrix_inv_coe (g : SL(2, ℤ)) :
    (((restrictedUpperMatrix g)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt (bottomSqSum g), -(crossDot g) / Real.sqrt (bottomSqSum g);
        0, (Real.sqrt (bottomSqSum g))⁻¹] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, restrictedUpperMatrix_coe, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  ring

/-- Explicit `SO(2)` rotation form of `(restrictedUpperMatrix g)⁻¹ * g`. -/
theorem restrictedUpperMatrix_inv_mul_rotation (g : SL(2, ℤ)) :
    let K := (restrictedUpperMatrix g)⁻¹ * (g : SL(2, ℝ))
    K 0 0 = K 1 1 ∧ K 0 1 = -K 1 0 ∧ K 0 0 ^ 2 + K 1 0 ^ 2 = 1 := by
  set s := Real.sqrt (bottomSqSum g)
  have hs_ne : s ≠ 0 := sqrt_bottomSqSum_ne_zero g
  have hs_sq : s ^ 2 = (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2 := by
    simpa [s, bottomSqSum_apply] using Real.sq_sqrt (bottomSqSum_pos g).le
  have hdet : (g 0 0 : ℝ) * g 1 1 - (g 0 1 : ℝ) * g 1 0 = 1 := by
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hinv := restrictedUpperMatrix_inv_coe g
  have hmul := Matrix.SpecialLinearGroup.coe_mul (restrictedUpperMatrix g)⁻¹ (g : SL(2, ℝ))
  have h00 : ((restrictedUpperMatrix g)⁻¹ * (g : SL(2, ℝ))) 0 0 = (g 1 1 : ℝ) / s := by
    rw [hmul, hinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom,
      crossDot_apply]
    change s * (g 0 0 : ℝ) + -((g 0 1 : ℝ) * g 1 1 + g 0 0 * g 1 0) / s * g 1 0 = (g 1 1 : ℝ) / s
    field_simp [hs_ne]
    rw [hs_sq]
    linear_combination (g 1 1 : ℝ) * hdet
  have h01 : ((restrictedUpperMatrix g)⁻¹ * (g : SL(2, ℝ))) 0 1 = -(g 1 0 : ℝ) / s := by
    rw [hmul, hinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom,
      crossDot_apply]
    change s * (g 0 1 : ℝ) + -((g 0 1 : ℝ) * g 1 1 + g 0 0 * g 1 0) / s * g 1 1 = -(g 1 0 : ℝ) / s
    field_simp [hs_ne]
    rw [hs_sq]
    linear_combination -(g 1 0 : ℝ) * hdet
  have h10 : ((restrictedUpperMatrix g)⁻¹ * (g : SL(2, ℝ))) 1 0 = (g 1 0 : ℝ) / s := by
    rw [hmul, hinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom, zero_mul,
      zero_add]
    exact inv_mul_eq_div _ _
  have h11 : ((restrictedUpperMatrix g)⁻¹ * (g : SL(2, ℝ))) 1 1 = (g 1 1 : ℝ) / s := by
    rw [hmul, hinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom, zero_mul,
      zero_add]
    exact inv_mul_eq_div _ _
  refine ⟨h00.trans h11.symm, by rw [h01, h10, neg_div], ?_⟩
  rw [h00, h10]
  field_simp [hs_ne]
  linarith [hs_sq]

/-- Choice II derivation (`MM01111.tex:845–854`): any `M : SL(2, ℝ)` with `M 1 1 = 0`,
`M 1 0 * M 0 1 = -1`, `(M 1 0)² = c² + d²`, and `M 0 0 * M 1 0 = bd + ac` maps `i e^Φ` to
`i e^{-Φ} / (c² + d²) + (bd + ac) / (c² + d²)`. -/
theorem choiceII_smul_killingDiffeo (g : SL(2, ℤ)) {M : SL(2, ℝ)} (hδ : M 1 1 = 0)
    (hγβ : M 1 0 * M 0 1 = -1) (hγ2 : M 1 0 ^ 2 = bottomSqSum g)
    (hαγ : M 0 0 * M 1 0 = crossDot g) (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    ((M • killingDiffeo α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (-(kappa α * (p.1.1 - Complex.I * p.1.2))) /
        (bottomSqSum g : ℂ) + (crossDot g : ℂ) / (bottomSqSum g : ℂ) := by
  have hγ_ne_r : M 1 0 ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at hγ2
    exact (bottomSqSum_ne_zero g) hγ2.symm
  have hγ_ne : (M 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne_r
  have hexp_ne : Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hγ2c : (M 1 0 : ℂ) ^ 2 = (bottomSqSum g : ℂ) := by exact_mod_cast hγ2
  have hαγc : (M 0 0 : ℂ) * M 1 0 = (crossDot g : ℂ) := by exact_mod_cast hαγ
  have hγβc : (M 1 0 : ℂ) * M 0 1 = -1 := by exact_mod_cast hγβ
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, killingDiffeo_coe, killingComplex_apply]
  have hδc : (M 1 1 : ℂ) = 0 := by exact_mod_cast hδ
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hδc, add_zero, Complex.exp_neg]
  have hden : (M 1 0 : ℂ) * (Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2))) ≠
      0 :=
    mul_ne_zero hγ_ne (mul_ne_zero Complex.I_ne_zero hexp_ne)
  rw [← hγ2c, ← hαγc]
  field_simp [hden, hγ_ne, hexp_ne]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination hγβc - hI

/-- Explicit Choice II realization `restrictedUpperMatrix g * S` satisfying
`MM01111.tex:852–854`. -/
def restrictedLowerMatrix (g : SL(2, ℤ)) : SL(2, ℝ) :=
  restrictedUpperMatrix g * (ModularGroup.S : SL(2, ℝ))

theorem restrictedLowerMatrix_def (g : SL(2, ℤ)) :
    restrictedLowerMatrix g = restrictedUpperMatrix g * (ModularGroup.S : SL(2, ℝ)) := by
  rfl

theorem restrictedLowerMatrix_coe (g : SL(2, ℤ)) :
    (restrictedLowerMatrix g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![crossDot g / Real.sqrt (bottomSqSum g), -(Real.sqrt (bottomSqSum g))⁻¹;
        Real.sqrt (bottomSqSum g), 0] := by
  rw [restrictedLowerMatrix_def, Matrix.SpecialLinearGroup.coe_mul, restrictedUpperMatrix_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

theorem restrictedLowerMatrix_constraints (g : SL(2, ℤ)) :
    let M := restrictedLowerMatrix g
    M 1 1 = 0 ∧ M 1 0 * M 0 1 = -1 ∧ M 1 0 ^ 2 = bottomSqSum g ∧
      M 0 0 * M 1 0 = crossDot g := by
  have hs : Real.sqrt (bottomSqSum g) ≠ 0 := sqrt_bottomSqSum_ne_zero g
  have hcoe := restrictedLowerMatrix_coe g
  have h00 : restrictedLowerMatrix g 0 0 = crossDot g / Real.sqrt (bottomSqSum g) :=
    congrFun (congrFun hcoe 0) 0
  have h01 : restrictedLowerMatrix g 0 1 = -(Real.sqrt (bottomSqSum g))⁻¹ :=
    congrFun (congrFun hcoe 0) 1
  have h10 : restrictedLowerMatrix g 1 0 = Real.sqrt (bottomSqSum g) :=
    congrFun (congrFun hcoe 1) 0
  have h11 : restrictedLowerMatrix g 1 1 = 0 := congrFun (congrFun hcoe 1) 1
  refine ⟨h11, ?_, ?_, ?_⟩
  · rw [h10, h01, mul_neg, mul_inv_cancel₀ hs]
  · rw [h10, Real.sq_sqrt (bottomSqSum_pos g).le]
  · rw [h00, h10, div_mul_cancel₀ _ hs]

end RestrictedSL2R

section KillingCoordinateFamilies

/-- The new Killing coordinate chart `τ⁺[a,b,c,d]` centered at the saddle point `g • i`. -/
def killingFamilyPos (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    ↥(killingStrip α) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ ℍ :=
  (killingDiffeo α hα).trans (sl2R_riemannianIsometry (restrictedUpperMatrix g)).toDiffeomorph

theorem killingFamilyPos_def (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    killingFamilyPos g α hα =
      (killingDiffeo α hα).trans
        (sl2R_riemannianIsometry (restrictedUpperMatrix g)).toDiffeomorph := by
  rfl

@[simp]
theorem killingFamilyPos_apply (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    killingFamilyPos g α hα p = restrictedUpperMatrix g • killingDiffeo α hα p := by
  change (sl2R_riemannianIsometry (restrictedUpperMatrix g)).toDiffeomorph (killingDiffeo α hα p) =
    _
  rw [TauCeti.RiemannianIsometry.coe_toDiffeomorph, sl2R_riemannianIsometry_apply]

/-- Complex formula (`MM01111.tex:812`) for `killingFamilyPos`: `i e^Φ / (c² + d²) + (bd + ac) /
(c² + d²)`. -/
theorem killingFamilyPos_coe (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    ((killingFamilyPos g α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (kappa α * (p.1.1 - Complex.I * p.1.2)) / (bottomSqSum g : ℂ) +
        (crossDot g : ℂ) / (bottomSqSum g : ℂ) := by
  rw [killingFamilyPos_apply, restrictedUpperMatrix_smul_coe, killingDiffeo_coe,
    killingComplex_apply]

theorem killingFamilyPos_re (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingFamilyPos g α hα p).re =
      (Real.exp (kappa α * p.1.1) * Real.sin (kappa α * p.1.2) + crossDot g) / bottomSqSum g := by
  rw [← UpperHalfPlane.coe_re, killingFamilyPos_apply, restrictedUpperMatrix_smul_coe,
    Complex.add_re]
  have hr1 : (((killingDiffeo α hα p : ℍ) : ℂ) / (bottomSqSum g : ℂ)).re =
      (killingDiffeo α hα p).re / bottomSqSum g := by
    rw [Complex.div_ofReal_re, UpperHalfPlane.coe_re]
  have hr2 : ((crossDot g : ℂ) / (bottomSqSum g : ℂ)).re = crossDot g / bottomSqSum g := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hr1, hr2, killingDiffeo_re, add_div]

theorem killingFamilyPos_im (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingFamilyPos g α hα p).im =
      Real.exp (kappa α * p.1.1) * Real.cos (kappa α * p.1.2) / bottomSqSum g := by
  rw [← UpperHalfPlane.coe_im, killingFamilyPos_apply, restrictedUpperMatrix_smul_coe,
    Complex.add_im]
  have hi1 : (((killingDiffeo α hα p : ℍ) : ℂ) / (bottomSqSum g : ℂ)).im =
      (killingDiffeo α hα p).im / bottomSqSum g := by
    rw [Complex.div_ofReal_im, UpperHalfPlane.coe_im]
  have hi2 : ((crossDot g : ℂ) / (bottomSqSum g : ℂ)).im = 0 := by
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  rw [hi1, hi2, add_zero, killingDiffeo_im]

/-- The inverted Killing coordinate chart `τ⁻[a,b,c,d]` centered at `g • i`. -/
def killingFamilyNeg (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    ↥(killingStrip α) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ ℍ :=
  ((killingDiffeo α hα).trans modularS_riemannianIsometry.toDiffeomorph).trans
    (sl2R_riemannianIsometry (restrictedUpperMatrix g)).toDiffeomorph

theorem killingFamilyNeg_def (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    killingFamilyNeg g α hα =
      ((killingDiffeo α hα).trans modularS_riemannianIsometry.toDiffeomorph).trans
        (sl2R_riemannianIsometry (restrictedUpperMatrix g)).toDiffeomorph := by
  rfl

@[simp]
theorem killingFamilyNeg_apply (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    killingFamilyNeg g α hα p =
      restrictedUpperMatrix g • (ModularGroup.S • killingDiffeo α hα p) := by
  change (sl2R_riemannianIsometry (restrictedUpperMatrix g)).toDiffeomorph
      (modularS_riemannianIsometry.toDiffeomorph (killingDiffeo α hα p)) = _
  rw [TauCeti.RiemannianIsometry.coe_toDiffeomorph, TauCeti.RiemannianIsometry.coe_toDiffeomorph,
    sl2R_riemannianIsometry_apply, modularS_riemannianIsometry_apply]

/-- Relation `τ⁻(φ̃, ϑ) = τ⁺(-φ̃, -ϑ)` (`Φ ↦ -Φ`). -/
theorem killingFamilyNeg_eq_killingFamilyPos_neg (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    killingFamilyNeg g α hα p =
      killingFamilyPos g α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩ := by
  rw [killingFamilyNeg_apply, killingFamilyPos_apply, killingDiffeo_neg]

/-- Complex formula (`MM01111.tex:828, 840`) for `killingFamilyNeg`:
`i e^{-Φ} / (c² + d²) + (bd + ac) / (c² + d²)`. -/
theorem killingFamilyNeg_coe (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    ((killingFamilyNeg g α hα p : ℍ) : ℂ) =
      Complex.I * Complex.exp (-(kappa α * (p.1.1 - Complex.I * p.1.2))) / (bottomSqSum g : ℂ) +
        (crossDot g : ℂ) / (bottomSqSum g : ℂ) := by
  rw [killingFamilyNeg_eq_killingFamilyPos_neg, killingFamilyPos_coe]
  simp only [Complex.ofReal_neg]
  congr 4
  ring

end KillingCoordinateFamilies

section ErrataAndRepair

/-- The inversion matrix `Ω = !![0, 1; -1, 0] = -S` in `SL(2, ℤ)` (`MM01111.tex:864`). -/
def omegaMatrix : SL(2, ℤ) :=
  -ModularGroup.S

theorem omegaMatrix_def : omegaMatrix = -ModularGroup.S := by
  rfl

@[simp]
theorem omegaMatrix_coe :
    (omegaMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
  rw [omegaMatrix_def, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem omegaMatrix_smul (τ : ℍ) : omegaMatrix • τ = ModularGroup.S • τ := by
  rw [omegaMatrix_def, ModularGroup.SL_neg_smul]

/-- Disproof of the matrix equation `I = Ω · II` in `MM01111.tex:861–864`: for all real `α, β, γ, δ`
with `α * δ = 1`, `!![α, β; 0, δ] ≠ Ω * !![-β, α; 0, γ]`. -/
theorem matrix_relation_I_eq_Omega_II_false :
    ∀ α β γ δ : ℝ, α * δ = 1 →
      !![α, β; 0, δ] ≠ (omegaMatrix : Matrix (Fin 2) (Fin 2) ℝ) * !![-β, α; 0, γ] := by
  intro α β γ δ hαδ heq
  have h00 := congrFun (congrFun heq 0) 0
  have hΩ : (omegaMatrix : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [omegaMatrix_def, ModularGroup.coe_S]
  rw [hΩ] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    zero_mul, one_mul, zero_add] at h00
  rw [h00, zero_mul] at hαδ
  norm_num at hαδ

/-- Even without `γ = δ`, the combined Choice I / Choice II constraints `α * δ = 1`,
`γ * β = -1`, and `β * δ = α * γ` are inconsistent over `ℝ`. -/
theorem constraints_I_II_inconsistent_strong :
    ¬ ∃ α β γ δ : ℝ, α * δ = 1 ∧ γ * β = -1 ∧ β * δ = α * γ := by
  rintro ⟨α, β, γ, δ, h1, h2, h4⟩
  have hmul : (α * δ) * (γ * β) = (β * δ) * (α * γ) := by ring
  rw [h1, h2, h4] at hmul
  nlinarith [sq_nonneg (α * γ)]

/-- Disproof of the combined scalar constraints in `MM01111.tex:862, 868`: no real tuple
`(α, β, γ, δ)` satisfies `α * δ = 1`, `γ * β = -1`, `γ = δ`, and `β * δ = α * γ`. -/
theorem constraints_I_II_inconsistent :
    ¬ ∃ α β γ δ : ℝ, α * δ = 1 ∧ γ * β = -1 ∧ γ = δ ∧ β * δ = α * γ :=
  fun ⟨α, β, γ, δ, h1, h2, _, h4⟩ ↦
    constraints_I_II_inconsistent_strong ⟨α, β, γ, δ, h1, h2, h4⟩

/-- Sharp `SL(2, ℤ)` conjugation repair `g * Ω * g⁻¹` relating `τ⁺` and `τ⁻`. -/
def conjOmega (g : SL(2, ℤ)) : SL(2, ℤ) :=
  g * omegaMatrix * g⁻¹

theorem conjOmega_def (g : SL(2, ℤ)) : conjOmega g = g * omegaMatrix * g⁻¹ := by
  rfl

theorem conjOmega_coe (g : SL(2, ℤ)) :
    (conjOmega g : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-(g 0 1 * g 1 1 + g 0 0 * g 1 0), g 0 0 ^ 2 + g 0 1 ^ 2;
        -(g 1 0 ^ 2 + g 1 1 ^ 2), g 0 1 * g 1 1 + g 0 0 * g 1 0] := by
  have hinv : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv g, Matrix.adjugate_fin_two]
  rw [conjOmega_def, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    omegaMatrix_coe, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact `SL(2, ℝ)` conjugation identity: conjugating `Ω` by `restrictedUpperMatrix g` gives the
integral matrix `conjOmega g ∈ SL(2, ℤ)`. -/
theorem restrictedUpperMatrix_conj_omega (g : SL(2, ℤ)) :
    restrictedUpperMatrix g * (omegaMatrix : SL(2, ℝ)) * (restrictedUpperMatrix g)⁻¹ =
      (conjOmega g : SL(2, ℝ)) := by
  apply Subtype.ext
  have hs_ne : Real.sqrt (bottomSqSum g) ≠ 0 := sqrt_bottomSqSum_ne_zero g
  have hs_sq : Real.sqrt (bottomSqSum g) ^ 2 = bottomSqSum g :=
    Real.sq_sqrt (bottomSqSum_pos g).le
  have hdet : (g 0 0 : ℝ) * g 1 1 - (g 0 1 : ℝ) * g 1 0 = 1 := by
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hcd_sq : crossDot g ^ 2 + 1 =
      ((g 0 0 : ℝ) ^ 2 + (g 0 1 : ℝ) ^ 2) * bottomSqSum g := by
    rw [crossDot_apply, bottomSqSum_apply]
    linear_combination -(1 + ((g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0)) * hdet
  have hinv := restrictedUpperMatrix_inv_coe g
  have hω : ((omegaMatrix : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [omegaMatrix_def, ModularGroup.coe_S]
  have hconj : ((conjOmega g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-crossDot g, (g 0 0 : ℝ) ^ 2 + (g 0 1 : ℝ) ^ 2;
        -bottomSqSum g, crossDot g] := by
    change ((conjOmega g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = _
    rw [conjOmega_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossDot_apply, bottomSqSum_apply]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    restrictedUpperMatrix_coe, hω, hinv, hconj]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero,
      zero_mul, add_zero, zero_add, neg_mul, mul_neg]
  · rw [mul_one, div_mul_cancel₀ _ hs_ne]
  · rw [mul_one, mul_one, div_mul_div_comm, ← sq, mul_neg, neg_div, neg_neg, ← sq, hs_sq,
      ← sq, inv_pow, hs_sq, ← one_div, ← add_div, hcd_sq,
      mul_div_cancel_right₀ _ (bottomSqSum_ne_zero g)]
  · rw [mul_one, ← sq, hs_sq]
  · rw [mul_one, mul_div_cancel₀ _ hs_ne, neg_neg]

/-- In `killingFamilyPos`, the inversion `Φ ↦ -Φ` is the `SL(2, ℤ)` transformation `conjOmega g`. -/
theorem killingFamilyPos_neg_eq_smul (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    killingFamilyPos g α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩ =
      conjOmega g • killingFamilyPos g α hα p := by
  rw [killingFamilyPos_apply, killingFamilyPos_apply, killingDiffeo_neg, ← omegaMatrix_smul,
    sl2R_smul_assoc_conj, restrictedUpperMatrix_conj_omega, sl2Z_coe_smul]

/-- `killingFamilyNeg` is the `SL(2, ℤ)` image `conjOmega g • killingFamilyPos`. -/
theorem killingFamilyNeg_eq_smul (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    killingFamilyNeg g α hα p = conjOmega g • killingFamilyPos g α hα p := by
  rw [killingFamilyNeg_eq_killingFamilyPos_neg, killingFamilyPos_neg_eq_smul]

end ErrataAndRepair

end Papers.arxiv_2411_07552
