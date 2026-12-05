module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, Marijan Markovic,
   "Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on
   Geometric Deep Learning", arXiv:2407.16733 (v1), https://arxiv.org/abs/2407.16733. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2407_16733.ConformallyNaturalFamily
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The Matrix Group `SU(1,1)`, `PSU(1,1) ≃* Aut(𝔻)`, and `SU(1,1) / SO(2) ≃ 𝔻`

This module formalizes the group-theoretic identifications in Section 2 (line 118) and Section 4
(line 419) of `Conf-Nat.tex` (`arXiv:2407.16733v1`), proved under
standard Lean axioms:

1. **The matrix group `SU(1,1)`**: defined on the canonical carrier
   `Matrix.SpecialLinearGroup (Fin 2) ℂ` as the subgroup preserving the indefinite Hermitian form
   `su11SignatureMatrix = !![1, 0; 0, -1]`, together with its explicit entrywise characterization
   (`mem_SU11_iff_entries`).
2. **Projective isomorphism `PSU(1,1) ≃* Aut(𝔻)`** (Section 2, line 118): the quotient
   `PSU11 = SU11 ⧸ {±I}`, the fractional linear Möbius map `su11Moebius`, the surjective
   homomorphism `su11ToUnitDiscAut : SU11 →* TauCeti.unitDiscAut` with kernel `{±I}`, and the
   induced group isomorphism `psu11MulEquivUnitDiscAut : PSU11 ≃* TauCeti.unitDiscAut`.
3. **Homogeneous space `SU(1,1) / SO(2) ≃ 𝔻` and coherent-state generation** (Section 4, line 419):
   the transitive action of `SU11` on `Complex.UnitDisc`, the stabilizer identification
   `SO(2) ≃* S¹ ≃* Stab_{SU(1,1)}(0)` (`so2MulEquivSU11Stabilizer`), the homogeneous-space
   bijection `SU11 ⧸ Stab_{SU(1,1)}(0) ≃ Complex.UnitDisc`, rotational invariance of the ground
   state `confNatMeasure α 0`, and `SU(1,1)`-equivariant generation of `confNatMeasure α a` from
   the ground state (`map_confNatMeasure_su11`, `exists_su11_map_confNatMeasure_zero`).
-/

public section

namespace Papers.arxiv_2407_16733

open Complex Matrix MeasureTheory
open scoped Matrix

/-! ### 1. The Matrix Group `SU(1,1)` -/

/-- The indefinite Hermitian signature matrix `J = diag(1, -1)` defining `SU(1,1)`. -/
def su11SignatureMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Defining formula for `su11SignatureMatrix`. -/
theorem su11SignatureMatrix_def : su11SignatureMatrix = !![(1 : ℂ), 0; 0, -1] := by rfl

private theorem su11SignatureMatrix_mul_self :
    su11SignatureMatrix * su11SignatureMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su11SignatureMatrix_def, Matrix.mul_apply]

/-- The indefinite special unitary group `SU(1,1) ≤ SL(2, ℂ)` preserving `su11SignatureMatrix`. -/
def SU11 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {M | (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
    (M : Matrix (Fin 2) (Fin 2) ℂ) = su11SignatureMatrix}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change ((A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        su11SignatureMatrix * ((A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ)) =
      su11SignatureMatrix
    rw [Matrix.conjTranspose_mul]
    calc
      (B : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
          ((A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ))
        = (B : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
              (A : Matrix (Fin 2) (Fin 2) ℂ)) * (B : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (B : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
            (B : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hA]
      _ = su11SignatureMatrix := hB
  inv_mem' {A} hA := by
    let Ai : Matrix (Fin 2) (Fin 2) ℂ := (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    change Aiᴴ * su11SignatureMatrix * Ai = su11SignatureMatrix
    have hmul : (A : Matrix (Fin 2) (Fin 2) ℂ) * Ai = 1 := by
      dsimp only [Ai]
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hmulH : Aiᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
    calc
      Aiᴴ * su11SignatureMatrix * Ai
        = Aiᴴ * ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
            (A : Matrix (Fin 2) (Fin 2) ℂ)) * Ai := by rw [hA]
      _ = (Aiᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) * su11SignatureMatrix *
            ((A : Matrix (Fin 2) (Fin 2) ℂ) * Ai) := by simp only [Matrix.mul_assoc]
      _ = su11SignatureMatrix := by rw [hmulH, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Membership criterion for `SU11`. -/
@[simp]
theorem mem_SU11_iff (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    M ∈ SU11 ↔ (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
      (M : Matrix (Fin 2) (Fin 2) ℂ) = su11SignatureMatrix := by exact Iff.rfl

private theorem complex_mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 :=
  Complex.mul_conj' z

private theorem complex_conj_mul_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, complex_mul_conj_eq_norm_sq]

/-- Explicit entrywise characterization of `SU(1,1)` inside `SL(2, ℂ)`:
`M = !![α, β; conj β, conj α]` with `‖α‖ ^ 2 - ‖β‖ ^ 2 = 1`. -/
theorem mem_SU11_iff_entries (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    M ∈ SU11 ↔ M 1 1 = starRingEnd ℂ (M 0 0) ∧ M 1 0 = starRingEnd ℂ (M 0 1) ∧
      ‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2 = 1 := by
  constructor
  · intro hM
    rw [mem_SU11_iff] at hM
    let Mi : Matrix (Fin 2) (Fin 2) ℂ := (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℂ) * Mi = 1 := by
      dsimp only [Mi]
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hJ : su11SignatureMatrix * (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix = Mi := by
      calc
        su11SignatureMatrix * (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix
          = (su11SignatureMatrix * (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix) *
              ((M : Matrix (Fin 2) (Fin 2) ℂ) * Mi) := by rw [hmul, Matrix.mul_one]
        _ = (su11SignatureMatrix *
              ((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix *
                (M : Matrix (Fin 2) (Fin 2) ℂ))) * Mi := by simp only [Matrix.mul_assoc]
        _ = (su11SignatureMatrix * su11SignatureMatrix) * Mi := by rw [hM]
        _ = Mi := by rw [su11SignatureMatrix_mul_self, Matrix.one_mul]
    have h00 := congr_fun (congr_fun hJ 0) 0
    have h10 := congr_fun (congr_fun hJ 1) 0
    change (su11SignatureMatrix * (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix) 0 0 =
      ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h00
    change (su11SignatureMatrix * (M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * su11SignatureMatrix) 1 0 =
      ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 at h10
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h00 h10
    simp only [su11SignatureMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_def] at h00 h10
    have h11 : M 1 1 = starRingEnd ℂ (M 0 0) := by simpa using h00.symm
    have h10' : M 1 0 = starRingEnd ℂ (M 0 1) := by
      have : -starRingEnd ℂ (M 0 1) = -M 1 0 := by simpa using h10
      exact neg_inj.mp this.symm
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have hd := M.det_coe
      rwa [Matrix.det_fin_two] at hd
    rw [h11, h10', complex_mul_conj_eq_norm_sq, complex_mul_conj_eq_norm_sq] at hdet
    exact ⟨h11, h10', by exact_mod_cast hdet⟩
  · rintro ⟨h11, h10, hnorm⟩
    rw [mem_SU11_iff]
    have hnormC : (‖M 0 0‖ : ℂ) ^ 2 - (‖M 0 1‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, su11SignatureMatrix_def, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_def, mul_one,
        mul_zero, add_zero, zero_add, mul_neg, neg_mul]
    · rw [h10, complex_conj_mul_eq_norm_sq, Complex.conj_conj, complex_mul_conj_eq_norm_sq]
      linear_combination hnormC
    · rw [h10, h11, Complex.conj_conj]; ring
    · rw [h10, h11, Complex.conj_conj]; ring
    · rw [h11, complex_conj_mul_eq_norm_sq, Complex.conj_conj, complex_mul_conj_eq_norm_sq]
      linear_combination -hnormC

/-- The `(1, 1)` entry of an element of `SU(1,1)` is the conjugate of its `(0, 0)` entry. -/
theorem su11_entry_one_one (g : SU11) : g.1 1 1 = starRingEnd ℂ (g.1 0 0) :=
  ((mem_SU11_iff_entries g.1).mp g.2).1

/-- The `(1, 0)` entry of an element of `SU(1,1)` is the conjugate of its `(0, 1)` entry. -/
theorem su11_entry_one_zero (g : SU11) : g.1 1 0 = starRingEnd ℂ (g.1 0 1) :=
  ((mem_SU11_iff_entries g.1).mp g.2).2.1

/-- The entrywise norm identity `‖g 0 0‖ ^ 2 - ‖g 0 1‖ ^ 2 = 1` for `g : SU11`. -/
theorem su11_entry_norm_sq_sub (g : SU11) : ‖g.1 0 0‖ ^ 2 - ‖g.1 0 1‖ ^ 2 = 1 :=
  ((mem_SU11_iff_entries g.1).mp g.2).2.2

/-- The `(0, 0)` entry of any `g ∈ SU(1,1)` is nonzero. -/
theorem su11_entry_zero_zero_ne_zero (g : SU11) : g.1 0 0 ≠ 0 := by
  intro h0
  have h := su11_entry_norm_sq_sub g
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at h
  linarith [sq_nonneg ‖g.1 0 1‖]

/-- For any `g ∈ SU(1,1)`, the ratio `g 0 1 / g 0 0` lies in the open unit disc. -/
theorem norm_su11_entry_div_lt_one (g : SU11) : ‖g.1 0 1 / g.1 0 0‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (su11_entry_zero_zero_ne_zero g))]
  have hsq : ‖g.1 0 1‖ ^ 2 < ‖g.1 0 0‖ ^ 2 := by linarith [su11_entry_norm_sq_sub g]
  nlinarith [norm_nonneg (g.1 0 1), norm_nonneg (g.1 0 0)]

/-! ### 2. The Projective Group `PSU(1,1)` and `PSU(1,1) ≃* Aut(𝔻)` -/

/-- The central involution `-I` in `SU(1,1)`. -/
def negOneSU11 : SU11 :=
  ⟨-1, by
    rw [mem_SU11_iff]
    change (-(1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * su11SignatureMatrix *
        (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = su11SignatureMatrix
    simp⟩

/-- Underlying matrix coercion of `negOneSU11`. -/
@[simp]
theorem coe_negOneSU11 : (negOneSU11 : Matrix.SpecialLinearGroup (Fin 2) ℂ) = -1 := by rfl

private theorem negOneSU11_mul_comm (g : SU11) : g * negOneSU11 = negOneSU11 * g := by
  ext i j; simp [coe_negOneSU11]

private theorem negOneSU11_mul_self : negOneSU11 * negOneSU11 = 1 := by
  ext i j; simp [coe_negOneSU11]

/-- The central subgroup `{±I} ≤ SU(1,1)`. -/
def su11CenterPM : Subgroup SU11 where
  carrier := {g : SU11 | g = 1 ∨ g = negOneSU11}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul negOneSU11)
    · exact Or.inr (mul_one negOneSU11)
    · exact Or.inl negOneSU11_mul_self
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_iff_mul_eq_one.mpr negOneSU11_mul_self)

/-- Membership criterion for `su11CenterPM = {±I}`. -/
@[simp]
theorem mem_su11CenterPM_iff (g : SU11) : g ∈ su11CenterPM ↔ g = 1 ∨ g = negOneSU11 := by
  exact Iff.rfl

instance instNormalSU11CenterPM : su11CenterPM.Normal where
  conj_mem h hh g := by
    rcases hh with rfl | rfl
    · simp
    · rw [negOneSU11_mul_comm, mul_assoc, mul_inv_cancel, mul_one]
      exact Or.inr rfl

/-- The projective special unitary group `PSU(1,1) = SU(1,1) / {±I}`. -/
abbrev PSU11 := SU11 ⧸ su11CenterPM

/-- The fractional linear Möbius transformation associated to `g ∈ SU(1,1)`:
`z ↦ (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)`. -/
noncomputable def su11Moebius (g : SU11) (z : ℂ) : ℂ :=
  (g.1 0 0 * z + g.1 0 1) / (g.1 1 0 * z + g.1 1 1)

/-- Defining formula for `su11Moebius`. -/
theorem su11Moebius_def (g : SU11) (z : ℂ) :
    su11Moebius g z = (g.1 0 0 * z + g.1 0 1) / (g.1 1 0 * z + g.1 1 1) := by rfl

/-- The rotation parameter `u(g) = g 0 0 / conj (g 0 0) ∈ S¹` of `g ∈ SU(1,1)`. -/
noncomputable def su11RotParam (g : SU11) : Circle :=
  ⟨g.1 0 0 / starRingEnd ℂ (g.1 0 0),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.mpr (su11_entry_zero_zero_ne_zero g)))⟩

/-- Coercion of `su11RotParam g` to `ℂ`. -/
@[simp]
theorem coe_su11RotParam (g : SU11) :
    (su11RotParam g : ℂ) = g.1 0 0 / starRingEnd ℂ (g.1 0 0) := by rfl

/-- The disc parameter `a(g) = -(g 0 1 / g 0 0) ∈ 𝔻` of `g ∈ SU(1,1)`. -/
noncomputable def su11CenterParam (g : SU11) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (-(g.1 0 1 / g.1 0 0)) (by
    rw [norm_neg]
    exact norm_su11_entry_div_lt_one g)

/-- Coercion of `su11CenterParam g` to `ℂ`. -/
@[simp]
theorem coe_su11CenterParam (g : SU11) :
    (su11CenterParam g : ℂ) = -(g.1 0 1 / g.1 0 0) := by rfl

/-- Every `SU(1,1)` fractional linear transformation agrees on all of `ℂ` with the standard disc
automorphism formula for `u = su11RotParam g` and `a = su11CenterParam g`. -/
theorem su11Moebius_eq_standardAut (g : SU11) (z : ℂ) :
    su11Moebius g z =
      (su11RotParam g : ℂ) *
        ((z - (su11CenterParam g : ℂ)) / (1 - starRingEnd ℂ (su11CenterParam g : ℂ) * z)) := by
  rw [su11Moebius_def, coe_su11RotParam, coe_su11CenterParam, su11_entry_one_one,
    su11_entry_one_zero]
  have hα : g.1 0 0 ≠ 0 := su11_entry_zero_zero_ne_zero g
  have hαc : starRingEnd ℂ (g.1 0 0) ≠ 0 := by simpa using hα
  rw [map_neg, map_div₀, sub_neg_eq_add, neg_mul, sub_neg_eq_add]
  have hfac : (1 + starRingEnd ℂ (g.1 0 1) / starRingEnd ℂ (g.1 0 0) * z) *
      starRingEnd ℂ (g.1 0 0) = starRingEnd ℂ (g.1 0 1) * z + starRingEnd ℂ (g.1 0 0) := by
    field_simp [hαc]; ring
  by_cases hden : starRingEnd ℂ (g.1 0 1) * z + starRingEnd ℂ (g.1 0 0) = 0
  · have hden' : 1 + starRingEnd ℂ (g.1 0 1) / starRingEnd ℂ (g.1 0 0) * z = 0 :=
      (mul_eq_zero.mp (hfac.trans hden)).resolve_right hαc
    rw [hden, hden', div_zero, div_zero, mul_zero]
  · have hden' : 1 + starRingEnd ℂ (g.1 0 1) / starRingEnd ℂ (g.1 0 0) * z ≠ 0 := by
      intro h0; exact hden (by rw [← hfac, h0, zero_mul])
    field_simp [hα, hαc, hden, hden']
    ring

private theorem su11_denom_ne_zero (g : SU11) {z : ℂ} (hz : ‖z‖ < 1) :
    g.1 1 0 * z + g.1 1 1 ≠ 0 := by
  rw [su11_entry_one_zero, su11_entry_one_one]
  intro h0
  have h1 : ‖starRingEnd ℂ (g.1 0 1) * z‖ = ‖starRingEnd ℂ (g.1 0 0)‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_mul, Complex.norm_conj, Complex.norm_conj] at h1
  have hlt : ‖g.1 0 1‖ < ‖g.1 0 0‖ := by
    have := norm_su11_entry_div_lt_one g
    rwa [norm_div, div_lt_one (norm_pos_iff.mpr (su11_entry_zero_zero_ne_zero g))] at this
  linarith [mul_le_of_le_one_right (norm_nonneg (g.1 0 1)) hz.le]

private theorem su11Moebius_one (z : ℂ) : su11Moebius 1 z = z := by
  simp [su11Moebius_def]

private theorem su11Moebius_mul (g h : SU11) {z : ℂ} (hz : ‖z‖ < 1) :
    su11Moebius (g * h) z = su11Moebius g (su11Moebius h z) := by
  have hd_h : h.1 1 0 * z + h.1 1 1 ≠ 0 := su11_denom_ne_zero h hz
  have hd_gh : (g * h).1 1 0 * z + (g * h).1 1 1 ≠ 0 := su11_denom_ne_zero (g * h) hz
  have h00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    change ((g.1 : Matrix (Fin 2) (Fin 2) ℂ) * (h.1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    change ((g.1 : Matrix (Fin 2) (Fin 2) ℂ) * (h.1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    change ((g.1 : Matrix (Fin 2) (Fin 2) ℂ) * (h.1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    change ((g.1 : Matrix (Fin 2) (Fin 2) ℂ) * (h.1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hnum : (g.1 0 0 * ((h.1 0 0 * z + h.1 0 1) / (h.1 1 0 * z + h.1 1 1)) + g.1 0 1) *
      (h.1 1 0 * z + h.1 1 1) = (g * h).1 0 0 * z + (g * h).1 0 1 := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd_h, h00, h01]; ring
  have hden : (g.1 1 0 * ((h.1 0 0 * z + h.1 0 1) / (h.1 1 0 * z + h.1 1 1)) + g.1 1 1) *
      (h.1 1 0 * z + h.1 1 1) = (g * h).1 1 0 * z + (g * h).1 1 1 := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd_h, h10, h11]; ring
  rw [su11Moebius_def, su11Moebius_def, su11Moebius_def, ← hnum, ← hden,
    mul_div_mul_right _ _ hd_h]

/-- The canonical group homomorphism `SU(1,1) →* Aut(𝔻)` sending a matrix to its Möbius action. -/
noncomputable def su11ToUnitDiscAut : SU11 →* TauCeti.unitDiscAut where
  toFun g := ⟨TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam g) (su11CenterParam g),
    TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut _ _⟩
  map_one' := by
    apply Subtype.ext; ext z
    change (TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam 1) (su11CenterParam 1) z : ℂ) =
      (z : ℂ)
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, ← su11Moebius_eq_standardAut,
      su11Moebius_one]
  map_mul' g h := by
    apply Subtype.ext; ext z
    change (TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam (g * h))
        (su11CenterParam (g * h)) z : ℂ) =
      (TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam g) (su11CenterParam g)
        (TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam h) (su11CenterParam h) z) : ℂ)
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
      ← su11Moebius_eq_standardAut, ← su11Moebius_eq_standardAut, ← su11Moebius_eq_standardAut,
      su11Moebius_mul g h z.norm_lt_one]

/-- Coercion to `ℂ` of `su11ToUnitDiscAut g z` agrees with `su11Moebius g z`. -/
@[simp]
theorem coe_su11ToUnitDiscAut_apply (g : SU11) (z : Complex.UnitDisc) :
    ((su11ToUnitDiscAut g : Equiv.Perm Complex.UnitDisc) z : ℂ) = su11Moebius g (z : ℂ) := by
  change (TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam g) (su11CenterParam g) z : ℂ) =
    su11Moebius g (z : ℂ)
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, ← su11Moebius_eq_standardAut]

/-- Underlying permutation of `su11ToUnitDiscAut g` as a standard disc automorphism. -/
theorem coe_su11ToUnitDiscAut (g : SU11) :
    (su11ToUnitDiscAut g : Equiv.Perm Complex.UnitDisc) =
      TauCeti.unitDiscStandardAutomorphismEquiv (su11RotParam g) (su11CenterParam g) := by rfl

/-- The homomorphism `su11ToUnitDiscAut : SU(1,1) →* Aut(𝔻)` is surjective. -/
theorem su11ToUnitDiscAut_surjective : Function.Surjective su11ToUnitDiscAut := by
  intro e
  rcases TauCeti.mem_unitDiscAut_iff.mp e.2 with ⟨u, a, he⟩
  let θ : ℝ := Complex.arg (u : ℂ) / 2
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have hw_sq : w ^ 2 = (u : ℂ) := by
    rw [sq, ← Complex.exp_add]
    have hθ : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I =
        (Complex.arg (u : ℂ) : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hθ]
    have harg := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    simpa using harg
  have hw_div_conj : w / starRingEnd ℂ w = (u : ℂ) := by
    have hwc : w * starRingEnd ℂ w = 1 := by
      rw [complex_mul_conj_eq_norm_sq, hw_norm]; norm_num
    have hwc_ne : starRingEnd ℂ w ≠ 0 := by simpa using hw_ne
    rw [div_eq_iff hwc_ne, ← hw_sq, sq, mul_assoc, hwc, mul_one]
  let s : ℝ := Real.sqrt (1 - ‖(a : ℂ)‖ ^ 2)
  have h1a : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1a
  have hs_sq : s ^ 2 = 1 - ‖(a : ℂ)‖ ^ 2 := Real.sq_sqrt h1a.le
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let α : ℂ := w / (s : ℂ)
  let β : ℂ := -w * (a : ℂ) / (s : ℂ)
  have hnorm_sub : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
    have hαn : ‖α‖ = 1 / s := by
      rw [norm_div, hw_norm, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hβn : ‖β‖ = ‖(a : ℂ)‖ / s := by
      rw [norm_div, norm_mul, norm_neg, hw_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le]
    rw [hαn, hβn, div_pow, div_pow, one_pow, ← sub_div, ← hs_sq]
    exact div_self (sq_pos_of_pos hs_pos).ne'
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![α, β; starRingEnd ℂ β, starRingEnd ℂ α]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [complex_mul_conj_eq_norm_sq, complex_mul_conj_eq_norm_sq]
    exact_mod_cast hnorm_sub
  let Msl : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨M, hdet⟩
  have hMsl : Msl ∈ SU11 := (mem_SU11_iff_entries Msl).mpr ⟨rfl, rfl, hnorm_sub⟩
  refine ⟨⟨Msl, hMsl⟩, ?_⟩
  apply Subtype.ext
  rw [coe_su11ToUnitDiscAut, he]
  congr 1
  · ext
    rw [coe_su11RotParam]
    change α / starRingEnd ℂ α = (u : ℂ)
    dsimp only [α]
    rw [map_div₀, Complex.conj_ofReal, div_div_div_cancel_right₀ hs_ne, hw_div_conj]
  · ext
    rw [coe_su11CenterParam]
    change -(β / α) = (a : ℂ)
    dsimp only [α, β]
    field_simp [hs_ne, hw_ne]

/-- The kernel of `su11ToUnitDiscAut` is the central subgroup `{±I}`. -/
theorem ker_su11ToUnitDiscAut : su11ToUnitDiscAut.ker = su11CenterPM := by
  ext g
  rw [MonoidHom.mem_ker, mem_su11CenterPM_iff]
  constructor
  · intro hg
    have hperm : (su11ToUnitDiscAut g : Equiv.Perm Complex.UnitDisc) = 1 :=
      congrArg Subtype.val hg
    rw [coe_su11ToUnitDiscAut, TauCeti.unitDiscStandardAutomorphismEquiv_eq_one_iff] at hperm
    rcases hperm with ⟨hu, ha⟩
    have ha' : -(g.1 0 1 / g.1 0 0) = 0 := by
      simpa using congrArg (fun x : Complex.UnitDisc ↦ (x : ℂ)) ha
    have hg01 : g.1 0 1 = 0 :=
      (div_eq_zero_iff.mp (neg_eq_zero.mp ha')).resolve_right (su11_entry_zero_zero_ne_zero g)
    have hu' : g.1 0 0 / starRingEnd ℂ (g.1 0 0) = 1 := by
      simpa using congrArg (fun x : Circle ↦ (x : ℂ)) hu
    have hconj : starRingEnd ℂ (g.1 0 0) = g.1 0 0 := by
      have hne : starRingEnd ℂ (g.1 0 0) ≠ 0 := by simpa using su11_entry_zero_zero_ne_zero g
      exact ((div_eq_one_iff_eq hne).mp hu').symm
    have hsq : g.1 0 0 * g.1 0 0 = 1 := by
      have hnorm := su11_entry_norm_sq_sub g
      rw [hg01, norm_zero, zero_pow two_ne_zero, sub_zero] at hnorm
      have hmul : g.1 0 0 * starRingEnd ℂ (g.1 0 0) = 1 := by
        rw [complex_mul_conj_eq_norm_sq]; exact_mod_cast hnorm
      rwa [hconj] at hmul
    have hpm : g.1 0 0 = 1 ∨ g.1 0 0 = -1 := by
      have : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hg10 : g.1 1 0 = 0 := by rw [su11_entry_one_zero, hg01, map_zero]
    have hg11 : g.1 1 1 = g.1 0 0 := by rw [su11_entry_one_one, hconj]
    rcases hpm with h1 | hneg
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, hg01, hg10, hg11]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_negOneSU11, hneg, hg01, hg10, hg11]
  · rintro (rfl | rfl)
    · exact map_one su11ToUnitDiscAut
    · apply Subtype.ext; ext z
      rw [coe_su11ToUnitDiscAut_apply, su11Moebius_def]
      simp [coe_negOneSU11]

/-- **Projective isomorphism `PSU(1,1) ≃* Aut(𝔻)`.** The quotient `PSU(1,1) = SU(1,1) / {±I}`
is canonically isomorphic to the holomorphic automorphism group `TauCeti.unitDiscAut` of the open
unit disc. -/
noncomputable def psu11MulEquivUnitDiscAut : PSU11 ≃* TauCeti.unitDiscAut :=
  (QuotientGroup.quotientMulEquivOfEq ker_su11ToUnitDiscAut.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective su11ToUnitDiscAut su11ToUnitDiscAut_surjective)

/-- Evaluation of `psu11MulEquivUnitDiscAut` on a coset `g : PSU11`. -/
@[simp]
theorem psu11MulEquivUnitDiscAut_mk (g : SU11) :
    psu11MulEquivUnitDiscAut (g : PSU11) = su11ToUnitDiscAut g := by rfl

/-! ### 3. `SU(1,1)` Action, `SO(2) ≃* S¹ ≃* Stab(0)`, `SU(1,1) / SO(2) ≃ 𝔻`, and Coherent States -/

/-- The canonical left action of `SU(1,1)` on the open unit disc `Complex.UnitDisc`. -/
noncomputable instance instMulActionSU11UnitDisc : MulAction SU11 Complex.UnitDisc :=
  MulAction.compHom Complex.UnitDisc su11ToUnitDiscAut

/-- Coercion to `ℂ` of the `SU(1,1)` action on `Complex.UnitDisc` is `su11Moebius`. -/
@[simp]
theorem coe_su11_smul_unitDisc (g : SU11) (z : Complex.UnitDisc) :
    ((g • z : Complex.UnitDisc) : ℂ) = su11Moebius g (z : ℂ) :=
  coe_su11ToUnitDiscAut_apply g z

/-- The action of `SU(1,1)` on `Complex.UnitDisc` is transitive. -/
instance instIsPretransitiveSU11UnitDisc : MulAction.IsPretransitive SU11 Complex.UnitDisc where
  exists_smul_eq x y := by
    rcases TauCeti.exists_mem_unitDiscAut_apply_eq x y with ⟨e, he, hxy⟩
    rcases su11ToUnitDiscAut_surjective ⟨e, he⟩ with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change (su11ToUnitDiscAut g : Equiv.Perm Complex.UnitDisc) x = y
    rw [hg]; exact hxy

/-- An element `g ∈ SU(1,1)` stabilizes the origin `0 ∈ 𝔻` if and only if `g 0 1 = 0`. -/
theorem stabilizer_su11_zero_mem_iff (g : SU11) :
    g ∈ MulAction.stabilizer SU11 (0 : Complex.UnitDisc) ↔ g.1 0 1 = 0 := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have h0 := congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ)) h
    rw [coe_su11_smul_unitDisc, su11Moebius_def] at h0
    simp only [Complex.UnitDisc.coe_zero, mul_zero, zero_add] at h0
    have h11 : g.1 1 1 ≠ 0 := by
      rw [su11_entry_one_one]; simpa using su11_entry_zero_zero_ne_zero g
    exact (div_eq_zero_iff.mp h0).resolve_right h11
  · intro h01
    ext
    rw [coe_su11_smul_unitDisc, su11Moebius_def]
    simp [h01]

private noncomputable def circleToSU11 (u : Circle) : SU11 :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(u : ℂ), 0; 0, starRingEnd ℂ (u : ℂ)]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero]
    rw [complex_mul_conj_eq_norm_sq]; simp
  let Msl : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨M, hdet⟩
  have hSU : Msl ∈ SU11 := (mem_SU11_iff_entries Msl).mpr ⟨rfl, by simp [Msl, M], by
    change ‖(u : ℂ)‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 = 1; simp⟩
  ⟨Msl, hSU⟩

/-- Group isomorphism `S¹ ≃* Stab_{SU(1,1)}(0)` via diagonal matrices `diag(u, conj u)`. -/
noncomputable def circleMulEquivSU11Stabilizer :
    Circle ≃* MulAction.stabilizer SU11 (0 : Complex.UnitDisc) where
  toFun u := ⟨circleToSU11 u, (stabilizer_su11_zero_mem_iff _).mpr rfl⟩
  invFun g :=
    ⟨g.1.1 0 0,
      mem_sphere_zero_iff_norm.mpr (by
        have h01 : g.1.1 0 1 = 0 := (stabilizer_su11_zero_mem_iff g.1).mp g.2
        have hnorm := su11_entry_norm_sq_sub g.1
        rw [h01, norm_zero, zero_pow two_ne_zero, sub_zero] at hnorm
        nlinarith [norm_nonneg (g.1.1 0 0)])⟩
  left_inv u := by ext; rfl
  right_inv g := by
    have h01 : g.1.1 0 1 = 0 := (stabilizer_su11_zero_mem_iff g.1).mp g.2
    have h10 : g.1.1 1 0 = 0 := by rw [su11_entry_one_zero, h01, map_zero]
    have h11 : g.1.1 1 1 = starRingEnd ℂ (g.1.1 0 0) := su11_entry_one_one g.1
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [circleToSU11, h01, h10, h11]
  map_mul' u v := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    change (circleToSU11 (u * v)).1 i j =
      ((circleToSU11 u).1 * (circleToSU11 v).1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [circleToSU11, Matrix.mul_apply, Fin.sum_univ_two, map_mul]

/-- The `(0, 0)` entry of `circleMulEquivSU11Stabilizer u` is `(u : ℂ)`. -/
@[simp]
theorem coe_circleMulEquivSU11Stabilizer_zero_zero (u : Circle) :
    (circleMulEquivSU11Stabilizer u).1.1 0 0 = (u : ℂ) := by rfl

/-- Group isomorphism `SO(2) ≃* S¹` sending `!![c, -s; s, c]` to `c + s * I`. -/
noncomputable def so2MulEquivCircle : Matrix.specialOrthogonalGroup (Fin 2) ℝ ≃* Circle where
  toFun M :=
    ⟨(M.1 0 0 : ℂ) + (M.1 1 0 : ℂ) * Complex.I,
      mem_sphere_zero_iff_norm.mpr (by
        have hM := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2
        have hsq : ‖(M.1 0 0 : ℂ) + (M.1 1 0 : ℂ) * Complex.I‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          have h2 := hM.2.2
          rw [hM.2.1, neg_sq] at h2
          linarith [h2]
        nlinarith [norm_nonneg ((M.1 0 0 : ℂ) + (M.1 1 0 : ℂ) * Complex.I)])⟩
  invFun u :=
    ⟨!![(u : ℂ).re, -(u : ℂ).im; (u : ℂ).im, (u : ℂ).re], by
      rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
      refine ⟨rfl, rfl, ?_⟩
      have hnorm : ‖(u : ℂ)‖ ^ 2 = 1 := by simp
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm
      linarith⟩
  left_inv M := by
    have hM := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2.1]
  right_inv u := by ext; exact Complex.re_add_im (u : ℂ)
  map_mul' M N := by
    have hM := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2
    ext
    change (((M.1 * N.1) 0 0 : ℝ) : ℂ) + (((M.1 * N.1) 1 0 : ℝ) : ℂ) * Complex.I =
      ((M.1 0 0 : ℂ) + (M.1 1 0 : ℂ) * Complex.I) *
        ((N.1 0 0 : ℂ) + (N.1 1 0 : ℂ) * Complex.I)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    have hM11 : (M.1 1 1 : ℂ) = (M.1 0 0 : ℂ) := by exact_mod_cast hM.1.symm
    have hM01 : (M.1 0 1 : ℂ) = -(M.1 1 0 : ℂ) := by exact_mod_cast hM.2.1
    rw [hM11, hM01]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **Maximal compact subgroup identification `SO(2) ≃* Stab_{SU(1,1)}(0)`.** -/
noncomputable def so2MulEquivSU11Stabilizer :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ ≃* MulAction.stabilizer SU11 (0 : Complex.UnitDisc) :=
  so2MulEquivCircle.trans circleMulEquivSU11Stabilizer

/-- **Homogeneous-space identification `SU(1,1) / SO(2) ≃ 𝔻`.** The quotient of `SU(1,1)` by the
stabilizer of the origin (isomorphic to `SO(2) ≃* S¹`) is in canonical bijection with the open unit
disc `Complex.UnitDisc`. -/
noncomputable def su11QuotientStabilizerEquivUnitDisc :
    SU11 ⧸ MulAction.stabilizer SU11 (0 : Complex.UnitDisc) ≃ Complex.UnitDisc :=
  ((MulAction.orbitEquivQuotientStabilizer SU11 (0 : Complex.UnitDisc)).symm).trans
    (Equiv.subtypeUnivEquiv fun _ ↦ by rw [MulAction.orbit_eq_univ]; trivial)

/-- Evaluation of `su11QuotientStabilizerEquivUnitDisc` on a coset sends `g · Stab(0)` to
`g • 0`. -/
@[simp]
theorem su11QuotientStabilizerEquivUnitDisc_coe_apply (g : SU11) :
    su11QuotientStabilizerEquivUnitDisc
        (g : SU11 ⧸ MulAction.stabilizer SU11 (0 : Complex.UnitDisc)) =
      g • (0 : Complex.UnitDisc) := by
  exact MulAction.orbitEquivQuotientStabilizer_symm_apply SU11 (0 : Complex.UnitDisc) g

/-- **`SU(1,1)`-equivariance of the conformally natural probability measures `confNatMeasure`.**
Pushing forward `confNatMeasure α a` along `su11Moebius g` yields `confNatMeasure α (g • a)`. -/
theorem map_confNatMeasure_su11 (α : ℝ) (g : SU11) (a : Complex.UnitDisc) :
    Measure.map (su11Moebius g) (confNatMeasure α (a : ℂ)) =
      confNatMeasure α ((g • a : Complex.UnitDisc) : ℂ) := by
  have hfun : su11Moebius g =
      fun z : ℂ ↦ (su11RotParam g : ℂ) *
        ((z - (su11CenterParam g : ℂ)) / (1 - starRingEnd ℂ (su11CenterParam g : ℂ) * z)) := by
    ext z; exact su11Moebius_eq_standardAut g z
  rw [hfun, map_confNatMeasure_aut α (su11RotParam g) (su11CenterParam g) a]
  rfl

/-- **Rotational invariance of the ground state (`a = 0`) under `Stab_{SU(1,1)}(0) ≃* SO(2)`.** -/
theorem map_confNatMeasure_zero_stabilizer (α : ℝ)
    (k : MulAction.stabilizer SU11 (0 : Complex.UnitDisc)) :
    Measure.map (su11Moebius k.1) (confNatMeasure α 0) = confNatMeasure α 0 := by
  have h := map_confNatMeasure_su11 α k.1 0
  have hk : k.1 • (0 : Complex.UnitDisc) = 0 := MulAction.mem_stabilizer_iff.mp k.2
  simpa [hk] using h

/-- **Coherent-state generation of `confNatMeasure α a` from the ground state `a = 0`.** For every
`a ∈ 𝔻`, there exists `g ∈ SU(1,1)` with `g • 0 = a` whose Möbius action pushes forward the
ground-state measure `confNatMeasure α 0` to `confNatMeasure α a`. -/
theorem exists_su11_map_confNatMeasure_zero (α : ℝ) (a : Complex.UnitDisc) :
    ∃ g : SU11, g • (0 : Complex.UnitDisc) = a ∧
      Measure.map (su11Moebius g) (confNatMeasure α 0) = confNatMeasure α (a : ℂ) := by
  rcases MulAction.exists_smul_eq SU11 (0 : Complex.UnitDisc) a with ⟨g, hg⟩
  refine ⟨g, hg, ?_⟩
  have h := map_confNatMeasure_su11 α g 0
  simpa [hg] using h

end Papers.arxiv_2407_16733

end
