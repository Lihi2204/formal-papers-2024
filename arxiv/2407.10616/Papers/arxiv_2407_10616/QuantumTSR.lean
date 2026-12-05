module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10616.QuantumHeisenberg

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Generalized Quantum Triply Special Relativity Models and Realizations

This module formalizes the operator algebra, structural identities, symmetries, and canonical
phase-space realizations of generalized quantum Triply Special Relativity (TSR) models over an
arbitrary associative unital `ℂ`-algebra `A` (without commutativity assumptions), proved under
standard Lean axioms.

## Main declarations

- `tsrLinearCombo`, `tsrQuadTerm_eq_mul`, `tsrInvOp_eq_sq`, `tsrQuadTerm_tsrMomentum`,
  `tsrInvOp_tsrMomentum`: linear combination `α x̂_μ + β p̂_μ`, factorization of the quadratic
  tensor and Lorentz-invariant operator, and momentum recovery.
- `conjElem`, `conjAlgEquiv`, `IsGeneralizedTSRRelations.conj`, `IsPolyTSRAlgebra.conj`,
  `conjElem_eq_self_of_lie_eq_zero`: similarity invariance under conjugation by units `S : Aˣ`.
- `snyderXShift_isPolyTSRAlgebra`, `tsr_realization_isPolyTSRAlgebra`: shifted and primary
  polynomial TSR realizations on a Minkowski Heisenberg algebra.
- `snyderXShift_mul_tsrMomentum_sub`, `snyderXShift_symm_mul_tsrMomentum`,
  `IsGeneralizedTSRRelations.lie_xHat_pHat_eliminated`, `tsr_original_isPolyTSRAlgebra`,
  `IsGeneralizedTSRRelations.lie_xHat_pHat_original`: Lorentz generator recovery formulas,
  eliminated commutator, and original TSR model (`φ₁ = φ₂ = 1`) with reordered `[x̂_μ, p̂_ν]`.
- `IsGeneralizedTSRRelations.bornDual`, `IsPolyTSRAlgebra.bornDual`, `dualTSRP`, `dualTSRX`,
  `dual_tsr_realization_isPolyTSRAlgebra`: Born duality and dual de Sitter-based realization.
- `rotX`, `rotP`, `interpTSRX`, `interpTSRP`, `interp_tsr_realization_isPolyTSRAlgebra`:
  two-parameter interpolating family, primary/dual specializations, dimensionless symmetry at
  `(ε = π/4, a = 1/2)`, and disproofs of literal `x ↔ p` exchange when `α ≠ β`.
- `hermitianPart`, `hermitianShiftPoly`, `map_starRingEnd_map_ofId`,
  `star_aeval_of_isSelfAdjoint`, `isSelfAdjoint_aeval_of_map_star`,
  `hermitian_interp_isPolyTSRAlgebra`, `hermitian_primary_isPolyTSRAlgebra`,
  `hermitian_dual_isPolyTSRAlgebra`: Hermitian symmetrization of generalized TSR realizations.

## Source correspondence & errata

Formalizes `main.tex` (`arXiv:2407.10616v1`), Section 3. In lines 285--288 of `main.tex`,
literal `x ↔ p` exchange at `ε = π/4, a = 1/2`
holds for `α = β ≠ 0` (and for all `α ≠ 0, β ≠ 0` under `(x, p) ↦ ((β/α) p, (α/β) x)` on
`(α x̂, β p̂)`), whereas literal `x ↔ p` fails when `α² ≠ β²`
(`interpTSR_symm_counterexample_complex` and `interpTSR_symm_false_of_sq_ne`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10616

section RingOnly

variable {A : Type*} [Ring A]

private lemma lie_skew' (a b : A) : ⁅a, b⁆ = -⁅b, a⁆ := by simp [Ring.lie_def]
private lemma add_lie' (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma lie_add' (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma sub_lie' (a b c : A) : ⁅a - b, c⁆ = ⁅a, c⁆ - ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma lie_sub' (a b c : A) : ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma neg_lie' (a b : A) : ⁅-a, b⁆ = -⁅a, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
private lemma lie_neg' (a b : A) : ⁅a, -b⁆ = -⁅a, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
private lemma lie_one' (a : A) : ⁅a, (1 : A)⁆ = 0 := by simp [Ring.lie_def]
private lemma lie_mul_left' (a b c : A) : ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma mul_eq_of_lie {a b c : A} (h : ⁅a, b⁆ = c) : a * b = b * a + c := by
  rw [Ring.lie_def] at h; rw [← h]; abel
private lemma mul_eq_sub_lie {a b c : A} (h : ⁅a, b⁆ = c) : b * a = a * b - c := by
  rw [Ring.lie_def] at h; rw [← h]; abel

/-- Similarity conjugation `S a S⁻¹` of an algebra element `a : A` by a unit `S : Aˣ`. -/
def conjElem (S : Aˣ) (a : A) : A := (S : A) * a * (↑S⁻¹ : A)

/-- Definitional unfolding of `conjElem`. -/
theorem conjElem_def (S : Aˣ) (a : A) : conjElem S a = (S : A) * a * (↑S⁻¹ : A) := by rfl

/-- If `[m, S] = 0`, then similarity conjugation by `S` leaves `m` invariant: `S m S⁻¹ = m`. -/
theorem conjElem_eq_self_of_lie_eq_zero {S : Aˣ} {m : A} (h : ⁅m, (S : A)⁆ = 0) :
    conjElem S m = m := by
  rw [conjElem_def, ← mul_eq_of_lie h |>.trans (add_zero _), mul_assoc, S.mul_inv, mul_one]

/-- Similarity conjugation preserves associative commutators:
`S [a, b] S⁻¹ = [S a S⁻¹, S b S⁻¹]`. -/
theorem conjElem_lie (S : Aˣ) (a b : A) :
    conjElem S ⁅a, b⁆ = ⁅conjElem S a, conjElem S b⁆ := by
  have hm (x y : A) : conjElem S (x * y) = conjElem S x * conjElem S y := by
    simp only [conjElem_def, mul_assoc]; rw [← mul_assoc (↑S⁻¹ : A), S.inv_mul, one_mul]
  rw [Ring.lie_def, Ring.lie_def, ← hm, ← hm, conjElem_def, conjElem_def, conjElem_def]
  noncomm_ring

end RingOnly

section AlgebraCore

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma smul_lie' (z : ℂ) (a b : A) : ⁅z • a, b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
private lemma lie_smul' (z : ℂ) (a b : A) : ⁅a, z • b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_aeval_eq_zero_of_lie_eq_zero {a u : A} (h : ⁅a, u⁆ = 0) (P : Polynomial ℂ) :
    ⁅a, Polynomial.aeval u P⁆ = 0 := by
  induction P using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, lie_smul', lie_one', smul_zero]
  | add P Q hp hq => rw [map_add, lie_add', hp, hq, add_zero]
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X, lie_mul_left', h, zero_mul,
      zero_add, ih, mul_zero]

private lemma mul_aeval_comm_of_lie_eq_zero {a u : A} (h : ⁅a, u⁆ = 0) (P : Polynomial ℂ) :
    a * Polynomial.aeval u P = Polynomial.aeval u P * a :=
  mul_eq_of_lie (lie_aeval_eq_zero_of_lie_eq_zero h P) |>.trans (add_zero _)

private lemma lie_p_minkowskiAlgSq_p {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (μ : Fin 4) : ⁅p μ, minkowskiAlgSq p⁆ = 0 := by
  rw [minkowskiAlgSq_def, minkowskiAlgDot_def]
  have hsum : ∀ s : Finset (Fin 4), ⁅p μ, ∑ ν ∈ s, (minkowskiSign ν : ℂ) • (p ν * p ν)⁆ = 0 := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp [Ring.lie_def]
    | cons ν s _ ih =>
      rw [Finset.sum_cons, lie_add', lie_smul', lie_mul_left', h.comm_p μ ν, zero_mul, mul_zero,
        add_zero, smul_zero, zero_add, ih]
  exact hsum Finset.univ

private lemma lie_p_u {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p) (β : ℝ) (μ : Fin 4) :
    ⁅p μ, ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p⁆ = 0 := by
  rw [lie_smul', lie_p_minkowskiAlgSq_p h μ, smul_zero]

/-- Linear operator combination `α x̂_μ + β p̂_μ` recovering `β p_μ` in generalized TSR models. -/
def tsrLinearCombo (α β : ℝ) (xHat pHat : Fin 4 → A) (μ : Fin 4) : A :=
  (α : ℂ) • xHat μ + (β : ℂ) • pHat μ

/-- Definitional unfolding of `tsrLinearCombo`. -/
theorem tsrLinearCombo_def (α β : ℝ) (xHat pHat : Fin 4 → A) (μ : Fin 4) :
    tsrLinearCombo α β xHat pHat μ = (α : ℂ) • xHat μ + (β : ℂ) • pHat μ := by rfl

/-- Factorization `(α x̂_μ + β p̂_μ)(α x̂_ν + β p̂_ν)` of the generalized TSR quadratic tensor. -/
theorem tsrQuadTerm_eq_mul (α β : ℝ) (xHat pHat : Fin 4 → A) (μ ν : Fin 4) :
    tsrQuadTerm α β xHat pHat μ ν =
      tsrLinearCombo α β xHat pHat μ * tsrLinearCombo α β xHat pHat ν := by
  rw [tsrQuadTerm_def, tsrLinearCombo_def, tsrLinearCombo_def]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
    smul_smul, Complex.ofReal_mul, sq]
  rw [show (β : ℂ) * (α : ℂ) = (α : ℂ) * (β : ℂ) by ring]; abel

/-- Factorization `tsrInvOp α β x̂ p̂ = (α x̂ + β p̂)²` of the Lorentz-invariant TSR argument. -/
theorem tsrInvOp_eq_sq (α β : ℝ) (xHat pHat : Fin 4 → A) :
    tsrInvOp α β xHat pHat = minkowskiAlgSq (tsrLinearCombo α β xHat pHat) := by
  have hfun : tsrLinearCombo α β xHat pHat =
      (fun μ ↦ (α : ℂ) • xHat μ) + (fun μ ↦ (β : ℂ) • pHat μ) := rfl
  rw [tsrInvOp_def, hfun, minkowskiAlgSq_add, minkowskiAlgSq_smul, minkowskiAlgSq_smul,
    minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right, minkowskiAlgDot_smul_left,
    minkowskiAlgDot_smul_right, smul_smul, smul_smul]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul]
  rw [show (β : ℂ) * (α : ℂ) = (α : ℂ) * (β : ℂ) by ring]; abel

/-- Momentum recovery `α x̂_μ + β p̂_μ = β p_μ` for `p̂_μ = p_μ - (α / β) x̂_μ` when `β ≠ 0`. -/
theorem tsrLinearCombo_tsrMomentum (α β : ℝ) (hβ : β ≠ 0) (p xHat : Fin 4 → A) (μ : Fin 4) :
    tsrLinearCombo α β xHat (tsrMomentum α β p xHat) μ = (β : ℂ) • p μ := by
  rw [tsrLinearCombo_def, tsrMomentum_def, smul_sub, smul_smul,
    show (β : ℂ) * ((α / β : ℝ) : ℂ) = (α : ℂ) by exact_mod_cast mul_div_cancel₀ α hβ]
  abel

/-- For `p̂ = tsrMomentum α β p x̂` and `β ≠ 0`, `tsrQuadTerm α β x̂ p̂ μ ν = β² p_μ p_ν`. -/
theorem tsrQuadTerm_tsrMomentum (α β : ℝ) (hβ : β ≠ 0) (p xHat : Fin 4 → A) (μ ν : Fin 4) :
    tsrQuadTerm α β xHat (tsrMomentum α β p xHat) μ ν = ((β ^ 2 : ℝ) : ℂ) • (p μ * p ν) := by
  rw [tsrQuadTerm_eq_mul, tsrLinearCombo_tsrMomentum α β hβ, tsrLinearCombo_tsrMomentum α β hβ,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.ofReal_pow, sq]

/-- For `p̂ = tsrMomentum α β p x̂` and `β ≠ 0`, `tsrInvOp α β x̂ p̂ = β² p²`. -/
theorem tsrInvOp_tsrMomentum (α β : ℝ) (hβ : β ≠ 0) (p xHat : Fin 4 → A) :
    tsrInvOp α β xHat (tsrMomentum α β p xHat) = ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p := by
  rw [tsrInvOp_eq_sq, funext (tsrLinearCombo_tsrMomentum α β hβ p xHat), minkowskiAlgSq_smul,
    Complex.ofReal_pow]

/-- In any generalized TSR algebra, `α x̂_μ + β p̂_μ` transforms as a Lorentz 4-vector. -/
theorem IsGeneralizedTSRRelations.isLorentzVector_tsrLinearCombo
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂) :
    IsLorentzVector M (tsrLinearCombo α β xHat pHat) := by
  rw [isGeneralizedTSRRelations_def] at hTSR
  exact (hTSR.2.2.1.smul (α : ℂ)).add (hTSR.2.2.2.1.smul (β : ℂ))

/-- In any generalized TSR algebra, `tsrInvOp α β x̂ p̂` commutes with all `M_{μν}`. -/
theorem IsGeneralizedTSRRelations.lie_lorentz_tsrInvOp
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂) (μ ν : Fin 4) :
    ⁅M μ ν, tsrInvOp α β xHat pHat⁆ = 0 := by
  rw [tsrInvOp_eq_sq]; exact hTSR.isLorentzVector_tsrLinearCombo.comm_minkowskiAlgSq μ ν

/-- In any generalized TSR algebra, every `P(tsrInvOp α β x̂ p̂)` commutes with `M_{μν}`. -/
theorem IsGeneralizedTSRRelations.lie_lorentz_aeval_tsrInvOp
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂) (P : Polynomial ℂ) (μ ν : Fin 4) :
    ⁅M μ ν, Polynomial.aeval (tsrInvOp α β xHat pHat) P⁆ = 0 :=
  lie_aeval_eq_zero_of_lie_eq_zero (hTSR.lie_lorentz_tsrInvOp μ ν) P

/-- Inner `ℂ`-algebra automorphism `a ↦ S a S⁻¹` induced by a unit `S : Aˣ`. -/
def conjAlgEquiv (S : Aˣ) : A ≃ₐ[ℂ] A where
  toFun := conjElem S
  invFun := conjElem S⁻¹
  left_inv a := by
    simp only [conjElem_def, inv_inv, mul_assoc]
    rw [S.inv_mul, mul_one, ← mul_assoc, S.inv_mul, one_mul]
  right_inv a := by
    simp only [conjElem_def, inv_inv, mul_assoc]
    rw [S.mul_inv, mul_one, ← mul_assoc, S.mul_inv, one_mul]
  map_mul' a b := by
    simp only [conjElem_def, mul_assoc]; rw [← mul_assoc (↑S⁻¹ : A), S.inv_mul, one_mul]
  map_add' a b := by simp only [conjElem_def]; noncomm_ring
  commutes' z := by
    simp only [conjElem_def]; rw [← Algebra.commutes z (S : A), mul_assoc, S.mul_inv, mul_one]

@[simp]
theorem conjAlgEquiv_apply (S : Aˣ) (a : A) : conjAlgEquiv S a = conjElem S a := by rfl

/-- Similarity conjugation preserves the Lorentz 4-vector transformation law. -/
theorem IsLorentzVector.conj {M : Fin 4 → Fin 4 → A} {v : Fin 4 → A}
    (hv : IsLorentzVector M v) (S : Aˣ) :
    IsLorentzVector (fun μ ν ↦ conjElem S (M μ ν)) (fun ρ ↦ conjElem S (v ρ)) := by
  rw [isLorentzVector_def] at hv ⊢
  intro μ ν ρ; rw [← conjElem_lie, hv μ ν ρ]
  simp only [← conjAlgEquiv_apply, map_smul, map_sub]

/-- Similarity conjugation preserves the `so(1, 3)` Lorentz algebra relations. -/
theorem IsLorentzAlgebra.conj {M : Fin 4 → Fin 4 → A} (hM : IsLorentzAlgebra M) (S : Aˣ) :
    IsLorentzAlgebra (fun μ ν ↦ conjElem S (M μ ν)) := by
  rw [isLorentzAlgebra_def] at hM ⊢
  intro μ ν ρ σ; rw [← conjElem_lie, hM μ ν ρ σ]
  simp only [← conjAlgEquiv_apply, map_smul, map_sub, map_add]

/-- Similarity conjugation commutes with `tsrQuadTerm`. -/
theorem conjElem_tsrQuadTerm (S : Aˣ) (α β : ℝ) (xHat pHat : Fin 4 → A) (μ ν : Fin 4) :
    tsrQuadTerm α β (fun ρ ↦ conjElem S (xHat ρ)) (fun ρ ↦ conjElem S (pHat ρ)) μ ν =
      conjElem S (tsrQuadTerm α β xHat pHat μ ν) := by
  rw [tsrQuadTerm_def, tsrQuadTerm_def]
  simp only [← conjAlgEquiv_apply, map_add, map_smul, map_mul]

/-- Similarity conjugation commutes with `tsrInvOp`. -/
theorem conjElem_tsrInvOp (S : Aˣ) (α β : ℝ) (xHat pHat : Fin 4 → A) :
    tsrInvOp α β (fun ρ ↦ conjElem S (xHat ρ)) (fun ρ ↦ conjElem S (pHat ρ)) =
      conjElem S (tsrInvOp α β xHat pHat) := by
  have hdot : ∀ u v : Fin 4 → A,
      minkowskiAlgDot (fun ρ ↦ conjElem S (u ρ)) (fun ρ ↦ conjElem S (v ρ)) =
        conjElem S (minkowskiAlgDot u v) := fun u v ↦ by
    rw [minkowskiAlgDot_def, minkowskiAlgDot_def]
    simp only [← conjAlgEquiv_apply, map_sum, map_smul, map_mul]
  rw [tsrInvOp_def, tsrInvOp_def, minkowskiAlgSq_def, minkowskiAlgSq_def,
    minkowskiAlgSq_def, minkowskiAlgSq_def, hdot, hdot, hdot, hdot]
  simp only [← conjAlgEquiv_apply, map_add, map_smul]

/-- Similarity transformation invariance of `IsGeneralizedTSRRelations`. -/
theorem IsGeneralizedTSRRelations.conj
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂) (S : Aˣ) :
    IsGeneralizedTSRRelations α β (fun μ ↦ conjElem S (xHat μ)) (fun μ ↦ conjElem S (pHat μ))
      (fun μ ν ↦ conjElem S (M μ ν)) (conjElem S φ₁) (conjElem S φ₂) := by
  rw [isGeneralizedTSRRelations_def] at hTSR ⊢
  rcases hTSR with ⟨hxx, hpp, hMx, hMp, hMM, hxp⟩
  refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, hMx.conj S, hMp.conj S, hMM.conj S, fun μ ν ↦ ?_⟩
  · rw [← conjElem_lie, hxx μ ν, ← conjAlgEquiv_apply, map_smul, conjAlgEquiv_apply]
  · rw [← conjElem_lie, hpp μ ν, ← conjAlgEquiv_apply, map_smul, conjAlgEquiv_apply]
  · rw [← conjElem_lie, hxp μ ν, conjElem_tsrQuadTerm]
    simp only [← conjAlgEquiv_apply, map_smul, map_sub, map_add, map_mul]

/-- Similarity transformation invariance of `IsPolyTSRAlgebra`. -/
theorem IsPolyTSRAlgebra.conj
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {P₁ P₂ : Polynomial ℂ}
    (hTSR : IsPolyTSRAlgebra α β xHat pHat M P₁ P₂) (S : Aˣ) :
    IsPolyTSRAlgebra α β (fun μ ↦ conjElem S (xHat μ)) (fun μ ↦ conjElem S (pHat μ))
      (fun μ ν ↦ conjElem S (M μ ν)) P₁ P₂ := by
  rw [isPolyTSRAlgebra_def] at hTSR ⊢; rw [conjElem_tsrInvOp]
  have haeval : ∀ P : Polynomial ℂ,
      Polynomial.aeval (conjElem S (tsrInvOp α β xHat pHat)) P =
        conjElem S (Polynomial.aeval (tsrInvOp α β xHat pHat) P) := fun P ↦ by
    have h1 := Polynomial.aeval_algHom_apply (conjAlgEquiv S : A →ₐ[ℂ] A)
      (tsrInvOp α β xHat pHat) P
    rwa [AlgEquiv.coe_toAlgHom, conjAlgEquiv_apply, conjAlgEquiv_apply] at h1
  rw [haeval P₁, haeval P₂]; exact hTSR.conj S

/-- If `[M_{μν}, S] = 0` for all `μ, ν`, similarity conjugation of `x̂, p̂` by `S` preserves
`IsPolyTSRAlgebra` with the same Lorentz generators `M_{μν}`. -/
theorem IsPolyTSRAlgebra.conj_of_lie_lorentz_eq_zero
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {P₁ P₂ : Polynomial ℂ}
    (hTSR : IsPolyTSRAlgebra α β xHat pHat M P₁ P₂) (S : Aˣ)
    (hMS : ∀ μ ν, ⁅M μ ν, (S : A)⁆ = 0) :
    IsPolyTSRAlgebra α β (fun μ ↦ conjElem S (xHat μ)) (fun μ ↦ conjElem S (pHat μ)) M P₁ P₂ := by
  have hM : (fun μ ν ↦ conjElem S (M μ ν)) = M := by
    ext μ ν; exact conjElem_eq_self_of_lie_eq_zero (hMS μ ν)
  simpa only [hM] using hTSR.conj S

/-- Shifted polynomial TSR realization theorem: on any Minkowski Heisenberg algebra `(x, p)` with
`β ≠ 0`, if `1 + 2 P₁ P₁' = (P₁ - 2 X P₁') P₂`, then for every polynomial `Q`,
`x̂ = snyderXShift β x p P₁(u) P₂(u) Q(u)` and `p̂ = tsrMomentum α β p x̂` satisfy
`IsPolyTSRAlgebra α β x̂ p̂ (lorentzAlgGen x p) P₁ P₂`. -/
theorem snyderXShift_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ Q : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xHat := snyderXShift β x p
      (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    IsPolyTSRAlgebra α β xHat (tsrMomentum α β p xHat) (lorentzAlgGen x p) P₁ P₂ := by
  intro u xHat
  set pHat := tsrMomentum α β p xHat
  have hu_cast : ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p = (β ^ 2 : ℂ) • minkowskiAlgSq p := by
    rw [Complex.ofReal_pow]
  have hxx : ∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (β ^ 2 : ℝ)) • lorentzAlgGen x p μ ν := by
    intro μ ν; have hS := snyderXShift_lie_snyderXShift h β P₁ P₂ Q μ ν; dsimp only at hS
    rw [← hu_cast, show (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂ - 2 * P₁ * P₁.derivative = 1
      by rw [← hJac]; ring, map_one, mul_one] at hS
    exact hS
  have hxp_p : ∀ μ ν, ⁅xHat μ, p ν⁆ =
      Complex.I • ((minkowskiMetric μ ν : ℂ) • Polynomial.aeval u P₁ +
        ((β ^ 2 : ℝ) : ℂ) • (p μ * p ν) * Polynomial.aeval u P₂) := fun μ ν ↦ by
    have hP := snyderXShift_lie_p h β P₁ P₂ Q μ ν; dsimp only at hP
    rwa [← hu_cast, ← Complex.ofReal_pow] at hP
  have hxp_symm : ∀ μ ν, ⁅xHat μ, p ν⁆ = ⁅xHat ν, p μ⁆ := fun μ ν ↦ by
    rw [hxp_p μ ν, hxp_p ν μ, minkowskiMetric_symm μ ν,
      mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _)]
  have hMx : IsLorentzVector (lorentzAlgGen x p) xHat := by
    have hL := snyderXShift_isLorentzVector h β P₁ P₂ Q; dsimp only at hL; rwa [← hu_cast] at hL
  have hMp : IsLorentzVector (lorentzAlgGen x p) pHat := by
    rw [show pHat = p - fun ρ ↦ ((α / β : ℝ) : ℂ) • xHat ρ from
      funext (tsrMomentum_def α β p xHat)]
    exact h.isLorentzVector_p.sub (hMx.smul ((α / β : ℝ) : ℂ))
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  rw [isPolyTSRAlgebra_def, tsrInvOp_tsrMomentum α β hβ p xHat, isGeneralizedTSRRelations_def]
  refine ⟨hxx, fun μ ν ↦ ?_, hMx, hMp, h.isLorentzAlgebra, fun μ ν ↦ ?_⟩
  · dsimp only [pHat]; rw [tsrMomentum_def, tsrMomentum_def, sub_lie', lie_sub', lie_sub',
      smul_lie', smul_lie', lie_smul', lie_smul', smul_smul, h.comm_p μ ν, zero_sub,
      lie_skew' (p μ) (xHat ν), smul_neg, hxp_symm ν μ, neg_neg, sub_sub_cancel, hxx μ ν,
      smul_smul]
    congr 1; push_cast; field_simp [hβc]
  · dsimp only [pHat]; rw [tsrMomentum_def, lie_sub', lie_smul', hxp_p μ ν, hxx μ ν,
      tsrQuadTerm_tsrMomentum α β hβ p xHat μ ν, smul_smul,
      show ((α / β : ℝ) : ℂ) * (Complex.I * (β ^ 2 : ℝ)) = Complex.I * ((α * β : ℝ) : ℂ) by
        push_cast; field_simp [hβc], ← smul_smul Complex.I ((α * β : ℝ) : ℂ), ← smul_sub]

/-- Primary polynomial TSR realization: for `β ≠ 0` and `(P₁, P₂)` satisfying the Snyder Jacobi
relation, `snyderX β x p P₁(u) P₂(u)` and `tsrMomentum` satisfy `IsPolyTSRAlgebra`. -/
theorem tsr_realization_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xHat := snyderX β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
    IsPolyTSRAlgebra α β xHat (tsrMomentum α β p xHat) (lorentzAlgGen x p) P₁ P₂ := by
  intro u xHat; have h0 := snyderXShift_isPolyTSRAlgebra h α β hβ P₁ P₂ 0 hJac; dsimp only at h0
  rwa [map_zero, funext (snyderXShift_zero β x p _ _)] at h0

/-- In a Minkowski Heisenberg algebra, `M_{μν}` commutes with every polynomial in `u = β² p²`. -/
theorem snyderXShift_lie_lorentzAlgGen_aeval {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P : Polynomial ℂ) (μ ν : Fin 4) :
    ⁅lorentzAlgGen x p μ ν, Polynomial.aeval (((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p) P⁆ = 0 :=
  lie_aeval_eq_zero_of_lie_eq_zero
    (by rw [lie_smul', h.lie_lorentzAlgGen_minkowskiAlgSq_p μ ν, smul_zero]) P

private lemma snyderXShift_mul_p_antisymm {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ Q : Polynomial ℂ) (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xHat := snyderXShift β x p
      (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    xHat μ * p ν - xHat ν * p μ = lorentzAlgGen x p μ ν * Polynomial.aeval u P₁ := by
  intro u xHat
  have hpμν : p μ * p ν = p ν * p μ := mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _)
  have hpc : ∀ ρ (P : Polynomial ℂ), Polynomial.aeval u P * p ρ = p ρ * Polynomial.aeval u P :=
    fun ρ P ↦ (mul_aeval_comm_of_lie_eq_zero (lie_p_u h β ρ) P).symm
  dsimp only [xHat]; rw [snyderXShift_def, snyderXShift_def, snyderX_def, snyderX_def]
  have h1 : x μ * Polynomial.aeval u P₁ * p ν = x μ * p ν * Polynomial.aeval u P₁ := by
    rw [mul_assoc, hpc ν P₁, ← mul_assoc]
  have h2 : x ν * Polynomial.aeval u P₁ * p μ = x ν * p μ * Polynomial.aeval u P₁ := by
    rw [mul_assoc, hpc μ P₁, ← mul_assoc]
  have h3 : minkowskiAlgDot x p * p μ * Polynomial.aeval u P₂ * p ν =
      minkowskiAlgDot x p * p ν * Polynomial.aeval u P₂ * p μ := by
    simp only [mul_assoc]; rw [hpc ν P₂, ← mul_assoc (p μ), hpμν, mul_assoc (p ν), ← hpc μ P₂]
  have h4 : p μ * Polynomial.aeval u Q * p ν = p ν * Polynomial.aeval u Q * p μ := by
    simp only [mul_assoc]; rw [hpc ν Q, ← mul_assoc (p μ), hpμν, mul_assoc (p ν), ← hpc μ Q]
  simp only [add_mul, Algebra.smul_mul_assoc]
  rw [h1, h2, h3, h4, lorentzAlgGen_def, sub_mul]; abel

/-- First Lorentz generator identity: in any shifted polynomial TSR realization with `β ≠ 0`,
`x̂_μ p̂_ν - x̂_ν p̂_μ = M_{μν} (φ₁ - i α β 1)`. -/
theorem snyderXShift_mul_tsrMomentum_sub {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ Q : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂)
    (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p; let φ₁ := Polynomial.aeval u P₁
    let xHat := snyderXShift β x p φ₁ (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    xHat μ * tsrMomentum α β p xHat ν - xHat ν * tsrMomentum α β p xHat μ =
      lorentzAlgGen x p μ ν * (φ₁ - (Complex.I * ((α * β : ℝ) : ℂ)) • (1 : A)) := by
  intro u φ₁ xHat
  have hTSR := snyderXShift_isPolyTSRAlgebra h α β hβ P₁ P₂ Q hJac
  rw [isPolyTSRAlgebra_def, isGeneralizedTSRRelations_def] at hTSR
  rw [tsrMomentum_def, tsrMomentum_def, show xHat μ * (p ν - ((α / β : ℝ) : ℂ) • xHat ν) -
      xHat ν * (p μ - ((α / β : ℝ) : ℂ) • xHat μ) =
      (xHat μ * p ν - xHat ν * p μ) - ((α / β : ℝ) : ℂ) • ⁅xHat μ, xHat ν⁆ by
    rw [Ring.lie_def]; simp only [mul_sub, Algebra.mul_smul_comm, smul_sub]; abel,
    snyderXShift_mul_p_antisymm h β P₁ P₂ Q μ ν, hTSR.1 μ ν, smul_smul,
    show ((α / β : ℝ) : ℂ) * (Complex.I * (β ^ 2 : ℝ)) = Complex.I * ((α * β : ℝ) : ℂ) by
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
      push_cast; field_simp [hβc], mul_sub, Algebra.mul_smul_comm, mul_one]

/-- Right-inverted first Lorentz generator formula: if `(φ₁ - i α β 1) * inv = 1`, then
`M_{μν} = (x̂_μ p̂_ν - x̂_ν p̂_μ) * inv`. -/
theorem snyderXShift_lorentzAlgGen_eq_mul_inv {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ Q : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) {inv : A}
    (hinv : (Polynomial.aeval (((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p) P₁ -
      (Complex.I * ((α * β : ℝ) : ℂ)) • (1 : A)) * inv = 1) (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xHat := snyderXShift β x p
      (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    lorentzAlgGen x p μ ν =
      (xHat μ * tsrMomentum α β p xHat ν - xHat ν * tsrMomentum α β p xHat μ) * inv := by
  intro u xHat
  rw [snyderXShift_mul_tsrMomentum_sub h α β hβ P₁ P₂ Q hJac μ ν, mul_assoc, hinv, mul_one]

/-- Symmetrized Lorentz generator identity in any shifted polynomial TSR realization (`β ≠ 0`):
`(1/2) (x̂_μ p̂_ν + p̂_ν x̂_μ - x̂_ν p̂_μ - p̂_μ x̂_ν) = M_{μν} φ₁`. -/
theorem snyderXShift_symm_mul_tsrMomentum {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ Q : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂)
    (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p; let φ₁ := Polynomial.aeval u P₁
    let xHat := snyderXShift β x p φ₁ (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    let pHat := tsrMomentum α β p xHat
    (2⁻¹ : ℂ) • (xHat μ * pHat ν + pHat ν * xHat μ - xHat ν * pHat μ - pHat μ * xHat ν) =
      lorentzAlgGen x p μ ν * φ₁ := by
  intro u φ₁ xHat pHat
  have hTSR := snyderXShift_isPolyTSRAlgebra h α β hβ P₁ P₂ Q hJac
  rw [isPolyTSRAlgebra_def, tsrInvOp_tsrMomentum α β hβ p xHat, isGeneralizedTSRRelations_def]
    at hTSR
  have hquad_symm : tsrQuadTerm α β xHat pHat ν μ = tsrQuadTerm α β xHat pHat μ ν := by
    rw [tsrQuadTerm_tsrMomentum α β hβ p xHat ν μ, tsrQuadTerm_tsrMomentum α β hβ p xHat μ ν,
      mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _)]
  have hcomm_diff : ⁅xHat μ, pHat ν⁆ - ⁅xHat ν, pHat μ⁆ =
      -((2 * Complex.I * ((α * β : ℝ) : ℂ)) • lorentzAlgGen x p μ ν) := by
    rw [hTSR.2.2.2.2.2 μ ν, hTSR.2.2.2.2.2 ν μ, minkowskiMetric_symm ν μ, hquad_symm,
      lorentzAlgGen_antisymm x p μ ν, smul_neg, sub_neg_eq_add, ← smul_sub]
    have hcancel : (minkowskiMetric μ ν : ℂ) • φ₁ +
        tsrQuadTerm α β xHat pHat μ ν * Polynomial.aeval u P₂ -
        ((α * β : ℝ) : ℂ) • lorentzAlgGen x p μ ν -
        ((minkowskiMetric μ ν : ℂ) • φ₁ +
          tsrQuadTerm α β xHat pHat μ ν * Polynomial.aeval u P₂ +
          ((α * β : ℝ) : ℂ) • lorentzAlgGen x p μ ν) =
        -((2 : ℂ) • (((α * β : ℝ) : ℂ) • lorentzAlgGen x p μ ν)) := by rw [two_smul]; abel
    rw [hcancel, smul_neg, smul_smul, smul_smul]; congr 2; ring
  have hdecomp : xHat μ * pHat ν + pHat ν * xHat μ - xHat ν * pHat μ - pHat μ * xHat ν =
      (2 : ℂ) • (xHat μ * pHat ν - xHat ν * pHat μ) - (⁅xHat μ, pHat ν⁆ - ⁅xHat ν, pHat μ⁆) := by
    rw [Ring.lie_def, Ring.lie_def, two_smul]; abel
  rw [hdecomp, snyderXShift_mul_tsrMomentum_sub h α β hβ P₁ P₂ Q hJac μ ν, hcomm_diff,
    sub_neg_eq_add, mul_sub, Algebra.mul_smul_comm, mul_one, smul_sub, smul_smul,
    show 2 * (Complex.I * ((α * β : ℝ) : ℂ)) = 2 * Complex.I * ((α * β : ℝ) : ℂ) by ring,
    sub_add_cancel, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- Right-inverted symmetrized Lorentz generator formula: if `φ₁ * invφ₁ = 1`, then
`M_{μν} = (1/2) (x̂_μ p̂_ν + p̂_ν x̂_μ - x̂_ν p̂_μ - p̂_μ x̂_ν) * invφ₁`. -/
theorem snyderXShift_lorentzAlgGen_eq_symm_mul_inv {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ Q : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) {invφ₁ : A}
    (hinv : Polynomial.aeval (((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p) P₁ * invφ₁ = 1)
    (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xHat := snyderXShift β x p
      (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    let pHat := tsrMomentum α β p xHat
    lorentzAlgGen x p μ ν = (2⁻¹ : ℂ) •
      ((xHat μ * pHat ν + pHat ν * xHat μ - xHat ν * pHat μ - pHat μ * xHat ν) * invφ₁) := by
  intro u xHat pHat
  rw [← Algebra.smul_mul_assoc, snyderXShift_symm_mul_tsrMomentum h α β hβ P₁ P₂ Q hJac μ ν,
    mul_assoc, hinv, mul_one]

/-- First Lorentz generator identity for the primary polynomial realization. -/
theorem tsr_realization_mul_tsrMomentum_sub {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂)
    (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p; let φ₁ := Polynomial.aeval u P₁
    let xHat := snyderX β x p φ₁ (Polynomial.aeval u P₂); let pHat := tsrMomentum α β p xHat
    xHat μ * pHat ν - xHat ν * pHat μ =
      lorentzAlgGen x p μ ν * (φ₁ - (Complex.I * ((α * β : ℝ) : ℂ)) • (1 : A)) := by
  intro u φ₁ xHat pHat
  have h0 := snyderXShift_mul_tsrMomentum_sub h α β hβ P₁ P₂ 0 hJac μ ν; dsimp only at h0
  rwa [map_zero, funext (snyderXShift_zero β x p φ₁ (Polynomial.aeval u P₂))] at h0

/-- Symmetrized Lorentz generator identity for the primary polynomial realization. -/
theorem tsr_realization_symm_mul_tsrMomentum {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂)
    (μ ν : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p; let φ₁ := Polynomial.aeval u P₁
    let xHat := snyderX β x p φ₁ (Polynomial.aeval u P₂); let pHat := tsrMomentum α β p xHat
    (2⁻¹ : ℂ) • (xHat μ * pHat ν + pHat ν * xHat μ - xHat ν * pHat μ - pHat μ * xHat ν) =
      lorentzAlgGen x p μ ν * φ₁ := by
  intro u φ₁ xHat pHat
  have h0 := snyderXShift_symm_mul_tsrMomentum h α β hβ P₁ P₂ 0 hJac μ ν; dsimp only at h0
  rwa [map_zero, funext (snyderXShift_zero β x p φ₁ (Polynomial.aeval u P₂))] at h0

/-- Eliminated `[x̂_μ, p̂_ν]` relation in any generalized TSR algebra where
`x̂_μ p̂_ν + p̂_ν x̂_μ - x̂_ν p̂_μ - p̂_μ x̂_ν = 2 M_{μν} φ₁` and `φ₁ * invφ₁ = 1`. -/
theorem IsGeneralizedTSRRelations.lie_xHat_pHat_eliminated
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ invφ₁ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂) {μ ν : Fin 4}
    (hM : xHat μ * pHat ν + pHat ν * xHat μ - xHat ν * pHat μ - pHat μ * xHat ν =
      (2 : ℂ) • (M μ ν * φ₁)) (hinv : φ₁ * invφ₁ = 1) :
    ⁅xHat μ, pHat ν⁆ = Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ +
      tsrQuadTerm α β xHat pHat μ ν * φ₂ - ((α * β / 2 : ℝ) : ℂ) •
        ((xHat μ * pHat ν + pHat ν * xHat μ - xHat ν * pHat μ - pHat μ * xHat ν) * invφ₁)) := by
  rw [isGeneralizedTSRRelations_def] at hTSR
  rw [hTSR.2.2.2.2.2 μ ν, hM, Algebra.smul_mul_assoc, mul_assoc, hinv, mul_one, smul_smul]
  congr 2; push_cast; ring

/-- Original TSR realization (`P₁ = 1, P₂ = 1`): on any Minkowski Heisenberg algebra with
`β ≠ 0`, `snyderX β x p 1 1` and `tsrMomentum` satisfy `IsPolyTSRAlgebra` at `P₁ = P₂ = 1`. -/
theorem tsr_original_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) :
    let xHat := snyderX β x p 1 1
    IsPolyTSRAlgebra α β xHat (tsrMomentum α β p xHat) (lorentzAlgGen x p) 1 1 := by
  intro xHat; simpa only [map_one] using tsr_realization_isPolyTSRAlgebra h α β hβ 1 1 (by simp)

/-- Reordered quadratic `[x̂_μ, p̂_ν]` identity for the original TSR algebra (`φ₁ = φ₂ = 1`)
whenever `x̂_μ p̂_ν - x̂_ν p̂_μ = (1 - i α β) M_{μν}`. -/
theorem IsGeneralizedTSRRelations.lie_xHat_pHat_original
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M 1 1) {μ ν : Fin 4}
    (hM : xHat μ * pHat ν - xHat ν * pHat μ =
      ((1 : ℂ) - Complex.I * ((α * β : ℝ) : ℂ)) • M μ ν) :
    ⁅xHat μ, pHat ν⁆ = Complex.I • ((minkowskiMetric μ ν : ℂ) • (1 : A) +
      ((α ^ 2 : ℝ) : ℂ) • (xHat μ * xHat ν) + ((β ^ 2 : ℝ) : ℂ) • (pHat ν * pHat μ) +
      ((α * β : ℝ) : ℂ) • (xHat ν * pHat μ) + ((α * β : ℝ) : ℂ) • (pHat μ * xHat ν)) := by
  rw [isGeneralizedTSRRelations_def] at hTSR
  rw [hTSR.2.2.2.2.2 μ ν, mul_one, tsrQuadTerm_def, mul_eq_of_lie (hTSR.2.1 μ ν),
    show xHat μ * pHat ν = xHat ν * pHat μ + ((1 : ℂ) - Complex.I * ((α * β : ℝ) : ℂ)) • M μ ν by
      rw [← hM]; abel]
  congr 1; simp only [smul_add, smul_sub, smul_smul, sub_smul, one_smul]
  rw [show ((β ^ 2 : ℝ) : ℂ) * (Complex.I * ((α ^ 2 : ℝ) : ℂ)) =
    ((α * β : ℝ) : ℂ) * (Complex.I * ((α * β : ℝ) : ℂ)) by push_cast; ring]
  abel

/-- In the primary original TSR realization (`P₁ = 1, P₂ = 1`), `[x̂_μ, p̂_ν]` satisfies the
reordered quadratic relation unconditionally for `β ≠ 0`. -/
theorem tsr_original_lie_xHat_pHat {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hβ : β ≠ 0) (μ ν : Fin 4) :
    let xHat := snyderX β x p 1 1; let pHat := tsrMomentum α β p xHat
    ⁅xHat μ, pHat ν⁆ = Complex.I • ((minkowskiMetric μ ν : ℂ) • (1 : A) +
      ((α ^ 2 : ℝ) : ℂ) • (xHat μ * xHat ν) + ((β ^ 2 : ℝ) : ℂ) • (pHat ν * pHat μ) +
      ((α * β : ℝ) : ℂ) • (xHat ν * pHat μ) + ((α * β : ℝ) : ℂ) • (pHat μ * xHat ν)) := by
  intro xHat pHat; have hPoly := tsr_original_isPolyTSRAlgebra h α β hβ
  dsimp only at hPoly; rw [isPolyTSRAlgebra_def, map_one] at hPoly
  have hM0 := tsr_realization_mul_tsrMomentum_sub h α β hβ 1 1 (by simp) μ ν
  dsimp only at hM0; rw [map_one] at hM0
  exact hPoly.lie_xHat_pHat_original
    (by rw [hM0, mul_sub, mul_one, Algebra.mul_smul_comm, mul_one, sub_smul, one_smul])

/-- Born duality `(α, β, x̂, p̂) ↦ (-β, α, -p̂, x̂)` preserves `tsrLinearCombo`. -/
theorem tsrLinearCombo_bornDual (α β : ℝ) (xHat pHat : Fin 4 → A) (μ : Fin 4) :
    tsrLinearCombo (-β) α (-pHat) xHat μ = tsrLinearCombo α β xHat pHat μ := by
  rw [tsrLinearCombo_def, tsrLinearCombo_def, Pi.neg_apply, Complex.ofReal_neg, smul_neg,
    neg_smul, neg_neg, add_comm]

/-- Born duality `(α, β, x̂, p̂) ↦ (-β, α, -p̂, x̂)` preserves `tsrQuadTerm`. -/
theorem tsrQuadTerm_bornDual (α β : ℝ) (xHat pHat : Fin 4 → A) (μ ν : Fin 4) :
    tsrQuadTerm (-β) α (-pHat) xHat μ ν = tsrQuadTerm α β xHat pHat μ ν := by
  rw [tsrQuadTerm_eq_mul, tsrQuadTerm_eq_mul, tsrLinearCombo_bornDual, tsrLinearCombo_bornDual]

/-- Born duality `(α, β, x̂, p̂) ↦ (-β, α, -p̂, x̂)` preserves `tsrInvOp`. -/
theorem tsrInvOp_bornDual (α β : ℝ) (xHat pHat : Fin 4 → A) :
    tsrInvOp (-β) α (-pHat) xHat = tsrInvOp α β xHat pHat := by
  rw [tsrInvOp_eq_sq, tsrInvOp_eq_sq, funext (tsrLinearCombo_bornDual α β xHat pHat)]

/-- In any generalized TSR algebra with antisymmetric `M_{μν}`, the commutator of
`L_μ = α x̂_μ + β p̂_μ` satisfies `[L_μ, L_ν] (1 - i α β φ₂) = 0`. -/
theorem IsGeneralizedTSRRelations.lie_tsrLinearCombo_mul_sub_eq_zero
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂)
    (hM : ∀ μ ν, M ν μ = -M μ ν) (μ ν : Fin 4) :
    ⁅tsrLinearCombo α β xHat pHat μ, tsrLinearCombo α β xHat pHat ν⁆ *
      (1 - (Complex.I * ((α * β : ℝ) : ℂ)) • φ₂) = 0 := by
  set L := tsrLinearCombo α β xHat pHat
  rw [isGeneralizedTSRRelations_def] at hTSR; rcases hTSR with ⟨hxx, hpp, -, -, -, hxp⟩
  have hxp_diff : ⁅xHat μ, pHat ν⁆ - ⁅xHat ν, pHat μ⁆ =
      Complex.I • (⁅L μ, L ν⁆ * φ₂) - (2 * Complex.I * ((α * β : ℝ) : ℂ)) • M μ ν := by
    rw [hxp μ ν, hxp ν μ, minkowskiMetric_symm ν μ, hM μ ν, smul_neg, sub_neg_eq_add, ← smul_sub,
      show (minkowskiMetric μ ν : ℂ) • φ₁ + tsrQuadTerm α β xHat pHat μ ν * φ₂ -
          ((α * β : ℝ) : ℂ) • M μ ν -
          ((minkowskiMetric μ ν : ℂ) • φ₁ + tsrQuadTerm α β xHat pHat ν μ * φ₂ +
            ((α * β : ℝ) : ℂ) • M μ ν) =
        (tsrQuadTerm α β xHat pHat μ ν - tsrQuadTerm α β xHat pHat ν μ) * φ₂ -
          (2 : ℂ) • (((α * β : ℝ) : ℂ) • M μ ν) by rw [sub_mul, two_smul]; abel,
      tsrQuadTerm_eq_mul, tsrQuadTerm_eq_mul, ← Ring.lie_def, smul_sub, smul_smul, smul_smul]
    congr 2; ring
  have hL_lie : ⁅L μ, L ν⁆ = (Complex.I * ((α * β : ℝ) : ℂ)) • (⁅L μ, L ν⁆ * φ₂) := by
    change ⁅tsrLinearCombo α β xHat pHat μ, tsrLinearCombo α β xHat pHat ν⁆ = _
    rw [tsrLinearCombo_def, tsrLinearCombo_def, add_lie', lie_add', lie_add', smul_lie',
      smul_lie', smul_lie', smul_lie', lie_smul', lie_smul', lie_smul', lie_smul', smul_smul,
      smul_smul, smul_smul, smul_smul, hxx μ ν, hpp μ ν, lie_skew' (pHat μ) (xHat ν), smul_neg]
    have hmid : ((α : ℂ) * (β : ℂ)) • ⁅xHat μ, pHat ν⁆ +
        -(((β : ℂ) * (α : ℂ)) • ⁅xHat ν, pHat μ⁆) =
        ((α * β : ℝ) : ℂ) • (⁅xHat μ, pHat ν⁆ - ⁅xHat ν, pHat μ⁆) := by
      rw [mul_comm (β : ℂ), ← Complex.ofReal_mul, ← sub_eq_add_neg, ← smul_sub]
    rw [add_assoc (((α : ℂ) * (α : ℂ)) • _), ← add_assoc (((α : ℂ) * (β : ℂ)) • _), hmid,
      hxp_diff]
    simp only [smul_sub, smul_smul]
    rw [show ((α : ℂ) * (α : ℂ)) * (Complex.I * ((β ^ 2 : ℝ) : ℂ)) =
        Complex.I * (((α * β) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ((β : ℂ) * (β : ℂ)) * (Complex.I * ((α ^ 2 : ℝ) : ℂ)) =
        Complex.I * (((α * β) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ((α * β : ℝ) : ℂ) * (2 * Complex.I * ((α * β : ℝ) : ℂ)) =
        (2 : ℂ) * (Complex.I * (((α * β) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      mul_comm ((α * β : ℝ) : ℂ) Complex.I, mul_smul (2 : ℂ), two_smul]
    abel
  rw [mul_sub, mul_one, Algebra.mul_smul_comm, ← hL_lie, sub_self]

/-- Born duality invariance of `IsGeneralizedTSRRelations` under
`(α, β, x̂, p̂, M) ↦ (-β, α, -p̂, x̂, M)` for antisymmetric `M` and commuting `L_μ`. -/
theorem IsGeneralizedTSRRelations.bornDual
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ φ₂ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂) (hM : ∀ μ ν, M ν μ = -M μ ν)
    (hcomm : ∀ μ ν, ⁅tsrLinearCombo α β xHat pHat μ, tsrLinearCombo α β xHat pHat ν⁆ = 0) :
    IsGeneralizedTSRRelations (-β) α (-pHat) xHat M φ₁ φ₂ := by
  rw [isGeneralizedTSRRelations_def] at hTSR ⊢
  rcases hTSR with ⟨hxx, hpp, hMx, hMp, hMM, hxp⟩
  refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, hMp.neg, hMx, hMM, fun μ ν ↦ ?_⟩
  · simp only [Pi.neg_apply, neg_lie', lie_neg', neg_neg, hpp μ ν]
  · rw [hxx μ ν]; congr 1; push_cast; ring
  · have hquad_symm : tsrQuadTerm α β xHat pHat ν μ = tsrQuadTerm α β xHat pHat μ ν := by
      have h0 := hcomm ν μ
      rwa [Ring.lie_def, ← tsrQuadTerm_eq_mul, ← tsrQuadTerm_eq_mul, sub_eq_zero] at h0
    simp only [Pi.neg_apply, neg_lie', ← lie_skew' (xHat ν) (pHat μ)]
    rw [hxp ν μ, minkowskiMetric_symm ν μ, tsrQuadTerm_bornDual, hquad_symm, hM μ ν,
      smul_neg, sub_neg_eq_add]
    congr 1
    rw [show ((-β * α : ℝ) : ℂ) = -((α * β : ℝ) : ℂ) by push_cast; ring, neg_smul, sub_neg_eq_add]

/-- Born duality invariance of `IsPolyTSRAlgebra` under `(α, β, x̂, p̂) ↦ (-β, α, -p̂, x̂)`. -/
theorem IsPolyTSRAlgebra.bornDual
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {P₁ P₂ : Polynomial ℂ}
    (hTSR : IsPolyTSRAlgebra α β xHat pHat M P₁ P₂) (hM : ∀ μ ν, M ν μ = -M μ ν)
    (hcomm : ∀ μ ν, ⁅tsrLinearCombo α β xHat pHat μ, tsrLinearCombo α β xHat pHat ν⁆ = 0) :
    IsPolyTSRAlgebra (-β) α (-pHat) xHat M P₁ P₂ := by
  rw [isPolyTSRAlgebra_def] at hTSR ⊢; rw [tsrInvOp_bornDual]; exact hTSR.bornDual hM hcomm

/-- Unconditional Born duality when `φ₂ = c • 1` for `c : ℝ` (`1 - i α β c ≠ 0` in `ℂ`). -/
theorem IsGeneralizedTSRRelations.bornDual_of_real_smul
    {α β : ℝ} (c : ℝ) {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ ((c : ℂ) • (1 : A)))
    (hM : ∀ μ ν, M ν μ = -M μ ν) :
    IsGeneralizedTSRRelations (-β) α (-pHat) xHat M φ₁ ((c : ℂ) • (1 : A)) := by
  refine hTSR.bornDual hM fun μ ν ↦ ?_
  have hzero := hTSR.lie_tsrLinearCombo_mul_sub_eq_zero hM μ ν
  set z : ℂ := 1 - Complex.I * ((α * β * c : ℝ) : ℂ)
  have hz_ne : z ≠ 0 := fun hz ↦ by simpa [z] using congrArg Complex.re hz
  rw [show (1 : A) - (Complex.I * ((α * β : ℝ) : ℂ)) • ((c : ℂ) • (1 : A)) = z • (1 : A) by
    rw [smul_smul, sub_smul, one_smul]; congr 2; push_cast; ring,
    Algebra.mul_smul_comm, mul_one] at hzero
  simpa only [smul_zero, inv_smul_smul₀ hz_ne] using congrArg (z⁻¹ • ·) hzero

/-- Unconditional Born duality for `φ₂ = 1` (original TSR case). -/
theorem IsGeneralizedTSRRelations.bornDual_of_phi2_eq_one
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ 1) (hM : ∀ μ ν, M ν μ = -M μ ν) :
    IsGeneralizedTSRRelations (-β) α (-pHat) xHat M φ₁ 1 := by
  have h1 : (((1 : ℝ) : ℂ) • (1 : A)) = 1 := by simp
  rw [← h1] at hTSR ⊢; exact hTSR.bornDual_of_real_smul 1 hM

/-- Unconditional Born duality for `φ₂ = 0` (Maggiore-type TSR case). -/
theorem IsGeneralizedTSRRelations.bornDual_of_phi2_eq_zero
    {α β : ℝ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ : A}
    (hTSR : IsGeneralizedTSRRelations α β xHat pHat M φ₁ 0) (hM : ∀ μ ν, M ν μ = -M μ ν) :
    IsGeneralizedTSRRelations (-β) α (-pHat) xHat M φ₁ 0 := by
  have h0 : (((0 : ℝ) : ℂ) • (1 : A)) = 0 := by simp
  rw [← h0] at hTSR ⊢; exact hTSR.bornDual_of_real_smul 0 hM

/-- Dual de Sitter momentum realization `p̂_μ = p_μ φ₁ + α² (p · x) x_μ φ₂`. -/
def dualTSRP (α : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) : A :=
  p μ * φ₁ + ((α ^ 2 : ℝ) : ℂ) • (minkowskiAlgDot p x * x μ * φ₂)

/-- Definitional unfolding of `dualTSRP`. -/
theorem dualTSRP_def (α : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) :
    dualTSRP α x p φ₁ φ₂ μ =
      p μ * φ₁ + ((α ^ 2 : ℝ) : ℂ) • (minkowskiAlgDot p x * x μ * φ₂) := by rfl

/-- Dual noncommutative coordinate `x̂_μ = x_μ - (β / α) p̂_μ`. -/
def dualTSRX (α β : ℝ) (x pHat : Fin 4 → A) (μ : Fin 4) : A := x μ - ((β / α : ℝ) : ℂ) • pHat μ

/-- Definitional unfolding of `dualTSRX`. -/
theorem dualTSRX_def (α β : ℝ) (x pHat : Fin 4 → A) (μ : Fin 4) :
    dualTSRX α β x pHat μ = x μ - ((β / α : ℝ) : ℂ) • pHat μ := by rfl

/-- Relation `snyderX (-α) p (-x) φ₁ φ₂ = dualTSRP α x p φ₁ φ₂`. -/
theorem snyderX_swap_neg_right_eq_dualTSRP (α : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) :
    snyderX (-α) p (-x) φ₁ φ₂ μ = dualTSRP α x p φ₁ φ₂ μ := by
  rw [snyderX_def, dualTSRP_def, minkowskiAlgDot_neg_right, Pi.neg_apply, neg_mul_neg,
    Complex.ofReal_neg, neg_sq, ← Complex.ofReal_pow]

/-- Relation `-tsrMomentum β (-α) (-x) p̂ = dualTSRX α β x p̂`. -/
theorem tsrMomentum_swap_neg_right_eq_neg_dualTSRX (α β : ℝ) (x pHat : Fin 4 → A) (μ : Fin 4) :
    -tsrMomentum β (-α) (-x) pHat μ = dualTSRX α β x pHat μ := by
  rw [tsrMomentum_def, dualTSRX_def, Pi.neg_apply, div_neg, Complex.ofReal_neg, neg_smul,
    sub_neg_eq_add, neg_add_rev, neg_neg, sub_eq_neg_add]

/-- Coordinate recovery `α x̂_μ + β p̂_μ = α x_μ` for `x̂ = dualTSRX α β x p̂` when `α ≠ 0`. -/
theorem tsrLinearCombo_dualTSRX (α β : ℝ) (hα : α ≠ 0) (x pHat : Fin 4 → A) (μ : Fin 4) :
    tsrLinearCombo α β (dualTSRX α β x pHat) pHat μ = (α : ℂ) • x μ := by
  rw [tsrLinearCombo_def, dualTSRX_def, smul_sub, smul_smul,
    show (α : ℂ) * ((β / α : ℝ) : ℂ) = (β : ℂ) by exact_mod_cast mul_div_cancel₀ β hα]; abel

/-- For `x̂ = dualTSRX α β x p̂` and `α ≠ 0`, `tsrInvOp α β x̂ p̂ = α² x²`. -/
theorem tsrInvOp_dualTSRX (α β : ℝ) (hα : α ≠ 0) (x pHat : Fin 4 → A) :
    tsrInvOp α β (dualTSRX α β x pHat) pHat = ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq x := by
  rw [tsrInvOp_eq_sq, funext (tsrLinearCombo_dualTSRX α β hα x pHat), minkowskiAlgSq_smul,
    Complex.ofReal_pow]

/-- Dual de Sitter subalgebra (`[p̂_μ, p̂_ν] = i α² M_{μν}`) under the Snyder Jacobi relation. -/
theorem dual_tsr_realization_isSnyderAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α : ℝ) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let v : A := ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq x
    IsSnyderAlgebra α (dualTSRP α x p (Polynomial.aeval v P₁) (Polynomial.aeval v P₂))
      (lorentzAlgGen x p) := by
  intro v; have hS := snyderX_isSnyderAlgebra h.swap_neg_right (-α) P₁ P₂ hJac; dsimp only at hS
  have hv_eq : (((-α : ℝ) : ℂ) ^ 2) • minkowskiAlgSq (fun μ ↦ -x μ) = v := by
    change (((-α : ℝ) : ℂ) ^ 2) • minkowskiAlgSq (-x) = v
    rw [minkowskiAlgSq_neg, Complex.ofReal_neg, neg_sq, ← Complex.ofReal_pow]
  rw [hv_eq, h.lorentzAlgGen_swap_neg_right] at hS
  change IsSnyderAlgebra (-α)
    (snyderX (-α) p (-x) (Polynomial.aeval v P₁) (Polynomial.aeval v P₂))
    (lorentzAlgGen x p) at hS
  rw [funext (snyderX_swap_neg_right_eq_dualTSRP α x p _ _), isSnyderAlgebra_def] at hS
  rw [isSnyderAlgebra_def]; rcases hS with ⟨hpp, hMp, hMM⟩
  exact ⟨fun μ ν ↦ by rw [hpp μ ν, neg_sq], hMp, hMM⟩

/-- Dual polynomial TSR realization: for `α ≠ 0` and `(P₁, P₂)` satisfying the Snyder Jacobi
relation, `dualTSRP` and `dualTSRX` satisfy `IsPolyTSRAlgebra`. -/
theorem dual_tsr_realization_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α β : ℝ) (hα : α ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let v : A := ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq x
    let pHat := dualTSRP α x p (Polynomial.aeval v P₁) (Polynomial.aeval v P₂)
    IsPolyTSRAlgebra α β (dualTSRX α β x pHat) pHat (lorentzAlgGen x p) P₁ P₂ := by
  intro v pHat; have hnegα : -α ≠ 0 := neg_ne_zero.mpr hα
  have hPrim := tsr_realization_isPolyTSRAlgebra h.swap_neg_right β (-α) hnegα P₁ P₂ hJac
  dsimp only at hPrim
  have hv_eq : (((-α) ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (fun μ ↦ -x μ) = v := by
    change (((-α) ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (-x) = v; rw [minkowskiAlgSq_neg, neg_sq]
  rw [hv_eq, h.lorentzAlgGen_swap_neg_right] at hPrim
  set sX := snyderX (-α) p (-x) (Polynomial.aeval v P₁) (Polynomial.aeval v P₂)
  change IsPolyTSRAlgebra β (-α) sX (tsrMomentum β (-α) (-x) sX)
    (lorentzAlgGen x p) P₁ P₂ at hPrim
  rw [show sX = pHat from funext (snyderX_swap_neg_right_eq_dualTSRP α x p _ _)] at hPrim
  have hDual := hPrim.bornDual (lorentzAlgGen_antisymm x p) fun μ ν ↦ by
    rw [tsrLinearCombo_tsrMomentum β (-α) hnegα (-x) pHat μ,
      tsrLinearCombo_tsrMomentum β (-α) hnegα (-x) pHat ν,
      Pi.neg_apply, Pi.neg_apply, smul_lie', lie_smul', neg_lie', lie_neg', neg_neg,
      h.comm_x μ ν, smul_zero, smul_zero]
  have hx_eq : -tsrMomentum β (-α) (-x) pHat = dualTSRX α β x pHat :=
    funext (tsrMomentum_swap_neg_right_eq_neg_dualTSRX α β x pHat)
  rwa [neg_neg, hx_eq] at hDual

/-- Canonically rotated position operator `x̄_μ = cos(ε) x_μ - (β / α) sin(ε) p_μ`. -/
def rotX (α β ε : ℝ) (x p : Fin 4 → A) (μ : Fin 4) : A :=
  (Real.cos ε : ℂ) • x μ - ((β / α * Real.sin ε : ℝ) : ℂ) • p μ

/-- Definitional unfolding of `rotX`. -/
theorem rotX_def (α β ε : ℝ) (x p : Fin 4 → A) (μ : Fin 4) :
    rotX α β ε x p μ = (Real.cos ε : ℂ) • x μ - ((β / α * Real.sin ε : ℝ) : ℂ) • p μ := by rfl

/-- Canonically rotated momentum operator `p̄_μ = cos(ε) p_μ + (α / β) sin(ε) x_μ`. -/
def rotP (α β ε : ℝ) (x p : Fin 4 → A) (μ : Fin 4) : A :=
  (Real.cos ε : ℂ) • p μ + ((α / β * Real.sin ε : ℝ) : ℂ) • x μ

/-- Definitional unfolding of `rotP`. -/
theorem rotP_def (α β ε : ℝ) (x p : Fin 4 → A) (μ : Fin 4) :
    rotP α β ε x p μ = (Real.cos ε : ℂ) • p μ + ((α / β * Real.sin ε : ℝ) : ℂ) • x μ := by rfl

private lemma cos_sq_add_scaled_sin_sq {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ) :
    (Real.cos ε : ℂ) * (Real.cos ε : ℂ) +
      ((β / α * Real.sin ε : ℝ) : ℂ) * ((α / β * Real.sin ε : ℝ) : ℂ) = 1 := by
  have hmul : (β / α * Real.sin ε) * (α / β * Real.sin ε) = Real.sin ε ^ 2 := by
    field_simp [hα, hβ]
  exact_mod_cast (by linear_combination hmul + Real.cos_sq_add_sin_sq ε :
    Real.cos ε * Real.cos ε + (β / α * Real.sin ε) * (α / β * Real.sin ε) = 1)

/-- Canonical phase-space rotation `(x̄, p̄) = (rotX α β ε x p, rotP α β ε x p)` preserves
`IsMinkowskiHeisenberg` whenever `α ≠ 0` and `β ≠ 0`. -/
theorem rotX_rotP_isMinkowskiHeisenberg {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ) :
    IsMinkowskiHeisenberg (rotX α β ε x p) (rotP α β ε x p) := by
  rw [isMinkowskiHeisenberg_def]; refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [rotX_def, rotX_def, sub_lie', lie_sub', lie_sub', smul_lie', smul_lie', smul_lie',
      smul_lie', lie_smul', lie_smul', lie_smul', lie_smul', smul_smul, smul_smul, smul_smul,
      smul_smul, h.comm_x μ ν, h.comm_p μ ν, h.lie_x_p μ ν, h.lie_p_x μ ν, smul_zero, smul_zero,
      zero_sub, sub_zero, neg_smul, smul_neg, sub_neg_eq_add,
      mul_comm (((β / α * Real.sin ε : ℝ) : ℂ)), neg_add_cancel]
  · rw [rotP_def, rotP_def, add_lie', lie_add', lie_add', smul_lie', smul_lie', smul_lie',
      smul_lie', lie_smul', lie_smul', lie_smul', lie_smul', smul_smul, smul_smul, smul_smul,
      smul_smul, h.comm_p μ ν, h.comm_x μ ν, h.lie_p_x μ ν, h.lie_x_p μ ν, smul_zero, smul_zero,
      zero_add, add_zero, neg_smul, smul_neg, mul_comm (((α / β * Real.sin ε : ℝ) : ℂ)),
      neg_add_cancel]
  · rw [rotX_def, rotP_def, sub_lie', lie_add', lie_add', smul_lie', smul_lie', smul_lie',
      smul_lie', lie_smul', lie_smul', lie_smul', lie_smul', smul_smul, smul_smul, smul_smul,
      smul_smul, h.comm_x μ ν, h.comm_p μ ν, h.lie_x_p μ ν, h.lie_p_x μ ν, smul_zero, smul_zero,
      add_zero, zero_add, neg_smul, smul_neg, sub_neg_eq_add, ← add_smul,
      cos_sq_add_scaled_sin_sq hα hβ ε, one_smul]

/-- Orbital Lorentz generators are invariant under `(x, p) ↦ (rotX α β ε x p, rotP α β ε x p)`. -/
theorem lorentzAlgGen_rotX_rotP {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ε : ℝ) :
    lorentzAlgGen (rotX α β ε x p) (rotP α β ε x p) = lorentzAlgGen x p := by
  ext μ ν; rw [lorentzAlgGen_def, lorentzAlgGen_def, rotX_def, rotX_def, rotP_def, rotP_def]
  simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub,
    smul_smul, mul_eq_of_lie (h.comm_x μ ν) |>.trans (add_zero _),
    mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _),
    mul_eq_sub_lie (h.lie_x_p ν μ), mul_eq_sub_lie (h.lie_x_p μ ν), minkowskiMetric_symm ν μ]
  set c : ℂ := (Real.cos ε : ℂ); set s₁ : ℂ := ((β / α * Real.sin ε : ℝ) : ℂ)
  set s₂ : ℂ := ((α / β * Real.sin ε : ℝ) : ℂ)
  have hlin : (c * c) • (x μ * p ν) - (c * s₁) • (p ν * p μ) +
      ((s₂ * c) • (x ν * x μ) -
        ((s₂ * s₁) • (x ν * p μ) - (s₂ * (s₁ * (Complex.I * (minkowskiMetric μ ν : ℂ)))) • 1)) -
      ((c * c) • (x ν * p μ) - (c * s₁) • (p ν * p μ) +
        ((s₂ * c) • (x ν * x μ) -
          ((s₂ * s₁) • (x μ * p ν) -
            (s₂ * (s₁ * (Complex.I * (minkowskiMetric μ ν : ℂ)))) • 1))) =
      (c * c + s₁ * s₂) • (x μ * p ν - x ν * p μ) := by
    rw [mul_comm s₂ s₁]; simp only [smul_sub, add_smul]; abel
  rw [hlin, cos_sq_add_scaled_sin_sq hα hβ ε, one_smul]

/-- Two-parameter interpolating coordinate realization
`x̂_μ = x̄_μ φ₁(β² p̄²) + β² (x̄ · p̄) p̄_μ φ₂(β² p̄²) + (β / α) a p̄_μ`. -/
def interpTSRX (α β : ℝ) (x p : Fin 4 → A) (P₁ P₂ : Polynomial ℂ) (a ε : ℝ) (μ : Fin 4) : A :=
  let xBar := rotX α β ε x p; let pBar := rotP α β ε x p
  let uBar := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pBar
  xBar μ * Polynomial.aeval uBar P₁ +
    ((β ^ 2 : ℝ) : ℂ) • (minkowskiAlgDot xBar pBar * pBar μ * Polynomial.aeval uBar P₂) +
    ((β / α * a : ℝ) : ℂ) • pBar μ

/-- Definitional unfolding of `interpTSRX`. -/
theorem interpTSRX_def (α β : ℝ) (x p : Fin 4 → A) (P₁ P₂ : Polynomial ℂ) (a ε : ℝ) (μ : Fin 4) :
    interpTSRX α β x p P₁ P₂ a ε μ =
      let xBar := rotX α β ε x p; let pBar := rotP α β ε x p
      let uBar := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pBar
      xBar μ * Polynomial.aeval uBar P₁ +
        ((β ^ 2 : ℝ) : ℂ) • (minkowskiAlgDot xBar pBar * pBar μ * Polynomial.aeval uBar P₂) +
        ((β / α * a : ℝ) : ℂ) • pBar μ := by rfl

/-- Two-parameter interpolating momentum realization
`p̂_μ = (1 - a) p̄_μ - (α / β) (x̄_μ φ₁(β² p̄²) + β² (x̄ · p̄) p̄_μ φ₂(β² p̄²))`. -/
def interpTSRP (α β : ℝ) (x p : Fin 4 → A) (P₁ P₂ : Polynomial ℂ) (a ε : ℝ) (μ : Fin 4) : A :=
  let xBar := rotX α β ε x p; let pBar := rotP α β ε x p
  let uBar := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pBar
  ((1 - a : ℝ) : ℂ) • pBar μ - ((α / β : ℝ) : ℂ) • (xBar μ * Polynomial.aeval uBar P₁ +
    ((β ^ 2 : ℝ) : ℂ) • (minkowskiAlgDot xBar pBar * pBar μ * Polynomial.aeval uBar P₂))

/-- Definitional unfolding of `interpTSRP`. -/
theorem interpTSRP_def (α β : ℝ) (x p : Fin 4 → A) (P₁ P₂ : Polynomial ℂ) (a ε : ℝ) (μ : Fin 4) :
    interpTSRP α β x p P₁ P₂ a ε μ =
      let xBar := rotX α β ε x p; let pBar := rotP α β ε x p
      let uBar := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pBar
      ((1 - a : ℝ) : ℂ) • pBar μ - ((α / β : ℝ) : ℂ) • (xBar μ * Polynomial.aeval uBar P₁ +
        ((β ^ 2 : ℝ) : ℂ) •
          (minkowskiAlgDot xBar pBar * pBar μ * Polynomial.aeval uBar P₂)) := by rfl

/-- Identification of `interpTSRX` with `snyderXShift` on `(rotX, rotP)` with constant shift
polynomial `C (a / (α β))`. -/
theorem interpTSRX_eq_snyderXShift {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (a ε : ℝ) (μ : Fin 4) :
    let xBar := rotX α β ε x p; let pBar := rotP α β ε x p
    let uBar := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pBar
    interpTSRX α β x p P₁ P₂ a ε μ =
      snyderXShift β xBar pBar (Polynomial.aeval uBar P₁) (Polynomial.aeval uBar P₂)
        (Polynomial.aeval uBar (Polynomial.C ((a / (α * β) : ℝ) : ℂ))) μ := by
  intro xBar pBar uBar; rw [interpTSRX_def, snyderXShift_def, snyderX_def]; dsimp only
  rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
    smul_smul, ← Complex.ofReal_pow,
    show ((β / α * a : ℝ) : ℂ) = ((β ^ 2 : ℝ) : ℂ) * ((a / (α * β) : ℝ) : ℂ) by
      exact_mod_cast (by field_simp [hα, hβ] : β / α * a = β ^ 2 * (a / (α * β)))]

/-- Identification of `interpTSRP` with `tsrMomentum α β (rotP α β ε x p) (interpTSRX ...)`. -/
theorem interpTSRP_eq_tsrMomentum {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (a ε : ℝ) (μ : Fin 4) :
    interpTSRP α β x p P₁ P₂ a ε μ =
      tsrMomentum α β (rotP α β ε x p) (interpTSRX α β x p P₁ P₂ a ε) μ := by
  rw [interpTSRP_def, tsrMomentum_def, interpTSRX_def]; dsimp only
  simp only [smul_add, smul_smul]
  rw [show ((α / β : ℝ) : ℂ) * ((β / α * a : ℝ) : ℂ) = (a : ℂ) by
      exact_mod_cast (by field_simp [hα, hβ] : (α / β) * (β / α * a) = a),
    Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel

/-- Every member `(a, ε)` of the interpolating family satisfies `IsPolyTSRAlgebra` when
`α ≠ 0`, `β ≠ 0`, and `(P₁, P₂)` satisfies the Snyder Jacobi condition. -/
theorem interp_tsr_realization_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) (a ε : ℝ) :
    IsPolyTSRAlgebra α β (interpTSRX α β x p P₁ P₂ a ε) (interpTSRP α β x p P₁ P₂ a ε)
      (lorentzAlgGen x p) P₁ P₂ := by
  have hShift := snyderXShift_isPolyTSRAlgebra (rotX_rotP_isMinkowskiHeisenberg h hα hβ ε)
    α β hβ P₁ P₂ (Polynomial.C ((a / (α * β) : ℝ) : ℂ)) hJac
  dsimp only at hShift
  rw [funext (interpTSRP_eq_tsrMomentum hα hβ x p P₁ P₂ a ε),
    funext (interpTSRX_eq_snyderXShift hα hβ x p P₁ P₂ a ε), ← lorentzAlgGen_rotX_rotP h hα hβ ε]
  exact hShift

/-- At `(a, ε) = (0, 0)`, `interpTSRX` recovers the primary coordinate realization `snyderX`. -/
theorem interpTSRX_zero_zero (α β : ℝ) (x p : Fin 4 → A) (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    interpTSRX α β x p P₁ P₂ 0 0 μ =
      snyderX β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) μ := by
  intro u; rw [interpTSRX_def, snyderX_def]; dsimp only
  rw [show rotX α β 0 x p = x by ext ν; simp [rotX_def],
    show rotP α β 0 x p = p by ext ν; simp [rotP_def],
    mul_zero, Complex.ofReal_zero, zero_smul, add_zero, ← Complex.ofReal_pow]

/-- At `(a, ε) = (0, 0)`, `interpTSRP` recovers `tsrMomentum` of `snyderX`. -/
theorem interpTSRP_zero_zero (α β : ℝ) (x p : Fin 4 → A) (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    interpTSRP α β x p P₁ P₂ 0 0 μ =
      tsrMomentum α β p (snyderX β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)) μ := by
  intro u
  rw [interpTSRP_def, tsrMomentum_def, snyderX_def]; dsimp only
  rw [show rotX α β 0 x p = x by ext ν; simp [rotX_def],
    show rotP α β 0 x p = p by ext ν; simp [rotP_def],
    sub_zero, Complex.ofReal_one, one_smul, ← Complex.ofReal_pow]

/-- At `(a, ε) = (1, π / 2)` with `α ≠ 0` and `β ≠ 0`, `interpTSRP` recovers `dualTSRP`. -/
theorem interpTSRP_one_pi_div_two {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    let v : A := ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq x
    interpTSRP α β x p P₁ P₂ 1 (Real.pi / 2) μ =
      dualTSRP α x p (Polynomial.aeval v P₁) (Polynomial.aeval v P₂) μ := by
  intro v
  have hxBar : rotX α β (Real.pi / 2) x p = fun ν ↦ -(((β / α : ℝ) : ℂ) • p ν) := by
    ext ν; simp [rotX_def]
  have hpBar : rotP α β (Real.pi / 2) x p = fun ν ↦ ((α / β : ℝ) : ℂ) • x ν := by
    ext ν; simp [rotP_def]
  have huBar : ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (rotP α β (Real.pi / 2) x p) = v := by
    rw [hpBar, minkowskiAlgSq_smul, smul_smul]; congr 1
    exact_mod_cast (by field_simp [hβ] : β ^ 2 * (α / β) ^ 2 = α ^ 2)
  have hdot : minkowskiAlgDot (rotX α β (Real.pi / 2) x p) (rotP α β (Real.pi / 2) x p) =
      -minkowskiAlgDot p x := by
    rw [hxBar, hpBar, show (fun ν ↦ -(((β / α : ℝ) : ℂ) • p ν)) =
        fun ν ↦ (-((β / α : ℝ) : ℂ)) • p ν by ext ν; rw [neg_smul],
      minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right, smul_smul,
      show (-((β / α : ℝ) : ℂ)) * ((α / β : ℝ) : ℂ) = -1 by
        exact_mod_cast (by field_simp [hα, hβ] : -(β / α) * (α / β) = -1),
      neg_one_smul]
  rw [interpTSRP_def, dualTSRP_def]; dsimp only
  rw [huBar, hdot, hxBar, hpBar, sub_self, Complex.ofReal_zero, zero_smul, zero_sub, neg_mul,
    Algebra.smul_mul_assoc, neg_mul, Algebra.mul_smul_comm, neg_mul, Algebra.smul_mul_assoc,
    smul_neg, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, neg_add_rev,
    neg_neg, neg_neg, add_comm,
    show ((α / β : ℝ) : ℂ) * ((β / α : ℝ) : ℂ) = 1 by
      exact_mod_cast (by field_simp [hα, hβ] : (α / β) * (β / α) = 1),
    show ((α / β : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) = ((α ^ 2 : ℝ) : ℂ) by
      exact_mod_cast (by field_simp [hβ] : (α / β) * β ^ 2 * (α / β) = α ^ 2),
    one_smul]

/-- At `(a, ε) = (1, π / 2)` with `α ≠ 0` and `β ≠ 0`, `interpTSRX` recovers `dualTSRX`. -/
theorem interpTSRX_one_pi_div_two {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    let v : A := ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq x
    interpTSRX α β x p P₁ P₂ 1 (Real.pi / 2) μ =
      dualTSRX α β x (dualTSRP α x p (Polynomial.aeval v P₁) (Polynomial.aeval v P₂)) μ := by
  intro v
  have hp_rec := interpTSRP_one_pi_div_two hα hβ x p P₁ P₂ μ; dsimp only at hp_rec
  have hp_mom := interpTSRP_eq_tsrMomentum hα hβ x p P₁ P₂ 1 (Real.pi / 2) μ
  rw [tsrMomentum_def, rotP_def, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one,
    Complex.ofReal_zero, zero_smul, zero_add] at hp_mom
  rw [hp_mom] at hp_rec
  rw [dualTSRX_def, ← hp_rec, smul_sub, smul_smul, smul_smul,
    show ((β / α : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) = 1 by
      exact_mod_cast (by field_simp [hα, hβ] : (β / α) * (α / β) = 1),
    one_smul, one_smul]
  abel

/-- Dimensionless position-momentum interchange `(x, p) ↦ ((β/α) p, (α/β) x)` at
`(a, ε) = (1/2, π/4)` maps `α x̂` to `β p̂` for all `α ≠ 0` and `β ≠ 0`. -/
theorem interpTSRX_symm_dimensionless {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    let x' : Fin 4 → A := fun ν ↦ ((β / α : ℝ) : ℂ) • p ν
    let p' : Fin 4 → A := fun ν ↦ ((α / β : ℝ) : ℂ) • x ν
    (α : ℂ) • interpTSRX α β x' p' P₁ P₂ (1 / 2) (Real.pi / 4) μ =
      (β : ℂ) • interpTSRP α β x p P₁ P₂ (1 / 2) (Real.pi / 4) μ := by
  intro x' p'
  have hsc : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hxBar : rotX α β (Real.pi / 4) x' p' = -rotX α β (Real.pi / 4) x p := by
    ext ν; dsimp only [x', p']
    rw [Pi.neg_apply, rotX_def, rotX_def, hsc, smul_smul, smul_smul,
      show (Real.cos (Real.pi / 4) : ℂ) * ((β / α : ℝ) : ℂ) =
        ((β / α * Real.cos (Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
      show ((β / α * Real.cos (Real.pi / 4) : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) =
        (Real.cos (Real.pi / 4) : ℂ) by
          exact_mod_cast (by field_simp [hα, hβ] :
            (β / α * Real.cos (Real.pi / 4)) * (α / β) = Real.cos (Real.pi / 4))]
    abel
  have hpBar : rotP α β (Real.pi / 4) x' p' = rotP α β (Real.pi / 4) x p := by
    ext ν; dsimp only [x', p']
    rw [rotP_def, rotP_def, hsc, smul_smul, smul_smul,
      show (Real.cos (Real.pi / 4) : ℂ) * ((α / β : ℝ) : ℂ) =
        ((α / β * Real.cos (Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
      show ((α / β * Real.cos (Real.pi / 4) : ℝ) : ℂ) * ((β / α : ℝ) : ℂ) =
        (Real.cos (Real.pi / 4) : ℂ) by
          exact_mod_cast (by field_simp [hα, hβ] :
            (α / β * Real.cos (Real.pi / 4)) * (β / α) = Real.cos (Real.pi / 4)),
      add_comm]
  rw [interpTSRX_def, interpTSRP_def]; dsimp only
  rw [hxBar, hpBar, minkowskiAlgDot_neg_left, Pi.neg_apply, neg_mul, neg_mul, neg_mul]
  simp only [smul_neg, smul_add, smul_sub, smul_smul]
  rw [← mul_assoc (β : ℂ),
    show (α : ℂ) * ((β / α * (1 / 2) : ℝ) : ℂ) = (β : ℂ) * ((1 - 1 / 2 : ℝ) : ℂ) by
      exact_mod_cast (by field_simp [hα]; ring : α * (β / α * (1 / 2)) = β * (1 - 1 / 2)),
    show (β : ℂ) * ((α / β : ℝ) : ℂ) = (α : ℂ) by exact_mod_cast mul_div_cancel₀ α hβ]
  abel

/-- Dimensionless position-momentum interchange `(x, p) ↦ ((β/α) p, (α/β) x)` at
`(a, ε) = (1/2, π/4)` maps `β p̂` to `α x̂` for all `α ≠ 0` and `β ≠ 0`. -/
theorem interpTSRP_symm_dimensionless {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    let x' : Fin 4 → A := fun ν ↦ ((β / α : ℝ) : ℂ) • p ν
    let p' : Fin 4 → A := fun ν ↦ ((α / β : ℝ) : ℂ) • x ν
    (β : ℂ) • interpTSRP α β x' p' P₁ P₂ (1 / 2) (Real.pi / 4) μ =
      (α : ℂ) • interpTSRX α β x p P₁ P₂ (1 / 2) (Real.pi / 4) μ := by
  intro x' p'
  have h1 := interpTSRX_symm_dimensionless hα hβ x' p' P₁ P₂ μ; dsimp only at h1
  have hc1 : ((β / α : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by field_simp [hα, hβ] : (β / α) * (α / β) = 1)
  rw [show (fun ν ↦ ((β / α : ℝ) : ℂ) • p' ν) = x by
      ext ν; dsimp only [p']; rw [smul_smul, hc1, one_smul],
    show (fun ν ↦ ((α / β : ℝ) : ℂ) • x' ν) = p by
      ext ν; dsimp only [x']; rw [smul_smul, mul_comm, hc1, one_smul]] at h1
  exact h1.symm

/-- When `α = β ≠ 0`, literal `x ↔ p` exchange at `(a, ε) = (1/2, π/4)` satisfies
`interpTSRX β β p x = interpTSRP β β x p`. -/
theorem interpTSRX_symm_equal_params {β : ℝ} (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    interpTSRX β β p x P₁ P₂ (1 / 2) (Real.pi / 4) μ =
      interpTSRP β β x p P₁ P₂ (1 / 2) (Real.pi / 4) μ := by
  have h1 := interpTSRX_symm_dimensionless hβ hβ x p P₁ P₂ μ; dsimp only at h1
  simp only [show ((β / β : ℝ) : ℂ) = 1 by exact_mod_cast div_self hβ, one_smul] at h1
  have h2 := congrArg ((β : ℂ)⁻¹ • ·) h1
  rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hβ),
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hβ)] at h2

/-- When `α = β ≠ 0`, literal `x ↔ p` exchange at `(a, ε) = (1/2, π/4)` satisfies
`interpTSRP β β p x = interpTSRX β β x p`. -/
theorem interpTSRP_symm_equal_params {β : ℝ} (hβ : β ≠ 0) (x p : Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) (μ : Fin 4) :
    interpTSRP β β p x P₁ P₂ (1 / 2) (Real.pi / 4) μ =
      interpTSRX β β x p P₁ P₂ (1 / 2) (Real.pi / 4) μ :=
  (interpTSRX_symm_equal_params hβ p x P₁ P₂ μ).symm

/-- Concrete counterexample in `A = ℂ` (`α = 2, β = 1, P₁ = 1, P₂ = 0`) showing that literal
`x ↔ p` exchange fails at `(a, ε) = (1/2, π/4)` when `α ≠ β`. -/
theorem interpTSR_symm_counterexample_complex :
    let x : Fin 4 → ℂ := ![(1 : ℂ), 0, 0, 0]; let p : Fin 4 → ℂ := ![0, 0, 0, 0]
    interpTSRP 2 1 x p 1 0 (1 / 2) (Real.pi / 4) 0 ≠
      interpTSRX 2 1 p x 1 0 (1 / 2) (Real.pi / 4) 0 := by
  intro x p hEq; rw [interpTSRP_def, interpTSRX_def] at hEq; dsimp only at hEq
  simp only [map_one, map_zero, mul_one, mul_zero, add_zero, rotX_def, rotP_def,
    x, p, Matrix.cons_val_zero, smul_eq_mul, Real.cos_pi_div_four, Real.sin_pi_div_four] at hEq
  push_cast at hEq
  have hsqrt : (Real.sqrt 2 : ℂ) = 0 := by linear_combination -(8 / 3 : ℂ) * hEq
  exact Real.sqrt_ne_zero'.mpr (by norm_num) (Complex.ofReal_eq_zero.mp hsqrt)

/-- On any Minkowski Heisenberg algebra in a nontrivial `ℂ`-algebra `A`, literal `x ↔ p`
symmetry at `(a, ε) = (1/2, π/4)` fails for every Snyder-compatible pair `(P₁, P₂)` whenever
`α ≠ 0`, `β ≠ 0`, and `α² ≠ β²`. -/
theorem interpTSR_symm_false_of_sq_ne [Nontrivial A] {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hsq : α ^ 2 ≠ β ^ 2)
    (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    ¬ (interpTSRP α β x p P₁ P₂ (1 / 2) (Real.pi / 4) =
          interpTSRX α β p x P₁ P₂ (1 / 2) (Real.pi / 4) ∧
        interpTSRX α β x p P₁ P₂ (1 / 2) (Real.pi / 4) =
          interpTSRP α β p x P₁ P₂ (1 / 2) (Real.pi / 4)) := by
  rintro ⟨hPX, hXP⟩
  set X := interpTSRX α β x p P₁ P₂ (1 / 2) (Real.pi / 4)
  set P := interpTSRP α β x p P₁ P₂ (1 / 2) (Real.pi / 4)
  have hlin : ∀ u v : Fin 4 → A, ∀ μ : Fin 4,
      (α : ℂ) • interpTSRX α β u v P₁ P₂ (1 / 2) (Real.pi / 4) μ +
        (β : ℂ) • interpTSRP α β u v P₁ P₂ (1 / 2) (Real.pi / 4) μ =
        (β : ℂ) • rotP α β (Real.pi / 4) u v μ := fun u v μ ↦ by
    rw [interpTSRP_eq_tsrMomentum hα hβ u v P₁ P₂ (1 / 2) (Real.pi / 4) μ,
      ← tsrLinearCombo_def, tsrLinearCombo_tsrMomentum α β hβ]
  have hX_prop : ∀ μ : Fin 4, (((α ^ 2 - β ^ 2 : ℝ) : ℂ)) • X μ =
      (((α ^ 2 - β ^ 2) * Real.sin (Real.pi / 4) : ℝ) : ℂ) • x μ := fun μ ↦ by
    have eq1 := hlin x p μ; have eq2 := hlin p x μ; rw [← hPX, ← hXP] at eq2
    have hsub : (α : ℂ) • ((α : ℂ) • X μ + (β : ℂ) • P μ) -
        (β : ℂ) • ((α : ℂ) • P μ + (β : ℂ) • X μ) =
        (α : ℂ) • ((β : ℂ) • rotP α β (Real.pi / 4) x p μ) -
          (β : ℂ) • ((β : ℂ) • rotP α β (Real.pi / 4) p x μ) := by
      dsimp only [X, P]; rw [eq1, eq2]
    have hLHS : (α : ℂ) • ((α : ℂ) • X μ + (β : ℂ) • P μ) -
        (β : ℂ) • ((α : ℂ) • P μ + (β : ℂ) • X μ) = (((α ^ 2 - β ^ 2 : ℝ) : ℂ)) • X μ := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, sq, sq, sub_smul]
      simp only [smul_add, smul_smul]; rw [mul_comm (β : ℂ) (α : ℂ)]; abel
    have hRHS : (α : ℂ) • ((β : ℂ) • rotP α β (Real.pi / 4) x p μ) -
        (β : ℂ) • ((β : ℂ) • rotP α β (Real.pi / 4) p x μ) =
        (((α ^ 2 - β ^ 2) * Real.sin (Real.pi / 4) : ℝ) : ℂ) • x μ := by
      rw [rotP_def, rotP_def, Real.cos_pi_div_four, ← Real.sin_pi_div_four]
      simp only [smul_add, smul_smul]
      rw [show (α : ℂ) * ((β : ℂ) * ((α / β * Real.sin (Real.pi / 4) : ℝ) : ℂ)) =
          ((α ^ 2 * Real.sin (Real.pi / 4) : ℝ) : ℂ) by
            exact_mod_cast (by field_simp [hβ] :
              α * (β * (α / β * Real.sin (Real.pi / 4))) = α ^ 2 * Real.sin (Real.pi / 4)),
        show (β : ℂ) * ((β : ℂ) * ((α / β * Real.sin (Real.pi / 4) : ℝ) : ℂ)) =
          (α : ℂ) * ((β : ℂ) * (Real.sin (Real.pi / 4) : ℂ)) by
            exact_mod_cast (by field_simp [hβ] :
              β * (β * (α / β * Real.sin (Real.pi / 4))) = α * (β * Real.sin (Real.pi / 4))),
        show (β : ℂ) * ((β : ℂ) * (Real.sin (Real.pi / 4) : ℂ)) =
          ((β ^ 2 * Real.sin (Real.pi / 4) : ℝ) : ℂ) by
            exact_mod_cast (by ring : β * (β * Real.sin (Real.pi / 4)) =
              β ^ 2 * Real.sin (Real.pi / 4)),
        ← show ((α ^ 2 * Real.sin (Real.pi / 4) : ℝ) : ℂ) • x μ -
          ((β ^ 2 * Real.sin (Real.pi / 4) : ℝ) : ℂ) • x μ =
          (((α ^ 2 - β ^ 2) * Real.sin (Real.pi / 4) : ℝ) : ℂ) • x μ by
            rw [← sub_smul]; congr 1
            exact_mod_cast (by ring : α ^ 2 * Real.sin (Real.pi / 4) -
              β ^ 2 * Real.sin (Real.pi / 4) = (α ^ 2 - β ^ 2) * Real.sin (Real.pi / 4))]; abel
    rwa [hLHS, hRHS] at hsub
  have hdiff_ne : (((α ^ 2 - β ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hsq)
  have hX_eq : ∀ μ : Fin 4, X μ = (Real.sin (Real.pi / 4) : ℂ) • x μ := fun μ ↦ by
    have h1 := congrArg ((((α ^ 2 - β ^ 2 : ℝ) : ℂ))⁻¹ • ·) (hX_prop μ)
    rw [inv_smul_smul₀ hdiff_ne, smul_smul] at h1; rw [h1]; congr 1
    exact_mod_cast inv_mul_cancel_left₀ (sub_ne_zero.mpr hsq) (Real.sin (Real.pi / 4))
  have hPoly := interp_tsr_realization_isPolyTSRAlgebra h hα hβ P₁ P₂ hJac (1 / 2) (Real.pi / 4)
  rw [isPolyTSRAlgebra_def, isGeneralizedTSRRelations_def] at hPoly
  have hXX : ⁅X 0, X 1⁆ = (Complex.I * ((β ^ 2 : ℝ) : ℂ)) • lorentzAlgGen x p 0 1 := hPoly.1 0 1
  rw [hX_eq 0, hX_eq 1, smul_lie', lie_smul', h.comm_x 0 1, smul_zero, smul_zero] at hXX
  have hIβ_ne : Complex.I * ((β ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hβ))
  have hM01 : lorentzAlgGen x p 0 1 = 0 := by
    have h2 := congrArg ((Complex.I * ((β ^ 2 : ℝ) : ℂ))⁻¹ • ·) hXX.symm
    rwa [smul_zero, inv_smul_smul₀ hIβ_ne] at h2
  have hMx := h.isLorentzVector_x 0 1 0
  rw [hM01, Ring.lie_def, zero_mul, mul_zero, sub_self, minkowskiMetric_self, minkowskiSign_zero,
    minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 0), Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero, zero_smul, sub_zero, neg_one_smul, smul_neg] at hMx
  have hx1 : x 1 = 0 := by
    have h2 := congrArg (Complex.I • ·) hMx.symm
    rwa [smul_zero, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h2
  have hxp11 := h.lie_x_p 1 1
  rw [hx1, Ring.lie_def, zero_mul, mul_zero, sub_self, minkowskiMetric_self, minkowskiSign_one,
    Complex.ofReal_one, mul_one] at hxp11
  have hone : (1 : A) = 0 := by
    have h2 := congrArg ((-Complex.I) • ·) hxp11.symm
    rwa [smul_zero, smul_smul, show -Complex.I * Complex.I = 1 by simp [Complex.I_mul_I],
      one_smul] at h2
  exact one_ne_zero hone

end AlgebraCore

/-- Polynomials over `ℝ` embedded into `ℂ[X]` are fixed by coefficientwise complex conjugation. -/
theorem map_starRingEnd_map_ofId (P : Polynomial ℝ) :
    Polynomial.map (starRingEnd ℂ) (P.map (Algebra.ofId ℝ ℂ)) = P.map (Algebra.ofId ℝ ℂ) := by
  rw [Polynomial.map_map]; congr 1; ext r; exact Complex.conj_ofReal r

/-- Shift polynomial `Q_H` generated by Hermitian symmetrization `(1/2)(x̂_μ + x̂_μ†)` of
`snyderXShift β x p P₁(u) P₂(u) Q(u)`. -/
def hermitianShiftPoly (P₁ P₂ Q : Polynomial ℂ) : Polynomial ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (Q + Polynomial.map (starRingEnd ℂ) Q) -
    (Complex.I / 2) • (2 * P₁.derivative + 5 * P₂ + 2 * Polynomial.X * P₂.derivative)

/-- Definitional unfolding of `hermitianShiftPoly`. -/
theorem hermitianShiftPoly_def (P₁ P₂ Q : Polynomial ℂ) :
    hermitianShiftPoly P₁ P₂ Q = ((1 / 2 : ℝ) : ℂ) • (Q + Polynomial.map (starRingEnd ℂ) Q) -
      (Complex.I / 2) • (2 * P₁.derivative + 5 * P₂ + 2 * Polynomial.X * P₂.derivative) := by rfl

section StarRingOnly

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Orbital Lorentz generators `M_{μν} = x_μ p_ν - x_ν p_μ` are self-adjoint whenever `x_μ` and
`p_μ` are self-adjoint in a Minkowski Heisenberg algebra. -/
theorem isSelfAdjoint_lorentzAlgGen {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (hp : ∀ μ, IsSelfAdjoint (p μ)) (μ ν : Fin 4) :
    IsSelfAdjoint (lorentzAlgGen x p μ ν) := by
  rw [IsSelfAdjoint, lorentzAlgGen_def, star_sub, star_mul, star_mul, (hx μ).star_eq,
    (hx ν).star_eq, (hp μ).star_eq, (hp ν).star_eq, mul_eq_sub_lie (h.lie_x_p μ ν),
    mul_eq_sub_lie (h.lie_x_p ν μ), minkowskiMetric_symm ν μ]; abel

/-- Hermitian part `(1/2)(a + a†)` of an element `a` in a `ℂ`-star-algebra. -/
def hermitianPart (a : A) : A := ((1 / 2 : ℝ) : ℂ) • (a + star a)

/-- Definitional unfolding of `hermitianPart`. -/
theorem hermitianPart_def (a : A) : hermitianPart a = ((1 / 2 : ℝ) : ℂ) • (a + star a) := by rfl

private lemma hermitianPart_sub (a b : A) :
    hermitianPart (a - b) = hermitianPart a - hermitianPart b := by
  rw [hermitianPart_def, hermitianPart_def, hermitianPart_def, star_sub, ← smul_sub]
  congr 1; abel

private lemma hermitianPart_neg (a : A) : hermitianPart (-a) = -hermitianPart a := by
  rw [hermitianPart_def, hermitianPart_def, star_neg, ← neg_add, smul_neg]

private lemma hermitianPart_of_isSelfAdjoint {a : A} (ha : IsSelfAdjoint a) :
    hermitianPart a = a := by
  rw [hermitianPart_def, ha.star_eq, ← two_smul ℂ a, smul_smul,
    show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]

end StarRingOnly

section StarModuleFull

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- The Hermitian part `(1/2)(a + a†)` is always self-adjoint. -/
theorem isSelfAdjoint_hermitianPart (a : A) : IsSelfAdjoint (hermitianPart a) := by
  rw [IsSelfAdjoint, hermitianPart_def, star_smul, star_ofReal_complex, star_add, star_star,
    add_comm]

private lemma hermitianPart_real_smul (r : ℝ) (a : A) :
    hermitianPart ((r : ℂ) • a) = (r : ℂ) • hermitianPart a := by
  rw [hermitianPart_def, hermitianPart_def, star_smul, star_ofReal_complex, ← smul_add, smul_comm]

/-- Adjoint of polynomial evaluation at a self-adjoint operator `u`:
`star (P(u)) = (map conj P)(u)`. -/
theorem star_aeval_of_isSelfAdjoint {u : A} (hu : IsSelfAdjoint u) (P : Polynomial ℂ) :
    star (Polynomial.aeval u P) = Polynomial.aeval u (Polynomial.map (starRingEnd ℂ) P) := by
  induction P using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, star_smul, star_one,
      Polynomial.map_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.star_def]
  | add P Q hp hq => rw [map_add, star_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, star_mul, hu.star_eq, ih,
      mul_comm (Polynomial.C c * Polynomial.X ^ n) Polynomial.X]
    simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X]

/-- If `u` is self-adjoint and `P` has real coefficients (`map conj P = P`), then `P(u)` is
self-adjoint. -/
theorem isSelfAdjoint_aeval_of_map_star {u : A} (hu : IsSelfAdjoint u) {P : Polynomial ℂ}
    (hP : Polynomial.map (starRingEnd ℂ) P = P) : IsSelfAdjoint (Polynomial.aeval u P) := by
  rw [IsSelfAdjoint, star_aeval_of_isSelfAdjoint hu P, hP]

private lemma isSelfAdjoint_minkowskiAlgSq {v : Fin 4 → A} (hv : ∀ μ, IsSelfAdjoint (v μ)) :
    IsSelfAdjoint (minkowskiAlgSq v) := by
  rw [IsSelfAdjoint, minkowskiAlgSq_def, minkowskiAlgDot_def, star_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [star_smul, star_ofReal_complex, star_mul, (hv μ).star_eq]

/-- Hermitian symmetrization commutes with `tsrMomentum` whenever `p_μ` is self-adjoint. -/
theorem hermitianPart_tsrMomentum (α β : ℝ) {p : Fin 4 → A} (hp : ∀ μ, IsSelfAdjoint (p μ))
    (xHat : Fin 4 → A) (μ : Fin 4) :
    hermitianPart (tsrMomentum α β p xHat μ) =
      tsrMomentum α β p (fun ν ↦ hermitianPart (xHat ν)) μ := by
  rw [tsrMomentum_def, tsrMomentum_def, hermitianPart_sub,
    hermitianPart_of_isSelfAdjoint (hp μ), hermitianPart_real_smul]

/-- Hermitian symmetrization of `snyderXShift β x p P₁(u) P₂(u) Q(u)` produces a shifted Snyder
realization with explicit shift polynomial `hermitianShiftPoly P₁ P₂ Q`. -/
theorem hermitianPart_snyderXShift {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (hp : ∀ μ, IsSelfAdjoint (p μ))
    (β : ℝ) (P₁ P₂ Q : Polynomial ℂ) (hP₁ : Polynomial.map (starRingEnd ℂ) P₁ = P₁)
    (hP₂ : Polynomial.map (starRingEnd ℂ) P₂ = P₂) (μ : Fin 4) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    hermitianPart (snyderXShift β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
        (Polynomial.aeval u Q) μ) =
      snyderXShift β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
        (Polynomial.aeval u (hermitianShiftPoly P₁ P₂ Q)) μ := by
  intro u
  have hu : IsSelfAdjoint u := by
    rw [IsSelfAdjoint, star_smul, star_ofReal_complex, (isSelfAdjoint_minkowskiAlgSq hp).star_eq]
  have hu_cast : (β ^ 2 : ℂ) • minkowskiAlgSq p = u := by rw [← Complex.ofReal_pow]
  set φ₁ := Polynomial.aeval u P₁; set φ₂ := Polynomial.aeval u P₂; set D := minkowskiAlgDot x p
  set ψ := Polynomial.aeval u Q; set ψS := Polynomial.aeval u (Polynomial.map (starRingEnd ℂ) Q)
  have hφ₁_sa : star φ₁ = φ₁ := (isSelfAdjoint_aeval_of_map_star hu hP₁).star_eq
  have hφ₂_sa : star φ₂ = φ₂ := (isSelfAdjoint_aeval_of_map_star hu hP₂).star_eq
  have hD_star : star D = D - (4 * Complex.I) • (1 : A) := by
    have hs : star D = minkowskiAlgDot p x := by
      dsimp only [D]; rw [minkowskiAlgDot_def, minkowskiAlgDot_def, star_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [star_smul, star_ofReal_complex, star_mul, (hx ν).star_eq, (hp ν).star_eq]
    rw [hs, h.minkowskiAlgDot_p_x]
  have hs1 : star (x μ * φ₁) =
      x μ * φ₁ - (2 * Complex.I * (β ^ 2 : ℂ)) • (p μ * Polynomial.aeval u P₁.derivative) := by
    have hc := comm_x_aeval_pSq h β P₁ μ; dsimp only at hc; rw [hu_cast] at hc
    rw [star_mul, hφ₁_sa, (hx μ).star_eq, mul_eq_sub_lie hc]
  have hs2 : star (D * p μ * φ₂) = D * p μ * φ₂ - (5 * Complex.I) • (p μ * φ₂) -
      (2 * Complex.I) • (p μ * (u * Polynomial.aeval u P₂.derivative)) := by
    have hp_φ₂ : φ₂ * p μ = p μ * φ₂ := (mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) P₂).symm
    have hφ₂_D : φ₂ * D = D * φ₂ - (2 * Complex.I) • (u * Polynomial.aeval u P₂.derivative) := by
      have hc := comm_xDotP_aeval_pSq h β P₂; dsimp only at hc; rw [hu_cast] at hc
      exact mul_eq_sub_lie hc
    rw [star_mul, star_mul, hφ₂_sa, (hp μ).star_eq, hD_star]
    calc φ₂ * (p μ * (D - (4 * Complex.I) • (1 : A)))
        = p μ * (φ₂ * D) - (4 * Complex.I) • (p μ * φ₂) := by
          simp only [mul_sub, Algebra.mul_smul_comm, mul_one, ← mul_assoc, hp_φ₂]
      _ = (p μ * D) * φ₂ - (2 * Complex.I) • (p μ * (u * Polynomial.aeval u P₂.derivative)) -
            (4 * Complex.I) • (p μ * φ₂) := by
          rw [hφ₂_D, mul_sub, Algebra.mul_smul_comm, mul_assoc]
      _ = D * p μ * φ₂ - (5 * Complex.I) • (p μ * φ₂) -
            (2 * Complex.I) • (p μ * (u * Polynomial.aeval u P₂.derivative)) := by
          rw [mul_eq_sub_lie (h.lie_minkowskiAlgDot_x_p_p μ), sub_mul, Algebra.smul_mul_assoc,
            show (5 * Complex.I : ℂ) • (p μ * φ₂) =
              Complex.I • (p μ * φ₂) + (4 * Complex.I) • (p μ * φ₂) by
                rw [← add_smul]; congr 1; ring]; abel
  have hs3 : star (p μ * ψ) = p μ * ψS := by
    rw [star_mul, star_aeval_of_isSelfAdjoint hu Q, (hp μ).star_eq,
      (mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) (Polynomial.map (starRingEnd ℂ) Q)).symm]
  have hQ_eval : Polynomial.aeval u (hermitianShiftPoly P₁ P₂ Q) =
      ((1 / 2 : ℝ) : ℂ) • (ψ + ψS) - Complex.I • Polynomial.aeval u P₁.derivative -
        (5 * Complex.I / 2) • φ₂ - Complex.I • (u * Polynomial.aeval u P₂.derivative) := by
    have hn : ∀ (n : ℕ) (b : Polynomial ℂ), (n : Polynomial ℂ) * b = (n : ℂ) • b := fun n b ↦ by
      rw [Algebra.smul_def, map_natCast]
    have hQ_poly : hermitianShiftPoly P₁ P₂ Q =
        ((1 / 2 : ℝ) : ℂ) • (Q + Polynomial.map (starRingEnd ℂ) Q) -
          Complex.I • P₁.derivative - (5 * Complex.I / 2) • P₂ -
          Complex.I • (Polynomial.X * P₂.derivative) := by
      rw [hermitianShiftPoly_def, mul_assoc 2 Polynomial.X,
        show (2 : Polynomial ℂ) = ((2 : ℕ) : Polynomial ℂ) by rfl,
        show (5 : Polynomial ℂ) = ((5 : ℕ) : Polynomial ℂ) by rfl, hn 2, hn 5, hn 2]
      simp only [Nat.cast_ofNat, smul_add, smul_smul, show Complex.I / 2 * 2 = Complex.I by ring,
        show Complex.I / 2 * 5 = 5 * Complex.I / 2 by ring]; abel
    rw [hQ_poly]; simp only [map_sub, map_smul, map_add, map_mul, Polynomial.aeval_X, ψ, ψS, φ₂]
  rw [hermitianPart_def, snyderXShift_def, snyderX_def, snyderXShift_def, snyderX_def,
    ← show D = minkowskiAlgDot x p from rfl, star_add, star_add, star_smul, star_smul,
    show star (β ^ 2 : ℂ) = (β ^ 2 : ℂ) by rw [← Complex.ofReal_pow, star_ofReal_complex],
    hs1, hs2, hs3, hQ_eval]
  simp only [mul_sub, mul_add, Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
  rw [show ((1 / 2 : ℝ) : ℂ) * (2 * Complex.I * (β ^ 2 : ℂ)) = (β ^ 2 : ℂ) * Complex.I by
      push_cast; ring,
    show ((1 / 2 : ℝ) : ℂ) * ((β ^ 2 : ℂ) * (5 * Complex.I)) =
      (β ^ 2 : ℂ) * (5 * Complex.I / 2) by push_cast; ring,
    show ((1 / 2 : ℝ) : ℂ) * ((β ^ 2 : ℂ) * (2 * Complex.I)) = (β ^ 2 : ℂ) * Complex.I by
      push_cast; ring, mul_comm ((1 / 2 : ℝ) : ℂ) (β ^ 2 : ℂ)]
  conv_rhs =>
    rw [show x μ * φ₁ = ((1 / 2 : ℝ) : ℂ) • (x μ * φ₁) + ((1 / 2 : ℝ) : ℂ) • (x μ * φ₁) by
        rw [← add_smul, show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num,
          one_smul],
      show (β ^ 2 : ℂ) • (D * p μ * φ₂) =
          ((β ^ 2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) • (D * p μ * φ₂) +
            ((β ^ 2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) • (D * p μ * φ₂) by
        rw [← add_smul, show (β ^ 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) +
          (β ^ 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = (β ^ 2 : ℂ) by push_cast; ring]]
  abel

/-- Hermitian symmetrization of any shifted polynomial TSR realization (with real-coefficient
polynomials `P₁, P₂`) yields self-adjoint operators satisfying `IsPolyTSRAlgebra`. -/
theorem hermitian_snyderXShift_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (hp : ∀ μ, IsSelfAdjoint (p μ))
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ Q : Polynomial ℂ)
    (hP₁ : Polynomial.map (starRingEnd ℂ) P₁ = P₁) (hP₂ : Polynomial.map (starRingEnd ℂ) P₂ = P₂)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xS := snyderXShift β x p
      (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) (Polynomial.aeval u Q)
    let xSH := fun μ ↦ hermitianPart (xS μ)
    let pSH := fun μ ↦ hermitianPart (tsrMomentum α β p xS μ)
    (∀ μ, IsSelfAdjoint (xSH μ)) ∧ (∀ μ, IsSelfAdjoint (pSH μ)) ∧
      (∀ μ ν, IsSelfAdjoint (lorentzAlgGen x p μ ν)) ∧
      IsPolyTSRAlgebra α β xSH pSH (lorentzAlgGen x p) P₁ P₂ := by
  intro u xS xSH pSH
  refine ⟨fun μ ↦ isSelfAdjoint_hermitianPart _, fun μ ↦ isSelfAdjoint_hermitianPart _,
    isSelfAdjoint_lorentzAlgGen h hx hp, ?_⟩
  rw [show pSH = tsrMomentum α β p xSH from funext (hermitianPart_tsrMomentum α β hp xS),
    show xSH = snyderXShift β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
      (Polynomial.aeval u (hermitianShiftPoly P₁ P₂ Q)) from
      funext (hermitianPart_snyderXShift h hx hp β P₁ P₂ Q hP₁ hP₂)]
  exact snyderXShift_isPolyTSRAlgebra h α β hβ P₁ P₂ (hermitianShiftPoly P₁ P₂ Q) hJac

/-- Hermitian symmetrization of the two-parameter interpolating TSR family yields self-adjoint
operators satisfying `IsPolyTSRAlgebra`. -/
theorem hermitian_interp_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (hp : ∀ μ, IsSelfAdjoint (p μ))
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hP₁ : Polynomial.map (starRingEnd ℂ) P₁ = P₁) (hP₂ : Polynomial.map (starRingEnd ℂ) P₂ = P₂)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) (a ε : ℝ) :
    let xIH := fun μ ↦ hermitianPart (interpTSRX α β x p P₁ P₂ a ε μ)
    let pIH := fun μ ↦ hermitianPart (interpTSRP α β x p P₁ P₂ a ε μ)
    (∀ μ, IsSelfAdjoint (xIH μ)) ∧ (∀ μ, IsSelfAdjoint (pIH μ)) ∧
      (∀ μ ν, IsSelfAdjoint (lorentzAlgGen x p μ ν)) ∧
      IsPolyTSRAlgebra α β xIH pIH (lorentzAlgGen x p) P₁ P₂ := by
  intro xIH pIH
  have hxBar : ∀ μ, IsSelfAdjoint (rotX α β ε x p μ) := fun μ ↦ by
    rw [IsSelfAdjoint, rotX_def, star_sub, star_smul, star_smul, star_ofReal_complex,
      star_ofReal_complex, (hx μ).star_eq, (hp μ).star_eq]
  have hpBar : ∀ μ, IsSelfAdjoint (rotP α β ε x p μ) := fun μ ↦ by
    rw [IsSelfAdjoint, rotP_def, star_add, star_smul, star_smul, star_ofReal_complex,
      star_ofReal_complex, (hp μ).star_eq, (hx μ).star_eq]
  have hMain := hermitian_snyderXShift_isPolyTSRAlgebra
    (rotX_rotP_isMinkowskiHeisenberg h hα hβ ε) hxBar hpBar α β hβ P₁ P₂
    (Polynomial.C ((a / (α * β) : ℝ) : ℂ)) hP₁ hP₂ hJac
  dsimp only at hMain
  have hx_eq := funext fun μ ↦
    congrArg hermitianPart (interpTSRX_eq_snyderXShift hα hβ x p P₁ P₂ a ε μ)
  have hp_eq := funext fun μ ↦ congrArg hermitianPart
    ((interpTSRP_eq_tsrMomentum hα hβ x p P₁ P₂ a ε μ).trans
      (by rw [funext (interpTSRX_eq_snyderXShift hα hβ x p P₁ P₂ a ε)]))
  rw [lorentzAlgGen_rotX_rotP h hα hβ ε] at hMain
  rwa [show xIH = _ from hx_eq, show pIH = _ from hp_eq]

/-- Hermitian symmetrization of the primary polynomial TSR realization yields self-adjoint
operators satisfying `IsPolyTSRAlgebra` for `β ≠ 0`. -/
theorem hermitian_primary_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (hp : ∀ μ, IsSelfAdjoint (p μ))
    (α β : ℝ) (hβ : β ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hP₁ : Polynomial.map (starRingEnd ℂ) P₁ = P₁) (hP₂ : Polynomial.map (starRingEnd ℂ) P₂ = P₂)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let u : A := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xP := snyderX β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
    let xPH := fun μ ↦ hermitianPart (xP μ)
    let pPH := fun μ ↦ hermitianPart (tsrMomentum α β p xP μ)
    (∀ μ, IsSelfAdjoint (xPH μ)) ∧ (∀ μ, IsSelfAdjoint (pPH μ)) ∧
      (∀ μ ν, IsSelfAdjoint (lorentzAlgGen x p μ ν)) ∧
      IsPolyTSRAlgebra α β xPH pPH (lorentzAlgGen x p) P₁ P₂ := by
  intro u xP xPH pPH
  have h0 := hermitian_snyderXShift_isPolyTSRAlgebra h hx hp α β hβ P₁ P₂ 0 hP₁ hP₂ hJac
  dsimp only at h0; rwa [map_zero, funext (snyderXShift_zero β x p _ _)] at h0

/-- Hermitian symmetrization of the dual polynomial TSR realization yields self-adjoint
operators satisfying `IsPolyTSRAlgebra` for `α ≠ 0`. -/
theorem hermitian_dual_isPolyTSRAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (hp : ∀ μ, IsSelfAdjoint (p μ))
    (α β : ℝ) (hα : α ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hP₁ : Polynomial.map (starRingEnd ℂ) P₁ = P₁) (hP₂ : Polynomial.map (starRingEnd ℂ) P₂ = P₂)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let v : A := ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq x
    let pD := dualTSRP α x p (Polynomial.aeval v P₁) (Polynomial.aeval v P₂)
    let xDH := fun μ ↦ hermitianPart (dualTSRX α β x pD μ)
    let pDH := fun μ ↦ hermitianPart (pD μ)
    (∀ μ, IsSelfAdjoint (xDH μ)) ∧ (∀ μ, IsSelfAdjoint (pDH μ)) ∧
      (∀ μ ν, IsSelfAdjoint (lorentzAlgGen x p μ ν)) ∧
      IsPolyTSRAlgebra α β xDH pDH (lorentzAlgGen x p) P₁ P₂ := by
  intro v pD xDH pDH
  refine ⟨fun μ ↦ isSelfAdjoint_hermitianPart _, fun μ ↦ isSelfAdjoint_hermitianPart _,
    isSelfAdjoint_lorentzAlgGen h hx hp, ?_⟩
  have hnx : ∀ μ, IsSelfAdjoint ((-x) μ) := fun μ ↦ by
    rw [IsSelfAdjoint, Pi.neg_apply, star_neg, (hx μ).star_eq]
  have hnegα : -α ≠ 0 := neg_ne_zero.mpr hα
  have hPrim := (hermitian_primary_isPolyTSRAlgebra h.swap_neg_right hp hnx β (-α) hnegα
    P₁ P₂ hP₁ hP₂ hJac).2.2.2
  have hv_eq : (((-α) ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (fun μ ↦ -x μ) = v := by
    change (((-α) ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (-x) = v; rw [minkowskiAlgSq_neg, neg_sq]
  rw [hv_eq, h.lorentzAlgGen_swap_neg_right] at hPrim
  set sX := snyderX (-α) p (-x) (Polynomial.aeval v P₁) (Polynomial.aeval v P₂)
  change IsPolyTSRAlgebra β (-α) (fun μ ↦ hermitianPart (sX μ))
      (fun μ ↦ hermitianPart (tsrMomentum β (-α) (-x) sX μ)) (lorentzAlgGen x p) P₁ P₂ at hPrim
  rw [show sX = pD from funext (snyderX_swap_neg_right_eq_dualTSRP α x p _ _)] at hPrim
  have hDual := hPrim.bornDual (lorentzAlgGen_antisymm x p) fun μ ν ↦ by
    rw [funext (hermitianPart_tsrMomentum β (-α) hnx pD),
      tsrLinearCombo_tsrMomentum β (-α) hnegα (-x) pDH μ,
      tsrLinearCombo_tsrMomentum β (-α) hnegα (-x) pDH ν,
      Pi.neg_apply, Pi.neg_apply, smul_lie', lie_smul', neg_lie', lie_neg', neg_neg,
      h.comm_x μ ν, smul_zero, smul_zero]
  have hxH_eq : -(fun μ ↦ hermitianPart (tsrMomentum β (-α) (-x) pD μ)) = xDH := by
    ext μ; rw [Pi.neg_apply, ← hermitianPart_neg, tsrMomentum_swap_neg_right_eq_neg_dualTSRX]
  rwa [neg_neg, hxH_eq] at hDual

end StarModuleFull

end Papers.arxiv_2407_10616

end
