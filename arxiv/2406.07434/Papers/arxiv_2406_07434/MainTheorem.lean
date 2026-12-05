module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry V. Talalaev, "RE-algebras,
   quasi-determinants and the full Toda system", arXiv:2406.07434 (v1),
   https://arxiv.org/abs/2406.07434. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic
public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.QuantumDeterminant
public import PaperLib.LinearAlgebra.NoncommMatrix.Quasideterminant
public import Papers.arxiv_2406_07434.Defs
public import Papers.arxiv_2406_07434.QuasidetIdentities
import PaperLib.Algebra.QuantumGroup.ReflectionEquation.PyatovPBW
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Theorem 2.5, the `n = 2` Case, Hypothesis 2.6 (`n ≤ 3`), and Joint Non-Vacuity

This module formalizes §2.3 (`main.tex`, lines 355–388) and the
intended-domain non-vacuity and non-degeneracy guarantees for Dmitry V. Talalaev, *"RE-algebras,
quasi-determinants and the full Toda system"*, `arXiv:2406.07434v1`:

1. **Theorem 2.5 (`main.tex:357–365`)**: Factorization `I₃ = Y I₁⁻¹ I₂⁻¹`
   (`quasiI3_eq_prodY_mul_inv`), mutual commutativity of `I₁, I₂, I₃` for any `3 × 3` reflection
   matrix with invertible `c⁺` and `I₂` (`quasiI_commute_of_isReflectionMatrix`), and its
   specializations `locI_commute` / `locIFamily` in `LocREAlgebra3 q` and
   `antiDiagQuasiDet_fin_three_commute` in `AntiDiagLocREAlgebra q 3`.
2. **The `n = 2` Theorem (`main.tex:125, 366`)**: Definitions `quasi2I1` and `quasi2I2`, product
   formula `I₂ I₁ = -det_q(L)`, mutual commutativity `[I₁, I₂] = 0`, and specializations to
   `LocREAlgebra2 q` and `AntiDiagLocREAlgebra q 2`.
3. **Hypothesis 2.6 (`main.tex:367–378`)**: Formalization of the general-`n` antidiagonal
   quasideterminant hypothesis `TalalaevAntidiagHypothesis`, unconditional proofs for
   `n = 1, 2, 3`, and the conditional transfer theorem `antidiag_quasidet_commute_of_hypothesis`.
4. **RTT-Dressed Quantum Torus Representation and Non-Vacuity**: Construction of
   `rttDressedRep3 q` over `QuantumTorus q` via `Matrix.isReflectionMatrix_conj_of_rtt` (exercising
   `Matrix.IsRTTMatrix`), proving `Nontrivial` for `LocREAlgebra3 q`, `AntiDiagLocREAlgebra q 3`,
   and `LocREAlgebra2 q`, plus non-vanishing, pairwise distinctness, and non-scalarity of
   `locI1 q`, `locI2 q`, `locI3 q`, and `locY q` for every nontrivial commutative ring `R₀` and
   every `q : R₀ˣ`.

All declarations in this module depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_07434

/-! ### 1. Theorem 2.5: Main Commutativity Theorem (`main.tex:357–365`) -/

section Theorem25

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem commute_ring_inverse_right {A : Type*} [Ring A] {y a : A}
    (hy : Commute y a) (ha : IsUnit a) : Commute y (Ring.inverse a) := by
  have ha₁ : a * Ring.inverse a = 1 := Ring.mul_inverse_cancel a ha
  have ha₂ : Ring.inverse a * a = 1 := Ring.inverse_mul_cancel a ha
  rw [commute_iff_eq]
  calc y * Ring.inverse a
      = (Ring.inverse a * a) * y * Ring.inverse a := by rw [ha₂, one_mul]
    _ = Ring.inverse a * (a * y) * Ring.inverse a := by simp only [mul_assoc]
    _ = Ring.inverse a * (y * a) * Ring.inverse a := by rw [← hy.eq]
    _ = Ring.inverse a * y * (a * Ring.inverse a) := by simp only [mul_assoc]
    _ = Ring.inverse a * y := by rw [ha₁, mul_one]

section RingLevel

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

/-- Key algebraic representation `I₃ = Y I₁⁻¹ I₂⁻¹` (`main.tex:363`) in the proof of
Theorem 2.5. -/
theorem quasiI3_eq_prodY_mul_inv (L : Matrix (Fin 3) (Fin 3) A)
    (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    quasiI3 L = prodY L * Ring.inverse (quasiI1 L) * Ring.inverse (quasiI2 L) := by
  have h1 : quasiI1 L * Ring.inverse (quasiI1 L) = 1 := by
    rw [quasiI1_eq]
    exact Ring.mul_inverse_cancel _ hcp
  have h2 : quasiI2 L * Ring.inverse (quasiI2 L) = 1 := Ring.mul_inverse_cancel _ hI2
  rw [prodY_def]
  calc quasiI3 L
      = quasiI3 L * (quasiI2 L * Ring.inverse (quasiI2 L)) := by rw [h2, mul_one]
    _ = quasiI3 L * (quasiI2 L * (quasiI1 L * Ring.inverse (quasiI1 L)) *
          Ring.inverse (quasiI2 L)) := by rw [h1, mul_one]
    _ = (quasiI3 L * quasiI2 L * quasiI1 L) * Ring.inverse (quasiI1 L) *
          Ring.inverse (quasiI2 L) := by simp only [mul_assoc]

/-- The product `Y = I₃ I₂ I₁` commutes with `I₁ = L 0 2` for any `3 × 3` reflection matrix `L`
with invertible `c⁺` and `I₂`. -/
theorem commute_prodY_quasiI1 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    Commute (prodY L) (quasiI1 L) := by
  rw [prodY_eq_neg_q_sq_smul_quantumDet q L hL hcp hI2,
    ReflectionEquation.quantumDet_fin_three q L hL, quasiI1_eq]
  have hc : Commute (ReflectionEquation.gpsElement3 q L) (L 0 2) := by
    rw [commute_iff_eq]
    exact (ReflectionEquation.gpsElement3_commute q L hL 0 2).symm
  exact (hc.smul_left _).neg_left

/-- The product `Y = I₃ I₂ I₁` commutes with `I₂` for any `3 × 3` reflection matrix `L` with
invertible `c⁺` and `I₂`. -/
theorem commute_prodY_quasiI2 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    Commute (prodY L) (quasiI2 L) := by
  rw [prodY_eq_neg_q_sq_smul_quantumDet q L hL hcp hI2,
    ReflectionEquation.quantumDet_fin_three q L hL]
  have hcomm : ∀ i j : Fin 3, Commute (-((q : R₀) ^ 2 • ReflectionEquation.gpsElement3 q L))
      (L i j) := fun i j ↦ by
    have hc : Commute (ReflectionEquation.gpsElement3 q L) (L i j) := by
      rw [commute_iff_eq]
      exact (ReflectionEquation.gpsElement3_commute q L hL i j).symm
    exact (hc.smul_left _).neg_left
  rw [quasiI2_eq L (Ring.mul_inverse_cancel _ hcp) (Ring.inverse_mul_cancel _ hcp)]
  exact (hcomm 1 1).sub_right
    (((hcomm 1 2).mul_right (commute_ring_inverse_right (hcomm 0 2) hcp)).mul_right (hcomm 0 1))

/-- **Theorem 2.5** (`main.tex:357–365`) for any `3 × 3` reflection matrix `L` over an
`R₀`-algebra `A` with invertible `c⁺ = L 0 2` and `I₂ = quasiI2 L`: the antidiagonal
quasideterminants `I₁, I₂, I₃` pairwise commute. -/
theorem quasiI_commute_of_isReflectionMatrix (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    Commute (quasiI1 L) (quasiI2 L) ∧
      Commute (quasiI1 L) (quasiI3 L) ∧ Commute (quasiI2 L) (quasiI3 L) := by
  have h12 : Commute (quasiI1 L) (quasiI2 L) := commute_quasiI1_quasiI2 q L hL hcp
  have h1 : IsUnit (quasiI1 L) := by rw [quasiI1_eq]; exact hcp
  have hY1 : Commute (quasiI1 L) (prodY L) := (commute_prodY_quasiI1 q L hL hcp hI2).symm
  have hY2 : Commute (quasiI2 L) (prodY L) := (commute_prodY_quasiI2 q L hL hcp hI2).symm
  have h1_1inv := commute_ring_inverse_right (Commute.refl _) h1
  have h1_2inv := commute_ring_inverse_right h12 hI2
  have h2_1inv := commute_ring_inverse_right h12.symm h1
  have h2_2inv := commute_ring_inverse_right (Commute.refl _) hI2
  have h13 : Commute (quasiI1 L) (quasiI3 L) := by
    rw [quasiI3_eq_prodY_mul_inv L hcp hI2]
    exact (hY1.mul_right h1_1inv).mul_right h1_2inv
  have h23 : Commute (quasiI2 L) (quasiI3 L) := by
    rw [quasiI3_eq_prodY_mul_inv L hcp hI2]
    exact (hY2.mul_right h2_1inv).mul_right h2_2inv
  exact ⟨h12, h13, h23⟩

/-- **Theorem 2.5** stated directly in terms of invertibility of `c⁺ = L 0 2` and the `2 × 2`
minor `L.minorSubmatrix 2 0`. -/
theorem quasiI_commute_of_isUnit_minor20 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2))
    (hminor : IsUnit (L.minorSubmatrix 2 0)) :
    Commute (quasiI1 L) (quasiI2 L) ∧
      Commute (quasiI1 L) (quasiI3 L) ∧ Commute (quasiI2 L) (quasiI3 L) :=
  quasiI_commute_of_isReflectionMatrix q L hL hcp
    (isUnit_quasiI2_of_isUnit_cp_minor20 L hcp hminor)

end RingLevel

section Localized3

variable {R₀ : Type*} [CommRing R₀]

/-- Explicit factorization `locI3 q = locY q * cp3Inv q * locI2Inv q` in `LocREAlgebra3 q`
(`main.tex:363`). -/
theorem locI3_eq_locY_mul_inv (q : R₀ˣ) :
    locI3 q = locY q * cp3Inv q * locI2Inv q := by
  rw [locY_eq, locI1_eq_locGen3]
  calc locI3 q
      = locI3 q * (locI2 q * locI2Inv q) := by rw [locI2_mul_locI2Inv, mul_one]
    _ = locI3 q * (locI2 q * (locGen3 q 0 2 * cp3Inv q) * locI2Inv q) := by
        rw [cp3_mul_cp3Inv, mul_one]
    _ = locI3 q * locI2 q * locGen3 q 0 2 * cp3Inv q * locI2Inv q := by
        simp only [mul_assoc]

/-- **Theorem 2.5** (`main.tex:357–365`) in `LocREAlgebra3 q`: `locI1 q`, `locI2 q`, and
`locI3 q` commute pairwise. -/
theorem locI_commute (q : R₀ˣ) :
    Commute (locI1 q) (locI2 q) ∧
      Commute (locI1 q) (locI3 q) ∧ Commute (locI2 q) (locI3 q) := by
  rw [locI1_def, locI2_def, locI3_def]
  exact quasiI_commute_of_isReflectionMatrix q (locMat3 q) (isReflectionMatrix_locMat3 q)
    (by simpa only [locMat3_apply] using isUnit_cp3 (R₀ := R₀) q)
    (by rw [← locI2_def]; exact isUnit_locI2 q)

/-- Indexed `3`-element family `i ↦ I_{i+1}` in `LocREAlgebra3 q`. -/
noncomputable def locIFamily (q : R₀ˣ) : Fin 3 → LocREAlgebra3 q
  | 0 => locI1 q
  | 1 => locI2 q
  | 2 => locI3 q

theorem locIFamily_def (q : R₀ˣ) (i : Fin 3) :
    locIFamily q i = match i with | 0 => locI1 q | 1 => locI2 q | 2 => locI3 q := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

@[simp, grind =] theorem locIFamily_zero (q : R₀ˣ) : locIFamily q 0 = locI1 q := by rfl
@[simp, grind =] theorem locIFamily_one (q : R₀ˣ) : locIFamily q 1 = locI2 q := by rfl
@[simp, grind =] theorem locIFamily_two (q : R₀ˣ) : locIFamily q 2 = locI3 q := by rfl

/-- Pairwise commutativity of the indexed family `locIFamily q` (`Theorem 2.5`,
`main.tex:357–365`). -/
theorem locIFamily_commute (q : R₀ˣ) (i j : Fin 3) :
    Commute (locIFamily q i) (locIFamily q j) := by
  rcases locI_commute (R₀ := R₀) q with ⟨h12, h13, h23⟩
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [locIFamily_zero, locIFamily_one, locIFamily_two]
  exacts [Commute.refl _, h12, h13, h12.symm, Commute.refl _, h23, h13.symm, h23.symm,
    Commute.refl _]

/-- Product identity `I₃ I₂ I₁ = locMap3 q (-q² • quantumDet q (genMat3 q))` for
`locIFamily q`. -/
theorem locIFamily_prod (q : R₀ˣ) :
    locIFamily q 2 * locIFamily q 1 * locIFamily q 0 =
      locMap3 q (-((q : R₀) ^ 2 • ReflectionEquation.quantumDet q (genMat3 q))) := by
  simp only [locIFamily_two, locIFamily_one, locIFamily_zero, ← locY_eq, locY_eq_locMap3_pyatovE3]
  rw [pyatovE3_eq_quantumDet q (genMat3 q) (isReflectionMatrix_genMat3 q)]

/-- **Theorem 2.5** (`main.tex:357–365`) in the minimal matrix localization
`AntiDiagLocREAlgebra q 3`: the three antidiagonal quasideterminants pairwise commute and their
product equals `antiDiagLocMap q 3 (-q² • quantumDet q (genMat3 q))`. -/
theorem antiDiagQuasiDet_fin_three_commute (q : R₀ˣ) :
    (∀ i j : Fin 3, Commute (antiDiagQuasiDet q 3 i) (antiDiagQuasiDet q 3 j)) ∧
      antiDiagQuasiDet q 3 0 * antiDiagQuasiDet q 3 1 * antiDiagQuasiDet q 3 2 =
        antiDiagLocMap q 3 (-((q : R₀) ^ 2 • ReflectionEquation.quantumDet q (genMat3 q))) := by
  have hcomm := quasiI_commute_of_isReflectionMatrix q (antiDiagLocMat (R₀ := R₀) q 3)
    (isReflectionMatrix_antiDiagLocMat q 3) (isUnit_antiDiagLocMat_fin_three_cp q)
    (isUnit_antiDiag_quasiI2 q)
  rcases hcomm with ⟨h12, h13, h23⟩
  have hpair : ∀ i j : Fin 3,
      Commute (antiDiagQuasiDet q 3 i) (antiDiagQuasiDet q 3 j) := by
    intro i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [antiDiagQuasiDet_fin_three_zero, antiDiagQuasiDet_fin_three_one,
        antiDiagQuasiDet_fin_three_two]
    exacts [Commute.refl _, h12, h13, h12.symm, Commute.refl _, h23, h13.symm, h23.symm,
      Commute.refl _]
  refine ⟨hpair, ?_⟩
  have horder : antiDiagQuasiDet q 3 0 * antiDiagQuasiDet q 3 1 * antiDiagQuasiDet q 3 2 =
      prodY (antiDiagLocMat (R₀ := R₀) q 3) := by
    rw [prodY_def, ← antiDiagQuasiDet_fin_three_zero, ← antiDiagQuasiDet_fin_three_one,
      ← antiDiagQuasiDet_fin_three_two]
    calc antiDiagQuasiDet q 3 0 * antiDiagQuasiDet q 3 1 * antiDiagQuasiDet q 3 2
        = (antiDiagQuasiDet q 3 1 * antiDiagQuasiDet q 3 0) * antiDiagQuasiDet q 3 2 := by
          rw [(hpair 0 1).eq]
      _ = antiDiagQuasiDet q 3 1 * (antiDiagQuasiDet q 3 2 * antiDiagQuasiDet q 3 0) := by
          rw [mul_assoc, (hpair 0 2).eq]
      _ = (antiDiagQuasiDet q 3 2 * antiDiagQuasiDet q 3 1) * antiDiagQuasiDet q 3 0 := by
          rw [← mul_assoc, (hpair 1 2).eq, mul_assoc]
  rw [horder, antiDiag_prodY_eq_antiDiagLocMap_pyatovE3,
    pyatovE3_eq_quantumDet q (genMat3 q) (isReflectionMatrix_genMat3 q)]

end Localized3

end Theorem25

/-! ### 2. The `n = 2` Theorem (`main.tex:125, 366`) -/

section CaseN2

section RingLevel2

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

/-- First antidiagonal-principal quasideterminant `I₁ = L 0 1` of a `2 × 2` matrix `L`. -/
noncomputable def quasi2I1 (L : Matrix (Fin 2) (Fin 2) A) : A :=
  (upperRightBlock L 0).quasiDet 0 0

theorem quasi2I1_def (L : Matrix (Fin 2) (Fin 2) A) :
    quasi2I1 L = (upperRightBlock L 0).quasiDet 0 0 := by rfl

@[simp, grind =]
theorem quasi2I1_eq (L : Matrix (Fin 2) (Fin 2) A) : quasi2I1 L = L 0 1 := by
  rw [quasi2I1_def, Matrix.quasiDet_fin_one, upperRightBlock_apply]; rfl

/-- Second antidiagonal-principal quasideterminant `I₂ = |L|_{1, 0}` of a `2 × 2` matrix `L`. -/
noncomputable def quasi2I2 (L : Matrix (Fin 2) (Fin 2) A) : A := L.quasiDet 1 0

theorem quasi2I2_def (L : Matrix (Fin 2) (Fin 2) A) : quasi2I2 L = L.quasiDet 1 0 := by rfl

theorem quasi2I2_eq_upperRightBlock (L : Matrix (Fin 2) (Fin 2) A) :
    quasi2I2 L = (upperRightBlock L 1).quasiDet 1 0 := by
  have hub : upperRightBlock L 1 = L := by ext i j; simp [upperRightBlock_apply]
  rw [quasi2I2_def, hub]

theorem quasi2I2_eq (L : Matrix (Fin 2) (Fin 2) A) {aInv : A}
    (ha₁ : L 0 1 * aInv = 1) (ha₂ : aInv * L 0 1 = 1) :
    quasi2I2 L = L 1 0 - L 1 1 * aInv * L 0 0 := by
  rw [quasi2I2_def]
  exact Matrix.quasiDet_fin_two_lowerLeft L ha₁ ha₂

/-- Product identity `quasi2I2 L * quasi2I1 L = -gpsElement2 q L` for any `2 × 2` reflection
matrix `L` with invertible `L 0 1`. -/
theorem quasi2I2_mul_quasi2I1_eq_neg_gpsElement2 (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A)
    (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1)) :
    quasi2I2 L * quasi2I1 L = -ReflectionEquation.gpsElement2 q L := by
  let aInv := Ring.inverse (L 0 1)
  have ha₁ : L 0 1 * aInv = 1 := Ring.mul_inverse_cancel (L 0 1) hap
  have ha₂ : aInv * L 0 1 = 1 := Ring.inverse_mul_cancel (L 0 1) hap
  rcases (Matrix.isReflectionMatrix_fin_two_iff_pbw q L).mp hL with
    ⟨h10, h20, _, _, _, h32⟩
  have hinv : aInv * L 0 0 * L 0 1 = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • L 0 0 := by
    have hmul : (q : R₀) ^ 2 • (aInv * L 0 0 * L 0 1) = L 0 0 := by
      calc (q : R₀) ^ 2 • (aInv * L 0 0 * L 0 1)
          = aInv * ((q : R₀) ^ 2 • (L 0 0 * L 0 1)) := by
            simp only [mul_smul_comm, mul_assoc]
        _ = aInv * (L 0 1 * L 0 0) := by rw [← h20]
        _ = (aInv * L 0 1) * L 0 0 := by simp only [mul_assoc]
        _ = L 0 0 := by rw [ha₂, one_mul]
    have hq : ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = 1 := by
      calc ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = (((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) ^ 2 := by ring
        _ = 1 := by rw [Units.inv_mul, one_pow]
    calc aInv * L 0 0 * L 0 1
        = (((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2) • (aInv * L 0 0 * L 0 1) := by
          rw [hq, one_smul]
      _ = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • ((q : R₀) ^ 2 • (aInv * L 0 0 * L 0 1)) := by
          rw [smul_smul]
      _ = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • L 0 0 := by rw [hmul]
  have hcoef : (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) +
      ((q⁻¹ : R₀ˣ) : R₀) ^ 2 = 1 := by
    have hq := Units.mul_inv q
    linear_combination hq
  rw [quasi2I2_eq L ha₁ ha₂, quasi2I1_eq, sub_mul, mul_assoc (L 1 1) aInv (L 0 0),
    mul_assoc (L 1 1) (aInv * L 0 0) (L 0 1), hinv,
    mul_smul_comm, h10, h32, ReflectionEquation.gpsElement2_def, smul_sub]
  calc L 0 1 * L 1 0 +
        ((((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0) -
          (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 1 1)) -
        ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 0 * L 1 1)
      = L 0 1 * L 1 0 +
          (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0) -
          ((((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀) +
            ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • (L 0 0 * L 1 1)) := by
          rw [add_smul]; abel
    _ = L 0 1 * L 1 0 +
          (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0) -
          L 0 0 * L 1 1 := by rw [hcoef, one_smul]
    _ = -(L 0 0 * L 1 1 - L 0 1 * L 1 0 -
          (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0)) := by abel

/-- **The `n = 2` Product Theorem** (`main.tex:125, 366`):
`quasi2I2 L * quasi2I1 L = -quantumDet q L` for any `2 × 2` reflection matrix `L` with invertible
`L 0 1`. -/
theorem quasi2I2_mul_quasi2I1 (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A)
    (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1)) :
    quasi2I2 L * quasi2I1 L = -ReflectionEquation.quantumDet q L := by
  rw [ReflectionEquation.quantumDet_fin_two]
  exact quasi2I2_mul_quasi2I1_eq_neg_gpsElement2 q L hL hap

/-- **The `n = 2` Commutativity Theorem** (`main.tex:125, 366`):
`Commute (quasi2I1 L) (quasi2I2 L)` for any `2 × 2` reflection matrix `L` with invertible
`L 0 1`. -/
theorem commute_quasi2I1_quasi2I2 (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A)
    (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1)) :
    Commute (quasi2I1 L) (quasi2I2 L) := by
  let aInv := Ring.inverse (L 0 1)
  have ha₁ : L 0 1 * aInv = 1 := Ring.mul_inverse_cancel (L 0 1) hap
  have hprod : quasi2I2 L * L 0 1 = -ReflectionEquation.gpsElement2 q L := by
    rw [← quasi2I1_eq L]
    exact quasi2I2_mul_quasi2I1_eq_neg_gpsElement2 q L hL hap
  have hcomm : L 0 1 * (quasi2I2 L * L 0 1) = (quasi2I2 L * L 0 1) * L 0 1 := by
    rw [hprod]
    have hg := ReflectionEquation.gpsElement2_commute q L hL 0 1
    simp only [mul_neg, neg_mul, hg]
  rw [commute_iff_eq, quasi2I1_eq]
  calc L 0 1 * quasi2I2 L
      = L 0 1 * quasi2I2 L * (L 0 1 * aInv) := by rw [ha₁, mul_one]
    _ = (L 0 1 * (quasi2I2 L * L 0 1)) * aInv := by simp only [mul_assoc]
    _ = ((quasi2I2 L * L 0 1) * L 0 1) * aInv := by rw [hcomm]
    _ = quasi2I2 L * L 0 1 * (L 0 1 * aInv) := by simp only [mul_assoc]
    _ = quasi2I2 L * L 0 1 := by rw [ha₁, mul_one]

end RingLevel2

section Localized2

variable {R₀ : Type*} [CommRing R₀]

/-- First antidiagonal quasideterminant `I₁ = locGen2 q 0 1` in `LocREAlgebra2 q`. -/
noncomputable def loc2I1 (q : R₀ˣ) : LocREAlgebra2 q := quasi2I1 (locMat2 q)

theorem loc2I1_def (q : R₀ˣ) : loc2I1 q = quasi2I1 (locMat2 q) := by rfl

@[simp, grind =]
theorem loc2I1_eq_locGen2 (q : R₀ˣ) : loc2I1 q = locGen2 q 0 1 := by
  simp [loc2I1_def]

/-- Second antidiagonal quasideterminant `I₂` in `LocREAlgebra2 q`. -/
noncomputable def loc2I2 (q : R₀ˣ) : LocREAlgebra2 q := quasi2I2 (locMat2 q)

theorem loc2I2_def (q : R₀ˣ) : loc2I2 q = quasi2I2 (locMat2 q) := by rfl

theorem loc2I2_eq (q : R₀ˣ) :
    loc2I2 q = locGen2 q 1 0 - locGen2 q 1 1 * ap2Inv q * locGen2 q 0 0 := by
  rw [loc2I2_def]
  simpa only [locMat2_apply] using
    quasi2I2_eq (locMat2 q)
      (by simpa only [locMat2_apply] using ap2_mul_ap2Inv q)
      (by simpa only [locMat2_apply] using ap2Inv_mul_ap2 q)

/-- Product identity in `LocREAlgebra2 q`: `loc2I2 q * loc2I1 q = locMap2 q (-quantumDet)`. -/
theorem loc2I2_mul_loc2I1 (q : R₀ˣ) :
    loc2I2 q * loc2I1 q = locMap2 q (-ReflectionEquation.quantumDet q (genMat2 q)) := by
  rw [loc2I2_def, loc2I1_def,
    quasi2I2_mul_quasi2I1 q (locMat2 q) (isReflectionMatrix_locMat2 q)
      (by simpa only [locMat2_apply] using isUnit_ap2 (R₀ := R₀) q),
    ← locMap2_mapMatrix_genMat2, ← ReflectionEquation.algHom_map_quantumDet, map_neg]

/-- Specialization of the `n = 2` commutativity theorem to `LocREAlgebra2 q`. -/
theorem commute_loc2I1_loc2I2 (q : R₀ˣ) : Commute (loc2I1 q) (loc2I2 q) := by
  rw [loc2I1_def, loc2I2_def]
  exact commute_quasi2I1_quasi2I2 q (locMat2 q) (isReflectionMatrix_locMat2 q)
    (by simpa only [locMat2_apply] using isUnit_ap2 (R₀ := R₀) q)

theorem antiDiagQuasiDet_fin_two_zero (q : R₀ˣ) :
    antiDiagQuasiDet q 2 0 = quasi2I1 (antiDiagLocMat q 2) := by
  rw [antiDiagQuasiDet_def, quasi2I1_def]; rfl

theorem antiDiagQuasiDet_fin_two_one (q : R₀ˣ) :
    antiDiagQuasiDet q 2 1 = quasi2I2 (antiDiagLocMat q 2) := by
  rw [antiDiagQuasiDet_def, quasi2I2_eq_upperRightBlock]; rfl

/-- **The `n = 2` Theorem** in `AntiDiagLocREAlgebra q 2`: `antiDiagQuasiDet q 2 0` and
`antiDiagQuasiDet q 2 1` commute and multiply to `-quantumDet q (genMat2 q)`. -/
theorem antiDiagQuasiDet_fin_two_commute (q : R₀ˣ) :
    (∀ i j : Fin 2, Commute (antiDiagQuasiDet q 2 i) (antiDiagQuasiDet q 2 j)) ∧
      antiDiagQuasiDet q 2 0 * antiDiagQuasiDet q 2 1 =
        antiDiagLocMap q 2 (-ReflectionEquation.quantumDet q (genMat2 q)) := by
  have hcomm := commute_quasi2I1_quasi2I2 q (antiDiagLocMat (R₀ := R₀) q 2)
    (isReflectionMatrix_antiDiagLocMat q 2) (isUnit_antiDiagLocMat_fin_two_ap q)
  have hprod := quasi2I2_mul_quasi2I1 q (antiDiagLocMat (R₀ := R₀) q 2)
    (isReflectionMatrix_antiDiagLocMat q 2) (isUnit_antiDiagLocMat_fin_two_ap q)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [antiDiagQuasiDet_fin_two_zero, antiDiagQuasiDet_fin_two_one]
    exacts [Commute.refl _, hcomm, hcomm.symm, Commute.refl _]
  · rw [antiDiagQuasiDet_fin_two_zero, antiDiagQuasiDet_fin_two_one, hcomm.eq, hprod,
      antiDiagLocMat_def, ← genMat2_def, ← ReflectionEquation.algHom_map_quantumDet, map_neg]

end Localized2

end CaseN2

/-! ### 3. Hypothesis 2.6 (`main.tex:367–378`) and Proved Cases `n = 1, 2, 3` -/

section Hypothesis26

/-- **Hypothesis 2.6** (`main.tex:367–378`) for matrix size `n`: in the universal antidiagonal
matrix localization `AntiDiagLocREAlgebra q n`, the antidiagonal-principal quasideterminants
`antiDiagQuasiDet q n m` (`m : Fin n`) pairwise commute, their product `∏_{k=1}^n I_k` lies in
the center of `AntiDiagLocREAlgebra q n`, and this product is the image of a central unit-scalar
multiple of `ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q n)` in
`REAlgebra q n`. -/
def TalalaevAntidiagHypothesis (R₀ : Type*) [CommRing R₀] (q : R₀ˣ) (n : ℕ) : Prop :=
  (∀ i j : Fin n, Commute (antiDiagQuasiDet q n i) (antiDiagQuasiDet q n j)) ∧
    ((List.finRange n).map (antiDiagQuasiDet q n)).prod ∈
      Subalgebra.center R₀ (AntiDiagLocREAlgebra q n) ∧
    ∃ c : R₀ˣ, ∃ z ∈ Subalgebra.center R₀ (ReflectionEquation.REAlgebra q n),
      z = (c : R₀) •
        ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q n) ∧
      ((List.finRange n).map (antiDiagQuasiDet q n)).prod = antiDiagLocMap q n z

@[simp]
theorem talalaevAntidiagHypothesis_iff (R₀ : Type*) [CommRing R₀] (q : R₀ˣ) (n : ℕ) :
    TalalaevAntidiagHypothesis R₀ q n ↔
      (∀ i j : Fin n, Commute (antiDiagQuasiDet q n i) (antiDiagQuasiDet q n j)) ∧
        ((List.finRange n).map (antiDiagQuasiDet q n)).prod ∈
          Subalgebra.center R₀ (AntiDiagLocREAlgebra q n) ∧
        ∃ c : R₀ˣ, ∃ z ∈ Subalgebra.center R₀ (ReflectionEquation.REAlgebra q n),
          z = (c : R₀) •
            ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q n) ∧
          ((List.finRange n).map (antiDiagQuasiDet q n)).prod = antiDiagLocMap q n z :=
  Iff.rfl

/-- Unconditional verification of **Hypothesis 2.6** for `n = 1` (`c = 1`). -/
theorem talalaev_antidiag_quasidet_fin_one (R₀ : Type*) [CommRing R₀] (q : R₀ˣ) :
    TalalaevAntidiagHypothesis R₀ q 1 := by
  have hprod : ((List.finRange 1).map (antiDiagQuasiDet (R₀ := R₀) q 1)).prod =
      antiDiagLocMap q 1
        (ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q 1)) := by
    have hub : upperRightBlock (antiDiagLocMat (R₀ := R₀) q 1) 0 = antiDiagLocMat q 1 := by
      ext i j; fin_cases i; fin_cases j; simp [upperRightBlock_apply]
    have hfin1 : List.finRange 1 = [0] := by decide
    rw [hfin1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      antiDiagQuasiDet_def, hub]
    change (antiDiagLocMat (R₀ := R₀) q 1).quasiDet 0 0 = _
    rw [Matrix.quasiDet_fin_one, antiDiagLocMat_apply, ReflectionEquation.quantumDet_fin_one,
      ReflectionEquation.REAlgebra.genMatrix_apply]
  have hz : ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q 1) ∈
      Subalgebra.center R₀ (ReflectionEquation.REAlgebra q 1) :=
    ReflectionEquation.quantumDet_mem_center_fin_one q
  refine ⟨fun i j ↦ by fin_cases i; fin_cases j; exact Commute.refl _, ?_,
    1, _, hz, (one_smul R₀ _).symm, hprod⟩
  rw [hprod]
  exact mem_center_antiDiagLocMap hz

/-- Unconditional verification of **Hypothesis 2.6** for `n = 2` (`c = -1`). -/
theorem talalaev_antidiag_quasidet_fin_two (R₀ : Type*) [CommRing R₀] (q : R₀ˣ) :
    TalalaevAntidiagHypothesis R₀ q 2 := by
  rcases antiDiagQuasiDet_fin_two_commute (R₀ := R₀) q with ⟨hcomm, hmul⟩
  have hprod : ((List.finRange 2).map (antiDiagQuasiDet (R₀ := R₀) q 2)).prod =
      antiDiagLocMap q 2
        (-ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q 2)) := by
    have hfin2 : List.finRange 2 = [0, 1] := by decide
    simpa [hfin2, mul_one, genMat2_def] using hmul
  have hz : -ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q 2) ∈
      Subalgebra.center R₀ (ReflectionEquation.REAlgebra q 2) :=
    Subalgebra.neg_mem _ (ReflectionEquation.quantumDet_mem_center_fin_two q)
  refine ⟨hcomm, ?_, -1, _, hz, ?_, hprod⟩
  · rw [hprod]; exact mem_center_antiDiagLocMap hz
  · simp

/-- Unconditional verification of **Hypothesis 2.6** for `n = 3` (`c = -(q ^ 2)`). -/
theorem talalaev_antidiag_quasidet_fin_three (R₀ : Type*) [CommRing R₀] (q : R₀ˣ) :
    TalalaevAntidiagHypothesis R₀ q 3 := by
  rcases antiDiagQuasiDet_fin_three_commute (R₀ := R₀) q with ⟨hcomm, hmul⟩
  have hprod : ((List.finRange 3).map (antiDiagQuasiDet (R₀ := R₀) q 3)).prod =
      antiDiagLocMap q 3
        (-((q : R₀) ^ 2 •
          ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q 3))) := by
    have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
    simpa [hfin3, mul_one, mul_assoc, genMat3_def] using hmul
  have hz : -((q : R₀) ^ 2 •
      ReflectionEquation.quantumDet q (ReflectionEquation.REAlgebra.genMatrix q 3)) ∈
      Subalgebra.center R₀ (ReflectionEquation.REAlgebra q 3) :=
    Subalgebra.neg_mem _
      (Subalgebra.smul_mem _ (ReflectionEquation.quantumDet_mem_center_fin_three q) _)
  refine ⟨hcomm, ?_, -(q ^ 2), _, hz, ?_, hprod⟩
  · rw [hprod]; exact mem_center_antiDiagLocMap hz
  · simp

/-- Conditional general-`n` transfer theorem for **Hypothesis 2.6**: assuming
`TalalaevAntidiagHypothesis R₀ q n`, every `n × n` reflection matrix `L` over any `R₀`-algebra `B`
with invertible upper-right minors `(upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0` has
pairwise commuting antidiagonal-principal quasideterminants whose product is central in the image
of `REAlgebra.lift L hL` and equals a unit-scalar multiple of
`ReflectionEquation.quantumDet q L`. -/
theorem antidiag_quasidet_commute_of_hypothesis {R₀ B : Type*} [CommRing R₀] [Ring B]
    [Algebra R₀ B] {q : R₀ˣ} {n : ℕ} (hHyp : TalalaevAntidiagHypothesis R₀ q n)
    (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hM : ∀ m : Fin n, IsUnit ((upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0)) :
    (∀ i j : Fin n,
      Commute ((upperRightBlock L i).quasiDet (Fin.last i.1) 0)
        ((upperRightBlock L j).quasiDet (Fin.last j.1) 0)) ∧
    (∀ x ∈ (ReflectionEquation.REAlgebra.lift L hL).range,
      Commute
        ((List.finRange n).map fun m ↦ (upperRightBlock L m).quasiDet (Fin.last m.1) 0).prod
        x) ∧
    (∃ c : R₀ˣ,
      ((List.finRange n).map fun m ↦ (upperRightBlock L m).quasiDet (Fin.last m.1) 0).prod =
        (c : R₀) • ReflectionEquation.quantumDet q L) := by
  rcases hHyp with ⟨hcomm, _, c, z, hz_center, hz_eq, hprod⟩
  let φ : AntiDiagLocREAlgebra q n →ₐ[R₀] B := liftAntiDiagLoc L hL hM
  have hprod_map :
      ((List.finRange n).map fun m ↦ (upperRightBlock L m).quasiDet (Fin.last m.1) 0).prod =
        ReflectionEquation.REAlgebra.lift L hL z := by
    have hlist :
        ((List.finRange n).map fun m ↦ (upperRightBlock L m).quasiDet (Fin.last m.1) 0) =
          (List.finRange n).map (fun m ↦ φ (antiDiagQuasiDet q n m)) :=
      List.map_congr_left fun m _ ↦ (liftAntiDiagLoc_antiDiagQuasiDet L hL hM m).symm
    have hcomp :
        (List.finRange n).map (fun m ↦ φ (antiDiagQuasiDet q n m)) =
          ((List.finRange n).map (antiDiagQuasiDet q n)).map φ := by
      rw [List.map_map]; rfl
    rw [hlist, hcomp, ← map_list_prod, hprod, liftAntiDiagLoc_antiDiagLocMap]
  have hlift_mat :
      (ReflectionEquation.REAlgebra.lift L hL).toRingHom.mapMatrix
          (ReflectionEquation.REAlgebra.genMatrix q n) = L := by
    ext i j
    simp [ReflectionEquation.REAlgebra.lift_gen]
  refine ⟨fun i j ↦ ?_, ?_, c, ?_⟩
  · rw [← liftAntiDiagLoc_antiDiagQuasiDet L hL hM i,
      ← liftAntiDiagLoc_antiDiagQuasiDet L hL hM j]
    exact (hcomm i j).map φ
  · rintro x ⟨a, rfl⟩
    rw [hprod_map, commute_iff_eq]
    rw [Subalgebra.mem_center_iff] at hz_center
    simpa [map_mul] using congrArg (ReflectionEquation.REAlgebra.lift L hL) (hz_center a).symm
  · rw [hprod_map, hz_eq, map_smul, ReflectionEquation.algHom_map_quantumDet, hlift_mat]

end Hypothesis26

/-! ### 4. RTT-Dressed Quantum Torus Representation, Joint Non-Vacuity, and Non-Degeneracy -/

section NonVacuity

section RTTDressed

variable {R₀ : Type*} [CommRing R₀]

/-- Constant `3 × 3` anti-diagonal permutation reflection matrix over `QuantumTorus q`. -/
noncomputable def rttDressedK3 (q : R₀ˣ) : Matrix (Fin 3) (Fin 3) (QuantumTorus q) :=
  Matrix.of fun i j : Fin 3 ↦ if i.1 + j.1 = 2 then 1 else 0

theorem rttDressedK3_def (q : R₀ˣ) :
    rttDressedK3 q = Matrix.of fun i j : Fin 3 ↦ if i.1 + j.1 = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem rttDressedK3_apply (q : R₀ˣ) (i j : Fin 3) :
    rttDressedK3 q i j = if i.1 + j.1 = 2 then 1 else 0 := by rfl

/-- Invertible `3 × 3` upper-triangular RTT matrix over `QuantumTorus q`. -/
noncomputable def rttDressedT3 (q : R₀ˣ) : Matrix (Fin 3) (Fin 3) (QuantumTorus q) :=
  Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => QuantumTorus.basis 0 1
    | 1, 2 => QuantumTorus.basis 1 0
    | 2, 2 => QuantumTorus.basis 0 (-1)
    | _, _ => 0

theorem rttDressedT3_def (q : R₀ˣ) :
    rttDressedT3 q = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
      | 0, 0 => 1
      | 1, 1 => QuantumTorus.basis 0 1
      | 1, 2 => QuantumTorus.basis 1 0
      | 2, 2 => QuantumTorus.basis 0 (-1)
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem rttDressedT3_apply (q : R₀ˣ) (i j : Fin 3) :
    rttDressedT3 q i j = match i.1, j.1 with
      | 0, 0 => 1
      | 1, 1 => QuantumTorus.basis 0 1
      | 1, 2 => QuantumTorus.basis 1 0
      | 2, 2 => QuantumTorus.basis 0 (-1)
      | _, _ => 0 := by rfl

/-- Explicit two-sided matrix inverse of `rttDressedT3 q`. -/
noncomputable def rttDressedT3Inv (q : R₀ˣ) : Matrix (Fin 3) (Fin 3) (QuantumTorus q) :=
  Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => QuantumTorus.basis 0 (-1)
    | 1, 2 => -(((q⁻¹ : R₀ˣ) : R₀) • QuantumTorus.basis 1 0)
    | 2, 2 => QuantumTorus.basis 0 1
    | _, _ => 0

theorem rttDressedT3Inv_def (q : R₀ˣ) :
    rttDressedT3Inv q = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
      | 0, 0 => 1
      | 1, 1 => QuantumTorus.basis 0 (-1)
      | 1, 2 => -(((q⁻¹ : R₀ˣ) : R₀) • QuantumTorus.basis 1 0)
      | 2, 2 => QuantumTorus.basis 0 1
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem rttDressedT3Inv_apply (q : R₀ˣ) (i j : Fin 3) :
    rttDressedT3Inv q i j = match i.1, j.1 with
      | 0, 0 => 1
      | 1, 1 => QuantumTorus.basis 0 (-1)
      | 1, 2 => -(((q⁻¹ : R₀ˣ) : R₀) • QuantumTorus.basis 1 0)
      | 2, 2 => QuantumTorus.basis 0 1
      | _, _ => 0 := by rfl

/-- RTT-dressed `3 × 3` reflection matrix `T K T⁻¹` over `QuantumTorus q`. -/
noncomputable def rttDressedRep3 (q : R₀ˣ) : Matrix (Fin 3) (Fin 3) (QuantumTorus q) :=
  rttDressedT3 q * rttDressedK3 q * rttDressedT3Inv q

theorem rttDressedRep3_def (q : R₀ˣ) :
    rttDressedRep3 q = rttDressedT3 q * rttDressedK3 q * rttDressedT3Inv q := by rfl

theorem rttDressedT3_mul_inv (q : R₀ˣ) : rttDressedT3 q * rttDressedT3Inv q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mul_neg, smul_smul, Units.inv_mul]

theorem rttDressedT3Inv_mul (q : R₀ˣ) : rttDressedT3Inv q * rttDressedT3 q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, neg_mul]

@[simp, grind =]
theorem rttDressedRep3_apply (q : R₀ˣ) (i j : Fin 3) :
    rttDressedRep3 q i j = match i.1, j.1 with
      | 0, 2 => QuantumTorus.basis 0 1
      | 1, 0 => QuantumTorus.basis 1 0
      | 1, 1 => 1
      | 1, 2 => -QuantumTorus.basis 1 1
      | 2, 0 => QuantumTorus.basis 0 (-1)
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rttDressedRep3_def, Matrix.mul_apply, Fin.sum_univ_three, mul_neg, smul_smul,
      Units.inv_mul]

private theorem legOne_mul_legTwo_apply {A : Type*} [Ring A] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) A) (k₁ k₂ j₁ j₂ : Fin n) :
    (T.legOne * T.legTwo) (k₁, k₂) (j₁, j₂) = T k₁ j₁ * T k₂ j₂ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j₁
      (fun m₁ _ hm₁ ↦ Finset.sum_eq_zero fun m₂ _ ↦ by
        simp [Matrix.legOne_apply, Matrix.legTwo_apply, hm₁])
      (by simp),
    Finset.sum_eq_single k₂
      (fun m₂ _ hm₂ ↦ by simp [Matrix.legOne_apply, Matrix.legTwo_apply, hm₂.symm])
      (by simp)]
  simp

private theorem embedRMatrix_mul_legOne_legTwo_apply {A : Type*} [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (T : Matrix (Fin n) (Fin n) A) (i₁ i₂ j₁ j₂ : Fin n) :
    (ReflectionEquation.embedRMatrix q n A * T.legOne * T.legTwo) (i₁, i₂) (j₁, j₂) =
      (if i₁ < i₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • (T i₁ j₁ * T i₂ j₂) else 0) +
        (if i₁ = i₂ then (q : R₀) • (T i₂ j₁ * T i₁ j₂) else T i₂ j₁ * T i₁ j₂) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [legOne_mul_legTwo_apply, ReflectionEquation.embedRMatrix_apply,
    ReflectionEquation.drinfeldRMatrix_apply, map_add, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ k₁ : Fin n, ∑ k₂ : Fin n,
      algebraMap R₀ A
        (if i₁ = k₁ ∧ i₂ = k₂ ∧ i₁ < i₂ then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) *
        (T k₁ j₁ * T k₂ j₂)) =
      if i₁ < i₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • (T i₁ j₁ * T i₂ j₂) else 0 := by
    rw [Finset.sum_eq_single i₁
        (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁.symm]) (by simp),
      Finset.sum_eq_single i₂ (fun k₂ _ hk₂ ↦ by simp [hk₂.symm]) (by simp)]
    by_cases hlt : i₁ < i₂ <;> simp [hlt, Algebra.smul_def]
  have h2 : (∑ k₁ : Fin n, ∑ k₂ : Fin n,
      algebraMap R₀ A
        (if i₁ = k₂ ∧ i₂ = k₁ then if i₁ = i₂ then (q : R₀) else 1 else 0) *
        (T k₁ j₁ * T k₂ j₂)) =
      if i₁ = i₂ then (q : R₀) • (T i₂ j₁ * T i₁ j₂) else T i₂ j₁ * T i₁ j₂ := by
    rw [Finset.sum_eq_single i₂
        (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁.symm]) (by simp),
      Finset.sum_eq_single i₁ (fun k₂ _ hk₂ ↦ by simp [hk₂.symm]) (by simp)]
    by_cases heq : i₁ = i₂ <;> simp [heq, Algebra.smul_def]
  rw [h1, h2]

private theorem legOne_legTwo_mul_embedRMatrix_apply {A : Type*} [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (T : Matrix (Fin n) (Fin n) A) (i₁ i₂ j₁ j₂ : Fin n) :
    (T.legOne * T.legTwo * ReflectionEquation.embedRMatrix q n A) (i₁, i₂) (j₁, j₂) =
      (if j₁ < j₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • (T i₁ j₁ * T i₂ j₂) else 0) +
        (if j₁ = j₂ then (q : R₀) • (T i₁ j₂ * T i₂ j₁) else T i₁ j₂ * T i₂ j₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [legOne_mul_legTwo_apply, ReflectionEquation.embedRMatrix_apply,
    ReflectionEquation.drinfeldRMatrix_apply, map_add, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ k₁ : Fin n, ∑ k₂ : Fin n,
      (T i₁ k₁ * T i₂ k₂) *
        algebraMap R₀ A
          (if k₁ = j₁ ∧ k₂ = j₂ ∧ k₁ < k₂ then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0)) =
      if j₁ < j₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • (T i₁ j₁ * T i₂ j₂) else 0 := by
    rw [Finset.sum_eq_single j₁
        (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁]) (by simp),
      Finset.sum_eq_single j₂ (fun k₂ _ hk₂ ↦ by simp [hk₂]) (by simp)]
    by_cases hlt : j₁ < j₂
    · simp only [hlt, ↓reduceIte, and_self, Algebra.smul_def]
      exact (Algebra.commutes _ _).symm
    · simp [hlt]
  have h2 : (∑ k₁ : Fin n, ∑ k₂ : Fin n,
      (T i₁ k₁ * T i₂ k₂) *
        algebraMap R₀ A
          (if k₁ = j₂ ∧ k₂ = j₁ then if k₁ = k₂ then (q : R₀) else 1 else 0)) =
      if j₁ = j₂ then (q : R₀) • (T i₁ j₂ * T i₂ j₁) else T i₁ j₂ * T i₂ j₁ := by
    rw [Finset.sum_eq_single j₂
        (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁]) (by simp),
      Finset.sum_eq_single j₁ (fun k₂ _ hk₂ ↦ by simp [hk₂]) (by simp)]
    by_cases heq : j₁ = j₂
    · simp only [heq, ↓reduceIte, Algebra.smul_def]
      exact (Algebra.commutes _ _).symm
    · simp [heq, ne_comm.mp heq]
  rw [h1, h2]

/-- `rttDressedT3 q` satisfies the FRT RTT relation `R T₁ T₂ = T₁ T₂ R` over `QuantumTorus q`. -/
theorem isRTTMatrix_rttDressedT3 (q : R₀ˣ) : (rttDressedT3 q).IsRTTMatrix q := by
  rw [Matrix.isRTTMatrix_def]
  refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
  rw [embedRMatrix_mul_legOne_legTwo_apply, legOne_legTwo_mul_embedRMatrix_apply]
  have hq : (q : R₀) * ((q⁻¹ : R₀ˣ) : R₀) = 1 := Units.mul_inv q
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [rttDressedT3_apply, Fin.mk_lt_mk, Fin.ext_iff, Nat.reduceLT, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_mul, smul_zero, one_mul,
      mul_one, add_zero, zero_add, QuantumTorus.basis_mul_basis, zpow_zero, zpow_one,
      zpow_neg_one, Units.val_one, smul_smul, ← add_smul]
  all_goals try rfl
  all_goals
    (congr 1
     first
     | linear_combination hq
     | linear_combination -hq
     | ring)

/-- `rttDressedK3 q` satisfies the quadratic Reflection Equation for every `q : R₀ˣ`. -/
theorem isReflectionMatrix_rttDressedK3 (q : R₀ˣ) : (rttDressedK3 q).IsReflectionMatrix q := by
  rw [Matrix.isReflectionMatrix_fin_three_iff_pbw]
  refine ⟨⟨by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩

/-- `rttDressedRep3 q` satisfies `IsReflectionMatrix q` by RTT conjugation covariance
`Matrix.isReflectionMatrix_conj_of_rtt`. -/
theorem isReflectionMatrix_rttDressedRep3 (q : R₀ˣ) :
    (rttDressedRep3 q).IsReflectionMatrix q := by
  rw [rttDressedRep3_def]
  exact Matrix.isReflectionMatrix_conj_of_rtt q (rttDressedT3 q) (rttDressedT3Inv q)
    (rttDressedK3 q) (isRTTMatrix_rttDressedT3 q) (rttDressedT3_mul_inv q)
    (rttDressedT3Inv_mul q) (isReflectionMatrix_rttDressedK3 q)
    (fun i j k l ↦ by
      rw [rttDressedK3_apply]
      split_ifs
      · exact Commute.one_left _
      · exact Commute.zero_left _)
    (fun i j k l ↦ by
      rw [rttDressedK3_apply]
      split_ifs
      · exact Commute.one_left _
      · exact Commute.zero_left _)

theorem isUnit_cp_rttDressedRep3 (q : R₀ˣ) : IsUnit (rttDressedRep3 q 0 2) :=
  ⟨QuantumTorus.basisUnit 0 1, by simp⟩

theorem isUnit_bp_rttDressedRep3 (q : R₀ˣ) : IsUnit (rttDressedRep3 q 1 2) := by
  have h12 : rttDressedRep3 q 1 2 = -QuantumTorus.basis 1 1 := by simp
  rw [h12, IsUnit.neg_iff]
  exact ⟨QuantumTorus.basisUnit 1 1, by simp⟩

theorem isUnit_schur2_rttDressedRep3 (q : R₀ˣ) :
    IsUnit (rttDressedRep3 q 0 2 * rttDressedRep3 q 1 1 -
      (q : R₀) • (rttDressedRep3 q 1 2 * rttDressedRep3 q 0 1)) := by
  have h : rttDressedRep3 q 0 2 * rttDressedRep3 q 1 1 -
      (q : R₀) • (rttDressedRep3 q 1 2 * rttDressedRep3 q 0 1) = QuantumTorus.basis 0 1 := by
    simp
  rw [h]
  exact ⟨QuantumTorus.basisUnit 0 1, by simp⟩

theorem quasiI1_rttDressedRep3 (q : R₀ˣ) :
    quasiI1 (rttDressedRep3 q) = QuantumTorus.basis 0 1 := by simp

theorem quasiI2_rttDressedRep3 (q : R₀ˣ) :
    quasiI2 (rttDressedRep3 q) = QuantumTorus.basis 0 0 := by
  have hc₁ : rttDressedRep3 q 0 2 * QuantumTorus.basis 0 (-1) = 1 := by simp
  have hc₂ : QuantumTorus.basis 0 (-1) * rttDressedRep3 q 0 2 = 1 := by simp
  rw [quasiI2_eq (rttDressedRep3 q) hc₁ hc₂]
  simp

theorem quasiI3_rttDressedRep3 (q : R₀ˣ) :
    quasiI3 (rttDressedRep3 q) = QuantumTorus.basis 0 (-1) := by
  rw [quasiI3_def, Matrix.quasiDet_def]
  have hrow : (rttDressedRep3 q).deletedRow 2 0 = 0 := by
    ext j; fin_cases j <;> simp [Matrix.deletedRow_apply]
  rw [hrow, zero_dotProduct, sub_zero]
  simp

theorem prodY_rttDressedRep3 (q : R₀ˣ) : prodY (rttDressedRep3 q) = 1 := by
  rw [prodY_def, quasiI1_rttDressedRep3, quasiI2_rttDressedRep3, quasiI3_rttDressedRep3]
  simp

theorem isUnit_minor20_rttDressedRep3 (q : R₀ˣ) :
    IsUnit ((rttDressedRep3 q).minorSubmatrix 2 0) :=
  (quasiI3_eq_dodgson_upperRight (rttDressedRep3 q) (isUnit_cp_rttDressedRep3 q)
    (by rw [quasiI2_rttDressedRep3, QuantumTorus.basis_zero_zero]; exact isUnit_one)).1

private noncomputable def rttLift3 (q : R₀ˣ) : LocREAlgebra3 q →ₐ[R₀] QuantumTorus q :=
  liftLoc3 (rttDressedRep3 q) (isReflectionMatrix_rttDressedRep3 q)
    (isUnit_cp_rttDressedRep3 q) (isUnit_bp_rttDressedRep3 q) (isUnit_schur2_rttDressedRep3 q)

private theorem rttLift3_locI1 (q : R₀ˣ) : rttLift3 q (locI1 q) = QuantumTorus.basis 0 1 := by
  rw [locI1_eq_locGen3, rttLift3, liftLoc3_locGen3]
  simp

private theorem rttLift3_locI2 (q : R₀ˣ) : rttLift3 q (locI2 q) = QuantumTorus.basis 0 0 := by
  rw [locI2_def]
  change (rttLift3 q).toRingHom (quasiI2 (locMat3 q)) = _
  rw [ringHom_map_quasiI2 (rttLift3 q).toRingHom (locMat3 q)
    (by simpa using isUnit_cp3 (R₀ := R₀) q)]
  have hm : (rttLift3 q).toRingHom.mapMatrix (locMat3 q) = rttDressedRep3 q :=
    liftLoc3_mapMatrix_locMat3 _ _ _ _ _
  rw [hm, quasiI2_rttDressedRep3]

private theorem rttLift3_locI3 (q : R₀ˣ) : rttLift3 q (locI3 q) = QuantumTorus.basis 0 (-1) := by
  rw [locI3_def]
  change (rttLift3 q).toRingHom (quasiI3 (locMat3 q)) = _
  rw [ringHom_map_quasiI3 (rttLift3 q).toRingHom (locMat3 q) (isUnit_locMat3_minor20 q)]
  have hm : (rttLift3 q).toRingHom.mapMatrix (locMat3 q) = rttDressedRep3 q :=
    liftLoc3_mapMatrix_locMat3 _ _ _ _ _
  rw [hm, quasiI3_rttDressedRep3]

private theorem rttLift3_locY (q : R₀ˣ) : rttLift3 q (locY q) = 1 := by
  rw [locY_eq, map_mul, map_mul, rttLift3_locI1, rttLift3_locI2, rttLift3_locI3]
  simp

end RTTDressed

section NonDegeneracyProofs

variable {R₀ : Type*} [CommRing R₀] [Nontrivial R₀]

/-- For every nontrivial commutative ring `R₀` and every `q : R₀ˣ`, the localized `3 × 3`
Reflection Equation Algebra `LocREAlgebra3 q` is nontrivial. -/
theorem nontrivial_locREAlgebra3 (q : R₀ˣ) : Nontrivial (LocREAlgebra3 q) :=
  (rttLift3 q).domain_nontrivial

/-- For every nontrivial commutative ring `R₀` and every `q : R₀ˣ`, the minimal antidiagonal
matrix localization `AntiDiagLocREAlgebra q 3` is nontrivial. -/
theorem nontrivial_antiDiagLocREAlgebra_fin_three (q : R₀ˣ) :
    Nontrivial (AntiDiagLocREAlgebra q 3) := by
  refine Algebra.MatrixUniversalLocalization.nontrivial_of_isUnit_mapMatrix
    (ReflectionEquation.REAlgebra.lift (rttDressedRep3 q)
      (isReflectionMatrix_rttDressedRep3 q)) ?_
  intro m
  have hmap :
      (ReflectionEquation.REAlgebra.lift (rttDressedRep3 q)
        (isReflectionMatrix_rttDressedRep3 q)).toRingHom.mapMatrix (antiDiagMinorFamily q 3 m) =
        (upperRightBlock (rttDressedRep3 q) m).minorSubmatrix (Fin.last m.1) 0 := by
    ext u v; simp [antiDiagMinorFamily_def, Matrix.minorSubmatrix_apply]
  rw [hmap]
  rcases fin3_cases m with rfl | rfl | rfl
  · have h0 :
        (upperRightBlock (rttDressedRep3 q) 0).minorSubmatrix (Fin.last (0 : Fin 3).1) 0 = 1 := by
      ext i; exact i.elim0
    rw [h0]
    exact isUnit_one
  · refine ⟨⟨_, Matrix.of (fun _ _ ↦ QuantumTorus.basis 0 (-1)), ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · simpa using isUnit_minor20_rttDressedRep3 q

/-- For every nontrivial commutative ring `R₀` and every `q : R₀ˣ`, the localized `2 × 2`
Reflection Equation Algebra `LocREAlgebra2 q` is nontrivial. -/
theorem locREAlgebra2_nontrivial (q : R₀ˣ) : Nontrivial (LocREAlgebra2 q) :=
  nontrivial_locREAlgebra2 q

/-- Non-vanishing of `locI1 q`, `locI2 q`, `locI3 q`, and `locY q` in `LocREAlgebra3 q`. -/
theorem locI_ne_zero (q : R₀ˣ) :
    locI1 q ≠ 0 ∧ locI2 q ≠ 0 ∧ locI3 q ≠ 0 ∧ locY q ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun x ↦ QuantumTorus.coeff 0 1 (rttLift3 q x)) h
    simp [rttLift3_locI1] at hc
  · intro h
    have hc := congrArg (fun x ↦ QuantumTorus.coeff 0 0 (rttLift3 q x)) h
    simp [rttLift3_locI2] at hc
  · intro h
    have hc := congrArg (fun x ↦ QuantumTorus.coeff 0 (-1) (rttLift3 q x)) h
    simp [rttLift3_locI3] at hc
  · intro h
    have hc := congrArg (fun x ↦ QuantumTorus.coeff 0 0 (rttLift3 q x)) h
    simp [rttLift3_locY] at hc

/-- Pairwise distinctness of `locI1 q`, `locI2 q`, and `locI3 q` in `LocREAlgebra3 q`, witnessed
by the distinct `QuantumTorus.basisMonomials` images `basis 0 1`, `basis 0 0`, and
`basis 0 (-1)`. -/
theorem locI_pairwise_ne (q : R₀ˣ) :
    locI1 q ≠ locI2 q ∧ locI1 q ≠ locI3 q ∧ locI2 q ≠ locI3 q := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun x ↦ (QuantumTorus.basisMonomials q).repr (rttLift3 q x) (0, 1)) h
    simp [rttLift3_locI1, rttLift3_locI2] at hc
  · intro h
    have hc := congrArg (fun x ↦ (QuantumTorus.basisMonomials q).repr (rttLift3 q x) (0, 1)) h
    simp [rttLift3_locI1, rttLift3_locI3] at hc
  · intro h
    have hc := congrArg (fun x ↦ (QuantumTorus.basisMonomials q).repr (rttLift3 q x) (0, 0)) h
    simp [rttLift3_locI2, rttLift3_locI3] at hc

/-- Non-scalarity of `locI1 q`, `locI2 q`, and `locI3 q` in `LocREAlgebra3 q` (none lies in the
image of `algebraMap R₀ (LocREAlgebra3 q)`). -/
theorem locI_nonscalar (q : R₀ˣ) :
    (∀ r : R₀, locI1 q ≠ algebraMap R₀ (LocREAlgebra3 q) r) ∧
      (∀ r : R₀, locI2 q ≠ algebraMap R₀ (LocREAlgebra3 q) r) ∧
      (∀ r : R₀, locI3 q ≠ algebraMap R₀ (LocREAlgebra3 q) r) := by
  let ψ : LocREAlgebra3 q →ₐ[R₀] QuantumTorus q :=
    liftLoc3 (ReflectionEquation.quantumTorusRep3 q)
      (ReflectionEquation.isReflectionMatrix_quantumTorusRep3 q)
      (ReflectionEquation.isUnit_cp_quantumTorusRep3 q)
      (ReflectionEquation.isUnit_bp_quantumTorusRep3 q)
      (ReflectionEquation.isUnit_schur2_quantumTorusRep3 q)
  have hψ_I2 : ψ (locI2 q) = QuantumTorus.basis 2 0 := by
    rw [locI2_def]
    change ψ.toRingHom (quasiI2 (locMat3 q)) = _
    rw [ringHom_map_quasiI2 ψ.toRingHom (locMat3 q) (by simpa using isUnit_cp3 (R₀ := R₀) q)]
    have hm : ψ.toRingHom.mapMatrix (locMat3 q) = ReflectionEquation.quantumTorusRep3 q :=
      liftLoc3_mapMatrix_locMat3 _ _ _ _ _
    rw [hm]
    have hc₁ : ReflectionEquation.quantumTorusRep3 q 0 2 * QuantumTorus.basis 1 0 = 1 := by simp
    have hc₂ : QuantumTorus.basis 1 0 * ReflectionEquation.quantumTorusRep3 q 0 2 = 1 := by simp
    rw [quasiI2_eq (ReflectionEquation.quantumTorusRep3 q) hc₁ hc₂]
    simp
  refine ⟨fun r h ↦ ?_, fun r h ↦ ?_, fun r h ↦ ?_⟩
  · have hc := congrArg (fun x ↦ QuantumTorus.coeff 0 1 (rttLift3 q x)) h
    simp [rttLift3_locI1, AlgHom.commutes] at hc
  · have hc := congrArg (fun x ↦ QuantumTorus.coeff 2 0 (ψ x)) h
    simp [hψ_I2, AlgHom.commutes] at hc
  · have hc := congrArg (fun x ↦ QuantumTorus.coeff 0 (-1) (rttLift3 q x)) h
    simp [rttLift3_locI3, AlgHom.commutes] at hc

end NonDegeneracyProofs

end NonVacuity

end Papers.arxiv_2406_07434

end
