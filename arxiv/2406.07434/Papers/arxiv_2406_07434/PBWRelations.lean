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
public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.PyatovPBW
public import Papers.arxiv_2406_07434.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Poincaré–Birkhoff–Witt Commutation Relations and Errata Counterexamples

This module formalizes §2.1 (`main.tex`, lines 214–270) of
Dmitry V. Talalaev, *"RE-algebras, quasi-determinants and the full Toda system"*,
`arXiv:2406.07434v1`:

1. **Universal PBW Presentation of `REAlg3` (`main.tex:215–224`)**: specialization of
   `Matrix.isReflectionMatrix_fin_three_iff_pbw` to the generating reflection matrix `genMat3 q`
   and characterization of `R₀`-algebra homomorphisms out of `REAlg3 q`.
2. **All 36 Pyatov PBW Commutation Relations (`main.tex:225–269`)**: every displayed commutation
   relation in the six equation blocks of §2.1 stated in the exact factored algebraic form of the
   source text for any `3 × 3` reflection matrix `L` over any `R₀`-algebra `A`, incorporating the
   repaired signs and deformation exponents at `main.tex:252` and `main.tex:267`.
3. **Genuine-Carrier Errata Counterexamples (`main.tex:252` and `main.tex:267`)**: explicit
   `3 × 3` reflection matrices `errata252Matrix` and `errata267Matrix` over the quantum torus
   `QuantumTorus qTwo` (`q = 2` over `ℚ`) disproving the printed sign in `main.tex:252`
   (both on `errata252Matrix` and universally in `REAlg3 qTwo`) and disproving the undefined
   factor `a⁻¹` in `main.tex:267` across all natural unit interpretations `{a⁺, a⁻, 1}`.

All declarations in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_07434

/-! ### 1. Universal PBW Equivalence and All 36 Commutation Relations (`main.tex:225–269`) -/

section PBWCommutationRelations

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

/-- Universal generating matrix `genMat3 q` satisfies Pyatov's 36 PBW straightening relations. -/
theorem isPyatovPBW3_genMat3 (q : R₀ˣ) : (genMat3 q).IsPyatovPBW3 q :=
  (Matrix.isReflectionMatrix_fin_three_iff_pbw q (genMat3 q)).mp (isReflectionMatrix_genMat3 q)

/-- Universal PBW presentation property of `REAlg3 q`: a `3 × 3` matrix `L` over `A` is the image
of `genMat3 q` under an `R₀`-algebra homomorphism `REAlg3 q →ₐ[R₀] A` if and only if `L` satisfies
Pyatov's 36 PBW straightening relations. -/
theorem exists_algHom_genMat3_iff_isPyatovPBW3 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    (∃ φ : REAlg3 q →ₐ[R₀] A, φ.toRingHom.mapMatrix (genMat3 q) = L) ↔ L.IsPyatovPBW3 q := by
  rw [← Matrix.isReflectionMatrix_fin_three_iff_pbw]
  refine ⟨?_, fun hL ↦ ⟨ReflectionEquation.REAlgebra.lift L hL, by ext i j; simp⟩⟩
  rintro ⟨φ, rfl⟩
  exact (isReflectionMatrix_genMat3 q).map φ

section MatrixRelations

variable {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A}

/-! #### Group 1 (`main.tex:225–231`) -/

/-- Pairwise commutativity `lᵢ lⱼ = lⱼ lᵢ` of all diagonal entries of a `3 × 3` reflection
matrix. -/
theorem pbw_diag_comm (hL : L.IsReflectionMatrix q) (i j : Fin 3) :
    L i i * L j j = L j j * L i i := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  rcases hp.1 with ⟨h10, h20, h21⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact h10.symm
  · exact h20.symm
  · exact h10
  · rfl
  · exact h21.symm
  · exact h20
  · exact h21
  · rfl

/-- Commutativity `l₁ l₂ = l₂ l₁` of the first two diagonal entries. -/
theorem pbw_l1_l2 (hL : L.IsReflectionMatrix q) :
    entryL1 L * entryL2 L = entryL2 L * entryL1 L := by
  simpa only [entryL1_eq, entryL2_eq] using pbw_diag_comm hL 0 1

/-- Commutativity `l₁ l₃ = l₃ l₁` of the first and third diagonal entries. -/
theorem pbw_l1_l3 (hL : L.IsReflectionMatrix q) :
    entryL1 L * entryL3 L = entryL3 L * entryL1 L := by
  simpa only [entryL1_eq, entryL3_eq] using pbw_diag_comm hL 0 2

/-- Commutativity `l₂ l₃ = l₃ l₂` of the second and third diagonal entries. -/
theorem pbw_l2_l3 (hL : L.IsReflectionMatrix q) :
    entryL2 L * entryL3 L = entryL3 L * entryL2 L := by
  simpa only [entryL2_eq, entryL3_eq] using pbw_diag_comm hL 1 2

/-- Straightening relation `a⁺ l₁ = q² l₁ a⁺`. -/
theorem pbw_ap_l1 (hL : L.IsReflectionMatrix q) :
    entryAp L * entryL1 L = (q : R₀) ^ 2 • (entryL1 L * entryAp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryAp_eq, entryL1_eq] using hp.2.1.1

/-- Straightening relation `a⁺ l₂ = (l₂ - λ q⁻¹ l₁) a⁺`. -/
theorem pbw_ap_l2 (hL : L.IsReflectionMatrix q) :
    entryAp L * entryL2 L =
      (entryL2 L - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • entryL1 L) * entryAp L := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.1.2.1
  simp only [entryAp_eq, entryL2_eq, entryL1_eq, sub_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `a⁺ l₃ = l₃ a⁺`. -/
theorem pbw_ap_l3 (hL : L.IsReflectionMatrix q) :
    entryAp L * entryL3 L = entryL3 L * entryAp L := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryAp_eq, entryL3_eq] using hp.2.1.2.2.1

/-- Straightening relation `a⁻ l₁ = q⁻² l₁ a⁻`. -/
theorem pbw_am_l1 (hL : L.IsReflectionMatrix q) :
    entryAm L * entryL1 L = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (entryL1 L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryAm_eq, entryL1_eq] using hp.2.2.2.2.1.1

/-- Straightening relation `a⁻ l₂ = (l₂ + λ q⁻³ l₁) a⁻`. -/
theorem pbw_am_l2 (hL : L.IsReflectionMatrix q) :
    entryAm L * entryL2 L =
      (entryL2 L + (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 3) • entryL1 L) * entryAm L := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.1.2.1
  simp only [entryAm_eq, entryL2_eq, entryL1_eq, add_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `a⁻ l₃ = l₃ a⁻`. -/
theorem pbw_am_l3 (hL : L.IsReflectionMatrix q) :
    entryAm L * entryL3 L = entryL3 L * entryAm L := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryAm_eq, entryL3_eq] using hp.2.1.2.2.2.1

/-! #### Group 2 (`main.tex:234–239`) -/

/-- Straightening relation `b⁺ l₁ = l₁ b⁺`. -/
theorem pbw_bp_l1 (hL : L.IsReflectionMatrix q) :
    entryBp L * entryL1 L = entryL1 L * entryBp L := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryBp_eq, entryL1_eq] using hp.2.1.2.2.2.2.1

/-- Straightening relation `b⁺ l₂ = (q² l₂ - λ² l₁) b⁺ + λ c⁺ a⁻`. -/
theorem pbw_bp_l2 (hL : L.IsReflectionMatrix q) :
    entryBp L * entryL2 L =
      ((q : R₀) ^ 2 • entryL2 L - heckeLam q ^ 2 • entryL1 L) * entryBp L +
        heckeLam q • (entryCp L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.1.2.1
  simp only [entryBp_eq, entryL2_eq, entryL1_eq, entryCp_eq, entryAm_eq,
    sub_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `b⁺ l₃ = (l₃ - λ q⁻¹ l₂ + λ² q⁻² l₁) b⁺ - λ q⁻² c⁺ a⁻`. -/
theorem pbw_bp_l3 (hL : L.IsReflectionMatrix q) :
    entryBp L * entryL3 L =
      (entryL3 L - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • entryL2 L +
          (heckeLam q ^ 2 * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • entryL1 L) * entryBp L -
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • (entryCp L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.1.2.2.1
  simp only [entryBp_eq, entryL3_eq, entryL2_eq, entryL1_eq, entryCp_eq, entryAm_eq,
    add_mul, sub_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `b⁻ l₁ = l₁ b⁻`. -/
theorem pbw_bm_l1 (hL : L.IsReflectionMatrix q) :
    entryBm L * entryL1 L = entryL1 L * entryBm L := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryBm_eq, entryL1_eq] using hp.2.1.2.2.2.2.2

/-- Straightening relation `b⁻ l₂ = (q⁻² l₂ + λ² q⁻² l₁) b⁻ - λ q⁻² a⁺ c⁻`. -/
theorem pbw_bm_l2 (hL : L.IsReflectionMatrix q) :
    entryBm L * entryL2 L =
      (((q⁻¹ : R₀ˣ) : R₀) ^ 2 • entryL2 L +
          (heckeLam q ^ 2 * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • entryL1 L) * entryBm L -
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • (entryAp L * entryCm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.1.2.2.1
  simp only [entryBm_eq, entryL2_eq, entryL1_eq, entryAp_eq, entryCm_eq,
    add_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `b⁻ l₃ = (l₃ + λ q⁻³ l₂ - λ² q⁻⁴ l₁) b⁻ + λ q⁻⁴ a⁺ c⁻`. -/
theorem pbw_bm_l3 (hL : L.IsReflectionMatrix q) :
    entryBm L * entryL3 L =
      (entryL3 L + (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 3) • entryL2 L -
          (heckeLam q ^ 2 * ((q⁻¹ : R₀ˣ) : R₀) ^ 4) • entryL1 L) * entryBm L +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 4) • (entryAp L * entryCm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.1.2.2.2.1
  simp only [entryBm_eq, entryL3_eq, entryL2_eq, entryL1_eq, entryAp_eq, entryCm_eq,
    add_mul, sub_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-! #### Group 3 (`main.tex:242–247`) -/

/-- Straightening relation `c⁺ l₁ = q² l₁ c⁺`. -/
theorem pbw_cp_l1 (hL : L.IsReflectionMatrix q) :
    entryCp L * entryL1 L = (q : R₀) ^ 2 • (entryL1 L * entryCp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryCp_eq, entryL1_eq] using hp.2.2.2.1.1

/-- Straightening relation `c⁺ l₂ = (l₂ + λ² l₁) c⁺ + q λ a⁺ b⁺`. -/
theorem pbw_cp_l2 (hL : L.IsReflectionMatrix q) :
    entryCp L * entryL2 L =
      (entryL2 L + heckeLam q ^ 2 • entryL1 L) * entryCp L +
        ((q : R₀) * heckeLam q) • (entryAp L * entryBp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.1.2.1
  simp only [entryCp_eq, entryL2_eq, entryL1_eq, entryAp_eq, entryBp_eq,
    add_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `c⁺ l₃ = (l₃ - λ q⁻¹ l₁) c⁺ - λ q⁻¹ a⁺ b⁺`. -/
theorem pbw_cp_l3 (hL : L.IsReflectionMatrix q) :
    entryCp L * entryL3 L =
      (entryL3 L - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • entryL1 L) * entryCp L -
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryAp L * entryBp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.1.2.2.1
  simp only [entryCp_eq, entryL3_eq, entryL1_eq, entryAp_eq, entryBp_eq,
    sub_mul, smul_mul_assoc, ← heckeLam_def] at h ⊢
  exact h

/-- Straightening relation `c⁻ l₁ = q⁻² l₁ c⁻`. -/
theorem pbw_cm_l1 (hL : L.IsReflectionMatrix q) :
    entryCm L * entryL1 L = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (entryL1 L * entryCm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryCm_eq, entryL1_eq] using hp.2.2.2.2.2.1.1

/-- Straightening relation `c⁻ l₂ = (l₂ - λ² q⁻² l₁) c⁻ - q λ b⁻ a⁻`. -/
theorem pbw_cm_l2 (hL : L.IsReflectionMatrix q) :
    entryCm L * entryL2 L =
      (entryL2 L - (heckeLam q ^ 2 * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • entryL1 L) * entryCm L -
        ((q : R₀) * heckeLam q) • (entryBm L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.2.2.1
  simpa only [entryCm_eq, entryL2_eq, entryL1_eq, entryBm_eq, entryAm_eq, ← heckeLam_def] using h

/-- Straightening relation `c⁻ l₃ = (l₃ + λ q⁻³ l₁) c⁻ + λ q⁻¹ b⁻ a⁻`. -/
theorem pbw_cm_l3 (hL : L.IsReflectionMatrix q) :
    entryCm L * entryL3 L =
      (entryL3 L + (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 3) • entryL1 L) * entryCm L +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryBm L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.2.2.2.1
  simpa only [entryCm_eq, entryL3_eq, entryL1_eq, entryBm_eq, entryAm_eq, ← heckeLam_def] using h

/-! #### Group 4 (`main.tex:250–255`, with repaired sign at `main.tex:252`) -/

/-- Straightening relation `c⁺ a⁺ = q a⁺ c⁺`. -/
theorem pbw_cp_ap (hL : L.IsReflectionMatrix q) :
    entryCp L * entryAp L = (q : R₀) • (entryAp L * entryCp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryCp_eq, entryAp_eq] using hp.2.2.2.1.2.2.2.1

/-- Straightening relation `c⁺ b⁺ = q b⁺ c⁺`. -/
theorem pbw_cp_bp (hL : L.IsReflectionMatrix q) :
    entryCp L * entryBp L = (q : R₀) • (entryBp L * entryCp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryCp_eq, entryBp_eq] using hp.2.2.2.1.2.2.2.2

/-- Repaired superdiagonal commutation relation `b⁺ a⁺ = q a⁺ b⁺ + λ l₁ c⁺`. -/
theorem pbw_bp_ap (hL : L.IsReflectionMatrix q) :
    entryBp L * entryAp L =
      (q : R₀) • (entryAp L * entryBp L) + heckeLam q • (entryL1 L * entryCp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryBp_eq, entryAp_eq, entryL1_eq, entryCp_eq, ← heckeLam_def] using
    hp.2.2.1.2.2.2

/-- Straightening relation `a⁻ c⁻ = q c⁻ a⁻`. -/
theorem pbw_am_cm (hL : L.IsReflectionMatrix q) :
    entryAm L * entryCm L = (q : R₀) • (entryCm L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [entryAm_eq, entryCm_eq]
  calc L 1 0 * L 2 0
      = ((q : R₀) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 1 0 * L 2 0) := by
        rw [Units.mul_inv, one_smul]
    _ = (q : R₀) • (((q⁻¹ : R₀ˣ) : R₀) • (L 1 0 * L 2 0)) := by rw [smul_smul]
    _ = (q : R₀) • (L 2 0 * L 1 0) := by rw [← h]

/-- Straightening relation `b⁻ c⁻ = q c⁻ b⁻`. -/
theorem pbw_bm_cm (hL : L.IsReflectionMatrix q) :
    entryBm L * entryCm L = (q : R₀) • (entryCm L * entryBm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [entryBm_eq, entryCm_eq]
  calc L 2 1 * L 2 0
      = ((q : R₀) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 2 1 * L 2 0) := by
        rw [Units.mul_inv, one_smul]
    _ = (q : R₀) • (((q⁻¹ : R₀ˣ) : R₀) • (L 2 1 * L 2 0)) := by rw [smul_smul]
    _ = (q : R₀) • (L 2 0 * L 2 1) := by rw [← h]

/-- Straightening relation `a⁻ b⁻ = q b⁻ a⁻ + λ q⁻² l₁ c⁻`. -/
theorem pbw_am_bm (hL : L.IsReflectionMatrix q) :
    entryAm L * entryBm L =
      (q : R₀) • (entryBm L * entryAm L) +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • (entryL1 L * entryCm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.2.1
  have hq : (q : R₀) * ((q⁻¹ : R₀ˣ) : R₀) = 1 := Units.mul_inv q
  have hscalar :
      (q : R₀) * (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 3) =
        heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 2 := by
    linear_combination (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) * hq
  have hmul : (q : R₀) • (L 2 1 * L 1 0) =
      L 1 0 * L 2 1 - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 2) • (L 0 0 * L 2 0) := by
    rw [h, smul_sub, smul_smul, smul_smul, hq, one_smul, ← heckeLam_def, hscalar]
  simp only [entryAm_eq, entryBm_eq, entryL1_eq, entryCm_eq]
  rw [hmul, sub_add_cancel]

/-! #### Group 5 (`main.tex:258–263`) -/

/-- Straightening relation `a⁻ b⁺ = q⁻¹ b⁺ a⁻`. -/
theorem pbw_am_bp (hL : L.IsReflectionMatrix q) :
    entryAm L * entryBp L = ((q⁻¹ : R₀ˣ) : R₀) • (entryBp L * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryAm_eq, entryBp_eq] using hp.2.2.2.2.1.2.2.2.1

/-- Straightening relation `a⁻ c⁺ = q⁻¹ c⁺ a⁻ - λ q⁻¹ l₁ b⁺`. -/
theorem pbw_am_cp (hL : L.IsReflectionMatrix q) :
    entryAm L * entryCp L =
      ((q⁻¹ : R₀ˣ) : R₀) • (entryCp L * entryAm L) -
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryL1 L * entryBp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryAm_eq, entryCp_eq, entryL1_eq, entryBp_eq, ← heckeLam_def] using hp.2.2.1.1

/-- Straightening relation `b⁻ a⁺ = q⁻¹ a⁺ b⁻`. -/
theorem pbw_bm_ap (hL : L.IsReflectionMatrix q) :
    entryBm L * entryAp L = ((q⁻¹ : R₀ˣ) : R₀) • (entryAp L * entryBm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryBm_eq, entryAp_eq] using hp.2.2.2.2.1.2.2.2.2

/-- Straightening relation `b⁻ c⁺ = q c⁺ b⁻ - λ (l₃ - l₂ - q⁻² l₁) a⁺`. -/
theorem pbw_bm_cp (hL : L.IsReflectionMatrix q) :
    entryBm L * entryCp L =
      (q : R₀) • (entryCp L * entryBm L) -
        heckeLam q •
          ((entryL3 L - entryL2 L - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • entryL1 L) * entryAp L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.1
  simp only [entryBm_eq, entryCp_eq, entryL3_eq, entryL2_eq, entryL1_eq, entryAp_eq,
    sub_mul, smul_mul_assoc, smul_sub, smul_smul, ← heckeLam_def] at h ⊢
  rw [h]
  abel

/-- Straightening relation `c⁻ a⁺ = q⁻¹ a⁺ c⁻ - λ q⁻¹ l₁ b⁻`. -/
theorem pbw_cm_ap (hL : L.IsReflectionMatrix q) :
    entryCm L * entryAp L =
      ((q⁻¹ : R₀ˣ) : R₀) • (entryAp L * entryCm L) -
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryL1 L * entryBm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  simpa only [entryCm_eq, entryAp_eq, entryL1_eq, entryBm_eq, ← heckeLam_def] using
    hp.2.2.2.2.2.1.2.1

/-- Straightening relation `c⁻ b⁺ = q b⁺ c⁻ - λ (l₃ - l₂ - q⁻² l₁) a⁻`. -/
theorem pbw_cm_bp (hL : L.IsReflectionMatrix q) :
    entryCm L * entryBp L =
      (q : R₀) • (entryBp L * entryCm L) -
        heckeLam q •
          ((entryL3 L - entryL2 L - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • entryL1 L) * entryAm L) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [entryCm_eq, entryBp_eq, entryL3_eq, entryL2_eq, entryL1_eq, entryAm_eq,
    sub_mul, smul_mul_assoc, smul_sub, smul_smul, ← heckeLam_def] at h ⊢
  rw [h]
  abel

/-! #### Group 6 (`main.tex:266–268`, with repaired `q⁻¹` factor at `main.tex:267`) -/

/-- Straightening relation `a⁻ a⁺ = a⁺ a⁻ + λ q⁻¹ l₁ (l₁ - l₂)`. -/
theorem pbw_am_ap (hL : L.IsReflectionMatrix q) :
    entryAm L * entryAp L =
      entryAp L * entryAm L +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryL1 L * (entryL1 L - entryL2 L)) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.1.2.2.1
  simp only [entryAm_eq, entryAp_eq, entryL1_eq, entryL2_eq, mul_sub, ← heckeLam_def] at h ⊢
  exact h

/-- Repaired corner commutation relation `c⁻ c⁺ = c⁺ c⁻ + λ q⁻¹ a⁺ a⁻ + λ q⁻¹ l₁ (l₁ - l₃)`. -/
theorem pbw_cm_cp (hL : L.IsReflectionMatrix q) :
    entryCm L * entryCp L =
      entryCp L * entryCm L +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryAp L * entryAm L) +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryL1 L * (entryL1 L - entryL3 L)) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.1.2.2.2.2
  simp only [entryCm_eq, entryCp_eq, entryAp_eq, entryAm_eq, entryL1_eq, entryL3_eq,
    mul_sub, smul_sub, ← heckeLam_def] at h ⊢
  rw [h]
  abel

/-- Straightening relation
`b⁻ b⁺ = b⁺ b⁻ + λ q⁻³ a⁺ a⁻ - λ q⁻¹ c⁺ c⁻ + λ q⁻¹ (l₂ - λ q⁻¹ l₁)(l₂ - l₃)`. -/
theorem pbw_bm_bp (hL : L.IsReflectionMatrix q) :
    entryBm L * entryBp L =
      entryBp L * entryBm L +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀) ^ 3) • (entryAp L * entryAm L) -
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryCp L * entryCm L) +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) •
          ((entryL2 L - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • entryL1 L) *
            (entryL2 L - entryL3 L)) := by
  have hp := (Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL
  rw [Matrix.isPyatovPBW3_def] at hp
  have h := hp.2.2.2.2.2.2.1
  have hsc :
      (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) * (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) =
        heckeLam q ^ 2 * ((q⁻¹ : R₀ˣ) : R₀) ^ 2 := by ring
  simp only [entryBm_eq, entryBp_eq, entryAp_eq, entryAm_eq, entryCp_eq, entryCm_eq,
    entryL2_eq, entryL1_eq, entryL3_eq, sub_mul, mul_sub, smul_mul_assoc, smul_sub,
    smul_smul, hsc, ← heckeLam_def] at h ⊢
  rw [h]
  abel

end MatrixRelations

/-- Universal repaired superdiagonal commutation relation `b⁺ a⁺ = q a⁺ b⁺ + λ l₁ c⁺` on
`genMat3 q` in `REAlg3 q`. -/
theorem genMat3_pbw_bp_ap (q : R₀ˣ) :
    entryBp (genMat3 q) * entryAp (genMat3 q) =
      (q : R₀) • (entryAp (genMat3 q) * entryBp (genMat3 q)) +
        heckeLam q • (entryL1 (genMat3 q) * entryCp (genMat3 q)) :=
  pbw_bp_ap (isReflectionMatrix_genMat3 q)

/-- Universal repaired corner commutation relation
`c⁻ c⁺ = c⁺ c⁻ + λ q⁻¹ a⁺ a⁻ + λ q⁻¹ l₁ (l₁ - l₃)` on `genMat3 q` in `REAlg3 q`. -/
theorem genMat3_pbw_cm_cp (q : R₀ˣ) :
    entryCm (genMat3 q) * entryCp (genMat3 q) =
      entryCp (genMat3 q) * entryCm (genMat3 q) +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (entryAp (genMat3 q) * entryAm (genMat3 q)) +
        (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) •
          (entryL1 (genMat3 q) * (entryL1 (genMat3 q) - entryL3 (genMat3 q))) :=
  pbw_cm_cp (isReflectionMatrix_genMat3 q)

end PBWCommutationRelations

/-! ### 2. Genuine-Carrier Errata Counterexamples (`main.tex:252` and `main.tex:267`) -/

section ErrataCounterexamples

/-- Rational unit `q = 2` used for explicit quantum torus counterexamples. -/
abbrev qTwo : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)

private theorem qtTwo_basis_mul_basis (a₁ b₁ a₂ b₂ : ℤ) :
    (QuantumTorus.basis a₁ b₁ : QuantumTorus qTwo) * QuantumTorus.basis a₂ b₂ =
      ((2 : ℚ) ^ (b₁ * a₂)) • QuantumTorus.basis (a₁ + a₂) (b₁ + b₂) := by
  rw [QuantumTorus.basis_mul_basis]
  congr 1
  exact Units.val_zpow_eq_zpow_val qTwo (b₁ * a₂)

private theorem qtTwo_neg_basis (a b : ℤ) :
    -(QuantumTorus.basis a b : QuantumTorus qTwo) = (-1 : ℚ) • QuantumTorus.basis a b :=
  (neg_one_smul ℚ _).symm

private theorem val_qTwo_eq : (qTwo : ℚ) = 2 := by rfl

private theorem val_inv_qTwo_eq : ((qTwo⁻¹ : ℚˣ) : ℚ) = 2⁻¹ := by rfl

/-! #### Erratum 1 (`main.tex:252`): Printed Sign `- λ l₁ c⁺` vs. True `+ λ l₁ c⁺` -/

/-- Explicit `3 × 3` reflection matrix over `QuantumTorus qTwo` with nonzero `l₁ c⁺`, disproving
the printed sign `- λ l₁ c⁺` in the superdiagonal relation for `b⁺ a⁺`. -/
noncomputable def errata252Matrix : Matrix (Fin 3) (Fin 3) (QuantumTorus qTwo) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => QuantumTorus.basis 2 0
    | 0, 1 => QuantumTorus.basis 0 1
    | 0, 2 => QuantumTorus.basis (-1) 1
    | 1, 0 => (-(16⁻¹ : ℚ)) • QuantumTorus.basis 4 (-1)
    | 1, 1 => (-(4⁻¹ : ℚ)) • QuantumTorus.basis 2 0
    | 1, 2 => (-(2⁻¹ : ℚ)) • QuantumTorus.basis 1 0
    | _, _ => 0

theorem errata252Matrix_def :
    errata252Matrix = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => QuantumTorus.basis 2 0
      | 0, 1 => QuantumTorus.basis 0 1
      | 0, 2 => QuantumTorus.basis (-1) 1
      | 1, 0 => (-(16⁻¹ : ℚ)) • QuantumTorus.basis 4 (-1)
      | 1, 1 => (-(4⁻¹ : ℚ)) • QuantumTorus.basis 2 0
      | 1, 2 => (-(2⁻¹ : ℚ)) • QuantumTorus.basis 1 0
      | _, _ => 0 := by rfl

/-- `errata252Matrix` satisfies the quadratic Reflection Equation at `q = 2`. -/
theorem isReflectionMatrix_errata252Matrix : errata252Matrix.IsReflectionMatrix qTwo := by
  rw [Matrix.isReflectionMatrix_fin_three_iff_pbw, Matrix.isPyatovPBW3_def]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    simp only [errata252Matrix_def, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, val_qTwo_eq, val_inv_qTwo_eq, neg_smul, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, qtTwo_basis_mul_basis, smul_smul, smul_sub,
      mul_zero, zero_mul, add_zero, zero_add, zero_sub]
    norm_num)
  all_goals (
    simp only [smul_smul, qtTwo_neg_basis, ← add_smul, ← sub_smul, ← neg_smul]
    norm_num [one_smul, zero_smul])

/-- On `errata252Matrix`, the printed equation `b⁺ a⁺ = q a⁺ b⁺ - λ l₁ c⁺` is false: its `(1, 1)`
monomial coefficient is `-1 / 2` on the left-hand side and `-7 / 2` on the right-hand side. -/
theorem errata252_printed_sign_false_matrix :
    entryBp errata252Matrix * entryAp errata252Matrix ≠
      (2 : ℚ) • (entryAp errata252Matrix * entryBp errata252Matrix) -
        heckeLam qTwo • (entryL1 errata252Matrix * entryCp errata252Matrix) := by
  intro h
  have hc := congrArg (QuantumTorus.coeff 1 1) h
  simp only [entryBp_eq, entryAp_eq, entryL1_eq, entryCp_eq, errata252Matrix_def,
    Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    heckeLam_def, val_qTwo_eq, val_inv_qTwo_eq, smul_mul_assoc, mul_smul_comm,
    qtTwo_basis_mul_basis, map_sub, map_smul, QuantumTorus.coeff_basis,
    smul_eq_mul] at hc
  norm_num at hc

/-- In the universal Reflection Equation algebra `REAlg3 qTwo` at `q = 2`, the printed equation
`b⁺ a⁺ = q a⁺ b⁺ - λ l₁ c⁺` is false. -/
theorem errata252_printed_sign_false_universal :
    entryBp (genMat3 qTwo) * entryAp (genMat3 qTwo) ≠
      (2 : ℚ) • (entryAp (genMat3 qTwo) * entryBp (genMat3 qTwo)) -
        heckeLam qTwo • (entryL1 (genMat3 qTwo) * entryCp (genMat3 qTwo)) := by
  intro h
  let φ := ReflectionEquation.REAlgebra.lift errata252Matrix isReflectionMatrix_errata252Matrix
  have hφ := congrArg φ h
  simp only [entryBp_eq, entryAp_eq, entryL1_eq, entryCp_eq, genMat3_apply,
    map_mul, map_sub, map_smul, ReflectionEquation.REAlgebra.lift_gen, φ] at hφ
  refine errata252_printed_sign_false_matrix ?_
  simpa only [entryBp_eq, entryAp_eq, entryL1_eq, entryCp_eq] using hφ

/-! #### Erratum 2 (`main.tex:267`): Printed Undefined `a⁻¹` vs. True `q⁻¹` -/

/-- Explicit `3 × 3` reflection matrix over `QuantumTorus qTwo` whose `(0, 1)` entry `a⁺` and
`(1, 0)` entry `a⁻` are both units, disproving the undefined factor `a⁻¹` in `c⁻ c⁺`. -/
noncomputable def errata267Matrix : Matrix (Fin 3) (Fin 3) (QuantumTorus qTwo) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => QuantumTorus.basis 2 0
    | 0, 1 => QuantumTorus.basis 0 1
    | 1, 0 => (-(16⁻¹ : ℚ)) • QuantumTorus.basis 4 (-1)
    | 1, 1 => (-(4⁻¹ : ℚ)) • QuantumTorus.basis 2 0
    | _, _ => 0

theorem errata267Matrix_def :
    errata267Matrix = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => QuantumTorus.basis 2 0
      | 0, 1 => QuantumTorus.basis 0 1
      | 1, 0 => (-(16⁻¹ : ℚ)) • QuantumTorus.basis 4 (-1)
      | 1, 1 => (-(4⁻¹ : ℚ)) • QuantumTorus.basis 2 0
      | _, _ => 0 := by rfl

/-- `errata267Matrix` satisfies the quadratic Reflection Equation at `q = 2`. -/
theorem isReflectionMatrix_errata267Matrix : errata267Matrix.IsReflectionMatrix qTwo := by
  rw [Matrix.isReflectionMatrix_fin_three_iff_pbw, Matrix.isPyatovPBW3_def]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    simp only [errata267Matrix_def, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, val_qTwo_eq, val_inv_qTwo_eq, neg_smul, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, qtTwo_basis_mul_basis, smul_smul, smul_sub,
      mul_zero, zero_mul, add_zero, zero_add, zero_sub]
    norm_num)
  all_goals (
    simp only [smul_smul, qtTwo_neg_basis, ← add_smul, ← sub_smul, ← neg_smul]
    norm_num [one_smul, zero_smul])

/-- Explicit unit in `(QuantumTorus qTwo)ˣ` with value `entryAp errata267Matrix`. -/
noncomputable def errata267UnitAp : (QuantumTorus qTwo)ˣ :=
  QuantumTorus.basisUnit 0 1

@[simp]
theorem val_errata267UnitAp :
    ((errata267UnitAp : (QuantumTorus qTwo)ˣ) : QuantumTorus qTwo) =
      entryAp errata267Matrix := by
  rw [errata267UnitAp, QuantumTorus.val_basisUnit, entryAp_eq, errata267Matrix_def]
  rfl

@[simp]
theorem val_inv_errata267UnitAp :
    (((errata267UnitAp⁻¹ : (QuantumTorus qTwo)ˣ)) : QuantumTorus qTwo) =
      QuantumTorus.basis 0 (-1) := by
  rw [errata267UnitAp, QuantumTorus.val_inv_basisUnit]
  simp

/-- Explicit unit in `(QuantumTorus qTwo)ˣ` with value `entryAm errata267Matrix`. -/
noncomputable def errata267UnitAm : (QuantumTorus qTwo)ˣ where
  val := (-(16⁻¹ : ℚ)) • QuantumTorus.basis 4 (-1)
  inv := (-1 : ℚ) • QuantumTorus.basis (-4) 1
  val_inv := by
    rw [smul_mul_assoc, mul_smul_comm, qtTwo_basis_mul_basis, smul_smul, smul_smul]
    norm_num [QuantumTorus.basis_zero_zero, one_smul]
  inv_val := by
    rw [smul_mul_assoc, mul_smul_comm, qtTwo_basis_mul_basis, smul_smul, smul_smul]
    norm_num [QuantumTorus.basis_zero_zero, one_smul]

@[simp]
theorem val_errata267UnitAm :
    ((errata267UnitAm : (QuantumTorus qTwo)ˣ) : QuantumTorus qTwo) =
      entryAm errata267Matrix := by
  rw [entryAm_eq, errata267Matrix_def]
  rfl

@[simp]
theorem val_inv_errata267UnitAm :
    (((errata267UnitAm⁻¹ : (QuantumTorus qTwo)ˣ)) : QuantumTorus qTwo) =
      (-1 : ℚ) • QuantumTorus.basis (-4) 1 := by rfl

/-- The `(0, 1)` entry `a⁺` of `errata267Matrix` is a unit in `QuantumTorus qTwo`. -/
theorem isUnit_entryAp_errata267Matrix : IsUnit (entryAp errata267Matrix) :=
  ⟨errata267UnitAp, val_errata267UnitAp⟩

/-- The `(1, 0)` entry `a⁻` of `errata267Matrix` is a unit in `QuantumTorus qTwo`. -/
theorem isUnit_entryAm_errata267Matrix : IsUnit (entryAm errata267Matrix) :=
  ⟨errata267UnitAm, val_errata267UnitAm⟩

/-- On `errata267Matrix`, where both `a⁺` and `a⁻` are units in `QuantumTorus qTwo`, replacing the
undefined factor `a⁻¹` in the printed relation `c⁻ c⁺ = c⁺ c⁻ + λ a⁻¹ a⁺ a⁻ + λ q⁻¹ l₁ (l₁ - l₃)`
by the inverse of any unit `u ∈ {a⁺, a⁻, 1}` yields a false equality. -/
theorem errata267_undefined_a_false :
    ∀ u ∈ ({errata267UnitAp, errata267UnitAm, 1} : Set (QuantumTorus qTwo)ˣ),
      entryCm errata267Matrix * entryCp errata267Matrix ≠
        entryCp errata267Matrix * entryCm errata267Matrix +
          heckeLam qTwo •
            (((u⁻¹ : (QuantumTorus qTwo)ˣ) : QuantumTorus qTwo) *
              entryAp errata267Matrix * entryAm errata267Matrix) +
          (heckeLam qTwo * (2⁻¹ : ℚ)) •
            (entryL1 errata267Matrix *
              (entryL1 errata267Matrix - entryL3 errata267Matrix)) := by
  rintro u (rfl | rfl | rfl) h
  · have hc := congrArg (QuantumTorus.coeff 4 0) h
    simp only [val_inv_errata267UnitAp, entryCm_eq, entryCp_eq, entryAp_eq, entryAm_eq,
      entryL1_eq, entryL3_eq, errata267Matrix_def, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, heckeLam_def, val_qTwo_eq, val_inv_qTwo_eq,
      sub_zero, mul_zero, zero_add, smul_mul_assoc, mul_smul_comm, qtTwo_basis_mul_basis,
      smul_smul, map_zero, map_add, map_smul, QuantumTorus.coeff_basis, smul_eq_mul] at hc
    norm_num at hc
  · have hc := congrArg (QuantumTorus.coeff 4 0) h
    simp only [val_inv_errata267UnitAm, entryCm_eq, entryCp_eq, entryAp_eq, entryAm_eq,
      entryL1_eq, entryL3_eq, errata267Matrix_def, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, heckeLam_def, val_qTwo_eq, val_inv_qTwo_eq,
      sub_zero, mul_zero, zero_add, smul_mul_assoc, mul_smul_comm, qtTwo_basis_mul_basis,
      smul_smul, map_zero, map_add, map_smul, QuantumTorus.coeff_basis, smul_eq_mul] at hc
    norm_num at hc
  · have hc := congrArg (QuantumTorus.coeff 4 0) h
    simp only [inv_one, Units.val_one, one_mul, entryCm_eq, entryCp_eq, entryAp_eq,
      entryAm_eq, entryL1_eq, entryL3_eq, errata267Matrix_def, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, heckeLam_def, val_qTwo_eq, val_inv_qTwo_eq,
      sub_zero, mul_zero, zero_add, mul_smul_comm, qtTwo_basis_mul_basis,
      map_zero, map_add, map_smul, QuantumTorus.coeff_basis, smul_eq_mul] at hc
    norm_num at hc

/-- In the universal Reflection Equation algebra `REAlg3 qTwo` at `q = 2`, omitting the `q⁻¹`
factor on `a⁺ a⁻` in `c⁻ c⁺ = c⁺ c⁻ + λ q⁻¹ a⁺ a⁻ + λ q⁻¹ l₁ (l₁ - l₃)` yields a false
equality. -/
theorem errata267_omitted_qInv_false_universal :
    entryCm (genMat3 qTwo) * entryCp (genMat3 qTwo) ≠
      entryCp (genMat3 qTwo) * entryCm (genMat3 qTwo) +
        heckeLam qTwo • (entryAp (genMat3 qTwo) * entryAm (genMat3 qTwo)) +
        (heckeLam qTwo * ((qTwo⁻¹ : ℚˣ) : ℚ)) •
          (entryL1 (genMat3 qTwo) * (entryL1 (genMat3 qTwo) - entryL3 (genMat3 qTwo))) := by
  intro h
  let φ := ReflectionEquation.REAlgebra.lift errata267Matrix isReflectionMatrix_errata267Matrix
  have hφ := congrArg φ h
  simp only [entryCm_eq, entryCp_eq, entryAp_eq, entryAm_eq, entryL1_eq, entryL3_eq,
    genMat3_apply, map_mul, map_add, map_sub, map_smul,
    ReflectionEquation.REAlgebra.lift_gen, val_inv_qTwo_eq, φ] at hφ
  refine errata267_undefined_a_false 1 (by simp) ?_
  simpa only [inv_one, Units.val_one, one_mul, entryCm_eq, entryCp_eq, entryAp_eq,
    entryAm_eq, entryL1_eq, entryL3_eq] using hφ

end ErrataCounterexamples

end Papers.arxiv_2406_07434
