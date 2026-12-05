module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.QuantumCode.Stabilizer
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_21118.ApproximateDegenerate
public import Papers.arxiv_2412_21118.ConcreteCodes

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rotated Surface Code `4`-ADD Analysis, Counterexamples, and Repaired Witnesses

This module formalizes the `[[9, 1, 3]]` rotated surface code `4`-ADD generator-sum comparison,
decision-reversal counterexample at `ε = 1 / 200`, depolarizing weight-enumerator ratio witness,
and disjoint-pair `[[4, 2, 1]]` repaired witness for `arXiv:2412.21118v4`
(`BPOSD_TIT_v4.4.tex`) under standard Lean axioms.

## Main declarations

* `rotatedSurface9Weight4NonGen`, `rotatedSurface9Weight4NonGen_spec`: weight-4 non-generator
  stabilizer `X_0 X_2 X_3 X_4` on the `[[9, 1, 3]]` rotated surface code.
* `generatorADDScore_lt_deltaADDScore_four`, `rotatedSurface9_fourADD_vs_generatorADD_reversal`:
  strict undercounting of `generatorADDScore` relative to `deltaADDScore Q 4` and decision reversal
  at `ε = 1 / 200`.
* `disjointPairFourQubitCSSCode`, `disjointPairFourQubitCode_generatorADD_eq_deltaADD`: non-vacuous
  repaired witness where `generatorADDScore = deltaADDScore Q 2`.
* `rotatedSurface9_weightEnum_ratio_lt`: exact depolarizing weight-enumerator scaling at
  `ε / (3 * (1 - ε))` vs. `ε / (1 - ε)`.

## Source correspondence (`arXiv:2412.21118v4`, `BPOSD_TIT_v4.4.tex`)

*  (Section 5, L1202–1207): `rotatedSurface9Weight4NonGen`,
  `rotatedSurface9Weight4NonGen_spec`, `generatorADDScore_lt_deltaADDScore_four`,
  `rotatedSurface9_fourADD_vs_generatorADD_reversal`,
  `disjointPairFourQubitCode_generatorADD_eq_deltaADD`, `rotatedSurface9_weightEnum_ratio_lt`.

## Implementation notes

See `Papers/arxiv_2412_21118/README.md` (`## Formalization Notes`) for the collegial summary of the
two  statement observations formalized here: (1) `X_0 X_1 X_3 X_4 + X_1 X_2`
gives a weight-4 non-generator stabilizer on the `[[9, 1, 3]]` rotated surface code, making
`generatorADDScore < deltaADDScore 4` and reversing the argmax at `ε = 1 / 200`; (2) `(1 - ε) ^ n`
scaling evaluates `cosetGeneratorWeightEnum` at `ε / (3 * (1 - ε))`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_vec_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 :=
  funext fun x ↦ zmod2_add_self (u x)

private theorem zmod2_vec_add_cancel_left {α : Type*} (u v : α → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

/-! ### Rotated Surface Code `4`-ADD Counterexamples and Repaired Witness -/

/-- Weight-4 non-generator stabilizer `X_0 X_2 X_3 X_4` of `rotatedSurface9Code`. -/
def rotatedSurface9Weight4NonGen : Fin 9 ⊕ Fin 9 → ZMod 2 :=
  rotatedSurface9Code.checkMatrix.row (Sum.inl 0) + rotatedSurface9Code.checkMatrix.row (Sum.inl 2)

/-- `rotatedSurface9Weight4NonGen` is a weight-4 stabilizer distinct from `0` and all rows. -/
theorem rotatedSurface9Weight4NonGen_spec :
    rotatedSurface9Weight4NonGen ∈ rotatedSurface9Code.stabilizerSpace ∧
      QuantumCode.symplecticWeight rotatedSurface9Weight4NonGen = 4 ∧
      rotatedSurface9Weight4NonGen ≠ 0 ∧
      ∀ r : Fin 4 ⊕ Fin 4,
        rotatedSurface9Code.checkMatrix.row r ≠ rotatedSurface9Weight4NonGen := by
  have hWt : QuantumCode.symplecticWeight rotatedSurface9Weight4NonGen = 4 := by
    rw [rotatedSurface9Weight4NonGen, rotatedSurface9Code_checkMatrix,
      QuantumCode.symplecticWeight_def]
    decide
  refine ⟨rotatedSurface9Code.stabilizerSpace.add_mem (row_mem_stabilizerSpace _ (Sum.inl 0))
      (row_mem_stabilizerSpace _ (Sum.inl 2)), hWt,
    QuantumCode.symplecticWeight_pos_iff.mp (by omega), fun r ↦ by
      rw [rotatedSurface9Weight4NonGen, rotatedSurface9Code_checkMatrix]
      rcases r with a | a <;> fin_cases a <;> decide⟩

private theorem rotatedSurface9_rows_ne_zero (r : Fin 4 ⊕ Fin 4) :
    rotatedSurface9Code.checkMatrix.row r ≠ 0 := by
  rw [rotatedSurface9Code_checkMatrix]; rcases r with a | a <;> fin_cases a <;> decide

/-- For all `0 < ε < 1` and every `eHat`, `generatorADDScore` is strictly below `4`-ADD. -/
theorem generatorADDScore_lt_deltaADDScore_four {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (eHat : Fin 9 ⊕ Fin 9 → ZMod 2) :
    generatorADDScore rotatedSurface9Code (depolarizingProb ε) eHat <
      deltaADDScore rotatedSurface9Code 4 (depolarizingProb ε) eHat := by
  classical
  let G : Finset (Fin 9 ⊕ Fin 9 → ZMod 2) :=
    insert 0 (Finset.univ.image rotatedSurface9Code.checkMatrix.row)
  have hInj : Function.Injective rotatedSurface9Code.checkMatrix.row := fun r₁ r₂ h ↦ by
    rw [rotatedSurface9Code_checkMatrix] at h; rcases r₁ with a | a <;> rcases r₂ with b | b <;>
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hsumG : ∑ g ∈ G, depolarizingProb ε (eHat + g) =
      generatorADDScore rotatedSurface9Code (depolarizingProb ε) eHat := by
    rw [generatorADDScore_def, Finset.sum_insert (by simpa [not_exists] using
      rotatedSurface9_rows_ne_zero), add_zero, Finset.sum_image fun _ _ _ _ h ↦ hInj h]
  have hsub : G ⊆ stabilizerBall rotatedSurface9Code 4 := fun g hg ↦ by
    rcases Finset.mem_insert.mp hg with rfl | hImg
    · exact zero_mem_stabilizerBall rotatedSurface9Code 4
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hImg
      refine (mem_stabilizerBall_iff _ _).mpr ⟨row_mem_stabilizerSpace _ r, ?_⟩
      rw [rotatedSurface9Code_checkMatrix,
        QuantumCode.symplecticWeight_def]; rcases r with a | a <;>
        fin_cases a <;> decide
  rcases rotatedSurface9Weight4NonGen_spec with ⟨hMem, hWt, hNe0, hNotRow⟩
  rw [← hsumG, deltaADDScore_def]
  exact Finset.sum_lt_sum_of_subset hsub ((mem_stabilizerBall_iff _ _).mpr ⟨hMem, by omega⟩)
    (fun hg ↦ by rcases Finset.mem_insert.mp hg with h0 | hImg; exacts [hNe0 h0,
      let ⟨r, _, hr⟩ := Finset.mem_image.mp hImg; hNotRow r hr])
    (depolarizingProb_pos h0 h1 _) (fun _ _ _ ↦ depolarizingProb_nonneg h0.le h1.le _)

private theorem rotatedSurface9_e1_add_row_weight_ge_three (r : Fin 4 ⊕ Fin 4) :
    3 ≤ QuantumCode.symplecticWeight
      ((Pi.single (Sum.inl 0) (1 : ZMod 2) +
        ((Matrix.fromBlocks rotatedSurface9CheckX 0 0 rotatedSurface9CheckZ).row (Sum.inl 0) +
          (Matrix.fromBlocks rotatedSurface9CheckX 0 0 rotatedSurface9CheckZ).row (Sum.inl 2))) +
        (Matrix.fromBlocks rotatedSurface9CheckX 0 0 rotatedSurface9CheckZ).row r) := by
  rw [QuantumCode.symplecticWeight_def]
  rcases r with a | a <;> fin_cases a <;> decide

/-- Decision reversal at `ε = 1 / 200` on `rotatedSurface9Code` between `4`-ADD and
`generatorADDScore` for error `X_0`, degenerate `e₁ = X_2 X_3 X_4`, and logical `e₂ = X_3 X_6`. -/
theorem rotatedSurface9_fourADD_vs_generatorADD_reversal :
    let eTrue : Fin 9 ⊕ Fin 9 → ZMod 2 := Pi.single (Sum.inl 0) 1
    let e₁ : Fin 9 ⊕ Fin 9 → ZMod 2 := eTrue + rotatedSurface9Weight4NonGen
    let e₂ : Fin 9 ⊕ Fin 9 → ZMod 2 := eTrue + rotatedSurface9LogicalMatrix.row 0
    IsValidEstimate rotatedSurface9Code (rotatedSurface9Code.syndrome eTrue) e₁ ∧
      IsValidEstimate rotatedSurface9Code (rotatedSurface9Code.syndrome eTrue) e₂ ∧
      ¬ IsLogicalError rotatedSurface9Code rotatedSurface9LogicalMatrix eTrue e₁ ∧
      IsLogicalError rotatedSurface9Code rotatedSurface9LogicalMatrix eTrue e₂ ∧
      deltaADDScore rotatedSurface9Code 4 (depolarizingProb (1 / 200)) e₂ <
        deltaADDScore rotatedSurface9Code 4 (depolarizingProb (1 / 200)) e₁ ∧
      generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) e₁ <
        generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) e₂ := by
  intro eTrue e₁ e₂
  rcases rotatedSurface9Weight4NonGen_spec with ⟨hW4Mem, hW4Wt, -, -⟩
  rcases rotatedSurface9_xBar_mem_and_notMem with ⟨hxBarN, hxBarNotS⟩
  have hDeg₁ := (rotatedSurface9Code.isDegenerate_def eTrue e₁).mpr
    (by simpa [e₁, zmod2_vec_add_cancel_left] using hW4Mem)
  have hVal₁ := (isValidEstimate_syndrome_iff rotatedSurface9Code eTrue e₁).mpr
    (rotatedSurface9Code.stabilizerSpace_le_normalizerSpace
      ((rotatedSurface9Code.isDegenerate_def _ _).mp hDeg₁))
  have hVal₂ := (isValidEstimate_syndrome_iff rotatedSurface9Code eTrue e₂).mpr
    (by simpa [e₂, zmod2_vec_add_cancel_left] using hxBarN)
  have hLog₂ : IsLogicalError rotatedSurface9Code rotatedSurface9LogicalMatrix eTrue e₂ := by
    rw [isLogicalError_iff_not_mem_stabilizerSpace rotatedSurface9Code_isLogicalMatrix]
    simpa [e₂, zmod2_vec_add_cancel_left] using hxBarNotS
  have he₂Wt : QuantumCode.symplecticWeight e₂ = 2 := by
    rw [QuantumCode.symplecticWeight_def]; dsimp only [e₂, eTrue]; decide
  have he₁_eq : e₁ = Pi.single (Sum.inl 0) 1 +
      ((Matrix.fromBlocks rotatedSurface9CheckX 0 0 rotatedSurface9CheckZ).row (Sum.inl 0) +
        (Matrix.fromBlocks rotatedSurface9CheckX 0 0 rotatedSurface9CheckZ).row (Sum.inl 2)) := by
    simp [e₁, eTrue, rotatedSurface9Weight4NonGen, rotatedSurface9Code_checkMatrix]
  have he₁Wt : QuantumCode.symplecticWeight e₁ = 3 := by
    rw [he₁_eq, QuantumCode.symplecticWeight_def]; decide
  have hBallCard : (stabilizerBall rotatedSurface9Code 4).card ≤ 256 := by
    classical
    exact (Finset.card_le_card (t := Finset.univ.image (· ᵥ* rotatedSurface9Code.checkMatrix))
      fun g hg ↦
        let ⟨a, ha⟩ := (QuantumCode.StabilizerCode.mem_stabilizerSpace_iff _).mp
          ((mem_stabilizerBall_iff _ _).mp hg).1
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩).trans
          (Finset.card_image_le.trans (by simp))
  have hDeltaLt : deltaADDScore rotatedSurface9Code 4 (depolarizingProb (1 / 200)) e₂ <
      deltaADDScore rotatedSurface9Code 4 (depolarizingProb (1 / 200)) e₁ := by
    have hLower : depolarizingProb (1 / 200) eTrue ≤
        deltaADDScore rotatedSurface9Code 4 (depolarizingProb (1 / 200)) e₁ := by
      rw [deltaADDScore_def, ← show e₁ + rotatedSurface9Weight4NonGen = eTrue by
        simp [e₁, add_assoc, zmod2_vec_add_self]]
      exact Finset.single_le_sum (fun _ _ ↦ depolarizingProb_nonneg (by norm_num) (by norm_num) _)
        ((mem_stabilizerBall_iff _ _).mpr ⟨hW4Mem, by omega⟩)
    have hUpper : deltaADDScore rotatedSurface9Code 4 (depolarizingProb (1 / 200)) e₂ ≤
        256 * depolarizingProb (1 / 200) e₂ := by
      rw [deltaADDScore_def]
      refine (Finset.sum_le_card_nsmul _ _ (depolarizingProb (1 / 200) e₂) fun g hg ↦ ?_).trans ?_
      · rw [depolarizingProb_le_iff_symplecticWeight_le (by norm_num) (by norm_num), he₂Wt]
        have hgS := ((mem_stabilizerBall_iff _ _).mp hg).1
        have hGe3 := rotatedSurface9Code.minDist_le (rotatedSurface9Code.normalizerSpace.add_mem
          hxBarN (rotatedSurface9Code.stabilizerSpace_le_normalizerSpace hgS)) (fun hS ↦ hxBarNotS
          (by simpa [add_assoc, zmod2_vec_add_self] using
            rotatedSurface9Code.stabilizerSpace.add_mem hS hgS))
        have hTri := QuantumCode.symplecticWeight_add_le eTrue (e₂ + g)
        rw [rotatedSurface9Code_minDist] at hGe3
        rw [← show rotatedSurface9LogicalMatrix.row 0 + g = eTrue + (e₂ + g) by
          simp [e₂, ← add_assoc, zmod2_vec_add_self],
            QuantumCode.symplecticWeight_single_inl] at hTri
        omega
      · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBallCard)
          (depolarizingProb_nonneg (by norm_num) (by norm_num) _)
    have hNum : 256 * depolarizingProb (1 / 200) e₂ < depolarizingProb (1 / 200) eTrue := by
      rw [depolarizingProb_def, depolarizingProb_def, he₂Wt,
        QuantumCode.symplecticWeight_single_inl,
        Fintype.card_fin]; norm_num
    linarith
  have hGenLt : generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) e₁ <
      generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) e₂ := by
    have hLower₂ : depolarizingProb (1 / 200) e₂ ≤
        generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) e₂ := by
      rw [generatorADDScore_def]; linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
        depolarizingProb_nonneg (ε := 1 / 200) (by norm_num) (by norm_num)
          (e₂ + rotatedSurface9Code.checkMatrix.row r)]
    have hSumLe : ∑ r : Fin 4 ⊕ Fin 4,
          depolarizingProb (1 / 200) (e₁ + rotatedSurface9Code.checkMatrix.row r) ≤
        8 * depolarizingProb (1 / 200) e₁ := by
      refine (Finset.sum_le_card_nsmul _ _ (depolarizingProb (1 / 200) e₁) fun r _ ↦ ?_).trans
        (by simp [nsmul_eq_mul])
      rw [depolarizingProb_le_iff_symplecticWeight_le (by norm_num) (by norm_num), he₁Wt, he₁_eq,
        rotatedSurface9Code_checkMatrix]
      exact rotatedSurface9_e1_add_row_weight_ge_three r
    have hNum : 9 * depolarizingProb (1 / 200) e₁ < depolarizingProb (1 / 200) e₂ := by
      rw [depolarizingProb_def, depolarizingProb_def, he₁Wt, he₂Wt, Fintype.card_fin]; norm_num
    rw [generatorADDScore_def]; linarith
  exact ⟨hVal₁, hVal₂, not_isLogicalError_of_isDegenerate rotatedSurface9Code_isLogicalMatrix hDeg₁,
    hLog₂, hDeltaLt, hGenLt⟩

/-- Four-qubit CSS code with disjoint weight-2 generators `X_0 X_1` and `Z_2 Z_3`. -/
def disjointPairFourQubitCSSCode : TauCeti.CSSCode (ZMod 2) (Fin 4) (Fin 1) (Fin 1) where
  checkX := Matrix.of fun _ c ↦ if c = 0 ∨ c = 1 then 1 else 0
  checkZ := Matrix.of fun _ c ↦ if c = 2 ∨ c = 3 then 1 else 0
  comm := by decide

/-- Repaired non-vacuous witness for `generatorADDScore_eq_deltaADDScore` at `δ = 2` on the
four-qubit stabilizer code with disjoint weight-2 generators `X_0 X_1` and `Z_2 Z_3`. -/
theorem disjointPairFourQubitCode_generatorADD_eq_deltaADD
    (prob : (Fin 4 ⊕ Fin 4 → ZMod 2) → ℝ) (eHat : Fin 4 ⊕ Fin 4 → ZMod 2) :
    let Q := QuantumCode.StabilizerCode.ofCSSCode disjointPairFourQubitCSSCode
    generatorADDScore Q prob eHat = deltaADDScore Q 2 prob eHat := by
  intro Q; apply generatorADDScore_eq_deltaADDScore prob
  · intro r₁ r₂ h; rw [QuantumCode.StabilizerCode.ofCSSCode_checkMatrix] at h
    rcases r₁ with a | a <;> rcases r₂ with b | b <;> fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd h (by decide)
  · intro r; rw [QuantumCode.StabilizerCode.ofCSSCode_checkMatrix]
    rcases r with a | a <;> fin_cases a <;> decide
  · intro r; rw [QuantumCode.StabilizerCode.ofCSSCode_checkMatrix, QuantumCode.symplecticWeight_def]
    rcases r with a | a <;> fin_cases a <;> decide
  · intro g hgS hgWt; rw [QuantumCode.StabilizerCode.mem_stabilizerSpace_iff,
      QuantumCode.StabilizerCode.ofCSSCode_checkMatrix] at hgS
    rw [QuantumCode.symplecticWeight_def] at hgWt; obtain ⟨a, rfl⟩ := hgS
    let M := Matrix.fromBlocks disjointPairFourQubitCSSCode.checkX 0 0
      disjointPairFourQubitCSSCode.checkZ
    have h4 : ∀ a : Fin 1 ⊕ Fin 1 → ZMod 2, (Finset.univ.filter fun i : Fin 4 ↦
        (a ᵥ* M) (Sum.inl i) ≠ 0 ∨ (a ᵥ* M) (Sum.inr i) ≠ 0).card ≤ 2 →
        a ᵥ* M = 0 ∨ ∃ r : Fin 1 ⊕ Fin 1, M.row r = a ᵥ* M := by decide
    simpa [Q, M, QuantumCode.StabilizerCode.ofCSSCode_checkMatrix] using h4 a hgWt

/-- Strict discrepancy between the true depolarizing weight-enumerator ratio `ε / (3 * (1 - ε))`
and the unscaled ratio `ε / (1 - ε)` at `ε = 1 / 200` and `eHat = 0` on `rotatedSurface9Code`. -/
theorem rotatedSurface9_weightEnum_ratio_lt :
    generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) 0 = (1 - (1 / 200 : ℝ)) ^ 9 *
        cosetGeneratorWeightEnum rotatedSurface9Code 0 ((1 / 200 : ℝ) / (3 * (1 - 1 / 200))) ∧
    generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) 0 < (1 - (1 / 200 : ℝ)) ^ 9 *
        cosetGeneratorWeightEnum rotatedSurface9Code 0 ((1 / 200 : ℝ) / (1 - 1 / 200)) := by
  have hEq : generatorADDScore rotatedSurface9Code (depolarizingProb (1 / 200)) 0 =
      (1 - (1 / 200 : ℝ)) ^ 9 *
        cosetGeneratorWeightEnum rotatedSurface9Code 0 ((1 / 200 : ℝ) / (3 * (1 - 1 / 200))) := by
    simpa [Fintype.card_fin] using
      generatorADDScore_depolarizing_eq rotatedSurface9Code (ε := 1 / 200) (by norm_num) 0
  refine ⟨hEq, ?_⟩; rw [hEq]; apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [cosetGeneratorWeightEnum_def, cosetGeneratorWeightEnum_def, QuantumCode.symplecticWeight_zero,
    pow_zero, pow_zero]
  have hSumLt : ∑ r : Fin 4 ⊕ Fin 4, ((1 / 200 : ℝ) / (3 * (1 - 1 / 200))) ^
        QuantumCode.symplecticWeight (0 + rotatedSurface9Code.checkMatrix.row r) <
      ∑ r : Fin 4 ⊕ Fin 4, ((1 / 200 : ℝ) / (1 - 1 / 200)) ^
        QuantumCode.symplecticWeight (0 + rotatedSurface9Code.checkMatrix.row r) := by
    refine Finset.sum_lt_sum_of_nonempty (⟨Sum.inl 0, Finset.mem_univ _⟩) fun r _ ↦ ?_
    rw [zero_add]; exact pow_lt_pow_left₀ (by norm_num) (by positivity)
      (QuantumCode.symplecticWeight_pos_iff.mpr (rotatedSurface9_rows_ne_zero r)).ne'
  linarith

end Papers.arxiv_2412_21118
