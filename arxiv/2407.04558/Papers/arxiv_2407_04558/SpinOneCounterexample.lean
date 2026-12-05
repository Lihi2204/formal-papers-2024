module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Langrenez, Stephan De Bièvre,
   David R. M. Arvidsson-Shukur, "Convex roofs witnessing Kirkwood-Dirac nonpositivity",
   arXiv:2407.04558 (v1), https://arxiv.org/abs/2407.04558v1, DOI:
   https://doi.org/10.1088/1751-8121/add58f. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.KreinMilman
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2407_04558.Defs
public import Papers.arxiv_2407_04558.Geometry
public import Papers.arxiv_2407_04558.NonpositivityRoof
public import Papers.arxiv_2407_04558.SupportUncertainty

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Extreme

/-!
# Spin-1 Counterexample to `\label{eq:question2}` and Strict KD Inclusions

Formalization of Appendix B (`\label{App:spin1}`, `L735–827`), `\label{eq:sharpincl}` (`L352`),
`L398`, and `L529` of `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`):
1. Spin-1 bases `spinOneBasisA`, `spinOneBasisB` (`spinOneUnitary`) and complete incompatibility.
2. Exact 15-state minimal support-uncertainty classification (`spinOne_minimal_pure_states_eq`)
   and 9-state pure KD-positive classification (`spinOne_pureKDPositiveSet_eq`).
3. Witness operator `spinOneFStar` (`Tr = 1`, `Tr(F_⋆²) = 7/12`, `IsKDPositive`, `Re Tr(F_⋆ ρ) ≤
   1/2` on `supportUncertaintyRoof = 4` minimizers).
4. Counterexample family `spinOneRho l` (`charpoly_spinOneRhoMat`, threshold `[-2/7, 4/7]`,
   `spinOne_counterexample_question2`, and `spinOne_strict_inclusions`).

## Source correspondence
`Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`): `\label{eq:sharpincl}` (`L352`), `L398`, `L529`,
and Appendix B (`\label{App:spin1}`, `L735–827`: `\label{eq:Fstar}`).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04558

open InnerProductSpace (rankOne rankOne_apply)
open QuantumInformation (IsDensityOperator)
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Spin-1 Bases and Complete Incompatibility (`L750–762`) -/

section SpinOneBases

/-- Spin-1 transition matrix `U = (1/3) [[-1, 2, 2], [2, -1, 2], [2, 2, -1]]`. -/
def spinOneUnitary : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ)
lemma spinOneUnitary_def :
    spinOneUnitary = Matrix.of fun i j ↦ if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by rfl
@[simp] lemma spinOneUnitary_apply (i j : Fin 3) :
    spinOneUnitary i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by rfl
private def uReal (i j : Fin 3) : ℝ := if i = j then -1 / 3 else 2 / 3
private lemma spinOneUnitary_eq_real (i j : Fin 3) : spinOneUnitary i j = (uReal i j : ℂ) := by
  rw [spinOneUnitary_apply, uReal]; split_ifs <;> norm_num
private lemma star_spinOneUnitary (i j : Fin 3) :
    star (spinOneUnitary i j) = spinOneUnitary i j := by
  rw [spinOneUnitary_eq_real, RCLike.star_def, Complex.conj_ofReal]
/-- `spinOneUnitary` belongs to `Matrix.unitaryGroup (Fin 3) ℂ`. -/
theorem spinOneUnitary_mem_unitaryGroup : spinOneUnitary ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  change spinOneUnitary i 0 * star (spinOneUnitary j 0) +
      spinOneUnitary i 1 * star (spinOneUnitary j 1) +
      spinOneUnitary i 2 * star (spinOneUnitary j 2) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  rw [star_spinOneUnitary, star_spinOneUnitary, star_spinOneUnitary]
  fin_cases i <;> fin_cases j <;> simp [spinOneUnitary_apply] <;> norm_num

/-- Standard basis `A = (|a_0⟩, |a_1⟩, |a_2⟩)` of `EuclideanSpace ℂ (Fin 3)`. -/
def spinOneBasisA : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  EuclideanSpace.basisFun (Fin 3) ℂ
lemma spinOneBasisA_def : spinOneBasisA = EuclideanSpace.basisFun (Fin 3) ℂ := by rfl
@[simp] lemma spinOneBasisA_apply (i : Fin 3) :
    spinOneBasisA i = EuclideanSpace.single i 1 :=
  EuclideanSpace.basisFun_apply (Fin 3) ℂ i
/-- Rotated spin-1 basis `B = (|b_0⟩, |b_1⟩, |b_2⟩)` defined by columns of `spinOneUnitary`. -/
def spinOneBasisB : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  unitaryBasis ⟨spinOneUnitary, spinOneUnitary_mem_unitaryGroup⟩
lemma spinOneBasisB_def :
    spinOneBasisB = unitaryBasis ⟨spinOneUnitary, spinOneUnitary_mem_unitaryGroup⟩ := by rfl
lemma spinOneBasisB_apply (j : Fin 3) :
    spinOneBasisB j = WithLp.toLp 2 (spinOneUnitary.col j) :=
  unitaryBasis_apply ⟨spinOneUnitary, spinOneUnitary_mem_unitaryGroup⟩ j
/-- `(spinOneBasisA, spinOneBasisB)` is completely incompatible (`L762`). -/
theorem completelyIncompatible_spinOne : CompletelyIncompatible spinOneBasisA spinOneBasisB := by
  rw [completelyIncompatible_iff_minOverlap_pos_of_card_le_three (by simp), minOverlap_pos_iff]
  intro i j
  rw [show ⟪spinOneBasisA i, spinOneBasisB j⟫_ℂ = spinOneUnitary i j by
    rw [← OrthonormalBasis.transitionMatrix_apply, spinOneBasisA_def, spinOneBasisB_def,
      transitionMatrix_basisFun_unitaryBasis]]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma inner_fin3 (x y : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 + star (x 2) * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, RCLike.star_def]; ring
private lemma spinOneBasisA_coord (i k : Fin 3) :
    (spinOneBasisA i) k = if k = i then (1 : ℂ) else 0 := by
  rw [spinOneBasisA_apply, PiLp.single_apply]
private lemma spinOneBasisB_coord (j k : Fin 3) :
    (spinOneBasisB j) k = spinOneUnitary k j := by rw [spinOneBasisB_apply]; rfl
private lemma inner_spinOneBasisB (j : Fin 3) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪spinOneBasisB j, x⟫_ℂ =
      spinOneUnitary 0 j * x 0 + spinOneUnitary 1 j * x 1 + spinOneUnitary 2 j * x 2 := by
  rw [inner_fin3, spinOneBasisB_coord, spinOneBasisB_coord, spinOneBasisB_coord,
    star_spinOneUnitary, star_spinOneUnitary, star_spinOneUnitary]
private lemma inner_spinOneBasisB_spinOneBasisA (j i : Fin 3) :
    ⟪spinOneBasisB j, spinOneBasisA i⟫_ℂ = spinOneUnitary i j := by
  rw [← inner_conj_symm, ← RCLike.star_def, ← OrthonormalBasis.transitionMatrix_apply,
    spinOneBasisA_def, spinOneBasisB_def, transitionMatrix_basisFun_unitaryBasis,
    star_spinOneUnitary]
private lemma rankOne_smul_self_of_norm_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {c : ℂ} (hc : ‖c‖ = 1) (v : H) :
    (rankOne ℂ (c • v) (c • v) : H →ₗ[ℂ] H) = (rankOne ℂ v v : H →ₗ[ℂ] H) := by
  ext x; simp only [ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_left, smul_smul]
  rw [mul_right_comm, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj', hc, Complex.ofReal_one,
    one_pow, one_mul]
private lemma fin3_filter_card_eq_two {p : Fin 3 → Prop} [DecidablePred p] (i₀ : Fin 3)
    (h0 : ¬ p i₀) (h1 : ∀ i ≠ i₀, p i) : (Finset.univ.filter p).card = 2 := by
  have heq : Finset.univ.filter p = Finset.univ.erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
    exact ⟨fun hp h ↦ by subst h; exact h0 hp, fun hne ↦ h1 i hne⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
private lemma exists_unique_support_of_card_eq_one {p : Fin 3 → Prop} [DecidablePred p]
    (hcard : (Finset.univ.filter p).card = 1) : ∃ i₀ : Fin 3, p i₀ ∧ ∀ i ≠ i₀, ¬ p i := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  exact ⟨i₀, (Finset.mem_filter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).2, fun i hne hp ↦
    hne (by simpa [hi₀] using Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)⟩
private lemma exists_unique_zero_of_card_eq_two {p : Fin 3 → Prop} [DecidablePred p]
    (hcard : (Finset.univ.filter p).card = 2) : ∃ i₀ : Fin 3, ¬ p i₀ ∧ ∀ i ≠ i₀, p i := by
  have hcomp : (Finset.univ.filter fun i ↦ ¬ p i).card = 1 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) p
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hadd; omega
  obtain ⟨i₀, hi₀, h1⟩ := exists_unique_support_of_card_eq_one hcomp
  exact ⟨i₀, hi₀, fun i hne ↦ by_contra fun hnp ↦ h1 i hne hnp⟩
private lemma fin3_ne_of_all_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) : x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
private lemma fin3_exhaust {a b c r : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    r = a ∨ r = b ∨ r = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp_all

end SpinOneBases

/-! ### 2. All 15 Minimal Support-Uncertainty Pure States (`L762–774`, `L398`) -/

section MinimalSupportUncertaintyStates

private def phiVec (i j : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA i - spinOneBasisA j)
private def psiVec (i j : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA i + (2 : ℂ) • spinOneBasisA j)

/-- Minimal-uncertainty KD-positive pure state `|φ_1⟩ = (|a_2⟩ - |a_3⟩) / √2` (`0`-based `1, 2`). -/
def spinOnePhi1 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA 1 - spinOneBasisA 2)
/-- Minimal-uncertainty KD-positive pure state `|φ_2⟩ = (|a_1⟩ - |a_3⟩) / √2` (`0`-based `0, 2`). -/
def spinOnePhi2 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA 0 - spinOneBasisA 2)
/-- Minimal-uncertainty KD-positive pure state `|φ_3⟩ = (|a_1⟩ - |a_2⟩) / √2` (`0`-based `0, 1`). -/
def spinOnePhi3 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA 0 - spinOneBasisA 1)
/-- Minimal-uncertainty KD-nonpositive pure state `|ψ_1⟩ = (|a_1⟩ + 2|a_2⟩) / √5`. -/
def spinOnePsi1 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA 0 + (2 : ℂ) • spinOneBasisA 1)
/-- Minimal-uncertainty KD-nonpositive pure state `|ψ_2⟩ = (2|a_1⟩ + |a_2⟩) / √5`. -/
def spinOnePsi2 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • ((2 : ℂ) • spinOneBasisA 0 + spinOneBasisA 1)
/-- Minimal-uncertainty KD-nonpositive pure state `|ψ_3⟩ = (|a_1⟩ + 2|a_3⟩) / √5`. -/
def spinOnePsi3 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA 0 + (2 : ℂ) • spinOneBasisA 2)
/-- Minimal-uncertainty KD-nonpositive pure state `|ψ_4⟩ = (2|a_1⟩ + |a_3⟩) / √5`. -/
def spinOnePsi4 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • ((2 : ℂ) • spinOneBasisA 0 + spinOneBasisA 2)
/-- Minimal-uncertainty KD-nonpositive pure state `|ψ_5⟩ = (|a_2⟩ + 2|a_3⟩) / √5`. -/
def spinOnePsi5 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA 1 + (2 : ℂ) • spinOneBasisA 2)
/-- Minimal-uncertainty KD-nonpositive pure state `|ψ_6⟩ = (2|a_2⟩ + |a_3⟩) / √5`. -/
def spinOnePsi6 : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt 5 : ℂ)⁻¹ • ((2 : ℂ) • spinOneBasisA 1 + spinOneBasisA 2)

lemma spinOnePhi1_def :
    spinOnePhi1 = (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA 1 - spinOneBasisA 2) := by rfl
lemma spinOnePhi2_def :
    spinOnePhi2 = (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA 0 - spinOneBasisA 2) := by rfl
lemma spinOnePhi3_def :
    spinOnePhi3 = (Real.sqrt 2 : ℂ)⁻¹ • (spinOneBasisA 0 - spinOneBasisA 1) := by rfl
lemma spinOnePsi1_def :
    spinOnePsi1 = (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA 0 + (2 : ℂ) • spinOneBasisA 1) := by rfl
lemma spinOnePsi2_def :
    spinOnePsi2 = (Real.sqrt 5 : ℂ)⁻¹ • ((2 : ℂ) • spinOneBasisA 0 + spinOneBasisA 1) := by rfl
lemma spinOnePsi3_def :
    spinOnePsi3 = (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA 0 + (2 : ℂ) • spinOneBasisA 2) := by rfl
lemma spinOnePsi4_def :
    spinOnePsi4 = (Real.sqrt 5 : ℂ)⁻¹ • ((2 : ℂ) • spinOneBasisA 0 + spinOneBasisA 2) := by rfl
lemma spinOnePsi5_def :
    spinOnePsi5 = (Real.sqrt 5 : ℂ)⁻¹ • (spinOneBasisA 1 + (2 : ℂ) • spinOneBasisA 2) := by rfl
lemma spinOnePsi6_def :
    spinOnePsi6 = (Real.sqrt 5 : ℂ)⁻¹ • ((2 : ℂ) • spinOneBasisA 1 + spinOneBasisA 2) := by rfl

private lemma spinOnePhi1_eq : spinOnePhi1 = phiVec 1 2 := by rfl
private lemma spinOnePhi2_eq : spinOnePhi2 = phiVec 0 2 := by rfl
private lemma spinOnePhi3_eq : spinOnePhi3 = phiVec 0 1 := by rfl
private lemma spinOnePsi1_eq : spinOnePsi1 = psiVec 0 1 := by rfl
private lemma spinOnePsi2_eq : spinOnePsi2 = psiVec 1 0 := by rw [spinOnePsi2_def, psiVec, add_comm]
private lemma spinOnePsi3_eq : spinOnePsi3 = psiVec 0 2 := by rfl
private lemma spinOnePsi4_eq : spinOnePsi4 = psiVec 2 0 := by rw [spinOnePsi4_def, psiVec, add_comm]
private lemma spinOnePsi5_eq : spinOnePsi5 = psiVec 1 2 := by rfl
private lemma spinOnePsi6_eq : spinOnePsi6 = psiVec 2 1 := by rw [spinOnePsi6_def, psiVec, add_comm]

private lemma phiVec_coord {i j : Fin 3} (hij : i ≠ j) (r : Fin 3) :
    phiVec i j r =
      (((Real.sqrt 2)⁻¹ * (if r = i then 1 else if r = j then -1 else 0) : ℝ) : ℂ) := by
  simp only [phiVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, spinOneBasisA_coord]
  push_cast; by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [hri, hrj, hij, hij.symm]
private lemma psiVec_coord {i j : Fin 3} (hij : i ≠ j) (r : Fin 3) :
    psiVec i j r =
      (((Real.sqrt 5)⁻¹ * (if r = i then 1 else if r = j then 2 else 0) : ℝ) : ℂ) := by
  simp only [psiVec, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, spinOneBasisA_coord]
  push_cast; by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [hri, hrj, hij, hij.symm]
private lemma norm_sq_eq_of_inner {v : EuclideanSpace ℂ (Fin 3)} {n : ℝ} (h : ⟪v, v⟫_ℂ = n) :
    ‖v‖ ^ 2 = n :=
  mod_cast (by simpa [inner_self_eq_norm_sq_to_K] using h : ((‖v‖ ^ 2 : ℝ) : ℂ) = n)
private lemma norm_eq_one_of_norm_sq_eq_one {v : EuclideanSpace ℂ (Fin 3)} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg v])
private lemma norm_phiVec {i j : Fin 3} (hij : i ≠ j) : ‖phiVec i j‖ = 1 := by
  have hin : ⟪spinOneBasisA i - spinOneBasisA j, spinOneBasisA i - spinOneBasisA j⟫_ℂ =
      (2 : ℝ) := by
    simp only [inner_sub_left, inner_sub_right, spinOneBasisA.inner_eq_ite]
    simp [hij, hij.symm]; norm_num
  refine norm_eq_one_of_norm_sq_eq_one ?_
  rw [phiVec, norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num),
    norm_sq_eq_of_inner hin]; norm_num
private lemma norm_psiVec {i j : Fin 3} (hij : i ≠ j) : ‖psiVec i j‖ = 1 := by
  have hin : ⟪spinOneBasisA i + (2 : ℂ) • spinOneBasisA j,
      spinOneBasisA i + (2 : ℂ) • spinOneBasisA j⟫_ℂ = (5 : ℝ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      spinOneBasisA.inner_eq_ite, map_ofNat]
    simp [hij, hij.symm]; norm_num
  refine norm_eq_one_of_norm_sq_eq_one ?_
  rw [psiVec, norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num),
    norm_sq_eq_of_inner hin]; norm_num

/-- Normalization of `spinOnePhi1`. -/
theorem norm_spinOnePhi1 : ‖spinOnePhi1‖ = 1 := spinOnePhi1_eq ▸ norm_phiVec (by decide)
/-- Normalization of `spinOnePhi2`. -/
theorem norm_spinOnePhi2 : ‖spinOnePhi2‖ = 1 := spinOnePhi2_eq ▸ norm_phiVec (by decide)
/-- Normalization of `spinOnePhi3`. -/
theorem norm_spinOnePhi3 : ‖spinOnePhi3‖ = 1 := spinOnePhi3_eq ▸ norm_phiVec (by decide)
/-- Normalization of `spinOnePsi1`. -/
theorem norm_spinOnePsi1 : ‖spinOnePsi1‖ = 1 := spinOnePsi1_eq ▸ norm_psiVec (by decide)
/-- Normalization of `spinOnePsi2`. -/
theorem norm_spinOnePsi2 : ‖spinOnePsi2‖ = 1 := spinOnePsi2_eq ▸ norm_psiVec (by decide)
/-- Normalization of `spinOnePsi3`. -/
theorem norm_spinOnePsi3 : ‖spinOnePsi3‖ = 1 := spinOnePsi3_eq ▸ norm_psiVec (by decide)
/-- Normalization of `spinOnePsi4`. -/
theorem norm_spinOnePsi4 : ‖spinOnePsi4‖ = 1 := spinOnePsi4_eq ▸ norm_psiVec (by decide)
/-- Normalization of `spinOnePsi5`. -/
theorem norm_spinOnePsi5 : ‖spinOnePsi5‖ = 1 := spinOnePsi5_eq ▸ norm_psiVec (by decide)
/-- Normalization of `spinOnePsi6`. -/
theorem norm_spinOnePsi6 : ‖spinOnePsi6‖ = 1 := spinOnePsi6_eq ▸ norm_psiVec (by decide)

private lemma inner_basisB_phiVec (i j s : Fin 3) :
    ⟪spinOneBasisB s, phiVec i j⟫_ℂ =
      (Real.sqrt 2 : ℂ)⁻¹ * (spinOneUnitary i s - spinOneUnitary j s) := by
  rw [phiVec, inner_smul_right, inner_sub_right, inner_spinOneBasisB_spinOneBasisA,
    inner_spinOneBasisB_spinOneBasisA]
private lemma inner_basisB_psiVec (i j s : Fin 3) :
    ⟪spinOneBasisB s, psiVec i j⟫_ℂ =
      (Real.sqrt 5 : ℂ)⁻¹ * (spinOneUnitary i s + 2 * spinOneUnitary j s) := by
  rw [psiVec, inner_smul_right, inner_add_right, inner_smul_right,
    inner_spinOneBasisB_spinOneBasisA, inner_spinOneBasisB_spinOneBasisA]
/-- Support uncertainty of `spinOneBasisA i` equals `4`. -/
theorem supportUncertaintyVec_spinOneBasisA (i : Fin 3) :
    supportUncertaintyVec spinOneBasisA spinOneBasisB (spinOneBasisA i) = 4 := by
  simpa using supportUncertaintyVec_eq_card_add_one_of_completelyIncompatible_of_pureKDPositive
    completelyIncompatible_spinOne (spinOneBasisA.norm_eq_one i)
    (isKDPositive_rankOne_self_a spinOneBasisA spinOneBasisB i)
/-- Support uncertainty of `spinOneBasisB j` equals `4`. -/
theorem supportUncertaintyVec_spinOneBasisB (j : Fin 3) :
    supportUncertaintyVec spinOneBasisA spinOneBasisB (spinOneBasisB j) = 4 := by
  simpa using supportUncertaintyVec_eq_card_add_one_of_completelyIncompatible_of_pureKDPositive
    completelyIncompatible_spinOne (spinOneBasisB.norm_eq_one j)
    (isKDPositive_rankOne_self_b spinOneBasisA spinOneBasisB j)
private lemma supportUncertaintyVec_eq_four_of_zeros {v : EuclideanSpace ℂ (Fin 3)}
    (i₀ j₀ : Fin 3) (hA0 : v i₀ = 0) (hA1 : ∀ i ≠ i₀, v i ≠ 0)
    (hB0 : ⟪spinOneBasisB j₀, v⟫_ℂ = 0) (hB1 : ∀ j ≠ j₀, ⟪spinOneBasisB j, v⟫_ℂ ≠ 0) :
    supportUncertaintyVec spinOneBasisA spinOneBasisB v = 4 := by
  classical
  rw [supportUncertaintyVec_def, OrthonormalBasis.supportCard_def, OrthonormalBasis.supportCard_def]
  simp only [OrthonormalBasis.repr_apply_apply, spinOneBasisA_def, EuclideanSpace.basisFun_inner]
  rw [fin3_filter_card_eq_two i₀ (not_not.mpr hA0) hA1,
    fin3_filter_card_eq_two j₀ (not_not.mpr hB0) hB1]
private lemma supportUncertaintyVec_phiVec (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) : supportUncertaintyVec spinOneBasisA spinOneBasisB (phiVec i j) = 4 := by
  have hrt2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  refine supportUncertaintyVec_eq_four_of_zeros k k ?_ (fun r hr ↦ ?_) ?_ (fun s hs ↦ ?_)
  · simp [phiVec_coord hij, hki, hkj]
  · rw [phiVec_coord hij]
    rcases fin3_ne_of_all_ne hki hkj hij hr with h | h <;> simp [h, hij.symm, hrt2]
  · rw [inner_basisB_phiVec]; simp [spinOneUnitary_apply, hki.symm, hkj.symm]
  · rw [inner_basisB_phiVec]
    rcases fin3_ne_of_all_ne hki hkj hij hs with h | h <;>
      simp [h, spinOneUnitary_apply, hij, hij.symm, hrt2] <;> norm_num
private lemma supportUncertaintyVec_psiVec (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) : supportUncertaintyVec spinOneBasisA spinOneBasisB (psiVec i j) = 4 := by
  have hrt5 : (Real.sqrt 5 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  refine supportUncertaintyVec_eq_four_of_zeros k j ?_ (fun r hr ↦ ?_) ?_ (fun s hs ↦ ?_)
  · simp [psiVec_coord hij, hki, hkj]
  · rw [psiVec_coord hij]
    rcases fin3_ne_of_all_ne hki hkj hij hr with h | h <;> simp [h, hij.symm, hrt5]
  · rw [inner_basisB_psiVec]; simp [spinOneUnitary_apply, hij]; norm_num
  · rw [inner_basisB_psiVec]
    rcases fin3_ne_of_all_ne hkj.symm hij.symm hki hs with h | h <;>
      simp [h, spinOneUnitary_apply, hki.symm, hkj.symm, hij.symm, hrt5] <;> norm_num

/-- Support uncertainty of `spinOnePhi1` equals `4`. -/
theorem supportUncertaintyVec_spinOnePhi1 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePhi1 = 4 :=
  spinOnePhi1_eq ▸ supportUncertaintyVec_phiVec 1 2 0 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePhi2` equals `4`. -/
theorem supportUncertaintyVec_spinOnePhi2 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePhi2 = 4 :=
  spinOnePhi2_eq ▸ supportUncertaintyVec_phiVec 0 2 1 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePhi3` equals `4`. -/
theorem supportUncertaintyVec_spinOnePhi3 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePhi3 = 4 :=
  spinOnePhi3_eq ▸ supportUncertaintyVec_phiVec 0 1 2 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePsi1` equals `4`. -/
theorem supportUncertaintyVec_spinOnePsi1 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePsi1 = 4 :=
  spinOnePsi1_eq ▸ supportUncertaintyVec_psiVec 0 1 2 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePsi2` equals `4`. -/
theorem supportUncertaintyVec_spinOnePsi2 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePsi2 = 4 :=
  spinOnePsi2_eq ▸ supportUncertaintyVec_psiVec 1 0 2 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePsi3` equals `4`. -/
theorem supportUncertaintyVec_spinOnePsi3 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePsi3 = 4 :=
  spinOnePsi3_eq ▸ supportUncertaintyVec_psiVec 0 2 1 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePsi4` equals `4`. -/
theorem supportUncertaintyVec_spinOnePsi4 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePsi4 = 4 :=
  spinOnePsi4_eq ▸ supportUncertaintyVec_psiVec 2 0 1 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePsi5` equals `4`. -/
theorem supportUncertaintyVec_spinOnePsi5 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePsi5 = 4 :=
  spinOnePsi5_eq ▸ supportUncertaintyVec_psiVec 1 2 0 (by decide) (by decide) (by decide)
/-- Support uncertainty of `spinOnePsi6` equals `4`. -/
theorem supportUncertaintyVec_spinOnePsi6 :
    supportUncertaintyVec spinOneBasisA spinOneBasisB spinOnePsi6 = 4 :=
  spinOnePsi6_eq ▸ supportUncertaintyVec_psiVec 2 1 0 (by decide) (by decide) (by decide)

/-- The explicit 15-element set `ℳ_{n_{A,B}}` of all rank-one projectors with minimal support
uncertainty `4` in the spin-1 system (`L762–774`). -/
def spinOneMinimalPureSet :
    Set (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  {↑(rankOne ℂ (spinOneBasisA 0) (spinOneBasisA 0)),
   ↑(rankOne ℂ (spinOneBasisA 1) (spinOneBasisA 1)),
   ↑(rankOne ℂ (spinOneBasisA 2) (spinOneBasisA 2)),
   ↑(rankOne ℂ (spinOneBasisB 0) (spinOneBasisB 0)),
   ↑(rankOne ℂ (spinOneBasisB 1) (spinOneBasisB 1)),
   ↑(rankOne ℂ (spinOneBasisB 2) (spinOneBasisB 2)),
   ↑(rankOne ℂ spinOnePhi1 spinOnePhi1), ↑(rankOne ℂ spinOnePhi2 spinOnePhi2),
   ↑(rankOne ℂ spinOnePhi3 spinOnePhi3), ↑(rankOne ℂ spinOnePsi1 spinOnePsi1),
   ↑(rankOne ℂ spinOnePsi2 spinOnePsi2), ↑(rankOne ℂ spinOnePsi3 spinOnePsi3),
   ↑(rankOne ℂ spinOnePsi4 spinOnePsi4), ↑(rankOne ℂ spinOnePsi5 spinOnePsi5),
   ↑(rankOne ℂ spinOnePsi6 spinOnePsi6)}
lemma spinOneMinimalPureSet_def :
    spinOneMinimalPureSet =
      {↑(rankOne ℂ (spinOneBasisA 0) (spinOneBasisA 0)),
       ↑(rankOne ℂ (spinOneBasisA 1) (spinOneBasisA 1)),
       ↑(rankOne ℂ (spinOneBasisA 2) (spinOneBasisA 2)),
       ↑(rankOne ℂ (spinOneBasisB 0) (spinOneBasisB 0)),
       ↑(rankOne ℂ (spinOneBasisB 1) (spinOneBasisB 1)),
       ↑(rankOne ℂ (spinOneBasisB 2) (spinOneBasisB 2)),
       ↑(rankOne ℂ spinOnePhi1 spinOnePhi1), ↑(rankOne ℂ spinOnePhi2 spinOnePhi2),
       ↑(rankOne ℂ spinOnePhi3 spinOnePhi3), ↑(rankOne ℂ spinOnePsi1 spinOnePsi1),
       ↑(rankOne ℂ spinOnePsi2 spinOnePsi2), ↑(rankOne ℂ spinOnePsi3 spinOnePsi3),
       ↑(rankOne ℂ spinOnePsi4 spinOnePsi4), ↑(rankOne ℂ spinOnePsi5 spinOnePsi5),
       ↑(rankOne ℂ spinOnePsi6 spinOnePsi6)} := by rfl

private lemma rankOne_eq_of_smul {ψ v : EuclideanSpace ℂ (Fin 3)} {c : ℂ}
    (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (hEq : ψ = c • v) :
    (rankOne ℂ ψ ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
      (rankOne ℂ v v : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
  have hc : ‖c‖ = 1 := by
    have hnorm : ‖c • v‖ = 1 := hEq ▸ hψ
    rwa [norm_smul, hv, mul_one] at hnorm
  rw [hEq, rankOne_smul_self_of_norm_eq_one hc v]
private lemma eq_basis_rankOne_of_supportCard_eq_one
    (b : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)))
    {ψ : EuclideanSpace ℂ (Fin 3)} (hψ : ‖ψ‖ = 1) (hcard : b.supportCard ψ = 1) :
    ∃ i : Fin 3,
      (rankOne ℂ ψ ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
        (rankOne ℂ (b i) (b i) : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
  classical
  rw [OrthonormalBasis.supportCard_def] at hcard
  obtain ⟨i₀, _, h1⟩ := exists_unique_support_of_card_eq_one hcard
  have hEq : ψ = (b.repr ψ i₀) • b i₀ := by
    conv_lhs => rw [← b.sum_repr' ψ]
    rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by
      rw [← b.repr_apply_apply, not_not.mp (h1 k hk), zero_smul])
      (fun h ↦ absurd (Finset.mem_univ i₀) h), ← b.repr_apply_apply]
  exact ⟨i₀, rankOne_eq_of_smul hψ (b.norm_eq_one i₀) hEq⟩
private lemma rankOne_phiVec_mem {i j : Fin 3} (hij : i ≠ j) :
    (rankOne ℂ (phiVec i j) (phiVec i j) :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∈ spinOneMinimalPureSet := by
  have hneg : ∀ {u v : Fin 3}, u ≠ v →
      (rankOne ℂ (phiVec u v) (phiVec u v) :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
      (rankOne ℂ (phiVec v u) (phiVec v u) :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := fun huv ↦ by
    refine rankOne_eq_of_smul (norm_phiVec huv) (norm_phiVec huv.symm) (c := -1) ?_
    ext r; simp only [phiVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hlt : ∀ {u v : Fin 3}, u < v →
      (rankOne ℂ (phiVec u v) (phiVec u v) :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∈ spinOneMinimalPureSet := by
    intro u v huv; fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
    · simp [spinOneMinimalPureSet_def, ← spinOnePhi3_eq]
    · simp [spinOneMinimalPureSet_def, ← spinOnePhi2_eq]
    · simp [spinOneMinimalPureSet_def, ← spinOnePhi1_eq]
  rcases hij.lt_or_gt with h | h <;> [exact hlt h; exact (hneg hij) ▸ hlt h]
private lemma rankOne_psiVec_mem {i j : Fin 3} (hij : i ≠ j) :
    (rankOne ℂ (psiVec i j) (psiVec i j) :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∈ spinOneMinimalPureSet := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · simp [spinOneMinimalPureSet_def, ← spinOnePsi1_eq]
  · simp [spinOneMinimalPureSet_def, ← spinOnePsi3_eq]
  · simp [spinOneMinimalPureSet_def, ← spinOnePsi2_eq]
  · simp [spinOneMinimalPureSet_def, ← spinOnePsi5_eq]
  · simp [spinOneMinimalPureSet_def, ← spinOnePsi4_eq]
  · simp [spinOneMinimalPureSet_def, ← spinOnePsi6_eq]
private lemma sum_fin3_eq_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℂ) : f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
private lemma spinOne_two_two_classification {ψ : EuclideanSpace ℂ (Fin 3)} (hψ : ‖ψ‖ = 1)
    {i₀ j₀ : Fin 3} (hA0 : ψ i₀ = 0) (hB0 : ⟪spinOneBasisB j₀, ψ⟫_ℂ = 0) :
    (rankOne ℂ ψ ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∈
      spinOneMinimalPureSet := by
  rw [inner_spinOneBasisB] at hB0
  by_cases heq : i₀ = j₀
  · subst heq
    have hex : ∃ j k : Fin 3, i₀ ≠ j ∧ i₀ ≠ k ∧ j ≠ k := by
      fin_cases i₀ <;>
        [exact ⟨1, 2, by decide, by decide, by decide⟩;
         exact ⟨0, 2, by decide, by decide, by decide⟩;
         exact ⟨0, 1, by decide, by decide, by decide⟩]
    obtain ⟨j, k, hij, hik, hjk⟩ := hex
    have hsum := sum_fin3_eq_three hij hik hjk (fun r ↦ spinOneUnitary r i₀ * ψ r)
    rw [hB0, hA0, mul_zero, zero_add, show spinOneUnitary j i₀ = 2 / 3 by
        simp [spinOneUnitary_apply, hij.symm],
      show spinOneUnitary k i₀ = 2 / 3 by simp [spinOneUnitary_apply, hik.symm]] at hsum
    have hlin : ψ k = -ψ j := by linear_combination -(3 / 2 : ℂ) * hsum
    have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hEq : ψ = ((Real.sqrt 2 : ℂ) * ψ j) • phiVec j k := by
      apply PiLp.ext; intro r; change ψ r = ((Real.sqrt 2 : ℂ) * ψ j) * phiVec j k r
      rw [phiVec_coord hjk]; rcases fin3_exhaust hij hik hjk (r := r) with hri | hrj | hrk
      · rw [hri]; simp [hij, hik, hA0]
      · rw [hrj]; simp [Complex.ofReal_inv]; field_simp [hrt2]
      · rw [hrk]; simp [hjk.symm, hlin, Complex.ofReal_inv]; field_simp [hrt2]
    exact (rankOne_eq_of_smul hψ (norm_phiVec hjk) hEq) ▸ rankOne_phiVec_mem hjk
  · have hex : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ j₀ := by
      fin_cases i₀ <;> fin_cases j₀ <;> try exact absurd rfl heq
      exacts [⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩,
        ⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩]
    obtain ⟨k, hki, hkj⟩ := hex
    have hsum := sum_fin3_eq_three heq hki.symm hkj.symm (fun r ↦ spinOneUnitary r j₀ * ψ r)
    rw [hB0, hA0, mul_zero, zero_add, show spinOneUnitary j₀ j₀ = -1 / 3 by
        simp [spinOneUnitary_apply],
      show spinOneUnitary k j₀ = 2 / 3 by simp [spinOneUnitary_apply, hkj]] at hsum
    have hlin : ψ j₀ = 2 * ψ k := by linear_combination 3 * hsum
    have hrt5 : (Real.sqrt 5 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hEq : ψ = ((Real.sqrt 5 : ℂ) * ψ k) • psiVec k j₀ := by
      apply PiLp.ext; intro r; change ψ r = ((Real.sqrt 5 : ℂ) * ψ k) * psiVec k j₀ r
      rw [psiVec_coord hkj]; rcases fin3_exhaust heq hki.symm hkj.symm (r := r) with hri | hrj | hrk
      · rw [hri]; simp [hki.symm, heq, hA0]
      · rw [hrj]; simp [hkj.symm, hlin, Complex.ofReal_inv]; field_simp [hrt5]
      · rw [hrk]; simp [Complex.ofReal_inv]; field_simp [hrt5]
    exact (rankOne_eq_of_smul hψ (norm_psiVec hkj) hEq) ▸ rankOne_psiVec_mem hkj

/-- Exhaustive classification of the 15 minimal support-uncertainty pure states (`L762–774`). -/
theorem spinOne_minimal_pure_states_eq :
    {ρ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) |
      ∃ ψ : EuclideanSpace ℂ (Fin 3), ‖ψ‖ = 1 ∧
        ρ = (rankOne ℂ ψ ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∧
        supportUncertaintyVec spinOneBasisA spinOneBasisB ψ = 4} =
      spinOneMinimalPureSet := by
  ext ρ; refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, rfl, hsupp⟩
    have hψ_ne : ψ ≠ 0 := norm_ne_zero_iff.mp (hψ ▸ one_ne_zero)
    have hA_pos := spinOneBasisA.supportCard_pos_of_ne_zero hψ_ne
    have hB_pos := spinOneBasisB.supportCard_pos_of_ne_zero hψ_ne
    have hA_le := spinOneBasisA.supportCard_le_card ψ
    have hB_le := spinOneBasisB.supportCard_le_card ψ
    simp only [Fintype.card_fin] at hA_le hB_le; rw [supportUncertaintyVec_def] at hsupp
    have hcases : (spinOneBasisA.supportCard ψ = 1 ∧ spinOneBasisB.supportCard ψ = 3) ∨
        (spinOneBasisA.supportCard ψ = 2 ∧ spinOneBasisB.supportCard ψ = 2) ∨
        (spinOneBasisA.supportCard ψ = 3 ∧ spinOneBasisB.supportCard ψ = 1) := by omega
    rcases hcases with ⟨hA1, -⟩ | ⟨hA2, hB2⟩ | ⟨-, hB1⟩
    · obtain ⟨i, hi⟩ := eq_basis_rankOne_of_supportCard_eq_one spinOneBasisA hψ hA1
      fin_cases i <;> simp [spinOneMinimalPureSet_def, hi]
    · classical
      rw [OrthonormalBasis.supportCard_def] at hA2 hB2
      simp only [OrthonormalBasis.repr_apply_apply, spinOneBasisA_def,
        EuclideanSpace.basisFun_inner] at hA2
      simp only [OrthonormalBasis.repr_apply_apply] at hB2
      obtain ⟨i₀, hA0, -⟩ := exists_unique_zero_of_card_eq_two hA2
      obtain ⟨j₀, hB0, -⟩ := exists_unique_zero_of_card_eq_two hB2
      exact spinOne_two_two_classification hψ (not_not.mp hA0) (not_not.mp hB0)
    · obtain ⟨j, hj⟩ := eq_basis_rankOne_of_supportCard_eq_one spinOneBasisB hψ hB1
      fin_cases j <;> simp [spinOneMinimalPureSet_def, hj]
  · intro hρ; rw [spinOneMinimalPureSet_def] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    exacts
      [⟨_, spinOneBasisA.norm_eq_one 0, rfl, supportUncertaintyVec_spinOneBasisA 0⟩,
       ⟨_, spinOneBasisA.norm_eq_one 1, rfl, supportUncertaintyVec_spinOneBasisA 1⟩,
       ⟨_, spinOneBasisA.norm_eq_one 2, rfl, supportUncertaintyVec_spinOneBasisA 2⟩,
       ⟨_, spinOneBasisB.norm_eq_one 0, rfl, supportUncertaintyVec_spinOneBasisB 0⟩,
       ⟨_, spinOneBasisB.norm_eq_one 1, rfl, supportUncertaintyVec_spinOneBasisB 1⟩,
       ⟨_, spinOneBasisB.norm_eq_one 2, rfl, supportUncertaintyVec_spinOneBasisB 2⟩,
       ⟨spinOnePhi1, norm_spinOnePhi1, rfl, supportUncertaintyVec_spinOnePhi1⟩,
       ⟨spinOnePhi2, norm_spinOnePhi2, rfl, supportUncertaintyVec_spinOnePhi2⟩,
       ⟨spinOnePhi3, norm_spinOnePhi3, rfl, supportUncertaintyVec_spinOnePhi3⟩,
       ⟨spinOnePsi1, norm_spinOnePsi1, rfl, supportUncertaintyVec_spinOnePsi1⟩,
       ⟨spinOnePsi2, norm_spinOnePsi2, rfl, supportUncertaintyVec_spinOnePsi2⟩,
       ⟨spinOnePsi3, norm_spinOnePsi3, rfl, supportUncertaintyVec_spinOnePsi3⟩,
       ⟨spinOnePsi4, norm_spinOnePsi4, rfl, supportUncertaintyVec_spinOnePsi4⟩,
       ⟨spinOnePsi5, norm_spinOnePsi5, rfl, supportUncertaintyVec_spinOnePsi5⟩,
       ⟨spinOnePsi6, norm_spinOnePsi6, rfl, supportUncertaintyVec_spinOnePsi6⟩]

private lemma kdDist_rankOne_spinOne_real {v : EuclideanSpace ℂ (Fin 3)} {α : ℝ}
    {c : Fin 3 → ℝ} (hv : ∀ r, v r = ((α * c r : ℝ) : ℂ)) (r s : Fin 3) :
    kdDist spinOneBasisA spinOneBasisB
        (rankOne ℂ v v : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) r s =
      ((α ^ 2 * (uReal r s * c r *
        (uReal 0 s * c 0 + uReal 1 s * c 1 + uReal 2 s * c 2)) : ℝ) : ℂ) := by
  rw [kdDist_rankOne, inner_spinOneBasisB_spinOneBasisA,
    show ⟪spinOneBasisA r, v⟫_ℂ = v r by rw [spinOneBasisA_def, EuclideanSpace.basisFun_inner],
    show ⟪v, spinOneBasisB s⟫_ℂ = star (⟪spinOneBasisB s, v⟫_ℂ) by
      rw [RCLike.star_def, inner_conj_symm],
    inner_spinOneBasisB]
  simp only [hv, spinOneUnitary_eq_real, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal]
  push_cast; ring
private lemma isKDPositive_rankOne_phiVec {i j : Fin 3} (hij : i ≠ j) :
    IsKDPositive spinOneBasisA spinOneBasisB
      (rankOne ℂ (phiVec i j) (phiVec i j) : _ →ₗ[ℂ] _) := by
  rw [isKDPositive_iff]; intro r s
  rw [kdDist_rankOne_spinOne_real (α := (Real.sqrt 2)⁻¹)
    (c := fun k ↦ if k = i then 1 else if k = j then -1 else 0)
    (fun k ↦ phiVec_coord hij k) r s, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg (sq_nonneg _) ?_⟩
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals (fin_cases r <;> fin_cases s <;> simp [uReal] <;> norm_num)
private lemma not_isKDPositive_rankOne_psiVec {i j : Fin 3} (hij : i ≠ j) :
    ¬ IsKDPositive spinOneBasisA spinOneBasisB
      (rankOne ℂ (psiVec i j) (psiVec i j) : _ →ₗ[ℂ] _) := by
  intro h; have hii := ((isKDPositive_iff _ _ _).mp h i i).2
  rw [kdDist_rankOne_spinOne_real (α := (Real.sqrt 5)⁻¹)
    (c := fun k ↦ if k = i then 1 else if k = j then 2 else 0)
    (fun k ↦ psiVec_coord hij k) i i, Complex.ofReal_re, inv_pow,
    Real.sq_sqrt (by norm_num)] at hii
  fin_cases i <;> fin_cases j <;> simp_all [uReal] <;> norm_num at hii
/-- `|φ_1⟩⟨φ_1|` is KD-positive wrt `(spinOneBasisA, spinOneBasisB)`. -/
theorem isKDPositive_rankOne_spinOnePhi1 : IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePhi1 spinOnePhi1 : _ →ₗ[ℂ] _) :=
  spinOnePhi1_eq ▸ isKDPositive_rankOne_phiVec (by decide)
/-- `|φ_2⟩⟨φ_2|` is KD-positive wrt `(spinOneBasisA, spinOneBasisB)`. -/
theorem isKDPositive_rankOne_spinOnePhi2 : IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePhi2 spinOnePhi2 : _ →ₗ[ℂ] _) :=
  spinOnePhi2_eq ▸ isKDPositive_rankOne_phiVec (by decide)
/-- `|φ_3⟩⟨φ_3|` is KD-positive wrt `(spinOneBasisA, spinOneBasisB)`. -/
theorem isKDPositive_rankOne_spinOnePhi3 : IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePhi3 spinOnePhi3 : _ →ₗ[ℂ] _) :=
  spinOnePhi3_eq ▸ isKDPositive_rankOne_phiVec (by decide)
/-- `|ψ_1⟩⟨ψ_1|` is not KD-positive (`Q_{0,0} = -1 / 15 < 0`, `L398`, `L774`). -/
theorem not_isKDPositive_rankOne_spinOnePsi1 : ¬ IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePsi1 spinOnePsi1 : _ →ₗ[ℂ] _) :=
  spinOnePsi1_eq ▸ not_isKDPositive_rankOne_psiVec (by decide)
/-- `|ψ_2⟩⟨ψ_2|` is not KD-positive (`Q_{1,1} = -1 / 15 < 0`, `L398`, `L774`). -/
theorem not_isKDPositive_rankOne_spinOnePsi2 : ¬ IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePsi2 spinOnePsi2 : _ →ₗ[ℂ] _) :=
  spinOnePsi2_eq ▸ not_isKDPositive_rankOne_psiVec (by decide)
/-- `|ψ_3⟩⟨ψ_3|` is not KD-positive (`Q_{0,0} = -1 / 15 < 0`, `L398`, `L774`). -/
theorem not_isKDPositive_rankOne_spinOnePsi3 : ¬ IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePsi3 spinOnePsi3 : _ →ₗ[ℂ] _) :=
  spinOnePsi3_eq ▸ not_isKDPositive_rankOne_psiVec (by decide)
/-- `|ψ_4⟩⟨ψ_4|` is not KD-positive (`Q_{2,2} = -1 / 15 < 0`, `L398`, `L774`). -/
theorem not_isKDPositive_rankOne_spinOnePsi4 : ¬ IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePsi4 spinOnePsi4 : _ →ₗ[ℂ] _) :=
  spinOnePsi4_eq ▸ not_isKDPositive_rankOne_psiVec (by decide)
/-- `|ψ_5⟩⟨ψ_5|` is not KD-positive (`Q_{1,1} = -1 / 15 < 0`, `L398`, `L774`). -/
theorem not_isKDPositive_rankOne_spinOnePsi5 : ¬ IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePsi5 spinOnePsi5 : _ →ₗ[ℂ] _) :=
  spinOnePsi5_eq ▸ not_isKDPositive_rankOne_psiVec (by decide)
/-- `|ψ_6⟩⟨ψ_6|` is not KD-positive (`Q_{2,2} = -1 / 15 < 0`, `L398`, `L774`). -/
theorem not_isKDPositive_rankOne_spinOnePsi6 : ¬ IsKDPositive spinOneBasisA spinOneBasisB
    (rankOne ℂ spinOnePsi6 spinOnePsi6 : _ →ₗ[ℂ] _) :=
  spinOnePsi6_eq ▸ not_isKDPositive_rankOne_psiVec (by decide)

/-- Exact characterization of all 9 pure KD-positive states in the spin-1 system (`L774`). -/
theorem spinOne_pureKDPositiveSet_eq :
    pureKDPositiveSet spinOneBasisA spinOneBasisB =
      {↑(rankOne ℂ (spinOneBasisA 0) (spinOneBasisA 0)),
       ↑(rankOne ℂ (spinOneBasisA 1) (spinOneBasisA 1)),
       ↑(rankOne ℂ (spinOneBasisA 2) (spinOneBasisA 2)),
       ↑(rankOne ℂ (spinOneBasisB 0) (spinOneBasisB 0)),
       ↑(rankOne ℂ (spinOneBasisB 1) (spinOneBasisB 1)),
       ↑(rankOne ℂ (spinOneBasisB 2) (spinOneBasisB 2)),
       ↑(rankOne ℂ spinOnePhi1 spinOnePhi1), ↑(rankOne ℂ spinOnePhi2 spinOnePhi2),
       ↑(rankOne ℂ spinOnePhi3 spinOnePhi3)} := by
  ext ρ; refine ⟨fun hρ ↦ ?_, fun hρ ↦ ?_⟩
  · obtain ⟨ψ, hψ, rfl, hkd⟩ := (mem_pureKDPositiveSet_iff _ _ _).mp hρ
    have hsupp : supportUncertaintyVec spinOneBasisA spinOneBasisB ψ = 4 := by
      simpa using supportUncertaintyVec_eq_card_add_one_of_completelyIncompatible_of_pureKDPositive
        completelyIncompatible_spinOne hψ hkd
    have hmin : (rankOne ℂ ψ ψ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∈
        spinOneMinimalPureSet := by
      rw [← spinOne_minimal_pure_states_eq]; exact ⟨ψ, hψ, rfl, hsupp⟩
    rw [spinOneMinimalPureSet_def] at hmin
    rcases hmin with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      [simp [h]; simp [h]; simp [h]; simp [h]; simp [h]; simp [h]; simp [h]; simp [h]; simp [h];
       exact absurd (h ▸ hkd) not_isKDPositive_rankOne_spinOnePsi1;
       exact absurd (h ▸ hkd) not_isKDPositive_rankOne_spinOnePsi2;
       exact absurd (h ▸ hkd) not_isKDPositive_rankOne_spinOnePsi3;
       exact absurd (h ▸ hkd) not_isKDPositive_rankOne_spinOnePsi4;
       exact absurd (h ▸ hkd) not_isKDPositive_rankOne_spinOnePsi5;
       exact absurd (h ▸ hkd) not_isKDPositive_rankOne_spinOnePsi6]
  · rw [mem_pureKDPositiveSet_iff]
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts
      [⟨_, spinOneBasisA.norm_eq_one 0, rfl, isKDPositive_rankOne_self_a _ _ 0⟩,
       ⟨_, spinOneBasisA.norm_eq_one 1, rfl, isKDPositive_rankOne_self_a _ _ 1⟩,
       ⟨_, spinOneBasisA.norm_eq_one 2, rfl, isKDPositive_rankOne_self_a _ _ 2⟩,
       ⟨_, spinOneBasisB.norm_eq_one 0, rfl, isKDPositive_rankOne_self_b _ _ 0⟩,
       ⟨_, spinOneBasisB.norm_eq_one 1, rfl, isKDPositive_rankOne_self_b _ _ 1⟩,
       ⟨_, spinOneBasisB.norm_eq_one 2, rfl, isKDPositive_rankOne_self_b _ _ 2⟩,
       ⟨spinOnePhi1, norm_spinOnePhi1, rfl, isKDPositive_rankOne_spinOnePhi1⟩,
       ⟨spinOnePhi2, norm_spinOnePhi2, rfl, isKDPositive_rankOne_spinOnePhi2⟩,
       ⟨spinOnePhi3, norm_spinOnePhi3, rfl, isKDPositive_rankOne_spinOnePhi3⟩]

end MinimalSupportUncertaintyStates

/-! ### 3. Witness Operator `F_⋆` (`eq:Fstar`, `ex:spin1_traceF`, `eq:TraceFsqu`, `L802`) -/

section WitnessOperatorFStar

private def fStarReal (i j : Fin 3) : ℝ := match i, j with
  | 0, 0 => 2 / 12 | 0, 1 => -2 / 12 | 0, 2 => -3 / 12 | 1, 0 => -2 / 12 | 1, 1 => 6 / 12
  | 1, 2 => -1 / 12 | 2, 0 => -3 / 12 | 2, 1 => -1 / 12 | 2, 2 => 4 / 12
/-- Matrix of witness operator `F_⋆ = (1/12) [[2,-2,-3], [-2,6,-1], [-3,-1,4]]`. -/
def spinOneFStarMat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 2 / 12 | 0, 1 => -2 / 12 | 0, 2 => -3 / 12 | 1, 0 => -2 / 12 | 1, 1 => 6 / 12
  | 1, 2 => -1 / 12 | 2, 0 => -3 / 12 | 2, 1 => -1 / 12 | 2, 2 => 4 / 12
lemma spinOneFStarMat_def : spinOneFStarMat = Matrix.of fun i j ↦ match i, j with
  | 0, 0 => (2 / 12 : ℂ) | 0, 1 => -2 / 12 | 0, 2 => -3 / 12 | 1, 0 => -2 / 12 | 1, 1 => 6 / 12
  | 1, 2 => -1 / 12 | 2, 0 => -3 / 12 | 2, 1 => -1 / 12 | 2, 2 => 4 / 12 := by rfl
@[simp] lemma spinOneFStarMat_apply (i j : Fin 3) : spinOneFStarMat i j = match i, j with
  | 0, 0 => (2 / 12 : ℂ) | 0, 1 => -2 / 12 | 0, 2 => -3 / 12 | 1, 0 => -2 / 12 | 1, 1 => 6 / 12
  | 1, 2 => -1 / 12 | 2, 0 => -3 / 12 | 2, 1 => -1 / 12 | 2, 2 => 4 / 12 := by rfl
private lemma spinOneFStarMat_eq_real (i j : Fin 3) :
    spinOneFStarMat i j = (fStarReal i j : ℂ) := by fin_cases i <;> fin_cases j <;> simp [fStarReal]

/-- Witness operator `F_⋆ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)`. -/
def spinOneFStar : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  spinOneFStarMat.toEuclideanLin
lemma spinOneFStar_def : spinOneFStar = spinOneFStarMat.toEuclideanLin := by rfl
/-- `spinOneFStar` has unit trace (`L788`). -/
theorem trace_spinOneFStar :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) spinOneFStar = 1 := by
  rw [spinOneFStar_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    Matrix.trace_fin_three]; simp only [spinOneFStarMat_apply]; norm_num
/-- `spinOneFStar` is self-adjoint (`L780`). -/
theorem isSymmetric_spinOneFStar : spinOneFStar.IsSymmetric := by
  rw [spinOneFStar_def, Matrix.isSymmetric_toEuclideanLin_iff]; ext i j
  rw [Matrix.conjTranspose_apply, spinOneFStarMat_eq_real, spinOneFStarMat_eq_real,
    RCLike.star_def, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j <;> simp [fStarReal]
/-- `spinOneFStar` is KD-positive wrt `(spinOneBasisA, spinOneBasisB)` (`L802`). -/
theorem isKDPositive_spinOneFStar : IsKDPositive spinOneBasisA spinOneBasisB spinOneFStar := by
  rw [isKDPositive_iff]; intro i j
  have hqd : kdDist spinOneBasisA spinOneBasisB spinOneFStar i j =
      ((uReal i j * (fStarReal i 0 * uReal 0 j + fStarReal i 1 * uReal 1 j +
        fStarReal i 2 * uReal 2 j) : ℝ) : ℂ) := by
    rw [kdDist_apply, inner_spinOneBasisB_spinOneBasisA]
    have hai : ⟪spinOneBasisA i, spinOneFStar (spinOneBasisB j)⟫_ℂ =
        spinOneFStarMat i 0 * spinOneUnitary 0 j + spinOneFStarMat i 1 * spinOneUnitary 1 j +
          spinOneFStarMat i 2 * spinOneUnitary 2 j := by
      rw [spinOneBasisA_def, EuclideanSpace.basisFun_inner, spinOneFStar_def,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, spinOneBasisB_apply, WithLp.ofLp_toLp]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.col_apply]
    rw [hai]; simp only [spinOneUnitary_eq_real, spinOneFStarMat_eq_real]; push_cast; ring
  rw [hqd, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩; fin_cases i <;> fin_cases j <;> simp [uReal, fStarReal] <;> norm_num
/-- `Tr(F_⋆²) = 7 / 12` (`\label{eq:TraceFsqu}`, `L800`). -/
theorem trace_spinOneFStar_sq :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (spinOneFStar * spinOneFStar) = 7 / 12 := by
  rw [spinOneFStar_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change LinearMap.trace ℂ _
    (Matrix.toLin _ _ spinOneFStarMat ∘ₗ Matrix.toLin _ _ spinOneFStarMat) = 7 / 12
  rw [← Matrix.toLin_mul, Matrix.trace_toLin_eq, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, spinOneFStarMat_apply]; norm_num

private lemma trace_spinOneFStar_mul_rankOne_eq (v : EuclideanSpace ℂ (Fin 3)) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (spinOneFStar * (rankOne ℂ v v : _ →ₗ[ℂ] _)) =
      star (v 0) * (spinOneFStarMat 0 0 * v 0 + spinOneFStarMat 0 1 * v 1 +
          spinOneFStarMat 0 2 * v 2) +
        star (v 1) * (spinOneFStarMat 1 0 * v 0 + spinOneFStarMat 1 1 * v 1 +
          spinOneFStarMat 1 2 * v 2) +
        star (v 2) * (spinOneFStarMat 2 0 * v 0 + spinOneFStarMat 2 1 * v 1 +
          spinOneFStarMat 2 2 * v 2) := by
  rw [QuantumInformation.trace_mul_rankOne_self, inner_fin3, spinOneFStar_def]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma trace_spinOneFStar_mul_rankOne_real {v : EuclideanSpace ℂ (Fin 3)} {α : ℝ}
    {c : Fin 3 → ℝ} (hv : ∀ r, v r = ((α * c r : ℝ) : ℂ)) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ v v : _ →ₗ[ℂ] _))).re =
      α ^ 2 *
        (c 0 * (fStarReal 0 0 * c 0 + fStarReal 0 1 * c 1 + fStarReal 0 2 * c 2) +
          c 1 * (fStarReal 1 0 * c 0 + fStarReal 1 1 * c 1 + fStarReal 1 2 * c 2) +
          c 2 * (fStarReal 2 0 * c 0 + fStarReal 2 1 * c 1 + fStarReal 2 2 * c 2)) := by
  rw [trace_spinOneFStar_mul_rankOne_eq]
  simp only [hv, spinOneFStarMat_eq_real, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]; ring

/-- Saturation `Tr(F_⋆ |a_1⟩⟨a_1|) = 1 / 2` (paper's `|a_2⟩`, `L796`). -/
theorem trace_spinOneFStar_mul_rankOne_a1 :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ (spinOneBasisA 1) (spinOneBasisA 1) : _ →ₗ[ℂ] _))).re =
      1 / 2 := by rw [trace_spinOneFStar_mul_rankOne_eq]; simp; norm_num
/-- Saturation `Tr(F_⋆ |b_0⟩⟨b_0|) = 1 / 2` (paper's `|b_1⟩`, `L796`). -/
theorem trace_spinOneFStar_mul_rankOne_b0 :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ (spinOneBasisB 0) (spinOneBasisB 0) : _ →ₗ[ℂ] _))).re =
      1 / 2 := by
  rw [trace_spinOneFStar_mul_rankOne_real (α := 1) (c := fun r ↦ uReal r 0)
    (fun r ↦ by rw [spinOneBasisB_coord, spinOneUnitary_eq_real, one_mul])]
  norm_num [uReal, fStarReal]
/-- Saturation `Tr(F_⋆ |φ_1⟩⟨φ_1|) = 1 / 2` (`L796`). -/
theorem trace_spinOneFStar_mul_rankOne_phi1 :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ spinOnePhi1 spinOnePhi1 : _ →ₗ[ℂ] _))).re = 1 / 2 := by
  rw [spinOnePhi1_eq, trace_spinOneFStar_mul_rankOne_real (α := (Real.sqrt 2)⁻¹)
    (c := fun k ↦ if k = 1 then 1 else if k = 2 then -1 else 0)
    (fun k ↦ phiVec_coord (by decide) k), inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num [fStarReal]
/-- Saturation `Tr(F_⋆ |φ_2⟩⟨φ_2|) = 1 / 2` (`L796`). -/
theorem trace_spinOneFStar_mul_rankOne_phi2 :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ spinOnePhi2 spinOnePhi2 : _ →ₗ[ℂ] _))).re = 1 / 2 := by
  rw [spinOnePhi2_eq, trace_spinOneFStar_mul_rankOne_real (α := (Real.sqrt 2)⁻¹)
    (c := fun k ↦ if k = 0 then 1 else if k = 2 then -1 else 0)
    (fun k ↦ phiVec_coord (by decide) k), inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num [fStarReal]
/-- Saturation `Tr(F_⋆ |φ_3⟩⟨φ_3|) = 1 / 2` (`L796`). -/
theorem trace_spinOneFStar_mul_rankOne_phi3 :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ spinOnePhi3 spinOnePhi3 : _ →ₗ[ℂ] _))).re = 1 / 2 := by
  rw [spinOnePhi3_eq, trace_spinOneFStar_mul_rankOne_real (α := (Real.sqrt 2)⁻¹)
    (c := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0)
    (fun k ↦ phiVec_coord (by decide) k), inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num [fStarReal]
private lemma trace_spinOneFStar_mul_rankOne_psiVec_le_half {i j : Fin 3} (hij : i ≠ j) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (spinOneFStar * (rankOne ℂ (psiVec i j) (psiVec i j) : _ →ₗ[ℂ] _))).re ≤ 1 / 2 := by
  rw [trace_spinOneFStar_mul_rankOne_real (α := (Real.sqrt 5)⁻¹)
    (c := fun k ↦ if k = i then 1 else if k = j then 2 else 0)
    (fun k ↦ psiVec_coord hij k), inv_pow, Real.sq_sqrt (by norm_num)]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals (norm_num [fStarReal])

/-- Bounding hyperplane inequality on all 15 minimal-uncertainty pure states
(`\label{ex:spin1_traceF}`, `L789–796`). -/
theorem trace_spinOneFStar_mul_minimal_le_half
    {ρ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hρ : ρ ∈ spinOneMinimalPureSet) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (spinOneFStar * ρ)).re ≤ 1 / 2 := by
  rw [spinOneMinimalPureSet_def] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · rw [trace_spinOneFStar_mul_rankOne_eq]; simp; norm_num
  · exact le_of_eq trace_spinOneFStar_mul_rankOne_a1
  · rw [trace_spinOneFStar_mul_rankOne_eq]; simp; norm_num
  · exact le_of_eq trace_spinOneFStar_mul_rankOne_b0
  · rw [trace_spinOneFStar_mul_rankOne_real (α := 1) (c := fun r ↦ uReal r 1)
      (fun r ↦ by rw [spinOneBasisB_coord, spinOneUnitary_eq_real, one_mul])]
    norm_num [uReal, fStarReal]
  · rw [trace_spinOneFStar_mul_rankOne_real (α := 1) (c := fun r ↦ uReal r 2)
      (fun r ↦ by rw [spinOneBasisB_coord, spinOneUnitary_eq_real, one_mul])]
    norm_num [uReal, fStarReal]
  exacts
    [le_of_eq trace_spinOneFStar_mul_rankOne_phi1, le_of_eq trace_spinOneFStar_mul_rankOne_phi2,
     le_of_eq trace_spinOneFStar_mul_rankOne_phi3,
     spinOnePsi1_eq ▸ trace_spinOneFStar_mul_rankOne_psiVec_le_half (by decide),
     spinOnePsi2_eq ▸ trace_spinOneFStar_mul_rankOne_psiVec_le_half (by decide),
     spinOnePsi3_eq ▸ trace_spinOneFStar_mul_rankOne_psiVec_le_half (by decide),
     spinOnePsi4_eq ▸ trace_spinOneFStar_mul_rankOne_psiVec_le_half (by decide),
     spinOnePsi5_eq ▸ trace_spinOneFStar_mul_rankOne_psiVec_le_half (by decide),
     spinOnePsi6_eq ▸ trace_spinOneFStar_mul_rankOne_psiVec_le_half (by decide)]

/-- Bounding hyperplane inequality on the entire minimizer set `ℳ_{n_{A,B}^{CR}}`
(`\label{ex:spin1_traceFmixed}`, `L792–795`). -/
theorem trace_spinOneFStar_mul_le_half_of_minimizer
    {ρ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hρ : IsDensityOperator ρ)
    (hmin : supportUncertaintyRoof spinOneBasisA spinOneBasisB ρ = 4) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (spinOneFStar * ρ)).re ≤ 1 / 2 := by
  have hconv : Convex ℝ
      {σ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) |
        (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (spinOneFStar * σ)).re ≤ 1 / 2} := by
    intro σ₁ h₁ σ₂ h₂ u v hu hv _; simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [mul_add, map_add, ← Complex.coe_smul, ← Complex.coe_smul, mul_smul_comm, mul_smul_comm,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]; nlinarith
  have hmem : ρ ∈ convexHull ℝ spinOneMinimalPureSet := by
    rw [← spinOne_minimal_pure_states_eq]
    have hm := minimizers_supportUncertaintyRoof_eq_convexHull completelyIncompatible_spinOne
    simp only [Fintype.card_fin] at hm; norm_num at hm; rw [← hm]; exact ⟨hρ, hmin⟩
  exact convexHull_min (fun _ hσ ↦ trace_spinOneFStar_mul_minimal_le_half hσ) hconv hmem

end WitnessOperatorFStar

/-! ### 4. Counterexample Family `ρ_λ`, Eigenvalues, and Strict Inclusions -/

section CounterexampleFamily

/-- One-parameter family `ρ_λ = λ F_⋆ + ((1 - λ)/3) (|a_1⟩⟨a_1| + |b_0⟩⟨b_0| + |φ_3⟩⟨φ_3|)`
(`\label{eq:conv}`, `L805`). -/
def spinOneRho (l : ℝ) : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  l • spinOneFStar + ((1 - l) / 3) •
    ((rankOne ℂ (spinOneBasisA 1) (spinOneBasisA 1) : _ →ₗ[ℂ] _) +
      (rankOne ℂ (spinOneBasisB 0) (spinOneBasisB 0) : _ →ₗ[ℂ] _) +
      (rankOne ℂ spinOnePhi3 spinOnePhi3 : _ →ₗ[ℂ] _))
lemma spinOneRho_def (l : ℝ) :
    spinOneRho l = l • spinOneFStar + ((1 - l) / 3) •
      ((rankOne ℂ (spinOneBasisA 1) (spinOneBasisA 1) : _ →ₗ[ℂ] _) +
        (rankOne ℂ (spinOneBasisB 0) (spinOneBasisB 0) : _ →ₗ[ℂ] _) +
        (rankOne ℂ spinOnePhi3 spinOnePhi3 : _ →ₗ[ℂ] _)) := by rfl

/-- Explicit `3 × 3` matrix representation of `spinOneRho l` (`1/108` times entries). -/
def spinOneRhoMat (l : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (22 - 4 * ↑l) / 108 | 0, 1 => (8 * ↑l - 26) / 108 | 0, 2 => (-19 * ↑l - 8) / 108
    | 1, 0 => (8 * ↑l - 26) / 108 | 1, 1 => (70 - 16 * ↑l) / 108 | 1, 2 => (16 - 25 * ↑l) / 108
    | 2, 0 => (-19 * ↑l - 8) / 108 | 2, 1 => (16 - 25 * ↑l) / 108 | 2, 2 => (20 * ↑l + 16) / 108
lemma spinOneRhoMat_def (l : ℝ) : spinOneRhoMat l =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (22 - 4 * ↑l) / 108 | 0, 1 => (8 * ↑l - 26) / 108 | 0, 2 => (-19 * ↑l - 8) / 108
      | 1, 0 => (8 * ↑l - 26) / 108 | 1, 1 => (70 - 16 * ↑l) / 108 | 1, 2 => (16 - 25 * ↑l) / 108
      | 2, 0 => (-19 * ↑l - 8) / 108 | 2, 1 => (16 - 25 * ↑l) / 108 | 2, 2 => (20 * ↑l + 16) / 108
    := by rfl
@[simp] lemma spinOneRhoMat_apply (l : ℝ) (i j : Fin 3) : spinOneRhoMat l i j =
    match i, j with
      | 0, 0 => (22 - 4 * ↑l) / 108 | 0, 1 => (8 * ↑l - 26) / 108 | 0, 2 => (-19 * ↑l - 8) / 108
      | 1, 0 => (8 * ↑l - 26) / 108 | 1, 1 => (70 - 16 * ↑l) / 108 | 1, 2 => (16 - 25 * ↑l) / 108
      | 2, 0 => (-19 * ↑l - 8) / 108 | 2, 1 => (16 - 25 * ↑l) / 108 | 2, 2 => (20 * ↑l + 16) / 108
    := by rfl

/-- Decomposition of `spinOneRhoMat l` into `l • spinOneFStarMat` and the three rank-one
projectors. -/
theorem spinOneRhoMat_eq (l : ℝ) :
    spinOneRhoMat l = l • spinOneFStarMat + ((1 - l) / 3) •
      (QuantumInformation.ketbraMatrix (spinOneBasisA 1).ofLp +
        QuantumInformation.ketbraMatrix (spinOneBasisB 0).ofLp +
        QuantumInformation.ketbraMatrix spinOnePhi3.ofLp) := by
  have hphi_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hphi_star : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    QuantumInformation.ketbraMatrix_apply]
  change _ = _ * spinOneFStarMat i j + _ *
    ((spinOneBasisA 1 i * star (spinOneBasisA 1 j) +
      spinOneBasisB 0 i * star (spinOneBasisB 0 j)) + spinOnePhi3 i * star (spinOnePhi3 j))
  rw [spinOneBasisA_coord 1 i, spinOneBasisA_coord 1 j, spinOneBasisB_coord 0 i,
    spinOneBasisB_coord 0 j, spinOnePhi3_eq, phiVec_coord (by decide) i,
    phiVec_coord (by decide) j, star_spinOneUnitary]
  fin_cases i <;> fin_cases j <;>
    simp [spinOneFStarMat_apply, spinOneUnitary_apply, hphi_star] <;>
    ring_nf <;> rw [hphi_sq] <;> ring
/-- `(spinOneRhoMat l).toEuclideanLin = spinOneRho l`. -/
theorem toEuclideanLin_spinOneRhoMat (l : ℝ) :
    (spinOneRhoMat l).toEuclideanLin = spinOneRho l := by
  rw [spinOneRhoMat_eq, map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
    Complex.coe_smul, Complex.coe_smul, map_add, map_add,
    QuantumInformation.toEuclideanLin_ketbraMatrix,
    QuantumInformation.toEuclideanLin_ketbraMatrix,
    QuantumInformation.toEuclideanLin_ketbraMatrix]; rfl
/-- `spinOneRhoMat l` is Hermitian for every `l : ℝ`. -/
theorem isHermitian_spinOneRhoMat (l : ℝ) : (spinOneRhoMat l).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [spinOneRhoMat_apply, RCLike.star_def, Complex.conj_ofReal]
/-- `spinOneRhoMat l` has unit trace for every `l : ℝ` (`L808`). -/
theorem trace_spinOneRhoMat (l : ℝ) : (spinOneRhoMat l).trace = 1 := by
  rw [Matrix.trace_fin_three]; simp only [spinOneRhoMat_apply]; ring

/-- First eigenvalue `r₁(λ) = (7λ + 2) / 18` of `ρ_λ` (`L811`). -/
def spinOneRhoEig1 (l : ℝ) : ℝ := (7 * l + 2) / 18
/-- Second eigenvalue `r₂(λ) = (√(7λ² - 32λ + 160) - 7λ + 16) / 36` of `ρ_λ` (`L812`). -/
def spinOneRhoEig2 (l : ℝ) : ℝ := (Real.sqrt (7 * l ^ 2 - 32 * l + 160) - 7 * l + 16) / 36
/-- Third eigenvalue `r₃(λ) = (-√(7λ² - 32λ + 160) - 7λ + 16) / 36` of `ρ_λ` (`L813`). -/
def spinOneRhoEig3 (l : ℝ) : ℝ := (-Real.sqrt (7 * l ^ 2 - 32 * l + 160) - 7 * l + 16) / 36
lemma spinOneRhoEig1_def (l : ℝ) : spinOneRhoEig1 l = (7 * l + 2) / 18 := by rfl
lemma spinOneRhoEig2_def (l : ℝ) :
    spinOneRhoEig2 l = (Real.sqrt (7 * l ^ 2 - 32 * l + 160) - 7 * l + 16) / 36 := by rfl
lemma spinOneRhoEig3_def (l : ℝ) :
    spinOneRhoEig3 l = (-Real.sqrt (7 * l ^ 2 - 32 * l + 160) - 7 * l + 16) / 36 := by rfl

private lemma charpoly_sym_fin_three (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h10 : M 1 0 = M 0 1) (h20 : M 2 0 = M 0 2) (h21 : M 2 1 = M 1 2) :
    M.charpoly = Polynomial.X ^ 3 - Polynomial.C (M 0 0 + M 1 1 + M 2 2) * Polynomial.X ^ 2 +
      Polynomial.C (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
        M 0 1 ^ 2 - M 0 2 ^ 2 - M 1 2 ^ 2) * Polynomial.X -
      Polynomial.C (M 0 0 * M 1 1 * M 2 2 + (M 0 1 * M 0 2 * M 1 2 + M 0 1 * M 0 2 * M 1 2) -
        M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) := by
  have hcm : M.charmatrix = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => Polynomial.X - Polynomial.C (M 0 0) | 0, 1 => -Polynomial.C (M 0 1)
      | 0, 2 => -Polynomial.C (M 0 2) | 1, 0 => -Polynomial.C (M 0 1)
      | 1, 1 => Polynomial.X - Polynomial.C (M 1 1) | 1, 2 => -Polynomial.C (M 1 2)
      | 2, 0 => -Polynomial.C (M 0 2) | 2, 1 => -Polynomial.C (M 1 2)
      | 2, 2 => Polynomial.X - Polynomial.C (M 2 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.diagonal, h10, h20, h21]
  rw [Matrix.charpoly, hcm, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
    Polynomial.C_pow]; ring

/-- Exact characteristic polynomial factorization of `spinOneRhoMat l` (`L810–813`). -/
theorem charpoly_spinOneRhoMat (l : ℝ) :
    (spinOneRhoMat l).charpoly =
      (Polynomial.X - Polynomial.C (spinOneRhoEig1 l : ℂ)) *
        (Polynomial.X - Polynomial.C (spinOneRhoEig2 l : ℂ)) *
        (Polynomial.X - Polynomial.C (spinOneRhoEig3 l : ℂ)) := by
  have hdisc_nn : 0 ≤ 7 * l ^ 2 - 32 * l + 160 := by nlinarith [sq_nonneg (7 * l - 16)]
  have hsum : (spinOneRhoEig2 l : ℂ) + (spinOneRhoEig3 l : ℂ) = (((16 - 7 * l) / 18 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]; congr 1; simp only [spinOneRhoEig2_def, spinOneRhoEig3_def]; ring
  have hprod : (spinOneRhoEig2 l : ℂ) * (spinOneRhoEig3 l : ℂ) =
      (((7 * l ^ 2 - 32 * l + 16) / 216 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; simp only [spinOneRhoEig2_def, spinOneRhoEig3_def]
    calc _ = ((-7 * l + 16) ^ 2 - (Real.sqrt (7 * l ^ 2 - 32 * l + 160)) ^ 2) / 1296 := by ring
      _ = ((-7 * l + 16) ^ 2 - (7 * l ^ 2 - 32 * l + 160)) / 1296 := by rw [Real.sq_sqrt hdisc_nn]
      _ = (7 * l ^ 2 - 32 * l + 16) / 216 := by ring
  let r1 : ℂ := (spinOneRhoEig1 l : ℂ)
  let s23 : ℂ := (((16 - 7 * l) / 18 : ℝ) : ℂ)
  let p23 : ℂ := (((7 * l ^ 2 - 32 * l + 16) / 216 : ℝ) : ℂ)
  have hRHS : (Polynomial.X - Polynomial.C r1) *
        (Polynomial.X - Polynomial.C (spinOneRhoEig2 l : ℂ)) *
        (Polynomial.X - Polynomial.C (spinOneRhoEig3 l : ℂ)) =
      Polynomial.X ^ 3 - Polynomial.C (r1 + s23) * Polynomial.X ^ 2 +
        Polynomial.C (r1 * s23 + p23) * Polynomial.X - Polynomial.C (r1 * p23) := by
    rw [mul_assoc, show (Polynomial.X - Polynomial.C (spinOneRhoEig2 l : ℂ)) *
        (Polynomial.X - Polynomial.C (spinOneRhoEig3 l : ℂ)) =
      Polynomial.X ^ 2 - Polynomial.C s23 * Polynomial.X + Polynomial.C p23 by
        dsimp only [s23, p23]; rw [← hsum, ← hprod]
        simp only [Polynomial.C_add, Polynomial.C_mul]; ring]
    simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  let M := spinOneRhoMat l
  have hc1 : M 0 0 + M 1 1 + M 2 2 = r1 + s23 := by
    simp only [M, spinOneRhoMat_apply, r1, s23, spinOneRhoEig1]; push_cast; ring
  have hc2 : M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
      M 0 1 ^ 2 - M 0 2 ^ 2 - M 1 2 ^ 2 = r1 * s23 + p23 := by
    simp only [M, spinOneRhoMat_apply, r1, s23, p23, spinOneRhoEig1]; push_cast; ring
  have hc3 : M 0 0 * M 1 1 * M 2 2 + (M 0 1 * M 0 2 * M 1 2 + M 0 1 * M 0 2 * M 1 2) -
      M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2 = r1 * p23 := by
    simp only [M, spinOneRhoMat_apply, r1, p23, spinOneRhoEig1]; push_cast; ring
  rw [charpoly_sym_fin_three M (by simp [M]) (by simp [M]) (by simp [M]), hRHS, hc1, hc2, hc3]

private lemma eig_nonneg_iff (l : ℝ) :
    (0 ≤ spinOneRhoEig1 l ∧ 0 ≤ spinOneRhoEig2 l ∧ 0 ≤ spinOneRhoEig3 l) ↔
      l ∈ Set.Icc (-2 / 7 : ℝ) (4 / 7) := by
  have hdisc_nn : 0 ≤ 7 * l ^ 2 - 32 * l + 160 := by nlinarith [sq_nonneg (7 * l - 16)]
  have h1_iff : 0 ≤ spinOneRhoEig1 l ↔ -2 / 7 ≤ l := by
    rw [spinOneRhoEig1_def]; constructor <;> intro h <;> linarith
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1_iff.mp h1, ?_⟩, fun ⟨hl1, hl2⟩ ↦ ⟨h1_iff.mpr hl1, ?_, ?_⟩⟩
  · rw [spinOneRhoEig3_def] at h3
    have hsqrt_le : Real.sqrt (7 * l ^ 2 - 32 * l + 160) ≤ 16 - 7 * l := by linarith
    have h16_nn : 0 ≤ 16 - 7 * l := (Real.sqrt_nonneg _).trans hsqrt_le
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt hdisc_nn] at hsq_le
    nlinarith [show 0 ≤ (7 * l - 4) * (l - 4) by linarith]
  · rw [spinOneRhoEig2_def]; linarith [Real.sqrt_nonneg (7 * l ^ 2 - 32 * l + 160)]
  · rw [spinOneRhoEig3_def]
    have hfac : 0 ≤ 6 * (7 * l - 4) * (l - 4) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hsqrt_le : Real.sqrt (7 * l ^ 2 - 32 * l + 160) ≤ 16 - 7 * l :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Positive semidefiniteness characterization: `(spinOneRhoMat l).PosSemidef ↔ l ∈ [-2/7, 4/7]`. -/
theorem posSemidef_spinOneRhoMat_iff (l : ℝ) :
    (spinOneRhoMat l).PosSemidef ↔ l ∈ Set.Icc (-2 / 7 : ℝ) (4 / 7) := by
  have hH := isHermitian_spinOneRhoMat l
  rw [hH.posSemidef_iff_eigenvalues_nonneg, ← eig_nonneg_iff l]
  have hroots :
      Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val =
        {(spinOneRhoEig1 l : ℂ), (spinOneRhoEig2 l : ℂ), (spinOneRhoEig3 l : ℂ)} := by
    rw [← hH.roots_charpoly_eq_eigenvalues, charpoly_spinOneRhoMat,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  refine ⟨fun hnn ↦ ?_, fun ⟨h1, h2, h3⟩ i ↦ ?_⟩
  · have hmem : ∀ r : ℝ, (r : ℂ) ∈ ({(spinOneRhoEig1 l : ℂ), (spinOneRhoEig2 l : ℂ),
        (spinOneRhoEig3 l : ℂ)} : Multiset ℂ) → 0 ≤ r := fun r hr ↦ by
      rw [← hroots, Multiset.mem_map] at hr; obtain ⟨i, -, hi⟩ := hr
      exact (Complex.ofReal_injective hi) ▸ hnn i
    exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  · have hi : ((hH.eigenvalues i : ℝ) : ℂ) ∈ ({(spinOneRhoEig1 l : ℂ), (spinOneRhoEig2 l : ℂ),
        (spinOneRhoEig3 l : ℂ)} : Multiset ℂ) := by
      rw [← hroots, Multiset.mem_map]; exact ⟨i, Finset.mem_univ i, rfl⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Complex.ofReal_inj] at hi
    rcases hi with h | h | h <;> rw [h] <;> assumption
/-- On `[0, 1]`, `spinOneRhoMat l` is positive semidefinite iff `l ≤ 4 / 7` (`L815–819`). -/
theorem posSemidef_spinOneRhoMat_iff_le_of_mem_Icc {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    (spinOneRhoMat l).PosSemidef ↔ l ≤ 4 / 7 := by
  rw [posSemidef_spinOneRhoMat_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [hl.1], h⟩⟩
/-- For `l ∈ [-2/7, 4/7]`, `spinOneRho l` is a density operator (`L819`). -/
theorem isDensityOperator_spinOneRho {l : ℝ} (hl : l ∈ Set.Icc (-2 / 7 : ℝ) (4 / 7)) :
    IsDensityOperator (spinOneRho l) := by
  rw [← toEuclideanLin_spinOneRhoMat,
    ← QuantumInformation.isDensityMatrix_iff_isDensityOperator_toEuclideanLin]
  exact ⟨(posSemidef_spinOneRhoMat_iff l).mpr hl, trace_spinOneRhoMat l⟩
/-- For `l ∈ [0, 4/7]`, `spinOneRho l` is a KD-positive density operator (`L808`, `L819`). -/
theorem spinOneRho_mem_kdPositiveSet {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) (4 / 7)) :
    spinOneRho l ∈ kdPositiveSet spinOneBasisA spinOneBasisB := by
  rw [mem_kdPositiveSet_iff]; refine ⟨isDensityOperator_spinOneRho ⟨by linarith [hl.1], hl.2⟩, ?_⟩
  rw [spinOneRho_def]
  exact isKDPositive_add (isKDPositive_smul hl.1 isKDPositive_spinOneFStar)
    (isKDPositive_smul (by linarith [hl.2] : 0 ≤ (1 - l) / 3) (isKDPositive_add
      (isKDPositive_add (isKDPositive_rankOne_self_a _ _ 1) (isKDPositive_rankOne_self_b _ _ 0))
      isKDPositive_rankOne_spinOnePhi3))
/-- Exact evaluation `Re Tr(F_⋆ ρ_λ) = 1 / 2 + λ / 12` (`L821`). -/
theorem trace_spinOneFStar_mul_spinOneRho (l : ℝ) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (spinOneFStar * spinOneRho l)).re =
      1 / 2 + l / 12 := by
  rw [spinOneRho_def, mul_add, map_add, ← Complex.coe_smul, ← Complex.coe_smul,
    mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_add, mul_add, map_add, map_add, trace_spinOneFStar_sq,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
    trace_spinOneFStar_mul_rankOne_a1, trace_spinOneFStar_mul_rankOne_b0,
    trace_spinOneFStar_mul_rankOne_phi3]; norm_num; ring

/-- **Refutation of `\label{eq:question2}` and separation of `conv(E_{KD+}^{pure})` from
`E_{KD+}` (`L823–827`, `L529`)**: for every `l ∈ (0, 4/7]`, `spinOneRho l` is KD-positive,
has `4 < supportUncertaintyRoof`, does not lie in `convexHull ℝ (pureKDPositiveSet ...)`, and
satisfies `totalKDNonpositivity = 1 < totalKDNonpositivityRoof`. -/
theorem spinOne_counterexample_question2 {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) (4 / 7)) :
    spinOneRho l ∈ kdPositiveSet spinOneBasisA spinOneBasisB ∧
      4 < supportUncertaintyRoof spinOneBasisA spinOneBasisB (spinOneRho l) ∧
      spinOneRho l ∉ convexHull ℝ (pureKDPositiveSet spinOneBasisA spinOneBasisB) ∧
      totalKDNonpositivity spinOneBasisA spinOneBasisB (spinOneRho l) = 1 ∧
      1 < totalKDNonpositivityRoof spinOneBasisA spinOneBasisB (spinOneRho l) := by
  have hkd := spinOneRho_mem_kdPositiveSet ⟨hl.1.le, hl.2⟩
  have hdens := ((mem_kdPositiveSet_iff _ _ _).mp hkd).1
  have hge4 : 4 ≤ supportUncertaintyRoof spinOneBasisA spinOneBasisB (spinOneRho l) := by
    have h := card_add_one_le_supportUncertaintyRoof_of_completelyIncompatible
      completelyIncompatible_spinOne hdens
    simp only [Fintype.card_fin] at h; norm_num at h; exact h
  have hgt4 : 4 < supportUncertaintyRoof spinOneBasisA spinOneBasisB (spinOneRho l) := by
    refine lt_of_le_of_ne hge4 fun h4 ↦ ?_
    have hle := trace_spinOneFStar_mul_le_half_of_minimizer hdens h4.symm
    rw [trace_spinOneFStar_mul_spinOneRho] at hle; linarith [hl.1]
  have hnot_conv : spinOneRho l ∉ convexHull ℝ (pureKDPositiveSet spinOneBasisA spinOneBasisB) := by
    intro hmem
    have h4 :=
      supportUncertaintyRoof_eq_card_add_one_of_completelyIncompatible_of_mem_conv_pureKDPositiveSet
        completelyIncompatible_spinOne hmem
    simp only [Fintype.card_fin] at h4; norm_num at h4; linarith
  obtain ⟨hN1, hNcr⟩ := totalKDNonpositivity_lt_roof_of_mem_sdiff spinOneBasisA spinOneBasisB
    ⟨hkd, hnot_conv⟩
  exact ⟨hkd, hgt4, hnot_conv, hN1, hNcr⟩

private lemma phi1_not_mem_basisProj :
    (rankOne ℂ spinOnePhi1 spinOnePhi1 :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∉
      basisProjSetA spinOneBasisA ∪ basisProjSetB spinOneBasisB := by
  simp only [Set.mem_union, mem_basisProjSetA_iff, mem_basisProjSetB_iff]
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rintro (⟨i, hi⟩ | ⟨j, hj⟩)
  · have hev := congrArg (fun T : _ →ₗ[ℂ] _ ↦
        (⟪spinOneBasisA i, T (spinOneBasisA i)⟫_ℂ).re) hi
    have ha : ⟪spinOneBasisA i, spinOnePhi1⟫_ℂ =
        (((Real.sqrt 2)⁻¹ * (if i = 1 then 1 else if i = 2 then -1 else 0) : ℝ) : ℂ) := by
      rw [spinOneBasisA_def, EuclideanSpace.basisFun_inner, spinOnePhi1_eq]
      exact phiVec_coord (by decide) i
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_right,
      spinOneBasisA.inner_eq_ite, ↓reduceIte, mul_one, Complex.one_re,
      ← inner_conj_symm spinOnePhi1, ha, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hev
    rw [← sq, mul_pow, hsq] at hev; fin_cases i <;> norm_num at hev
  · have hev := congrArg (fun T : _ →ₗ[ℂ] _ ↦
        (⟪spinOneBasisB j, T (spinOneBasisB j)⟫_ℂ).re) hj
    have hb : ⟪spinOneBasisB j, spinOnePhi1⟫_ℂ =
        (((Real.sqrt 2)⁻¹ * (uReal 1 j - uReal 2 j) : ℝ) : ℂ) := by
      rw [spinOnePhi1_eq, inner_basisB_phiVec, spinOneUnitary_eq_real, spinOneUnitary_eq_real]
      push_cast; rfl
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_right,
      spinOneBasisB.inner_eq_ite, ↓reduceIte, mul_one, Complex.one_re,
      ← inner_conj_symm spinOnePhi1, hb, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hev
    rw [← sq, mul_pow, hsq] at hev; fin_cases j <;> simp [uReal] at hev <;> norm_num at hev

private lemma convexHull_extremePoints_kdPositiveSet_spinOne :
    convexHull ℝ ((kdPositiveSet spinOneBasisA spinOneBasisB).extremePoints ℝ) =
      kdPositiveSet spinOneBasisA spinOneBasisB := by
  have hhull_ext := Convex.convexHull_extremePoints (isCompact_kdPositiveHermSet spinOneBasisA
    spinOneBasisB) (convex_kdPositiveHermSet spinOneBasisA spinOneBasisB)
  have hback : ∀ σ ∈ kdPositiveSet spinOneBasisA spinOneBasisB,
      ∃ Y, Matrix.HermFrobenius.toLinearMap spinOneBasisA Y = σ := fun σ hσ ↦
    ⟨Matrix.HermFrobenius.ofIsSymmetric spinOneBasisA σ
      ((mem_kdPositiveSet_iff _ _ _).mp hσ).1.isPositive.isSymmetric,
      Matrix.HermFrobenius.toLinearMap_ofIsSymmetric _ _ _⟩
  have hext_iff : ∀ X, X ∈ (kdPositiveHermSet spinOneBasisA spinOneBasisB).extremePoints ℝ ↔
      Matrix.HermFrobenius.toLinearMap spinOneBasisA X ∈
        (kdPositiveSet spinOneBasisA spinOneBasisB).extremePoints ℝ := fun X ↦
    TauCeti.mem_extremePoints_iff_linearMap_mem_extremePoints X IsExtreme.rfl
      (Matrix.HermFrobenius.toLinearMap spinOneBasisA)
      (Matrix.HermFrobenius.toLinearMap_injective spinOneBasisA)
      (fun Y ↦ toLinearMap_mem_kdPositiveSet_iff spinOneBasisA spinOneBasisB Y)
      (fun Y hY ↦ (toLinearMap_mem_kdPositiveSet_iff spinOneBasisA spinOneBasisB Y).mpr hY) hback
  have himg_ext : Matrix.HermFrobenius.toLinearMap spinOneBasisA ''
      (kdPositiveHermSet spinOneBasisA spinOneBasisB).extremePoints ℝ =
      (kdPositiveSet spinOneBasisA spinOneBasisB).extremePoints ℝ := by
    ext ρ; refine ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (hext_iff X).mp hX, fun hρ ↦ ?_⟩
    obtain ⟨X, hEq⟩ := hback ρ (extremePoints_subset hρ)
    exact ⟨X, (hext_iff X).mpr (hEq.symm ▸ hρ), hEq⟩
  rw [← himg_ext, ← LinearMap.image_convexHull, hhull_ext, image_toLinearMap_kdPositiveHermSet]

/-- **Strict inclusions `\label{eq:sharpincl}` (`L352`, `L398`, `L823–827`)**: in the spin-1 system,
all inclusions `basisProjSetA ∪ basisProjSetB ⊂ pureKDPositiveSet ⊂ (kdPositiveSet).extremePoints`
and `convexHull ℝ pureKDPositiveSet ⊂ kdPositiveSet` are strict, and neither `kdPositiveSet` nor
the minimizer set `{ρ | IsDensityOperator ρ ∧ supportUncertaintyRoof = 4}` contains the other. -/
theorem spinOne_strict_inclusions :
    basisProjSetA spinOneBasisA ∪ basisProjSetB spinOneBasisB ⊂
        pureKDPositiveSet spinOneBasisA spinOneBasisB ∧
      convexHull ℝ (pureKDPositiveSet spinOneBasisA spinOneBasisB) ⊂
        kdPositiveSet spinOneBasisA spinOneBasisB ∧
      pureKDPositiveSet spinOneBasisA spinOneBasisB ⊂
        (kdPositiveSet spinOneBasisA spinOneBasisB).extremePoints ℝ ∧
      ¬ (kdPositiveSet spinOneBasisA spinOneBasisB ⊆
          {ρ | IsDensityOperator ρ ∧
            supportUncertaintyRoof spinOneBasisA spinOneBasisB ρ = 4}) ∧
      ¬ ({ρ | IsDensityOperator ρ ∧
            supportUncertaintyRoof spinOneBasisA spinOneBasisB ρ = 4} ⊆
          kdPositiveSet spinOneBasisA spinOneBasisB) := by
  obtain ⟨hkd_w, hgt4_w, hnot_conv_w, -, -⟩ :=
    spinOne_counterexample_question2 (l := (4 / 7 : ℝ)) ⟨by norm_num, le_rfl⟩
  refine ⟨⟨basisProj_union_subset_pureKDPositiveSet _ _, fun hsub ↦ phi1_not_mem_basisProj
      (hsub ((mem_pureKDPositiveSet_iff _ _ _).mpr
        ⟨spinOnePhi1, norm_spinOnePhi1, rfl, isKDPositive_rankOne_spinOnePhi1⟩))⟩,
    ⟨(convexHull_basisProj_subset_convexHull_pureKDPositiveSet_subset_kdPositiveSet _ _).2,
      fun hsub ↦ hnot_conv_w (hsub hkd_w)⟩,
    ⟨pureKDPositiveSet_subset_extremePoints_kdPositiveSet _ _, fun hsub ↦ by
      have hc := convexHull_mono (𝕜 := ℝ) hsub
      rw [convexHull_extremePoints_kdPositiveSet_spinOne] at hc; exact hnot_conv_w (hc hkd_w)⟩,
    fun hsub ↦ hgt4_w.ne' (hsub hkd_w).2, fun hsub ↦ ?_⟩
  have hm : (rankOne ℂ spinOnePsi1 spinOnePsi1 : _ →ₗ[ℂ] _) ∈ spinOneMinimalPureSet := by
    simp [spinOneMinimalPureSet_def]
  rw [← spinOne_minimal_pure_states_eq] at hm
  have hmin_eq := minimizers_supportUncertaintyRoof_eq_convexHull completelyIncompatible_spinOne
  simp only [Fintype.card_fin] at hmin_eq; norm_num at hmin_eq
  have hm2 := subset_convexHull ℝ _ hm; rw [← hmin_eq] at hm2
  exact not_isKDPositive_rankOne_spinOnePsi1 ((mem_kdPositiveSet_iff _ _ _).mp
    (hsub (by simpa only [QuantumInformation.isDensityOperator_iff] using hm2))).2

end CounterexampleFamily

end Papers.arxiv_2407_04558
