module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11013.SymA
public import Papers.arxiv_2412_11013.ColoredTableauxExamples

/-!
# Colored Schur and Colored Dual Schur Bases (`PSymA` and `SymA`)

Formalization of Section 5 (*The colored Schur and colored dual Schur functions*,
`main.tex` L2594–L2660) of Spencer Daugherty's paper *A Hopf algebra generalization of the
symmetric functions in partially commutative variables* (`arXiv:2412.11013v1`), under standard Lean
axioms.

## Main declarations

- **Colored dual Schur functions (`SymA A`)**: `coloredDualSchur`, `symACoeffM_coloredDualSchur`,
  `coloredDualSchur_mem_symAGrade`, `coloredDualSchur_eq_sum_of_superset`,
  `symAM_eq_sum_coloredDualSchur`, `coloredDualSchurBasis`.
- **Colored Schur functions (`PSymA A`) & duality**: `coloredSchur`, `psymACoeffH_coloredSchur`,
  `coloredSchur_mem_psymAGrade`, `psymASymAPairing_coloredSchur_coloredDualSchur`,
  `areDualBases_coloredSchur_coloredDualSchur`, `psymAH_eq_sum_coloredKostka_coloredSchur`,
  `coloredSchurBasis`, `areDualBases_coloredSchurBasis_coloredDualSchurBasis`,
  `coloredSchur_unique_dual`, `coloredDualSchur_unique_dual`.
- **Unary alphabet correspondence**: `symAUncolor_coloredDualSchur`, `psymAUncolor_coloredSchur`,
  `symAUncolor_coloredDualSchur_of_card_eq_one`, `psymAUncolor_coloredSchur_of_card_eq_one`.
- **Worked examples**: `example_L2610_coloredDualSchur`, `example_L2630_monomial_not_cssyt_type`,
  `ex2657Q311`, `coloredKostka_ex2657_311`, `coloredKostka_ex2657_eq_zero_of_not_mem`,
  `example_L2657_coloredDualSchur`, `example_L2657_symAUncolor`, `example_L2657_erratum_ne`.

## Source correspondence

- `arXiv:2412.11013v1`, Section 5 (`\label{sec:colorschur}`, `main.tex` L2594–L2660):
  - Definition L2607: `coloredDualSchur`, `symACoeffM_coloredDualSchur`,
    `coloredDualSchur_eq_sum_of_superset`.
  - Example 5.3 (`L2610–L2631`): `example_L2610_coloredDualSchur`,
    `example_L2630_monomial_not_cssyt_type`.
  - Proposition L2633: `linearIndependent_coloredDualSchur`, `span_coloredDualSchur`,
    `coloredDualSchurBasis`.
  - Definition L2643: `coloredSchur`, `areDualBases_coloredSchur_coloredDualSchur`,
    `psymAH_eq_sum_coloredKostka_coloredSchur`, `coloredSchurBasis`, `coloredSchur_unique_dual`.
  - Proposition L2647: `symAUncolor_coloredDualSchur`, `psymAUncolor_coloredSchur`.
  - Example 5.7 (`L2657–L2659`): `example_L2657_coloredDualSchur`, `example_L2657_symAUncolor`,
    `example_L2657_erratum_ne`.

## Formalization Notes

- Example 5.3 (`main.tex` L2630) writes `s^*_{(a, ba)} = m_{(a, ba)} + m_{(a, b, a)}`, where
  `(a, ba)` and `(a, b, a)` violate the weakly decreasing graded lexicographic order of p-sentences
  (`main.tex` L472). Replacing `(a, ba)` with the valid p-sentence `P = (ba, a)` still yields a
  term `x_{a, 1} x_{ba, 2}` (from `m_{(ba, a)}`) whose sentence `(a, ba)` cannot be the type of any
  CSSYT of shape `P` (`example_L2630_monomial_not_cssyt_type`).
- Example 5.7 (`main.tex` L2658) omits the term `+ m_{(aaa, a, a)}` in `s^*_{(aaa, aa)}` (and
  correspondingly `+ m_{(3, 1, 1)}` in `s_{(3, 2)}`): `K_{(3,2),(3,1,1)} = 1` via the unique SSYT
  with first row `1, 1, 1` and second row `2, 3` (`coloredKostka_ex2657_311`,
  `example_L2657_erratum_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open Finset

/-! ### Part 1: Colored Dual Schur Functions in `SymA` (`main.tex` Definition L2607) -/

section ColoredDualSchurDefs

variable {A : Type*} [LinearOrder A] [Fintype A]

/-- The colored dual Schur function `s^*_P = ∑_Q \mathcal{K}_{P, Q} m_Q` in `SymA A`
(`main.tex` Definition L2607), summed over p-sentences `Q` of size `P.size`. -/
noncomputable def coloredDualSchur (P : PSentence A) : SymA A :=
  ∑ Q ∈ psentencesOfSize P.size, (coloredKostka P Q.toSentence : ℚ) • symAM Q

theorem coloredDualSchur_def (P : PSentence A) :
    coloredDualSchur P =
      ∑ Q ∈ psentencesOfSize P.size, (coloredKostka P Q.toSentence : ℚ) • symAM Q := rfl

private lemma sum_psentencesOfSize {β : Type*} [AddCommMonoid β] (n : ℕ) (f : PSentence A → β) :
    (∑ Q ∈ psentencesOfSize n, f Q) = ∑ Q : {Q : PSentence A // Q.size = n}, f Q.1 := by
  symm
  refine Finset.sum_bij (fun Q _ ↦ Q.1) (fun Q _ ↦ mem_psentencesOfSize_iff.mpr Q.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun Q hQ ↦ ⟨⟨Q, mem_psentencesOfSize_iff.mp hQ⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

theorem coloredDualSchur_eq_sum_subtype_self (P : PSentence A) :
    coloredDualSchur P =
      ∑ Q : {Q : PSentence A // Q.size = P.size},
        (coloredKostkaMatrix A ℚ P.size ⟨P, rfl⟩ Q) • symAM Q.1 := by
  rw [coloredDualSchur_def, sum_psentencesOfSize]
  rfl

theorem coloredDualSchur_eq_sum_of_size_eq {n : ℕ} {P : PSentence A} (hP : P.size = n) :
    coloredDualSchur P =
      ∑ Q : {Q : PSentence A // Q.size = n},
        (coloredKostkaMatrix A ℚ n ⟨P, hP⟩ Q) • symAM Q.1 := by
  subst hP
  exact coloredDualSchur_eq_sum_subtype_self P

/-- Coefficient of `m_Q` in `s^*_P` equals `\mathcal{K}_{P, Q}` for every p-sentence `Q`. -/
@[simp]
theorem symACoeffM_coloredDualSchur (P Q : PSentence A) :
    symACoeffM Q (coloredDualSchur P) = (coloredKostka P Q.toSentence : ℚ) := by
  rw [coloredDualSchur_def, map_sum]
  simp only [map_smul, symACoeffM_symAM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hQ : Q.size = P.size
  · rw [Finset.sum_eq_single Q (fun _ _ hne ↦ ite_eq_right hne)
      (fun hnot ↦ absurd (mem_psentencesOfSize_iff.mpr hQ) hnot), ite_eq_left rfl]
  · have h0 : coloredKostka P Q.toSentence = 0 := by
      by_contra hne
      exact hQ (by simpa [PSentence.size_def] using size_eq_of_coloredKostka_ne_zero hne)
    rw [h0, Nat.cast_zero]
    exact Finset.sum_eq_zero fun R hR ↦ ite_eq_right fun hEq : R = Q ↦
      hQ (hEq ▸ mem_psentencesOfSize_iff.mp hR)

/-- Monomial coefficient `[x_m](s^*_P)` equals `\mathcal{K}_{P, sort(m)}`. -/
theorem coloredDualSchur_coeff (P : PSentence A) (m : PCMonomial A) :
    (coloredDualSchur P).val.coeff m = (coloredKostka P m.toSentence.sort.toSentence : ℚ) := by
  rw [val_coeff_eq_symACoeffM, symACoeffM_coloredDualSchur]

/-- `s^*_P` is homogeneous of degree `P.size`. -/
theorem coloredDualSchur_mem_symAGrade (P : PSentence A) :
    coloredDualSchur P ∈ symAGrade P.size := by
  rw [mem_symAGrade_iff]
  intro Q hQ
  rw [symACoeffM_coloredDualSchur]
  by_contra hne
  have h0 : coloredKostka P Q.toSentence = 0 := by
    by_contra hk
    exact hQ (by simpa [PSentence.size_def] using size_eq_of_coloredKostka_ne_zero hk)
  exact hne (by simp [h0])

/-- Expansion `s^*_P = ∑_{Q ∈ s} \mathcal{K}_{P, Q} m_Q` over any finite set `s` containing the
support `{Q | \mathcal{K}_{P, Q} ≠ 0}` (`main.tex` Definition L2607). -/
theorem coloredDualSchur_eq_sum_of_superset (P : PSentence A) {s : Finset (PSentence A)}
    (hs : ∀ Q : PSentence A, coloredKostka P Q.toSentence ≠ 0 → Q ∈ s) :
    coloredDualSchur P = ∑ Q ∈ s, (coloredKostka P Q.toSentence : ℚ) • symAM Q := by
  refine ext_symACoeffM fun R ↦ ?_
  rw [symACoeffM_coloredDualSchur, map_sum]
  simp only [map_smul, symACoeffM_symAM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h0 : coloredKostka P R.toSentence = 0
  · rw [h0, Nat.cast_zero]
    symm
    exact Finset.sum_eq_zero fun Q _ ↦ by
      by_cases hQR : Q = R
      · subst hQR; simp [h0]
      · simp [hQR]
  · rw [Finset.sum_eq_single R (fun _ _ hne ↦ ite_eq_right hne)
      (fun hnot ↦ absurd (hs R h0) hnot), ite_eq_left rfl]

/-- Colored dual Schur function of the empty p-sentence is `1`. -/
@[simp]
theorem coloredDualSchur_empty :
    coloredDualSchur (PSentence.empty : PSentence A) = 1 := by
  rw [coloredDualSchur_def, PSentence.size_empty, psentencesOfSize_zero, Finset.sum_singleton,
    coloredKostka_self, Nat.cast_one, one_smul, symAM_empty]

/-- Inverse transition formula expanding the monomial basis element `m_Q` in `{s^*_P}`. -/
theorem symAM_eq_sum_coloredDualSchur_of_size_eq {n : ℕ} {Q : PSentence A} (hQ : Q.size = n) :
    symAM Q =
      ∑ P : {P : PSentence A // P.size = n},
        (coloredKostkaMatrix A ℚ n)⁻¹ ⟨Q, hQ⟩ P • coloredDualSchur P.1 := by
  have hmul : ∀ R : {R : PSentence A // R.size = n},
      (∑ P : {P : PSentence A // P.size = n},
        (coloredKostkaMatrix A ℚ n)⁻¹ ⟨Q, hQ⟩ P * coloredKostkaMatrix A ℚ n P R) =
      if ⟨Q, hQ⟩ = R then (1 : ℚ) else 0 := fun R ↦ by
    have h := congrFun (congrFun (inv_mul_coloredKostkaMatrix A ℚ n) ⟨Q, hQ⟩) R
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  symm
  calc ∑ P : {P : PSentence A // P.size = n},
        (coloredKostkaMatrix A ℚ n)⁻¹ ⟨Q, hQ⟩ P • coloredDualSchur P.1
      = ∑ P : {P : PSentence A // P.size = n},
          ∑ R : {R : PSentence A // R.size = n},
            ((coloredKostkaMatrix A ℚ n)⁻¹ ⟨Q, hQ⟩ P * coloredKostkaMatrix A ℚ n P R) •
              symAM R.1 := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [coloredDualSchur_eq_sum_of_size_eq P.2, Finset.smul_sum]
        exact Finset.sum_congr rfl fun R _ ↦ smul_smul _ _ _
    _ = ∑ R : {R : PSentence A // R.size = n},
          ∑ P : {P : PSentence A // P.size = n},
            ((coloredKostkaMatrix A ℚ n)⁻¹ ⟨Q, hQ⟩ P * coloredKostkaMatrix A ℚ n P R) •
              symAM R.1 := Finset.sum_comm
    _ = ∑ R : {R : PSentence A // R.size = n},
          (if ⟨Q, hQ⟩ = R then (1 : ℚ) else 0) • symAM R.1 := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [← Finset.sum_smul, hmul R]
    _ = symAM Q := by
        rw [Finset.sum_eq_single ⟨Q, hQ⟩
          (fun R _ hne ↦ by rw [ite_eq_right hne.symm, zero_smul])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, one_smul]

theorem symAM_eq_sum_coloredDualSchur (Q : PSentence A) :
    symAM Q =
      ∑ P : {P : PSentence A // P.size = Q.size},
        (coloredKostkaMatrix A ℚ Q.size)⁻¹ ⟨Q, rfl⟩ P • coloredDualSchur P.1 :=
  symAM_eq_sum_coloredDualSchur_of_size_eq rfl

end ColoredDualSchurDefs

/-! ### Part 2: Colored Schur Functions, Duality, and Bases (Prop L2633 & Def L2643) -/

section ColoredSchurAndBases

variable {A : Type*} [LinearOrder A] [Fintype A]

/-- The colored Schur function `s_Q` in `PSymA A` (`main.tex` Definition L2643), defined via the
transpose inverse of the colored Kostka matrix so that `⟨s_Q, s^*_P⟩ = δ_{Q, P}`. -/
noncomputable def coloredSchur (Q : PSentence A) : PSymA A :=
  ∑ R : {R : PSentence A // R.size = Q.size},
    (coloredKostkaMatrix A ℚ Q.size)⁻¹ R ⟨Q, rfl⟩ • psymAH R.1

theorem coloredSchur_def (Q : PSentence A) :
    coloredSchur Q =
      ∑ R : {R : PSentence A // R.size = Q.size},
        (coloredKostkaMatrix A ℚ Q.size)⁻¹ R ⟨Q, rfl⟩ • psymAH R.1 := rfl

theorem coloredSchur_eq_sum_of_size_eq {n : ℕ} {Q : PSentence A} (hQ : Q.size = n) :
    coloredSchur Q =
      ∑ R : {R : PSentence A // R.size = n},
        (coloredKostkaMatrix A ℚ n)⁻¹ R ⟨Q, hQ⟩ • psymAH R.1 := by
  subst hQ
  rfl

/-- Coefficient of `h_R` in `s_Q` equals `((K_n)⁻¹)_{R, Q}` when `R.size = Q.size` and `0`
otherwise. -/
@[simp]
theorem psymACoeffH_coloredSchur (R Q : PSentence A) :
    psymACoeffH R (coloredSchur Q) =
      if h : R.size = Q.size then (coloredKostkaMatrix A ℚ Q.size)⁻¹ ⟨R, h⟩ ⟨Q, rfl⟩ else 0 := by
  rw [coloredSchur_def, map_sum]
  simp only [map_smul, psymACoeffH_psymAH, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hR : R.size = Q.size
  · rw [dite_eq_left hR, Finset.sum_eq_single ⟨R, hR⟩
      (fun S _ hne ↦ ite_eq_right fun hS : S.1 = R ↦ hne (Subtype.ext hS))
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl]
  · rw [dite_eq_right hR]
    exact Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun hS : S.1 = R ↦ hR (hS ▸ S.2)

/-- `s_Q` is homogeneous of degree `Q.size`. -/
theorem coloredSchur_mem_psymAGrade (Q : PSentence A) :
    coloredSchur Q ∈ psymAGrade Q.size := by
  rw [mem_psymAGrade_iff]
  intro R hR
  rw [psymACoeffH_coloredSchur, dite_eq_right hR]

private lemma sum_psentence_size_zero {β : Type*} [AddCommMonoid β]
    (f : {R : PSentence A // R.size = 0} → β) :
    (∑ R : {R : PSentence A // R.size = 0}, f R) = f ⟨PSentence.empty, rfl⟩ := by
  exact Fintype.sum_eq_single (⟨PSentence.empty, rfl⟩ : {R : PSentence A // R.size = 0})
    fun R hne ↦ False.elim (hne (Subtype.ext (PSentence.size_eq_zero_iff.mp R.2)))

/-- Colored Schur function of the empty p-sentence is `1`. -/
@[simp]
theorem coloredSchur_empty :
    coloredSchur (PSentence.empty : PSentence A) = 1 := by
  have hsum : (∑ R : {R : PSentence A // R.size = 0},
      (coloredKostkaMatrix A ℚ 0)⁻¹ R ⟨PSentence.empty, rfl⟩ • psymAH R.1) =
      (coloredKostkaMatrix A ℚ 0)⁻¹ ⟨PSentence.empty, rfl⟩ ⟨PSentence.empty, rfl⟩ •
        psymAH (PSentence.empty : PSentence A) :=
    sum_psentence_size_zero _
  have hdiag : (coloredKostkaMatrix A ℚ 0)⁻¹ ⟨PSentence.empty, rfl⟩ ⟨PSentence.empty, rfl⟩ = 1 := by
    have hmul := congrFun (congrFun (coloredKostkaMatrix_mul_inv A ℚ 0) ⟨PSentence.empty, rfl⟩)
      ⟨PSentence.empty, rfl⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq, sum_psentence_size_zero,
      coloredKostkaMatrix_diag, one_mul] at hmul
    exact hmul
  rw [coloredSchur_def]
  change (∑ R : {R : PSentence A // R.size = 0},
      (coloredKostkaMatrix A ℚ 0)⁻¹ R ⟨PSentence.empty, rfl⟩ • psymAH R.1) = 1
  rw [hsum, hdiag, one_smul, psymAH_empty]

private lemma psymASymAPairing_coloredSchur_coloredDualSchur_same {n : ℕ}
    (Q P : {P : PSentence A // P.size = n}) :
    psymASymAPairing (coloredSchur Q.1) (coloredDualSchur P.1) =
      if Q.1 = P.1 then 1 else 0 := by
  rw [coloredSchur_eq_sum_of_size_eq Q.2, coloredDualSchur_eq_sum_of_size_eq P.2,
    LinearMap.map_sum₂]
  simp_rw [LinearMap.map_smul₂, map_sum, map_smul, smul_eq_mul, psymASymAPairing_psymAH_symAM]
  have hinner : ∀ R : {R : PSentence A // R.size = n},
      (∑ S : {S : PSentence A // S.size = n},
        coloredKostkaMatrix A ℚ n P S * (if R.1 = S.1 then (1 : ℚ) else 0)) =
      coloredKostkaMatrix A ℚ n P R := fun R ↦ by
    rw [Finset.sum_eq_single R (fun S _ hne ↦ by
      rw [ite_eq_right (fun h : R.1 = S.1 ↦ hne (Subtype.ext h.symm)), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, mul_one]
  calc ∑ R : {R : PSentence A // R.size = n},
        (coloredKostkaMatrix A ℚ n)⁻¹ R Q *
          ∑ S : {S : PSentence A // S.size = n},
            coloredKostkaMatrix A ℚ n P S * (if R.1 = S.1 then (1 : ℚ) else 0)
      = ∑ R : {R : PSentence A // R.size = n},
          coloredKostkaMatrix A ℚ n P R * (coloredKostkaMatrix A ℚ n)⁻¹ R Q := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [hinner R, mul_comm]
    _ = (coloredKostkaMatrix A ℚ n * (coloredKostkaMatrix A ℚ n)⁻¹) P Q := by
        rw [Matrix.mul_apply]
    _ = if Q.1 = P.1 then 1 else 0 := by
        rw [coloredKostkaMatrix_mul_inv, Matrix.one_apply]
        by_cases h : Q.1 = P.1
        · have hPQ : P = Q := Subtype.ext h.symm
          simp [h, hPQ]
        · have hPQ : P ≠ Q := fun hEq ↦ h (congrArg Subtype.val hEq).symm
          simp [h, hPQ]

/-- Duality relation `⟨s_Q, s^*_P⟩ = δ_{Q, P}` (`main.tex` Definition L2643). -/
theorem psymASymAPairing_coloredSchur_coloredDualSchur (Q P : PSentence A) :
    psymASymAPairing (coloredSchur Q) (coloredDualSchur P) = if Q = P then 1 else 0 := by
  by_cases hsz : Q.size = P.size
  · exact psymASymAPairing_coloredSchur_coloredDualSchur_same ⟨Q, rfl⟩ ⟨P, hsz.symm⟩
  · rw [ite_eq_right (fun hEq : Q = P ↦ hsz (hEq ▸ rfl)), coloredSchur_def, coloredDualSchur_def,
      LinearMap.map_sum₂]
    refine Finset.sum_eq_zero fun R _ ↦ ?_
    rw [LinearMap.map_smul₂, map_sum]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun S hS ↦ ?_)
    rw [map_smul, psymASymAPairing_psymAH_symAM,
      ite_eq_right (fun hEq : R.1 = S ↦
        hsz (R.2.symm.trans (hEq ▸ mem_psentencesOfSize_iff.mp hS))),
      smul_zero]

/-- `{s_Q}` in `PSymA A` and `{s^*_P}` in `SymA A` are dual families under `psymASymAPairing`. -/
theorem areDualBases_coloredSchur_coloredDualSchur :
    AreDualBases (psymASymAPairing (A := A)) coloredSchur coloredDualSchur :=
  psymASymAPairing_coloredSchur_coloredDualSchur

/-- Young-type transition formula `h_P = ∑_{Q : Q.size = P.size} \mathcal{K}_{Q, P} s_Q`. -/
theorem psymAH_eq_sum_coloredKostka_coloredSchur_of_size_eq {n : ℕ} {P : PSentence A}
    (hP : P.size = n) :
    psymAH P =
      ∑ Q : {Q : PSentence A // Q.size = n},
        (coloredKostkaMatrix A ℚ n Q ⟨P, hP⟩) • coloredSchur Q.1 := by
  have hmul : ∀ R : {R : PSentence A // R.size = n},
      (∑ Q : {Q : PSentence A // Q.size = n},
        coloredKostkaMatrix A ℚ n Q ⟨P, hP⟩ * (coloredKostkaMatrix A ℚ n)⁻¹ R Q) =
      if R = ⟨P, hP⟩ then (1 : ℚ) else 0 := fun R ↦ by
    have h := congrFun (congrFun (inv_mul_coloredKostkaMatrix A ℚ n) R) ⟨P, hP⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [mul_comm] using h
  symm
  calc ∑ Q : {Q : PSentence A // Q.size = n},
        (coloredKostkaMatrix A ℚ n Q ⟨P, hP⟩) • coloredSchur Q.1
      = ∑ Q : {Q : PSentence A // Q.size = n},
          ∑ R : {R : PSentence A // R.size = n},
            (coloredKostkaMatrix A ℚ n Q ⟨P, hP⟩ *
              (coloredKostkaMatrix A ℚ n)⁻¹ R Q) • psymAH R.1 := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [coloredSchur_eq_sum_of_size_eq Q.2, Finset.smul_sum]
        exact Finset.sum_congr rfl fun R _ ↦ smul_smul _ _ _
    _ = ∑ R : {R : PSentence A // R.size = n},
          ∑ Q : {Q : PSentence A // Q.size = n},
            (coloredKostkaMatrix A ℚ n Q ⟨P, hP⟩ *
              (coloredKostkaMatrix A ℚ n)⁻¹ R Q) • psymAH R.1 := Finset.sum_comm
    _ = ∑ R : {R : PSentence A // R.size = n},
          (if R = ⟨P, hP⟩ then (1 : ℚ) else 0) • psymAH R.1 := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [← Finset.sum_smul, hmul R]
    _ = psymAH P := by
        rw [Finset.sum_eq_single ⟨P, hP⟩
          (fun R _ hne ↦ by rw [ite_eq_right hne, zero_smul])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, one_smul]

/-- Young-type expansion `h_P = ∑_{Q ∈ psentencesOfSize P.size} \mathcal{K}_{Q, P} s_Q`. -/
theorem psymAH_eq_sum_coloredKostka_coloredSchur (P : PSentence A) :
    psymAH P =
      ∑ Q ∈ psentencesOfSize P.size, (coloredKostka Q P.toSentence : ℚ) • coloredSchur Q := by
  rw [sum_psentencesOfSize]
  exact psymAH_eq_sum_coloredKostka_coloredSchur_of_size_eq rfl

/-- Linear independence of `{s^*_P}_{P ∈ PSent_A}` (`main.tex` Proposition L2633). -/
theorem linearIndependent_coloredDualSchur :
    LinearIndependent ℚ (coloredDualSchur (A := A)) :=
  areDualBases_coloredSchur_coloredDualSchur.linearIndependent_right

/-- Spanning property of `{s^*_P}_{P ∈ PSent_A}` (`main.tex` Proposition L2633). -/
theorem span_coloredDualSchur :
    Submodule.span ℚ (Set.range (coloredDualSchur (A := A))) = ⊤ := by
  rw [eq_top_iff, ← symABasisM.span_eq, Submodule.span_le]
  rintro _ ⟨Q, rfl⟩
  rw [SetLike.mem_coe, symABasisM_apply, symAM_eq_sum_coloredDualSchur]
  exact Submodule.sum_mem _ fun P _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨P.1, rfl⟩)

/-- **Proposition 5.4 (`main.tex` Prop L2633)**: the colored dual Schur basis `{s^*_P}` of
`SymA A`. -/
noncomputable def coloredDualSchurBasis : Module.Basis (PSentence A) ℚ (SymA A) :=
  Module.Basis.mk linearIndependent_coloredDualSchur span_coloredDualSchur.ge

@[simp]
theorem coloredDualSchurBasis_apply (P : PSentence A) :
    coloredDualSchurBasis P = coloredDualSchur P :=
  congrFun (Module.Basis.coe_mk linearIndependent_coloredDualSchur span_coloredDualSchur.ge) P

/-- Linear independence of `{s_Q}_{Q ∈ PSent_A}` (`main.tex` Definition L2643). -/
theorem linearIndependent_coloredSchur :
    LinearIndependent ℚ (coloredSchur (A := A)) :=
  areDualBases_coloredSchur_coloredDualSchur.linearIndependent_left

/-- Spanning property of `{s_Q}_{Q ∈ PSent_A}` (`main.tex` Definition L2643). -/
theorem span_coloredSchur :
    Submodule.span ℚ (Set.range (coloredSchur (A := A))) = ⊤ := by
  rw [eq_top_iff, ← psymABasisH.span_eq, Submodule.span_le]
  rintro _ ⟨P, rfl⟩
  rw [SetLike.mem_coe, psymABasisH_apply, psymAH_eq_sum_coloredKostka_coloredSchur]
  exact Submodule.sum_mem _ fun Q _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Q, rfl⟩)

/-- The colored Schur basis `{s_Q}` of `PSymA A`, dual to `{s^*_P}` (`main.tex` Def L2643). -/
noncomputable def coloredSchurBasis : Module.Basis (PSentence A) ℚ (PSymA A) :=
  Module.Basis.mk linearIndependent_coloredSchur span_coloredSchur.ge

@[simp]
theorem coloredSchurBasis_apply (Q : PSentence A) :
    coloredSchurBasis Q = coloredSchur Q :=
  congrFun (Module.Basis.coe_mk linearIndependent_coloredSchur span_coloredSchur.ge) Q

theorem areDualBases_coloredSchurBasis_coloredDualSchurBasis :
    AreDualBases (psymASymAPairing (A := A)) coloredSchurBasis coloredDualSchurBasis := by
  intro Q P
  simp only [coloredSchurBasis_apply, coloredDualSchurBasis_apply]
  exact psymASymAPairing_coloredSchur_coloredDualSchur Q P

/-- Uniqueness of the colored Schur basis in `PSymA A` dual to `{s^*_P}` (`main.tex` Def L2643). -/
theorem coloredSchur_unique_dual (b : PSentence A → PSymA A)
    (hb : AreDualBases (psymASymAPairing (A := A)) b coloredDualSchur) :
    b = coloredSchur := by
  have h1 := areDualBases_coloredSchurBasis_coloredDualSchurBasis (A := A)
  have h2 : AreDualBases (psymASymAPairing (A := A)) b coloredDualSchurBasis := by
    intro Q P
    rw [coloredDualSchurBasis_apply]
    exact hb Q P
  have heq := h1.unique_left h2
  funext Q
  exact (congrFun heq Q).trans (coloredSchurBasis_apply Q)

/-- Uniqueness of the colored dual Schur basis in `SymA A` dual to `{s_Q}`. -/
theorem coloredDualSchur_unique_dual (a : PSentence A → SymA A)
    (ha : AreDualBases (psymASymAPairing (A := A)) coloredSchur a) :
    a = coloredDualSchur := by
  have h1 := areDualBases_coloredSchurBasis_coloredDualSchurBasis (A := A)
  have h2 : AreDualBases (psymASymAPairing (A := A)) coloredSchurBasis a := by
    intro Q P
    rw [coloredSchurBasis_apply]
    exact ha Q P
  have heq := h1.unique_right h2
  funext P
  exact (congrFun heq P).trans (coloredDualSchurBasis_apply P)

/-- Verification via `hopf_dual`: dual-basis compatibility between `coloredSchurBasis` and
`coloredDualSchurBasis` holds iff `h_P = ∑_Q \mathcal{K}_{Q, P} s_Q`. -/
theorem hopf_dual_coloredSchur_iff :
    AreDualBases (psymASymAPairing (A := A)) coloredSchurBasis coloredDualSchurBasis ↔
      ∀ P : PSentence A,
        psymABasisH P =
          ∑ Q ∈ psentencesOfSize P.size,
            (coloredKostka Q P.toSentence : ℚ) • coloredSchurBasis Q := by
  refine hopf_dual (psymASymAPairing (A := A)) symABasisM psymABasisH
    coloredDualSchurBasis coloredSchurBasis areDualBases_psymABasisH_symABasisM
    (fun P ↦ psentencesOfSize P.size) (fun Q ↦ psentencesOfSize Q.size)
    (fun P Q ↦ (coloredKostka P Q.toSentence : ℚ)) ?_ ?_ ?_
  · intro P Q hnot
    have hne : Q.size ≠ P.size := fun h ↦ hnot (mem_psentencesOfSize_iff.mpr h)
    have h0 : coloredKostka P Q.toSentence = 0 := by
      by_contra hk
      exact hne (by simpa [PSentence.size_def] using size_eq_of_coloredKostka_ne_zero hk)
    simp [h0]
  · intro P Q hnot
    have hne : P.size ≠ Q.size := fun h ↦ hnot (mem_psentencesOfSize_iff.mpr h)
    have h0 : coloredKostka P Q.toSentence = 0 := by
      by_contra hk
      have hsz : Q.size = P.size := by
        simpa [PSentence.size_def] using size_eq_of_coloredKostka_ne_zero hk
      exact hne hsz.symm
    simp [h0]
  · intro P
    rw [coloredDualSchurBasis_apply, coloredDualSchur_def]
    simp only [symABasisM_apply]

end ColoredSchurAndBases

/-! ### Part 3: Unary Alphabet Correspondence (`main.tex` Proposition L2647) -/

section UnaryAlphabetCorrespondence

variable {A : Type*} [LinearOrder A] [Fintype A]

private lemma partition_sigma_eq_of_size_eq {m n : ℕ} (h : m = n) (μ : m.Partition) :
    (⟨m, μ⟩ : Σ k : ℕ, k.Partition) = ⟨n, h ▸ μ⟩ := by
  subst h; rfl

/-- **Proposition 5.6 (`main.tex` Prop L2647, part 1)**: when `A` has a unique color,
`υ(s^*_P) = s_{wℓ(P)}` for every p-sentence `P`. -/
theorem symAUncolor_coloredDualSchur [Unique A] (P : PSentence A) :
    symAUncolor (coloredDualSchur P) = symS ⟨P.size, P.wlPartition⟩ := by
  rw [coloredDualSchur_def, map_sum]
  simp only [map_smul, symAUncolor_symAM_of_unique]
  rw [sum_psentencesOfSize]
  have hsum : (∑ Q : {Q : PSentence A // Q.size = P.size},
        (coloredKostka P Q.1.toSentence : ℚ) • symM ⟨Q.1.size, Q.1.wlPartition⟩) =
      ∑ Q : {Q : PSentence A // Q.size = P.size},
        (TauCeti.kostkaNumber P.wlPartition (Q.2 ▸ Q.1.wlPartition) : ℚ) •
          symM ⟨P.size, Q.2 ▸ Q.1.wlPartition⟩ := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hk := coloredKostka_eq_kostkaNumber (A := A) (n := P.size) ⟨P, rfl⟩ Q
    dsimp only at hk
    rw [hk, partition_sigma_eq_of_size_eq Q.2 Q.1.wlPartition]
  rw [hsum, symS_eq_sum_kostka_symM]
  exact Fintype.sum_equiv (PSentence.wlPartitionEquiv (A := A) P.size) _ _ fun Q ↦ rfl

/-- **Proposition 5.6 (`main.tex` Prop L2647, part 2)**: when `A` has a unique color,
`υ(s_Q) = s_{wℓ(Q)}` for every p-sentence `Q`. -/
theorem psymAUncolor_coloredSchur [Unique A] (Q : PSentence A) :
    psymAUncolor (coloredSchur Q) = symS ⟨Q.size, Q.wlPartition⟩ := by
  let n := Q.size
  let K := coloredKostkaMatrix A ℚ n
  have hrel : ∀ P : {P : PSentence A // P.size = n},
      (∑ R : {R : PSentence A // R.size = n}, K R P • psymAUncolor (coloredSchur R.1)) =
        ∑ R : {R : PSentence A // R.size = n}, K R P • symS ⟨n, R.2 ▸ R.1.wlPartition⟩ := by
    intro P
    have hL : (∑ R : {R : PSentence A // R.size = n}, K R P • psymAUncolor (coloredSchur R.1)) =
        symH ⟨n, P.2 ▸ P.1.wlPartition⟩ := by
      have hp := congrArg psymAUncolor (psymAH_eq_sum_coloredKostka_coloredSchur_of_size_eq P.2)
      rw [psymAUncolor_psymAH, map_sum] at hp
      simp_rw [map_smul] at hp
      rw [← hp, partition_sigma_eq_of_size_eq P.2 P.1.wlPartition]
    have hR : (∑ R : {R : PSentence A // R.size = n},
          K R P • symS ⟨n, R.2 ▸ R.1.wlPartition⟩) =
        symH ⟨n, P.2 ▸ P.1.wlPartition⟩ := by
      rw [symH_eq_sum_kostka_symS]
      dsimp only
      refine Fintype.sum_equiv (PSentence.wlPartitionEquiv (A := A) n)
        (fun R ↦ K R P • symS ⟨n, R.2 ▸ R.1.wlPartition⟩)
        (fun μ ↦ (TauCeti.kostkaNumber μ (P.2 ▸ P.1.wlPartition) : ℚ) • symS ⟨n, μ⟩)
        fun R ↦ ?_
      have hk := coloredKostka_eq_kostkaNumber (A := A) (n := n) R P
      change (coloredKostka R.1 P.1.toSentence : ℚ) • symS ⟨n, R.2 ▸ R.1.wlPartition⟩ =
        (TauCeti.kostkaNumber (PSentence.wlPartitionEquiv (A := A) n R)
          (P.2 ▸ P.1.wlPartition) : ℚ) • symS ⟨n, PSentence.wlPartitionEquiv (A := A) n R⟩
      rw [hk]
      rfl
    exact hL.trans hR.symm
  have hsum := congrArg
    (fun f : {P : PSentence A // P.size = n} → Sym ↦
      ∑ P : {P : PSentence A // P.size = n}, K⁻¹ P ⟨Q, rfl⟩ • f P)
    (funext hrel)
  simp_rw [Finset.smul_sum, smul_smul] at hsum
  have hinv_sum : ∀ (g : {R : PSentence A // R.size = n} → Sym),
      (∑ P : {P : PSentence A // P.size = n},
        ∑ R : {R : PSentence A // R.size = n}, (K⁻¹ P ⟨Q, rfl⟩ * K R P) • g R) =
      g ⟨Q, rfl⟩ := fun g ↦ by
    rw [Finset.sum_comm]
    have hmul : ∀ R : {R : PSentence A // R.size = n},
        (∑ P : {P : PSentence A // P.size = n}, K⁻¹ P ⟨Q, rfl⟩ * K R P) =
          if R = ⟨Q, rfl⟩ then (1 : ℚ) else 0 := fun R ↦ by
      have h := congrFun (congrFun (coloredKostkaMatrix_mul_inv A ℚ n) R) ⟨Q, rfl⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simpa only [mul_comm] using h
    calc ∑ R : {R : PSentence A // R.size = n},
          ∑ P : {P : PSentence A // P.size = n}, (K⁻¹ P ⟨Q, rfl⟩ * K R P) • g R
        = ∑ R : {R : PSentence A // R.size = n},
            (∑ P : {P : PSentence A // P.size = n}, K⁻¹ P ⟨Q, rfl⟩ * K R P) • g R :=
          Finset.sum_congr rfl fun R _ ↦ by rw [Finset.sum_smul]
      _ = ∑ R : {R : PSentence A // R.size = n}, (if R = ⟨Q, rfl⟩ then (1 : ℚ) else 0) • g R :=
          Finset.sum_congr rfl fun R _ ↦ by rw [hmul R]
      _ = g ⟨Q, rfl⟩ := by
          rw [Finset.sum_eq_single ⟨Q, rfl⟩
            (fun R _ hne ↦ by rw [ite_eq_right hne, zero_smul])
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, one_smul]
  have hL := hinv_sum (fun R ↦ psymAUncolor (coloredSchur R.1))
  have hR := hinv_sum (fun R ↦ symS ⟨n, R.2 ▸ R.1.wlPartition⟩)
  exact hL.symm.trans (hsum.trans hR)

theorem symAUncolor_coloredDualSchur_of_card_eq_one (hA : Fintype.card A = 1) (P : PSentence A) :
    symAUncolor (coloredDualSchur P) = symS ⟨P.size, P.wlPartition⟩ := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hA
  exact @symAUncolor_coloredDualSchur A _ _ ⟨⟨a⟩, ha⟩ P

theorem psymAUncolor_coloredSchur_of_card_eq_one (hA : Fintype.card A = 1) (Q : PSentence A) :
    psymAUncolor (coloredSchur Q) = symS ⟨Q.size, Q.wlPartition⟩ := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hA
  exact @psymAUncolor_coloredSchur A _ _ ⟨⟨a⟩, ha⟩ Q

end UnaryAlphabetCorrespondence

/-! ### Part 4: Compiled Section 5 Examples (`main.tex` Examples 5.3 & 5.7) -/

section Examples

/-- **Example 5.3 (`main.tex` L2610)**:
`s^*_{(abb, ca)} = m_{(abb, ca)} + m_{(ab, cb, a)} + m_{(ab, ca, b)}`. -/
theorem example_L2610_coloredDualSchur :
    coloredDualSchur ex2610P = symAM ex2610P + symAM ex2610Q2 + symAM ex2610Q3 := by
  refine ext_symACoeffM fun Q ↦ ?_
  rw [symACoeffM_coloredDualSchur, map_add, map_add, symACoeffM_symAM, symACoeffM_symAM,
    symACoeffM_symAM]
  by_cases h1 : ex2610P = Q
  · subst h1
    simp [ex2610P_ne_q2.symm, ex2610P_ne_q3.symm]
  · by_cases h2 : ex2610Q2 = Q
    · subst h2
      simp [coloredKostka_ex2610P_q2, ex2610P_ne_q2, ex2610Q2_ne_q3.symm]
    · by_cases h3 : ex2610Q3 = Q
      · subst h3
        simp [coloredKostka_ex2610P_q3, ex2610P_ne_q3, ex2610Q2_ne_q3]
      · simp [coloredKostka_ex2610P_eq_zero_of_not_mem (Ne.symm h1) (Ne.symm h2) (Ne.symm h3),
          h1, h2, h3]

/-- **Example 5.3 (`main.tex` L2630)**: for distinct colors `a ≠ b`, the p-sentence `P = (ba, a)`
gives coefficient `1` to `x_{a, 1} x_{ba, 2}` in `s^*_{(ba, a)}`, even though the sentence
`(a, ba)` cannot be the type of any CSSYT of shape `(ba, a)`. -/
theorem example_L2630_monomial_not_cssyt_type {A : Type*} [LinearOrder A] [Fintype A]
    {a b : A} (hab : a ≠ b) :
    let wa : NonemptyWord A := NonemptyWord.singleton a
    let wba : NonemptyWord A := ⟨[b, a], List.cons_ne_nil b [a]⟩
    let P : PSentence A :=
      ⟨[wba, wa], List.pairwise_cons.mpr ⟨fun w hw ↦ by
        simp only [List.mem_singleton] at hw
        subst hw
        exact (NonemptyWord.lt_of_size_lt (show wa.size < wba.size from Nat.lt_succ_self 1)).le,
        List.pairwise_singleton _ _⟩⟩
    (coloredDualSchur P).val.coeff (PCMonomial.wordVar wa 1 * PCMonomial.wordVar wba 2) = 1 ∧
      coloredKostka P [wa, wba] = 0 := by
  intro wa wba P
  refine ⟨?_, ?_⟩
  · rw [val_coeff_eq_symACoeffM]
    have hsent : (PCMonomial.wordVar wa 1 * PCMonomial.wordVar wba 2).toSentence = [wa, wba] := by
      rw [PCMonomial.toSentence_wordVar_mul (fun k hk ↦ by
        rw [PCMonomial.support_wordVar, Finset.mem_singleton] at hk; omega),
        PCMonomial.toSentence_wordVar]
    have hsort : Sentence.sort [wa, wba] = P :=
      Sentence.sort_eq_of_perm (show ([wa, wba] : Sentence A).Perm P.toSentence from
        List.Perm.swap wba wa [])
    rw [hsent, hsort, symACoeffM_coloredDualSchur, coloredKostka_self, Nat.cast_one]
  · by_contra hne
    obtain ⟨T, hT⟩ := (coloredKostka_ne_zero_iff P [wa, wba]).mp hne
    have hPlen : P.length = 2 := rfl
    have h00_mem : (0, 0) ∈ P.diagram :=
      P.mem_diagram_iff.mpr ⟨hPlen ▸ Nat.zero_lt_two, Nat.zero_lt_two⟩
    have h10_mem : (1, 0) ∈ P.diagram :=
      P.mem_diagram_iff.mpr ⟨hPlen ▸ Nat.one_lt_two, Nat.zero_lt_one⟩
    have hlt : T 0 0 < T 1 0 := T.col_strict Nat.zero_lt_one h10_mem
    have hbound : T 1 0 < ([wa, wba] : Sentence A).length := hT.1 1 0 h10_mem
    have hlen : ([wa, wba] : Sentence A).length = 2 := rfl
    have ht00 : T 0 0 = 0 := by omega
    have hw0 := hT.2 ⟨0, Nat.zero_lt_two⟩
    have hb_in : P.colorAt_of_mem h00_mem ∈ wordAtEntry P T 0 := by
      rw [wordAtEntry_eq_readingOrder, List.mem_filterMap]
      exact ⟨(0, 0), (Finset.mem_sort readingLE).mpr
        (Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr h00_mem, ht00⟩),
        P.colorAt_eq_some h00_mem⟩
    have hcol00 : P.colorAt_of_mem h00_mem = b := rfl
    have hwa0 : ([wa, wba] : Sentence A)[0].val = [a] := rfl
    rw [hw0, hcol00, hwa0, List.mem_singleton] at hb_in
    exact hab hb_in.symm

/-- Erratum witness for `main.tex` L2630: for any distinct colors `a ≠ b`, the sentence `(a, b, a)`
is not weakly decreasing in graded lexicographic order. -/
theorem example_L2630_aba_not_sorted {A : Type*} [LinearOrder A] {a b : A} (hab : a ≠ b) :
    ¬ ([NonemptyWord.singleton a, NonemptyWord.singleton b, NonemptyWord.singleton a] :
      Sentence A).Pairwise (· ≥ ·) := by
  intro hp
  have hba : NonemptyWord.singleton b ≤ NonemptyWord.singleton a :=
    (List.pairwise_cons.mp hp).1 _ List.mem_cons_self
  have hab' : NonemptyWord.singleton a ≤ NonemptyWord.singleton b :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 _ List.mem_cons_self
  have heq : NonemptyWord.singleton a = NonemptyWord.singleton b := le_antisymm hab' hba
  exact hab (List.singleton_inj.mp (congrArg NonemptyWord.val heq))

/-- The p-sentence `(aaa, a, a)` over `Unit` (the `(3, 1, 1)` term in Example 5.7, omitted from
`main.tex` L2658). -/
def ex2657Q311 : PSentence Unit where
  toSentence :=
    [NonemptyWord.replicate () 3 (by omega), NonemptyWord.replicate () 1 (by omega),
      NonemptyWord.replicate () 1 (by omega)]
  sorted := by
    refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact (NonemptyWord.lt_of_size_lt (by simp)).le
    · simp only [List.mem_singleton] at hw
      subst hw
      exact le_rfl

@[simp] theorem ex2657Q311_size : ex2657Q311.size = 5 := rfl

private lemma mem_ex2657P32_diagram_iff {r c : ℕ} :
    (r, c) ∈ ex2657P32.diagram ↔ (r = 0 ∧ c < 3) ∨ (r = 1 ∧ c < 2) := by
  rw [PSentence.mem_diagram_iff]
  constructor
  · rintro ⟨hr, hc⟩
    rcases r with _ | _ | r
    · exact Or.inl ⟨rfl, hc⟩
    · exact Or.inr ⟨rfl, hc⟩
    · have : ex2657P32.length = 2 := rfl
      omega
  · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · exact ⟨by decide, hc⟩
    · exact ⟨by decide, hc⟩

private lemma ex2657P32_cells :
    ex2657P32.diagram.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, mem_ex2657P32_diagram_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ex2657_content_apply (T : CSSYT Unit ex2657P32) (i : ℕ) :
    T.content i =
      (if T 0 0 = i then 1 else 0) + (if T 0 1 = i then 1 else 0) +
      (if T 0 2 = i then 1 else 0) + (if T 1 0 = i then 1 else 0) +
      (if T 1 1 = i then 1 else 0) := by
  rw [SemistandardYoungTableau.content_apply, ex2657P32_cells, Finset.card_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  omega

private lemma ex2657Q311_rowLen (i : ℕ) :
    ex2657Q311.diagram.rowLen i =
      if i = 0 then 3 else if i = 1 then 1 else if i = 2 then 1 else 0 := by
  rcases i with _ | _ | _ | i
  · rw [ex2657Q311.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q311.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q311.diagram_rowLen_of_lt (by decide)]; rfl
  · rw [ex2657Q311.diagram_rowLen_of_ge (show ex2657Q311.length ≤ i + 3 by
      have : ex2657Q311.length = 3 := rfl; omega)]
    rfl

/-- Example 5.7 (erratum term): `\mathcal{K}_{(aaa, aa), (aaa, a, a)} = 1`. -/
theorem coloredKostka_ex2657_311 :
    coloredKostka ex2657P32 ex2657Q311.toSentence = 1 := by
  let T₀ : CSSYT Unit ex2657P32 :=
    { entry := fun r c ↦
        if r = 0 then 0
        else if r = 1 then (if c = 0 then 1 else if c = 1 then 2 else 0)
        else 0
      row_weak' := fun {i j₁ j₂} _ hcell ↦ by
        rw [mem_ex2657P32_diagram_iff] at hcell
        rcases hcell with ⟨rfl, _⟩ | ⟨rfl, hc⟩
        · simp
        · rcases j₂ with _ | _ | j₂ <;> rcases j₁ with _ | _ | j₁ <;> simp_all
      col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
        rw [mem_ex2657P32_diagram_iff] at hcell
        rcases hcell with ⟨rfl, _⟩ | ⟨rfl, hc⟩
        · omega
        · have hi0 : i₁ = 0 := by omega
          subst hi0
          rcases j with _ | _ | j <;> simp_all
      zeros' := fun {i j} hnot ↦ by
        rw [mem_ex2657P32_diagram_iff] at hnot
        by_cases hi0 : i = 0
        · subst hi0; simp
        · by_cases hi1 : i = 1
          · subst hi1
            have hj : 2 ≤ j := by omega
            simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
          · simp [hi0, hi1] }
  have hT₀_apply : ∀ r c : ℕ, T₀ r c =
      if r = 0 then 0 else if r = 1 then (if c = 0 then 1 else if c = 1 then 2 else 0) else 0 :=
    fun _ _ ↦ rfl
  rw [coloredKostka_eq_one_iff]
  refine ⟨T₀, (cssytHasType_iff_content_eq_rowLen ex2657P32 ex2657Q311 T₀).mpr ?_, fun T hT ↦ ?_⟩
  · funext i
    rw [ex2657_content_apply, ex2657Q311_rowLen]
    simp only [hT₀_apply]
    rcases i with _ | _ | _ | i <;> simp
  · have hc := content_eq_diagram_rowLen_of_cssytHasType hT
    have hc0 : T.content 0 = 3 := by rw [hc, ex2657Q311_rowLen]; rfl
    have hc1 : T.content 1 = 1 := by rw [hc, ex2657Q311_rowLen]; rfl
    have hc2 : T.content 2 = 1 := by rw [hc, ex2657Q311_rowLen]; rfl
    have h01 : T 0 0 ≤ T 0 1 :=
      T.row_weak (by decide) (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
    have h12 : T 0 1 ≤ T 0 2 :=
      T.row_weak (by decide) (mem_ex2657P32_diagram_iff.mpr (.inl ⟨rfl, by omega⟩))
    have hcol0 : T 0 0 < T 1 0 :=
      T.col_strict (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have hcol1 : T 0 1 < T 1 1 :=
      T.col_strict (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have h10_lt : T 1 0 < 3 :=
      hT.1 1 0 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have h11_lt : T 1 1 < 3 :=
      hT.1 1 1 (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have e10_ne0 : T 1 0 ≠ 0 := by omega
    have e11_ne0 : T 1 1 ≠ 0 := by omega
    rw [ex2657_content_apply] at hc0 hc1 hc2
    simp only [e10_ne0, ↓reduceIte, e11_ne0, add_zero] at hc0
    have hle1 : ∀ a b : ℕ, (if a = b then 1 else 0) ≤ 1 := fun a b ↦ by split_ifs <;> omega
    have h00_le := hle1 (T 0 0) 0
    have h01_le := hle1 (T 0 1) 0
    have h02_le := hle1 (T 0 2) 0
    have e00 : T 0 0 = 0 := by
      by_contra h; simp only [h, ↓reduceIte, zero_add] at hc0; omega
    have e01 : T 0 1 = 0 := by
      by_contra h; simp only [h, ↓reduceIte, add_zero] at hc0; omega
    have e02 : T 0 2 = 0 := by
      by_contra h; simp only [h, ↓reduceIte, add_zero] at hc0; omega
    rw [e00, e01, e02] at hc1 hc2
    simp only [zero_ne_one, ↓reduceIte, zero_add] at hc1
    simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at hc2
    have h101 : T 1 0 ≤ T 1 1 :=
      T.row_weak (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have e10 : T 1 0 = 1 := by
      by_contra h
      have h10_2 : T 1 0 = 2 := by omega
      have h11_2 : T 1 1 = 2 := by omega
      simp [h10_2, h11_2] at hc1
    have e11 : T 1 1 = 2 := by rw [e10] at hc2; simp at hc2; omega
    ext r c
    by_cases hrc : (r, c) ∈ ex2657P32.diagram
    · rw [mem_ex2657P32_diagram_iff] at hrc
      rcases hrc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · rcases c with _ | _ | _ | c <;> simp [hT₀_apply, e00, e01, e02]; omega
      · rcases c with _ | _ | c <;> simp [hT₀_apply, e10, e11]; omega
    · rw [T.zeros hrc, T₀.zeros hrc]

/-- Every p-sentence `Q : PSentence Unit` with `\mathcal{K}_{(aaa, aa), Q} ≠ 0` is one of the
five shapes `(3,2)`, `(3,1,1)`, `(2,2,1)`, `(2,1,1,1)`, or `(1,1,1,1,1)`. -/
theorem coloredKostka_ex2657_eq_zero_of_not_mem {Q : PSentence Unit}
    (h1 : Q ≠ ex2657P32) (h2 : Q ≠ ex2657Q311) (h3 : Q ≠ ex2657Q221)
    (h4 : Q ≠ ex2657Q2111) (h5 : Q ≠ ex2657Q11111) :
    coloredKostka ex2657P32 Q.toSentence = 0 := by
  by_contra hne
  obtain ⟨T, hT⟩ := (coloredKostka_ne_zero_iff ex2657P32 Q.toSentence).mp hne
  have hsz : Q.size = 5 :=
    (size_eq_of_coloredKostka_ne_zero hne).trans ex2657P32_size
  have hc := content_eq_diagram_rowLen_of_cssytHasType hT
  have h0_le : Q.diagram.rowLen 0 ≤ 3 := by
    rw [← hc, ex2657_content_apply]
    have hcol0 : T 0 0 < T 1 0 :=
      T.col_strict (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have hcol1 : T 0 1 < T 1 1 :=
      T.col_strict (by decide) (mem_ex2657P32_diagram_iff.mpr (.inr ⟨rfl, by omega⟩))
    have e10 : T 1 0 ≠ 0 := by omega
    have e11 : T 1 1 ≠ 0 := by omega
    simp only [e10, ↓reduceIte, e11, add_zero]
    split_ifs <;> omega
  let L := Q.toSentence.map NonemptyWord.size
  have hL_sum : L.sum = 5 := hsz
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact w.size_pos
  have hL_pair : L.Pairwise (· ≥ ·) :=
    Q.sorted.map NonemptyWord.size fun _ _ h ↦ NonemptyWord.size_le_of_le h
  have hL_le : ∀ x ∈ L, x ≤ 3 := by
    intro x hx
    cases hL : L with
    | nil => simp [hL] at hx
    | cons a t =>
      have ha : a = Q.diagram.rowLen 0 := by
        rw [Q.diagram_rowLen 0]
        change a = L.getD 0 0
        rw [hL]; rfl
      rw [hL] at hx hL_pair
      rcases List.mem_cons.mp hx with rfl | hxt
      · omega
      · have hax : a ≥ x := (List.pairwise_cons.mp hL_pair).1 x hxt
        omega
  have heq_list : ∀ {l : List ℕ},
      l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) → (∀ x ∈ l, x ≤ 3) → l.sum = 5 →
      l = [3, 2] ∨ l = [3, 1, 1] ∨ l = [2, 2, 1] ∨ l = [2, 1, 1, 1] ∨ l = [1, 1, 1, 1, 1] := by
    intro l hp hpos hle hsum
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
    · simp at hsum
    · have := hle a (by simp); simp at hsum; omega
    · have ha1 := hle a (by simp); have hb1 := hpos b (by simp)
      have hab : b ≤ a := (List.pairwise_cons.mp hp).1 b (by simp)
      simp at hsum
      have hsol : a = 3 ∧ b = 2 := by omega
      simp [hsol]
    · have ha1 := hle a (by simp); have hb1 := hpos b (by simp); have hc1 := hpos c (by simp)
      have hab : b ≤ a := (List.pairwise_cons.mp hp).1 b (by simp)
      have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
      simp at hsum
      rcases (by omega : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · have ha1 := hle a (by simp); have hb1 := hpos b (by simp)
      have hc1 := hpos c (by simp); have hd1 := hpos d (by simp)
      have hab : b ≤ a := (List.pairwise_cons.mp hp).1 b (by simp)
      have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
      have hcd : d ≤ c :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d
          (by simp)
      simp at hsum
      have hsol : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
      simp [hsol]
    · have ha1 := hpos a (by simp); have hb1 := hpos b (by simp); have hc1 := hpos c (by simp)
      have hd1 := hpos d (by simp); have he1 := hpos e (by simp)
      simp at hsum
      have hsol : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
      simp [hsol]
    · have ha1 := hpos a (by simp); have hb1 := hpos b (by simp); have hc1 := hpos c (by simp)
      have hd1 := hpos d (by simp); have he1 := hpos e (by simp); have hf1 := hpos f (by simp)
      simp at hsum; omega
  have hmap_eq : ∀ {R : PSentence Unit},
      L = R.toSentence.map NonemptyWord.size → Q = R := fun {R} hLR ↦
    PSentence.ext ((List.map_injective_iff.mpr fun _ _ h ↦ NonemptyWord.size_injective h) hLR)
  rcases heq_list hL_pair hL_pos hL_le hL_sum with h | h | h | h | h
  · exact h1 (hmap_eq h)
  · exact h2 (hmap_eq h)
  · exact h3 (hmap_eq h)
  · exact h4 (hmap_eq h)
  · exact h5 (hmap_eq h)

private lemma ne_of_ex2657_sizes {P Q : PSentence Unit} {l₁ l₂ : List ℕ}
    (h1 : P.toSentence.map NonemptyWord.size = l₁)
    (h2 : Q.toSentence.map NonemptyWord.size = l₂) (hne : l₁ ≠ l₂) : P ≠ Q := fun h ↦
  hne (h1.symm.trans ((congrArg (fun R : PSentence Unit ↦
    R.toSentence.map NonemptyWord.size) h).trans h2))

/-- **Example 5.7 (`main.tex` L2658, corrected)**:
`s^*_{(aaa, aa)} = m_{(aaa, aa)} + m_{(aaa, a, a)} + 2 m_{(aa, aa, a)} + 3 m_{(aa, a, a, a)} +
5 m_{(a, a, a, a, a)}`. -/
theorem example_L2657_coloredDualSchur :
    coloredDualSchur ex2657P32 =
      symAM ex2657P32 + symAM ex2657Q311 + (2 : ℚ) • symAM ex2657Q221 +
        (3 : ℚ) • symAM ex2657Q2111 + (5 : ℚ) • symAM ex2657Q11111 := by
  have hd_32_311 : ex2657P32 ≠ ex2657Q311 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_32_221 : ex2657P32 ≠ ex2657Q221 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_32_2111 : ex2657P32 ≠ ex2657Q2111 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_32_11111 : ex2657P32 ≠ ex2657Q11111 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_311_221 : ex2657Q311 ≠ ex2657Q221 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_311_2111 : ex2657Q311 ≠ ex2657Q2111 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_311_11111 : ex2657Q311 ≠ ex2657Q11111 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_221_2111 : ex2657Q221 ≠ ex2657Q2111 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_221_11111 : ex2657Q221 ≠ ex2657Q11111 := ne_of_ex2657_sizes rfl rfl (by decide)
  have hd_2111_11111 : ex2657Q2111 ≠ ex2657Q11111 := ne_of_ex2657_sizes rfl rfl (by decide)
  refine ext_symACoeffM fun Q ↦ ?_
  rw [symACoeffM_coloredDualSchur]
  simp only [map_add, map_smul, symACoeffM_symAM, smul_eq_mul]
  by_cases h1 : ex2657P32 = Q
  · subst h1
    simp [hd_32_311.symm, hd_32_221.symm, hd_32_2111.symm, hd_32_11111.symm]
  · by_cases h2 : ex2657Q311 = Q
    · subst h2
      simp [coloredKostka_ex2657_311, hd_32_311, hd_311_221.symm, hd_311_2111.symm,
        hd_311_11111.symm]
    · by_cases h3 : ex2657Q221 = Q
      · subst h3
        simp [coloredKostka_ex2657_221, hd_32_221, hd_311_221, hd_221_2111.symm,
          hd_221_11111.symm]
      · by_cases h4 : ex2657Q2111 = Q
        · subst h4
          simp [coloredKostka_ex2657_2111, hd_32_2111, hd_311_2111, hd_221_2111,
            hd_2111_11111.symm]
        · by_cases h5 : ex2657Q11111 = Q
          · subst h5
            simp [coloredKostka_ex2657_11111, hd_32_11111, hd_311_11111, hd_221_11111,
              hd_2111_11111]
          · simp [coloredKostka_ex2657_eq_zero_of_not_mem (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)
              (Ne.symm h4) (Ne.symm h5), h1, h2, h3, h4, h5]

/-- **Example 5.7 (`main.tex` L2659, corrected)**: uncoloring `s^*_{(aaa, aa)}` yields
`m_{(3,2)} + m_{(3,1,1)} + 2 m_{(2,2,1)} + 3 m_{(2,1,1,1)} + 5 m_{(1,1,1,1,1)} = s_{(3,2)}`. -/
theorem example_L2657_symAUncolor :
    symAUncolor (coloredDualSchur ex2657P32) =
      symM ⟨5, ex2657P32.wlPartition⟩ + symM ⟨5, ex2657Q311.wlPartition⟩ +
        (2 : ℚ) • symM ⟨5, ex2657Q221.wlPartition⟩ +
        (3 : ℚ) • symM ⟨5, ex2657Q2111.wlPartition⟩ +
        (5 : ℚ) • symM ⟨5, ex2657Q11111.wlPartition⟩ ∧
      symM ⟨5, ex2657P32.wlPartition⟩ + symM ⟨5, ex2657Q311.wlPartition⟩ +
        (2 : ℚ) • symM ⟨5, ex2657Q221.wlPartition⟩ +
        (3 : ℚ) • symM ⟨5, ex2657Q2111.wlPartition⟩ +
        (5 : ℚ) • symM ⟨5, ex2657Q11111.wlPartition⟩ =
      symS ⟨5, ex2657P32.wlPartition⟩ := by
  have h1 : symAUncolor (coloredDualSchur ex2657P32) =
      symM ⟨5, ex2657P32.wlPartition⟩ + symM ⟨5, ex2657Q311.wlPartition⟩ +
        (2 : ℚ) • symM ⟨5, ex2657Q221.wlPartition⟩ +
        (3 : ℚ) • symM ⟨5, ex2657Q2111.wlPartition⟩ +
        (5 : ℚ) • symM ⟨5, ex2657Q11111.wlPartition⟩ := by
    rw [example_L2657_coloredDualSchur]
    simp only [map_add, map_smul, symAUncolor_symAM_of_unique, ex2657P32_size, ex2657Q311_size,
      ex2657Q221_size, ex2657Q2111_size, ex2657Q11111_size]
  refine ⟨h1, ?_⟩
  exact h1.symm.trans (symAUncolor_coloredDualSchur ex2657P32)

/-- Erratum witness for `main.tex` L2658: omitting the `m_{(aaa, a, a)}` (`(3, 1, 1)`) term yields a
strictly different element of `SymA Unit`. -/
theorem example_L2657_erratum_ne :
    coloredDualSchur ex2657P32 ≠
      symAM ex2657P32 + (2 : ℚ) • symAM ex2657Q221 +
        (3 : ℚ) • symAM ex2657Q2111 + (5 : ℚ) • symAM ex2657Q11111 := by
  intro h
  have hc := congrArg (symACoeffM ex2657Q311) h
  rw [symACoeffM_coloredDualSchur, coloredKostka_ex2657_311, Nat.cast_one] at hc
  simp only [map_add, map_smul, symACoeffM_symAM, smul_eq_mul] at hc
  have h1 : ex2657P32 ≠ ex2657Q311 := ne_of_ex2657_sizes rfl rfl (by decide)
  have h2 : ex2657Q221 ≠ ex2657Q311 := ne_of_ex2657_sizes rfl rfl (by decide)
  have h3 : ex2657Q2111 ≠ ex2657Q311 := ne_of_ex2657_sizes rfl rfl (by decide)
  have h4 : ex2657Q11111 ≠ ex2657Q311 := ne_of_ex2657_sizes rfl rfl (by decide)
  simp [h1, h2, h3, h4] at hc

end Examples

end Papers.arxiv_2412_11013
