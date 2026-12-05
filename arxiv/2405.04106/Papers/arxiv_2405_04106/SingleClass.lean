module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.Similarity
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Single-class core characterizations and non-SQD decomposition in `M_2(F_q)`

This module formalizes `Proposition \ref{Single class prop}` (characterizing core sets inside a
single IRR, SQR, or SQD minimal polynomial class) and `Proposition \ref{Purely core non-SQD prop}`
(showing that core subsets of unions of non-SQD minimal polynomial classes are purely core) from
Rissner and Werner (`arXiv:2405.04106`), working under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.isCore_of_subset_minpolyClass_isLin`: every subset of a LIN class is
  core (`[Werner 2022, Lemma 3.3]`).
* `Papers.arxiv_2405_04106.isCore_iff_two_le_ncard_of_isIRR`,
  `Papers.arxiv_2405_04106.isCore_iff_exists_isUnit_sub_of_isSQR_or_isSQD`, and
  `Papers.arxiv_2405_04106.isCore_iff_lModule_eq_bot_of_isSQD`:
  `Proposition \ref{Single class prop}`.
* `Papers.arxiv_2405_04106.isCore_inter_minpolyClass_of_isCore_of_not_isSQD` and
  `Papers.arxiv_2405_04106.isCore_iff_isPurelyCore_of_subset_iUnion_nonSQD`:
  `Proposition \ref{Purely core non-SQD prop}`.

## Source correspondence

* `section-results.tex:80-87`: LIN and non-SQD core properties.
* `section-prelim_and_sizes.tex:80-123`: `Single class prop`, `Purely core non-SQD prop`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section SingleClassProp

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- Any subset of a LIN class is core (`[Werner 2022, Lemma 3.3]`). -/
theorem isCore_of_subset_minpolyClass_isLin {m : F[X]} (hm : IsLin m)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m) :
    IsCore S := by
  obtain ⟨a, rfl⟩ := isLin_iff_exists_X_sub_C.mp hm
  refine isCore_of_subset_range_scalar fun A hA => ?_
  exact ⟨a, (minpoly_eq_X_sub_C_iff.mp (mem_minpolyClass_iff.mp (hS hA))).symm⟩

private lemma linear_poly_coeff_mul_sub_eq_zero {m : F[X]} (hm : m.Monic) (hdeg : m.natDegree = 2)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m) (hcore : ¬ IsCore S)
    (hne : S.Nonempty) :
    ∃ α : Matrix (Fin 2) (Fin 2) F, α ≠ 0 ∧ ∀ A ∈ S, ∀ B ∈ S, α * (A - B) = 0 := by
  obtain ⟨f, hf, hf1⟩ := (not_isCore_iff_exists_natDegree_eq_one hm hdeg hS hne).mp hcore
  rw [mem_nullIdeal_iff] at hf
  have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
  have hα0 : f.coeff 1 ≠ 0 := by
    have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf1; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hf0
    rwa [Polynomial.leadingCoeff, hf1] at hlc
  refine ⟨f.coeff 1, hα0, fun A hA B hB => ?_⟩
  have heA : f.coeff 1 * A + f.coeff 0 = 0 := by
    have h := hf A hA
    rwa [hf_eq, eval_add, eval_mul_X, eval_C, eval_C] at h
  have heB : f.coeff 1 * B + f.coeff 0 = 0 := by
    have h := hf B hB
    rwa [hf_eq, eval_add, eval_mul_X, eval_C, eval_C] at h
  rw [mul_sub]
  calc
    f.coeff 1 * A - f.coeff 1 * B =
        (f.coeff 1 * A + f.coeff 0) - (f.coeff 1 * B + f.coeff 0) := by abel
    _ = 0 := by rw [heA, heB, sub_self]

omit [Finite F] in
private lemma natDegree_C_mul_X_sub_scalar {α : Matrix (Fin 2) (Fin 2) F} (hα : α ≠ 0) (c : F) :
    (C α * (X - C (Matrix.scalar (Fin 2) c))).natDegree = 1 := by
  have heq : C α * (X - C (Matrix.scalar (Fin 2) c)) =
      scalarPoly (Fin 2) (X - C c) * C α := by
    rw [← scalarPoly_C (n := Fin 2) c, ← scalarPoly_X (n := Fin 2), ← scalarPoly_sub]
    exact (commute_scalarPoly (Fin 2) (X - C c) (C α)).eq.symm
  rw [heq, (scalarPoly_monic (Fin 2) (monic_X_sub_C c)).natDegree_mul' (C_ne_zero.mpr hα),
    scalarPoly_natDegree, natDegree_X_sub_C, natDegree_C]

/-- Part 1 of `Proposition \ref{Single class prop}` (`[Werner 2022, Corollary 5.9(2)]`):
a nonempty subset of an IRR class is core iff it has cardinality at least `2`. -/
theorem isCore_iff_two_le_ncard_of_isIRR {m : F[X]} (hm : IsIRR m)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m) (hne : S.Nonempty) :
    IsCore S ↔ 2 ≤ S.ncard := by
  constructor
  · intro hcore
    by_contra! hlt
    have hcard1 : S.ncard = 1 := by
      have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hne
      omega
    obtain ⟨A, hSA⟩ := Set.ncard_eq_one.mp hcard1
    subst hSA
    have hnc : ¬ IsCore ({A} : Set (Matrix (Fin 2) (Fin 2) F)) := by
      rw [not_isCore_iff_exists_natDegree_eq_one hm.monic hm.natDegree_eq hS hne]
      refine ⟨X - C A, mem_nullIdeal_iff.mpr fun B hB => ?_, ?_⟩
      · simp only [Set.mem_singleton_iff] at hB
        subst hB
        simp
      · simp
    exact hnc hcore
  · intro h2
    obtain ⟨A, B, hA, hB, hAB⟩ :=
      (Set.one_lt_ncard_iff (Set.toFinite S)).mp (by omega : 1 < S.ncard)
    by_contra hnc
    obtain ⟨α, hα0, hdiff⟩ :=
      linear_poly_coeff_mul_sub_eq_zero hm.monic hm.natDegree_eq hS hnc hne
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, α i ≠ 0 := by
      by_contra! hz
      exact hα0 (Matrix.ext fun r c => congrFun (hz r) c)
    let v : Fin 2 → F := α i
    have hvA : v ᵥ* A = v ᵥ* B := by
      have h0 : α * (A - B) = 0 := hdiff A hA B hB
      ext j
      have hij := congrFun₂ h0 i j
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply] at hij
      rw [← sub_eq_zero]
      simpa [v, Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib] using hij
    let w : Fin 2 → F := v ᵥ* A
    have hm_eq : m = X ^ 2 + C (m.coeff 1) * X + C (m.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp [coeff_C]
      · simp [coeff_C]
      · by_cases hk : k = 0
        · subst hk
          have h2c : m.coeff 2 = 1 := by rw [← hm.natDegree_eq]; exact hm.monic.leadingCoeff
          simp [h2c]
        · have hk2 : m.natDegree < k + 2 := by rw [hm.natDegree_eq]; omega
          have hm0 : m.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk2
          have hX2 : ((X : F[X]) ^ 2).coeff (k + 2) = 0 := by
            rw [coeff_X_pow]; simp [hk]
          simp [hm0, hX2]
    have hsqA : A ^ 2 + m.coeff 1 • A + m.coeff 0 • 1 = 0 := by
      have hev := minpoly.aeval F A
      rw [mem_minpolyClass_iff.mp (hS hA), hm_eq] at hev
      simpa [Algebra.algebraMap_eq_smul_one, sq, add_assoc] using hev
    have hsqB : B ^ 2 + m.coeff 1 • B + m.coeff 0 • 1 = 0 := by
      have hev := minpoly.aeval F B
      rw [mem_minpolyClass_iff.mp (hS hB), hm_eq] at hev
      simpa [Algebra.algebraMap_eq_smul_one, sq, add_assoc] using hev
    have hA2 : A * A = -(m.coeff 1 • A + m.coeff 0 • 1) := by
      rw [← sq]; exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsqA)
    have hB2 : B * B = -(m.coeff 1 • B + m.coeff 0 • 1) := by
      rw [← sq]; exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsqB)
    have hw_eq : w ᵥ* A = w ᵥ* B := by
      calc
        w ᵥ* A = (v ᵥ* A) ᵥ* A := rfl
        _ = v ᵥ* (A * A) := Matrix.vecMul_vecMul v A A
        _ = v ᵥ* (-(m.coeff 1 • A + m.coeff 0 • 1)) := by rw [hA2]
        _ = -(m.coeff 1 • (v ᵥ* A) + m.coeff 0 • v) := by
              simp [Matrix.vecMul_neg, Matrix.vecMul_add, Matrix.vecMul_smul]
        _ = -(m.coeff 1 • (v ᵥ* B) + m.coeff 0 • v) := by rw [hvA]
        _ = v ᵥ* (-(m.coeff 1 • B + m.coeff 0 • 1)) := by
              simp [Matrix.vecMul_neg, Matrix.vecMul_add, Matrix.vecMul_smul]
        _ = v ᵥ* (B * B) := by rw [hB2]
        _ = (v ᵥ* B) ᵥ* B := (Matrix.vecMul_vecMul v B B).symm
        _ = w ᵥ* B := by rw [← hvA]
    let P : Matrix (Fin 2) (Fin 2) F := Matrix.of ![v, w]
    have hPdet : P.det ≠ 0 := by
      intro hdet
      have hdet' : v 0 * w 1 - v 1 * w 0 = 0 := by
        simpa [P, Matrix.det_fin_two] using hdet
      have hlin : ∃ c : F, w = c • v := by
        by_cases hv0 : v 0 = 0
        · have hv1 : v 1 ≠ 0 := fun h => hi (funext fun r => by
            fin_cases r
            · exact hv0
            · exact h)
          have hw0 : w 0 = 0 := by
            rw [hv0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet'
            exact hdet'.resolve_left hv1
          refine ⟨w 1 / v 1, funext fun r => ?_⟩
          fin_cases r <;> simp [hv0, hv1, hw0]
        · refine ⟨w 0 / v 0, funext fun r => ?_⟩
          fin_cases r
          · simp [hv0]
          · change w 1 = (w 0 / v 0) * v 1
            field_simp [hv0]
            linear_combination hdet'
      obtain ⟨c, hc⟩ := hlin
      have hroot_mat : (A - c • 1)ᵀ *ᵥ v = 0 := by
        have hc0 := congrFun hc 0
        have hc1 := congrFun hc 1
        simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Fin.isValue] at hc0 hc1
        ext j
        fin_cases j <;>
          simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two, Fin.isValue,
            Pi.zero_apply] <;> simp
        · linear_combination hc0
        · linear_combination hc1
      have hdetAc : (A - c • 1).det = 0 := by
        by_contra hnz
        let U := Matrix.nonsingInvUnit (A - c • 1)ᵀ
          (by rw [Matrix.det_transpose]; exact Ne.isUnit hnz)
        have hv0 : v = 0 := by
          have hmv : (U : Matrix (Fin 2) (Fin 2) F) *ᵥ v = 0 := hroot_mat
          have := congrArg
            (fun x => ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x) hmv
          simpa [Matrix.mulVec_mulVec, Units.inv_mul] using this
        exact hi hv0
      have hm_root : m.IsRoot c := by
        have hnsA : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
          notMem_range_scalar_of_natDegree_minpoly_eq_two
            ((mem_minpolyClass_iff.mp (hS hA)) ▸ hm.natDegree_eq)
        have hcpA : A.charpoly = m :=
          (minpoly_eq_charpoly_of_notMem_range_scalar hnsA).symm.trans
            (mem_minpolyClass_iff.mp (hS hA))
        rw [IsRoot, ← hcpA, eval_charpoly_fin_two, hdetAc]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hm_root
      rcases hm.irreducible.isUnit_or_isUnit hq with hu | hu
      · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
      · have hqdeg : q.natDegree = 1 := by
          have hq0 : q ≠ 0 := fun h => hm.monic.ne_zero (by simp [hq, h])
          have hsum := Polynomial.natDegree_mul (monic_X_sub_C c).ne_zero hq0
          rw [← hq, hm.natDegree_eq, natDegree_X_sub_C] at hsum
          omega
        exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)
    have hPA : P * (A - B) = 0 := by
      have h0' : ∀ j : Fin 2, (P * (A - B)) 0 j = 0 := fun j => by
        have h0 := congrFun hvA j
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue] at h0
        simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.sub_apply, Fin.sum_univ_two, Fin.isValue]
        linear_combination h0
      have h1' : ∀ j : Fin 2, (P * (A - B)) 1 j = 0 := fun j => by
        have h1 := congrFun hw_eq j
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue] at h1
        simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.sub_apply, Fin.sum_univ_two, Fin.isValue]
        linear_combination h1
      ext r j
      fin_cases r
      · exact h0' j
      · exact h1' j
    let uP := Matrix.nonsingInvUnit P (Ne.isUnit hPdet)
    have hAB_eq : A = B := by
      have : A - B = 0 := by
        calc
          A - B = ((uP⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              ((uP : Matrix (Fin 2) (Fin 2) F) * (A - B)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = 0 := by rw [show (uP : Matrix (Fin 2) (Fin 2) F) = P from rfl, hPA, mul_zero]
      exact sub_eq_zero.mp this
    exact hAB hAB_eq

/-- Part 2 of `Proposition \ref{Single class prop}` (`[Werner 2022, Theorem 5.14]`):
a nonempty subset of an SQR or SQD class is core iff it contains two matrices with invertible
difference. -/
theorem isCore_iff_exists_isUnit_sub_of_isSQR_or_isSQD {m : F[X]} (hm : IsSQR m ∨ IsSQD m)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m) (hne : S.Nonempty) :
    IsCore S ↔ ∃ A ∈ S, ∃ B ∈ S, IsUnit (A - B) := by
  have hmon : m.Monic := hm.elim IsSQR.monic IsSQD.monic
  have hdeg : m.natDegree = 2 := hm.elim IsSQR.natDegree_eq IsSQD.natDegree_eq
  constructor
  · intro hcore
    by_contra! hsing
    have hdet0 : ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 := fun A hA B hB => by
      have := hsing A hA B hB
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at this
    obtain ⟨A₀, hA₀⟩ := hne
    rcases hm with hsqr | hsqd
    · rw [isSQR_iff] at hsqr
      obtain ⟨a, rfl⟩ := hsqr
      let T : Set (Matrix (Fin 2) (Fin 2) F) := (fun M => M + Matrix.scalar (Fin 2) (-a)) '' S
      have hT_sub : T ⊆ minpolyClass F (X ^ 2) := by
        rintro _ ⟨B, hB, rfl⟩
        rw [mem_minpolyClass_iff]
        have hBm : minpoly F B = (X - C a) ^ 2 := mem_minpolyClass_iff.mp (hS hB)
        have hnsB : B ∉ Set.range (Matrix.scalar (Fin 2)) :=
          notMem_range_scalar_of_natDegree_minpoly_eq_two (hBm ▸ hdeg)
        have hnsT : B + Matrix.scalar (Fin 2) (-a) ∉ Set.range (Matrix.scalar (Fin 2)) := by
          rintro ⟨c, hc⟩
          exact hnsB ⟨c + a, by
            ext i j
            have hce := congrFun₂ hc i j
            simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at hce ⊢
            split_ifs at hce ⊢ <;> linear_combination hce⟩
        rw [minpoly_eq_charpoly_of_notMem_range_scalar hnsT, Matrix.charpoly_fin_two]
        have hcs : (C a : F[X]) ^ 2 = C (a ^ 2) := (map_pow C a 2).symm
        have htB : B.trace = 2 * a := by
          have h1 := (trace_and_det_eq_of_mem_minpolyClass hdeg (hS hB)).1
          rw [h1, sub_sq, hcs]
          simp [-map_pow]
        have hdB : B.det = a ^ 2 := by
          have h0 := (trace_and_det_eq_of_mem_minpolyClass hdeg (hS hB)).2
          rw [h0, sub_sq, hcs]
          simp [-map_pow]
        have htT : (B + Matrix.scalar (Fin 2) (-a)).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
            Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte]
          have htr : B 0 0 + B 1 1 = 2 * a := by
            simpa [Matrix.trace, Fin.sum_univ_two] using htB
          linear_combination htr
        have hdT : (B + Matrix.scalar (Fin 2) (-a)).det = 0 := by
          simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero]
          have h11 : B 0 0 + B 1 1 = 2 * a := by
            simpa [Matrix.trace, Fin.sum_univ_two] using htB
          have h01 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = a ^ 2 := by
            simpa [Matrix.det_fin_two] using hdB
          linear_combination h01 - a * h11
        rw [htT, hdT]; simp
      let Astd : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
      have hAstd : Astd ∈ minpolyClass F (X ^ 2) := by
        rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar (by
          rintro ⟨c, hc⟩; simpa [Astd, Matrix.scalar_apply] using congrFun₂ hc 0 1),
          Matrix.charpoly_fin_two]
        have htr : Astd.trace = 0 := by simp [Astd, Matrix.trace]
        have hdt : Astd.det = 0 := by
          simp only [Astd, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [htr, hdt]; simp
      have hA₀T : A₀ + Matrix.scalar (Fin 2) (-a) ∈ minpolyClass F (X ^ 2) :=
        hT_sub ⟨A₀, hA₀, rfl⟩
      have hdeg2 : ((X : F[X]) ^ 2).natDegree = 2 := by simp
      have hAstd' : Astd ∈ minpolyClass F (X ^ 2) := hAstd
      rw [minpolyClass_eq_conjOrbit hdeg2 hA₀T] at hAstd'
      obtain ⟨U, hU⟩ := hAstd'
      let T' : Set (Matrix (Fin 2) (Fin 2) F) :=
        (fun M => (U : Matrix (Fin 2) (Fin 2) F) * M *
          ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' T
      have hT'_core : IsCore T' := by
        rw [isCore_conj_iff, isCore_image_add_scalar_iff]
        exact hcore
      have hT'_sub : T' ⊆ minpolyClass F (X ^ 2) := by
        rintro _ ⟨M, hM, rfl⟩
        rw [mem_minpolyClass_iff, minpoly_conj]
        exact mem_minpolyClass_iff.mp (hT_sub hM)
      have hAstd_mem : Astd ∈ T' := ⟨A₀ + Matrix.scalar (Fin 2) (-a), ⟨A₀, hA₀, rfl⟩, hU⟩
      have hkill : C !![(0 : F), 1; 0, 0] * X ∈ nullIdeal T' := by
        rw [mem_nullIdeal_iff]
        rintro B ⟨M, ⟨B₀, hB₀, rfl⟩, rfl⟩
        rw [eval_mul_X, eval_C]
        have hB_mem := hT'_sub ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
        set B' := (U : Matrix (Fin 2) (Fin 2) F) * (B₀ + Matrix.scalar (Fin 2) (-a)) *
          ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        obtain ⟨htB', hdB'⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg2 hB_mem
        simp only [coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, neg_zero,
          OfNat.zero_ne_ofNat] at htB' hdB'
        change B'.trace = 0 at htB'
        change B'.det = 0 at hdB'
        have hdiff_det : (B' - Astd).det = 0 := by
          have heq : B' - Astd = (U : Matrix (Fin 2) (Fin 2) F) * (B₀ - A₀) *
              ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
            rw [← hU]
            simp only [B', mul_add, add_mul, mul_sub, sub_mul]
            have hc1 : (U : Matrix (Fin 2) (Fin 2) F) * Matrix.scalar (Fin 2) (-a) *
                ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
                Matrix.scalar (Fin 2) (-a) := by
              have hsc : Matrix.scalar (Fin 2) (-a) =
                  (-a) • (1 : Matrix (Fin 2) (Fin 2) F) := by
                rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
              rw [hsc, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]
            rw [hc1]; abel
          rw [heq, Matrix.det_mul, Matrix.det_mul, hdet0 B₀ hB₀ A₀ hA₀, mul_zero, zero_mul]
        have htr' : B' 0 0 + B' 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using htB'
        have h0010 : B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 = 0 := by
          simpa [Matrix.det_fin_two] using hdB'
        have hdiff_eq : B' 0 0 * B' 1 1 - (B' 0 1 - 1) * B' 1 0 = 0 := by
          simpa [Astd, Matrix.det_fin_two, Matrix.sub_apply] using hdiff_det
        have h10 : B' 1 0 = 0 := by linear_combination hdiff_eq - h0010
        have h00sq : B' 0 0 * B' 0 0 = 0 := by
          linear_combination -h0010 + B' 0 0 * htr' - B' 0 1 * h10
        have h00 : B' 0 0 = 0 := mul_self_eq_zero.mp h00sq
        have h11 : B' 1 1 = 0 := by linear_combination htr' - h00
        have hc00 : (!![(0 : F), 1; 0, 0] * B') 0 0 = 0 := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Fin.sum_univ_two, Fin.isValue]
          rw [h10]; ring
        have hc01 : (!![(0 : F), 1; 0, 0] * B') 0 1 = 0 := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Fin.sum_univ_two, Fin.isValue]
          rw [h11]; ring
        have hc10 : (!![(0 : F), 1; 0, 0] * B') 1 0 = 0 := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, Fin.sum_univ_two, Fin.isValue]
          ring
        have hc11 : (!![(0 : F), 1; 0, 0] * B') 1 1 = 0 := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, Fin.sum_univ_two, Fin.isValue]
          ring
        change !![(0 : F), 1; 0, 0] * B' = 0
        ext i j
        fin_cases i <;> fin_cases j
        · exact hc00
        · exact hc01
        · exact hc10
        · exact hc11
      have hnc : ¬ IsCore T' := by
        rw [not_isCore_iff_exists_natDegree_eq_one (monic_X.pow 2) hdeg2 hT'_sub ⟨Astd, hAstd_mem⟩]
        refine ⟨C !![(0 : F), 1; 0, 0] * X, hkill, ?_⟩
        rw [natDegree_C_mul_X _ (fun h => by simpa using congrFun₂ h 0 1)]
      exact hnc hT'_core
    · rw [isSQD_iff] at hsqd
      obtain ⟨a, b, hab, rfl⟩ := hsqd
      let Astd : Matrix (Fin 2) (Fin 2) F := !![a, 0; 0, b]
      have hAstd : Astd ∈ minpolyClass F ((X - C a) * (X - C b)) := by
        rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar (by
          rintro ⟨c, hc⟩
          have h0 : c = a := by simpa [Astd, Matrix.scalar_apply] using congrFun₂ hc 0 0
          have h1 : c = b := by simpa [Astd, Matrix.scalar_apply] using congrFun₂ hc 1 1
          exact hab (h0.symm.trans h1)), Matrix.charpoly_fin_two]
        have htr : Astd.trace = a + b := by simp [Astd, Matrix.trace]
        have hdt : Astd.det = a * b := by
          simp only [Astd, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [htr, hdt]
        simp only [sub_mul, mul_sub]
        ring_nf
        simp only [C_add, C_mul]; ring
      have hAstd' : Astd ∈ minpolyClass F ((X - C a) * (X - C b)) := hAstd
      rw [minpolyClass_eq_conjOrbit hdeg (hS hA₀)] at hAstd'
      obtain ⟨U, hU⟩ := hAstd'
      let T' : Set (Matrix (Fin 2) (Fin 2) F) :=
        (fun M => (U : Matrix (Fin 2) (Fin 2) F) * M *
          ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' S
      have hT'_core : IsCore T' := (isCore_conj_iff U S).mpr hcore
      have hT'_sub : T' ⊆ minpolyClass F ((X - C a) * (X - C b)) := by
        rintro _ ⟨M, hM, rfl⟩
        rw [mem_minpolyClass_iff, minpoly_conj]
        exact mem_minpolyClass_iff.mp (hS hM)
      have hT'_det : ∀ M₁ ∈ T', ∀ M₂ ∈ T', (M₁ - M₂).det = 0 := by
        rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩
        dsimp only
        rw [← sub_mul, ← mul_sub, Matrix.det_mul, Matrix.det_mul, hdet0 M₁ hM₁ M₂ hM₂,
          mul_zero, zero_mul]
      have hdiag : ∀ M ∈ T', M 0 0 = a ∧ M 1 1 = b ∧ (M 0 1 = 0 ∨ M 1 0 = 0) := by
        intro M hM
        obtain ⟨htM, hdM⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg (hT'_sub hM)
        have htr : M 0 0 + M 1 1 = a + b := by
          rw [← show M.trace = M 0 0 + M 1 1 from by simp [Matrix.trace, Fin.sum_univ_two], htM]
          simp [coeff_X, coeff_C, mul_sub, sub_mul, coeff_mul_X]; ring
        have hdt : M 0 0 * M 1 1 - M 0 1 * M 1 0 = a * b := by
          rw [← Matrix.det_fin_two, hdM]
          simp [sub_mul, mul_sub, coeff_C, coeff_X]
        have hMA : (M - Astd).det = 0 := hT'_det M hM Astd ⟨A₀, hA₀, hU⟩
        have hMA' : (M 0 0 - a) * (M 1 1 - b) - M 0 1 * M 1 0 = 0 := by
          simpa [Astd, Matrix.det_fin_two, Matrix.sub_apply] using hMA
        have hprod : (M 0 0 - a) * (a - b) = 0 := by
          linear_combination hMA' - hdt + a * htr
        have h00 : M 0 0 = a := by
          rcases mul_eq_zero.mp hprod with h | h
          · exact sub_eq_zero.mp h
          · exact absurd (sub_eq_zero.mp h) hab
        have h11 : M 1 1 = b := by linear_combination htr - h00
        have h010 : M 0 1 * M 1 0 = 0 := by
          rw [h00, h11] at hdt
          linear_combination -hdt
        exact ⟨h00, h11, mul_eq_zero.mp h010⟩
      by_cases hex : ∃ M ∈ T', M 0 1 ≠ 0
      · obtain ⟨M₁, hM₁, hM₁01⟩ := hex
        have hall10 : ∀ M ∈ T', M 1 0 = 0 := fun M hM => by
          obtain ⟨h00, h11, h01 | h10⟩ := hdiag M hM
          · obtain ⟨h100, h111, _⟩ := hdiag M₁ hM₁
            have h110 : M₁ 1 0 = 0 := (hdiag M₁ hM₁).2.2.resolve_left hM₁01
            have hdet12 : (M₁ - M).det = 0 := hT'_det M₁ hM₁ M hM
            have hneg : (M₁ 0 1 - M 0 1) * (-M 1 0) = 0 := by
              simpa [Matrix.det_fin_two, Matrix.sub_apply, h00, h11, h100, h111, h110] using hdet12
            rcases mul_eq_zero.mp hneg with hdiff01 | hMz
            · have hM01nz : M 0 1 ≠ 0 := fun h => hM₁01 (by linear_combination hdiff01 + h)
              exact (hdiag M hM).2.2.resolve_left hM01nz
            · exact neg_eq_zero.mp hMz
          · exact h10
        let α : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, 1]
        have hα0 : α ≠ 0 := fun h => by
          have := congrFun₂ h 1 1; simp [α] at this
        have hα_mem : C α * (X - C (Matrix.scalar (Fin 2) b)) ∈ nullIdeal T' := by
          rw [← mem_lModule_iff_nullIdeal, mem_lModule_iff]
          intro M hM
          obtain ⟨_, h11, _⟩ := hdiag M hM
          have h10 := hall10 M hM
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [α, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              Fin.sum_univ_two, h11, h10]
        have hnc : ¬ IsCore T' := by
          rw [not_isCore_iff_exists_natDegree_eq_one hmon hdeg hT'_sub ⟨Astd, ⟨A₀, hA₀, hU⟩⟩]
          exact ⟨_, hα_mem, natDegree_C_mul_X_sub_scalar hα0 b⟩
        exact hnc hT'_core
      · push Not at hex
        let α : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]
        have hα0 : α ≠ 0 := fun h => by
          have := congrFun₂ h 0 0; simp [α] at this
        have hα_mem : C α * (X - C (Matrix.scalar (Fin 2) a)) ∈ nullIdeal T' := by
          rw [← mem_lModule_iff_nullIdeal, mem_lModule_iff]
          intro M hM
          obtain ⟨h00, _, _⟩ := hdiag M hM
          have h01 := hex M hM
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [α, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              Fin.sum_univ_two, h00, h01]
        have hnc : ¬ IsCore T' := by
          rw [not_isCore_iff_exists_natDegree_eq_one hmon hdeg hT'_sub ⟨Astd, ⟨A₀, hA₀, hU⟩⟩]
          exact ⟨_, hα_mem, natDegree_C_mul_X_sub_scalar hα0 a⟩
        exact hnc hT'_core
  · rintro ⟨A, hA, B, hB, hAB⟩
    by_contra hnc
    obtain ⟨α, hα0, hdiff⟩ := linear_poly_coeff_mul_sub_eq_zero hmon hdeg hS hnc hne
    obtain ⟨U, hU⟩ := hAB
    have hα : α = 0 := by
      calc
        α = (α * (U : Matrix (Fin 2) (Fin 2) F)) *
            ((U⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [hU, hdiff A hA B hB, zero_mul]
    exact hα0 hα

/-- Part 3 of `Proposition \ref{Single class prop}` (`[Werner 2022, Proposition 6.4(3)]`):
a nonempty subset `S` of an SQD class `C((X - a)(X - b))` is core iff both `L`-modules
`L(S, a)` and `L(S, b)` vanish. -/
theorem isCore_iff_lModule_eq_bot_of_isSQD {a b : F} (hab : a ≠ b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)}
    (hS : S ⊆ minpolyClass F ((X - C a) * (X - C b))) (hne : S.Nonempty) :
    IsCore S ↔ lModule S a = ⊥ ∧ lModule S b = ⊥ := by
  have hmon : ((X - C a) * (X - C b)).Monic := (monic_X_sub_C a).mul (monic_X_sub_C b)
  have hdeg : ((X - C a) * (X - C b)).natDegree = 2 := by
    rw [natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  constructor
  · intro hcore
    have hbot : ∀ r : F, lModule S r = ⊥ := fun r => by
      by_contra hne_bot
      obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hne_bot
      have hnc : ¬ IsCore S := by
        rw [not_isCore_iff_exists_natDegree_eq_one hmon hdeg hS hne]
        exact ⟨_, mem_lModule_iff_nullIdeal.mp hα, natDegree_C_mul_X_sub_scalar hα0 r⟩
      exact hnc hcore
    exact ⟨hbot a, hbot b⟩
  · rintro ⟨hLa, hLb⟩
    by_contra hnc
    obtain ⟨α, hα0, hdiff⟩ := linear_poly_coeff_mul_sub_eq_zero hmon hdeg hS hnc hne
    obtain ⟨A, hA⟩ := hne
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, α i ≠ 0 := by
      by_contra! hz
      exact hα0 (Matrix.ext fun r c => congrFun (hz r) c)
    let v : Fin 2 → F := α i
    have hv_eq : ∀ B ∈ S, v ᵥ* B = v ᵥ* A := fun B hB => by
      have h0 : α * (B - A) = 0 := hdiff B hB A hA
      ext j
      have hij := congrFun₂ h0 i j
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply] at hij
      rw [← sub_eq_zero]
      simpa [v, Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib] using hij
    let u : Fin 2 → F := v ᵥ* (A - b • 1)
    let w : Fin 2 → F := v ᵥ* (A - a • 1)
    have huw : u - w = (a - b) • v := by
      ext j
      fin_cases j <;>
        simp [u, w, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    have huv : u ≠ 0 ∨ w ≠ 0 := by
      by_contra! hz
      have h0 : (a - b) • v = 0 := by rw [← huw, hz.1, hz.2, sub_self]
      have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
      exact hi (smul_eq_zero.mp h0 |>.resolve_left hab0)
    have hkill_sq : ∀ B ∈ S, (B - b • 1) * (B - a • 1) = 0 ∧
        (B - a • 1) * (B - b • 1) = 0 := fun B hB => by
      have hev := minpoly.aeval F B
      rw [mem_minpolyClass_iff.mp (hS hB)] at hev
      simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hev
      have hcomm : (B - b • 1) * (B - a • 1) = (B - a • 1) * (B - b • 1) := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
          smul_smul, mul_comm b a]
        abel
      exact ⟨hcomm ▸ hev, hev⟩
    let rowMat : (Fin 2 → F) → Matrix (Fin 2) (Fin 2) F := fun r => Matrix.of ![r, 0]
    have hrowMat_ne : ∀ {r : Fin 2 → F}, r ≠ 0 → rowMat r ≠ 0 := fun hr hm0 =>
      hr (funext fun j => by
        have := congrFun₂ hm0 0 j
        simpa [rowMat] using this)
    have hrowMat_mul : ∀ {r : Fin 2 → F} {M : Matrix (Fin 2) (Fin 2) F},
        r ᵥ* M = 0 → rowMat r * M = 0 := fun hr => by
      ext k j
      fin_cases k
      · have hj := congrFun hr j
        simpa [rowMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hj
      · simp [rowMat, Matrix.mul_apply]
    rcases huv with hu0 | hw0
    · have hu_mem : rowMat u ∈ lModule S a := by
        rw [mem_lModule_iff]
        intro B hB
        refine hrowMat_mul ?_
        have huB : u = v ᵥ* (B - b • 1) := by
          simp only [u, Matrix.vecMul_sub, Matrix.vecMul_smul, hv_eq B hB]
        rw [huB, Matrix.vecMul_vecMul, (hkill_sq B hB).1, Matrix.vecMul_zero]
      have heq : rowMat u = 0 := by rw [hLa] at hu_mem; exact hu_mem
      exact hrowMat_ne hu0 heq
    · have hw_mem : rowMat w ∈ lModule S b := by
        rw [mem_lModule_iff]
        intro B hB
        refine hrowMat_mul ?_
        have hwB : w = v ᵥ* (B - a • 1) := by
          simp only [w, Matrix.vecMul_sub, Matrix.vecMul_smul, hv_eq B hB]
        rw [hwB, Matrix.vecMul_vecMul, (hkill_sq B hB).2, Matrix.vecMul_zero]
      have heq : rowMat w = 0 := by rw [hLb] at hw_mem; exact hw_mem
      exact hrowMat_ne hw0 heq

end SingleClassProp

section PurelyCoreNonSQD

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
private lemma poly_isCoprime_of_irreducible_of_not_dvd {p q : F[X]}
    (hp : Irreducible p) (hnd : ¬ p ∣ q) : IsCoprime p q := by
  classical
  set g := EuclideanDomain.gcd p q
  have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hgq : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hgu : IsUnit g := by
    rcases hp.dvd_iff.mp hgp with hu | ha
    · exact hu
    · exact absurd (ha.dvd.trans hgq) hnd
  obtain ⟨u, hu⟩ := hgu
  refine ⟨EuclideanDomain.gcdA p q * ((u⁻¹ : F[X]ˣ) : F[X]),
    EuclideanDomain.gcdB p q * ((u⁻¹ : F[X]ˣ) : F[X]), ?_⟩
  have hbez := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
  calc
    EuclideanDomain.gcdA p q * ((u⁻¹ : F[X]ˣ) : F[X]) * p +
        EuclideanDomain.gcdB p q * ((u⁻¹ : F[X]ˣ) : F[X]) * q =
        (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) *
          ((u⁻¹ : F[X]ˣ) : F[X]) := by ring
    _ = g * ((u⁻¹ : F[X]ˣ) : F[X]) := by rw [hbez]
    _ = 1 := by rw [← hu]; simp

omit [Finite F] in
private lemma dvd_of_dvd_mul_scalarPoly_of_isCoprime {p q : F[X]} (hcop : IsCoprime p q)
    {f : (Matrix (Fin 2) (Fin 2) F)[X]}
    (hdvd : scalarPoly (Fin 2) p ∣ f * scalarPoly (Fin 2) q) :
    scalarPoly (Fin 2) p ∣ f := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨r, hr⟩ := hdvd
  have h1 : scalarPoly (Fin 2) u * scalarPoly (Fin 2) p +
      scalarPoly (Fin 2) v * scalarPoly (Fin 2) q = 1 := by
    rw [← scalarPoly_mul, ← scalarPoly_mul, ← scalarPoly_add, huv, scalarPoly_one]
  refine ⟨f * scalarPoly (Fin 2) u + r * scalarPoly (Fin 2) v, ?_⟩
  calc
    f = f * 1 := (mul_one f).symm
    _ = f * (scalarPoly (Fin 2) u * scalarPoly (Fin 2) p +
          scalarPoly (Fin 2) v * scalarPoly (Fin 2) q) := by rw [h1]
    _ = f * scalarPoly (Fin 2) u * scalarPoly (Fin 2) p +
          (f * scalarPoly (Fin 2) q) * scalarPoly (Fin 2) v := by
            rw [mul_add, (commute_scalarPoly (Fin 2) v (scalarPoly (Fin 2) q)).eq]
            simp only [mul_assoc]
    _ = scalarPoly (Fin 2) p * (f * scalarPoly (Fin 2) u + r * scalarPoly (Fin 2) v) := by
            rw [hr, mul_add, (commute_scalarPoly (Fin 2) p (f * scalarPoly (Fin 2) u)).eq]
            simp only [mul_assoc]

omit [Finite F] in
private lemma mul_scalarPoly_mem_nullIdeal {S : Set (Matrix (Fin 2) (Fin 2) F)} {m ψ : F[X]}
    {f : (Matrix (Fin 2) (Fin 2) F)[X]} (hf : f ∈ nullIdeal (S ∩ minpolyClass F m))
    (hψ : ∀ B ∈ S \ minpolyClass F m, minpoly F B ∣ ψ) :
    f * scalarPoly (Fin 2) ψ ∈ nullIdeal S := by
  rw [mem_nullIdeal_iff] at hf ⊢
  intro B hB
  by_cases hBm : B ∈ minpolyClass F m
  · have hcomm : f * scalarPoly (Fin 2) ψ = scalarPoly (Fin 2) ψ * f :=
      (commute_scalarPoly (Fin 2) ψ f).eq.symm
    rw [hcomm]
    exact (mem_nullIdeal_iff.mp (Ideal.mul_mem_left (nullIdeal {B}) _
      (mem_nullIdeal_iff.mpr fun C hC => by
        rw [Set.mem_singleton_iff.mp hC]
        exact hf B ⟨hB, hBm⟩))) B (Set.mem_singleton B)
  · have hψB : (scalarPoly (Fin 2) ψ).eval B = 0 := by
      rw [eval_scalarPoly]
      obtain ⟨r, hr⟩ := hψ B ⟨hB, hBm⟩
      rw [hr, map_mul, minpoly.aeval, zero_mul]
    exact (mem_nullIdeal_iff.mp (Ideal.mul_mem_left (nullIdeal {B}) _
      (mem_nullIdeal_iff.mpr fun C hC => by
        rw [Set.mem_singleton_iff.mp hC]
        exact hψB))) B (Set.mem_singleton B)

/-- If `S` is core and `m` is not SQD, then `S ∩ C(m)` is core
(`[Werner 2022, Corollary 5.4, Proposition 5.12]`). -/
theorem isCore_inter_minpolyClass_of_isCore_of_not_isSQD
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : IsCore S) {m : F[X]} (hm : ¬ IsSQD m) :
    IsCore (S ∩ minpolyClass F m) := by
  by_cases hne : (S ∩ minpolyClass F m).Nonempty
  · obtain ⟨A₀, hA₀S, hA₀m⟩ := hne
    have hm_eq : minpoly F A₀ = m := mem_minpolyClass_iff.mp hA₀m
    have hmon : m.Monic := hm_eq ▸ minpoly.monic (Matrix.isIntegral A₀)
    have hpos : 0 < m.natDegree := hm_eq ▸ minpoly.natDegree_pos (Matrix.isIntegral A₀)
    have hle : m.natDegree ≤ 2 := by
      have hd := Matrix.minpoly_dvd_charpoly A₀
      rw [hm_eq] at hd
      have := Polynomial.natDegree_le_of_dvd hd (Matrix.charpoly_monic A₀).ne_zero
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    by_cases hdeg1 : m.natDegree = 1
    · exact isCore_of_subset_minpolyClass_isLin (isLin_iff.mpr ⟨hmon, hdeg1⟩)
        Set.inter_subset_right
    · have hdeg2 : m.natDegree = 2 := by omega
      rcases quad_monic_trichotomy hmon hdeg2 with hirr | hsqr | hsqd
      · by_contra hnc
        obtain ⟨f, hf, hf1⟩ := (not_isCore_iff_exists_natDegree_eq_one hmon hdeg2
          Set.inter_subset_right ⟨A₀, hA₀S, hA₀m⟩).mp hnc
        let Rset := (Set.toFinite (S \ minpolyClass F m)).toFinset
        let ψ : F[X] := ∏ B ∈ Rset, minpoly F B
        have hcop_B : ∀ B ∈ Rset, IsCoprime m (minpoly F B) := fun B hBR => by
          have hB : B ∈ S \ minpolyClass F m := (Set.Finite.mem_toFinset _).mp hBR
          refine poly_isCoprime_of_irreducible_of_not_dvd hirr.irreducible fun hdvd => ?_
          have hBdeg : (minpoly F B).natDegree ≤ 2 := by
            have := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly B)
              (Matrix.charpoly_monic B).ne_zero
            rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
          have hBeq : minpoly F B = m := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
            hmon (minpoly.monic (Matrix.isIntegral B)) hdvd (by omega)
          exact hB.2 (mem_minpolyClass_iff.mpr hBeq)
        have hcop : IsCoprime m ψ := IsCoprime.prod_right hcop_B
        have hmem : f * scalarPoly (Fin 2) ψ ∈ nullIdeal S :=
          mul_scalarPoly_mem_nullIdeal hf fun B hB =>
            Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset _).mpr hB)
        have hdvd_mul : scalarPoly (Fin 2) m ∣ f * scalarPoly (Fin 2) ψ := by
          rw [← hm_eq]
          exact (isCore_iff_forall_minpoly_dvd S).mp hS A₀ hA₀S _ hmem
        obtain ⟨q, hq⟩ := dvd_of_dvd_mul_scalarPoly_of_isCoprime hcop hdvd_mul
        have hq0 : q ≠ 0 := fun h => by simp [hq, h] at hf1
        have hdeg_f := (scalarPoly_monic (Fin 2) hmon).natDegree_mul' hq0
        rw [← hq, hf1, scalarPoly_natDegree, hdeg2] at hdeg_f
        omega
      · rw [isSQR_iff] at hsqr
        obtain ⟨a, rfl⟩ := hsqr
        by_contra hnc
        obtain ⟨f, hf, hf1⟩ := (not_isCore_iff_exists_natDegree_eq_one hmon hdeg2
          Set.inter_subset_right ⟨A₀, hA₀S, hA₀m⟩).mp hnc
        let Rset := (Set.toFinite (S \ minpolyClass F ((X - C a) ^ 2))).toFinset
        let qB : Matrix (Fin 2) (Fin 2) F → F[X] := fun B =>
          by classical exact if X - C a ∣ minpoly F B then minpoly F B /ₘ (X - C a) else minpoly F B
        have hqB_dvd : ∀ B : Matrix (Fin 2) (Fin 2) F,
            minpoly F B ∣ (X - C a) * qB B := fun B => by
          classical
          change minpoly F B ∣
            (X - C a) * if X - C a ∣ minpoly F B then minpoly F B /ₘ (X - C a) else minpoly F B
          split_ifs with hd
          · have hmod := Polynomial.modByMonic_add_div (minpoly F B) (X - C a)
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_sub_C a)).mpr hd, zero_add] at hmod
            exact ⟨1, by rw [mul_one]; exact hmod⟩
          · exact dvd_mul_left _ _
        have hqB_nd : ∀ B ∈ Rset, ¬ (X - C a ∣ qB B) := fun B hBR hdvd => by
          classical
          have hB : B ∈ S \ minpolyClass F ((X - C a) ^ 2) := (Set.Finite.mem_toFinset _).mp hBR
          change X - C a ∣ (if X - C a ∣ minpoly F B then
            minpoly F B /ₘ (X - C a) else minpoly F B) at hdvd
          split_ifs at hdvd with h1
          · have hmod := Polynomial.modByMonic_add_div (minpoly F B) (X - C a)
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_sub_C a)).mpr h1, zero_add] at hmod
            have hsq_dvd : (X - C a) ^ 2 ∣ minpoly F B := by
              rw [sq, ← hmod]
              exact mul_dvd_mul_left (X - C a) hdvd
            have hBdeg : (minpoly F B).natDegree ≤ 2 := by
              have := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly B)
                (Matrix.charpoly_monic B).ne_zero
              rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
            have hBeq : minpoly F B = (X - C a) ^ 2 :=
              Polynomial.eq_of_monic_of_dvd_of_natDegree_le
                hmon (minpoly.monic (Matrix.isIntegral B)) hsq_dvd (by omega)
            exact hB.2 (mem_minpolyClass_iff.mpr hBeq)
          · exact h1 hdvd
        let ψ : F[X] := ∏ B ∈ Rset, qB B
        have hcop_lin : IsCoprime (X - C a) ψ := IsCoprime.prod_right fun B hBR =>
          poly_isCoprime_of_irreducible_of_not_dvd (Polynomial.irreducible_X_sub_C a)
            (hqB_nd B hBR)
        have hcop_sq : IsCoprime ((X - C a) ^ 2) ψ := hcop_lin.pow_left
        have hmem1 : f * scalarPoly (Fin 2) ((X - C a) * ψ) ∈ nullIdeal S :=
          mul_scalarPoly_mem_nullIdeal hf fun B hB =>
            (hqB_dvd B).trans (mul_dvd_mul_left _
              (Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset _).mpr hB)))
        have hdvd1 : scalarPoly (Fin 2) ((X - C a) ^ 2) ∣
            f * scalarPoly (Fin 2) ((X - C a) * ψ) := by
          rw [← hm_eq]
          exact (isCore_iff_forall_minpoly_dvd S).mp hS A₀ hA₀S _ hmem1
        have hdvd1' : scalarPoly (Fin 2) ((X - C a) ^ 2) ∣
            f * scalarPoly (Fin 2) (X - C a) := by
          rw [scalarPoly_mul, ← mul_assoc] at hdvd1
          exact dvd_of_dvd_mul_scalarPoly_of_isCoprime hcop_sq hdvd1
        obtain ⟨g, hg⟩ := hdvd1'
        have hfg : f = scalarPoly (Fin 2) (X - C a) * g := by
          have hreg := (scalarPoly_monic (Fin 2) (monic_X_sub_C a)).isRegular
          refine hreg.right ?_
          calc
            f * scalarPoly (Fin 2) (X - C a) =
                scalarPoly (Fin 2) ((X - C a) ^ 2) * g := hg
            _ = scalarPoly (Fin 2) (X - C a) * (scalarPoly (Fin 2) (X - C a) * g) := by
                  rw [sq, scalarPoly_mul, mul_assoc]
            _ = scalarPoly (Fin 2) (X - C a) * (g * scalarPoly (Fin 2) (X - C a)) := by
                  rw [(commute_scalarPoly (Fin 2) (X - C a) g).eq]
            _ = (scalarPoly (Fin 2) (X - C a) * g) * scalarPoly (Fin 2) (X - C a) := by
                  rw [← mul_assoc]
        have hmem2 : f * scalarPoly (Fin 2) ψ ∈ nullIdeal S := by
          rw [mem_nullIdeal_iff]
          intro B hB
          by_cases hBm : B ∈ minpolyClass F ((X - C a) ^ 2)
          · have hcomm : f * scalarPoly (Fin 2) ψ = scalarPoly (Fin 2) ψ * f :=
              (commute_scalarPoly (Fin 2) ψ f).eq.symm
            rw [hcomm]
            exact (mem_nullIdeal_iff.mp (Ideal.mul_mem_left (nullIdeal {B}) _
              (mem_nullIdeal_iff.mpr fun C hC => by
                rw [Set.mem_singleton_iff.mp hC]
                exact (mem_nullIdeal_iff.mp hf) B ⟨hB, hBm⟩))) B (Set.mem_singleton B)
          · have hrew : f * scalarPoly (Fin 2) ψ =
                g * scalarPoly (Fin 2) ((X - C a) * ψ) := by
              rw [hfg, scalarPoly_mul, mul_assoc,
                ← mul_assoc (scalarPoly (Fin 2) (X - C a)) g,
                (commute_scalarPoly (Fin 2) (X - C a) g).eq, mul_assoc]
            have hψB : (scalarPoly (Fin 2) ((X - C a) * ψ)).eval B = 0 := by
              rw [eval_scalarPoly]
              have hd : minpoly F B ∣ (X - C a) * ψ :=
                (hqB_dvd B).trans (mul_dvd_mul_left _
                  (Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset _).mpr ⟨hB, hBm⟩)))
              obtain ⟨r, hr⟩ := hd
              rw [hr, map_mul, minpoly.aeval, zero_mul]
            rw [hrew]
            exact (mem_nullIdeal_iff.mp (Ideal.mul_mem_left (nullIdeal {B}) _
              (mem_nullIdeal_iff.mpr fun C hC => by
                rw [Set.mem_singleton_iff.mp hC]
                exact hψB))) B (Set.mem_singleton B)
        have hdvd2 : scalarPoly (Fin 2) ((X - C a) ^ 2) ∣ f * scalarPoly (Fin 2) ψ := by
          rw [← hm_eq]
          exact (isCore_iff_forall_minpoly_dvd S).mp hS A₀ hA₀S _ hmem2
        obtain ⟨q, hq⟩ := dvd_of_dvd_mul_scalarPoly_of_isCoprime hcop_sq hdvd2
        have hq0 : q ≠ 0 := fun h => by simp [hq, h] at hf1
        have hdeg_f := (scalarPoly_monic (Fin 2) hmon).natDegree_mul' hq0
        rw [← hq, hf1, scalarPoly_natDegree, hdeg2] at hdeg_f
        omega
      · exact absurd hsqd hm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCore_empty

/-- `Proposition \ref{Purely core non-SQD prop}`: if `S` is contained in a union of non-SQD
minimal polynomial classes, then `S` is core iff `S` is purely core. -/
theorem isCore_iff_isPurelyCore_of_subset_iUnion_nonSQD
    {M : Set F[X]} (hM : ∀ m ∈ M, ¬ IsSQD m)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ ⋃ m ∈ M, minpolyClass F m) :
    IsCore S ↔ IsPurelyCore S := by
  refine ⟨fun hcore => (isPurelyCore_def S).mpr fun m => ?_, isCore_of_isPurelyCore⟩
  by_cases hne : (S ∩ minpolyClass F m).Nonempty
  · obtain ⟨A, hAS, hAm⟩ := hne
    have hAU := hS hAS
    simp only [Set.mem_iUnion, mem_minpolyClass_iff] at hAU hAm
    obtain ⟨m', hm'M, hm'⟩ := hAU
    have hm_eq : m = m' := hAm.symm.trans hm'
    exact isCore_inter_minpolyClass_of_isCore_of_not_isSQD hcore (hm_eq ▸ hM m' hm'M)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCore_empty

end PurelyCoreNonSQD

end Papers.arxiv_2405_04106
