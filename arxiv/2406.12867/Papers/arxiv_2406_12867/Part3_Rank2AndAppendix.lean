module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengtang Tan, Shouchuan Zhang,
   "Classification of quasi-affine Generalized Dynkin Diagrams with Rank $3$ and Rank $2$",
   arXiv:2406.12867 (v1), https://arxiv.org/abs/2406.12867. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Papers.arxiv_2406_12867.Part3_Rank2SimpleChainArith
public import Papers.arxiv_2406_12867.Part3_Appendix

import Mathlib.Tactic.Group

/-!
# Section 3 & Section 4: Rank-2 Quasi-Affine GDDs and Appendix (`arXiv:2406.12867`)

Completes the formalization of Section 3 (`Quasi-affine Nichols (Lie braided) Algebras with
Rank $2$`, `main.tex` L166841–167786) and re-exports Section 4 (`Appendix: Omitting one vertex in
GDDs with rank 3`, `main.tex` L167787–167858, proved in `Part3_Appendix.lean`) of Tan and Zhang
(`arXiv:2406.12867v1`):

1. **Sporadic order set `Ω` (`SporadicOrderOmega`, `main.tex` L166879–166881)**: exact realization
   as the set of order triples of the 30 sporadic Table 1 diagrams over `CyclotomicField 2520 ℚ`.
2. **Proposition 3.1 (`\label{3.1}`, `main.tex` L166885–166889)**: unconditional literal disproof at
   `vertexLabel = 1` (`prop_3_1_literal_disproof`), sharp repaired GDD equivalence under
   `D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1`
   (`prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD`), non-vacuity witness
   (`prop_3_1_nonvacuity_witness`), and companion Nichols / braided Lie algebra finiteness
   equivalence (`prop_3_1_nichols_and_lie_iff`).
3. **Lemma 3.2 (`\label{3.2}`, `main.tex` L166891–166895)**: unconditional disproof without
   Section 0 standing hypotheses (`lemma_3_2_literal_without_standing_disproof`) and sharp repaired
   equivalence (`lemma_3_2_isQuasiAffineGDD_of_two_simpleChain_failures`).
4. **Theorem 3.3 (`\label{Mainrank2}`, `main.tex` L166898–167776) and Remark (`L167783–167785`)**:
   - Three unconditional disproofs under standard Lean axioms (`0` megatheorems) for the literal
     typographical/omission discrepancies in `(i)(3)`, `(i)` (`Ω` collisions with Classical Types 2
     and 7), and `(iii)` (omitted `q₂₂ = -1` chambers):
     `theorem_3_3_i_3_printed_exponent_disproof`,
     `theorem_3_3_i_classical_collision_disproof`, and
     `theorem_3_3_iii_literal_omission_disproof`.
   - Exactness of the Remark (`remark_3_3_one_simpleChain_failure_iff`) and of restricted `(iii)`
     when `q₂₂ * q̃₁₂ = 1` (`theorem_3_3_iii_when_prod_eq_one_iff`).
   - Complete repaired classification of rank-2 quasi-affine GDDs (`theorem_3_3_mainrank2_repaired`)
     and rank-2 quasi-affine Nichols & braided Lie algebras
     (`mainrank2_nichols_and_braidedLie_classification`).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

attribute [local simp] signedCyclotomicOrder_def

private lemma neg_one_ne_one_unit {K : Type*} [Field K] [CharZero K] :
    (-1 : Kˣ) ≠ 1 := by
  intro h
  have hv : (-1 : K) = 1 := by simpa using congrArg Units.val h
  norm_num at hv

/-! ### 1. Exact realization of the sporadic order set `Ω` (`main.tex` L166879–166881) -/

private lemma exists_primRoot_cyclotomicField (n : ℕ) [NeZero n] :
    ∃ ζ : (CyclotomicField n ℚ)ˣ, IsPrimRoot n ζ := by
  let _ : Algebra ℚ (CyclotomicField n ℚ) := CyclotomicField.algebra n ℚ
  obtain ⟨z, hz⟩ := (CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)
  exact ⟨Units.mk0 z (hz.ne_zero (NeZero.ne n)), isPrimRoot_iff.mpr hz⟩

/-- Every Table 1 GDD not in Classical Types 1–7, Row 6, or Row 11 belongs to the sporadic rows
8–10, 12–17 (`main.tex` L166879–166881), and therefore has `gddOrder2 D ∈ SporadicOrderOmega`. -/
theorem mem_sporadicOrderOmega_of_tableA1_not_classical_row6_row11
    {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (htab : IsRankTwoTableA1GDD D) (hncl : ¬ IsClassicalType1To7GDD D)
    (hn6 : ¬ IsRow6GDD1 D) (hn11 : ¬ IsRow11GDD1 D) :
    IsTableA1SporadicRow D ∧ gddOrder2 D ∈ SporadicOrderOmega := by
  rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff] at htab
  rcases htab with hcl | h6 | h11 | hsp
  · exact absurd (isClassicalType1To7GDD_iff.mpr hcl) hncl
  · exact absurd (isRow6GDD1_iff.mpr h6) hn6
  · exact absurd (isRow11GDD1_iff.mpr h11) hn11
  · exact ⟨hsp, mem_sporadicOrderOmega_of_isTableA1SporadicRow hsp⟩

/-- Exact set equality realizing `SporadicOrderOmega` (`Ω` in `main.tex` L166879–166881) as the set
of order triples `gddOrder2 D` of the sporadic Table 1 diagrams over `CyclotomicField 2520 ℚ`
(proved under standard Lean axioms alone, `0` megatheorems). -/
theorem sporadicOrderOmega_eq_setOf_isTableA1SporadicRow :
    SporadicOrderOmega =
      { t | ∃ D : GDD 2 (CyclotomicField 2520 ℚ),
          IsTableA1SporadicRow D ∧ gddOrder2 D = t } := by
  ext t
  constructor
  · intro ht
    obtain ⟨ζ, hζ⟩ := exists_primRoot_cyclotomicField 2520
    have hp2520 := isPrimRoot_iff.mp hζ
    have sub_prim : ∀ m k : ℕ, 2520 / Nat.gcd 2520 k = m →
        IsPrimitiveRoot (((ζ ^ k : (CyclotomicField 2520 ℚ)ˣ) : CyclotomicField 2520 ℚ)) m :=
      fun m k hdiv ↦ by
        rw [Units.val_pow_eq_pow_val, ← hdiv]
        exact isPrimitiveRoot_pow_div_gcd (by decide : 1 ≤ 2520) hp2520 k
    set q12 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 210
    set q9 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 280
    set q8 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 315
    set q24 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 105
    set q5 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 504
    set q20 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 126
    set q15 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 168
    set q7 : (CyclotomicField 2520 ℚ)ˣ := ζ ^ 360
    have hp12 := sub_prim 12 210 (by decide)
    have hp9 := sub_prim 9 280 (by decide)
    have hp8 := sub_prim 8 315 (by decide)
    have hp24 := sub_prim 24 105 (by decide)
    have hp5 := sub_prim 5 504 (by decide)
    have hp20 := sub_prim 20 126 (by decide)
    have hp15 := sub_prim 15 168 (by decide)
    have hp7 := sub_prim 7 360 (by decide)
    have mk_wit : ∀ {d₀ e d₁ : (CyclotomicField 2520 ℚ)ˣ} {a b c : ℕ},
        (∀ D : GDD 2 (CyclotomicField 2520 ℚ), D.IsIso (mkFin2 d₀ e d₁) →
          IsTableA1SporadicRow D) →
        mulOrderENat d₀ = (a : ℕ∞) → mulOrderENat e = (b : ℕ∞) →
        mulOrderENat d₁ = (c : ℕ∞) →
        (t = ((a : ℕ∞), (b : ℕ∞), (c : ℕ∞)) ∨ t = ((c : ℕ∞), (b : ℕ∞), (a : ℕ∞))) →
        ∃ D : GDD 2 (CyclotomicField 2520 ℚ), IsTableA1SporadicRow D ∧ gddOrder2 D = t := by
      intro d₀ e d₁ a b c hsp ha hb hc hsym
      rcases hsym with rfl | rfl
      · refine ⟨mkFin2 d₀ e d₁, hsp _ (IsIso.refl _), ?_⟩
        rw [gddOrder2_eq, gddOrderTriple_mkFin2, ha, hb, hc]
      · refine ⟨mkFin2 d₁ e d₀, hsp _ (by
          rw [isIso_mkFin2_iff]; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ?_⟩
        rw [gddOrder2_eq, gddOrderTriple_mkFin2, hc, hb, ha]
    have op := @mulOrderENat_pow_of_isPrimitiveRoot (CyclotomicField 2520 ℚ) _
    have oip := @mulOrderENat_inv_pow_of_isPrimitiveRoot (CyclotomicField 2520 ℚ) _
    have onp := @mulOrderENat_neg_pow_of_isPrimitiveRoot (CyclotomicField 2520 ℚ) _ _
    have onip := @mulOrderENat_neg_inv_pow_of_isPrimitiveRoot (CyclotomicField 2520 ℚ) _ _
    have hm1 : mulOrderENat (-1 : (CyclotomicField 2520 ℚ)ˣ) = 2 :=
      mulOrderENat_units_eq_two_iff.mpr (by simp)
    rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff] at ht
    dsimp only at ht
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inl (isTableA1Row8_def D ▸ ⟨q12, hp12, Or.inl hi⟩)))
        (by simpa using onip (by decide) hp12 2) (by simpa using onp (by decide) hp12 3)
        (by simpa using onp (by decide) hp12 2) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inl (isTableA1Row8_def D ▸ ⟨q12, hp12, Or.inr (Or.inl hi)⟩)))
        (by simpa using onip (by decide) hp12 2) (by simpa using oip (by decide) hp12 1) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inl (isTableA1Row8_def D ▸ ⟨q12, hp12, Or.inr (Or.inr (Or.inr (Or.inl hi)))⟩)))
        (by simpa using onp (by decide) hp12 3) (by simpa using op (by decide) hp12 1) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inr (Or.inl (isTableA1Row9_def D ▸ ⟨q12, hp12, Or.inl hi⟩))))
        (by simpa using onp (by decide) hp12 2) (by simpa using op (by decide) hp12 1)
        (by simpa using onp (by decide) hp12 2) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inr (Or.inl (isTableA1Row9_def D ▸ ⟨q12, hp12, Or.inr (Or.inl hi)⟩))))
        (by simpa using onp (by decide) hp12 2) (by simpa using op (by decide) hp12 3) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inr (Or.inl (isTableA1Row9_def D ▸ ⟨q12, hp12, Or.inr (Or.inr hi)⟩))))
        (by simpa using onip (by decide) hp12 1) (by simpa using onp (by decide) hp12 3) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inr (Or.inr (Or.inl (isTableA1Row10_def D ▸ ⟨q9, hp9, Or.inl hi⟩)))))
        (by simpa using onp (by decide) hp9 1) (by simpa using oip (by decide) hp9 2)
        (by simpa using op (by decide) hp9 3) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inr (Or.inr (Or.inl (isTableA1Row10_def D ▸ ⟨q9, hp9, Or.inr (Or.inl hi)⟩)))))
        (by simpa using op (by decide) hp9 3) (by simpa using oip (by decide) hp9 1) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr
        (Or.inr (Or.inr (Or.inl (isTableA1Row10_def D ▸ ⟨q9, hp9, Or.inr (Or.inr hi)⟩)))))
        (by simpa using onp (by decide) hp9 2) (by simpa using op (by decide) hp9 1) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row12_def D ▸ ⟨q8, hp8, Or.inl hi⟩))))))
        (by simpa using op (by decide) hp8 2) (by simpa using op (by decide) hp8 1)
        (by simpa using oip (by decide) hp8 1) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row12_def D ▸ ⟨q8, hp8, Or.inr (Or.inl hi)⟩))))))
        (by simpa using op (by decide) hp8 2) (by simpa using onip (by decide) hp8 1) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row12_def D ▸ ⟨q8, hp8, Or.inr (Or.inr hi)⟩))))))
        (by simpa using op (by decide) hp8 1) (by simpa using onp (by decide) hp8 1) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row13_def D ▸ ⟨q24, hp24, Or.inl hi⟩)))))))
        (by simpa using op (by decide) hp24 6) (by simpa using onip (by decide) hp24 1)
        (by simpa using onip (by decide) hp24 4) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row13_def D ▸ ⟨q24, hp24, Or.inr (Or.inl hi)⟩)))))))
        (by simpa using op (by decide) hp24 6) (by simpa using op (by decide) hp24 1)
        (by simpa using oip (by decide) hp24 1) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row13_def D ▸ ⟨q24, hp24, Or.inr (Or.inr (Or.inl hi))⟩)))))))
        (by simpa using onip (by decide) hp24 4) (by simpa using op (by decide) hp24 5) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (isTableA1Row13_def D ▸ ⟨q24, hp24, Or.inr (Or.inr (Or.inr hi))⟩)))))))
        (by simpa using op (by decide) hp24 1) (by simpa using oip (by decide) hp24 5) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (isTableA1Row14_def D ▸ ⟨q5, hp5, Or.inl hi⟩))))))))
        (by simpa using op (by decide) hp5 1) (by simpa using op (by decide) hp5 2) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (isTableA1Row14_def D ▸ ⟨q5, hp5, Or.inr hi⟩))))))))
        (by simpa using onip (by decide) hp5 2) (by simpa using oip (by decide) hp5 2) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl (isTableA1Row15_def D ▸ ⟨q20, hp20, Or.inl hi⟩)))))))))
        (by simpa using op (by decide) hp20 1) (by simpa using oip (by decide) hp20 3) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl
          (isTableA1Row15_def D ▸ ⟨q20, hp20, Or.inr (Or.inr (Or.inl hi))⟩)))))))))
        (by simpa using onip (by decide) hp20 2) (by simpa using op (by decide) hp20 3) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl (isTableA1Row16_def D ▸ ⟨q15, hp15, Or.inl hi⟩))))))))))
        (by simpa using onp (by decide) hp15 1) (by simpa using onip (by decide) hp15 3)
        (by simpa using op (by decide) hp15 5) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl
          (isTableA1Row16_def D ▸ ⟨q15, hp15, Or.inr (Or.inl hi)⟩))))))))))
        (by simpa using op (by decide) hp15 3) (by simpa using onp (by decide) hp15 4)
        (by simpa using onip (by decide) hp15 4) h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl
          (isTableA1Row16_def D ▸ ⟨q15, hp15, Or.inr (Or.inr (Or.inl hi))⟩))))))))))
        (by simpa using op (by decide) hp15 5) (by simpa using onip (by decide) hp15 2) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl
          (isTableA1Row16_def D ▸ ⟨q15, hp15, Or.inr (Or.inr (Or.inr hi))⟩))))))))))
        (by simpa using op (by decide) hp15 3) (by simpa using onp (by decide) hp15 2) hm1 h
    · exact mk_wit (fun D hi ↦ isTableA1SporadicRow_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (isTableA1Row17_def D ▸ ⟨q7, hp7, Or.inl hi⟩))))))))))
        (by simpa using onp (by decide) hp7 1) (by simpa using onip (by decide) hp7 3) hm1 h
  · rintro ⟨D, hsp, rfl⟩
    exact mem_sporadicOrderOmega_of_isTableA1SporadicRow hsp

/-! ### 2. Proposition 3.1 (`\label{3.1}`, `main.tex` L166885–166889) -/

/-- **Unconditional Disproof of Literal Proposition 3.1 without `vertexLabel ≠ 1`**
(`main.tex` L166885–166889, standard Lean axioms, `0` megatheorems): without Section 0's standing
hypothesis `q_{ii} ≠ 1` (`main.tex` L183), the connected rank-2 diagram `[1] —(2)— [2]` over `ℚ`
is not arithmetic yet is not quasi-affine (omitting vertex `1` leaves `[1]`, which is not
arithmetic). -/
theorem prop_3_1_literal_disproof :
    (¬ ∀ D : GDD 2 ℚ, D.IsConnected → (IsQuasiAffineGDD D ↔ ¬ IsArithmeticGDD D)) ∧
      ∃ D : GDD 2 ℚ, D.IsConnected ∧ ¬ IsArithmeticGDD D ∧ ¬ IsQuasiAffineGDD D := by
  let u : ℚˣ := Units.mk0 2 (by decide)
  let D : GDD 2 ℚ := mkGDD2 1 u u
  have hu1 : u ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have hconn : D.IsConnected := (isConnected_mkFin2_iff 1 u u).mpr hu1
  have hnarith : ¬ IsArithmeticGDD D := by
    rw [isArithmeticGDD_iff, isArithmetic_iff_toUpperBraiding]
    exact not_isArithmeticBraiding_of_diag_eq_one (i := 0) (by simp [D])
  have hnqa : ¬ IsQuasiAffineGDD D := by
    rw [isQuasiAffineGDD_iff]
    exact sampleQuasiAffineAndArithmetic_fin2.2.2
  exact ⟨fun hall ↦ hnqa ((hall D hconn).mpr hnarith), D, hconn, hnarith, hnqa⟩

/-- **Proposition 3.1 (`\label{3.1}`, `main.tex` L166885–166889, sharp repaired form)**: for a
connected rank-2 generalized Dynkin diagram `D : GDD 2 K` over any field `K` satisfying the
Section 0 standing hypothesis `D.vertexLabel 0 ≠ 1` and `D.vertexLabel 1 ≠ 1` (`main.tex` L183),
`D` is quasi-affine if and only if `D` is not arithmetic (`0` megatheorems). -/
theorem prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD {K : Type*} [Field K] {D : GDD 2 K}
    (hconn : D.IsConnected) (hv0 : D.vertexLabel 0 ≠ 1) (hv1 : D.vertexLabel 1 ≠ 1) :
    IsQuasiAffineGDD D ↔ ¬ IsArithmeticGDD D := by
  rw [isQuasiAffineGDD_iff, isQuasiAffine_fin2_iff, isArithmeticGDD_iff]
  refine ⟨fun h ↦ h.2.1, fun hna ↦ ⟨hconn, hna, fun i ↦ ?_⟩⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> assumption

/-- Non-vacuity witness for `prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD` (`0` megatheorems):
over `ℚ`, `[2] —(2)— [2]` satisfies all hypotheses and is quasi-affine (not arithmetic), whereas
`[2] —(1/2)— [2]` satisfies all hypotheses and is arithmetic (not quasi-affine). -/
theorem prop_3_1_nonvacuity_witness :
    let u : ℚˣ := Units.mk0 2 (by decide)
    (mkGDD2 u u u).IsConnected ∧ (mkGDD2 u u u).vertexLabel 0 ≠ 1 ∧
      (mkGDD2 u u u).vertexLabel 1 ≠ 1 ∧ IsQuasiAffineGDD (mkGDD2 u u u) ∧
      (drinfeldJimboA2GDD u).IsConnected ∧ (drinfeldJimboA2GDD u).vertexLabel 0 ≠ 1 ∧
      (drinfeldJimboA2GDD u).vertexLabel 1 ≠ 1 ∧ IsArithmeticGDD (drinfeldJimboA2GDD u) ∧
      ¬ IsQuasiAffineGDD (drinfeldJimboA2GDD u) := by
  intro u
  have hu1 : u ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have hs := sampleQuasiAffineAndArithmetic_fin2
  have ha2 := drinfeldJimboA2_arithmetic_and_rankTwo_table hu1
  refine ⟨(isConnected_mkFin2_iff u u u).mpr hu1, by simpa using hu1, by simpa using hu1,
    isQuasiAffineGDD_iff.mpr hs.2.1, ha2.1, by simp [drinfeldJimboA2GDD_def, hu1],
    by simp [drinfeldJimboA2GDD_def, hu1], isArithmeticGDD_iff.mpr hs.1, ?_⟩
  rw [isQuasiAffineGDD_iff, isQuasiAffine_fin2_iff]
  exact fun h ↦ h.2.1 hs.1

/-- Companion Nichols algebra and braided Lie algebra formulation of **Proposition 3.1**
(`main.tex` L166885–166889, L168–173): for a connected diagonal braiding `q` on `Fin 2` in
characteristic zero with finite-order entries and `q 0 0 ≠ 1`, `q 1 1 ≠ 1`, `q` is quasi-affine
iff `NicholsAlgebra (valMatrix q)` is infinite-dimensional, and iff
`nicholsBraidedLieAlgebra (valMatrix q)` is infinite-dimensional. -/
theorem prop_3_1_nichols_and_lie_iff {K : Type*} [Field K] [CharZero K]
    (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (hconn : (gddOfBraiding q).IsConnected)
    (hq0 : q 0 0 ≠ 1) (hq1 : q 1 1 ≠ 1)
    (hord : ∀ i j : Fin 2, IsOfFinOrder (q i j)) :
    (IsQuasiAffineBraiding q ↔ ¬ Module.Finite K (NicholsAlgebra (valMatrix q))) ∧
      (IsQuasiAffineBraiding q ↔ ¬ Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q))) := by
  have hv0 : (gddOfBraiding q).vertexLabel 0 ≠ 1 := by simpa using hq0
  have hv1 : (gddOfBraiding q).vertexLabel 1 ≠ 1 := by simpa using hq1
  have hqa_iff : IsQuasiAffineBraiding q ↔ ¬ IsArithmeticGDD (gddOfBraiding q) := by
    rw [isQuasiAffineBraiding_iff, ← isQuasiAffineGDD_iff]
    exact prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD hconn hv0 hv1
  have hfin_na : Module.Finite K (NicholsAlgebra (valMatrix q)) ↔
      IsArithmeticGDD (gddOfBraiding q) := by
    rw [finite_nicholsAlgebra_iff_isArithmeticBraiding_of_isOfFinOrder q hord,
      isArithmeticGDD_iff, gddOfBraiding_eq, isArithmetic_ofBraiding_iff]
  have hfin_lie : Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ↔
      IsArithmeticGDD (gddOfBraiding q) :=
    nicholsBraidedLie_finite_iff_isArithmeticGDD (by decide) q hconn hord
  rw [hqa_iff, hfin_na, hfin_lie]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ### 3. Lemma 3.2 (`\label{3.2}`, `main.tex` L166891–166895) -/

/-- **Unconditional Disproof of Literal Lemma 3.2 without Section 0 Standing Hypotheses**
(`main.tex` L166891–166895, standard Lean axioms, `0` megatheorems):
1. `[1] —(2)— [2]` over `ℚ` is connected, satisfies `HasTwoSimpleChainFailures`, and is not among
   the five excluded sporadic diagrams, yet is not quasi-affine (`vertexLabel 0 = 1`);
2. `[2]   [2]` (`mkGDD2 2 1 2`) over `ℚ` has both vertex labels `≠ 1`, satisfies
   `HasTwoSimpleChainFailures`, and is not among the five excluded sporadic diagrams, yet is not
   quasi-affine (`¬ IsConnected`). -/
theorem lemma_3_2_literal_without_standing_disproof :
    (∃ D : GDD 2 ℚ, D.IsConnected ∧ HasTwoSimpleChainFailures D ∧
        ¬ IsTwoFailureSporadicGDD D ∧ ¬ IsQuasiAffineGDD D) ∧
      (∃ D : GDD 2 ℚ, D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 ∧
        HasTwoSimpleChainFailures D ∧ ¬ IsTwoFailureSporadicGDD D ∧ ¬ IsQuasiAffineGDD D) := by
  let u : ℚˣ := Units.mk0 2 (by decide)
  have hu1 : u ≠ 1 := by intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have hum1 : u ≠ -1 := by intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have huu1 : u * u ≠ 1 := by intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have h1m1 : (1 : ℚˣ) ≠ -1 := by intro h; have hv := congrArg Units.val h; norm_num at hv
  refine ⟨⟨mkGDD2 1 u u, (isConnected_mkFin2_iff 1 u u).mpr hu1, ?_, ?_,
      fun hqa ↦ sampleQuasiAffineAndArithmetic_fin2.2.2 (isQuasiAffineGDD_iff.mp hqa)⟩,
    ⟨mkGDD2 u 1 u, by simpa using hu1, by simpa using hu1, ?_, ?_, ?_⟩⟩
  · rw [hasTwoSimpleChainFailures_iff, simpleChainFailsAt0_mkGDD2_iff,
      simpleChainFailsAt1_mkGDD2_iff, one_mul]
    exact ⟨⟨hu1, h1m1⟩, ⟨huu1, hum1⟩⟩
  · intro hsp
    have hv := (twoFailureSporadicGDD_valid hsp).2.1
    simp at hv
  · rw [hasTwoSimpleChainFailures_iff, simpleChainFailsAt0_mkGDD2_iff,
      simpleChainFailsAt1_mkGDD2_iff, mul_one]
    exact ⟨⟨hu1, hum1⟩, ⟨hu1, hum1⟩⟩
  · intro hsp
    have hc := (twoFailureSporadicGDD_valid hsp).1
    rw [mkGDD2_eq, isConnected_mkFin2_iff] at hc
    exact hc rfl
  · rw [isQuasiAffineGDD_iff, mkGDD2_eq, isQuasiAffine_mkFin2_iff]
    exact fun h ↦ h.1 rfl

/-- **Lemma 3.2 (`\label{3.2}`, `main.tex` L166891–166895)**: let `D : GDD 2 K` be a connected
rank-2 generalized Dynkin diagram over a characteristic-zero field `K` with `D.vertexLabel 0 ≠ 1`,
`D.vertexLabel 1 ≠ 1`, and `HasTwoSimpleChainFailures D`. Then `D` is quasi-affine if and only if
`D` is not any of the five sporadic diagrams `GDD 1` of Rows 8, 9, 10, 13, 16. -/
theorem lemma_3_2_isQuasiAffineGDD_of_two_simpleChain_failures
    {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (hconn : D.IsConnected) (hv0 : D.vertexLabel 0 ≠ 1) (hv1 : D.vertexLabel 1 ≠ 1)
    (htwo : HasTwoSimpleChainFailures D) :
    IsQuasiAffineGDD D ↔
      ¬ (IsRow8GDD1 D ∨ IsRow9GDD1 D ∨ IsRow10GDD1 D ∨ IsRow13GDD1 D ∨ IsRow16GDD1 D) := by
  rw [isQuasiAffineGDD_rank2_iff, ← isTwoFailureSporadicGDD_iff]
  refine ⟨fun ⟨_, hntab, _, _⟩ h2 ↦ hntab ?_, fun hn2 ↦ ⟨hconn, ?_, hv0, hv1⟩⟩
  · rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    exact Or.inr (Or.inr (Or.inr ((isTableA1SporadicRow_iff_two_or_one D).mpr (Or.inl h2))))
  · rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    rintro (hcl | h6 | h11 | hsp)
    · exact not_hasTwoSimpleChainFailures_of_isClassicalType1To7GDD
        (isClassicalType1To7GDD_iff.mpr hcl) htwo
    · exact not_hasTwoSimpleChainFailures_of_isRow6GDD1 (isRow6GDD1_iff.mpr h6) htwo
    · exact not_hasTwoSimpleChainFailures_of_isRow11GDD1 (isRow11GDD1_iff.mpr h11) htwo
    · rcases (isTableA1SporadicRow_iff_two_or_one D).mp hsp with h2 | h1
      · exact hn2 h2
      · exact not_hasTwoSimpleChainFailures_of_isOneFailureSporadicGDD h1 htwo

/-! ### 4. Unconditional `#8` disproofs for Theorem 3.3 (`\label{Mainrank2}`) -/

/-- Universal cyclotomic order evaluation for Disproof 3.3(a) (`main.tex` L167010` vs. `L166994`
and `L88026`, standard Lean axioms, `0` megatheorems): for any `q ∈ R_{12}`, `-q^2` gives order
`(3, 12, 2) ≠ (4, 12, 2)`, whereas `-q^3` (`IsRow8GDD4`) gives `(4, 12, 2)`. -/
theorem theorem_3_3_i_3_printed_exponent_general {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimRoot 12 q) :
    gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) = (3, 12, 2) ∧
      gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) ≠ (4, 12, 2) ∧
      gddOrder2 (mkGDD2 (-q ^ 3) q (-1)) = (4, 12, 2) := by
  have hp12 := isPrimRoot_iff.mp hq
  have ho_q2 : mulOrderENat (-q ^ 2) = 3 := by
    simpa using mulOrderENat_neg_pow_of_isPrimitiveRoot (by decide : 1 ≤ 12) hp12 2
  have ho_q3 : mulOrderENat (-q ^ 3) = 4 := by
    simpa using mulOrderENat_neg_pow_of_isPrimitiveRoot (by decide : 1 ≤ 12) hp12 3
  have ho_q : mulOrderENat q = 12 := by
    simpa using mulOrderENat_pow_of_isPrimitiveRoot (by decide : 1 ≤ 12) hp12 1
  have ho_m1 : mulOrderENat (-1 : Kˣ) = 2 := mulOrderENat_units_eq_two_iff.mpr (by simp)
  have h1 : gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) = (3, 12, 2) := by
    rw [mkGDD2_eq, gddOrder2_eq, gddOrderTriple_mkFin2, ho_q2, ho_q, ho_m1]
  have h2 : gddOrder2 (mkGDD2 (-q ^ 3) q (-1)) = (4, 12, 2) := by
    rw [mkGDD2_eq, gddOrder2_eq, gddOrderTriple_mkFin2, ho_q3, ho_q, ho_m1]
  refine ⟨h1, ?_, h2⟩
  rw [h1]
  intro heq
  exact absurd (Prod.mk.inj heq).1 (by decide)

/-- **Disproof 3.3(a) (`main.tex` L167010` vs. `L166994` & `L88026`, standard Lean axioms, `0`
megatheorems)**: unconditional instantiation over `CyclotomicField 12 ℚ` refuting the `(4, 12, 2)`
order header for the printed `-q^2` diagram and confirming `(4, 12, 2)` for `-q^3`. -/
theorem theorem_3_3_i_3_printed_exponent_disproof :
    (¬ ∀ q : (CyclotomicField 12 ℚ)ˣ, IsPrimRoot 12 q →
        gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) = (4, 12, 2)) ∧
      ∃ q : (CyclotomicField 12 ℚ)ˣ, IsPrimRoot 12 q ∧
        gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) = (3, 12, 2) ∧
        gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) ≠ (4, 12, 2) ∧
        gddOrder2 (mkGDD2 (-q ^ 3) q (-1)) = (4, 12, 2) := by
  obtain ⟨q, hq⟩ := exists_primRoot_cyclotomicField 12
  have hg := theorem_3_3_i_3_printed_exponent_general hq
  exact ⟨fun hall ↦ hg.2.1 (hall q hq), q, hq, hg⟩

/-- **Disproof 3.3(b) (`main.tex` L166902–167760`, subcase `(17)` `L167458–167485`, standard Lean
axioms, `0` megatheorems)**: literal Theorem 3.3 `(i)` assumes no classical arithmetic GDD has
order triple in `SporadicOrderOmega`. Over `CyclotomicField 5 ℚ`, for `ζ ∈ R_5`, the classical
Type 7 simple chain `D = [ζ] —(ζ⁻¹)— [-1]` is connected, has non-`1` vertex labels, has order
`gddOrder2 D = (5, 5, 2) ∈ SporadicOrderOmega`, and satisfies `¬ IsRow14GDD1 D`, yet `D` is
arithmetic (`IsArithmeticGDD D`) and therefore **not** quasi-affine (`¬ IsQuasiAffineGDD D`). -/
theorem theorem_3_3_i_classical_collision_disproof :
    (¬ ∀ D : GDD 2 (CyclotomicField 5 ℚ),
        D.IsConnected → D.vertexLabel 0 ≠ 1 → D.vertexLabel 1 ≠ 1 →
          HasSymOrder D 5 5 2 → ¬ IsRow14GDD1 D → IsQuasiAffineGDD D) ∧
      ∃ D : GDD 2 (CyclotomicField 5 ℚ),
        D.IsConnected ∧ D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 ∧
          gddOrder2 D = (5, 5, 2) ∧ gddOrder2 D ∈ SporadicOrderOmega ∧
          ¬ IsRow14GDD1 D ∧ IsClassicalType7GDD D ∧ IsArithmeticGDD D ∧
          ¬ IsQuasiAffineGDD D := by
  obtain ⟨ζ, hζ⟩ := exists_primRoot_cyclotomicField 5
  have hp5 := isPrimRoot_iff.mp hζ
  let D : GDD 2 (CyclotomicField 5 ℚ) := mkGDD2 ζ ζ⁻¹ (-1)
  have ho_z : mulOrderENat ζ = 5 := by
    simpa using mulOrderENat_pow_of_isPrimitiveRoot (by decide : 1 ≤ 5) hp5 1
  have ho_zi : mulOrderENat ζ⁻¹ = 5 := by rw [mulOrderENat_inv, ho_z]
  have ho_m1 : mulOrderENat (-1 : (CyclotomicField 5 ℚ)ˣ) = 2 :=
    mulOrderENat_units_eq_two_iff.mpr (by simp)
  have hord : gddOrder2 D = (5, 5, 2) := by
    dsimp only [D]
    rw [mkGDD2_eq, gddOrder2_eq, gddOrderTriple_mkFin2, ho_z, ho_zi, ho_m1]
  have hsym : HasSymOrder D 5 5 2 := hasSymOrder_iff.mpr (Or.inl hord)
  have hmem : gddOrder2 D ∈ SporadicOrderOmega := by
    rw [hord, mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff]
    dsimp only
    iterate 16 right
    exact Or.inl (Or.inl rfl)
  rcases connected_and_vertexLabel_ne_one_of_mem_sporadicOrderOmega hmem with ⟨hc, hv0, hv1⟩
  have hsc : IsSimpleChainGDD (by decide : 2 ≤ 2) D := by
    rw [isSimpleChainGDD_iff, isSimpleChain_iff]
    refine ⟨(isLabelledChain_fin2_iff_isConnected D).mpr hc, fun k ↦ ?_⟩
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rw [simpleChainVertexCond_fin2_zero_iff]
      exact Or.inl (by simp [D])
    · rw [simpleChainVertexCond_fin2_one_iff]
      exact Or.inr (by simp [D])
  have h7 : IsClassicalType7GDD D :=
    (isClassicalType7GDD_fin2_iff_isSimpleChainGDD D).mpr hsc
  have harith : IsArithmeticGDD D := IsSimpleChainGDD.isArithmeticGDD_fin2 hsc
  have hnqa : ¬ IsQuasiAffineGDD D := by
    rw [prop_3_1_isQuasiAffineGDD_iff_not_isArithmeticGDD hc hv0 hv1]
    exact not_not.mpr harith
  have hnrow14 : ¬ IsRow14GDD1 D := by
    intro h14
    rcases isRow14GDD1_iff.mp h14 with ⟨q, hq5, hiso⟩
    dsimp only [D] at hiso
    rw [mkGDD2_eq, isIso_mkFin2_iff] at hiso
    rcases hiso with ⟨he, ⟨hd0, _⟩ | ⟨_, hd1⟩⟩
    · rw [hd0] at he
      have hcube : q ^ 3 = 1 := by
        calc
          q ^ 3 = q * q ^ 2 := by group
          _ = q * q⁻¹ := by rw [← he]
          _ = 1 := mul_inv_cancel q
      have hdvd : 5 ∣ 3 := (isPrimRoot_iff.mp hq5).dvd_of_pow_eq_one 3
        (by simpa using congrArg Units.val hcube)
      omega
    · have hord_q : mulOrderENat q = 5 := by
        simpa using mulOrderENat_pow_of_isPrimitiveRoot (by decide : 1 ≤ 5)
          (isPrimRoot_iff.mp hq5) 1
      rw [← hd1, ho_m1] at hord_q
      exact absurd hord_q (by decide)
  refine ⟨fun hall ↦ hnqa (hall D hc hv0 hv1 hsym hnrow14),
    D, hc, hv0, hv1, hord, hmem, hnrow14, h7, harith, hnqa⟩

/-- **Disproof 3.3(c) (`main.tex` L167767–167770`, standard Lean axioms, `0` megatheorems)**:
literal Theorem 3.3 `(iii)` requires `q₂₂ * \widetilde{q}_{12} = 1` at the holding vertex,
forgetting the `q₂₂ = -1` factor of the simple-chain condition `(q₂₂ \widetilde{q}_{12} - 1)
(q₂₂ + 1) = 0`. Over `ℚ`, `D = [3] —(1/2)— [-1]` is connected, has non-`1` vertex labels, satisfies
`gddOrder2 D = (⊤, ⊤, 2) ∉ SporadicOrderOmega` and `HasOneSimpleChainFailure D`, and is
unconditionally quasi-affine (`IsQuasiAffineGDD D`), yet neither `q₁₁ * \widetilde{q}_{12} = 1`
nor `q₂₂ * \widetilde{q}_{12} = 1` holds. -/
theorem theorem_3_3_iii_literal_omission_disproof :
    (¬ ∀ D : GDD 2 ℚ, D.IsConnected → D.vertexLabel 0 ≠ 1 → D.vertexLabel 1 ≠ 1 →
        gddOrder2 D ∉ SporadicOrderOmega → HasOneSimpleChainFailure D → IsQuasiAffineGDD D →
        (D.vertexLabel 0 * D.edgeLabel 0 1 = 1 ∨ D.vertexLabel 1 * D.edgeLabel 0 1 = 1)) ∧
      ∃ D : GDD 2 ℚ, D.IsConnected ∧ D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 ∧
        gddOrder2 D ∉ SporadicOrderOmega ∧ HasOneSimpleChainFailure D ∧ IsQuasiAffineGDD D ∧
        D.vertexLabel 0 * D.edgeLabel 0 1 ≠ 1 ∧ D.vertexLabel 1 * D.edgeLabel 0 1 ≠ 1 := by
  let u3 : ℚˣ := Units.mk0 3 (by decide)
  let u2i : ℚˣ := (Units.mk0 2 (by decide))⁻¹
  let D : GDD 2 ℚ := mkGDD2 u3 u2i (-1)
  have hu3_1 : u3 ≠ 1 := by intro h; have hv := congrArg Units.val h; norm_num [u3] at hv
  have hu3_m1 : u3 ≠ -1 := by intro h; have hv := congrArg Units.val h; norm_num [u3] at hv
  have hu2i_1 : u2i ≠ 1 := by intro h; have hv := congrArg Units.val h; norm_num [u2i] at hv
  have hm1_1 : (-1 : ℚˣ) ≠ 1 := neg_one_ne_one_unit
  have hp0 : u3 * u2i ≠ 1 := by intro h; have hv := congrArg Units.val h; norm_num [u3, u2i] at hv
  have hp1 : (-1 : ℚˣ) * u2i ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num [u2i] at hv
  have hconn : D.IsConnected := (isConnected_mkFin2_iff u3 u2i (-1)).mpr hu2i_1
  have hv0 : D.vertexLabel 0 ≠ 1 := by simpa [D] using hu3_1
  have hv1 : D.vertexLabel 1 ≠ 1 := by simp [D]
  have ho_u3 : mulOrderENat u3 = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      exact mulOrderENat_ne_zero u3 (hm.symm.trans (by simp [hm0]))
    have hpow := ((mulOrderENat_units_eq_coe_iff hm1).mp hm.symm).pow_eq_one
    have hv : (3 : ℚ) ^ m = 1 := hpow
    have hgt : (1 : ℚ) < (3 : ℚ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hnot_om : gddOrder2 D ∉ SporadicOrderOmega := by
    rw [gddOrder2_apply]
    have htop : mulOrderENat (D.vertexLabel 0) = ⊤ := by simpa [D] using ho_u3
    rw [htop, mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff]
    dsimp only
    rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h) <;>
      rcases h with h | h <;>
      rcases Prod.mk.inj h with ⟨h0, _⟩ <;>
      exact ENat.natCast_ne_top _ h0.symm
  have hone : HasOneSimpleChainFailure D := by
    rw [hasOneSimpleChainFailure_iff, simpleChainFailsAt0_mkGDD2_iff,
      simpleChainFailsAt1_mkGDD2_iff]
    exact Or.inl ⟨⟨hp0, hu3_m1⟩, fun ⟨_, hm⟩ ↦ hm rfl⟩
  have hqa : IsQuasiAffineGDD D := by
    rw [isQuasiAffineGDD_iff]
    dsimp only [D]
    rw [mkGDD2_eq, isQuasiAffine_mkFin2_iff]
    refine ⟨hu2i_1, ?_, hu3_1, hm1_1⟩
    rw [isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff]
    rintro ⟨hadm, _, _⟩
    rcases (isAdmissibleAt_of_ne_iff (by decide : (0 : Fin 2) ≠ 1)).mp (hadm [] 0 1) with ⟨m, hm⟩
    rw [reflMatrixWord_nil, serreFactor_def, valMatrix_apply, toUpperBraiding_apply_self,
      mutualBraiding_valMatrix, mutualBraiding_toUpperBraiding_of_ne _ (by decide)] at hm
    have hv_u3 : ((u3 : ℚˣ) : ℚ) = 3 := rfl
    have hv_u2i : ((u2i : ℚˣ) : ℚ) = 1 / 2 := by norm_num [u2i]
    simp only [mkFin2_vertexLabel_zero, mkFin2_edgeLabel_zero_one, hv_u3, hv_u2i] at hm
    have hqpos : ∀ t : ℕ, (0 : ℚ) < QAnalogue.qInt (3 : ℚ) (t + 1) := fun t ↦ by
      induction t with
      | zero => rw [QAnalogue.qInt_one_right]; norm_num
      | succ k ih => rw [QAnalogue.qInt_succ]; exact add_pos ih (by positivity)
    have hne2 : (1 : ℚ) - (3 : ℚ) ^ m * (1 / 2) ≠ 0 := by
      rcases m with _ | k
      · norm_num
      · have hge : (3 : ℚ) ≤ (3 : ℚ) ^ (k + 1) := by
          rw [pow_succ']
          have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ k := one_le_pow₀ (by norm_num)
          linarith
        linarith
    exact mul_ne_zero (ne_of_gt (hqpos m)) hne2 hm
  have hn0 : D.vertexLabel 0 * D.edgeLabel 0 1 ≠ 1 := by simpa [D] using hp0
  have hn1 : D.vertexLabel 1 * D.edgeLabel 0 1 ≠ 1 := by simpa [D] using hp1
  exact ⟨fun hall ↦ (hall D hconn hv0 hv1 hnot_om hone hqa).elim hn0 hn1,
    D, hconn, hv0, hv1, hnot_om, hone, hqa, hn0, hn1⟩

/-! ### 5. Classical `Ω`-collisions, Remark, restricted `(iii)`, and repaired Theorem 3.3 -/

/-- Exact determination of the five `SporadicOrderOmega` triples hit by `IsClassicalType7GDD`:
`(8, 8, 2)`, `(24, 24, 2)`, `(5, 5, 2)`, `(20, 20, 2)`, and `(14, 14, 2)` (`main.tex` subcases
`(12)`, `(16)`, `(17)`, `(19)`, `(25)`). -/
theorem hasSymOrder_of_isClassicalType7GDD_of_mem_sporadicOrderOmega
    {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h7 : IsClassicalType7GDD D) (hmem : gddOrder2 D ∈ SporadicOrderOmega) :
    HasSymOrder D 8 8 2 ∨ HasSymOrder D 24 24 2 ∨ HasSymOrder D 5 5 2 ∨
      HasSymOrder D 20 20 2 ∨ HasSymOrder D 14 14 2 := by
  rw [isClassicalType7GDD_fin2_iff_isSimpleChainGDD, isSimpleChainGDD_iff,
    isSimpleChain_fin2_iff_exists_simpleChainGDD] at h7
  rcases h7 with ⟨p, S, _, hiso⟩
  have hmem_sc : gddOrder2 (simpleChainGDD 2 p S) ∈ SporadicOrderOmega :=
    (mem_sporadicOrderOmega_iff_of_isIso hiso).mp hmem
  have hm1 : mulOrderENat (-1 : Kˣ) = 2 := mulOrderENat_units_eq_two_iff.mpr (by simp)
  have he_ord : mulOrderENat ((simpleChainGDD 2 p S).edgeLabel 0 1) = mulOrderENat p := by
    have hsucc : (1 : Fin 2).1 = (0 : Fin 2).1 + 1 := rfl
    rw [simpleChainGDD_edgeLabel_succ p S hsucc]
    by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h1]
  have hv0_ord : mulOrderENat ((simpleChainGDD 2 p S).vertexLabel 0) = mulOrderENat p ∨
      mulOrderENat ((simpleChainGDD 2 p S).vertexLabel 0) = 2 := by
    have hlt : (0 : Fin 2).1 + 1 < 2 := by decide
    rw [simpleChainGDD_vertexLabel_of_lt p S hlt]
    split_ifs
    · exact Or.inl (by simp)
    · dsimp only; split_ifs
      · exact Or.inl (by simp)
      · exact Or.inr hm1
    · dsimp only; split_ifs
      · exact Or.inl (by simp)
      · exact Or.inr hm1
    · exact Or.inl (by simp)
  have hv1_ord : mulOrderENat ((simpleChainGDD 2 p S).vertexLabel 1) = mulOrderENat p ∨
      mulOrderENat ((simpleChainGDD 2 p S).vertexLabel 1) = 2 := by
    have hnlt : ¬ (1 : Fin 2).1 + 1 < 2 := by decide
    rw [simpleChainGDD_vertexLabel_of_not_lt p S hnlt]
    split_ifs
    · exact Or.inr hm1
    · exact Or.inl rfl
  have hform : gddOrder2 (simpleChainGDD 2 p S) =
        (mulOrderENat p, mulOrderENat p, mulOrderENat p) ∨
      gddOrder2 (simpleChainGDD 2 p S) = (2, mulOrderENat p, 2) ∨
      gddOrder2 (simpleChainGDD 2 p S) = (mulOrderENat p, mulOrderENat p, 2) ∨
      gddOrder2 (simpleChainGDD 2 p S) = (2, mulOrderENat p, mulOrderENat p) := by
    rw [gddOrder2_apply, he_ord]
    rcases hv0_ord with h0 | h0 <;> rcases hv1_ord with h1 | h1 <;> rw [h0, h1]
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
  have hsym_lift : ∀ a : ℕ,
      (gddOrder2 (simpleChainGDD 2 p S) = ((a : ℕ∞), (a : ℕ∞), 2) ∨
        gddOrder2 (simpleChainGDD 2 p S) = (2, (a : ℕ∞), (a : ℕ∞))) →
      HasSymOrder D a a 2 := by
    rintro a (h | h)
    · exact hasSymOrder_iff.mpr (gddOrder2_eq_or_swap_of_isIso hiso h)
    · rcases gddOrder2_eq_or_swap_of_isIso hiso h with h' | h'
      · exact hasSymOrder_iff.mpr (Or.inr h')
      · exact hasSymOrder_iff.mpr (Or.inl h')
  rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff] at hmem_sc
  dsimp only at hmem_sc
  rcases hform with hmmm | h2m2 | hmm2 | h2mm
  · rw [hmmm] at hmem_sc
    rcases hmem_sc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h <;>
      rcases h with h | h <;>
      rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
      rcases Prod.mk.inj h12 with ⟨he, h1⟩ <;>
      first | (rw [h0] at he; exact absurd he (by decide))
            | (rw [h0] at h1; exact absurd h1 (by decide))
  · rw [h2m2] at hmem_sc
    rcases hmem_sc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h <;>
      rcases h with h | h <;>
      rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
      rcases Prod.mk.inj h12 with ⟨_, h1⟩ <;>
      first | exact absurd h0 (by decide) | exact absurd h1 (by decide)
  · have hcases : mulOrderENat p = 8 ∨ mulOrderENat p = 24 ∨ mulOrderENat p = 5 ∨
        mulOrderENat p = 20 ∨ mulOrderENat p = 14 := by
      rw [hmm2] at hmem_sc
      rcases hmem_sc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h <;>
        rcases h with h | h <;>
        rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
        rcases Prod.mk.inj h12 with ⟨he, h1⟩
      all_goals
        try exact absurd h1 (by decide)
        try (rw [h0] at he; exact absurd he (by decide))
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h0)))
    rcases hcases with hp | hp | hp | hp | hp
    · exact Or.inl (hsym_lift 8 (Or.inl (by rw [hmm2, hp]; rfl)))
    · exact Or.inr (Or.inl (hsym_lift 24 (Or.inl (by rw [hmm2, hp]; rfl))))
    · exact Or.inr (Or.inr (Or.inl (hsym_lift 5 (Or.inl (by rw [hmm2, hp]; rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hsym_lift 20 (Or.inl (by rw [hmm2, hp]; rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hsym_lift 14 (Or.inl (by rw [hmm2, hp]; rfl))))))
  · have hcases : mulOrderENat p = 8 ∨ mulOrderENat p = 24 ∨ mulOrderENat p = 5 ∨
        mulOrderENat p = 20 ∨ mulOrderENat p = 14 := by
      rw [h2mm] at hmem_sc
      rcases hmem_sc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h <;>
        rcases h with h | h <;>
        rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
        rcases Prod.mk.inj h12 with ⟨he, h1⟩
      all_goals
        try exact absurd h0 (by decide)
        try (rw [he] at h1; exact absurd h1 (by decide))
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr he)))
    rcases hcases with hp | hp | hp | hp | hp
    · exact Or.inl (hsym_lift 8 (Or.inr (by rw [h2mm, hp]; rfl)))
    · exact Or.inr (Or.inl (hsym_lift 24 (Or.inr (by rw [h2mm, hp]; rfl))))
    · exact Or.inr (Or.inr (Or.inl (hsym_lift 5 (Or.inr (by rw [h2mm, hp]; rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hsym_lift 20 (Or.inr (by rw [h2mm, hp]; rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hsym_lift 14 (Or.inr (by rw [h2mm, hp]; rfl))))))

/-- Exact determination of the three `SporadicOrderOmega` triples hit by `IsClassicalType2GDD`:
`(18, 9, 2)`, `(5, 5, 2)`, and `(10, 5, 2)` (`main.tex` subcases `(9)`, `(17)`, `(18)`). -/
theorem hasSymOrder_of_isClassicalType2GDD_of_mem_sporadicOrderOmega
    {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h2 : IsClassicalType2GDD D) (hmem : gddOrder2 D ∈ SporadicOrderOmega) :
    HasSymOrder D 18 9 2 ∨ HasSymOrder D 5 5 2 ∨ HasSymOrder D 10 5 2 := by
  rcases (isClassicalType2GDD_fin2_iff D).mp h2 with ⟨q, _, hiso | hiso⟩
  · exfalso
    have hmem' : gddOrder2 (mkFin2 (q ^ 2) (q⁻¹ ^ 2) q) ∈ SporadicOrderOmega :=
      (mem_sporadicOrderOmega_iff_of_isIso hiso).mp hmem
    rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff,
      gddOrder2_eq, gddOrderTriple_mkFin2, inv_pow, mulOrderENat_inv] at hmem'
    dsimp only at hmem'
    have hlt : ∃ m₀ m₂ : ℕ, 1 ≤ m₀ ∧ m₀ < m₂ ∧
        mulOrderENat q = (m₀ : ℕ∞) ∧ mulOrderENat (q ^ 2) = (m₂ : ℕ∞) := by
      rcases hmem' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h <;>
        rcases h with h | h <;>
        rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
        rcases Prod.mk.inj h12 with ⟨he, h1⟩
      all_goals
        try (rw [h0] at he; exact absurd he (by decide))
      · exact ⟨4, 8, by decide, by decide, h1, h0⟩
      · exact ⟨2, 8, by decide, by decide, h1, h0⟩
      · exact ⟨4, 24, by decide, by decide, h1, h0⟩
      · exact ⟨2, 24, by decide, by decide, h1, h0⟩
      · exact ⟨2, 5, by decide, by decide, h1, h0⟩
      · exact ⟨2, 20, by decide, by decide, h1, h0⟩
      · exact ⟨5, 30, by decide, by decide, h1, h0⟩
      · exact ⟨2, 14, by decide, by decide, h1, h0⟩
    rcases hlt with ⟨m₀, m₂, hm₀_pos, hlt_m, hq_ord, hq2_ord⟩
    have hprim := (mulOrderENat_units_eq_coe_iff hm₀_pos).mp hq_ord
    have hq2_calc := mulOrderENat_pow_of_isPrimitiveRoot hm₀_pos hprim 2
    rw [hq2_ord, Nat.cast_inj] at hq2_calc
    have hle : m₀ / m₀.gcd 2 ≤ m₀ := Nat.div_le_self m₀ _
    omega
  · have hmem' : gddOrder2 (mkFin2 (-1) (q⁻¹ ^ 2) q) ∈ SporadicOrderOmega :=
      (mem_sporadicOrderOmega_iff_of_isIso hiso).mp hmem
    have hm1 : mulOrderENat (-1 : Kˣ) = 2 := mulOrderENat_units_eq_two_iff.mpr (by simp)
    have hord_mk : gddOrder2 (mkFin2 (-1) (q⁻¹ ^ 2) q) =
        (2, mulOrderENat (q ^ 2), mulOrderENat q) := by
      rw [gddOrder2_eq, gddOrderTriple_mkFin2, hm1, inv_pow, mulOrderENat_inv]
    have hex : ∃ a b : ℕ, 1 ≤ a ∧
        mulOrderENat q = (a : ℕ∞) ∧ mulOrderENat (q ^ 2) = (b : ℕ∞) ∧
        ((a = 3 ∧ b = 12) ∨ (a = 4 ∧ b = 12) ∨ (a = 3 ∧ b = 4) ∨ (a = 12 ∧ b = 4) ∨
          (a = 3 ∧ b = 9) ∨ (a = 18 ∧ b = 9) ∨ (a = 4 ∧ b = 8) ∨ (a = 8 ∧ b = 8) ∨
          (a = 3 ∧ b = 24) ∨ (a = 24 ∧ b = 24) ∨ (a = 5 ∧ b = 5) ∨ (a = 10 ∧ b = 5) ∨
          (a = 20 ∧ b = 20) ∨ (a = 5 ∧ b = 20) ∨ (a = 3 ∧ b = 30) ∨ (a = 5 ∧ b = 30) ∨
          (a = 14 ∧ b = 14)) := by
      rw [hord_mk, mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff] at hmem'
      dsimp only at hmem'
      rcases hmem' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h <;>
        rcases h with h | h <;>
        rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
        rcases Prod.mk.inj h12 with ⟨he, h1⟩
      all_goals
        try exact absurd h0 (by decide)
      · exact ⟨3, 12, by decide, h1, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨4, 12, by decide, h1, he, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨3, 4, by decide, h1, he, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨12, 4, by decide, h1, he, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · exact ⟨3, 9, by decide, h1, he, by (iterate 4 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨18, 9, by decide, h1, he, by (iterate 5 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨4, 8, by decide, h1, he, by (iterate 6 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨8, 8, by decide, h1, he, by (iterate 7 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨3, 24, by decide, h1, he, by (iterate 8 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨24, 24, by decide, h1, he, by (iterate 9 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨5, 5, by decide, h1, he, by (iterate 10 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨10, 5, by decide, h1, he, by (iterate 11 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨20, 20, by decide, h1, he, by (iterate 12 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨5, 20, by decide, h1, he, by (iterate 13 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨3, 30, by decide, h1, he, by (iterate 14 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨5, 30, by decide, h1, he, by (iterate 15 right); exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨14, 14, by decide, h1, he, by (iterate 16 right); exact ⟨rfl, rfl⟩⟩
    rcases hex with ⟨a, b, ha_pos, hqa, hq2b, hab⟩
    have hprim := (mulOrderENat_units_eq_coe_iff ha_pos).mp hqa
    have hcalc := mulOrderENat_pow_of_isPrimitiveRoot ha_pos hprim 2
    rw [hq2b, Nat.cast_inj] at hcalc
    have hsym_lift : HasSymOrder D a b 2 := by
      have hmk : gddOrder2 (mkFin2 (-1) (q⁻¹ ^ 2) q) = (2, (b : ℕ∞), (a : ℕ∞)) := by
        rw [hord_mk, hq2b, hqa]
      rcases gddOrder2_eq_or_swap_of_isIso hiso hmk with hd | hd
      · exact hasSymOrder_iff.mpr (Or.inr hd)
      · exact hasSymOrder_iff.mpr (Or.inl hd)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      try exact absurd hcalc (by decide)
    · exact Or.inl hsym_lift
    · exact Or.inr (Or.inl hsym_lift)
    · exact Or.inr (Or.inr hsym_lift)

/-- **Remark (`main.tex` L167783–167785)**: for a connected rank-2 GDD `D : GDD 2 K` in
characteristic zero with `D.vertexLabel 0 ≠ 1`, `D.vertexLabel 1 ≠ 1`,
`gddOrder2 D ∉ SporadicOrderOmega`, and `HasOneSimpleChainFailure D`, `D` is quasi-affine if and
only if `D` is not any of Type 2, Type 4, GDD 1 of Row 6, or GDD 1 of Row 11. -/
theorem remark_3_3_one_simpleChain_failure_iff {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (hconn : D.IsConnected) (hv0 : D.vertexLabel 0 ≠ 1) (hv1 : D.vertexLabel 1 ≠ 1)
    (hnot_om : gddOrder2 D ∉ SporadicOrderOmega) (hone : HasOneSimpleChainFailure D) :
    IsQuasiAffineGDD D ↔
      ¬ (IsClassicalType2GDD D ∨ IsClassicalType4GDD D ∨ IsRow6GDD1 D ∨ IsRow11GDD1 D) := by
  rw [isQuasiAffineGDD_rank2_iff]
  refine ⟨fun ⟨_, hntab, _, _⟩ hex ↦ hntab ?_, fun hnex ↦ ⟨hconn, ?_, hv0, hv1⟩⟩
  · rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    rcases hex with h2 | h4 | h6 | h11
    · exact Or.inl (isClassicalType1To7GDD_iff.mp
        ((isClassicalType1To7GDD_fin2_iff D).mpr (Or.inl h2)))
    · exact Or.inl (isClassicalType1To7GDD_iff.mp
        ((isClassicalType1To7GDD_fin2_iff D).mpr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inl (isRow6GDD1_iff.mp h6))
    · exact Or.inr (Or.inr (Or.inl (isRow11GDD1_iff.mp h11)))
  · rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    rintro (hcl | h6 | h11 | hsp)
    · rcases (isClassicalType1To7GDD_fin2_iff D).mp (isClassicalType1To7GDD_iff.mpr hcl) with
          h2 | h4 | h7
      · exact hnex (Or.inl h2)
      · exact hnex (Or.inr (Or.inl h4))
      · have hsc := (isClassicalType7GDD_fin2_iff_isSimpleChainGDD D).mp h7
        exact (simpleChain_failure_trichotomy hconn).2.1 ⟨hsc, hone⟩
    · exact hnex (Or.inr (Or.inr (Or.inl (isRow6GDD1_iff.mpr h6))))
    · exact hnex (Or.inr (Or.inr (Or.inr (isRow11GDD1_iff.mpr h11))))
    · exact hnot_om (mem_sporadicOrderOmega_of_isTableA1SporadicRow hsp)

/-- Explicit parameter exceptions `Cases 1–4` printed in Theorem 3.3 `(iii)`
(`main.tex` L167767–167770) when `q₂₂ * \widetilde{q}_{12} = 1` and `SimpleChainFailsAt0` holds. -/
def IsPrintedMainRank2CaseThreeException {K : Type*} [CommRing K]
    (q₁₁ q₁₂ q₂₂ : Kˣ) : Prop :=
  (q₁₁⁻¹ ^ 2 = q₁₂ ∧ (q₁₁ : K) ^ 2 ≠ 1) ∨
    (q₁₁ = -q₁₂ ∧ IsPrimRoot 3 q₁₁) ∨
    (q₁₁⁻¹ ^ 3 = q₁₂ ∧ 3 < elemOrder q₁₁) ∨
    (IsPrimRoot 3 q₁₁ ∧ (IsPrimRoot 2 q₂₂ ∨ 3 < elemOrder q₂₂))

@[simp]
theorem isPrintedMainRank2CaseThreeException_iff {K : Type*} [CommRing K]
    {q₁₁ q₁₂ q₂₂ : Kˣ} :
    IsPrintedMainRank2CaseThreeException q₁₁ q₁₂ q₂₂ ↔
      (q₁₁⁻¹ ^ 2 = q₁₂ ∧ (q₁₁ : K) ^ 2 ≠ 1) ∨
        (q₁₁ = -q₁₂ ∧ IsPrimRoot 3 q₁₁) ∨
        (q₁₁⁻¹ ^ 3 = q₁₂ ∧ 3 < elemOrder q₁₁) ∨
        (IsPrimRoot 3 q₁₁ ∧ (IsPrimRoot 2 q₂₂ ∨ 3 < elemOrder q₂₂)) := by
  rfl

/-- Within the restricted sub-regime `q₂₂ * \widetilde{q}_{12} = 1` (`SimpleChainFailsAt0`),
Cases 1–4 of `main.tex` L167767–167770 are exact for `mkGDD2 q₁₁ q₁₂ q₂₂`. -/
theorem theorem_3_3_iii_when_prod_eq_one_iff {K : Type*} [Field K] [CharZero K]
    {q₁₁ q₁₂ q₂₂ : Kˣ}
    (hq₁₁ : q₁₁ ≠ 1) (hq₁₂ : q₁₂ ≠ 1) (hq₂₂ : q₂₂ ≠ 1)
    (hnot_om : gddOrder2 (mkGDD2 q₁₁ q₁₂ q₂₂) ∉ SporadicOrderOmega)
    (hf0 : SimpleChainFailsAt0 (mkGDD2 q₁₁ q₁₂ q₂₂))
    (hprod : q₂₂ * q₁₂ = 1) :
    IsQuasiAffineGDD (mkGDD2 q₁₁ q₁₂ q₂₂) ↔
      ¬ IsPrintedMainRank2CaseThreeException q₁₁ q₁₂ q₂₂ := by
  have hconn : (mkGDD2 q₁₁ q₁₂ q₂₂).IsConnected :=
    (isConnected_mkFin2_iff q₁₁ q₁₂ q₂₂).mpr hq₁₂
  have hone : HasOneSimpleChainFailure (mkGDD2 q₁₁ q₁₂ q₂₂) := by
    rw [hasOneSimpleChainFailure_iff]
    exact Or.inl ⟨hf0, fun hf1 ↦ (simpleChainFailsAt1_mkGDD2_iff q₁₁ q₁₂ q₂₂).mp hf1 |>.1 hprod⟩
  rcases (simpleChainFailsAt0_mkGDD2_iff q₁₁ q₁₂ q₂₂).mp hf0 with ⟨hp0_ne1, hq₁₁_nem1⟩
  have hq₁₂_eq : q₁₂ = q₂₂⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hneq_12 : q₁₁ ≠ q₂₂ := fun h ↦ hp0_ne1 (by rw [h, hq₁₂_eq, mul_inv_cancel])
  rw [remark_3_3_one_simpleChain_failure_iff hconn (by simpa using hq₁₁) (by simpa using hq₂₂)
      hnot_om hone, isPrintedMainRank2CaseThreeException_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro (h2 | h4 | h6 | h11)
    · rcases (isClassicalType2GDD_fin2_iff _).mp h2 with ⟨q, hq2, hiso | hiso⟩
      · rcases isIso_mkFin2_iff.mp hiso with ⟨he, ⟨hd0, _⟩ | ⟨hd0, _⟩⟩
        · exfalso
          have hq₂₂_eq : q₂₂ = q ^ 2 := inv_inj.mp (by rw [← hq₁₂_eq, he, inv_pow])
          exact hneq_12 (hd0.trans hq₂₂_eq.symm)
        · exact Or.inl ⟨by rw [hd0, he], by rwa [hd0]⟩
      · rcases isIso_mkFin2_iff.mp hiso with ⟨he, ⟨hd0, _⟩ | ⟨hd0, _⟩⟩
        · exact absurd hd0 hq₁₁_nem1
        · exact Or.inl ⟨by rw [hd0, he], by rwa [hd0]⟩
    · rcases (isClassicalType4GDD_fin2_iff _).mp h4 with ⟨q, hq3, hiso | hiso⟩
      · rcases isIso_mkFin2_iff.mp hiso with ⟨he, ⟨hd0, _⟩ | ⟨hd0, _⟩⟩
        · exfalso
          have hq₂₂_eq : q₂₂ = -q⁻¹ := inv_inj.mp (by rw [← hq₁₂_eq, he]; exact Units.ext (by simp))
          exact hneq_12 (hd0.trans hq₂₂_eq.symm)
        · exact Or.inr (Or.inl ⟨by rw [hd0, he, neg_neg], by rwa [hd0]⟩)
      · rcases isIso_mkFin2_iff.mp hiso with ⟨he, ⟨hd0, _⟩ | ⟨_, hd1⟩⟩
        · exact absurd hd0 hq₁₁_nem1
        · exfalso
          have hq1 : q = 1 := by
            have hinv : (-1 : Kˣ)⁻¹ = -1 := Units.ext (by norm_num)
            have hneg : -q = -1 := by rw [← he, hq₁₂_eq, hd1, hinv]
            exact neg_inj.mp hneg
          exact (isPrimRoot_iff.mp hq3).ne_one (by decide) (by simpa using congrArg Units.val hq1)
    · rw [isRow6GDD1_iff, isTableA1Row6_def] at h6
      rcases h6 with ⟨ξ, _, hξ, _, hq_c, hiso⟩
      rcases isIso_mkFin2_iff.mp hiso with ⟨he, ⟨hd0, hd1⟩ | ⟨_, hd1⟩⟩
      · refine Or.inr (Or.inr (Or.inr ⟨isPrimRoot_iff.mpr (hd0 ▸ hξ), ?_⟩))
        by_cases hsq : (q₂₂ : K) ^ 2 = 1
        · left
          rw [isPrimRoot_iff, IsPrimitiveRoot.iff_def]
          refine ⟨hsq, fun l hl ↦ ?_⟩
          by_contra hnd
          have hodd : l % 2 = 1 := by omega
          have hmod : (q₂₂ : K) ^ l = (q₂₂ : K) ^ (l % 2) := by
            conv_lhs => rw [← Nat.div_add_mod l 2]
            rw [pow_add, pow_mul, hsq, one_pow, one_mul]
          rw [hmod, hodd, pow_one] at hl
          exact hq₂₂ (Units.ext hl)
        · exact Or.inr (three_lt_elemOrder_iff.mpr ⟨hsq, hd1 ▸ hq_c⟩)
      · exfalso
        have hq_eq : _ = ξ := inv_inj.mp (by rw [← he, hq₁₂_eq, hd1])
        exact hq_c (by rw [hq_eq]; exact hξ.pow_eq_one)
    · rw [isRow11GDD1_iff, isTableA1Row11_def] at h11
      rcases h11 with ⟨q, hq2, hq3, hiso⟩
      rcases isIso_mkFin2_iff.mp hiso with ⟨he, ⟨hd0, _⟩ | ⟨_, hd1⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [hd0, he],
          three_lt_elemOrder_iff.mpr ⟨hd0 ▸ hq2, hd0 ▸ hq3⟩⟩))
      · exfalso
        have h1 : q ^ 2 = 1 := by
          have heq : q⁻¹ = q⁻¹ ^ 3 := by
            calc
              q⁻¹ = q₂₂⁻¹ := by rw [hd1]
              _ = q₁₂ := hq₁₂_eq.symm
              _ = q⁻¹ ^ 3 := he
          calc
            q ^ 2 = q ^ 3 * q⁻¹ := by group
            _ = q ^ 3 * q⁻¹ ^ 3 := by nth_rw 1 [heq]
            _ = 1 := by group
        exact hq2 (by simpa using congrArg Units.val h1)
  · rintro (⟨he1, hq2⟩ | ⟨he2, hq3⟩ | ⟨he3, hord3⟩ | ⟨hξ3, hp2 | hord3⟩)
    · left
      rw [isClassicalType2GDD_fin2_iff]
      refine ⟨q₁₁, hq2, Or.inl ?_⟩
      have hq₂₂_eq : q₂₂ = q₁₁ ^ 2 := inv_inj.mp (by rw [← hq₁₂_eq, ← he1, inv_pow])
      rw [hq₁₂_eq, hq₂₂_eq, inv_pow, isIso_mkFin2_iff]
      exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · right; left
      rw [isClassicalType4GDD_fin2_iff]
      refine ⟨q₁₁, hq3, Or.inl ?_⟩
      have hq₁₂' : q₁₂ = -q₁₁ := by rw [he2, neg_neg]
      have hq₂₂' : q₂₂ = -q₁₁⁻¹ := inv_inj.mp (by rw [← hq₁₂_eq, hq₁₂']; exact Units.ext (by simp))
      rw [hq₁₂', hq₂₂', isIso_mkFin2_iff]
      exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · right; right; right
      rw [isRow11GDD1_iff, isTableA1Row11_def]
      rcases three_lt_elemOrder_iff.mp hord3 with ⟨hq2, hq3⟩
      have hq₂₂' : q₂₂ = q₁₁ ^ 3 := inv_inj.mp (by rw [← hq₁₂_eq, ← he3, inv_pow])
      refine ⟨q₁₁, hq2, hq3, ?_⟩
      rw [← he3, hq₂₂']
      exact IsIso.refl _
    · right; right; left
      rw [isRow6GDD1_iff, isTableA1Row6_def]
      have hp := isPrimRoot_iff.mp hp2
      have hsq : (q₂₂ : K) ^ 2 = 1 := hp.pow_eq_one
      have hne1 : (q₂₂ : K) ≠ 1 := hp.ne_one (by decide)
      have hm1 : (q₂₂ : K) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
      have hc3 : (q₂₂ : K) ^ 3 ≠ 1 := by rw [hm1]; norm_num
      exact ⟨q₁₁, q₂₂, isPrimRoot_iff.mp hξ3, hq₂₂, hc3, hq₁₂_eq ▸ IsIso.refl _⟩
    · right; right; left
      rw [isRow6GDD1_iff, isTableA1Row6_def]
      rcases three_lt_elemOrder_iff.mp hord3 with ⟨_, hq3⟩
      exact ⟨q₁₁, q₂₂, isPrimRoot_iff.mp hξ3, hq₂₂, hq3, hq₁₂_eq ▸ IsIso.refl _⟩

/-- Repaired 25-subcase condition `(i')` of **Theorem 3.3** (`\label{Mainrank2}`, `main.tex`
L166902–167760) for `gddOrder2 D ∈ SporadicOrderOmega`: preserves all 25 `(a, b, c)` order subcases
with the corrected `-q^3` vertex in `IsRow8GDD4` (`(3)`) and includes the classical collisions with
`IsClassicalType2GDD` in `(9), (17), (18)` and `IsClassicalType7GDD` in `(12), (16), (17), (19),
(25)`. -/
def IsRepairedMainRank2CaseOne {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  (HasSymOrder D 3 4 3 ∧ ¬ IsRow8GDD1 D) ∨
    (HasSymOrder D 3 12 2 ∧ ¬ (IsRow8GDD2 D ∨ IsRow8GDD3 D)) ∨
    (HasSymOrder D 4 12 2 ∧ ¬ (IsRow8GDD4 D ∨ IsRow8GDD5 D)) ∨
    (HasSymOrder D 3 12 3 ∧ ¬ IsRow9GDD1 D) ∨
    (HasSymOrder D 3 4 2 ∧ ¬ IsRow9GDD2 D) ∨
    (HasSymOrder D 12 4 2 ∧ ¬ IsRow9GDD3 D) ∨
    (HasSymOrder D 18 9 3 ∧ ¬ IsRow10GDD1 D) ∨
    (HasSymOrder D 3 9 2 ∧ ¬ IsRow10GDD2 D) ∨
    (HasSymOrder D 18 9 2 ∧ ¬ (IsRow10GDD3 D ∨ IsClassicalType2GDD D)) ∨
    (HasSymOrder D 4 8 8 ∧ ¬ IsRow12GDD1 D) ∨
    (HasSymOrder D 4 8 2 ∧ ¬ IsRow12GDD2 D) ∨
    (HasSymOrder D 8 8 2 ∧ ¬ (IsRow12GDD3 D ∨ IsClassicalType7GDD D)) ∨
    (HasSymOrder D 4 24 3 ∧ ¬ IsRow13GDD1 D) ∨
    (HasSymOrder D 4 24 24 ∧ ¬ IsRow13GDD2 D) ∨
    (HasSymOrder D 3 24 2 ∧ ¬ IsRow13GDD3 D) ∨
    (HasSymOrder D 24 24 2 ∧ ¬ (IsRow13GDD4 D ∨ IsClassicalType7GDD D)) ∨
    (HasSymOrder D 5 5 2 ∧ ¬ (IsRow14GDD1 D ∨ IsClassicalType2GDD D ∨ IsClassicalType7GDD D)) ∨
    (HasSymOrder D 10 5 2 ∧ ¬ (IsRow14GDD2 D ∨ IsClassicalType2GDD D)) ∨
    (HasSymOrder D 20 20 2 ∧ ¬ (IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsClassicalType7GDD D)) ∨
    (HasSymOrder D 5 20 2 ∧ ¬ (IsRow15GDD3 D ∨ IsRow15GDD4 D)) ∨
    (HasSymOrder D 30 10 3 ∧ ¬ IsRow16GDD1 D) ∨
    (HasSymOrder D 5 30 30 ∧ ¬ IsRow16GDD2 D) ∨
    (HasSymOrder D 3 30 2 ∧ ¬ IsRow16GDD3 D) ∨
    (HasSymOrder D 5 30 2 ∧ ¬ IsRow16GDD4 D) ∨
    (HasSymOrder D 14 14 2 ∧ ¬ (IsRow17GDD1 D ∨ IsRow17GDD2 D ∨ IsClassicalType7GDD D))

theorem isRepairedMainRank2CaseOne_def {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsRepairedMainRank2CaseOne D =
      ((HasSymOrder D 3 4 3 ∧ ¬ IsRow8GDD1 D) ∨
        (HasSymOrder D 3 12 2 ∧ ¬ (IsRow8GDD2 D ∨ IsRow8GDD3 D)) ∨
        (HasSymOrder D 4 12 2 ∧ ¬ (IsRow8GDD4 D ∨ IsRow8GDD5 D)) ∨
        (HasSymOrder D 3 12 3 ∧ ¬ IsRow9GDD1 D) ∨
        (HasSymOrder D 3 4 2 ∧ ¬ IsRow9GDD2 D) ∨
        (HasSymOrder D 12 4 2 ∧ ¬ IsRow9GDD3 D) ∨
        (HasSymOrder D 18 9 3 ∧ ¬ IsRow10GDD1 D) ∨
        (HasSymOrder D 3 9 2 ∧ ¬ IsRow10GDD2 D) ∨
        (HasSymOrder D 18 9 2 ∧ ¬ (IsRow10GDD3 D ∨ IsClassicalType2GDD D)) ∨
        (HasSymOrder D 4 8 8 ∧ ¬ IsRow12GDD1 D) ∨
        (HasSymOrder D 4 8 2 ∧ ¬ IsRow12GDD2 D) ∨
        (HasSymOrder D 8 8 2 ∧ ¬ (IsRow12GDD3 D ∨ IsClassicalType7GDD D)) ∨
        (HasSymOrder D 4 24 3 ∧ ¬ IsRow13GDD1 D) ∨
        (HasSymOrder D 4 24 24 ∧ ¬ IsRow13GDD2 D) ∨
        (HasSymOrder D 3 24 2 ∧ ¬ IsRow13GDD3 D) ∨
        (HasSymOrder D 24 24 2 ∧ ¬ (IsRow13GDD4 D ∨ IsClassicalType7GDD D)) ∨
        (HasSymOrder D 5 5 2 ∧ ¬ (IsRow14GDD1 D ∨ IsClassicalType2GDD D ∨ IsClassicalType7GDD D)) ∨
        (HasSymOrder D 10 5 2 ∧ ¬ (IsRow14GDD2 D ∨ IsClassicalType2GDD D)) ∨
        (HasSymOrder D 20 20 2 ∧ ¬ (IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsClassicalType7GDD D)) ∨
        (HasSymOrder D 5 20 2 ∧ ¬ (IsRow15GDD3 D ∨ IsRow15GDD4 D)) ∨
        (HasSymOrder D 30 10 3 ∧ ¬ IsRow16GDD1 D) ∨
        (HasSymOrder D 5 30 30 ∧ ¬ IsRow16GDD2 D) ∨
        (HasSymOrder D 3 30 2 ∧ ¬ IsRow16GDD3 D) ∨
        (HasSymOrder D 5 30 2 ∧ ¬ IsRow16GDD4 D) ∨
        (HasSymOrder D 14 14 2 ∧ ¬ (IsRow17GDD1 D ∨ IsRow17GDD2 D ∨ IsClassicalType7GDD D))) := by
  rfl

private lemma not_hasSymOrder_conflict {K : Type*} [CommRing K] {D : GDD 2 K}
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h1 : HasSymOrder D a₁ b₁ c₁) (h2 : HasSymOrder D a₂ b₂ c₂)
    (hne : ¬ ((a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∨ (a₁ = c₂ ∧ b₁ = b₂ ∧ c₁ = a₂))) :
    False := by
  apply hne
  rcases hasSymOrder_iff.mp h1 with e1 | e1 <;> rcases hasSymOrder_iff.mp h2 with e2 | e2
  · rw [e1] at e2
    rcases Prod.mk.inj e2 with ⟨ha, hbc⟩
    rcases Prod.mk.inj hbc with ⟨hb, hc⟩
    exact Or.inl ⟨Nat.cast_inj.mp ha, Nat.cast_inj.mp hb, Nat.cast_inj.mp hc⟩
  · rw [e1] at e2
    rcases Prod.mk.inj e2 with ⟨ha, hbc⟩
    rcases Prod.mk.inj hbc with ⟨hb, hc⟩
    exact Or.inr ⟨Nat.cast_inj.mp ha, Nat.cast_inj.mp hb, Nat.cast_inj.mp hc⟩
  · rw [e1] at e2
    rcases Prod.mk.inj e2 with ⟨ha, hbc⟩
    rcases Prod.mk.inj hbc with ⟨hb, hc⟩
    exact Or.inr ⟨Nat.cast_inj.mp hc, Nat.cast_inj.mp hb, Nat.cast_inj.mp ha⟩
  · rw [e1] at e2
    rcases Prod.mk.inj e2 with ⟨ha, hbc⟩
    rcases Prod.mk.inj hbc with ⟨hb, hc⟩
    exact Or.inl ⟨Nat.cast_inj.mp hc, Nat.cast_inj.mp hb, Nat.cast_inj.mp ha⟩

/-- Equivalence of `IsRepairedMainRank2CaseOne D` with `gddOrder2 D ∈ SporadicOrderOmega ∧
¬ IsRankTwoTableA1GDD D`. -/
theorem isRepairedMainRank2CaseOne_iff {K : Type*} [Field K] [CharZero K] (D : GDD 2 K) :
    IsRepairedMainRank2CaseOne D ↔
      gddOrder2 D ∈ SporadicOrderOmega ∧ ¬ IsRankTwoTableA1GDD D := by
  have tab_of_c2 : IsClassicalType2GDD D → IsRankTwoTableA1GDD D := fun h ↦ by
    rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    exact Or.inl (isClassicalType1To7GDD_iff.mp
      ((isClassicalType1To7GDD_fin2_iff D).mpr (Or.inl h)))
  have tab_of_c7 : IsClassicalType7GDD D → IsRankTwoTableA1GDD D := fun h ↦ by
    rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    exact Or.inl (isClassicalType1To7GDD_iff.mp
      ((isClassicalType1To7GDD_fin2_iff D).mpr (Or.inr (Or.inr h))))
  have tab_of_sp : IsTableA1SporadicRow D → IsRankTwoTableA1GDD D := fun h ↦ by
    rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    exact Or.inr (Or.inr (Or.inr h))
  have mem_of_sym : ∀ {a b c : ℕ}, HasSymOrder D a b c →
      (((a : ℕ∞), (b : ℕ∞), (c : ℕ∞)) ∈ SporadicOrderOmega) →
      gddOrder2 D ∈ SporadicOrderOmega := by
    rintro a b c hsym hmem
    rcases hasSymOrder_iff.mp hsym with h | h <;> rw [h]
    · exact hmem
    · exact swap_mem_sporadicOrderOmega_iff.mpr hmem
  constructor
  · intro hrep
    have hmem_and_nsp : gddOrder2 D ∈ SporadicOrderOmega ∧
        ¬ IsTableA1SporadicRow D ∧
        (HasSymOrder D 18 9 2 → ¬ IsClassicalType2GDD D) ∧
        (HasSymOrder D 5 5 2 → ¬ IsClassicalType2GDD D) ∧
        (HasSymOrder D 10 5 2 → ¬ IsClassicalType2GDD D) ∧
        (HasSymOrder D 8 8 2 → ¬ IsClassicalType7GDD D) ∧
        (HasSymOrder D 24 24 2 → ¬ IsClassicalType7GDD D) ∧
        (HasSymOrder D 5 5 2 → ¬ IsClassicalType7GDD D) ∧
        (HasSymOrder D 20 20 2 → ¬ IsClassicalType7GDD D) ∧
        (HasSymOrder D 14 14 2 → ¬ IsClassicalType7GDD D) := by
      have nsp_helper :
          (HasSymOrder D 3 4 3 → ¬ IsRow8GDD1 D) →
          (HasSymOrder D 3 12 2 → ¬ (IsRow8GDD2 D ∨ IsRow8GDD3 D)) →
          (HasSymOrder D 4 12 2 → ¬ (IsRow8GDD4 D ∨ IsRow8GDD5 D)) →
          (HasSymOrder D 3 12 3 → ¬ IsRow9GDD1 D) → (HasSymOrder D 3 4 2 → ¬ IsRow9GDD2 D) →
          (HasSymOrder D 12 4 2 → ¬ IsRow9GDD3 D) → (HasSymOrder D 18 9 3 → ¬ IsRow10GDD1 D) →
          (HasSymOrder D 3 9 2 → ¬ IsRow10GDD2 D) → (HasSymOrder D 18 9 2 → ¬ IsRow10GDD3 D) →
          (HasSymOrder D 4 8 8 → ¬ IsRow12GDD1 D) → (HasSymOrder D 4 8 2 → ¬ IsRow12GDD2 D) →
          (HasSymOrder D 8 8 2 → ¬ IsRow12GDD3 D) → (HasSymOrder D 4 24 3 → ¬ IsRow13GDD1 D) →
          (HasSymOrder D 4 24 24 → ¬ IsRow13GDD2 D) → (HasSymOrder D 3 24 2 → ¬ IsRow13GDD3 D) →
          (HasSymOrder D 24 24 2 → ¬ IsRow13GDD4 D) → (HasSymOrder D 5 5 2 → ¬ IsRow14GDD1 D) →
          (HasSymOrder D 10 5 2 → ¬ IsRow14GDD2 D) →
          (HasSymOrder D 20 20 2 → ¬ (IsRow15GDD1 D ∨ IsRow15GDD2 D)) →
          (HasSymOrder D 5 20 2 → ¬ (IsRow15GDD3 D ∨ IsRow15GDD4 D)) →
          (HasSymOrder D 30 10 3 → ¬ IsRow16GDD1 D) → (HasSymOrder D 5 30 30 → ¬ IsRow16GDD2 D) →
          (HasSymOrder D 3 30 2 → ¬ IsRow16GDD3 D) → (HasSymOrder D 5 30 2 → ¬ IsRow16GDD4 D) →
          (HasSymOrder D 14 14 2 → ¬ (IsRow17GDD1 D ∨ IsRow17GDD2 D)) →
          ¬ IsTableA1SporadicRow D := by
        intro f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
          f22 f23 f24 f25 hsp
        rcases (isTableA1SporadicRow_iff_two_or_one D).mp hsp with h2 | h1
        · rcases isTwoFailureSporadicGDD_iff.mp h2 with r | r | r | r | r
          · exact f1 (hasSymOrder_of_isRow8GDD1 r) r
          · exact f4 (hasSymOrder_of_isRow9GDD1 r) r
          · exact f7 (hasSymOrder_of_isRow10GDD1 r) r
          · exact f13 (hasSymOrder_of_isRow13GDD1 r) r
          · exact f21 (hasSymOrder_of_isRow16GDD1 r) r
        · rcases isOneFailureSporadicGDD_iff.mp h1 with r | r | r | r | r | r | r | r | r | r |
              r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
          { exact f2 (hasSymOrder_of_isRow8GDD2 r) (Or.inl r) }
          { exact f2 (hasSymOrder_of_isRow8GDD3 r) (Or.inr r) }
          { exact f3 (hasSymOrder_of_isRow8GDD4 r) (Or.inl r) }
          { exact f3 (hasSymOrder_of_isRow8GDD5 r) (Or.inr r) }
          { exact f5 (hasSymOrder_of_isRow9GDD2 r) r }; { exact f6 (hasSymOrder_of_isRow9GDD3 r) r }
          { exact f8 (hasSymOrder_of_isRow10GDD2 r) r }
          { exact f9 (hasSymOrder_of_isRow10GDD3 r) r }
          { exact f10 (hasSymOrder_of_isRow12GDD1 r) r }
          { exact f11 (hasSymOrder_of_isRow12GDD2 r) r }
          { exact f12 (hasSymOrder_of_isRow12GDD3 r) r }
          { exact f14 (hasSymOrder_of_isRow13GDD2 r) r }
          { exact f15 (hasSymOrder_of_isRow13GDD3 r) r }
          { exact f16 (hasSymOrder_of_isRow13GDD4 r) r }
          { exact f17 (hasSymOrder_of_isRow14GDD1 r) r }
          { exact f18 (hasSymOrder_of_isRow14GDD2 r) r }
          { exact f19 (hasSymOrder_of_isRow15GDD1 r) (Or.inl r) }
          { exact f19 (hasSymOrder_of_isRow15GDD2 r) (Or.inr r) }
          { exact f20 (hasSymOrder_of_isRow15GDD3 r) (Or.inl r) }
          { exact f20 (hasSymOrder_of_isRow15GDD4 r) (Or.inr r) }
          { exact f22 (hasSymOrder_of_isRow16GDD2 r) r }
          { exact f23 (hasSymOrder_of_isRow16GDD3 r) r }
          { exact f24 (hasSymOrder_of_isRow16GDD4 r) r }
          { exact f25 (hasSymOrder_of_isRow17GDD1 r) (Or.inl r) }
          { exact f25 (hasSymOrder_of_isRow17GDD2 r) (Or.inr r) }
      rw [isRepairedMainRank2CaseOne_def] at hrep
      rcases hrep with ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ |
          ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ |
          ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ |
          ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩
      all_goals
        refine ⟨mem_of_sym hs (by
            rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff]
            simp only [Prod.mk.injEq, eq_self, and_self, true_and, and_true, true_or, or_true]),
          nsp_helper ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          intro hs2 hbad
          first
          | exact False.elim (not_hasSymOrder_conflict hs hs2 (by decide))
          | exact hn hbad | exact hn (Or.inl hbad) | exact hn (Or.inr hbad)
          | exact hn (Or.inr (Or.inl hbad)) | exact hn (Or.inr (Or.inr hbad))
          | (rcases hbad with hb | hb; exact hn (Or.inl hb); exact hn (Or.inr (Or.inl hb)))
    rcases hmem_and_nsp with ⟨hmem, hnsp, c2_9, c2_17, c2_18, c7_12, c7_16, c7_17, c7_19, c7_25⟩
    refine ⟨hmem, ?_⟩
    rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
    rintro (hcl | h6 | h11 | hsp)
    · rcases (isClassicalType1To7GDD_fin2_iff D).mp (isClassicalType1To7GDD_iff.mpr hcl) with
          h2 | h4 | h7
      · rcases hasSymOrder_of_isClassicalType2GDD_of_mem_sporadicOrderOmega h2 hmem with
            hs | hs | hs
        · exact c2_9 hs h2
        · exact c2_17 hs h2
        · exact c2_18 hs h2
      · exact not_mem_sporadicOrderOmega_of_isClassicalType4GDD h4 hmem
      · rcases hasSymOrder_of_isClassicalType7GDD_of_mem_sporadicOrderOmega h7 hmem with
            hs | hs | hs | hs | hs
        · exact c7_12 hs h7
        · exact c7_16 hs h7
        · exact c7_17 hs h7
        · exact c7_19 hs h7
        · exact c7_25 hs h7
    · exact not_mem_sporadicOrderOmega_of_isRow6GDD1 (isRow6GDD1_iff.mpr h6) hmem
    · exact not_mem_sporadicOrderOmega_of_isRow11GDD1 (isRow11GDD1_iff.mpr h11) hmem
    · exact hnsp hsp
  · rintro ⟨hmem, hntab⟩
    have hn_c2 : ¬ IsClassicalType2GDD D := fun h ↦ hntab (tab_of_c2 h)
    have hn_c7 : ¬ IsClassicalType7GDD D := fun h ↦ hntab (tab_of_c7 h)
    have hn_sp : ¬ IsTableA1SporadicRow D := fun h ↦ hntab (tab_of_sp h)
    have hn_2 : ¬ (IsRow8GDD1 D ∨ IsRow9GDD1 D ∨ IsRow10GDD1 D ∨ IsRow13GDD1 D ∨ IsRow16GDD1 D) :=
      fun h ↦ hn_sp ((isTableA1SporadicRow_iff_two_or_one D).mpr
        (Or.inl (isTwoFailureSporadicGDD_iff.mpr h)))
    have hn_1 : ¬ (IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D ∨
        IsRow9GDD2 D ∨ IsRow9GDD3 D ∨ IsRow10GDD2 D ∨ IsRow10GDD3 D ∨
        IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D ∨
        IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D ∨
        IsRow14GDD1 D ∨ IsRow14GDD2 D ∨
        IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D ∨
        IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D ∨
        IsRow17GDD1 D ∨ IsRow17GDD2 D) :=
      fun h ↦ hn_sp ((isTableA1SporadicRow_iff_two_or_one D).mpr
        (Or.inr (isOneFailureSporadicGDD_iff.mpr h)))
    rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff] at hmem
    dsimp only at hmem
    rw [isRepairedMainRank2CaseOne_def]
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h
    · exact Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_2 (Or.inl r)⟩
    · exact Or.inr (Or.inl ⟨hasSymOrder_iff.mpr h,
        fun r ↦ r.elim (fun x ↦ hn_1 (Or.inl x)) (fun x ↦ hn_1 (Or.inr (Or.inl x)))⟩)
    · (iterate 2 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ r.elim
        (fun x ↦ hn_1 (Or.inr (Or.inr (Or.inl x))))
        (fun x ↦ hn_1 (Or.inr (Or.inr (Or.inr (Or.inl x)))))⟩
    · (iterate 3 right); exact Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_2 (Or.inr (Or.inl r))⟩
    · (iterate 4 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 4 right); exact Or.inl r
    · (iterate 5 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 5 right); exact Or.inl r
    · (iterate 6 right)
      exact Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_2 (Or.inr (Or.inr (Or.inl r)))⟩
    · (iterate 7 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 6 right); exact Or.inl r
    · (iterate 8 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ r.elim (fun x ↦ hn_1 ?_) hn_c2⟩
      (iterate 7 right); exact Or.inl x
    · (iterate 9 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 8 right); exact Or.inl r
    · (iterate 10 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 9 right); exact Or.inl r
    · (iterate 11 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ r.elim (fun x ↦ hn_1 ?_) hn_c7⟩
      (iterate 10 right); exact Or.inl x
    · (iterate 12 right)
      exact Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_2 (Or.inr (Or.inr (Or.inr (Or.inl r))))⟩
    · (iterate 13 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 11 right); exact Or.inl r
    · (iterate 14 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 12 right); exact Or.inl r
    · (iterate 15 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ r.elim (fun x ↦ hn_1 ?_) hn_c7⟩
      (iterate 13 right); exact Or.inl x
    · (iterate 16 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ r.elim (fun x ↦ hn_1 ?_)
        (fun r2 ↦ r2.elim hn_c2 hn_c7)⟩
      (iterate 14 right); exact Or.inl x
    · (iterate 17 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ r.elim (fun x ↦ hn_1 ?_) hn_c2⟩
      (iterate 15 right); exact Or.inl x
    · (iterate 18 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ ?_⟩
      rcases r with x | x | x
      · apply hn_1; (iterate 16 right); exact Or.inl x
      · apply hn_1; (iterate 17 right); exact Or.inl x
      · exact hn_c7 x
    · (iterate 19 right)
      refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ ?_⟩
      rcases r with x | x
      · apply hn_1; (iterate 18 right); exact Or.inl x
      · apply hn_1; (iterate 19 right); exact Or.inl x
    · (iterate 20 right)
      exact Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_2 (Or.inr (Or.inr (Or.inr (Or.inr r))))⟩
    · (iterate 21 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 20 right); exact Or.inl r
    · (iterate 22 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 21 right); exact Or.inl r
    · (iterate 23 right); refine Or.inl ⟨hasSymOrder_iff.mpr h, fun r ↦ hn_1 ?_⟩
      (iterate 22 right); exact Or.inl r
    · (iterate 24 right)
      refine ⟨hasSymOrder_iff.mpr h, fun r ↦ ?_⟩
      rcases r with x | x | x
      · apply hn_1; (iterate 23 right); exact Or.inl x
      · apply hn_1; (iterate 23 right); exact Or.inr x
      · exact hn_c7 x

/-- **Theorem 3.3 (`\label{Mainrank2}`, `main.tex` L166898–167776` & Remark `L167783–167785`, sharp
repaired classification)**: let `D : GDD 2 K` be a connected rank-2 generalized Dynkin diagram over
a characteristic-zero field `K` with `D.vertexLabel 0 ≠ 1` and `D.vertexLabel 1 ≠ 1`. Then `D` is
quasi-affine if and only if `D` belongs to one of the three mutually exclusive classes:
- `(i')` `IsRepairedMainRank2CaseOne D` (`gddOrder2 D ∈ SporadicOrderOmega`, 25 explicit subcases);
- `(ii)` `gddOrder2 D ∉ SporadicOrderOmega ∧ HasTwoSimpleChainFailures D`;
- `(iii')` `gddOrder2 D ∉ SporadicOrderOmega ∧ HasOneSimpleChainFailure D ∧
  ¬ (IsClassicalType2GDD D ∨ IsClassicalType4GDD D ∨ IsRow6GDD1 D ∨ IsRow11GDD1 D)`. -/
theorem theorem_3_3_mainrank2_repaired {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (hconn : D.IsConnected) (hv0 : D.vertexLabel 0 ≠ 1) (hv1 : D.vertexLabel 1 ≠ 1) :
    IsQuasiAffineGDD D ↔
      IsRepairedMainRank2CaseOne D ∨
        (gddOrder2 D ∉ SporadicOrderOmega ∧ HasTwoSimpleChainFailures D) ∨
        (gddOrder2 D ∉ SporadicOrderOmega ∧ HasOneSimpleChainFailure D ∧
          ¬ (IsClassicalType2GDD D ∨ IsClassicalType4GDD D ∨ IsRow6GDD1 D ∨ IsRow11GDD1 D)) := by
  by_cases hom : gddOrder2 D ∈ SporadicOrderOmega
  · rw [isRepairedMainRank2CaseOne_iff, isQuasiAffineGDD_rank2_iff]
    refine ⟨fun ⟨_, hntab, _, _⟩ ↦ Or.inl ⟨hom, hntab⟩, ?_⟩
    rintro (⟨_, hntab⟩ | ⟨hnom, _⟩ | ⟨hnom, _⟩)
    · exact ⟨hconn, hntab, hv0, hv1⟩
    · exact absurd hom hnom
    · exact absurd hom hnom
  · have hnrep : ¬ IsRepairedMainRank2CaseOne D := fun hr ↦
      hom ((isRepairedMainRank2CaseOne_iff D).mp hr).1
    rcases simpleChain_failure_trichotomy hconn with ⟨hsc | hone | htwo, hn01, hn02, hn12⟩
    · have h7 : IsClassicalType7GDD D :=
        (isClassicalType7GDD_fin2_iff_isSimpleChainGDD D).mpr hsc
      have hnqa : ¬ IsQuasiAffineGDD D := by
        rw [isQuasiAffineGDD_rank2_iff]
        rintro ⟨_, hntab, _, _⟩
        apply hntab
        rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff]
        exact Or.inl (isClassicalType1To7GDD_iff.mp
          ((isClassicalType1To7GDD_fin2_iff D).mpr (Or.inr (Or.inr h7))))
      refine ⟨fun hqa ↦ absurd hqa hnqa, ?_⟩
      rintro (hr | ⟨_, h2⟩ | ⟨_, h1, _⟩)
      · exact absurd hr hnrep
      · exact absurd ⟨hsc, h2⟩ hn02
      · exact absurd ⟨hsc, h1⟩ hn01
    · rw [remark_3_3_one_simpleChain_failure_iff hconn hv0 hv1 hom hone]
      refine ⟨fun hnex ↦ Or.inr (Or.inr ⟨hom, hone, hnex⟩), ?_⟩
      rintro (hr | ⟨_, htwo⟩ | ⟨_, _, hnex⟩)
      · exact absurd hr hnrep
      · exact absurd ⟨hone, htwo⟩ hn12
      · exact hnex
    · have hqa : IsQuasiAffineGDD D := by
        rw [lemma_3_2_isQuasiAffineGDD_of_two_simpleChain_failures hconn hv0 hv1 htwo]
        intro h5
        exact hom (mem_sporadicOrderOmega_of_isTableA1SporadicRow
          ((isTableA1SporadicRow_iff_two_or_one D).mpr
            (Or.inl (isTwoFailureSporadicGDD_iff.mpr h5))))
      exact ⟨fun _ ↦ Or.inr (Or.inl ⟨hom, htwo⟩), fun _ ↦ hqa⟩

/-- **Main Rank-2 Quasi-Affine Nichols & Braided Lie Algebra Classification**
(`main.tex` L166898–166901`, `\label{Mainrank2}`): for any diagonal braiding
`q : Matrix (Fin 2) (Fin 2) Kˣ` in characteristic zero, `IsQuasiAffineBraiding q` holds if and only
if `gddOfBraiding q` is connected with `q 0 0 ≠ 1`, `q 1 1 ≠ 1` and belongs to `(i') ∨ (ii) ∨
(iii')` of `theorem_3_3_mainrank2_repaired`; moreover, whenever every `q i j` has finite
multiplicative order, `IsQuasiAffineBraiding q` implies infinite-dimensionality of both
`NicholsAlgebra (valMatrix q)` (`𝔅(V)`) and `nicholsBraidedLieAlgebra (valMatrix q)` (`𝔏(V)`)
together with finite-dimensionality on every proper sub-braiding. -/
theorem mainrank2_nichols_and_braidedLie_classification {K : Type*} [Field K] [CharZero K]
    (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    (IsQuasiAffineBraiding q ↔
      (gddOfBraiding q).IsConnected ∧ q 0 0 ≠ 1 ∧ q 1 1 ≠ 1 ∧
        (IsRepairedMainRank2CaseOne (gddOfBraiding q) ∨
          (gddOrder2 (gddOfBraiding q) ∉ SporadicOrderOmega ∧
            HasTwoSimpleChainFailures (gddOfBraiding q)) ∨
          (gddOrder2 (gddOfBraiding q) ∉ SporadicOrderOmega ∧
            HasOneSimpleChainFailure (gddOfBraiding q) ∧
            ¬ (IsClassicalType2GDD (gddOfBraiding q) ∨
                IsClassicalType4GDD (gddOfBraiding q) ∨
                IsRow6GDD1 (gddOfBraiding q) ∨
                IsRow11GDD1 (gddOfBraiding q))))) ∧
    ((∀ i j : Fin 2, IsOfFinOrder (q i j)) → IsQuasiAffineBraiding q →
      ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) ∧
        ¬ Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ∧
        ∀ {m : ℕ} (f : Fin m ↪ Fin 2), ¬ Function.Surjective f →
          Module.Finite K (NicholsAlgebra (valMatrix (q.submatrix f f))) ∧
            Module.Finite K (nicholsBraidedLieAlgebra (valMatrix (q.submatrix f f)))) := by
  refine ⟨?_, fun hord hqa ↦ quasiAffineBraiding_infinite_and_proper_sub_finite hqa hord⟩
  rw [isQuasiAffineBraiding_iff, ← isQuasiAffineGDD_iff]
  constructor
  · intro hqa
    have hfin2 := (isQuasiAffine_fin2_iff (gddOfBraiding q)).mp (isQuasiAffineGDD_iff.mp hqa)
    have hq0 : q 0 0 ≠ 1 := by simpa using hfin2.2.2 0
    have hq1 : q 1 1 ≠ 1 := by simpa using hfin2.2.2 1
    exact ⟨hfin2.1, hq0, hq1,
      (theorem_3_3_mainrank2_repaired hfin2.1 (hfin2.2.2 0) (hfin2.2.2 1)).mp hqa⟩
  · rintro ⟨hconn, hq0, hq1, hcases⟩
    have hv0 : (gddOfBraiding q).vertexLabel 0 ≠ 1 := by simpa using hq0
    have hv1 : (gddOfBraiding q).vertexLabel 1 ≠ 1 := by simpa using hq1
    exact (theorem_3_3_mainrank2_repaired hconn hv0 hv1).mpr hcases

end Papers.arxiv_2406_12867
