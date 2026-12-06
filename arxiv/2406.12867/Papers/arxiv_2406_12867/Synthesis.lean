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

public import Papers.arxiv_2406_12867.Part1_ClassicalGDD
public import Papers.arxiv_2406_12867.Part2_Rank3
public import Papers.arxiv_2406_12867.Part3_Rank2AndAppendix

/-!
# Cross-Section Synthesis for `arXiv:2406.12867`

Connects Sections 0–4 of Zhengtang Tan and Shouchuan Zhang, *"Classification of quasi-affine
Generalized Dynkin Diagrams with Rank $3$ and Rank $2$"* (`arXiv:2406.12867v1`):

1. **Appendix-to-Section-2 seed bridge (`isSection2Rank2Seed_of_classical_or_row6_or_row11`,
   `appendix_omitted_rank2_isSection2Rank2Seed_examples`)**: shows under standard Lean axioms alone
   that every rank-2 target class appearing in Section 4 (`Part3_Appendix.lean`)—Classical Types
   1–7, `GDD 1` of Row 6, and `GDD 1` of Row 11—embeds into Section 2's 39 rank-2 seed families
   (`IsSection2Rank2Seed`) and, for Classical Types 1–7, into `IsClassicalGDD` via Section 1
   (`Part1_ClassicalGDD.lean`).
2. **Unified rank-2 and rank-3 classification (`quasiAffine_rank2_and_rank3_classification`)**:
   packages the paper's main classification (`main.tex` L45, `\label{Mainrank3}`,
   `\label{Mainrank2}`) for both quasi-affine generalized Dynkin diagrams and quasi-affine Nichols
   and braided Lie algebras of rank 2 and rank 3.
3. **Unconditional non-vacuity and `#8` disproof bundles (`paper_nonvacuity_witnesses`,
   `paper_source_disproof_summary`)**: packages the standard-Lean-axioms witnesses and all source
   discrepancy disproofs across Sections 0–3.
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

/-- Every rank-2 GDD in Classical Types 1–7, `GDD 1` of Row 6, or `GDD 1` of Row 11 belongs to
Heckenberger's Table 1 (`IsRankTwoTableA1GDD`) and hence to Section 2's 39 seed families
(`IsSection2Rank2Seed`), proved under standard Lean axioms alone (`0` megatheorems). -/
theorem isSection2Rank2Seed_of_classical_or_row6_or_row11 {K : Type*} [Field K] [CharZero K]
    {D : GDD 2 K} (h : IsClassicalType1To7GDD D ∨ IsRow6GDD1 D ∨ IsRow11GDD1 D) :
    IsSection2Rank2Seed D := by
  rw [← isRankTwoTableA1GDD_iff_isSection2Rank2Seed, isRankTwoTableA1GDD_iff,
    isHeckenbergerRankTwoGDD_iff]
  rcases h with hcl | h6 | h11
  · exact Or.inl (isClassicalType1To7GDD_iff.mp hcl)
  · exact Or.inr (Or.inl (isRow6GDD1_iff.mp h6))
  · exact Or.inr (Or.inr (Or.inl (isRow11GDD1_iff.mp h11)))

/-- Cross-section bridge from Section 4 (`Appendix`, `Part3_Appendix.lean`) to Section 1
(`Lemma 1.1`, `Part1_ClassicalGDD.lean`) and Section 2 (`IsSection2Rank2Seed`,
`Part2_Rank3.lean`), proved under standard Lean axioms alone (`0` megatheorems). -/
theorem appendix_omitted_rank2_isSection2Rank2Seed_examples {K : Type*} [Field K] [CharZero K] :
    (∀ {q : Kˣ}, (q : K) ^ 2 ≠ 1 → (q : K) ^ 3 ≠ 1 →
      let D : GDD 3 K := mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)
      IsSection2Rank2Seed (D.omitVertex 0) ∧
        IsClassicalGDD (D.omitVertex 2) ∧ IsSection2Rank2Seed (D.omitVertex 2)) ∧
    (∀ {ζ : Kˣ}, IsPrimRoot 9 ζ →
      let D : GDD 3 K := mkChain3 ζ ζ⁻¹ (ζ⁻¹ ^ 4) (ζ ^ 4) (ζ⁻¹ ^ 3)
      IsSection2Rank2Seed (D.omitVertex 0) ∧
        IsClassicalGDD (D.omitVertex 2) ∧ IsSection2Rank2Seed (D.omitVertex 2)) ∧
    (∀ {q : Kˣ}, (q : K) ^ 2 ≠ 1 →
      let D : GDD 3 K := mkCycle3 (-1) (-1) q (q ^ 3) q⁻¹ (q⁻¹ ^ 2)
      IsClassicalGDD (D.omitVertex 1) ∧ IsSection2Rank2Seed (D.omitVertex 1)) ∧
    (∀ {ζ : Kˣ}, IsPrimRoot 3 ζ →
      let D : GDD 3 K := mkCycle3 ζ (-ζ) (-1) (-ζ)⁻¹ (-ζ)⁻¹ ζ⁻¹
      IsSection2Rank2Seed (D.omitVertex 2)) := by
  refine ⟨fun hq2 hq3 ↦ ?_, fun hζ9 ↦ ?_, fun hq2 ↦ ?_, fun hζ3 ↦ ?_⟩
  · obtain ⟨_, h11, _, h7⟩ := appendix_row7_gdd1_omit hq2 hq3
    have hcl : IsClassicalGDD ((mkChain3 (-1) _ _ _ _).omitVertex 2) :=
      (isClassicalGDD_iff_isClassicalType1To7GDD _).mpr
        ((isClassicalType1To7GDD_fin2_iff _).mpr (Or.inr (Or.inr h7)))
    exact ⟨isSection2Rank2Seed_of_classical_or_row6_or_row11 (Or.inr (Or.inr h11)), hcl,
      isSection2Rank2Seed_of_classical_or_row6_or_row11
        (Or.inl ((isClassicalType1To7GDD_fin2_iff _).mpr (Or.inr (Or.inr h7))))⟩
  · obtain ⟨_, h6, _, h2⟩ := appendix_row18_gdd2_omit hζ9
    have hcl : IsClassicalGDD ((mkChain3 _ _ _ _ _).omitVertex 2) :=
      (isClassicalGDD_iff_isClassicalType1To7GDD _).mpr
        ((isClassicalType1To7GDD_fin2_iff _).mpr (Or.inl h2))
    exact ⟨isSection2Rank2Seed_of_classical_or_row6_or_row11 (Or.inr (Or.inl h6)), hcl,
      isSection2Rank2Seed_of_classical_or_row6_or_row11
        (Or.inl ((isClassicalType1To7GDD_fin2_iff _).mpr (Or.inl h2)))⟩
  · obtain ⟨_, h2⟩ := appendix_cycle_row7_gdd3_omit hq2
    have hcl : IsClassicalGDD ((mkCycle3 (-1) (-1) _ _ _ _).omitVertex 1) :=
      (isClassicalGDD_iff_isClassicalType1To7GDD _).mpr
        ((isClassicalType1To7GDD_fin2_iff _).mpr (Or.inl h2))
    exact ⟨hcl, isSection2Rank2Seed_of_classical_or_row6_or_row11
      (Or.inl ((isClassicalType1To7GDD_fin2_iff _).mpr (Or.inl h2)))⟩
  · obtain ⟨_, h6⟩ := appendix_cycle_row17_gdd3_omit hζ3
    exact isSection2Rank2Seed_of_classical_or_row6_or_row11 (Or.inr (Or.inl h6))

/-- **Unified Paper Headline Classification (`main.tex` L45, `\label{Mainrank3}`,
`\label{Mainrank2}`)**: over any characteristic-zero field `K`, packages the complete repaired
classifications of quasi-affine rank-2 and rank-3 generalized Dynkin diagrams, Nichols algebras
`𝔅(V)`, and Nichols braided Lie algebras `𝔏(V)` of diagonal type. -/
theorem quasiAffine_rank2_and_rank3_classification {K : Type*} [Field K] [CharZero K] :
    (∀ D : GDD 3 K,
      IsQuasiAffineGDD D ↔
        (IsSection2GluedChain D ∨ IsSection2GluedCycle D) ∧ ¬ IsRankThreeTableA2GDD D) ∧
    (∀ q : Matrix (Fin 3) (Fin 3) Kˣ,
      (gddOfBraiding q).IsConnected → (∀ i j : Fin 3, IsOfFinOrder (q i j)) →
      (IsQuasiAffineNicholsAlgebra q ↔
        (IsSection2GluedChain (gddOfBraiding q) ∨ IsSection2GluedCycle (gddOfBraiding q)) ∧
          ¬ IsRankThreeTableA2GDD (gddOfBraiding q)) ∧
      (IsQuasiAffineBraidedLieAlgebra q ↔
        (IsSection2GluedChain (gddOfBraiding q) ∨ IsSection2GluedCycle (gddOfBraiding q)) ∧
          ¬ IsRankThreeTableA2GDD (gddOfBraiding q))) ∧
    (∀ D : GDD 2 K, D.IsConnected → D.vertexLabel 0 ≠ 1 → D.vertexLabel 1 ≠ 1 →
      (IsQuasiAffineGDD D ↔
        IsRepairedMainRank2CaseOne D ∨
          (gddOrder2 D ∉ SporadicOrderOmega ∧ HasTwoSimpleChainFailures D) ∨
          (gddOrder2 D ∉ SporadicOrderOmega ∧ HasOneSimpleChainFailure D ∧
            ¬ (IsClassicalType2GDD D ∨ IsClassicalType4GDD D ∨
              IsRow6GDD1 D ∨ IsRow11GDD1 D)))) ∧
    (∀ q : Matrix (Fin 2) (Fin 2) Kˣ,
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
              Module.Finite K (nicholsBraidedLieAlgebra (valMatrix (q.submatrix f f))))) := by
  refine ⟨mainrank3_repaired_iff,
    fun q hc ho ↦ mainrank3_nichols_and_braidedLie_repaired_iff q hc ho,
    fun D hc h0 h1 ↦ theorem_3_3_mainrank2_repaired hc h0 h1,
    mainrank2_nichols_and_braidedLie_classification⟩

/-- Unconditional joint non-vacuity witness across Sections 0, 1, 2, and 3 (proved under standard
Lean axioms alone, `0` megatheorems). -/
theorem paper_nonvacuity_witnesses :
    (let u : ℚˣ := Units.mk0 2 (by decide)
    IsSimpleChainGDD (by decide : 2 ≤ 2) (simpleChainC 2 u ∅) ∧
      IsArithmeticGDD (simpleChainC 2 u ∅) ∧
      IsQuasiAffineGDD (mkGDD2 u u u) ∧
      HasTwoSimpleChainFailures (mkGDD2 u u u)) ∧
    (∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
      (Q : Matrix (Fin 3) (Fin 3) Fˣ),
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) ∧
      (gddOfBraiding Q).IsConnected ∧
      IsSection2GluedChain (gddOfBraiding Q)) ∧
    (let u : ℚˣ := Units.mk0 2 (by decide)
    IsClassicalGDD (chainAttachRightGDD 3 u ∅ (u⁻¹ ^ 2) (u ^ 2)) ∧
      IsExceptionalGDD (mkGDD2 u u u)) := by
  refine ⟨section0_nonvacuity_witness, section2_standing_hypotheses_nonvacuous, ?_⟩
  have h1 := section1_nonvacuity_witness
  dsimp only at h1 ⊢
  exact ⟨h1.1, h1.2.2.2.2.2.2⟩

/-- Consolidated standard-Lean-axioms (`0` megatheorems) witness package of all compiled source
discrepancy refutations across Sections 1, 2, and 3. -/
theorem paper_source_disproof_summary :
    ((chainAttachRightGDD 2 (-1 : ℚˣ) ∅ (-1) 1).IsConnected ∧
      ¬ IsClassicalGDD (chainAttachRightGDD 2 (-1 : ℚˣ) ∅ (-1) 1) ∧
      ¬ IsArithmeticGDD (chainAttachRightGDD 2 (-1 : ℚˣ) ∅ (-1) 1)) ∧
    (¬ ∀ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) → (gddOfBraiding Q).IsConnected →
      IsPrintedT7_2_3 (gddOfBraiding Q) → IsQuasiAffineGDD (gddOfBraiding Q)) ∧
    (¬ ∀ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) → (gddOfBraiding Q).IsConnected →
      IsPrintedT7_3_3 (gddOfBraiding Q) → IsQuasiAffineGDD (gddOfBraiding Q)) ∧
    (¬ ∀ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) → (gddOfBraiding Q).IsConnected →
      IsPrintedT7_3_11 (gddOfBraiding Q) → IsQuasiAffineGDD (gddOfBraiding Q)) ∧
    (∃ D : GDD 3 ℂ, IsPrintedT2_2_1 D ∧ ¬ D.IsConnected ∧ ¬ IsQuasiAffineGDD D) ∧
    (∀ D : GDD 3 ℚ, ¬ IsPrintedT7_1_6 D) ∧
    (¬ ∀ D : GDD 2 ℚ, D.IsConnected → (IsQuasiAffineGDD D ↔ ¬ IsArithmeticGDD D)) ∧
    (∃ D : GDD 2 ℚ, D.IsConnected ∧ HasTwoSimpleChainFailures D ∧
      ¬ IsTwoFailureSporadicGDD D ∧ ¬ IsQuasiAffineGDD D) ∧
    (¬ ∀ q : (CyclotomicField 12 ℚ)ˣ, IsPrimRoot 12 q →
      gddOrder2 (mkGDD2 (-q ^ 2) q (-1)) = (4, 12, 2)) ∧
    (¬ ∀ D : GDD 2 (CyclotomicField 5 ℚ),
      D.IsConnected → D.vertexLabel 0 ≠ 1 → D.vertexLabel 1 ≠ 1 →
      HasSymOrder D 5 5 2 → ¬ IsRow14GDD1 D → IsQuasiAffineGDD D) ∧
    (¬ ∀ D : GDD 2 ℚ, D.IsConnected → D.vertexLabel 0 ≠ 1 → D.vertexLabel 1 ≠ 1 →
      gddOrder2 D ∉ SporadicOrderOmega → HasOneSimpleChainFailure D → IsQuasiAffineGDD D →
      (D.vertexLabel 0 * D.edgeLabel 0 1 = 1 ∨ D.vertexLabel 1 * D.edgeLabel 0 1 = 1)) := by
  exact ⟨not_isClassicalGDD_type4_at_one (by decide) ∅,
    disproof_printed_T7_2_3, disproof_printed_T7_3_3, disproof_printed_T7_3_11,
    disproof_printed_T2_2_1, printed_T7_1_6_empty,
    prop_3_1_literal_disproof.1, lemma_3_2_literal_without_standing_disproof.1,
    theorem_3_3_i_3_printed_exponent_disproof.1,
    theorem_3_3_i_classical_collision_disproof.1,
    theorem_3_3_iii_literal_omission_disproof.1⟩

end Papers.arxiv_2406_12867
