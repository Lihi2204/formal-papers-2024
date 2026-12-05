module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, Tin Zrinski,
   "Construction of directed strongly regular graphs via their orbit matrices and genetic
   algorithm", arXiv:2412.14787, https://arxiv.org/abs/2412.14787. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14787.OrbitMatrices
public import Papers.arxiv_2412_14787.GeneticConstruction
public import Papers.arxiv_2412_14787.ParameterFamilies

import Mathlib.Tactic.NormNum

/-!
# End-to-End Synthesis on Jørgensen's `(36, 10, 5, 2, 3)`-DSRG

Unified instantiation of the orbit-matrix framework (`Papers.arxiv_2412_14787.OrbitMatrices`)
and orbit-matrix genetic algorithm (`Papers.arxiv_2412_14787.GeneticConstruction`) on Jørgensen's
explicit `(36, 10, 5, 2, 3)` directed strongly regular graph `jorgensenDSRG36`
(`Papers.arxiv_2412_14787.ParameterFamilies`):

1. **Fitness Attainability**: `fitness jorgensenDSRG36 5 2 3 = targetFitness 36 10 5 2 3 = 3600`
   (`fitness_jorgensen36_eq`, `targetFitness_jorgensen36_val`).
2. **Uniform $\mathbb{Z}_3$ Orbit Partition (`12` orbits of length `3`)**: `jorgensenZModThreeAut`,
   equitable partition `jorgensenZModThreeEquitable`, characteristic polynomial divisibility
   `jorgensenZModThree_charpoly_dvd`, `IsRowOrbitMatrix` and `IsColOrbitMatrix` certificates
   `jorgensenZModThree_isOrbitMatrix`, genetic-algorithm individual `jorgensenZModThreeIndividual`,
   prime-order bit counts `jorgensenZModThree_bit_card`, and nontrivial bit mutation and
   gene-level crossover `jorgensenZModThree_mutation_crossover_witness`.
3. **Non-Uniform Coordinate-Swap $\mathbb{Z}_2$ Orbit Partition (`1^6 · 2^15`)**:
   `jorgensenSwapZModTwoAut`, equitable partition `jorgensenSwapZModTwoEquitable`,
   `jorgensenSwapZModTwo_charpoly_dvd`, `jorgensenSwapZModTwo_isOrbitMatrix`,
   `jorgensenSwapZModTwoIndividual`, fixed-bit invariance `jorgensenSwapZModTwo_fixedBit_witness`,
   and end-to-end GA search soundness `jorgensen36_gaSearch_synthesis`.

## Main declarations

- `fitness_jorgensen36_eq`, `targetFitness_jorgensen36_val`
- `jorgensenZModThreeAut`, `jorgensenZModThreeEquitable`, `jorgensenZModThreeRowMat`,
  `jorgensenZModThreeColMat`, `jorgensenZModThree_charpoly_dvd`,
  `jorgensenZModThree_isOrbitMatrix`, `jorgensenZModThreeIndividual`,
  `jorgensenZModThree_bit_card`, `jorgensenZModThree_mutation_crossover_witness`
- `jorgensenSwapZModTwoAut`, `jorgensenSwapZModTwoEquitable`, `jorgensenSwapZModTwoRowMat`,
  `jorgensenSwapZModTwoColMat`, `jorgensenSwapZModTwo_charpoly_dvd`,
  `jorgensenSwapZModTwo_isOrbitMatrix`, `jorgensenSwapZModTwoIndividual`,
  `jorgensenSwapZModTwo_fixedBit_witness`, `jorgensen36_gaSearch_synthesis`

## Source correspondence

- `main.tex`: synthesizes Sections `\label{orb-mat}`, and `\label{newDSRG}` on Jørgensen's
  `(36, 10, 5, 2, 3)`-DSRG.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function PaperLib
open scoped Matrix

namespace Papers.arxiv_2412_14787

/-! ### 1. Target Fitness Verification on `jorgensenDSRG36` -/

/-- The target fitness value for `(36, 10, 5, 2, 3)` equals `3600`. -/
theorem targetFitness_jorgensen36_val : targetFitness 36 10 5 2 3 = 3600 := by
  decide

/-- Jørgensen's `(36, 10, 5, 2, 3)`-DSRG attains `targetFitness 36 10 5 2 3`. -/
theorem fitness_jorgensen36_eq :
    fitness jorgensenDSRG36 5 2 3 = targetFitness 36 10 5 2 3 :=
  (isDSRGWith_iff_fitness_eq card_s3Prod isDSRGWith_jorgensen36.isLoopless
    isDSRGWith_jorgensen36.isRegularOfDegree (by decide)).mp isDSRGWith_jorgensen36

/-! ### 2. Uniform `Z_3` Orbit Matrix and Genetic Algorithm Synthesis -/

section JorgensenZModThreeSynthesis

attribute [local instance] jorgensenZModThreeAction

/-- `AutAction` structure for `jorgensenZModThreeAction` on `jorgensenDSRG36`. -/
def jorgensenZModThreeAut :
    AutAction (Multiplicative (ZMod 3)) S3Prod jorgensenDSRG36 where
  mulAction := jorgensenZModThreeAction
  isAut := isAutAction_jorgensenZModThree

/-- Equitable partition of `jorgensenDSRG36` into `12` orbits of size `3` under
`jorgensenZModThreeAut`. -/
noncomputable def jorgensenZModThreeEquitable : EquitablePartition S3Prod (Fin 12) :=
  jorgensenZModThreeAut.equitablePartition jorgensenZModThreeOrbitEquiv

/-- `12 × 12` row orbit matrix of `jorgensenDSRG36` under `jorgensenZModThreeAut`. -/
noncomputable def jorgensenZModThreeRowMat : Matrix (Fin 12) (Fin 12) ℕ :=
  rowOrbitMat jorgensenZModThreeAut jorgensenZModThreeOrbitEquiv

/-- `12 × 12` column orbit matrix of `jorgensenDSRG36` under `jorgensenZModThreeAut`. -/
noncomputable def jorgensenZModThreeColMat : Matrix (Fin 12) (Fin 12) ℕ :=
  colOrbitMat jorgensenZModThreeAut jorgensenZModThreeOrbitEquiv

/-- Spectral divisibility for the `12 × 12` quotient matrix of `jorgensenDSRG36` under
`jorgensenZModThreeAut`. -/
theorem jorgensenZModThree_charpoly_dvd :
    (jorgensenZModThreeEquitable.quotient.map (Nat.cast : ℕ → ℚ)).charpoly ∣
      (jorgensenDSRG36.adjMatrix ℚ).charpoly :=
  jorgensenZModThreeEquitable.charpoly_dvd
    (jorgensenZModThreeOrbitEquiv.symm.surjective.comp Quotient.mk''_surjective) ℚ

/-- Both `jorgensenZModThreeRowMat` and `jorgensenZModThreeColMat` satisfy the abstract orbit-matrix
axioms `IsRowOrbitMatrix` and `IsColOrbitMatrix` for `(36, 10, 5, 2, 3)`. -/
theorem jorgensenZModThree_isOrbitMatrix :
    IsRowOrbitMatrix jorgensenZModThreeRowMat
      (orbitLen jorgensenZModThreeAut jorgensenZModThreeOrbitEquiv) 36 10 5 2 3 ∧
    IsColOrbitMatrix jorgensenZModThreeColMat
      (orbitLen jorgensenZModThreeAut jorgensenZModThreeOrbitEquiv) 36 10 5 2 3 :=
  ⟨rowOrbitMat_isRowOrbitMatrix isDSRGWith_jorgensen36 jorgensenZModThreeAut
      jorgensenZModThreeOrbitEquiv,
    colOrbitMat_isColOrbitMatrix isDSRGWith_jorgensen36 jorgensenZModThreeAut
      jorgensenZModThreeOrbitEquiv⟩

/-- Concrete `OrbitIndividual` realizing `jorgensenDSRG36` under the `Z_3` orbit partition. -/
noncomputable def jorgensenZModThreeIndividual :
    OrbitIndividual (Multiplicative (ZMod 3))
      jorgensenZModThreeOrbitEquiv 10 jorgensenZModThreeRowMat where
  digraph := jorgensenDSRG36
  loopless := isDSRGWith_jorgensen36.isLoopless
  regular := isDSRGWith_jorgensen36.isRegularOfDegree
  autAction := isAutAction_jorgensenZModThree
  rowOrbitEq _ _ := rfl

/-- Underlying digraph of `jorgensenZModThreeIndividual`. -/
@[simp]
theorem jorgensenZModThreeIndividual_digraph :
    jorgensenZModThreeIndividual.digraph = jorgensenDSRG36 := rfl

/-- Prime-order `OrbitBit` enumeration on `jorgensenDSRG36` under `Multiplicative (ZMod 3)`
(`p = 3`, orbit size `3`): off-diagonal bits have `Nat.choose 3 m` realizations and diagonal bits
have `Nat.choose 2 m` realizations. -/
theorem jorgensenZModThree_bit_card {i j : Fin 12} (hij : i ≠ j) (m : ℕ) :
    Fintype.card (OrbitBit (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv i j m) =
      Nat.choose 3 m ∧
    Fintype.card (OrbitBit (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv i i m) =
      Nat.choose 2 m := by
  have hcard : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
  have horbi := ncard_orbitSet_jorgensenZModThree i
  have horbj := ncard_orbitSet_jorgensenZModThree j
  exact ⟨(card_orbitBit_of_prime_ne (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv
      hcard hij (by omega) m).trans (by rw [horbj]),
    (card_orbitBit_of_prime_self (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv
      hcard (i := i) (by omega) m).trans (by rw [horbi])⟩

private def shiftZModThreeBit {i j : Fin 12} (hij : i ≠ j) {m : ℕ}
    (B : OrbitBit (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv i j m) :
    OrbitBit (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv i j m :=
  let h : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  { rel := fun x y ↦ B.rel x (h • y)
    support_left := fun x _ hxy ↦ B.support_left x _ hxy
    support_right := fun x y hxy ↦
      (Digraph.smul_mem_orbitSet_iff h).mp (B.support_right x _ hxy)
    irrefl_of_eq := fun eq_ij ↦ absurd eq_ij hij
    smul_iff := fun g x y ↦ by rw [smul_comm]; exact B.smul_iff g x _
    row_ncard := fun x hx ↦ by
      have himg : {y ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
          (jorgensenZModThreeOrbitEquiv j) | B.rel x (h • y)} =
          (fun z : S3Prod ↦ h⁻¹ • z) ''
            {z ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
              (jorgensenZModThreeOrbitEquiv j) | B.rel x z} := by
        ext y
        simp only [Set.mem_sep_iff, Set.mem_image]
        refine ⟨fun ⟨hy, hrel⟩ ↦ ⟨h • y, ⟨(Digraph.smul_mem_orbitSet_iff h).mpr hy, hrel⟩,
          inv_smul_smul h y⟩, ?_⟩
        rintro ⟨z, ⟨hz, hrel⟩, rfl⟩
        exact ⟨(Digraph.smul_mem_orbitSet_iff h⁻¹).mpr hz, by simpa using hrel⟩
      rw [himg, Set.ncard_image_of_injective _ (MulAction.injective h⁻¹), B.row_ncard x hx] }

/-- Nontrivial bit mutation and gene-level crossover witness on `jorgensenZModThreeIndividual`:
shifting bit `(0, 4)` by a generator of `Z_3` produces a distinct valid `OrbitIndividual` of
degree `10`, and gene crossover produces valid recombined `OrbitIndividual`s. -/
theorem jorgensenZModThree_mutation_crossover_witness :
    ∃ B₀₄ : OrbitBit (Multiplicative (ZMod 3)) jorgensenZModThreeOrbitEquiv 0 4
        (jorgensenZModThreeRowMat 0 4),
      mutateBit jorgensenZModThreeIndividual 0 4 B₀₄ ≠ jorgensenZModThreeIndividual ∧
      (crossover jorgensenZModThreeIndividual
        (mutateBit jorgensenZModThreeIndividual 0 4 B₀₄) {0}).1.digraph.IsRegularOfDegree 10 := by
  have hne : (0 : Fin 12) ≠ 4 := by decide
  let B₀₄ := shiftZModThreeBit hne (extractOrbitBit jorgensenZModThreeIndividual 0 4)
  refine ⟨B₀₄, fun heq ↦ ?_,
    (crossover jorgensenZModThreeIndividual
      (mutateBit jorgensenZModThreeIndividual 0 4 B₀₄) {0}).1.regular⟩
  have hx0 : (1 : S3Prod) ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
      (jorgensenZModThreeOrbitEquiv 0) :=
    Digraph.mem_orbitSet_iff.mpr (congrArg Quotient.mk'' (by decide))
  have hy4 : (s1, t1) ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
      (jorgensenZModThreeOrbitEquiv 4) := by
    rw [Digraph.mem_orbitSet_iff, ← jorgensenZModThreeOrbitEquiv.apply_symm_apply
      (Quotient.mk'' (s1, t1)), jorgensenZModThreeOrbitEquiv_symm_mk]
    exact congrArg jorgensenZModThreeOrbitEquiv (by decide)
  have hnotAdj : ¬ (mutateBit jorgensenZModThreeIndividual 0 4 B₀₄).digraph.Adj (1 : S3Prod)
      (s1, t1) := by
    rw [mutateBit_adj_eq_of_mem jorgensenZModThreeIndividual B₀₄ hx0 hy4]
    intro hrel
    have hadj : jorgensenDSRG36.Adj (1 : S3Prod)
        (Multiplicative.ofAdd (1 : ZMod 3) • (s1, t1)) := hrel.2.2
    revert hadj
    decide
  rw [heq, jorgensenZModThreeIndividual_digraph] at hnotAdj
  exact hnotAdj (by decide)

end JorgensenZModThreeSynthesis

/-! ### 3. Non-Uniform `Z_2` Swap Orbit Matrix, Fixed Bits, and GA Search Synthesis -/

section JorgensenSwapZModTwoSynthesis

attribute [local instance] jorgensenSwapZModTwoAction

/-- `AutAction` structure for `jorgensenSwapZModTwoAction` on `jorgensenDSRG36`. -/
def jorgensenSwapZModTwoAut :
    AutAction (Multiplicative (ZMod 2)) S3Prod jorgensenDSRG36 where
  mulAction := jorgensenSwapZModTwoAction
  isAut := isAutAction_jorgensenSwapZModTwo

/-- Equitable partition of `jorgensenDSRG36` into `21` orbits (`6` fixed points and `15` pairs)
under `jorgensenSwapZModTwoAut`. -/
noncomputable def jorgensenSwapZModTwoEquitable : EquitablePartition S3Prod (Fin 21) :=
  jorgensenSwapZModTwoAut.equitablePartition jorgensenSwapZModTwoOrbitEquiv

/-- `21 × 21` row orbit matrix of `jorgensenDSRG36` under `jorgensenSwapZModTwoAut`. -/
noncomputable def jorgensenSwapZModTwoRowMat : Matrix (Fin 21) (Fin 21) ℕ :=
  rowOrbitMat jorgensenSwapZModTwoAut jorgensenSwapZModTwoOrbitEquiv

/-- `21 × 21` column orbit matrix of `jorgensenDSRG36` under `jorgensenSwapZModTwoAut`. -/
noncomputable def jorgensenSwapZModTwoColMat : Matrix (Fin 21) (Fin 21) ℕ :=
  colOrbitMat jorgensenSwapZModTwoAut jorgensenSwapZModTwoOrbitEquiv

/-- Spectral divisibility for the `21 × 21` quotient matrix of `jorgensenDSRG36` under
`jorgensenSwapZModTwoAut`. -/
theorem jorgensenSwapZModTwo_charpoly_dvd :
    (jorgensenSwapZModTwoEquitable.quotient.map (Nat.cast : ℕ → ℚ)).charpoly ∣
      (jorgensenDSRG36.adjMatrix ℚ).charpoly :=
  jorgensenSwapZModTwoEquitable.charpoly_dvd
    (jorgensenSwapZModTwoOrbitEquiv.symm.surjective.comp Quotient.mk''_surjective) ℚ

/-- Both `jorgensenSwapZModTwoRowMat` and `jorgensenSwapZModTwoColMat` satisfy `IsRowOrbitMatrix`
and `IsColOrbitMatrix` for `(36, 10, 5, 2, 3)`. -/
theorem jorgensenSwapZModTwo_isOrbitMatrix :
    IsRowOrbitMatrix jorgensenSwapZModTwoRowMat
      (orbitLen jorgensenSwapZModTwoAut jorgensenSwapZModTwoOrbitEquiv) 36 10 5 2 3 ∧
    IsColOrbitMatrix jorgensenSwapZModTwoColMat
      (orbitLen jorgensenSwapZModTwoAut jorgensenSwapZModTwoOrbitEquiv) 36 10 5 2 3 :=
  ⟨rowOrbitMat_isRowOrbitMatrix isDSRGWith_jorgensen36 jorgensenSwapZModTwoAut
      jorgensenSwapZModTwoOrbitEquiv,
    colOrbitMat_isColOrbitMatrix isDSRGWith_jorgensen36 jorgensenSwapZModTwoAut
      jorgensenSwapZModTwoOrbitEquiv⟩

/-- Concrete `OrbitIndividual` realizing `jorgensenDSRG36` under the coordinate-swap `Z_2`
orbit partition. -/
noncomputable def jorgensenSwapZModTwoIndividual :
    OrbitIndividual (Multiplicative (ZMod 2))
      jorgensenSwapZModTwoOrbitEquiv 10 jorgensenSwapZModTwoRowMat where
  digraph := jorgensenDSRG36
  loopless := isDSRGWith_jorgensen36.isLoopless
  regular := isDSRGWith_jorgensen36.isRegularOfDegree
  autAction := isAutAction_jorgensenSwapZModTwo
  rowOrbitEq _ _ := rfl

/-- Underlying digraph of `jorgensenSwapZModTwoIndividual`. -/
@[simp]
theorem jorgensenSwapZModTwoIndividual_digraph :
    jorgensenSwapZModTwoIndividual.digraph = jorgensenDSRG36 := rfl

/-- Fixed-bit witness on `jorgensenSwapZModTwoIndividual`: entry `(0, 12)` equals the full
length `2` of orbit `12`, so `(0, 12)` is a fixed bit and mutating it leaves
`jorgensenSwapZModTwoIndividual` invariant. -/
theorem jorgensenSwapZModTwo_fixedBit_witness :
    IsFixedBit (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv 0 12
      (jorgensenSwapZModTwoRowMat 0 12) ∧
    ∀ B₀₁₂ : OrbitBit (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv 0 12
        (jorgensenSwapZModTwoRowMat 0 12),
      mutateBit jorgensenSwapZModTwoIndividual 0 12 B₀₁₂ = jorgensenSwapZModTwoIndividual := by
  have hrow012 : jorgensenSwapZModTwoRowMat 0 12 = 2 := by
    change Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
      (jorgensenSwapZModTwoOrbitEquiv 0) (jorgensenSwapZModTwoOrbitEquiv 12) = 2
    rw [rowOrbitMatrix_jorgensenSwapZModTwo_apply 0 12]
    decide
  have hfix : IsFixedBit (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv 0 12
      (jorgensenSwapZModTwoRowMat 0 12) :=
    isFixedBit_of_eq_orbitLen (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv 0 12
      (hrow012.trans (ncard_orbitSet_jorgensenSwapZModTwo_offDiag 12 (by omega)).symm)
  exact ⟨hfix, fun B₀₁₂ ↦ mutateBit_eq_of_isFixedBit jorgensenSwapZModTwoIndividual hfix B₀₁₂⟩

/-- End-to-end GA search soundness synthesis on `jorgensenDSRG36`: initializing `defaultGAConfig`
(`popSize = 100`) with `jorgensenSwapZModTwoIndividual` yields a reachable GA state attaining the
maximum fitness `3600 = targetFitness 36 10 5 2 3`, from which `gaSearchSound_of_bestFitness`
recovers a proper `(36, 10, 5, 2, 3)`-DSRG invariant under the coordinate-swap `Z_2` action
together with the full `72`-element `(S_3 × S_3) : Z_2` symmetry family and parameter
admissibility. -/
theorem jorgensen36_gaSearch_synthesis :
    IsAdmissibleProperDSRGParams 36 10 5 2 3 ∧
    let pop₀ := List.replicate defaultGAConfig.popSize jorgensenSwapZModTwoIndividual
    let st₀ := initialGAState 5 2 3 pop₀
    GAReachable defaultGAConfig 36 5 2 3 st₀ st₀ ∧
      bestFitnessOf 5 2 3 st₀.population = 3600 ∧
      ∃ P ∈ st₀.population,
        P.digraph.IsProperDSRGWith 36 10 5 2 3 ∧
        P.digraph.IsAutAction (Multiplicative (ZMod 2)) S3Prod ∧
        Function.Injective (fun x : S3Prod × ZMod 2 ↦ jorgensenAut72 x.1 x.2) := by
  refine ⟨admissible_dsrg_36_10_5_2_3, ?_⟩
  let pop₀ := List.replicate defaultGAConfig.popSize jorgensenSwapZModTwoIndividual
  let st₀ := initialGAState 5 2 3 pop₀
  have hreach := GAReachable.refl (cfg := defaultGAConfig) (v := 36) (t := 5) (l := 2) (μ := 3) st₀
  have hne : st₀.population ≠ [] := by
    change List.replicate 100 jorgensenSwapZModTwoIndividual ≠ []
    simp
  have hlen : st₀.population.length = defaultGAConfig.popSize := by
    change (List.replicate 100 jorgensenSwapZModTwoIndividual).length = 100
    exact List.length_replicate
  have hbest : bestFitnessOf 5 2 3 st₀.population = targetFitness 36 10 5 2 3 := by
    have hmem : jorgensenSwapZModTwoIndividual ∈ st₀.population := by
      change jorgensenSwapZModTwoIndividual ∈ List.replicate 100 jorgensenSwapZModTwoIndividual
      exact List.mem_replicate.mpr ⟨by decide, rfl⟩
    have hle := fitness_le_bestFitnessOf 5 2 3 hmem
    rw [jorgensenSwapZModTwoIndividual_digraph, fitness_jorgensen36_eq] at hle
    exact le_antisymm
      (by obtain ⟨P, _, hfit⟩ := exists_mem_fitness_eq_bestFitnessOf 5 2 3 hne
          exact hfit ▸ fitness_le_targetFitness card_s3Prod P.loopless P.regular 5 2 3)
      hle
  obtain ⟨P, hP, hdsrg, haut⟩ := gaSearchSound_of_bestFitness card_s3Prod (by decide)
    hreach hlen hne hbest
  exact ⟨hreach, hbest.trans targetFitness_jorgensen36_val, P, hP,
    ⟨hdsrg, by decide, by decide⟩, haut, jorgensenAut72_injective⟩

end JorgensenSwapZModTwoSynthesis

end Papers.arxiv_2412_14787
