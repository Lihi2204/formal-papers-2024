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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# End-to-End Synthesis on Jørgensen's `(36, 10, 5, 2, 3)`-DSRG and `Digraph.dsrgSix`

Unified instantiation of the orbit-matrix framework (`Papers.arxiv_2412_14787.OrbitMatrices`)
and orbit-matrix genetic algorithm (`Papers.arxiv_2412_14787.GeneticConstruction`) on
`Digraph.dsrgSix` and Jørgensen's explicit `(36, 10, 5, 2, 3)` directed strongly regular graph
`jorgensenDSRG36` (`Papers.arxiv_2412_14787.ParameterFamilies`):

1. **Concrete Witnesses on `Digraph.dsrgSix`**: instantiation on `Digraph.dsrgSix` under
   `Digraph.dsrgSixZModThreeAction` ($\mathbb{Z}_3$) and `Digraph.dsrgSixZModTwoAction`
   ($\mathbb{Z}_2$), plus nontrivial GA search witness `dsrgSix_gaSearch_witness`.
2. **Fitness Attainability on `jorgensenDSRG36`**:
   `fitness jorgensenDSRG36 5 2 3 = targetFitness 36 10 5 2 3 = 3600`
   (`fitness_jorgensen36_eq`, `targetFitness_jorgensen36_val`).
3. **Uniform $\mathbb{Z}_3$ Orbit Partition (`12` orbits of length `3`)**: `jorgensenZModThreeAut`,
   equitable partition `jorgensenZModThreeEquitable`, characteristic polynomial divisibility
   `jorgensenZModThree_charpoly_dvd`, `IsRowOrbitMatrix` and `IsColOrbitMatrix` certificates
   `jorgensenZModThree_isOrbitMatrix`, genetic-algorithm individual `jorgensenZModThreeIndividual`,
   prime-order bit counts `jorgensenZModThree_bit_card`, and nontrivial bit mutation and
   gene-level crossover `jorgensenZModThree_mutation_crossover_witness`.
4. **Non-Uniform Coordinate-Swap $\mathbb{Z}_2$ Orbit Partition (`1^6 · 2^15`)**:
   `jorgensenSwapZModTwoAut`, equitable partition `jorgensenSwapZModTwoEquitable`,
   `jorgensenSwapZModTwo_charpoly_dvd`, `jorgensenSwapZModTwo_isOrbitMatrix`,
   `jorgensenSwapZModTwoIndividual`, fixed-bit invariance `jorgensenSwapZModTwo_fixedBit_witness`,
   and nontrivial end-to-end GA search soundness `jorgensen36_gaSearch_synthesis`.

## Main declarations

- `fitness_dsrgSix_eq`, `zmodTwoIdx`, `zmodTwoRep`, `dsrgSixZModTwoOrbitEquiv`,
  `dsrgSixZModTwoMatrix`, `dsrgSixZModTwo_aut`, `dsrgSixZModTwo_rowOrbitEq`,
  `dsrgSixZModTwoIndividual`, `dsrgSixZModTwoIndividual_digraph`,
  `dsrgSix_zmodTwo_fixedBit_and_mutation_witness`, `zmodThreeIdx`, `zmodThreeRep`,
  `dsrgSixZModThreeOrbitEquiv`, `dsrgSixZModThreeMatrix`, `dsrgSixZModThree_aut`,
  `dsrgSixZModThree_rowOrbitEq`, `dsrgSixZModThreeIndividual`, `dsrgSixZModThreeIndividual_digraph`,
  `dsrgSix_zmodThree_bit_card_witness`, `dsrgSix_gaSearch_witness`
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

- `main.tex`: synthesizes Sections 3, 4, 5, and 6 on `Digraph.dsrgSix` and Jørgensen's
  `(36, 10, 5, 2, 3)`-DSRG.

## Formalization Notes

None.
-/

public section

open Finset Function PaperLib
open scoped Matrix

namespace Papers.arxiv_2412_14787

private lemma ofFn_refl_eq_self {α : Type*} (L : List α) :
    (List.ofFn fun i : Fin L.length ↦ L[Equiv.refl _ i]) = L := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂; simp

private lemma gaSearch_oneStep_from_suboptimal {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {v k t l μ : ℕ}
    {M : Matrix (Fin b) (Fin b) ℕ} (hcard : Fintype.card V = v)
    (hparam : k ^ 2 = t + k * l + (v - k - 1) * μ)
    (P_target : OrbitIndividual G orb k M) {i j : Fin b} (B_alt : OrbitBit G orb i j (M i j))
    (P₀ : OrbitIndividual G orb k M) (hP₀ : P₀ = mutateBit P_target i j B_alt)
    (hne : P_target ≠ P₀) (hfit_lt : fitness P₀.digraph t l μ < targetFitness v k t l μ)
    (htarget_fit : fitness P_target.digraph t l μ = targetFitness v k t l μ) :
    let pop₀ := List.replicate defaultGAConfig.popSize P₀
    let st₀ := initialGAState t l μ pop₀
    ∃ st₁ : GAState G orb k M,
      st₀.bestFitness < targetFitness v k t l μ ∧
      GAReachable defaultGAConfig v t l μ st₀ st₁ ∧
      st₁.generation = 1 ∧
      bestFitnessOf t l μ st₁.population = targetFitness v k t l μ ∧
      P_target ∈ st₁.population ∧
      (P_target.digraph.IsDSRGWith v k t l μ ∧ P_target.digraph.IsAutAction G V) := by
  let pop₀ := List.replicate defaultGAConfig.popSize P₀
  let st₀ := initialGAState t l μ pop₀
  let B₀ := extractOrbitBit P_target i j
  let parentMut : StepMutationList orb M := [⟨i, j, B₀⟩]
  let stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M :=
    fun _ ↦ (parentMut, ∅, [], parentMut)
  have hrestore : mutateBit P₀ i j B₀ = P_target := by
    subst hP₀
    ext x y
    let i' := orb.symm (Quotient.mk'' x)
    let j' := orb.symm (Quotient.mk'' y)
    have hx' : x ∈ Digraph.orbitSet G V (orb i') := by
      rw [Digraph.mem_orbitSet_iff, orb.apply_symm_apply]
    have hy' : y ∈ Digraph.orbitSet G V (orb j') := by
      rw [Digraph.mem_orbitSet_iff, orb.apply_symm_apply]
    by_cases hij' : i' = i ∧ j' = j
    · rcases hij' with ⟨hi', hj'⟩
      have hx : x ∈ Digraph.orbitSet G V (orb i) := hi' ▸ hx'
      have hy : y ∈ Digraph.orbitSet G V (orb j) := hj' ▸ hy'
      rw [mutateBit_adj_eq_of_mem (mutateBit P_target i j B_alt) B₀ hx hy]
      change (x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) ∧
        P_target.digraph.Adj x y) ↔ P_target.digraph.Adj x y
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hy, h⟩⟩
    · rw [mutateBit_adj_eq_of_not_mem (mutateBit P_target i j B_alt) hij' B₀ hx' hy',
        mutateBit_adj_eq_of_not_mem P_target hij' B_alt hx' hy']
  have hlen₀ : st₀.population.length = defaultGAConfig.popSize := by
    rw [initialGAState_population, List.length_replicate]
  have hshuf : (List.ofFn fun idx : Fin st₀.population.length ↦ st₀.population[Equiv.refl _ idx]) =
      List.replicate (4 * 25) P₀ := by
    rw [ofFn_refl_eq_self, initialGAState_population]
    dsimp only [pop₀]; rw [defaultGAConfig_popSize]
  have hvalid : WorkOnPopValid st₀.population t l μ stepParams 0
      (List.ofFn fun idx : Fin st₀.population.length ↦ st₀.population[Equiv.refl _ idx]) := by
    rw [hshuf]
    refine workOnPopValid_replicate st₀.population t l μ P₀ parentMut ∅ [] parentMut ?_ 25 0
    have hnmem : P_target ∉ st₀.population := by
      intro hmem; rw [initialGAState_population] at hmem
      exact hne (List.mem_replicate.mp hmem).2
    have hpar_eq : applyBitMutations P₀ parentMut = P_target := by
      rw [applyBitMutations_singleton]; exact hrestore
    refine tournamentFourValid_const st₀.population t l μ P₀ parentMut ∅ [] parentMut
      ⟨by rw [hpar_eq]; exact hne, by rw [hpar_eq]; exact hnmem⟩ ?_ ?_
    · rw [hpar_eq, crossover_empty, applyBitMutations_nil]; exact hnmem
    · rw [hpar_eq, crossover_empty, hpar_eq]; exact hnmem
  have hbest0 : st₀.bestFitness < targetFitness v k t l μ := by
    have hle : st₀.bestFitness ≤ fitness P₀.digraph t l μ := by
      rw [initialGAState_bestFitness]
      have hne_pop : pop₀ ≠ [] := by
        dsimp only [pop₀]; rw [defaultGAConfig_popSize]
        exact List.ne_nil_of_length_pos (by rw [List.length_replicate]; decide)
      rcases exists_mem_fitness_eq_bestFitnessOf t l μ hne_pop with ⟨Q, hQ, hfitQ⟩
      have hQP : Q = P₀ := (List.mem_replicate.mp hQ).2
      rw [← hfitQ, hQP]
    exact lt_of_le_of_lt hle hfit_lt
  have hcnt := initialGAState_counters_lt_default t l μ pop₀
  have hreach : GAReachable defaultGAConfig v t l μ st₀
      (generationStep t l μ st₀ (Equiv.refl _) stepParams) :=
    GAReachable.gen (cfg := defaultGAConfig) (GAReachable.refl st₀) hbest0
      hcnt.1 hcnt.2.1 hcnt.2.2.1 hcnt.2.2.2 (Equiv.refl _) stepParams hvalid
  let st₁ := generationStep t l μ st₀ (Equiv.refl _) stepParams
  have hmem₁ : P_target ∈ st₁.population := by
    have hrep : List.replicate (4 * 25) P₀ = P₀ :: P₀ :: P₀ :: P₀ :: List.replicate 96 P₀ := by
      rw [show (4 * 25 : ℕ) = 4 + 96 from rfl, List.replicate_add]; rfl
    have hpop₁ : st₁.population = workOnPopulation t l μ stepParams 0
        (P₀ :: P₀ :: P₀ :: P₀ :: List.replicate 96 P₀) := by
      rw [show st₁ = generationStep t l μ st₀ (Equiv.refl _) stepParams from rfl,
        generationStep_population, hshuf, hrep]
    rw [hpop₁, workOnPopulation_cons_four]
    have h2 : tournamentFourStep t l μ ![P₀, P₀, P₀, P₀] parentMut ∅ [] parentMut 2 =
        P_target := by
      rw [tournamentFourStep_const_two, applyBitMutations_singleton, hrestore, crossover_empty,
        applyBitMutations_nil]
    dsimp only [stepParams]
    exact List.mem_append_left _
      (h2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbest₁ : bestFitnessOf t l μ st₁.population = targetFitness v k t l μ :=
    le_antisymm (by
      obtain ⟨Q, _, hQ⟩ := exists_mem_fitness_eq_bestFitnessOf t l μ (List.ne_nil_of_mem hmem₁)
      exact hQ ▸ fitness_le_targetFitness hcard Q.loopless Q.regular t l μ)
      (htarget_fit ▸ fitness_le_bestFitnessOf t l μ hmem₁)
  exact ⟨st₁, hbest0, hreach, rfl, hbest₁, hmem₁,
    (gaSearchSound hcard hparam hreach hlen₀).2.2 P_target hmem₁ htarget_fit⟩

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
@[expose] def jorgensenZModThreeAut :
    AutAction (Multiplicative (ZMod 3)) S3Prod jorgensenDSRG36 where
  mulAction := jorgensenZModThreeAction
  isAut := isAutAction_jorgensenZModThree

/-- Equitable partition of `jorgensenDSRG36` into `12` orbits of size `3` under
`jorgensenZModThreeAut`. -/
noncomputable def jorgensenZModThreeEquitable : EquitablePartition S3Prod (Fin 12) :=
  jorgensenZModThreeAut.equitablePartition jorgensenZModThreeOrbitEquiv

/-- `12 × 12` row orbit matrix of `jorgensenDSRG36` under `jorgensenZModThreeAut`. -/
@[expose] noncomputable def jorgensenZModThreeRowMat : Matrix (Fin 12) (Fin 12) ℕ :=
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
@[expose] noncomputable def jorgensenZModThreeIndividual :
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
  { rel := {p : S3Prod × S3Prod | (p.1, h • p.2) ∈ B.rel}
    support_left := fun x _ hxy ↦ B.support_left x _ hxy
    support_right := fun x y hxy ↦
      (Digraph.smul_mem_orbitSet_iff h).mp (B.support_right x _ hxy)
    irrefl_of_eq := fun eq_ij ↦ absurd eq_ij hij
    smul_iff := fun g x y ↦ by
      change (g • x, h • (g • y)) ∈ B.rel ↔ (x, h • y) ∈ B.rel
      rw [smul_comm]; exact B.smul_iff g x _
    row_ncard := fun x hx ↦ by
      have himg : {y ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
          (jorgensenZModThreeOrbitEquiv j) | (x, h • y) ∈ B.rel} =
          (fun z : S3Prod ↦ h⁻¹ • z) ''
            {z ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
              (jorgensenZModThreeOrbitEquiv j) | (x, z) ∈ B.rel} := by
        ext y
        simp only [Set.mem_sep_iff, Set.mem_image]
        refine ⟨fun ⟨hy, hrel⟩ ↦ ⟨h • y, ⟨(Digraph.smul_mem_orbitSet_iff h).mpr hy, hrel⟩,
          inv_smul_smul h y⟩, ?_⟩
        rintro ⟨z, ⟨hz, hrel⟩, rfl⟩
        exact ⟨(Digraph.smul_mem_orbitSet_iff h⁻¹).mpr hz, by simpa using hrel⟩
      change {y ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
          (jorgensenZModThreeOrbitEquiv j) | (x, h • y) ∈ B.rel}.ncard = m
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
@[expose] def jorgensenSwapZModTwoAut :
    AutAction (Multiplicative (ZMod 2)) S3Prod jorgensenDSRG36 where
  mulAction := jorgensenSwapZModTwoAction
  isAut := isAutAction_jorgensenSwapZModTwo

/-- Equitable partition of `jorgensenDSRG36` into `21` orbits (`6` fixed points and `15` pairs)
under `jorgensenSwapZModTwoAut`. -/
noncomputable def jorgensenSwapZModTwoEquitable : EquitablePartition S3Prod (Fin 21) :=
  jorgensenSwapZModTwoAut.equitablePartition jorgensenSwapZModTwoOrbitEquiv

/-- `21 × 21` row orbit matrix of `jorgensenDSRG36` under `jorgensenSwapZModTwoAut`. -/
@[expose] noncomputable def jorgensenSwapZModTwoRowMat : Matrix (Fin 21) (Fin 21) ℕ :=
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
@[expose] noncomputable def jorgensenSwapZModTwoIndividual :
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
    isFixedBit_of_eq_orbitLen (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv (by decide)
      (hrow012.trans (ncard_orbitSet_jorgensenSwapZModTwo_offDiag 12 (by omega)).symm)
  exact ⟨hfix, fun B₀₁₂ ↦ mutateBit_eq_of_isFixedBit jorgensenSwapZModTwoIndividual hfix B₀₁₂⟩

/-- End-to-end GA search soundness synthesis on `jorgensenDSRG36`: initializing `defaultGAConfig`
(`popSize = 100`) with a suboptimal `OrbitIndividual` `P₀` (`fitness < 3600`) and executing one
nontrivial `GAReachable.gen` step reaches `st₁` (`generation = 1`) attaining `3600 =
targetFitness 36 10 5 2 3`, from which `gaSearchSound_of_bestFitness` recovers a proper
`(36, 10, 5, 2, 3)`-DSRG invariant under the coordinate-swap `Z_2` action together with the
full `72`-element `(S_3 × S_3) : Z_2` symmetry family and parameter admissibility. -/
theorem jorgensen36_gaSearch_synthesis :
    IsAdmissibleProperDSRGParams 36 10 5 2 3 ∧
    ∃ (P₀ : OrbitIndividual (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv 10
        jorgensenSwapZModTwoRowMat),
      let pop₀ := List.replicate defaultGAConfig.popSize P₀
      let st₀ := initialGAState 5 2 3 pop₀
      ∃ st₁ : GAState (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv 10
          jorgensenSwapZModTwoRowMat,
        st₀.bestFitness < 3600 ∧
        GAReachable defaultGAConfig 36 5 2 3 st₀ st₁ ∧
        st₁.generation = 1 ∧
        bestFitnessOf 5 2 3 st₁.population = 3600 ∧
        ∃ P ∈ st₁.population,
          P.digraph.IsProperDSRGWith 36 10 5 2 3 ∧
          P.digraph.IsAutAction (Multiplicative (ZMod 2)) S3Prod ∧
          Function.Injective (fun x : S3Prod × ZMod 2 ↦ jorgensenAut72 x.1 x.2) := by
  let x₀ : S3Prod := (1, t0)
  let x₀' : S3Prod := (t0, 1)
  let y₀ : S3Prod := (1, t1)
  let y₀' : S3Prod := (t1, 1)
  let i₀ : Fin 21 := swapOrbitIndex x₀
  let j₀ : Fin 21 := swapOrbitIndex y₀
  have hij : i₀ ≠ j₀ := by decide
  have hrow_eq : jorgensenSwapZModTwoRowMat i₀ j₀ = 1 := by
    change Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
      (jorgensenSwapZModTwoOrbitEquiv i₀) (jorgensenSwapZModTwoOrbitEquiv j₀) = 1
    rw [rowOrbitMatrix_jorgensenSwapZModTwo_apply i₀ j₀]
    decide
  let B_flip : OrbitBit (Multiplicative (ZMod 2)) jorgensenSwapZModTwoOrbitEquiv i₀ j₀
      (jorgensenSwapZModTwoRowMat i₀ j₀) :=
    { rel := {(x₀, y₀), (x₀', y₀')}
      support_left := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          rw [Digraph.mem_orbitSet_iff, ← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply
            (Quotient.mk'' _), jorgensenSwapZModTwoOrbitEquiv_symm_mk]
        exact congrArg jorgensenSwapZModTwoOrbitEquiv (by decide)
      support_right := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          rw [Digraph.mem_orbitSet_iff, ← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply
            (Quotient.mk'' _), jorgensenSwapZModTwoOrbitEquiv_symm_mk]
        exact congrArg jorgensenSwapZModTwoOrbitEquiv (by decide)
      irrefl_of_eq := fun h ↦ absurd h hij
      smul_iff := fun g a b ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have hpair : ∀ p q r s : S3Prod, (p, q) = (r, s) ↔ p = r ∧ q = s :=
          fun _ _ _ _ ↦ Prod.ext_iff
        simp only [hpair]
        have hsmul : ∀ z : S3Prod, g • z = jorgensenSwapZModTwoAction.smul g z := fun _ ↦ rfl
        have hswap_eq : ∀ u v : S3Prod, jorgensenSwapIso u = v ↔ u = jorgensenSwapIso v := by
          rintro ⟨u1, u2⟩ ⟨v1, v2⟩; simp [jorgensenSwapIso_apply, Prod.ext_iff, and_comm]
        have hx1 : jorgensenSwapIso x₀ = x₀' := rfl
        have hx2 : jorgensenSwapIso x₀' = x₀ := rfl
        have hy1 : jorgensenSwapIso y₀ = y₀' := rfl
        have hy2 : jorgensenSwapIso y₀' = y₀ := rfl
        simp only [hsmul]
        by_cases hg : g.toAdd = 0
        · simp [jorgensenSwapZModTwoAction_smul, hg]
        · simp only [jorgensenSwapZModTwoAction_smul, hg, ↓reduceIte, hswap_eq,
            hx1, hx2, hy1, hy2]
          exact or_comm
      row_ncard := fun a ha ↦ by
        have hidx : swapOrbitIndex a = i₀ := by
          simpa [jorgensenSwapZModTwoOrbitEquiv_symm_mk] using orbitIdx_of_mem
            jorgensenSwapZModTwoOrbitEquiv ha
        have hmem_orb : ∀ b, b ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
            (jorgensenSwapZModTwoOrbitEquiv j₀) ↔ swapOrbitIndex b = j₀ := fun b ↦ by
          rw [Digraph.mem_orbitSet_iff, ← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply
            (Quotient.mk'' b), jorgensenSwapZModTwoOrbitEquiv.injective.eq_iff,
            jorgensenSwapZModTwoOrbitEquiv_symm_mk]
        rw [hrow_eq]; clear ha
        rcases (by revert a hidx; decide : a = x₀ ∨ a = x₀') with rfl | rfl
        · exact (congrArg Set.ncard (Set.ext fun b ↦ by
            simp only [hmem_orb, Set.mem_singleton_iff]
            revert b; decide)).trans (Set.ncard_singleton y₀)
        · exact (congrArg Set.ncard (Set.ext fun b ↦ by
            simp only [hmem_orb, Set.mem_singleton_iff]
            revert b; decide)).trans (Set.ncard_singleton y₀') }
  let P₀ := mutateBit jorgensenSwapZModTwoIndividual i₀ j₀ B_flip
  have hx0 : x₀ ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
      (jorgensenSwapZModTwoOrbitEquiv i₀) := by
    rw [Digraph.mem_orbitSet_iff, ← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply
      (Quotient.mk'' x₀), jorgensenSwapZModTwoOrbitEquiv_symm_mk]
  have hy0 : y₀ ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
      (jorgensenSwapZModTwoOrbitEquiv j₀) := by
    rw [Digraph.mem_orbitSet_iff, ← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply
      (Quotient.mk'' y₀), jorgensenSwapZModTwoOrbitEquiv_symm_mk]
  have hy0' : y₀' ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
      (jorgensenSwapZModTwoOrbitEquiv j₀) := by
    rw [Digraph.mem_orbitSet_iff, ← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply
      (Quotient.mk'' y₀'), jorgensenSwapZModTwoOrbitEquiv_symm_mk]
    exact congrArg jorgensenSwapZModTwoOrbitEquiv (by decide)
  have hne_P : jorgensenSwapZModTwoIndividual ≠ P₀ := by
    intro heq
    have hadj : P₀.digraph.Adj x₀ y₀ :=
      (mutateBit_adj_eq_of_mem jorgensenSwapZModTwoIndividual B_flip hx0 hy0).mpr (Or.inl rfl)
    rw [← heq, jorgensenSwapZModTwoIndividual_digraph] at hadj
    exact absurd hadj (by decide)
  have hfit0_lt : fitness P₀.digraph 5 2 3 < targetFitness 36 10 5 2 3 := by
    refine lt_of_le_of_ne
      (fitness_le_targetFitness card_s3Prod P₀.loopless P₀.regular 5 2 3) ?_
    intro hfit
    have hdsrg := (isDSRGWith_iff_fitness_eq card_s3Prod P₀.loopless P₀.regular
      (by decide)).mpr hfit
    have hsub : P₀.digraph.outNeighborSet x₀ ∩ P₀.digraph.inNeighborSet x₀ ⊂
        jorgensenDSRG36.outNeighborSet x₀ ∩ jorgensenDSRG36.inNeighborSet x₀ := by
      refine ⟨fun z ⟨hz_out, hz_in⟩ ↦ ?_, fun hsubBA ↦ ?_⟩
      · let kz := jorgensenSwapZModTwoOrbitEquiv.symm (Quotient.mk'' z)
        have hkz : z ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
            (jorgensenSwapZModTwoOrbitEquiv kz) := by
          rw [Digraph.mem_orbitSet_iff, jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply]
        have hadj_in : jorgensenDSRG36.Adj z x₀ :=
          (mutateBit_adj_eq_of_not_mem jorgensenSwapZModTwoIndividual (fun h ↦ hij h.2)
            B_flip hkz hx0).mp hz_in
        refine ⟨?_, hadj_in⟩
        by_cases hkj : kz = j₀
        · have hzj : z ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
              (jorgensenSwapZModTwoOrbitEquiv j₀) := hkj ▸ hkz
          have hrel : (x₀, z) ∈ B_flip.rel :=
            (mutateBit_adj_eq_of_mem jorgensenSwapZModTwoIndividual B_flip hx0 hzj).mp hz_out
          rcases hrel with h1 | h1
          · have hzy : z = y₀ := congrArg Prod.snd h1
            rw [hzy] at hadj_in
            exact absurd hadj_in (by decide)
          · have hfst : x₀ = x₀' := congrArg Prod.fst h1
            exact absurd hfst (by decide)
        · exact (mutateBit_adj_eq_of_not_mem jorgensenSwapZModTwoIndividual
            (fun h ↦ hkj h.2) B_flip hx0 hkz).mp hz_out
      · have hy0'_in : y₀' ∈ jorgensenDSRG36.outNeighborSet x₀ ∩
            jorgensenDSRG36.inNeighborSet x₀ :=
          ⟨Digraph.mem_outNeighborSet_iff.mpr (by decide),
            Digraph.mem_inNeighborSet_iff.mpr (by decide)⟩
        have hrel : (x₀, y₀') ∈ B_flip.rel :=
          (mutateBit_adj_eq_of_mem jorgensenSwapZModTwoIndividual B_flip hx0 hy0').mp
            (hsubBA hy0'_in).1
        rcases hrel with h1 | h1
        · exact absurd (congrArg Prod.snd h1) (by decide)
        · exact absurd (congrArg Prod.fst h1) (by decide)
    have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
    rw [hdsrg.ncard_inter_self x₀, isDSRGWith_jorgensen36.ncard_inter_self x₀] at hlt
    exact lt_irrefl 5 hlt
  obtain ⟨st₁, hbest0, hreach, hgen, hbest1, hmem1, hdsrg, _⟩ :=
    gaSearch_oneStep_from_suboptimal card_s3Prod (by decide)
      jorgensenSwapZModTwoIndividual B_flip P₀ rfl hne_P hfit0_lt
      (jorgensenSwapZModTwoIndividual_digraph ▸ fitness_jorgensen36_eq)
  exact ⟨admissible_dsrg_36_10_5_2_3, P₀, st₁, targetFitness_jorgensen36_val ▸ hbest0, hreach,
    hgen, hbest1.trans targetFitness_jorgensen36_val, jorgensenSwapZModTwoIndividual, hmem1,
    ⟨hdsrg, by decide, by decide⟩, isAutAction_jorgensenSwapZModTwo, jorgensenAut72_injective⟩

end JorgensenSwapZModTwoSynthesis

/-! ### 4. Concrete Witnesses on `Digraph.dsrgSix` -/

section DSRGSixWitnesses

private instance : DecidableRel Digraph.dsrgSix.Adj :=
  fun u v ↦ by rw [Digraph.dsrgSix_adj]; infer_instance

/-- Verification that `Digraph.dsrgSix` attains `targetFitness 6 2 1 0 1 = 36`. -/
theorem fitness_dsrgSix_eq : fitness Digraph.dsrgSix 1 0 1 = targetFitness 6 2 1 0 1 :=
  (isDSRGWith_iff_fitness_eq rfl
    Digraph.isProperDSRGWith_dsrgSix.isDSRGWith.isLoopless
    Digraph.isProperDSRGWith_dsrgSix.isDSRGWith.isRegularOfDegree
    (by decide)).mp Digraph.isProperDSRGWith_dsrgSix.isDSRGWith

private lemma rowOrbitMatrix_eq_card_filter {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (rep : Fin b → V) (idx : V → Fin b)
    (hrep : ∀ i, rep i ∈ Digraph.orbitSet G V (orb i))
    (hidx : ∀ i y, y ∈ Digraph.orbitSet G V (orb i) ↔ idx y = i)
    {D : Digraph V} [DecidableRel D.Adj] (hAut : D.IsAutAction G V) (i j : Fin b) :
    Digraph.rowOrbitMatrix G D (orb i) (orb j) = #{y : V | D.Adj (rep i) y ∧ idx y = j} := by
  have hset : D.outNeighborSet (rep i) ∩ Digraph.orbitSet G V (orb j) =
      ((Finset.univ.filter fun y : V ↦ D.Adj (rep i) y ∧ idx y = j : Finset V) : Set V) := by
    ext y; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, hidx, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hAut.rowOrbitMatrix_apply (hrep i) (orb j), hset, Set.ncard_coe_finset]

private lemma ncard_orbitSet_eq_finset {G V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i : Fin b) (S : Finset V)
    (h : ∀ x, x ∈ Digraph.orbitSet G V (orb i) ↔ x ∈ S) :
    (Digraph.orbitSet G V (orb i)).ncard = S.card := by
  rw [(Set.ext h : Digraph.orbitSet G V (orb i) = (S : Set V)), Set.ncard_coe_finset]

section ZModTwoWitness
attribute [local instance] Digraph.dsrgSixZModTwoAction

/-- Orbit index map `Fin 6 → Fin 3` for `Digraph.dsrgSixZModTwoAction`. -/
def zmodTwoIdx (x : Fin 6) : Fin 3 :=
  match x with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 1
/-- Orbit representative map `Fin 3 → Fin 6` for `Digraph.dsrgSixZModTwoAction`. -/
def zmodTwoRep (i : Fin 3) : Fin 6 := match i with | 0 => 0 | 1 => 1 | 2 => 2

/-- Orbit equivalence `Fin 3 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6)`
for `Digraph.dsrgSixZModTwoAction` with orbits `{0, 3}`, `{1, 5}`, `{2, 4}`. -/
def dsrgSixZModTwoOrbitEquiv :
    Fin 3 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6) where
  toFun i := Quotient.mk'' (zmodTwoRep i)
  invFun ω := Quotient.liftOn' ω zmodTwoIdx
    (fun a b hab ↦ by rcases hab with ⟨g, rfl⟩; revert g b; decide)
  left_inv i := by revert i; decide
  right_inv ω := Quotient.inductionOn' ω fun x ↦ Quotient.sound' (by
    change ∃ g : Multiplicative (ZMod 2), g • x = zmodTwoRep (zmodTwoIdx x); revert x; decide)

private lemma mem_orbitSet_zmodTwo_iff (i : Fin 3) (y : Fin 6) :
    y ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6)
      (dsrgSixZModTwoOrbitEquiv i) ↔ zmodTwoIdx y = i := by
  rw [Digraph.mem_orbitSet_iff, ← dsrgSixZModTwoOrbitEquiv.apply_symm_apply (Quotient.mk'' y),
    dsrgSixZModTwoOrbitEquiv.injective.eq_iff]; rfl

/-- Row orbit matrix of `Digraph.dsrgSix` under `Digraph.dsrgSixZModTwoAction`. -/
def dsrgSixZModTwoMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 1, 0], ![0, 0, 2], ![1, 1, 0]]

/-- Automorphism action verification for `Digraph.dsrgSix` under `Digraph.dsrgSixZModTwoAction`. -/
theorem dsrgSixZModTwo_aut : Digraph.dsrgSix.IsAutAction (Multiplicative (ZMod 2)) (Fin 6) := by
  intro g u v; revert g u v; decide

/-- Row orbit matrix verification for `Digraph.dsrgSix` under `Digraph.dsrgSixZModTwoAction`. -/
theorem dsrgSixZModTwo_rowOrbitEq :
    ∀ i j : Fin 3,
      Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) Digraph.dsrgSix
        (dsrgSixZModTwoOrbitEquiv i) (dsrgSixZModTwoOrbitEquiv j) =
      dsrgSixZModTwoMatrix i j := by
  intro i j; rw [rowOrbitMatrix_eq_card_filter dsrgSixZModTwoOrbitEquiv zmodTwoRep zmodTwoIdx
    (fun _ ↦ rfl) mem_orbitSet_zmodTwo_iff dsrgSixZModTwo_aut]
  fin_cases i <;> fin_cases j <;>
    simp only [Digraph.dsrgSix_adj, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      dsrgSixZModTwoMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;>
    decide

/-- Concrete `OrbitIndividual` for `Digraph.dsrgSix` under `Digraph.dsrgSixZModTwoAction`. -/
@[expose] noncomputable def dsrgSixZModTwoIndividual :
    OrbitIndividual (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv 2 dsrgSixZModTwoMatrix :=
  { digraph := Digraph.dsrgSix, loopless := Digraph.isProperDSRGWith_dsrgSix.isDSRGWith.isLoopless
    regular := Digraph.isProperDSRGWith_dsrgSix.isDSRGWith.isRegularOfDegree
    autAction := dsrgSixZModTwo_aut, rowOrbitEq := dsrgSixZModTwo_rowOrbitEq }

/-- Underlying digraph of `dsrgSixZModTwoIndividual`. -/
@[simp] theorem dsrgSixZModTwoIndividual_digraph :
    dsrgSixZModTwoIndividual.digraph = Digraph.dsrgSix := rfl

/-- Fixed-bit, bit-mutation, and gene-crossover witness on `Digraph.dsrgSix` under
`Multiplicative (ZMod 2)`: bit `(1, 2)` is fixed (so mutating it returns `dsrgSixZModTwoIndividual`
unchanged), while mutating non-fixed bit `(0, 1)` produces a distinct valid `OrbitIndividual`,
and `crossover` produces valid recombined `OrbitIndividual`s. -/
theorem dsrgSix_zmodTwo_fixedBit_and_mutation_witness :
    IsFixedBit (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv 1 2
      (dsrgSixZModTwoMatrix 1 2) ∧
    ∃ (B₁₂ : OrbitBit (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv 1 2
        (dsrgSixZModTwoMatrix 1 2))
      (B₀₁ : OrbitBit (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv 0 1
        (dsrgSixZModTwoMatrix 0 1)),
      mutateBit dsrgSixZModTwoIndividual 1 2 B₁₂ = dsrgSixZModTwoIndividual ∧
      mutateBit dsrgSixZModTwoIndividual 0 1 B₀₁ ≠ dsrgSixZModTwoIndividual ∧
      (crossover dsrgSixZModTwoIndividual
        (mutateBit dsrgSixZModTwoIndividual 0 1 B₀₁) {0}).1.digraph.IsRegularOfDegree 2 := by
  have hfix12 : IsFixedBit (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv 1 2
      (dsrgSixZModTwoMatrix 1 2) :=
    isFixedBit_of_eq_orbitLen (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv (by decide)
      (by rw [ncard_orbitSet_eq_finset dsrgSixZModTwoOrbitEquiv 2 {2, 4} fun x ↦ by
        rw [mem_orbitSet_zmodTwo_iff]; revert x; decide]; decide)
  let B₁₂ := extractOrbitBit dsrgSixZModTwoIndividual 1 2
  let B₀₁ : OrbitBit (Multiplicative (ZMod 2)) dsrgSixZModTwoOrbitEquiv 0 1
      (dsrgSixZModTwoMatrix 0 1) :=
    { rel := {(0, 5), (3, 1)}
      support_left := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [mem_orbitSet_zmodTwo_iff] <;> decide
      support_right := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [mem_orbitSet_zmodTwo_iff] <;> decide
      irrefl_of_eq := fun h ↦ absurd h (by decide), smul_iff := fun g x y ↦ by revert g x y; decide
      row_ncard := fun x hx ↦ by
        rw [mem_orbitSet_zmodTwo_iff] at hx
        rcases (by revert x hx; decide : x = 0 ∨ x = 3) with rfl | rfl
        · exact (congrArg Set.ncard (Set.ext fun y ↦ by
            simp only [mem_orbitSet_zmodTwo_iff, Set.mem_singleton_iff]; revert y; decide)).trans
            (Set.ncard_singleton 5)
        · exact (congrArg Set.ncard (Set.ext fun y ↦ by
            simp only [mem_orbitSet_zmodTwo_iff, Set.mem_singleton_iff]; revert y; decide)).trans
            (Set.ncard_singleton 1) }
  refine ⟨hfix12, B₁₂, B₀₁, mutateBit_eq_of_isFixedBit dsrgSixZModTwoIndividual hfix12 B₁₂, ?_,
    (crossover dsrgSixZModTwoIndividual (mutateBit dsrgSixZModTwoIndividual 0 1 B₀₁)
      {0}).1.regular⟩
  intro heq
  have hadj : (mutateBit dsrgSixZModTwoIndividual 0 1 B₀₁).digraph.Adj 0 5 := by
    rw [mutateBit_adj_eq_of_mem dsrgSixZModTwoIndividual B₀₁
      ((mem_orbitSet_zmodTwo_iff 0 0).mpr rfl) ((mem_orbitSet_zmodTwo_iff 1 5).mpr rfl)]
    exact Or.inl rfl
  rw [heq, dsrgSixZModTwoIndividual_digraph] at hadj; exact absurd hadj (by decide)
end ZModTwoWitness

section ZModThreeWitness
attribute [local instance] Digraph.dsrgSixZModThreeAction

/-- Orbit index map `Fin 6 → Fin 2` for `Digraph.dsrgSixZModThreeAction`. -/
def zmodThreeIdx (x : Fin 6) : Fin 2 := if x.val < 3 then 0 else 1
/-- Orbit representative map `Fin 2 → Fin 6` for `Digraph.dsrgSixZModThreeAction`. -/
def zmodThreeRep (i : Fin 2) : Fin 6 := if i = 0 then 0 else 3

/-- Orbit equivalence `Fin 2 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 6)`
for `Digraph.dsrgSixZModThreeAction` with orbits `{0, 1, 2}` and `{3, 4, 5}`. -/
def dsrgSixZModThreeOrbitEquiv :
    Fin 2 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 6) where
  toFun i := Quotient.mk'' (zmodThreeRep i)
  invFun ω := Quotient.liftOn' ω zmodThreeIdx
    (fun a b hab ↦ by rcases hab with ⟨g, rfl⟩; revert g b; decide)
  left_inv i := by revert i; decide
  right_inv ω := Quotient.inductionOn' ω fun x ↦ Quotient.sound' (by
    change ∃ g : Multiplicative (ZMod 3), g • x = zmodThreeRep (zmodThreeIdx x); revert x; decide)

private lemma mem_orbitSet_zmodThree_iff (i : Fin 2) (y : Fin 6) :
    y ∈ Digraph.orbitSet (Multiplicative (ZMod 3)) (Fin 6)
      (dsrgSixZModThreeOrbitEquiv i) ↔ zmodThreeIdx y = i := by
  rw [Digraph.mem_orbitSet_iff, ← dsrgSixZModThreeOrbitEquiv.apply_symm_apply (Quotient.mk'' y),
    dsrgSixZModThreeOrbitEquiv.injective.eq_iff]; rfl

/-- Row orbit matrix of `Digraph.dsrgSix` under `Digraph.dsrgSixZModThreeAction`. -/
def dsrgSixZModThreeMatrix : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![1, 1], ![1, 1]]

/-- Automorphism verification for `Digraph.dsrgSix` under `Digraph.dsrgSixZModThreeAction`. -/
theorem dsrgSixZModThree_aut :
    Digraph.dsrgSix.IsAutAction (Multiplicative (ZMod 3)) (Fin 6) := by
  intro g u v; revert g u v; decide

/-- Row orbit matrix verification for `Digraph.dsrgSix` under `Digraph.dsrgSixZModThreeAction`. -/
theorem dsrgSixZModThree_rowOrbitEq :
    ∀ i j : Fin 2,
      Digraph.rowOrbitMatrix (Multiplicative (ZMod 3)) Digraph.dsrgSix
        (dsrgSixZModThreeOrbitEquiv i) (dsrgSixZModThreeOrbitEquiv j) =
      dsrgSixZModThreeMatrix i j := by
  intro i j; rw [rowOrbitMatrix_eq_card_filter dsrgSixZModThreeOrbitEquiv zmodThreeRep zmodThreeIdx
    (fun _ ↦ rfl) mem_orbitSet_zmodThree_iff dsrgSixZModThree_aut]
  fin_cases i <;> fin_cases j <;>
    simp only [Digraph.dsrgSix_adj, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      dsrgSixZModThreeMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    decide

/-- Concrete `OrbitIndividual` for `Digraph.dsrgSix` under `Digraph.dsrgSixZModThreeAction`. -/
@[expose] noncomputable def dsrgSixZModThreeIndividual :
    OrbitIndividual (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv 2 dsrgSixZModThreeMatrix :=
  { digraph := Digraph.dsrgSix, loopless := Digraph.isProperDSRGWith_dsrgSix.isDSRGWith.isLoopless
    regular := Digraph.isProperDSRGWith_dsrgSix.isDSRGWith.isRegularOfDegree
    autAction := dsrgSixZModThree_aut, rowOrbitEq := dsrgSixZModThree_rowOrbitEq }

/-- Underlying digraph of `dsrgSixZModThreeIndividual`. -/
@[simp] theorem dsrgSixZModThreeIndividual_digraph :
    dsrgSixZModThreeIndividual.digraph = Digraph.dsrgSix := rfl

/-- Prime-order `OrbitBit` enumeration witness on `Digraph.dsrgSix` under
`Multiplicative (ZMod 3)` (`p = 3`, orbit sizes `3`): off-diagonal bits have `3.choose 1 = 3`
realizations and diagonal bits have `(3 - 1).choose 1 = 2` realizations. -/
theorem dsrgSix_zmodThree_bit_card_witness :
    Fintype.card (OrbitBit (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv 0 1 1) = 3 ∧
    Fintype.card (OrbitBit (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv 0 0 1) = 2 := by
  have horb0 : (Digraph.orbitSet (Multiplicative (ZMod 3)) (Fin 6)
      (dsrgSixZModThreeOrbitEquiv 0)).ncard = 3 :=
    (ncard_orbitSet_eq_finset dsrgSixZModThreeOrbitEquiv 0 {0, 1, 2}
      (fun x ↦ by rw [mem_orbitSet_zmodThree_iff]; revert x; decide)).trans (by decide)
  have horb1 : (Digraph.orbitSet (Multiplicative (ZMod 3)) (Fin 6)
      (dsrgSixZModThreeOrbitEquiv 1)).ncard = 3 :=
    (ncard_orbitSet_eq_finset dsrgSixZModThreeOrbitEquiv 1 {3, 4, 5}
      (fun x ↦ by rw [mem_orbitSet_zmodThree_iff]; revert x; decide)).trans (by decide)
  exact ⟨(card_orbitBit_of_prime_ne (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv
      (by decide : Fintype.card (Multiplicative (ZMod 3)) = 3)
      (by decide : (0 : Fin 2) ≠ 1) (by omega) 1).trans (by rw [horb1]; rfl),
    (card_orbitBit_of_prime_self (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv
      (by decide : Fintype.card (Multiplicative (ZMod 3)) = 3)
      (i := 0) (by omega) 1).trans (by rw [horb0]; rfl)⟩

/-- Nontrivial GA search soundness witness on `Digraph.dsrgSix` with `defaultGAConfig`:
starting from a suboptimal `OrbitIndividual` (`fitness < 36`), a single `GAReachable.gen` step
recovers `Digraph.dsrgSix` at `targetFitness 6 2 1 0 1 = 36`. -/
theorem dsrgSix_gaSearch_witness :
    ∃ (P₀ : OrbitIndividual (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv 2
        dsrgSixZModThreeMatrix),
      let pop₀ := List.replicate defaultGAConfig.popSize P₀
      let st₀ := initialGAState 1 0 1 pop₀
      ∃ st₁ : GAState (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv 2
          dsrgSixZModThreeMatrix,
        st₀.bestFitness < targetFitness 6 2 1 0 1 ∧
        GAReachable defaultGAConfig 6 1 0 1 st₀ st₁ ∧
        st₁.generation = 1 ∧
        bestFitnessOf 1 0 1 st₁.population = targetFitness 6 2 1 0 1 ∧
        ∃ P ∈ st₁.population, P.digraph.IsDSRGWith 6 2 1 0 1 ∧
          P.digraph.IsAutAction (Multiplicative (ZMod 3)) (Fin 6) := by
  let B_alt : OrbitBit (Multiplicative (ZMod 3)) dsrgSixZModThreeOrbitEquiv 0 1
      (dsrgSixZModThreeMatrix 0 1) :=
    { rel := {(0, 4), (1, 5), (2, 3)}
      support_left := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          rw [mem_orbitSet_zmodThree_iff] <;> decide
      support_right := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          rw [mem_orbitSet_zmodThree_iff] <;> decide
      irrefl_of_eq := fun h ↦ absurd h (by decide), smul_iff := fun g x y ↦ by revert g x y; decide
      row_ncard := fun x hx ↦ by
        rw [mem_orbitSet_zmodThree_iff] at hx
        rcases (by revert x hx; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
        · exact (congrArg Set.ncard (Set.ext fun y ↦ by
            simp only [mem_orbitSet_zmodThree_iff, Set.mem_singleton_iff]; revert y; decide)).trans
            (Set.ncard_singleton 4)
        · exact (congrArg Set.ncard (Set.ext fun y ↦ by
            simp only [mem_orbitSet_zmodThree_iff, Set.mem_singleton_iff]; revert y; decide)).trans
            (Set.ncard_singleton 5)
        · exact (congrArg Set.ncard (Set.ext fun y ↦ by
            simp only [mem_orbitSet_zmodThree_iff, Set.mem_singleton_iff]; revert y; decide)).trans
            (Set.ncard_singleton 3) }
  let P₀ := mutateBit dsrgSixZModThreeIndividual 0 1 B_alt
  have hne_P : dsrgSixZModThreeIndividual ≠ P₀ := by
    intro heq
    have hadj : P₀.digraph.Adj 0 4 := by
      rw [mutateBit_adj_eq_of_mem dsrgSixZModThreeIndividual B_alt
        ((mem_orbitSet_zmodThree_iff 0 0).mpr rfl) ((mem_orbitSet_zmodThree_iff 1 4).mpr rfl)]
      exact Or.inl rfl
    rw [← heq, dsrgSixZModThreeIndividual_digraph] at hadj; exact absurd hadj (by decide)
  let p0Adj (a b : Fin 6) : Bool :=
    if zmodThreeIdx a = 0 ∧ zmodThreeIdx b = 1 then
      (a == 0 && b == 4) || (a == 1 && b == 5) || (a == 2 && b == 3)
    else decide (Digraph.dsrgSix.Adj a b)
  have hp0Adj : ∀ a b : Fin 6, P₀.digraph.Adj a b ↔ p0Adj a b = true := fun a b ↦ by
    change (if zmodThreeIdx a = 0 ∧ zmodThreeIdx b = 1 then
      (a, b) = (0, 4) ∨ (a, b) = (1, 5) ∨ (a, b) = (2, 3)
      else Digraph.dsrgSix.Adj a b) ↔ p0Adj a b = true
    dsimp only [p0Adj]
    split_ifs
    · simp only [Prod.ext_iff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto
    · exact decide_eq_true_iff.symm
  have hfit0_lt : fitness P₀.digraph 1 0 1 < targetFitness 6 2 1 0 1 := by
    refine lt_of_le_of_ne (fitness_le_targetFitness rfl P₀.loopless P₀.regular 1 0 1) ?_
    intro hfit
    have hdsrg := (isDSRGWith_iff_fitness_eq rfl P₀.loopless P₀.regular (by decide)).mpr hfit
    have hself := hdsrg.ncard_inter_self 0
    have hcard : (P₀.digraph.outNeighborSet 0 ∩ P₀.digraph.inNeighborSet 0).ncard =
        (Finset.univ.filter fun z : Fin 6 ↦ p0Adj 0 z && p0Adj z 0).card := by
      rw [← Set.ncard_coe_finset]
      refine congrArg Set.ncard (Set.ext fun z ↦ ?_)
      simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Digraph.mem_inNeighborSet_iff,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hp0Adj, Bool.and_eq_true]
    rw [hcard] at hself
    have hcount : (Finset.univ.filter fun z : Fin 6 ↦ p0Adj 0 z && p0Adj z 0).card = 0 := by
      decide
    omega
  obtain ⟨st₁, hbest0, hreach, hgen, hbest1, hmem1, hdsrg⟩ :=
    gaSearch_oneStep_from_suboptimal rfl (by decide)
      dsrgSixZModThreeIndividual B_alt P₀ rfl hne_P hfit0_lt fitness_dsrgSix_eq
  exact ⟨P₀, st₁, hbest0, hreach, hgen, hbest1, dsrgSixZModThreeIndividual, hmem1, hdsrg⟩
end ZModThreeWitness
end DSRGSixWitnesses

end Papers.arxiv_2412_14787
