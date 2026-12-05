module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy S. Freedman, "N-Way Joint Mutual
   Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions", arXiv:2409.03784,
   https://arxiv.org/abs/2409.03784. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2409_03784.Tableau
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Theorem A, Examples, Truth Tables, Sets, and Coin-Tossing Experiment (`arXiv:2409.03784`)

Formalizes the headline Theorem A (Section 1, `paper.md:32-47`; proved in Section 3,
`paper.md:108-230`), the small-`N` examples and truth tables (Section 2, `paper.md:61-106`,
Figure 1, Appendix Figure 4 `paper.md:278-301`), the set-theoretic and probability-space
consequences (Sections 1 & 4, `paper.md:49-51, 233`), and the coin-tossing experiment
(Section 4, `paper.md:235-256`, Figure 3) from Roy S. Freedman, *"N-Way Joint Mutual Exclusion
Does Not Imply Any Pairwise Mutual Exclusion for Propositions"* (`arXiv:2409.03784`).

## Main results

- `Papers.arxiv_2409_03784.theorem_A`: Theorem A in the paper's exact ordered-index
  formulation for every `2 ≤ N`.
- `Papers.arxiv_2409_03784.theorem_A_finset`: proper-subset formulation of Theorem A.
- `Papers.arxiv_2409_03784.joint_mutual_exclusion_not_imp_pairwise`: main corollary that for
  every `3 ≤ N`, `N`-way joint mutual exclusion does not imply any pairwise mutual exclusion.
- `Papers.arxiv_2409_03784.card_component_conjunctions`,
  `Papers.arxiv_2409_03784.card_strictMono_eq_choose`: exact `\binom{N}{n}` count of `n`-way
  component conjunctions (`paper.md:39`).
- `Papers.arxiv_2409_03784.not_theorem_A_of_le_one`: sharpness of `2 ≤ N`.
- `Papers.arxiv_2409_03784.example_N2`, `Papers.arxiv_2409_03784.example_N3`,
  `Papers.arxiv_2409_03784.figure1_truthTable`, `Papers.arxiv_2409_03784.example_N4`,
  `Papers.arxiv_2409_03784.figure4_truthTable`: exact Section 2 and Appendix examples.
- `Papers.arxiv_2409_03784.theorem_A_sets`, `Papers.arxiv_2409_03784.theorem_A_probability`:
  set-theoretic and uniform probability-space counterparts of Theorem A.
- `Papers.arxiv_2409_03784.coinToss_three`, `Papers.arxiv_2409_03784.coinEventOneHead_*`,
  `Papers.arxiv_2409_03784.coinEventNSubTwoHeads_*`, and
  `Papers.arxiv_2409_03784.coinEventNSubTwoHeads_four_ne_support`: Section 4 coin-tossing
  experiments and Formalization Note 2 counterexample at `N = 4`.
-/

public section

namespace Papers.arxiv_2409_03784

open Cslib
open MeasureTheory

section SmallExamples

/-- The two propositions for the `N = 2` example (Section 2, `paper.md:63-70`):
`P₁(A₁, A₂) = A₁' A₂` and `P₂(A₁, A₂) = A₁ A₂'`. -/
def exampleTwoProp : Fin 2 → BooleanFunction 2
  | 0 => (propVar 2 0)ᶜ ⊓ propVar 2 1
  | 1 => propVar 2 0 ⊓ (propVar 2 1)ᶜ

/-- **Section 2 Example (`N = 2`, `paper.md:63-70`)**: `P₁ = A₁' A₂` and `P₂ = A₁ A₂'` are
distinct nonzero propositions with `P₁ P₂ = (A₁ A₁')(A₂ A₂') = 0`. -/
theorem example_N2 :
    exampleTwoProp 0 ≠ ⊥ ∧ exampleTwoProp 1 ≠ ⊥ ∧
      exampleTwoProp 0 ≠ exampleTwoProp 1 ∧
      exampleTwoProp 0 ⊓ exampleTwoProp 1 = ⊥ := by
  have h1 : exampleTwoProp 0 ≠ ⊥ := by
    rw [booleanFunction_ne_bot_iff]
    refine ⟨![false, true], ?_⟩
    simp [exampleTwoProp, Pi.inf_apply, Pi.compl_apply, propVar_apply]
  have h2 : exampleTwoProp 1 ≠ ⊥ := by
    rw [booleanFunction_ne_bot_iff]
    refine ⟨![true, false], ?_⟩
    simp [exampleTwoProp, Pi.inf_apply, Pi.compl_apply, propVar_apply]
  have h12 : exampleTwoProp 0 ≠ exampleTwoProp 1 := by
    intro heq
    have hval := congrFun heq ![false, true]
    simp [exampleTwoProp, Pi.inf_apply, Pi.compl_apply, propVar_apply] at hval
  have hinf : exampleTwoProp 0 ⊓ exampleTwoProp 1 = ⊥ := by
    calc
      exampleTwoProp 0 ⊓ exampleTwoProp 1
          = ((propVar 2 0)ᶜ ⊓ propVar 2 1) ⊓ (propVar 2 0 ⊓ (propVar 2 1)ᶜ) := rfl
      _ = (propVar 2 0 ⊓ (propVar 2 0)ᶜ) ⊓ (propVar 2 1 ⊓ (propVar 2 1)ᶜ) := by
          ac_rfl
      _ = ⊥ ⊓ ⊥ := by rw [inf_compl_eq_bot, inf_compl_eq_bot]
      _ = ⊥ := bot_inf_eq ⊥
  exact ⟨h1, h2, h12, hinf⟩

/-- **Section 2 Example (`N = 3`, explicit formulas, `paper.md:72-76`)**: `counterexampleProp 3`
matches `P₁ = A₂' A₃ + A₂ A₃'`, `P₂ = A₁' A₃ + A₁ A₃'`, `P₃ = A₁' A₂ + A₁ A₂'`. -/
theorem example_N3_formulas :
    counterexampleProp 3 0 =
      ((propVar 3 1)ᶜ ⊓ propVar 3 2) ⊔ (propVar 3 1 ⊓ (propVar 3 2)ᶜ) ∧
    counterexampleProp 3 1 =
      ((propVar 3 0)ᶜ ⊓ propVar 3 2) ⊔ (propVar 3 0 ⊓ (propVar 3 2)ᶜ) ∧
    counterexampleProp 3 2 =
      ((propVar 3 0)ᶜ ⊓ propVar 3 1) ⊔ (propVar 3 0 ⊓ (propVar 3 1)ᶜ) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    funext a
    have ha : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
    rw [ha]
    simp only [counterexampleProp_apply_eq_decide, Pi.sup_apply, Pi.inf_apply,
      Pi.compl_apply, propVar_apply]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> decide)

/-- **Section 2 Example (`N = 3`, `paper.md:70-78`)**: all pairs are non-mutually-exclusive
(`Pᵢ Pⱼ ≠ 0`), while the triple conjunction is zero (`P₁ P₂ P₃ = 0`). -/
theorem example_N3 :
    (∀ i : Fin 3, counterexampleProp 3 i ≠ ⊥) ∧
    (∀ i j : Fin 3, i ≠ j → counterexampleProp 3 i ⊓ counterexampleProp 3 j ≠ ⊥) ∧
    counterexampleProp 3 0 ⊓ counterexampleProp 3 1 ⊓ counterexampleProp 3 2 = ⊥ := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have h := inf_subset_counterexampleProp_ne_bot (N := 3) (S := {i}) (by
      intro hEq
      have hcard := congrArg Finset.card hEq
      simp at hcard)
    simpa using h
  · have h := inf_subset_counterexampleProp_ne_bot (N := 3) (S := {i, j}) (by
      intro hEq
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_pair hij] at hcard
      simp at hcard)
    simpa using h
  · have h := inf_univ_counterexampleProp_three
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv] at h
    simpa [inf_assoc] using h

/-- Row evaluation helper matching the 7 output columns of Figure 1 (`paper.md:80-95`):
`(P₁, P₂, P₃, P₁ P₂, P₁ P₃, P₂ P₃, P₁ P₂ P₃)`. -/
def figure1Row (a : BitString 3) : List Bool :=
  [counterexampleProp 3 0 a, counterexampleProp 3 1 a, counterexampleProp 3 2 a,
   (counterexampleProp 3 0 ⊓ counterexampleProp 3 1) a,
   (counterexampleProp 3 0 ⊓ counterexampleProp 3 2) a,
   (counterexampleProp 3 1 ⊓ counterexampleProp 3 2) a,
   (counterexampleProp 3 0 ⊓ counterexampleProp 3 1 ⊓ counterexampleProp 3 2) a]

/-- **Figure 1 Truth Table (`N = 3`, `paper.md:80-95`)**: verifies all 8 rows of
`(P₁, P₂, P₃, P₁ P₂, P₁ P₃, P₂ P₃, P₁ P₂ P₃)`. -/
theorem figure1_truthTable :
    figure1Row ![false, false, false] = [false, false, false, false, false, false, false] ∧
    figure1Row ![false, false, true]  = [true,  true,  false, true,  false, false, false] ∧
    figure1Row ![false, true,  false] = [true,  false, true,  false, true,  false, false] ∧
    figure1Row ![false, true,  true]  = [false, true,  true,  false, false, true,  false] ∧
    figure1Row ![true,  false, false] = [false, true,  true,  false, false, true,  false] ∧
    figure1Row ![true,  false, true]  = [true,  false, true,  false, true,  false, false] ∧
    figure1Row ![true,  true,  false] = [true,  true,  false, true,  false, false, false] ∧
    figure1Row ![true,  true,  true]  = [false, false, false, false, false, false, false] := by
  simp only [figure1Row, Pi.inf_apply, counterexampleProp_apply_eq_decide]
  decide

/-- **Section 2 Example (`N = 4`, explicit formulas, `paper.md:97-105`)**: `counterexampleProp 4`
matches the four 3-term disjunctions `P₁, P₂, P₃, P₄`. -/
theorem example_N4_formulas :
    counterexampleProp 4 0 =
      ((propVar 4 1)ᶜ ⊓ propVar 4 2 ⊓ propVar 4 3) ⊔
      (propVar 4 1 ⊓ (propVar 4 2)ᶜ ⊓ propVar 4 3) ⊔
      (propVar 4 1 ⊓ propVar 4 2 ⊓ (propVar 4 3)ᶜ) ∧
    counterexampleProp 4 1 =
      ((propVar 4 0)ᶜ ⊓ propVar 4 2 ⊓ propVar 4 3) ⊔
      (propVar 4 0 ⊓ (propVar 4 2)ᶜ ⊓ propVar 4 3) ⊔
      (propVar 4 0 ⊓ propVar 4 2 ⊓ (propVar 4 3)ᶜ) ∧
    counterexampleProp 4 2 =
      ((propVar 4 0)ᶜ ⊓ propVar 4 1 ⊓ propVar 4 3) ⊔
      (propVar 4 0 ⊓ (propVar 4 1)ᶜ ⊓ propVar 4 3) ⊔
      (propVar 4 0 ⊓ propVar 4 1 ⊓ (propVar 4 3)ᶜ) ∧
    counterexampleProp 4 3 =
      ((propVar 4 0)ᶜ ⊓ propVar 4 1 ⊓ propVar 4 2) ⊔
      (propVar 4 0 ⊓ (propVar 4 1)ᶜ ⊓ propVar 4 2) ⊔
      (propVar 4 0 ⊓ propVar 4 1 ⊓ (propVar 4 2)ᶜ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    funext a
    have ha : a = ![a 0, a 1, a 2, a 3] := by funext i; fin_cases i <;> rfl
    rw [ha]
    simp only [counterexampleProp_apply_eq_decide, Pi.sup_apply, Pi.inf_apply,
      Pi.compl_apply, propVar_apply]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide)

/-- **Section 2 Example (`N = 4`, `paper.md:97-106`)**: all 2-way and 3-way conjunctions are
nonzero, while the 4-way conjunction `P₁ P₂ P₃ P₄` is zero. -/
theorem example_N4 :
    (∀ i : Fin 4, counterexampleProp 4 i ≠ ⊥) ∧
    (∀ i j : Fin 4, i ≠ j → counterexampleProp 4 i ⊓ counterexampleProp 4 j ≠ ⊥) ∧
    (∀ S : Finset (Fin 4), S.card = 3 → S.inf (counterexampleProp 4) ≠ ⊥) ∧
    Finset.univ.inf (counterexampleProp 4) = ⊥ := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun S hS ↦ ?_, inf_univ_counterexampleProp (by decide)⟩
  · have h := inf_subset_counterexampleProp_ne_bot (N := 4) (S := {i}) (by
      intro hEq
      have hcard := congrArg Finset.card hEq
      simp at hcard)
    simpa using h
  · have h := inf_subset_counterexampleProp_ne_bot (N := 4) (S := {i, j}) (by
      intro hEq
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_pair hij] at hcard
      simp at hcard)
    simpa using h
  · apply inf_subset_counterexampleProp_ne_bot
    intro hEq
    rw [hEq] at hS
    simp at hS

/-- Row evaluation helper matching the 15 output columns of Appendix Figure 4
(`paper.md:278-301`): `P₁..P₄`, all 6 pairs, all 4 triples, and `P₁ P₂ P₃ P₄`. -/
def figure4Row (a : BitString 4) : List Bool :=
  [counterexampleProp 4 0 a, counterexampleProp 4 1 a,
   counterexampleProp 4 2 a, counterexampleProp 4 3 a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 1) a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 2) a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 3) a,
   (counterexampleProp 4 1 ⊓ counterexampleProp 4 2) a,
   (counterexampleProp 4 1 ⊓ counterexampleProp 4 3) a,
   (counterexampleProp 4 2 ⊓ counterexampleProp 4 3) a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 1 ⊓ counterexampleProp 4 2) a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 1 ⊓ counterexampleProp 4 3) a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 2 ⊓ counterexampleProp 4 3) a,
   (counterexampleProp 4 1 ⊓ counterexampleProp 4 2 ⊓ counterexampleProp 4 3) a,
   (counterexampleProp 4 0 ⊓ counterexampleProp 4 1 ⊓
     counterexampleProp 4 2 ⊓ counterexampleProp 4 3) a]

/-- **Appendix Figure 4 Truth Table (`N = 4`, `paper.md:278-301`)**: verifies all 16 rows of
`P₁, P₂, P₃, P₄`, all 6 pairs, all 4 triples, and `P₁ P₂ P₃ P₄`. -/
theorem figure4_truthTable :
    figure4Row ![false, false, false, false] =
      [false, false, false, false, false, false, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, false, false, true] =
      [false, false, false, false, false, false, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, false, true, false] =
      [false, false, false, false, false, false, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, false, true, true] =
      [true, true, false, false, true, false, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, true, false, false] =
      [false, false, false, false, false, false, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, true, false, true] =
      [true, false, true, false, false, true, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, true, true, false] =
      [true, false, false, true, false, false, true, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![false, true, true, true] =
      [false, true, true, true, false, false, false, true, true, true,
       false, false, false, true, false] ∧
    figure4Row ![true, false, false, false] =
      [false, false, false, false, false, false, false, false, false, false,
       false, false, false, false, false] ∧
    figure4Row ![true, false, false, true] =
      [false, true, true, false, false, false, false, true, false, false,
       false, false, false, false, false] ∧
    figure4Row ![true, false, true, false] =
      [false, true, false, true, false, false, false, false, true, false,
       false, false, false, false, false] ∧
    figure4Row ![true, false, true, true] =
      [true, false, true, true, false, true, true, false, false, true,
       false, false, true, false, false] ∧
    figure4Row ![true, true, false, false] =
      [false, false, true, true, false, false, false, false, false, true,
       false, false, false, false, false] ∧
    figure4Row ![true, true, false, true] =
      [true, true, false, true, true, false, true, false, true, false,
       false, true, false, false, false] ∧
    figure4Row ![true, true, true, false] =
      [true, true, true, false, true, true, false, true, false, false,
       true, false, false, false, false] ∧
    figure4Row ![true, true, true, true] =
      [false, false, false, false, false, false, false, false, false, false,
       false, false, false, false, false] := by
  simp only [figure4Row, Pi.inf_apply, counterexampleProp_apply_eq_decide]
  decide

end SmallExamples

section TheoremA

/-- The number of truth-table rows for `N` binary variables is `2 ^ N` (Section 2,
`paper.md:59`). -/
theorem card_bitString_rows (N : ℕ) : Fintype.card (BitString N) = 2 ^ N := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- There are `\binom{N}{n}` `n`-element subsets of `{1, ..., N}` (Theorem A, `paper.md:39`). -/
theorem card_component_conjunctions (N n : ℕ) :
    (Finset.powersetCard n (Finset.univ : Finset (Fin N))).card = N.choose n := by
  simp [Finset.card_powersetCard]

/-- There are `\binom{N}{n}` strictly increasing `n`-tuples `k₁ < k₂ < ⋯ < kₙ` in `Fin N`
(Theorem A, `paper.md:39-43`). -/
theorem card_strictMono_eq_choose (N n : ℕ) :
    Fintype.card {k : Fin n → Fin N // StrictMono k} = N.choose n := by
  let e : {k : Fin n → Fin N // StrictMono k} ≃
      {S : Finset (Fin N) // S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N))} :=
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨Finset.univ.image k, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hk.injective]; simp⟩⟩
      invFun := fun ⟨S, hS⟩ ↦
        ⟨S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2,
          (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2).strictMono⟩
      left_inv := fun ⟨k, hk⟩ ↦ by
        apply Subtype.ext
        exact (Finset.orderEmbOfFin_unique
          (s := Finset.univ.image k)
          (h := by rw [Finset.card_image_of_injective _ hk.injective]; simp)
          (f := k) (fun x ↦ Finset.mem_image_of_mem k (Finset.mem_univ x)) hk).symm
      right_inv := fun ⟨S, hS⟩ ↦ by
        apply Subtype.ext
        have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          exact Finset.orderEmbOfFin_mem S hcard r
        · intro hx
          have hsub : Finset.univ.image (S.orderEmbOfFin hcard) ⊆ S := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
            exact Finset.orderEmbOfFin_mem S hcard r
          have hcard_eq : (Finset.univ.image (S.orderEmbOfFin hcard)).card = S.card := by
            rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hcard).injective,
              Finset.card_univ, Fintype.card_fin, hcard]
          have hmem : x ∈ (Finset.univ.image (S.orderEmbOfFin hcard) : Finset (Fin N)) := by
            rwa [Finset.eq_of_subset_of_card_le hsub hcard_eq.ge]
          rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
          exact ⟨r, rfl⟩ }
  rw [Fintype.card_congr e, Fintype.card_coe, card_component_conjunctions]

/-- **Theorem A (proper-subset form, `paper.md:32-47`)**: for every `N ≥ 2`, there exist `N`
Boolean propositions `P : Fin N → BooleanFunction N` such that every proper subset conjunction
`⋀_{i ∈ S} Pᵢ` (`S ≠ Finset.univ`) is nonzero, while the `N`-way joint conjunction
`P₁ P₂ ⋯ Pₙ` is zero. -/
theorem theorem_A_finset (N : ℕ) (hN : 2 ≤ N) :
    ∃ P : Fin N → BooleanFunction N,
      (∀ S : Finset (Fin N), S ≠ Finset.univ → S.inf P ≠ ⊥) ∧
      Finset.univ.inf P = ⊥ := by
  by_cases h3 : 3 ≤ N
  · exact ⟨counterexampleProp N, fun S hS ↦ inf_subset_counterexampleProp_ne_bot hS,
      inf_univ_counterexampleProp_of_three_le h3⟩
  · have h2 : N = 2 := by omega
    subst h2
    refine ⟨exampleTwoProp, ?_, ?_⟩
    · intro S hS
      have hsub : S = ∅ ∨ S = {0} ∨ S = {1} := by
        have hlt : S.card < 2 := by
          have hle : S.card ≤ (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_le_card (Finset.subset_univ S)
          have hne : S.card ≠ (Finset.univ : Finset (Fin 2)).card := fun hEq ↦
            hS (Finset.eq_univ_of_card S (by simpa using hEq))
          simp at hle hne
          omega
        rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
        · left; rfl
        · have hcard1 : S.card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨i, hi⟩
            omega
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
          fin_cases j
          · right; left; rfl
          · right; right; rfl
      rcases hsub with rfl | rfl | rfl
      · simp
      · simpa using example_N2.1
      · simpa using example_N2.2.1
    · have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv]
      simpa using example_N2.2.2.2

/-- **Theorem A (`paper.md:32-47`, exact statement)**: for every `N ≥ 2`, there exist `N`
nonzero propositions `P₁, ..., Pₙ : {0, 1}ᴺ → {0, 1}` such that for all `n = 2, ..., N - 1`
and all strictly increasing `k₁ < k₂ < ⋯ < kₙ`, the `n`-way component conjunction
`P_{k₁} P_{k₂} ⋯ P_{kₙ} ≠ 0`, while the `N`-way joint conjunction `P₁ P₂ ⋯ Pₙ = 0`. -/
theorem theorem_A (N : ℕ) (hN : 2 ≤ N) :
    ∃ P : Fin N → BooleanFunction N,
      (∀ k : Fin N, P k ≠ ⊥) ∧
      (∀ n : ℕ, 2 ≤ n → n ≤ N - 1 →
        ∀ k : Fin n → Fin N, StrictMono k →
          (Finset.univ.inf fun r ↦ P (k r)) ≠ ⊥) ∧
      Finset.univ.inf P = ⊥ := by
  obtain ⟨P, hprop, hjoint⟩ := theorem_A_finset N hN
  refine ⟨P, fun k ↦ ?_, fun n _ hn k hk ↦ ?_, hjoint⟩
  · have hne : ({k} : Finset (Fin N)) ≠ Finset.univ := by
      intro hEq
      have hcard := congrArg Finset.card hEq
      simp at hcard
      omega
    simpa using hprop {k} hne
  · have hne : Finset.univ.image k ≠ Finset.univ := by
      intro hEq
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_image_of_injective _ hk.injective] at hcard
      simp at hcard
      omega
    have hinf := hprop (Finset.univ.image k) hne
    rwa [Finset.inf_image] at hinf

/-- **Main Consequence (Title & Abstract, `paper.md:10, 30`)**: for every `N ≥ 3`, `N`-way
joint mutual exclusion does not imply any pairwise mutual exclusion — there exist `N` nonzero
propositions whose `N`-way conjunction is zero yet no two are mutually exclusive. -/
theorem joint_mutual_exclusion_not_imp_pairwise (N : ℕ) (hN : 3 ≤ N) :
    ∃ P : Fin N → BooleanFunction N,
      (∀ k : Fin N, P k ≠ ⊥) ∧
      Finset.univ.inf P = ⊥ ∧
      ∀ i j : Fin N, i ≠ j → P i ⊓ P j ≠ ⊥ := by
  obtain ⟨P, hsingle, hcomp, hjoint⟩ := theorem_A N (by omega)
  refine ⟨P, hsingle, hjoint, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let k : Fin 2 → Fin N := ![i, j]
    have hk : StrictMono k := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [k]
    have h := hcomp 2 (le_refl 2) (by omega) k hk
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv] at h
    simpa [k] using h
  · let k : Fin 2 → Fin N := ![j, i]
    have hk : StrictMono k := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [k]
    have h := hcomp 2 (le_refl 2) (by omega) k hk
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv] at h
    simpa [k, inf_comm] using h

/-- Sharpness of the domain hypothesis `2 ≤ N` in Theorem A: for `N ≤ 1`, no family of nonzero
propositions can have zero `N`-way joint conjunction. -/
theorem not_theorem_A_of_le_one {N : ℕ} (hN : N ≤ 1) :
    ¬ ∃ P : Fin N → BooleanFunction N, (∀ k : Fin N, P k ≠ ⊥) ∧ Finset.univ.inf P = ⊥ := by
  rintro ⟨P, hne, hbot⟩
  match N, hN with
  | 0, _ => simp at hbot
  | 1, _ =>
    have h0 := hne 0
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [huniv] at hbot
    exact h0 (by simpa using hbot)

end TheoremA

section SetsAndProbability

/-- **Theorem A for Sets (proper-subset form, Section 1, `paper.md:49-51`)**: for every `N ≥ 2`,
there exist `N` events in the sample space `BitString N` whose `N`-way intersection is empty
while every proper subset intersection is nonempty. -/
theorem theorem_A_sets_finset (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Fin N → Set (BitString N),
      (∀ I : Finset (Fin N), I ≠ Finset.univ → (⋂ i ∈ I, S i).Nonempty) ∧
      (⋂ i : Fin N, S i) = ∅ := by
  obtain ⟨P, hprop, hjoint⟩ := theorem_A_finset N hN
  refine ⟨fun i ↦ support (P i), fun I hI ↦ ?_, ?_⟩
  · rw [← support_finset_inf, support_nonempty_iff]
    exact hprop I hI
  · have h : (⋂ i ∈ (Finset.univ : Finset (Fin N)), support (P i)) = ∅ := by
      rw [← support_finset_inf, support_eq_empty_iff]
      exact hjoint
    simpa using h

/-- **Theorem A for Sets (`paper.md:49-51`)**: for every `N ≥ 2`, there exist `N` nonempty
events `S₁, ..., Sₙ` in `BitString N` such that every `n`-way intersection (`2 ≤ n ≤ N - 1`)
is nonempty, while `S₁ ∩ S₂ ∩ ⋯ ∩ Sₙ = ∅`. -/
theorem theorem_A_sets (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Fin N → Set (BitString N),
      (∀ k : Fin N, (S k).Nonempty) ∧
      (∀ n : ℕ, 2 ≤ n → n ≤ N - 1 →
        ∀ k : Fin n → Fin N, StrictMono k → (⋂ r : Fin n, S (k r)).Nonempty) ∧
      (⋂ k : Fin N, S k) = ∅ := by
  obtain ⟨P, hsingle, hcomp, hjoint⟩ := theorem_A N hN
  refine ⟨fun i ↦ support (P i), fun k ↦ (support_nonempty_iff _).mpr (hsingle k),
    fun n h2 hn k hk ↦ ?_, ?_⟩
  · have h := (support_nonempty_iff _).mpr (hcomp n h2 hn k hk)
    rw [support_finset_inf] at h
    simpa using h
  · have h := (support_eq_empty_iff _).mpr hjoint
    rw [support_finset_inf] at h
    simpa using h

/-- The uniform probability mass function on `BitString N` (assigning probability `(2 ^ N)⁻¹`
to each of the `2 ^ N` bitstrings, modeling `N` independent fair coins). -/
noncomputable def uniformCoinPMF (N : ℕ) : PMF (BitString N) :=
  ⟨fun _ ↦ ((2 ^ N : ℕ) : ENNReal)⁻¹, by
    have hsum : ∑ _ : BitString N, ((2 ^ N : ℕ) : ENNReal)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_bitString_rows, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)
    rw [← hsum]
    exact hasSum_fintype (fun _ : BitString N ↦ ((2 ^ N : ℕ) : ENNReal)⁻¹)⟩

/-- Every bitstring has strictly positive probability under `uniformCoinPMF N`. -/
theorem uniformCoinPMF_apply (N : ℕ) (a : BitString N) :
    uniformCoinPMF N a = ((2 ^ N : ℕ) : ENNReal)⁻¹ := by rfl

/-- **Theorem A for Probability Spaces (Section 4, `paper.md:233`)**: for any probability
measure `μ` on `BitString N` assigning positive mass to every outcome (and in particular for
`(uniformCoinPMF N).toMeasure`), for every `N ≥ 2` there exist `N` events such that every
proper subset intersection has strictly positive probability, while the full `N`-way
intersection is empty and has probability zero. -/
theorem theorem_A_probability (N : ℕ) (hN : 2 ≤ N)
    (μ : Measure (BitString N)) (hpos : ∀ a : BitString N, 0 < μ {a}) :
    ∃ S : Fin N → Set (BitString N),
      (∀ I : Finset (Fin N), I ≠ Finset.univ → 0 < μ (⋂ i ∈ I, S i)) ∧
      (⋂ i : Fin N, S i) = ∅ ∧
      μ (⋂ i : Fin N, S i) = 0 := by
  obtain ⟨S, hnonempty, hempty⟩ := theorem_A_sets_finset N hN
  refine ⟨S, fun I hI ↦ ?_, hempty, by rw [hempty, measure_empty]⟩
  rcases hnonempty I hI with ⟨a, ha⟩
  exact lt_of_lt_of_le (hpos a) (measure_mono (Set.singleton_subset_iff.mpr ha))

/-- Concrete fair-coin instantiation of `theorem_A_probability` on `(uniformCoinPMF N).toMeasure`
(which automatically carries `IsProbabilityMeasure`). -/
theorem theorem_A_uniform_probability (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Fin N → Set (BitString N),
      (∀ I : Finset (Fin N), I ≠ Finset.univ →
        0 < (uniformCoinPMF N).toMeasure (⋂ i ∈ I, S i)) ∧
      (⋂ i : Fin N, S i) = ∅ ∧
      (uniformCoinPMF N).toMeasure (⋂ i : Fin N, S i) = 0 := by
  apply theorem_A_probability N hN (uniformCoinPMF N).toMeasure
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete), uniformCoinPMF_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

end SetsAndProbability

section CoinTossing

/-- **General `N`-Coin Correspondence (`paper.md:253, 255`)**: under Head = `false` (`0`) and
Tail = `true` (`1`), the event `coinEventOneHead N j` (coin-toss group `j`, omitting coin
`N - j + 1`, shows exactly `1` Head, equivalently `N - 2` Tails) equals `support (P_{N-j+1})`. -/
theorem coinEventOneHead_eq_support (N : ℕ) (j : Fin N) :
    coinEventOneHead N j = support (counterexampleProp N j.rev) := by
  ext a
  rw [mem_coinEventOneHead, mem_support, counterexampleProp_eq_true_iff_card_false]

/-- For every `3 ≤ N` and every proper subset of coin groups `I ≠ univ`, it is possible for all
groups in `I` to simultaneously show exactly `1` Head (`N - 2` Tails). -/
theorem coinEventOneHead_proper_inter_nonempty {N : ℕ} {I : Finset (Fin N)}
    (hI : I ≠ Finset.univ) :
    (⋂ j ∈ I, coinEventOneHead N j).Nonempty := by
  have heq : (⋂ j ∈ I, coinEventOneHead N j) =
      support ((I.image Fin.rev).inf (counterexampleProp N)) := by
    rw [support_finset_inf]
    ext a
    simp [coinEventOneHead_eq_support]
  rw [heq, support_nonempty_iff]
  apply inf_subset_counterexampleProp_ne_bot
  intro himg
  apply hI
  ext j
  simp only [Finset.mem_univ, iff_true]
  have hmem : j.rev ∈ I.image Fin.rev := by
    rw [himg]
    exact Finset.mem_univ j.rev
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hkj⟩
  have hkeq : k = j := Fin.rev_inj.mp hkj
  rwa [← hkeq]

/-- For every `3 ≤ N`, the `N`-way intersection of `coinEventOneHead N j` is empty
(`paper.md:255`). -/
theorem coinEventOneHead_iInter_eq_empty {N : ℕ} (hN : 3 ≤ N) :
    (⋂ j : Fin N, coinEventOneHead N j) = ∅ := by
  have heq : (⋂ j : Fin N, coinEventOneHead N j) =
      support (Finset.univ.inf (counterexampleProp N)) := by
    rw [support_finset_inf]
    ext a
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, coinEventOneHead_eq_support]
    constructor
    · intro h j
      simpa using h j.rev
    · intro h j
      exact h j.rev
  rw [heq, support_eq_empty_iff]
  exact inf_univ_counterexampleProp_of_three_le hN

/-- **Section 4 Example: 3-Coin Triplet Toss (Figure 3, `paper.md:235-254`)**:
events `S₁, S₂, S₃` correspond to `P₃, P₂, P₁`; every pair has nonempty intersection; the 3-way
intersection is empty; and its probability under any probability measure `μ` is zero. -/
theorem coinToss_three (μ : Measure (BitString 3)) :
    coinEventOneHead 3 0 = support (counterexampleProp 3 2) ∧
    coinEventOneHead 3 1 = support (counterexampleProp 3 1) ∧
    coinEventOneHead 3 2 = support (counterexampleProp 3 0) ∧
    (coinEventOneHead 3 0 ∩ coinEventOneHead 3 1).Nonempty ∧
    (coinEventOneHead 3 0 ∩ coinEventOneHead 3 2).Nonempty ∧
    (coinEventOneHead 3 1 ∩ coinEventOneHead 3 2).Nonempty ∧
    (⋂ j : Fin 3, coinEventOneHead 3 j) = ∅ ∧
    μ (⋂ j : Fin 3, coinEventOneHead 3 j) = 0 := by
  have hempty : (⋂ j : Fin 3, coinEventOneHead 3 j) = ∅ :=
    coinEventOneHead_iInter_eq_empty (le_refl 3)
  have hpair : ∀ i j : Fin 3,
      (⋂ k ∈ ({i, j} : Finset (Fin 3)), coinEventOneHead 3 k) =
        coinEventOneHead 3 i ∩ coinEventOneHead 3 j := by
    intro i j
    ext a
    simp
  refine ⟨coinEventOneHead_eq_support 3 0, coinEventOneHead_eq_support 3 1,
    coinEventOneHead_eq_support 3 2, ?_, ?_, ?_, hempty, by rw [hempty, measure_empty]⟩
  · rw [← hpair 0 1]
    exact coinEventOneHead_proper_inter_nonempty (N := 3) (I := {0, 1}) (by decide)
  · rw [← hpair 0 2]
    exact coinEventOneHead_proper_inter_nonempty (N := 3) (I := {0, 2}) (by decide)
  · rw [← hpair 1 2]
    exact coinEventOneHead_proper_inter_nonempty (N := 3) (I := {1, 2}) (by decide)

/-- **General `N`-Coin Correspondence for `N - 2` Heads (`paper.md:255`)**: under Head = `false`
(`0`) and Tail = `true` (`1`), the event `coinEventNSubTwoHeads N j` (group `j` shows exactly
`N - 2` Heads) corresponds to `P_{N - j + 1}` under the complementary bit encoding
`a ↦ (fun i ↦ !a i)` (Head = `1`, Tail = `0`). -/
theorem coinEventNSubTwoHeads_eq_support_not {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    coinEventNSubTwoHeads N j =
      {a : BitString N | counterexampleProp N j.rev (fun i ↦ !a i) = true} := by
  ext a
  rw [mem_coinEventNSubTwoHeads, Set.mem_ofPred_eq,
    counterexampleProp_eq_true_iff_card_true hN]
  have hfilt :
      ((exclusionSet N j.rev).filter fun r ↦ (!a r) = true) =
        ((exclusionSet N j.rev).filter fun r ↦ a r = false) := by
    ext r
    simp
  rw [hfilt]

/-- At `N = 3`, "exactly `N - 2` Heads" and "exactly `1` Head" coincide. -/
theorem coinEventNSubTwoHeads_three_eq :
    coinEventNSubTwoHeads 3 = coinEventOneHead 3 := by
  funext j
  ext a
  rw [mem_coinEventNSubTwoHeads, mem_coinEventOneHead]

/-- For every `3 ≤ N` and every proper subset `I ≠ univ`, the coin groups in `I` can
simultaneously show `N - 2` Heads (`paper.md:255`). -/
theorem coinEventNSubTwoHeads_proper_inter_nonempty {N : ℕ} (hN : 2 ≤ N) {I : Finset (Fin N)}
    (hI : I ≠ Finset.univ) :
    (⋂ j ∈ I, coinEventNSubTwoHeads N j).Nonempty := by
  obtain ⟨a, ha⟩ := coinEventOneHead_proper_inter_nonempty hI
  refine ⟨fun i ↦ !a i, ?_⟩
  simp only [Set.mem_iInter] at ha ⊢
  intro j hj
  rw [coinEventNSubTwoHeads_eq_support_not hN j, Set.mem_ofPred_eq]
  have hnot : (fun i ↦ !!a i) = a := by
    funext i
    simp
  rw [hnot]
  have haj := ha j hj
  rwa [coinEventOneHead_eq_support, mem_support] at haj

/-- **Section 4 General Coin-Tossing Conclusion (`paper.md:255`)**: for every `3 ≤ N`, the
`N`-way intersection of the events "coin-toss group `j` shows exactly `N - 2` Heads" is empty,
and hence has probability zero under any probability measure `μ`. -/
theorem coinEventNSubTwoHeads_iInter_eq_empty {N : ℕ} (hN : 3 ≤ N) :
    (⋂ j : Fin N, coinEventNSubTwoHeads N j) = ∅ := by
  ext a
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hall
  have hnot : (fun i ↦ !a i) ∈ (⋂ j : Fin N, coinEventOneHead N j) := by
    simp only [Set.mem_iInter]
    intro j
    rw [coinEventOneHead_eq_support, mem_support]
    have hj := hall j
    rwa [coinEventNSubTwoHeads_eq_support_not (by omega) j, Set.mem_ofPred_eq] at hj
  rw [coinEventOneHead_iInter_eq_empty hN] at hnot
  exact hnot

/-- Probability zero for the `N`-way intersection of `coinEventNSubTwoHeads` (`paper.md:255`). -/
theorem coinEventNSubTwoHeads_prob_zero {N : ℕ} (hN : 3 ≤ N)
    (μ : Measure (BitString N)) :
    μ (⋂ j : Fin N, coinEventNSubTwoHeads N j) = 0 := by
  rw [coinEventNSubTwoHeads_iInter_eq_empty hN, measure_empty]

/-- **Formalization Note 2 (counterexample to literal eq. (5) identification for `N - 2` Heads
under Head = `0`, Tail = `1`, `paper.md:235, 255`)**: at `N = 4`, for `j = 3` (1-based `j = 4`,
so `N - j + 1 = 1`), the outcome `(0, 0, 0, 1)` shows `N - 2 = 2` Heads in group `(A₂, A₃, A₄)`,
yet `P₁(0, 0, 0, 1) = 0`. -/
theorem coinEventNSubTwoHeads_four_ne_support :
    coinEventNSubTwoHeads 4 3 ≠ support (counterexampleProp 4 (3 : Fin 4).rev) := by
  intro heq
  let a : BitString 4 := ![false, false, false, true]
  have hmem : a ∈ coinEventNSubTwoHeads 4 3 := by
    rw [mem_coinEventNSubTwoHeads_erase]
    decide
  rw [heq, mem_support, counterexampleProp_apply_eq_decide] at hmem
  revert hmem
  decide

end CoinTossing

end Papers.arxiv_2409_03784
