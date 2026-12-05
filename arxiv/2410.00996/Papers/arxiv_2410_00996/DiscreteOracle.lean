module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.GapHamming

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Union Volume Objects and Algorithm 3 Query Oracle (Section 5)

This module formalizes the discrete reduction from `Query-Gap-Hamming` to union volume estimation
in `ℤ^2` of Bringmann, Larsen, Nusser, Rotenberg, and Wang (*"Approximating Klee's Measure
Problem and a Lower Bound for Union Volume Estimation"*, `arXiv:2410.00996`,
`main-arxiv.tex:673-779`).

## Main definitions

* `Papers.arxiv_2410_00996.baseRow`, `discreteObj`, `discreteFamily`: the `2n` finite subsets
  `X_1, …, X_n, Y_1, …, Y_n ⊂ ℤ^2` encoding `(x, y) ∈ {-1, +1}^ℓ × {-1, +1}^ℓ`
  (`main-arxiv.tex:700-704`).
* `Papers.arxiv_2410_00996.oracleContainsLiteral` and `oracleContains`: literal printed
  `Contains` formula from Algorithm 3 (`main-arxiv.tex:723`, refuted by
  `not_oracleContains_literal`) and its exact repaired form (`oracleContains_iff`).
* `Papers.arxiv_2410_00996.discreteExecFinish`, `SolvesDiscreteUnionVolume`: execution
  semantics of a `q`-query `RandomizedUnionQueryAlg` on finite subsets of `ℤ × ℤ`.

## Main results

* `Papers.arxiv_2410_00996.card_union_discreteFamily`: exact union size
  `|⋃ X_i ∪ ⋃ Y_i| = (5/2) n ℓ - (1/2) n ⟨x, y⟩` (`main-arxiv.tex:708`).
* `Papers.arxiv_2410_00996.not_oracleContains_literal`: compiling counterexample refuting the
  literal printed `Contains` formula in Algorithm 3 (`main-arxiv.tex:723`).
* `Papers.arxiv_2410_00996.sum_oracleExecState_eq_sum_discrete`: exact distributional
  equivalence between Algorithm 3's stateful oracle and uniform discrete union sampling.
-/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

/-! ## Discrete lower-bound objects in `ℤ^2` (`main-arxiv.tex:699-715`) -/

/-- Horizontal base strip `R = {(n + 1, 0), …, (n ℓ + n, 0)} ⊂ ℤ^2` (`main-arxiv.tex:700`). -/
def baseRow (n ℓ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin ℓ × Fin n)).image fun js ↦
    ((((js.1.1 + 1) * n + (js.2.1 + 1) : ℕ) : ℤ), (0 : ℤ))

/-- Helper: integer encoding `(j + 1) * n + (s + 1)` is injective on `Fin ℓ × Fin n`. -/
private theorem blockShift_injective (n ℓ : ℕ) :
    Function.Injective fun js : Fin ℓ × Fin n ↦ (js.1.1 + 1) * n + (js.2.1 + 1) := by
  intro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
  dsimp only at h
  have hs1 := s₁.2
  have hs2 := s₂.2
  have hj : j₁.1 = j₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁.1 + 2) * n ≤ (j₂.1 + 1) * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
    · have : (j₂.1 + 2) * n ≤ (j₁.1 + 1) * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
  have hs : s₁.1 = s₂.1 := by rw [hj] at h; omega
  exact Prod.ext (Fin.ext hj) (Fin.ext hs)

/-- Membership in `baseRow n ℓ` characterized by coordinates (`n ≥ 1`). -/
theorem mem_baseRow_iff {n ℓ : ℕ} (hn : 1 ≤ n) (p : ℤ × ℤ) :
    p ∈ baseRow n ℓ ↔ p.2 = 0 ∧ ((n + 1 : ℕ) : ℤ) ≤ p.1 ∧ p.1 ≤ ((n * ℓ + n : ℕ) : ℤ) := by
  simp only [baseRow, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, s⟩, rfl⟩
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only
      have hj : 1 ≤ j.1 + 1 := by omega
      have hmul : 1 * n ≤ (j.1 + 1) * n := Nat.mul_le_mul_right n hj
      exact_mod_cast (show n + 1 ≤ (j.1 + 1) * n + (s.1 + 1) by omega)
    · dsimp only
      have hj : j.1 + 1 ≤ ℓ := j.2
      have hmul : (j.1 + 1) * n ≤ ℓ * n := Nat.mul_le_mul_right n hj
      have hs : s.1 + 1 ≤ n := s.2
      have hle : (j.1 + 1) * n + (s.1 + 1) ≤ n * ℓ + n := by nlinarith
      exact_mod_cast hle
  · rintro ⟨hb, hlo, hhi⟩
    let k : ℕ := (p.1 - (n + 1 : ℕ)).toNat
    have hk_eq : (k : ℤ) = p.1 - (n + 1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have hk_lt : k < ℓ * n := by
      have : (k : ℤ) < (ℓ * n : ℕ) := by
        have : ((n * ℓ + n : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) < ((ℓ * n : ℕ) : ℤ) := by
          push_cast; nlinarith
        linarith
      exact_mod_cast this
    have hj_lt : k / n < ℓ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hs_lt : k % n < n := Nat.mod_lt k (by omega)
    refine ⟨(⟨k / n, hj_lt⟩, ⟨k % n, hs_lt⟩), Prod.ext ?_ hb.symm⟩
    have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
    have hnat : (k / n + 1) * n + (k % n + 1) = k + (n + 1) := by nlinarith
    have hcast : (((k / n + 1) * n + (k % n + 1) : ℕ) : ℤ) = (k : ℤ) + ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith

/-- Cardinality `|R| = n ℓ`. -/
theorem card_baseRow (n ℓ : ℕ) : (baseRow n ℓ).card = n * ℓ := by
  rw [baseRow, Finset.card_image_of_injective]
  · simp [Nat.mul_comm]
  · intro a b h
    have h1 : (((a.1.1 + 1) * n + (a.2.1 + 1) : ℕ) : ℤ) =
        (((b.1.1 + 1) * n + (b.2.1 + 1) : ℕ) : ℤ) := congrArg Prod.fst h
    exact blockShift_injective n ℓ (Int.ofNat.inj h1)

/-- Sign-encoded discrete object `X_i` (or `Y_i`) in `ℤ^2` (`main-arxiv.tex:701, 703`). -/
def discreteObj (n ℓ : ℕ) (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (i : Fin n) : Finset (ℤ × ℤ) :=
  baseRow n ℓ ∪
    (Finset.univ : Finset (Fin ℓ)).image fun j ↦
      ((((j.1 + 1) * n + ((π j i).1 + 1) : ℕ) : ℤ), (x j : ℤ))

/-- Every `discreteObj` has cardinality `(n + 1) * ℓ` (`main-arxiv.tex:721`). -/
theorem card_discreteObj (n ℓ : ℕ) (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ) (i : Fin n) :
    (discreteObj n ℓ π x i).card = (n + 1) * ℓ := by
  have hdisj : Disjoint (baseRow n ℓ)
      ((Finset.univ : Finset (Fin ℓ)).image fun j ↦
        ((((j.1 + 1) * n + ((π j i).1 + 1) : ℕ) : ℤ), (x j : ℤ))) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, hEq⟩
    have hy : (x j : ℤ) = 0 := congrArg Prod.snd hEq
    rcases (x j).2 with h | h <;> omega
  have hinj : Function.Injective fun j : Fin ℓ ↦
      ((((j.1 + 1) * n + ((π j i).1 + 1) : ℕ) : ℤ), (x j : ℤ)) := by
    intro j₁ j₂ h
    have h1 : (j₁.1 + 1) * n + ((π j₁ i).1 + 1) = (j₂.1 + 1) * n + ((π j₂ i).1 + 1) :=
      Int.ofNat.inj (congrArg Prod.fst h)
    exact congrArg Prod.fst
      (blockShift_injective n ℓ (a₁ := (j₁, π j₁ i)) (a₂ := (j₂, π j₂ i)) h1)
  rw [discreteObj, Finset.card_union_of_disjoint hdisj, card_baseRow,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  ring

/-- Every `discreteObj` is nonempty whenever `1 ≤ ℓ`. -/
theorem discreteObj_nonempty {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (π : Fin ℓ → Equiv.Perm (Fin n))
    (x : SignVec ℓ) (i : Fin n) :
    (discreteObj n ℓ π x i).Nonempty := by
  rw [← Finset.card_pos, card_discreteObj]
  positivity

/-- The `2n`-object discrete family `(X_1, …, X_n, Y_1, …, Y_n)` (`main-arxiv.tex:699`). -/
def discreteFamily (n ℓ : ℕ) (π τ : Fin ℓ → Equiv.Perm (Fin n)) (x y : SignVec ℓ) :
    Fin (2 * n) → Finset (ℤ × ℤ) :=
  fun idx ↦
    if h : idx.1 < n then discreteObj n ℓ π x ⟨idx.1, h⟩
    else discreteObj n ℓ τ y ⟨idx.1 - n, by omega⟩

/-- Every object in `discreteFamily` has cardinality `(n + 1) * ℓ`. -/
theorem card_discreteFamily (n ℓ : ℕ) (π τ : Fin ℓ → Equiv.Perm (Fin n)) (x y : SignVec ℓ)
    (idx : Fin (2 * n)) :
    (discreteFamily n ℓ π τ x y idx).card = (n + 1) * ℓ := by
  unfold discreteFamily
  split_ifs <;> exact card_discreteObj _ _ _ _ _

/-- Every object in `discreteFamily` is nonempty whenever `1 ≤ ℓ`. -/
theorem discreteFamily_nonempty {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (π τ : Fin ℓ → Equiv.Perm (Fin n)) (x y : SignVec ℓ) (idx : Fin (2 * n)) :
    (discreteFamily n ℓ π τ x y idx).Nonempty := by
  unfold discreteFamily
  split_ifs <;> exact discreteObj_nonempty hℓ _ _ _

/-- Exact union cardinality `|⋃ X_i ∪ ⋃ Y_i| = (5/2) n ℓ - (1/2) n ⟨x, y⟩`
(`main-arxiv.tex:706-709`). -/
theorem card_union_discreteFamily {n ℓ : ℕ} (hn : 1 ≤ n)
    (π τ : Fin ℓ → Equiv.Perm (Fin n)) (x y : SignVec ℓ) :
    (((Finset.univ : Finset (Fin (2 * n))).biUnion (discreteFamily n ℓ π τ x y)).card : ℝ) =
      (5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * signInnerProd x y := by
  let blockSet (j : Fin ℓ) : Finset (ℤ × ℤ) :=
    (Finset.univ : Finset (Fin n)).image (fun s ↦ ((((j.1 + 1) * n + (s.1 +
      1) : ℕ) : ℤ), (x j : ℤ))) ∪
    (Finset.univ : Finset (Fin n)).image (fun s ↦ ((((j.1 + 1) * n + (s.1 +
      1) : ℕ) : ℤ), (y j : ℤ)))
  have hU_eq : (Finset.univ : Finset (Fin (2 * n))).biUnion (discreteFamily n ℓ π τ x y) =
      baseRow n ℓ ∪ (Finset.univ : Finset (Fin ℓ)).biUnion blockSet := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨idx, hidx⟩
      unfold discreteFamily at hidx
      by_cases hlt : idx.1 < n
      · simp only [hlt, ↓reduceDIte, discreteObj, Finset.mem_union] at hidx
        rcases hidx with hR | hX
        · exact Or.inl hR
        · rcases Finset.mem_image.mp hX with ⟨j, _, rfl⟩
          exact Or.inr ⟨j, Finset.mem_union.mpr (Or.inl
            (Finset.mem_image.mpr ⟨π j ⟨idx.1, hlt⟩, Finset.mem_univ _, rfl⟩))⟩
      · simp only [hlt, ↓reduceDIte, discreteObj, Finset.mem_union] at hidx
        rcases hidx with hR | hY
        · exact Or.inl hR
        · rcases Finset.mem_image.mp hY with ⟨j, _, rfl⟩
          exact Or.inr ⟨j, Finset.mem_union.mpr (Or.inr
            (Finset.mem_image.mpr ⟨τ j ⟨idx.1 - n, by omega⟩, Finset.mem_univ _, rfl⟩))⟩
    · rintro (hR | ⟨j, hj⟩)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have h0 : 0 < n := by omega
        simp [discreteFamily, h0, discreteObj, hR]
      · rcases Finset.mem_union.mp hj with hX | hY
        · rcases Finset.mem_image.mp hX with ⟨s, _, rfl⟩
          let i := (π j).symm s
          refine ⟨⟨i.1, by omega⟩, ?_⟩
          simp only [discreteFamily, i.2, ↓reduceDIte, discreteObj, Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [i]⟩)
        · rcases Finset.mem_image.mp hY with ⟨s, _, rfl⟩
          let i := (τ j).symm s
          refine ⟨⟨n + i.1, by omega⟩, ?_⟩
          have hnot : ¬ (n + i.1 < n) := by omega
          simp only [discreteFamily, hnot, ↓reduceDIte, discreteObj, Finset.mem_union]
          refine Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩)
          simp [i]
  have hdisj_R : Disjoint (baseRow n ℓ) ((Finset.univ : Finset (Fin ℓ)).biUnion blockSet) := by
    refine Finset.disjoint_left.mpr fun p hpR hpB ↦ ?_
    rcases Finset.mem_image.mp hpR with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hpB with ⟨j, _, hj⟩
    rcases Finset.mem_union.mp hj with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩
      have hy : (x j : ℤ) = 0 := congrArg Prod.snd hEq
      rcases (x j).2 with h | h <;> omega
    · rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      have hy : (y j : ℤ) = 0 := congrArg Prod.snd hEq
      rcases (y j).2 with h | h <;> omega
  have hdisj_B : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint blockSet := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
    have hfst : ∀ j, p ∈ blockSet j → ∃ s : Fin n, p.1 = (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) := by
      intro j hp
      rcases Finset.mem_union.mp hp with h | h <;>
        (rcases Finset.mem_image.mp h with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩)
    rcases hfst j₁ hp1 with ⟨s₁, hs₁⟩
    rcases hfst j₂ hp2 with ⟨s₂, hs₂⟩
    have hnat : (j₁.1 + 1) * n + (s₁.1 + 1) = (j₂.1 + 1) * n + (s₂.1 + 1) :=
      Int.ofNat.inj (hs₁.symm.trans hs₂)
    exact congrArg Prod.fst (blockShift_injective n ℓ (a₁ := (j₁, s₁)) (a₂ := (j₂, s₂)) hnat)
  have hcard_block : ∀ j : Fin ℓ,
      ((blockSet j).card : ℝ) =
        (3 / 2 : ℝ) * (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * ((x j : ℤ) * (y j : ℤ) : ℝ) := by
    intro j
    have hinj (v : ℤ) : Function.Injective fun s : Fin n ↦
        ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), v) := by
      intro s₁ s₂ h
      have h1 : (j.1 + 1) * n + (s₁.1 + 1) = (j.1 + 1) * n + (s₂.1 + 1) :=
        Int.ofNat.inj (congrArg Prod.fst h)
      exact Fin.ext (by omega)
    by_cases hxy : x j = y j
    · have hun : blockSet j =
          (Finset.univ : Finset (Fin n)).image fun s ↦
            ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (x j : ℤ)) := by
        simp [blockSet, hxy]
      rw [hun, Finset.card_image_of_injective _ (hinj _), Finset.card_univ, Fintype.card_fin]
      rcases (x j).2 with hx | hx <;> simp [hxy.symm, hx] <;> ring
    · have hdisj_xy : Disjoint
          ((Finset.univ : Finset (Fin n)).image fun s ↦
            ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (x j : ℤ)))
          ((Finset.univ : Finset (Fin n)).image fun s ↦
            ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (y j : ℤ))) := by
        refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hxy ?_
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact Subtype.ext (congrArg Prod.snd hEq).symm
      dsimp only [blockSet]
      rw [Finset.card_union_of_disjoint hdisj_xy,
        Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _),
        Finset.card_univ, Fintype.card_fin]
      have hne_val : (x j : ℤ) ≠ (y j : ℤ) := fun h ↦ hxy (Subtype.ext h)
      rcases (x j).2 with hx | hx <;> rcases (y j).2 with hy | hy
      · exact (hne_val (hx.trans hy.symm)).elim
      · push_cast; simp [hx, hy]; ring
      · push_cast; simp [hx, hy]; ring
      · exact (hne_val (hx.trans hy.symm)).elim
  rw [hU_eq, Finset.card_union_of_disjoint hdisj_R, card_baseRow, Finset.card_biUnion hdisj_B]
  push_cast
  simp_rw [hcard_block, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, signInnerProd_eq_sum]
  ring

/-- Rounding-exact separation of `Query-Gap-Hamming` from a `(1 + ε)`-approximation to
`|⋃ X_i ∪ ⋃ Y_i|` at `ℓ = ⌊1 / (36 ε²)⌋₊` (`main-arxiv.tex:710-714`). -/
theorem decide_gapHamming_of_isEpsApprox {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6)
    (π τ : Fin ⌊1 / (36 * ε ^ 2)⌋₊ → Equiv.Perm (Fin n))
    (x y : SignVec ⌊1 / (36 * ε ^ 2)⌋₊) {ρ : ℝ}
    (hρ : IsEpsApprox ε
      (((Finset.univ : Finset (Fin (2 * n))).biUnion
        (discreteFamily n ⌊1 / (36 * ε ^ 2)⌋₊ π τ x y)).card : ℝ) ρ) :
    let ℓ := ⌊1 / (36 * ε ^ 2)⌋₊
    let est : ℝ := ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - ρ) * (2 / (n : ℝ))
    (IsGapHammingYes x y → 0 < est) ∧ (IsGapHammingNo x y → est ≤ 0) := by
  dsimp only
  let ℓ : ℕ := ⌊1 / (36 * ε ^ 2)⌋₊
  have h1_le_inv : (1 : ℝ) ≤ 1 / (36 * ε ^ 2) := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hℓ_ge1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : 1 / (36 * ε ^ 2) < 1 := by
      have := Nat.lt_floor_add_one (1 / (36 * ε ^ 2))
      change 1 / (36 * ε ^ 2) < (ℓ : ℝ) + 1 at this
      rw [h0] at this; simpa using this
    linarith)
  have hℓ_le : (ℓ : ℝ) ≤ 1 / (36 * ε ^ 2) := Nat.floor_le (by positivity)
  have h6ε_le : 6 * ε * Real.sqrt ℓ ≤ 1 := by
    have hsq : (6 * ε * Real.sqrt ℓ) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
      have h36 : 36 * ε ^ 2 * (ℓ : ℝ) ≤ 1 := by
        calc 36 * ε ^ 2 * (ℓ : ℝ) ≤ 36 * ε ^ 2 * (1 / (36 * ε ^ 2)) :=
              mul_le_mul_of_nonneg_left hℓ_le (by positivity)
          _ = 1 := by field_simp
      linarith
    nlinarith [show (0 : ℝ) ≤ 6 * ε * Real.sqrt ℓ by positivity]
  have h6εℓ : 6 * ε * (ℓ : ℝ) ≤ Real.sqrt ℓ := by
    calc 6 * ε * (ℓ : ℝ) = (6 * ε * Real.sqrt ℓ) * Real.sqrt ℓ := by
          rw [mul_assoc (6 * ε), Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
      _ ≤ 1 * Real.sqrt ℓ := mul_le_mul_of_nonneg_right h6ε_le (Real.sqrt_nonneg _)
      _ = Real.sqrt ℓ := one_mul _
  have hV := card_union_discreteFamily hn π τ x y
  let V : ℝ := (((Finset.univ : Finset (Fin (2 * n))).biUnion
    (discreteFamily n ℓ π τ x y)).card : ℝ)
  have hV_eq : V = (5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * signInnerProd x y :=
    hV
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hest_diff :
      |((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - ρ) * (2 / (n : ℝ)) - signInnerProd x y| ≤
        (2 / (n : ℝ)) * (ε * V) := by
    have hrew : ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - ρ) * (2 / (n : ℝ)) - signInnerProd x y =
        (2 / (n : ℝ)) * (V - ρ) := by
      rw [hV_eq]; field_simp; ring
    have hρ' : IsEpsApprox ε V ρ := hρ
    rw [hrew, abs_mul, abs_of_pos (show (0 : ℝ) < 2 / (n : ℝ) by positivity), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (isEpsApprox_iff.mp hρ') (by positivity)
  constructor
  · intro hyes
    rw [isGapHammingYes_iff] at hyes
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ℓ := Real.sqrt_pos.mpr (by positivity)
    have hV_lt : V < (5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) := by
      rw [hV_eq]; nlinarith
    have hbound : (2 / (n : ℝ)) * (ε * V) < 5 * ε * (ℓ : ℝ) := by
      have h1 : (2 / (n : ℝ)) * (ε * ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ))) = 5 * ε * (ℓ : ℝ) := by
        field_simp
      rw [← h1]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hV_lt hε0) (by positivity)
    have hlt_sqrt : (2 / (n : ℝ)) * (ε * V) < Real.sqrt ℓ := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      linarith [hbound, h6εℓ, show 5 * ε * (ℓ : ℝ) < 6 * ε * (ℓ : ℝ) by nlinarith]
    linarith [(abs_lt.mp (hest_diff.trans_lt hlt_sqrt)).1]
  · intro hno
    rw [isGapHammingNo_iff] at hno
    have hinner_ge : -(ℓ : ℝ) ≤ signInnerProd x y := (abs_le.mp (abs_signInnerProd_le x y)).1
    have hV_le : V ≤ 3 * (n : ℝ) * (ℓ : ℝ) := by rw [hV_eq]; nlinarith
    have hbound : (2 / (n : ℝ)) * (ε * V) ≤ 6 * ε * (ℓ : ℝ) := by
      have h1 : (2 / (n : ℝ)) * (ε * (3 * (n : ℝ) * (ℓ : ℝ))) = 6 * ε * (ℓ : ℝ) := by
        field_simp; ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_le hε0.le) (by positivity)
    have habs := abs_le.mp (hest_diff.trans (hbound.trans h6εℓ))
    linarith [habs.2]

/-! ## Algorithm 3 (`alg:oracle`): Literal Counterexample & Repaired Exact Oracle -/

/-- Literal printed `Contains((a, b), X_i)` formula from Algorithm 3 (`main-arxiv.tex:723`),
using `j := ⌊a / n⌋`, `s := a - j n`, and `x_i = b`. Refuted by `not_oracleContains_literal`. -/
def oracleContainsLiteral {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (a b : ℤ) (i : Fin n) : Bool :=
  if (a, b) ∈ baseRow n ℓ then true
  else
    let j : ℤ := a / (n : ℤ)
    let s : ℤ := a - j * (n : ℤ)
    if h : 1 ≤ j ∧ j ≤ (ℓ : ℤ) ∧ 1 ≤ s ∧ s ≤ (n : ℤ) then
      if (π ⟨(j - 1).toNat, by omega⟩ i).1 + 1 = s.toNat then
        if hi : i.1 < ℓ then decide ((x ⟨i.1, hi⟩ : ℤ) = b) else false
      else false
    else false

/-- **Case 1 Counterexample (`alg:oracle`, `main-arxiv.tex:723`)**: the literal printed `Contains`
formula in Algorithm 3 fails on valid inputs for both reasons:
(1) when `π_j(i) = n` (`a = (j + 1) n`), `⌊a / n⌋ = j + 1` gives `s = 0 ∉ [n]`; and
(2) even when `π_j(i) < n`, checking `x_i = b` instead of `x_j = b` returns `false` when
`x_i ≠ x_j`. -/
theorem not_oracleContains_literal :
    ∃ (π : Fin 2 → Equiv.Perm (Fin 2)) (x : SignVec 2),
      -- Witness 1: `π_j(i) = n` (`a = 4`, `b = 1`, `i = 1`), where `⌊4 / 2⌋ = 2` gives `s = 0`.
      ((4, 1) ∈ discreteObj 2 2 π x ⟨1, by omega⟩ ∧
        oracleContainsLiteral π x 4 1 ⟨1, by omega⟩ = false) ∧
      -- Witness 2: `π_j(i) = 1 < n` (`a = 5`, `b = -1`, `i = 0`), where `x_i ≠ x_j`.
      ((5, -1) ∈ discreteObj 2 2 π x ⟨0, by omega⟩ ∧
        oracleContainsLiteral π x 5 (-1) ⟨0, by omega⟩ = false) := by
  let π : Fin 2 → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl _
  let x : SignVec 2 := fun j ↦ if j.1 = 0 then posSign else negSign
  refine ⟨π, x, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [discreteObj, Finset.mem_union]
    refine Or.inr (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩)
    simp [π, x]
  · simp [oracleContainsLiteral, baseRow]
  · simp only [discreteObj, Finset.mem_union]
    refine Or.inr (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩)
    simp [π, x]
  · simp [oracleContainsLiteral, baseRow, π, x]

/-- Decode `a ∈ {n + 1, …, n ℓ + n}` into `(j, s) ∈ Fin ℓ × Fin n` satisfying
`a = (j + 1) n + (s + 1)` (equivalently `j + 1 = ⌊(a - 1) / n⌋` and `s + 1 = a - (j + 1) n`). -/
def decodeBlockShift (n ℓ : ℕ) (a : ℤ) : Option (Fin ℓ × Fin n) :=
  if h : 1 ≤ n ∧ ((n + 1 : ℕ) : ℤ) ≤ a ∧ a ≤ ((n * ℓ + n : ℕ) : ℤ) then
    let k : ℕ := (a - (n + 1 : ℕ)).toNat
    have hk_eq : (k : ℤ) = a - (n + 1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have hk_lt : k < ℓ * n := by
      have : (k : ℤ) < ((ℓ * n : ℕ) : ℤ) := by
        have : ((n * ℓ + n : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) < ((ℓ * n : ℕ) : ℤ) := by
          push_cast; nlinarith
        linarith
      exact_mod_cast this
    some (⟨k / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨k % n, Nat.mod_lt k (by omega)⟩)
  else none

/-- Exact inverse property of `decodeBlockShift`. -/
theorem decodeBlockShift_eq_some_iff {n ℓ : ℕ} (hn : 1 ≤ n) (a : ℤ) (j : Fin ℓ) (s : Fin n) :
    decodeBlockShift n ℓ a = some (j, s) ↔ a = (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) := by
  unfold decodeBlockShift
  constructor
  · intro h
    split_ifs at h with hc
    injection h with hpair
    have hj : (a - (n + 1 : ℕ)).toNat / n = j.1 := congrArg (fun p ↦ p.1.1) hpair
    have hs : (a - (n + 1 : ℕ)).toNat % n = s.1 := congrArg (fun p ↦ p.2.1) hpair
    let k := (a - (n + 1 : ℕ)).toNat
    have hk : (k : ℤ) = a - (n + 1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
    dsimp only [k] at hdiv
    have hnat : (j.1 + 1) * n + (s.1 + 1) = k + (n + 1) := by
      rw [← hj, ← hs]; dsimp only [k]; nlinarith
    have hcast : (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) = (k : ℤ) + ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  · rintro rfl
    have hlo : ((n + 1 : ℕ) : ℤ) ≤ (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) := by
      have : 1 * n ≤ (j.1 + 1) * n := Nat.mul_le_mul_right n (by omega)
      exact_mod_cast (show n + 1 ≤ (j.1 + 1) * n + (s.1 + 1) by omega)
    have hhi : (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) ≤ ((n * ℓ + n : ℕ) : ℤ) := by
      have hj : (j.1 + 1) * n ≤ ℓ * n := Nat.mul_le_mul_right n j.2
      have hs : s.1 + 1 ≤ n := s.2
      exact_mod_cast (show (j.1 + 1) * n + (s.1 + 1) ≤ n * ℓ + n by nlinarith)
    have hc : 1 ≤ n ∧ ((n + 1 : ℕ) : ℤ) ≤ (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) ∧
        (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) ≤ ((n * ℓ + n : ℕ) : ℤ) := ⟨hn, hlo, hhi⟩
    have hsub : ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).toNat =
        j.1 * n + s.1 := by
      have heq : (((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) =
          ((j.1 * n + s.1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [heq]; exact Int.toNat_natCast _
    split_ifs
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rw [hsub, mul_comm j.1 n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.2, add_zero]
    · rw [hsub, mul_comm j.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]

/-- Repaired exact `Contains((a, b), X_i)` oracle for Algorithm 3 (`main-arxiv.tex:723`),
computing `(j, s)` via `decodeBlockShift` and testing `x j = b`. -/
def oracleContains {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (p : ℤ × ℤ) (i : Fin n) : Bool :=
  if p ∈ baseRow n ℓ then true
  else
    match decodeBlockShift n ℓ p.1 with
    | none => false
    | some (j, s) =>
        if π j i = s then decide ((x j : ℤ) = p.2) else false

/-- Exact correctness of the repaired `oracleContains` (`main-arxiv.tex:716, 723`). -/
theorem oracleContains_iff {n ℓ : ℕ} (hn : 1 ≤ n) (π : Fin ℓ → Equiv.Perm (Fin n))
    (x : SignVec ℓ) (p : ℤ × ℤ) (i : Fin n) :
    oracleContains π x p i = true ↔ p ∈ discreteObj n ℓ π x i := by
  unfold oracleContains discreteObj
  by_cases hR : p ∈ baseRow n ℓ
  · simp [hR]
  · simp only [hR, ↓reduceIte, Finset.mem_union, false_or, Finset.mem_image, Finset.mem_univ,
      true_and]
    cases hd : decodeBlockShift n ℓ p.1 with
    | none =>
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro j hEq
        have hsome := (decodeBlockShift_eq_some_iff hn p.1 j (π j i)).mpr
          (congrArg Prod.fst hEq).symm
        rw [hd] at hsome; cases hsome
    | some js =>
        rcases js with ⟨j, s⟩
        have hp1 := (decodeBlockShift_eq_some_iff hn p.1 j s).mp hd
        by_cases hπ : π j i = s
        · simp only [hπ, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro hb
            exact ⟨j, Prod.ext (by rw [hp1, hπ]) hb⟩
          · rintro ⟨j', hj'⟩
            have hnat : (j'.1 + 1) * n + ((π j' i).1 + 1) = (j.1 + 1) * n + (s.1 + 1) :=
              Int.ofNat.inj ((congrArg Prod.fst hj').trans hp1)
            have hj_eq : j' = j :=
              congrArg Prod.fst
                (blockShift_injective n ℓ (a₁ := (j', π j' i)) (a₂ := (j, s)) hnat)
            subst hj_eq
            exact congrArg Prod.snd hj'
        · simp only [hπ, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
          intro j' hj'
          have hnat : (j'.1 + 1) * n + ((π j' i).1 + 1) = (j.1 + 1) * n + (s.1 + 1) :=
            Int.ofNat.inj ((congrArg Prod.fst hj').trans hp1)
          have hpair := blockShift_injective n ℓ (a₁ := (j', π j' i)) (a₂ := (j, s)) hnat
          have hj_eq : j' = j := congrArg Prod.fst hpair
          subst hj_eq
          exact hπ (congrArg Prod.snd hpair)

/-- Sampling map of Algorithm 3 (`main-arxiv.tex:722`): given `(j, s, c)` in
`Fin ℓ × Fin n × Fin (n+1)`, returns `((j+1)n + π_j(i) + 1, x_j)` if `c = 0`,
else `((j+1)n + s + 1, 0)`. -/
def oracleSamplePt {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (i : Fin n) (j : Fin ℓ) (s : Fin n) (c : Fin (n + 1)) : ℤ × ℤ :=
  if c.1 = 0 then ((((j.1 + 1) * n + ((π j i).1 + 1) : ℕ) : ℤ), (x j : ℤ))
  else ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ))

/-- Evaluating `oracleSamplePt` when `c = 0` (`main-arxiv.tex:722`). -/
theorem oracleSamplePt_of_eq_zero {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (i : Fin n) (j : Fin ℓ) (s : Fin n) {c : Fin (n + 1)} (hc : c.1 = 0) :
    oracleSamplePt π x i j s c = ((((j.1 + 1) * n + ((π j i).1 + 1) : ℕ) : ℤ), (x j : ℤ)) := by
  simp [oracleSamplePt, hc]

/-- Evaluating `oracleSamplePt` when `c ≠ 0` (`main-arxiv.tex:722`). -/
theorem oracleSamplePt_of_ne_zero {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (i : Fin n) (j : Fin ℓ) (s : Fin n) {c : Fin (n + 1)} (hc : c.1 ≠ 0) :
    oracleSamplePt π x i j s c = ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ)) := by
  simp [oracleSamplePt, hc]

/-- Every point produced by `oracleSamplePt` belongs to `discreteObj n ℓ π x i`. -/
theorem oracleSamplePt_mem {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (i : Fin n) (j : Fin ℓ) (s : Fin n) (c : Fin (n + 1)) :
    oracleSamplePt π x i j s c ∈ discreteObj n ℓ π x i := by
  unfold oracleSamplePt discreteObj
  split_ifs
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩))

/-- Exact uniform fiber size: for every `p ∈ discreteObj n ℓ π x i`, exactly `n` triples
`(j, s, c) ∈ Fin ℓ × Fin n × Fin (n + 1)` map to `p` under `oracleSamplePt`. -/
theorem card_fiber_oracleSamplePt {n ℓ : ℕ} (π : Fin ℓ → Equiv.Perm (Fin n)) (x : SignVec ℓ)
    (i : Fin n) {p : ℤ × ℤ} (hp : p ∈ discreteObj n ℓ π x i) :
    (Finset.univ.filter fun jsc : Fin ℓ × Fin n × Fin (n + 1) ↦
        oracleSamplePt π x i jsc.1 jsc.2.1 jsc.2.2 = p).card = n := by
  rcases Finset.mem_union.mp hp with hR | hX
  · rcases Finset.mem_image.mp hR with ⟨⟨j₀, s₀⟩, _, rfl⟩
    have hfilt : (Finset.univ.filter fun jsc : Fin ℓ × Fin n × Fin (n + 1) ↦
          oracleSamplePt π x i jsc.1 jsc.2.1 jsc.2.2 =
            ((((j₀.1 + 1) * n + (s₀.1 + 1) : ℕ) : ℤ), (0 : ℤ))) =
        Finset.univ.image (fun r : Fin n ↦ (j₀, s₀, (⟨r.1 + 1, by omega⟩ : Fin (n + 1)))) := by
      ext ⟨j, s, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        unfold oracleSamplePt at h
        split_ifs at h with hc0
        · have hy : (x j : ℤ) = 0 := congrArg Prod.snd h
          rcases (x j).2 with hx | hx <;> omega
        · have hnat : (j.1 + 1) * n + (s.1 + 1) = (j₀.1 + 1) * n + (s₀.1 + 1) :=
            Int.ofNat.inj (congrArg Prod.fst h)
          have hjs := blockShift_injective n ℓ (a₁ := (j, s)) (a₂ := (j₀, s₀)) hnat
          have hj : j = j₀ := congrArg Prod.fst hjs
          have hs : s = s₀ := congrArg Prod.snd hjs
          refine ⟨⟨c.1 - 1, by omega⟩, ?_⟩
          have hc_eq : (⟨(⟨c.1 - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ : Fin (n + 1)) = c :=
            Fin.ext (by dsimp only; omega)
          exact Prod.ext hj.symm (Prod.ext hs.symm hc_eq)
      · rintro ⟨r, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hsc⟩
        rcases Prod.mk.inj hsc with ⟨rfl, rfl⟩
        simp [oracleSamplePt]
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have hc : (⟨r₁.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨r₂.1 + 1, by omega⟩ :=
        congrArg (fun t ↦ t.2.2) h
      have hv := congrArg Fin.val hc
      dsimp only at hv
      exact Fin.ext (by omega)
  · rcases Finset.mem_image.mp hX with ⟨j₀, _, rfl⟩
    have hfilt : (Finset.univ.filter fun jsc : Fin ℓ × Fin n × Fin (n + 1) ↦
          oracleSamplePt π x i jsc.1 jsc.2.1 jsc.2.2 =
            ((((j₀.1 + 1) * n + ((π j₀ i).1 + 1) : ℕ) : ℤ), (x j₀ : ℤ))) =
        Finset.univ.image (fun s : Fin n ↦ (j₀, s, (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))) := by
      ext ⟨j, s, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        unfold oracleSamplePt at h
        split_ifs at h with hc0
        · have hnat : (j.1 + 1) * n + ((π j i).1 + 1) = (j₀.1 + 1) * n + ((π j₀ i).1 + 1) :=
            Int.ofNat.inj (congrArg Prod.fst h)
          have hj : j = j₀ :=
            congrArg Prod.fst
              (blockShift_injective n ℓ (a₁ := (j, π j i)) (a₂ := (j₀, π j₀ i)) hnat)
          exact ⟨s, Prod.ext hj.symm (Prod.ext rfl (Fin.ext hc0.symm))⟩
        · have hy : (0 : ℤ) = (x j₀ : ℤ) := congrArg Prod.snd h
          rcases (x j₀).2 with hx | hx <;> omega
      · rintro ⟨s', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hsc⟩
        rcases Prod.mk.inj hsc with ⟨rfl, rfl⟩
        simp [oracleSamplePt]
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro s₁ s₂ h
      exact congrArg (fun t ↦ t.2.1) h

/-! ## Discrete Union Query Execution Semantics (`main-arxiv.tex:675-681`) -/

/-- Sample draw array supplying an independent uniform random point from every nonempty discrete
object `O i` at each of the `q` queries. -/
abbrev DiscreteSampleDraw {N : ℕ} (O : Fin N → Finset (ℤ × ℤ)) (q : ℕ) : Type :=
  Fin q → (i : Fin N) → { p : ℤ × ℤ // p ∈ O i }

/-- Uniform finite probability measure on `DiscreteSampleDraw O q`. -/
noncomputable def discreteSampleMeasure {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (hO : ∀ i, (O i).Nonempty) (q : ℕ) : Measure (DiscreteSampleDraw O q) :=
  have : Nonempty (DiscreteSampleDraw O q) := ⟨fun _ i ↦ ⟨(hO i).choose, (hO i).choose_spec⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (DiscreteSampleDraw O q)).toMeasure

instance instIsProbabilityMeasure_discreteSampleMeasure {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (hO : ∀ i, (O i).Nonempty) (q : ℕ) :
    IsProbabilityMeasure (discreteSampleMeasure O hO q) := by
  unfold discreteSampleMeasure; infer_instance

/-- Uniform-PMF representation of `discreteSampleMeasure`. -/
theorem discreteSampleMeasure_eq {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (hO : ∀ i, (O i).Nonempty) (q : ℕ) [Nonempty (DiscreteSampleDraw O q)] :
    discreteSampleMeasure O hO q =
      (Cslib.Probability.PMF.uniformOfFintype (DiscreteSampleDraw O q)).toMeasure := by
  unfold discreteSampleMeasure; rfl

/-- Answer a single discrete union query using `O` and the `t`-th sample draw array. -/
def discreteAnswerCmd {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (draw : (i : Fin N) → { p : ℤ × ℤ // p ∈ O i }) :
    UnionQueryCmd N (ℤ × ℤ) → UnionQueryResp (ℤ × ℤ)
  | .askVolume i => .volResp ((O i).card : ℝ)
  | .askSample i => .sampleResp (draw i).1
  | .askContains pt i => .containsResp (decide (pt ∈ O i))

/-- `discreteAnswerCmd` on a volume query. -/
theorem discreteAnswerCmd_askVolume {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (draw : (i : Fin N) → { p : ℤ × ℤ // p ∈ O i }) (i : Fin N) :
    discreteAnswerCmd O draw (.askVolume i) = .volResp ((O i).card : ℝ) := by rfl

/-- `discreteAnswerCmd` on a sample query. -/
theorem discreteAnswerCmd_askSample {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (draw : (i : Fin N) → { p : ℤ × ℤ // p ∈ O i }) (i : Fin N) :
    discreteAnswerCmd O draw (.askSample i) = .sampleResp (draw i).1 := by rfl

/-- `discreteAnswerCmd` on a containment query. -/
theorem discreteAnswerCmd_askContains {N : ℕ} (O : Fin N → Finset (ℤ × ℤ))
    (draw : (i : Fin N) → { p : ℤ × ℤ // p ∈ O i }) (pt : ℤ × ℤ) (i : Fin N) :
    discreteAnswerCmd O draw (.askContains pt i) = .containsResp (decide (pt ∈ O i)) := by rfl

/-- Prefix of the first `k ≤ q` discrete oracle responses. -/
def discreteExecPrefix {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ))
    (ω : Ω) (draws : DiscreteSampleDraw O q) :
    (k : ℕ) → k ≤ q → (Fin k → UnionQueryResp (ℤ × ℤ))
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := discreteExecPrefix alg O ω draws k (Nat.le_of_succ_le hk)
      let t : Fin q := ⟨k, hk⟩
      let cmd := alg.step t (ω, prev)
      Fin.snoc prev (discreteAnswerCmd O (draws t) cmd)

/-- Base case (`k = 0`) of `discreteExecPrefix`. -/
theorem discreteExecPrefix_zero {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ))
    (ω : Ω) (draws : DiscreteSampleDraw O q) (h0 : 0 ≤ q) :
    discreteExecPrefix alg O ω draws 0 h0 = Fin.elim0 := by rfl

/-- Step case (`k + 1`) of `discreteExecPrefix`. -/
theorem discreteExecPrefix_succ {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ))
    (ω : Ω) (draws : DiscreteSampleDraw O q) {k : ℕ} (hk : k + 1 ≤ q) :
    discreteExecPrefix alg O ω draws (k + 1) hk =
      Fin.snoc (discreteExecPrefix alg O ω draws k (Nat.le_of_succ_le hk))
        (discreteAnswerCmd O (draws ⟨k, hk⟩)
          (alg.step ⟨k, hk⟩ (ω, discreteExecPrefix alg O ω draws k (Nat.le_of_succ_le hk)))) := by
  rfl

/-- Final volume estimate output by `alg` on discrete objects `O`. -/
def discreteExecFinish {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ))
    (ω : Ω) (draws : DiscreteSampleDraw O q) : ℝ :=
  alg.finish (ω, discreteExecPrefix alg O ω draws q le_rfl)

/-- Unfolding lemma for `discreteExecFinish`. -/
theorem discreteExecFinish_eq {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ))
    (ω : Ω) (draws : DiscreteSampleDraw O q) :
    discreteExecFinish alg O ω draws =
      alg.finish (ω, discreteExecPrefix alg O ω draws q le_rfl) := by rfl

/-- Discrete measurability of `UnionQueryCmd N (ℤ × ℤ)`. -/
theorem discreteMeasurableSpace_unionQueryCmd_int (N : ℕ) :
    DiscreteMeasurableSpace (UnionQueryCmd N (ℤ × ℤ)) := by
  have hsing : ∀ c : UnionQueryCmd N (ℤ × ℤ),
      MeasurableSet ({c} : Set (UnionQueryCmd N (ℤ × ℤ))) := by
    intro c
    let _ : MeasurableSpace (Fin N) := ⊤
    refine ⟨{unionQueryCmdEquiv N (ℤ × ℤ) c}, ?_, by ext x; simp⟩
    cases c with
    | askVolume i =>
        simpa only [unionQueryCmdEquiv_askVolume, Set.image_singleton] using
          MeasurableSet.inl_image (s := ({i} : Set (Fin N))) trivial
    | askSample i =>
        simpa only [unionQueryCmdEquiv_askSample, Set.image_singleton] using
          MeasurableSet.inr_image (MeasurableSet.inl_image (s := ({i} : Set (Fin N))) trivial)
    | askContains p i =>
        have hp : MeasurableSet ({p} : Set (ℤ × ℤ)) := MeasurableSet.singleton p
        have hi : MeasurableSet ({i} : Set (Fin N)) := trivial
        have hpi : MeasurableSet ({(p, i)} : Set ((ℤ × ℤ) × Fin N)) := by
          rw [← Set.singleton_prod_singleton]
          exact hp.prod hi
        simpa only [unionQueryCmdEquiv_askContains, Set.image_singleton] using
          MeasurableSet.inr_image (MeasurableSet.inr_image hpi)
  have : MeasurableSingletonClass (UnionQueryCmd N (ℤ × ℤ)) := ⟨hsing⟩
  have : Countable (UnionQueryCmd N (ℤ × ℤ)) :=
    (unionQueryCmdEquiv N (ℤ × ℤ)).countable_iff.mpr inferInstance
  exact ⟨fun s ↦ (Set.to_countable s).measurableSet⟩

/-- Measurability of `discreteExecPrefix` in `ω` for fixed `draws`. -/
theorem measurable_discreteExecPrefix {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ))
    (draws : DiscreteSampleDraw O q) :
    ∀ (k : ℕ) (hk : k ≤ q), Measurable fun ω : Ω ↦ discreteExecPrefix alg O ω draws k hk
  | 0, _ => measurable_const
  | k + 1, hk => by
      have hprev := measurable_discreteExecPrefix alg O draws k (Nat.le_of_succ_le hk)
      let t : Fin q := ⟨k, hk⟩
      have hcmd : Measurable fun ω : Ω ↦
          alg.step t (ω, discreteExecPrefix alg O ω draws k (Nat.le_of_succ_le hk)) :=
        (alg.measurable_step t).comp (measurable_id.prodMk hprev)
      have hans : Measurable fun ω : Ω ↦
          discreteAnswerCmd O (draws t)
            (alg.step t (ω, discreteExecPrefix alg O ω draws k (Nat.le_of_succ_le hk))) := by
        have := discreteMeasurableSpace_unionQueryCmd_int N
        exact (Measurable.of_discrete (f := discreteAnswerCmd O (draws t))).comp hcmd
      refine Measurable.of_eval fun j ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [discreteExecPrefix, Fin.snoc_last] using hans
      · have heq : (fun ω : Ω ↦ discreteExecPrefix alg O ω draws (k + 1) hk i.castSucc) =
            fun ω ↦ discreteExecPrefix alg O ω draws k (Nat.le_of_succ_le hk) i := by
          funext ω; simp only [discreteExecPrefix, Fin.snoc_castSucc]
        rw [heq]
        exact (measurable_pi_apply i).comp hprev

/-- Measurability of `discreteExecFinish` on `Ω × DiscreteSampleDraw O q`. -/
theorem measurable_discreteExecFinish {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (O : Fin N → Finset (ℤ × ℤ)) :
    Measurable fun p : Ω × DiscreteSampleDraw O q ↦ discreteExecFinish alg O p.1 p.2 := by
  refine measurable_from_prod_countable_left fun draws ↦ ?_
  exact alg.measurable_finish.comp
    (measurable_id.prodMk (measurable_discreteExecPrefix alg O draws q le_rfl))

/-- A `q`-query `RandomizedUnionQueryAlg` solves discrete equiponderous union volume estimation
in `ℤ^2` (`main-arxiv.tex:674-681`) if on every equiponderous family `O : Fin N → Finset (ℤ × ℤ)`
of nonempty subsets it outputs a `(1 + ε)`-approximation to `|⋃ O_i|` with probability `≥ 2/3`. -/
def SolvesDiscreteUnionVolume {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q) (ε : ℝ) : Prop :=
  ∀ (O : Fin N → Finset (ℤ × ℤ)) (hO : ∀ i, (O i).Nonempty)
    (_hequip : ∀ i j, (O i).card = (O j).card),
    ENNReal.ofReal (2 / 3) ≤
      (P.prod (discreteSampleMeasure O hO q))
        {p | IsEpsApprox ε (((Finset.univ : Finset (Fin N)).biUnion O).card : ℝ)
          (discreteExecFinish alg O p.1 p.2)}

/-- Instantiating `SolvesDiscreteUnionVolume` on a concrete equiponderous discrete family. -/
theorem solvesDiscreteUnionVolume_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N q : ℕ}
    {alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q} {ε : ℝ}
    (hsolve : SolvesDiscreteUnionVolume P alg ε)
    (O : Fin N → Finset (ℤ × ℤ)) (hO : ∀ i, (O i).Nonempty)
    (hequip : ∀ i j, (O i).card = (O j).card) :
    ENNReal.ofReal (2 / 3) ≤
      (P.prod (discreteSampleMeasure O hO q))
        {p | IsEpsApprox ε (((Finset.univ : Finset (Fin N)).biUnion O).card : ℝ)
          (discreteExecFinish alg O p.1 p.2)} :=
  hsolve O hO hequip

/-- Characterization of `SolvesDiscreteUnionVolume`. -/
theorem solvesDiscreteUnionVolume_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N q : ℕ}
    {alg : RandomizedUnionQueryAlg Ω N (ℤ × ℤ) q} {ε : ℝ} :
    SolvesDiscreteUnionVolume P alg ε ↔
      ∀ (O : Fin N → Finset (ℤ × ℤ)) (hO : ∀ i, (O i).Nonempty)
        (_hequip : ∀ i j, (O i).card = (O j).card),
        ENNReal.ofReal (2 / 3) ≤
          (P.prod (discreteSampleMeasure O hO q))
            {p | IsEpsApprox ε (((Finset.univ : Finset (Fin N)).biUnion O).card : ℝ)
              (discreteExecFinish alg O p.1 p.2)} := by rfl

/-! ## Algorithm 3 Execution, Exact Coupling, and Reduction to Lemmas 6 & 7 -/

/-- Randomness tape of Algorithm 3 (`main-arxiv.tex:700-725`):
(1) `perms`: secret permutations `π` (`false`) and `τ` (`true`),
(2) `bs`: per-query uniform `(j, s)` pairs for `Sample` queries, and
(3) `coins`: per-`(side, j)` per-hit uniform coins `c ∈ Fin (n + 1)` where `c = 0` triggers the
`1 / (n + 1)` branch. -/
@[ext]
structure OracleRand (n ℓ q : ℕ) where
  /-- Secret permutations `π` (`false`) and `τ` (`true`). -/
  perms : Bool → Fin ℓ → Equiv.Perm (Fin n)
  /-- Per-query uniform block-and-shift pairs `(j, s)` for `Sample` queries. -/
  bs : Fin q → Fin ℓ × Fin n
  /-- Per-`(side, j)` per-hit uniform coins `c ∈ Fin (n + 1)`. -/
  coins : Bool → Fin ℓ → Fin q → Fin (n + 1)

/-- Equivalence between `OracleRand n ℓ q` and its product representation. -/
def oracleRandEquiv (n ℓ q : ℕ) :
    OracleRand n ℓ q ≃
      (Bool → Fin ℓ → Equiv.Perm (Fin n)) ×
      ((Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1))) where
  toFun r := (r.perms, (r.bs, r.coins))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `oracleRandEquiv` on an `OracleRand`. -/
@[simp]
theorem oracleRandEquiv_apply {n ℓ q : ℕ} (r : OracleRand n ℓ q) :
    oracleRandEquiv n ℓ q r = (r.perms, (r.bs, r.coins)) := by rfl

/-- Evaluation of `(oracleRandEquiv n ℓ q).symm` on a tuple. -/
@[simp]
theorem oracleRandEquiv_symm_apply {n ℓ q : ℕ}
    (p : (Bool → Fin ℓ → Equiv.Perm (Fin n)) ×
      ((Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1)))) :
    (oracleRandEquiv n ℓ q).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

instance instFintype_oracleRand {n ℓ q : ℕ} : Fintype (OracleRand n ℓ q) :=
  Fintype.ofEquiv _ (oracleRandEquiv n ℓ q).symm

instance instMeasurableSpace_oracleRand {n ℓ q : ℕ} : MeasurableSpace (OracleRand n ℓ q) := ⊤

instance instDiscreteMeasurableSpace_oracleRand {n ℓ q : ℕ} :
    DiscreteMeasurableSpace (OracleRand n ℓ q) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `OracleRand n ℓ q`. -/
noncomputable def oracleRandMeasure {n ℓ q : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    Measure (OracleRand n ℓ q) :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (OracleRand n ℓ q) :=
    ⟨(oracleRandEquiv n ℓ q).symm (Classical.arbitrary _)⟩
  (Cslib.Probability.PMF.uniformOfFintype (OracleRand n ℓ q)).toMeasure

/-- Uniform-PMF representation of `oracleRandMeasure`. -/
theorem oracleRandMeasure_eq {n ℓ q : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    [Nonempty (OracleRand n ℓ q)] :
    oracleRandMeasure (q := q) hn hℓ =
      (Cslib.Probability.PMF.uniformOfFintype (OracleRand n ℓ q)).toMeasure := by
  unfold oracleRandMeasure; rfl

instance instIsProbabilityMeasure_oracleRandMeasure {n ℓ q : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    IsProbabilityMeasure (oracleRandMeasure (q := q) hn hℓ) := by
  unfold oracleRandMeasure; infer_instance

/-- Helper splitting `idx : Fin (2 * n)` into `(side, i) : Bool × Fin n`. -/
def splitSideIdx {n : ℕ} (idx : Fin (2 * n)) : Bool × Fin n :=
  if h : idx.1 < n then (false, ⟨idx.1, h⟩) else (true, ⟨idx.1 - n, by omega⟩)

/-- State maintained across `k` queries of Algorithm 3: response prefix, hit counter per
`(side, j)`, and whether bit `(side, j)` has been accessed. -/
structure OracleState (ℓ k : ℕ) where
  /-- Responses to the first `k` queries. -/
  resps : Fin k → UnionQueryResp (ℤ × ℤ)
  /-- Number of queries hitting `(side, j)` so far. -/
  hits : Bool → Fin ℓ → ℕ
  /-- Whether bit `(side, j)` (`x_j` or `y_j`) was accessed so far. -/
  accessed : Bool → Fin ℓ → Bool

/-- Advance Algorithm 3 by one query `t = ⟨k, hk⟩` given `(perms, bs, coins)` and `(x, y)`. -/
@[expose]
def oracleStepState {n ℓ q k : ℕ} (hk : k < q)
    (perms : Bool → Fin ℓ → Equiv.Perm (Fin n))
    (bs : Fin q → Fin ℓ × Fin n)
    (coins : Bool → Fin ℓ → Fin q → Fin (n + 1))
    (x y : SignVec ℓ) (cmd : UnionQueryCmd (2 * n) (ℤ × ℤ))
    (st : OracleState ℓ k) : OracleState ℓ (k + 1) :=
  let vec : Bool → SignVec ℓ := fun side ↦ if side then y else x
  match cmd with
  | .askVolume _ =>
      ⟨Fin.snoc st.resps (.volResp (((n + 1) * ℓ : ℕ) : ℝ)), st.hits, st.accessed⟩
  | .askSample idx =>
      let (side, i) := splitSideIdx idx
      let (j, s) := bs ⟨k, hk⟩
      let r := st.hits side j
      let c : Fin (n + 1) := if hr : r < q then coins side j ⟨r, hr⟩ else ⟨0, Nat.succ_pos n⟩
      let pt := oracleSamplePt (perms side) (vec side) i j s c
      let hits' := fun sd j' ↦ if sd = side ∧ j' = j then r + 1 else st.hits sd j'
      let acc' := fun sd j' ↦
        if sd = side ∧ j' = j ∧ c.1 = 0 then true else st.accessed sd j'
      ⟨Fin.snoc st.resps (.sampleResp pt), hits', acc'⟩
  | .askContains p idx =>
      let (side, i) := splitSideIdx idx
      if p ∈ baseRow n ℓ then
        ⟨Fin.snoc st.resps (.containsResp true), st.hits, st.accessed⟩
      else
        match decodeBlockShift n ℓ p.1 with
        | none =>
            ⟨Fin.snoc st.resps (.containsResp false), st.hits, st.accessed⟩
        | some (j, s) =>
            let r := st.hits side j
            let hits' := fun sd j' ↦ if sd = side ∧ j' = j then r + 1 else st.hits sd j'
            if perms side j i = s then
              let ans := decide ((vec side j : ℤ) = p.2)
              let acc' := fun sd j' ↦ if sd = side ∧ j' = j then true else st.accessed sd j'
              ⟨Fin.snoc st.resps (.containsResp ans), hits', acc'⟩
            else
              ⟨Fin.snoc st.resps (.containsResp false), hits', st.accessed⟩

/-- Run Algorithm 3 for `k ≤ q` queries on `alg`. -/
@[expose]
def oracleExecState {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) (x y : SignVec ℓ) :
    (k : ℕ) → k ≤ q → OracleState ℓ k
  | 0, _ => ⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩
  | k + 1, hk =>
      let st := oracleExecState alg ω r x y k (Nat.le_of_succ_le hk)
      let cmd := alg.step ⟨k, hk⟩ (ω, st.resps)
      oracleStepState hk r.perms r.bs r.coins x y cmd st

/-- Final volume estimate produced when `alg` interacts with Algorithm 3. -/
@[expose]
def oracleExecFinish {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) (x y : SignVec ℓ) : ℝ :=
  alg.finish (ω, (oracleExecState alg ω r x y q le_rfl).resps)

/-- `oracleStepState` on `askVolume`. -/
theorem oracleStepState_askVolume {n ℓ q k : ℕ} (hk : k < q)
    (perms : Bool → Fin ℓ → Equiv.Perm (Fin n)) (bs : Fin q → Fin ℓ × Fin n)
    (coins : Bool → Fin ℓ → Fin q → Fin (n + 1)) (x y : SignVec ℓ)
    (idx : Fin (2 * n)) (st : OracleState ℓ k) :
    oracleStepState hk perms bs coins x y (.askVolume idx) st =
      ⟨Fin.snoc st.resps (.volResp (((n + 1) * ℓ : ℕ) : ℝ)), st.hits, st.accessed⟩ := by rfl

/-- `oracleStepState` on `askSample`. -/
theorem oracleStepState_askSample {n ℓ q k : ℕ} (hk : k < q)
    (perms : Bool → Fin ℓ → Equiv.Perm (Fin n)) (bs : Fin q → Fin ℓ × Fin n)
    (coins : Bool → Fin ℓ → Fin q → Fin (n + 1)) (x y : SignVec ℓ)
    (idx : Fin (2 * n)) (st : OracleState ℓ k) :
    oracleStepState hk perms bs coins x y (.askSample idx) st =
      let (side, i) := splitSideIdx idx; let (j, s) := bs ⟨k, hk⟩; let r := st.hits side j
      let c : Fin (n + 1) := if hr : r < q then coins side j ⟨r, hr⟩ else ⟨0, Nat.succ_pos n⟩
      ⟨Fin.snoc st.resps (.sampleResp
          (oracleSamplePt (perms side) (if side then y else x) i j s c)),
        fun sd j' ↦ if sd = side ∧ j' = j then r + 1 else st.hits sd j',
        fun sd j' ↦ if sd = side ∧ j' = j ∧ c.1 = 0 then true else st.accessed sd j'⟩ := by rfl

/-- `oracleStepState` on `askContains`. -/
theorem oracleStepState_askContains {n ℓ q k : ℕ} (hk : k < q)
    (perms : Bool → Fin ℓ → Equiv.Perm (Fin n)) (bs : Fin q → Fin ℓ × Fin n)
    (coins : Bool → Fin ℓ → Fin q → Fin (n + 1)) (x y : SignVec ℓ)
    (p : ℤ × ℤ) (idx : Fin (2 * n)) (st : OracleState ℓ k) :
    oracleStepState hk perms bs coins x y (.askContains p idx) st =
      let (side, i) := splitSideIdx idx
      if p ∈ baseRow n ℓ then ⟨Fin.snoc st.resps (.containsResp true), st.hits, st.accessed⟩
      else match decodeBlockShift n ℓ p.1 with
      | none => ⟨Fin.snoc st.resps (.containsResp false), st.hits, st.accessed⟩
      | some (j, s) =>
          let hits' := fun sd j' ↦
            if sd = side ∧ j' = j then st.hits side j + 1 else st.hits sd j'
          if perms side j i = s then
            ⟨Fin.snoc st.resps (.containsResp (decide (((if side then y else x) j : ℤ) = p.2))),
              hits', fun sd j' ↦ if sd = side ∧ j' = j then true else st.accessed sd j'⟩
          else ⟨Fin.snoc st.resps (.containsResp false), hits', st.accessed⟩ := by rfl

/-- Base case (`k = 0`) of `oracleExecState`. -/
theorem oracleExecState_zero {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q) (ω : Ω)
    (r : OracleRand n ℓ q) (x y : SignVec ℓ) (h0 : 0 ≤ q) :
    oracleExecState alg ω r x y 0 h0 = ⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ := by rfl

/-- Step case (`k + 1`) of `oracleExecState`. -/
theorem oracleExecState_succ {Ω : Type*} [MeasurableSpace Ω] {n ℓ q k : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q) (ω : Ω)
    (r : OracleRand n ℓ q) (x y : SignVec ℓ) (hk : k + 1 ≤ q) :
    oracleExecState alg ω r x y (k + 1) hk =
      let st := oracleExecState alg ω r x y k (Nat.le_of_succ_le hk)
      oracleStepState hk r.perms r.bs r.coins x y (alg.step ⟨k, hk⟩ (ω, st.resps)) st := by rfl

/-- Unfolding lemma for `oracleExecFinish`. -/
theorem oracleExecFinish_eq {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q) (ω : Ω)
    (r : OracleRand n ℓ q) (x y : SignVec ℓ) :
    oracleExecFinish alg ω r x y =
      alg.finish (ω, (oracleExecState alg ω r x y q le_rfl).resps) := by rfl

/-- One step of `oracleStepState` never decreases any `(sd, j)` hit counter. -/
theorem oracleStepState_hits_le {n ℓ q k : ℕ} (hk : k < q)
    (perms : Bool → Fin ℓ → Equiv.Perm (Fin n)) (bs : Fin q → Fin ℓ × Fin n)
    (coins : Bool → Fin ℓ → Fin q → Fin (n + 1)) (x y : SignVec ℓ)
    (cmd : UnionQueryCmd (2 * n) (ℤ × ℤ)) (st : OracleState ℓ k) (sd : Bool) (j : Fin ℓ) :
    st.hits sd j ≤ (oracleStepState hk perms bs coins x y cmd st).hits sd j := by
  cases cmd with
  | askVolume _ => exact le_rfl
  | askSample idx =>
      rw [oracleStepState_askSample]; dsimp only
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact Nat.le_succ _
      · exact le_rfl
  | askContains p idx =>
      rw [oracleStepState_askContains]; dsimp only
      by_cases hR : p ∈ baseRow n ℓ
      · simp only [hR, ↓reduceIte]; exact le_rfl
      · simp only [hR, ↓reduceIte]
        cases decodeBlockShift n ℓ p.1 with
        | none => exact le_rfl
        | some js =>
            dsimp only
            by_cases hπ : perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 = js.2 <;>
              (simp only [hπ, ↓reduceIte]; split_ifs with h <;>
                first | (rcases h with ⟨rfl, rfl⟩; exact Nat.le_succ _) | exact le_rfl)

theorem oracleExecState_sum_hits_le {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) (x y : SignVec ℓ) :
    ∀ (k : ℕ) (hk : k ≤ q),
      (∑ sd : Bool, ∑ j : Fin ℓ, (oracleExecState alg ω r x y k hk).hits sd j) ≤ k
  | 0, _ => by simp [oracleExecState]
  | k + 1, hk => by
      have ih := oracleExecState_sum_hits_le alg ω r x y k (Nat.le_of_succ_le hk)
      let st := oracleExecState alg ω r x y k (Nat.le_of_succ_le hk)
      let cmd := alg.step ⟨k, hk⟩ (ω, st.resps)
      have hinc (side : Bool) (j₀ : Fin ℓ) :
          (∑ sd : Bool, ∑ j : Fin ℓ,
              if sd = side ∧ j = j₀ then st.hits side j₀ + 1 else st.hits sd j) =
          (∑ sd : Bool, ∑ j : Fin ℓ, st.hits sd j) + 1 := by
        have h1 : ∀ sd : Bool, (∑ j : Fin ℓ,
              if sd = side ∧ j = j₀ then st.hits side j₀ + 1 else st.hits sd j) =
            (∑ j : Fin ℓ, st.hits sd j) + if sd = side then 1 else 0 := fun sd ↦ by
          by_cases hsd : sd = side
          · subst hsd
            trans (∑ j : Fin ℓ, (st.hits sd j + if j = j₀ then 1 else 0))
            · exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = j₀ <;> simp [hj]
            · rw [Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp [hsd]
        simp_rw [h1, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change (∑ sd : Bool, ∑ j : Fin ℓ,
        (oracleStepState hk r.perms r.bs r.coins x y cmd st).hits sd j) ≤
        k + 1
      unfold oracleStepState
      cases cmd with
      | askVolume _ => dsimp only [st] at ih ⊢; omega
      | askSample idx =>
          dsimp only [st] at ih ⊢
          rw [hinc (splitSideIdx idx).1 (r.bs ⟨k, hk⟩).1]
          dsimp only [st] at ih ⊢; omega
      | askContains p idx =>
          dsimp only [st] at ih ⊢
          by_cases hR : p ∈ baseRow n ℓ
          · simp only [hR, ↓reduceIte]; omega
          · simp only [hR, ↓reduceIte]
            cases hd : decodeBlockShift n ℓ p.1 with
            | none => dsimp only; omega
            | some js =>
                dsimp only
                split_ifs <;> (rw [hinc (splitSideIdx idx).1 js.1]; dsimp only [st] at ih ⊢; omega)

theorem oracleExecState_hits_le {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) (x y : SignVec ℓ)
    {k : ℕ} (hk : k ≤ q) (sd : Bool) (j : Fin ℓ) :
    (oracleExecState alg ω r x y k hk).hits sd j ≤ k := by
  have hsum := oracleExecState_sum_hits_le alg ω r x y k hk
  have h1 : (oracleExecState alg ω r x y k hk).hits sd j ≤
      ∑ j' : Fin ℓ, (oracleExecState alg ω r x y k hk).hits sd j' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin ℓ, (oracleExecState alg ω r x y k hk).hits sd j') ≤
      ∑ sd' : Bool, ∑ j' : Fin ℓ, (oracleExecState alg ω r x y k hk).hits sd' j' :=
    Finset.single_le_sum
      (f := fun sd' ↦ ∑ j' : Fin ℓ, (oracleExecState alg ω r x y k hk).hits sd' j')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ sd)
  omega

/-- Generic finite-sum coordinate averaging via an involution `(a, c) ↦ (set a c, get a)`. -/
theorem sum_set_eq_card_mul {α γ : Type*} [Fintype α] [Fintype γ]
    (get : α → γ) (set : α → γ → α)
    (hget : ∀ a c, get (set a c) = c)
    (hset : ∀ a c, set (set a c) (get a) = a)
    (H : α → ℝ) :
    (∑ a : α, ∑ c : γ, H (set a c)) = (Fintype.card γ : ℝ) * ∑ a : α, H a := by
  let e : α × γ ≃ α × γ :=
    { toFun := fun p ↦ (set p.1 p.2, get p.1)
      invFun := fun p ↦ (set p.1 p.2, get p.1)
      left_inv := fun ⟨a, c⟩ ↦ Prod.ext (hset a c) (hget a c)
      right_inv := fun ⟨a, c⟩ ↦ Prod.ext (hset a c) (hget a c) }
  calc (∑ a : α, ∑ c : γ, H (set a c))
      = ∑ p : α × γ, H (set p.1 p.2) :=
          (Fintype.sum_prod_type (fun p : α × γ ↦ H (set p.1 p.2))).symm
    _ = ∑ p : α × γ, H (e p).1 := rfl
    _ = ∑ p : α × γ, H p.1 := Fintype.sum_equiv e _ (fun p ↦ H p.1) (fun _ ↦ rfl)
    _ = ∑ a : α, ∑ _c : γ, H a := Fintype.sum_prod_type _
    _ = (Fintype.card γ : ℝ) * ∑ a : α, H a := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

/-- Key finite-sum identity: averaging any function `F` of the `k`-step response transcript over
Algorithm 3's `(bs, coins)` tape equals averaging `F` over independent uniform sample draws from
`discreteFamily n ℓ (perms false) (perms true) x y` (`main-arxiv.tex:716`). -/
theorem sum_oracleExecState_eq_sum_discrete {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (perms : Bool → Fin ℓ → Equiv.Perm (Fin n)) (x y : SignVec ℓ) :
    ∀ (k : ℕ) (hk : k ≤ q) (F : (Fin k → UnionQueryResp (ℤ × ℤ)) → ℝ),
      (∑ bc : (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1)),
        F (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk).resps) /
        (Fintype.card ((Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1))) : ℝ) =
      (∑ draws : DiscreteSampleDraw (discreteFamily n ℓ (perms false) (perms true) x y) q,
        F (discreteExecPrefix alg
          (discreteFamily n ℓ (perms false) (perms true) x y) ω draws k hk)) /
        (Fintype.card (DiscreteSampleDraw
          (discreteFamily n ℓ (perms false) (perms true) x y) q) : ℝ) := by
  classical
  let O := discreteFamily n ℓ (perms false) (perms true) x y
  have hO_ne : ∀ idx : Fin (2 * n), (O idx).Nonempty := fun idx ↦ by
    unfold O discreteFamily
    split_ifs <;> exact discreteObj_nonempty hℓ _ _ _
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (DiscreteSampleDraw O q) := ⟨fun _ i ↦ ⟨(hO_ne i).choose, (hO_ne i).choose_spec⟩⟩
  intro k hk
  induction k with
  | zero =>
      intro F
      simp only [oracleExecState_zero, discreteExecPrefix_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have h1 : (Fintype.card ((Fin q → Fin ℓ × Fin n) ×
          (Bool → Fin ℓ → Fin q → Fin (n + 1))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : (Fintype.card (DiscreteSampleDraw
          (discreteFamily n ℓ (perms false) (perms true) x y) q) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
  | succ k ih =>
      intro F
      have hk_le : k ≤ q := Nat.le_of_succ_le hk
      let t0 : Fin q := ⟨k, hk⟩
      have hdep_disc_gen : ∀ (m : ℕ) (hm : m ≤ q) (d₁ d₂ : DiscreteSampleDraw O q),
          (∀ t : Fin q, t.1 < m → d₁ t = d₂ t) →
          discreteExecPrefix alg O ω d₁ m hm = discreteExecPrefix alg O ω d₂ m hm := by
        intro m
        induction m with
        | zero => intro _ _ _ _; rfl
        | succ m' ihm =>
            intro hm d₁ d₂ hagree
            have hprev := ihm (Nat.le_of_succ_le hm) d₁ d₂ fun t ht ↦ hagree t (by omega)
            have hcur : d₁ ⟨m', hm⟩ = d₂ ⟨m', hm⟩ := hagree ⟨m', hm⟩ (by dsimp only; omega)
            simp only [discreteExecPrefix, hprev, hcur]
      have hdep_disc : ∀ (d₁ d₂ : DiscreteSampleDraw O q),
          (∀ t : Fin q, t.1 < k → d₁ t = d₂ t) →
          discreteExecPrefix alg O ω d₁ k hk_le = discreteExecPrefix alg O ω d₂ k hk_le :=
        hdep_disc_gen k hk_le
      have hdep_oracle_gen : ∀ (m : ℕ) (hm : m ≤ q)
          (bc₁ bc₂ : (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1))),
          (∀ t : Fin q, t.1 < m → bc₁.1 t = bc₂.1 t) →
          (∀ sd j (r : Fin q), r.1 < (oracleExecState alg ω ⟨perms, bc₁.1,
            bc₁.2⟩ x y m hm).hits sd j →
            bc₁.2 sd j r = bc₂.2 sd j r) →
          oracleExecState alg ω ⟨perms, bc₁.1, bc₁.2⟩ x y m hm =
            oracleExecState alg ω ⟨perms, bc₂.1, bc₂.2⟩ x y m hm := by
        intro m
        induction m with
        | zero => intro _ _ _ _ _; rfl
        | succ m' ihm =>
            intro hm bc₁ bc₂ hbs hcoins
            have hmono : ∀ sd j,
                (oracleExecState alg ω ⟨perms, bc₁.1,
                  bc₁.2⟩ x y m' (Nat.le_of_succ_le hm)).hits sd j ≤
                  (oracleExecState alg ω ⟨perms, bc₁.1, bc₁.2⟩ x y (m' + 1) hm).hits sd j :=
              fun sd j ↦ oracleStepState_hits_le hm perms bc₁.1 bc₁.2 x y _ _ sd j
            have hprev := ihm (Nat.le_of_succ_le hm) bc₁ bc₂ (fun t ht ↦ hbs t (by omega))
              (fun sd j r hr ↦ hcoins sd j r (lt_of_lt_of_le hr (hmono sd j)))
            simp only [oracleExecState, hprev]
            set st := oracleExecState alg ω ⟨perms, bc₂.1, bc₂.2⟩ x y m' (Nat.le_of_succ_le hm)
            set cmd := alg.step ⟨m', hm⟩ (ω, st.resps)
            unfold oracleStepState
            cases hcmd : cmd with
            | askVolume _ => rfl
            | askSample idx =>
                have hbs_eq : bc₁.1 ⟨m', hm⟩ = bc₂.1 ⟨m', hm⟩ :=
                  hbs ⟨m', hm⟩ (by dsimp only; omega)
                let side := (splitSideIdx idx).1
                let j := (bc₂.1 ⟨m', hm⟩).1
                let r := st.hits side j
                have hr_lt : st.hits (splitSideIdx idx).1 (bc₂.1 ⟨m', hm⟩).1 < q := lt_of_le_of_lt
                  (oracleExecState_hits_le alg ω ⟨perms, bc₂.1,
                    bc₂.2⟩ x y (Nat.le_of_succ_le hm) side j)
                  hm
                have hr_inc : r < (oracleExecState alg ω ⟨perms, bc₁.1, bc₁.2⟩ x y (m' +
                  1) hm).hits side j := by
                  simp only [oracleExecState, hprev]
                  change r < (oracleStepState hm perms bc₁.1 bc₁.2 x y cmd st).hits side j
                  rw [hcmd]
                  simp [oracleStepState, hbs_eq, side, j, r]
                have hc_eq : bc₁.2 side j ⟨r, hr_lt⟩ = bc₂.2 side j ⟨r, hr_lt⟩ :=
                  hcoins side j ⟨r, hr_lt⟩ hr_inc
                dsimp only
                simp only [hbs_eq, hr_lt, ↓reduceDIte]
                change OracleState.mk (Fin.snoc st.resps (.sampleResp (oracleSamplePt (perms side)
                    (if side then y else x) (splitSideIdx idx).2 j (bc₂.1 ⟨m', hm⟩).2
                    (bc₁.2 side j ⟨r, hr_lt⟩)))) _ _ = _
                rw [hc_eq]
            | askContains p idx => rfl
      have hdep_oracle : ∀ (bc₁ bc₂ : (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q →
          Fin (n + 1))),
          (∀ t : Fin q, t.1 < k → bc₁.1 t = bc₂.1 t) →
          (∀ sd j (r : Fin q), r.1 < (oracleExecState alg ω ⟨perms, bc₁.1,
            bc₁.2⟩ x y k hk_le).hits sd j →
            bc₁.2 sd j r = bc₂.2 sd j r) →
          oracleExecState alg ω ⟨perms, bc₁.1, bc₁.2⟩ x y k hk_le =
            oracleExecState alg ω ⟨perms, bc₂.1, bc₂.2⟩ x y k hk_le :=
        hdep_oracle_gen k hk_le
      let G : (Fin k → UnionQueryResp (ℤ × ℤ)) → ℝ := fun prev ↦
        match alg.step t0 (ω, prev) with
        | .askVolume idx => F (Fin.snoc prev (.volResp ((O idx).card : ℝ)))
        | .askContains p idx => F (Fin.snoc prev (.containsResp (decide (p ∈ O idx))))
        | .askSample idx =>
            (∑ pt : {p : ℤ × ℤ // p ∈ O idx}, F (Fin.snoc prev (.sampleResp pt.1))) /
              ((O idx).card : ℝ)
      -- Step A: Average RHS over `draws t0`.
      have hRHS_eq :
          (∑ draws : DiscreteSampleDraw O q, F (discreteExecPrefix alg O ω draws (k + 1) hk)) =
          ∑ draws : DiscreteSampleDraw O q, G (discreteExecPrefix alg O ω draws k hk_le) := by
        let V := (i : Fin (2 * n)) → {p : ℤ × ℤ // p ∈ O i}
        have hVpos : (Fintype.card V : ℝ) ≠ 0 := by
          have : Nonempty V := ⟨fun i ↦ ⟨(hO_ne i).choose, (hO_ne i).choose_spec⟩⟩
          exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have havg := sum_set_eq_card_mul (fun d : DiscreteSampleDraw O q ↦ d t0)
          (fun d (v : V) ↦ Function.update d t0 v)
          (fun d v ↦ Function.update_self t0 v d)
          (fun d v ↦ by rw [Function.update_idem, Function.update_eq_self])
          (fun d ↦ F (discreteExecPrefix alg O ω d (k + 1) hk))
        have hstep : ∀ d : DiscreteSampleDraw O q,
            (∑ v : V, F (discreteExecPrefix alg O ω (Function.update d t0 v) (k + 1) hk)) =
              (Fintype.card V : ℝ) * G (discreteExecPrefix alg O ω d k hk_le) := by
          intro d
          set prev := discreteExecPrefix alg O ω d k hk_le
          have hpre (v : V) : discreteExecPrefix alg O ω (Function.update d t0 v) k hk_le = prev :=
            hdep_disc _ d fun t ht ↦ by
              have hne : t ≠ t0 := fun h ↦ by subst h; simp [t0] at ht
              simp [Function.update, hne]
          have hrew : ∀ v : V,
              F (discreteExecPrefix alg O ω (Function.update d t0 v) (k + 1) hk) =
              F (Fin.snoc prev (discreteAnswerCmd O v (alg.step t0 (ω, prev)))) := fun v ↦ by
            simp only [discreteExecPrefix, hpre v, Function.update_self, t0]
          simp_rw [hrew]
          dsimp only [G]
          cases alg.step t0 (ω, prev) with
          | askVolume idx =>
              simp [discreteAnswerCmd]
          | askContains p idx =>
              simp [discreteAnswerCmd]
          | askSample idx =>
              simp only [discreteAnswerCmd]
              have hOcard_pos : ((O idx).card : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hO_ne idx)).ne'
              have hpt := sum_set_eq_card_mul (fun v : V ↦ v idx)
                (fun v (pt : {p : ℤ × ℤ // p ∈ O idx}) ↦ Function.update v idx pt)
                (fun v pt ↦ Function.update_self idx pt v)
                (fun v pt ↦ by rw [Function.update_idem, Function.update_eq_self])
                (fun v ↦ F (Fin.snoc prev (.sampleResp (v idx).1)))
              simp only [Function.update_self, Fintype.card_coe, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul] at hpt
              field_simp; linarith
        refine mul_left_cancel₀ hVpos ?_
        rw [← havg]
        trans (∑ draws : DiscreteSampleDraw O q,
            (Fintype.card V : ℝ) * G (discreteExecPrefix alg O ω draws k hk_le))
        · exact Finset.sum_congr rfl fun draws _ ↦ hstep draws
        · rw [← Finset.mul_sum]
      -- Step B: Average LHS over `bs t0` and the fresh coin `coins side j (hits_k side j)`.
      have hLHS_eq :
          (∑ bc : (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1)),
            F (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y (k + 1) hk).resps) =
          ∑ bc : (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1)),
            G (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le).resps := by
        let BC := (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1))
        have hJS_pos : (Fintype.card (Fin ℓ × Fin n) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hC_pos : (Fintype.card (Fin (n + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have havg_bs := sum_set_eq_card_mul (fun bc : BC ↦ bc.1 t0)
          (fun bc (js : Fin ℓ × Fin n) ↦ (Function.update bc.1 t0 js, bc.2))
          (fun bc js ↦ Function.update_self t0 js bc.1)
          (fun bc js ↦ Prod.ext (by rw [Function.update_idem, Function.update_eq_self]) rfl)
          (fun bc ↦ F (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y (k + 1) hk).resps)
        -- For each fixed `js = (j, s)`, average over the fresh coin at `(side, j, hits_k side j)`.
        let stepF (js : Fin ℓ × Fin n) (bc : BC) (c : Fin (n + 1)) : ℝ :=
          let resps := (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le).resps
          match alg.step t0 (ω, resps) with
          | .askVolume _ => F (Fin.snoc resps (.volResp (((n + 1) * ℓ : ℕ) : ℝ)))
          | .askContains p idx =>
              F (Fin.snoc resps (.containsResp (oracleContains (perms (splitSideIdx idx).1)
                (if (splitSideIdx idx).1 then y else x) p (splitSideIdx idx).2)))
          | .askSample idx =>
              F (Fin.snoc resps (.sampleResp (oracleSamplePt (perms (splitSideIdx idx).1)
                (if (splitSideIdx idx).1 then y else x) (splitSideIdx idx).2 js.1 js.2 c)))
        have hinner (js : Fin ℓ × Fin n) :
            (∑ bc : BC, F (oracleExecState alg ω ⟨perms, Function.update bc.1 t0 js, bc.2⟩
                x y (k + 1) hk).resps) =
            (∑ bc : BC, (∑ c : Fin (n + 1), stepF js bc c) / ((n + 1 : ℕ) : ℝ)) := by
          let sideOf (bc : BC) : Bool :=
            match alg.step t0 (ω, (oracleExecState alg ω ⟨perms, bc.1,
              bc.2⟩ x y k hk_le).resps) with
            | .askSample idx => (splitSideIdx idx).1
            | _ => false
          let hitIdx (bc : BC) : Fin q :=
            ⟨(oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le).hits (sideOf bc) js.1,
              lt_of_le_of_lt
                (oracleExecState_hits_le alg ω ⟨perms, bc.1, bc.2⟩ x y hk_le (sideOf bc) js.1) hk⟩
          let getC (bc : BC) : Fin (n + 1) := bc.2 (sideOf bc) js.1 (hitIdx bc)
          let setC (bc : BC) (c : Fin (n + 1)) : BC :=
            (bc.1, fun sd' j' r' ↦
              if sd' = sideOf bc ∧ j' = js.1 ∧ r' = hitIdx bc then c else bc.2 sd' j' r')
          have hst_inv (bc : BC) (c : Fin (n + 1)) :
              oracleExecState alg ω ⟨perms, (setC bc c).1, (setC bc c).2⟩ x y k hk_le =
                oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le := by
            symm
            refine hdep_oracle bc (setC bc c) (fun _ _ ↦ rfl) fun sd' j' r' hr' ↦ ?_
            dsimp only [setC]
            split_ifs with h
            · rcases h with ⟨rfl, rfl, rfl⟩; exact (lt_irrefl _ hr').elim
            · rfl
          have hgetC (bc : BC) (c : Fin (n + 1)) : getC (setC bc c) = c := by
            have hsd : sideOf (setC bc c) = sideOf bc := by simp [sideOf, hst_inv]
            have hhi : hitIdx (setC bc c) = hitIdx bc := by ext; simp [hitIdx, hsd, hst_inv]
            simp [getC, setC, hsd, hhi]
          have hsetC (bc : BC) (c : Fin (n + 1)) : setC (setC bc c) (getC bc) = bc := by
            have hsd : sideOf (setC bc c) = sideOf bc := by simp [sideOf, hst_inv]
            have hhi : hitIdx (setC bc c) = hitIdx bc := by ext; simp [hitIdx, hsd, hst_inv]
            refine Prod.ext rfl (funext fun sd' ↦ funext fun j' ↦ funext fun r' ↦ ?_)
            simp only [setC, hsd, hhi, getC]
            split_ifs with h
            · rcases h with ⟨rfl, rfl, rfl⟩; rfl
            · rfl
          have havg_c := sum_set_eq_card_mul getC setC hgetC hsetC
            (fun bc ↦ F (oracleExecState alg ω ⟨perms, Function.update bc.1 t0 js, bc.2⟩
              x y (k + 1) hk).resps)
          have hstep_c (bc : BC) (c : Fin (n + 1)) :
              F (oracleExecState alg ω
                  ⟨perms, Function.update (setC bc c).1 t0 js, (setC bc c).2⟩ x y (k +
                    1) hk).resps = stepF js bc c := by
            have hpre_eq :
                oracleExecState alg ω
                    ⟨perms, Function.update (setC bc c).1 t0 js, (setC bc c).2⟩ x y k hk_le =
                  oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le := by
              have h1 := hdep_oracle (setC bc c)
                (Function.update (setC bc c).1 t0 js, (setC bc c).2)
                (fun t ht ↦ by
                  have hne : t ≠ t0 := fun h ↦ by subst h; simp [t0] at ht
                  simp [Function.update, hne])
                (fun _ _ _ _ ↦ rfl)
              exact h1.symm.trans (hst_inv bc c)
            simp only [oracleExecState, hpre_eq, stepF]
            set st := oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le
            cases hcmd : alg.step t0 (ω, st.resps) with
            | askVolume idx => rfl
            | askSample idx =>
                have hsd : sideOf bc = (splitSideIdx idx).1 := by simp [sideOf, st, hcmd]
                have hr_lt : st.hits (splitSideIdx idx).1 js.1 < q :=
                  lt_of_le_of_lt (oracleExecState_hits_le alg ω ⟨perms, bc.1,
                    bc.2⟩ x y hk_le _ _) hk
                have hcoin : (setC bc c).2 (splitSideIdx idx).1 js.1
                    ⟨st.hits (splitSideIdx idx).1 js.1, hr_lt⟩ = c := by
                  simp [setC, hsd, hitIdx, st]
                simp only [oracleStepState, t0, Function.update_self, hr_lt, ↓reduceDIte, hcoin]
            | askContains p idx =>
                simp only [oracleStepState, oracleContains]
                by_cases hR : p ∈ baseRow n ℓ
                · simp [hR]
                · simp only [hR, ↓reduceIte]
                  cases hd : decodeBlockShift n ℓ p.1 with
                  | none => rfl
                  | some js' => dsimp only; split_ifs <;> rfl
          simp_rw [hstep_c] at havg_c
          have hcardC : (Fintype.card (Fin (n + 1)) : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
          rw [hcardC] at havg_c
          rw [← Finset.sum_div, havg_c]
          have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        -- Now combine `havg_bs` and `hinner` and collapse the `(j, s, c)` sum via
        -- `card_fiber_oracleSamplePt`.
        have hcomb : (Fintype.card (Fin ℓ × Fin n) : ℝ) *
              (∑ bc : BC, F (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y (k + 1) hk).resps) =
            (Fintype.card (Fin ℓ × Fin n) : ℝ) *
              (∑ bc : BC, G (oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le).resps) := by
          rw [← havg_bs, Finset.sum_comm]
          simp_rw [hinner]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bc _ ↦ ?_
          set st := oracleExecState alg ω ⟨perms, bc.1, bc.2⟩ x y k hk_le
          rw [← Finset.sum_div]
          dsimp only [G, stepF]
          cases hcmd : alg.step t0 (ω, st.resps) with
          | askVolume idx =>
              dsimp only
              have hcard_eq : ((O idx).card : ℝ) = (((n + 1) * ℓ : ℕ) : ℝ) := by
                exact_mod_cast card_discreteFamily n ℓ (perms false) (perms true) x y idx
              rw [hcard_eq]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Fintype.card_prod]
              have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp; rfl
          | askContains p idx =>
              dsimp only
              have hbool : oracleContains (perms (splitSideIdx idx).1)
                  (if (splitSideIdx idx).1 then y else x) p (splitSideIdx idx).2 =
                  decide (p ∈ O idx) := by
                have hO_eq : O idx = discreteObj n ℓ (perms (splitSideIdx idx).1)
                    (if (splitSideIdx idx).1 then y else x) (splitSideIdx idx).2 := by
                  by_cases hlt : idx.1 < n <;> simp [O, discreteFamily, splitSideIdx, hlt]
                rw [hO_eq, Bool.eq_iff_iff, decide_eq_true_eq]
                exact oracleContains_iff hn _ _ p _
              rw [hbool]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Fintype.card_prod]
              have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp; rfl
          | askSample idx =>
              dsimp only
              have hO_eq : O idx = discreteObj n ℓ (perms (splitSideIdx idx).1)
                  (if (splitSideIdx idx).1 then y else x) (splitSideIdx idx).2 := by
                by_cases hlt : idx.1 < n <;> simp [O, discreteFamily, splitSideIdx, hlt]
              have hcard_eq : (O idx).card = (n + 1) * ℓ :=
                card_discreteFamily n ℓ (perms false) (perms true) x y idx
              have hsum_triple :
                  (∑ js : Fin ℓ × Fin n, ∑ c : Fin (n + 1),
                    F (Fin.snoc st.resps (.sampleResp (oracleSamplePt (perms (splitSideIdx idx).1)
                      (if (splitSideIdx idx).1 then y else x) (splitSideIdx idx).2 js.1 js.2 c)))) =
                  (n : ℝ) * ∑ pt : {p : ℤ × ℤ // p ∈ O idx},
                    F (Fin.snoc st.resps (.sampleResp pt.1)) := by
                let f : Fin ℓ × Fin n × Fin (n + 1) → {p : ℤ × ℤ // p ∈ O idx} := fun jsc ↦
                  ⟨oracleSamplePt (perms (splitSideIdx idx).1)
                      (if (splitSideIdx idx).1 then y else x) (splitSideIdx idx).2
                      jsc.1 jsc.2.1 jsc.2.2,
                    hO_eq ▸ oracleSamplePt_mem _ _ _ _ _ _⟩
                have hrew_prod :
                    (∑ js : Fin ℓ × Fin n, ∑ c : Fin (n + 1),
                      F (Fin.snoc st.resps (.sampleResp (oracleSamplePt (perms (splitSideIdx idx).1)
                        (if (splitSideIdx idx).1 then y else x)
                          (splitSideIdx idx).2 js.1 js.2 c)))) =
                    ∑ jsc : Fin ℓ × Fin n × Fin (n + 1),
                      F (Fin.snoc st.resps (.sampleResp (f jsc).1)) := by
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.sum_prod_type]
                rw [hrew_prod, ← Finset.sum_fiberwise_of_maps_to (g := f)
                  (t := (Finset.univ : Finset {p : ℤ × ℤ // p ∈ O idx}))
                  (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
                refine Finset.sum_congr rfl fun pt _ ↦ ?_
                rw [Finset.sum_congr rfl fun jsc hjsc ↦ by rw [(Finset.mem_filter.mp hjsc).2],
                  Finset.sum_const, nsmul_eq_mul]
                congr 1
                have hfilt_eq : (Finset.univ.filter fun jsc ↦ f jsc = pt) =
                    Finset.univ.filter fun jsc : Fin ℓ × Fin n × Fin (n + 1) ↦
                      oracleSamplePt (perms (splitSideIdx idx).1)
                        (if (splitSideIdx idx).1 then y else x) (splitSideIdx idx).2
                        jsc.1 jsc.2.1 jsc.2.2 = pt.1 := by ext jsc; simp [f, Subtype.ext_iff]
                rw [hfilt_eq, card_fiber_oracleSamplePt _ _ _ (hO_eq ▸ pt.2)]
              rw [hsum_triple, hcard_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
              have h1 : (n : ℝ) ≠ 0 := by positivity
              have h2 : (ℓ : ℝ) ≠ 0 := by positivity
              have h3 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast; field_simp
        exact mul_left_cancel₀ hJS_pos hcomb
      rw [hLHS_eq, hRHS_eq]; exact ih hk_le G

end Papers.arxiv_2410_00996
