module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01370.ComplexityEncodings
public import PaperLib.Computability.Complexity.PartitionReduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction from 3-SAT to Minimum-Cost Unbounded Integer Knapsack

This module formalizes the unconditional polynomial-time Karp reduction from canonical 3-SAT
(`Computability.threeSATLanguage`) to the positive-weight nonempty minimum-cost unbounded integer
knapsack decision problem (`minKnapsackLanguage`), establishing `isNPHard_minKnapsackLanguage`
under standard Lean axioms as the first stage of the hardness reduction chain for
`arXiv:2411.01370v1`.

## Main declarations

- `Papers.arxiv_2411_01370.MinKnapsackDecisionInstance`,
  `Papers.arxiv_2411_01370.minKnapsackLanguage`,
  `Papers.arxiv_2411_01370.encodeMinKnapsack`,
  `Papers.arxiv_2411_01370.encodeMinKnapsack_injective`: positive-weight nonempty minimum-cost
  unbounded integer knapsack instances, decision language, and injective binary encoding.
- `Papers.arxiv_2411_01370.threeSATToMinKnapsack`,
  `Papers.arxiv_2411_01370.threeSATToMinKnapsack_mem_iff`,
  `Papers.arxiv_2411_01370.computableInPolyTime_threeSATToMinKnapsack`,
  `Papers.arxiv_2411_01370.polyTimeManyOneReducible_threeSAT_minKnapsack`: zero-carry base-`2^r`
  polynomial-time many-one reduction from 3-SAT to minimum-cost unbounded integer knapsack.
- `Papers.arxiv_2411_01370.isNPHard_minKnapsackLanguage`,
  `Papers.arxiv_2411_01370.exists_mem_and_notMem_minKnapsackLanguage`: unconditional
  $\mathrm{NP}$-hardness and nontrivial benchmark witnesses for `minKnapsackLanguage`.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 4, Theorem 3 and Appendix B
  (`Proof of Theorem \ref{thm:hardness}`): `MinKnapsackDecisionInstance`, `minKnapsackLanguage`,
  `threeSATToMinKnapsack`, `isNPHard_minKnapsackLanguage`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Computability

namespace Papers.arxiv_2411_01370

/-! ### Positive-Weight Nonempty Minimum-Cost Unbounded Integer Knapsack -/

/-- Instance of the positive-weight nonempty minimum-cost unbounded integer knapsack decision
problem: given `numItems > 0` item types with strictly positive integer weights `weights i` and
nonnegative integer unit costs `costs i`, target demand `target`, and cost budget `budget`, decide
whether there exist natural-number multiplicities `z : Fin numItems → ℕ` covering `target` within
cost `budget`. -/
structure MinKnapsackDecisionInstance where
  /-- Number of item types `M`. -/
  numItems : ℕ
  /-- At least one item type is available. -/
  hItems : 0 < numItems
  /-- Positive serving weight of each item type. -/
  weights : Fin numItems → ℕ
  /-- Every item weight is strictly positive. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Unit cost of each item type. -/
  costs : Fin numItems → ℕ
  /-- Demand lower bound `D`. -/
  target : ℕ
  /-- Cost upper bound `B`. -/
  budget : ℕ

/-- Decision language for minimum-cost unbounded integer knapsack. -/
def minKnapsackLanguage : Set MinKnapsackDecisionInstance :=
  {I : MinKnapsackDecisionInstance |
    ∃ z : Fin I.numItems → ℕ,
      I.target ≤ ∑ i : Fin I.numItems, I.weights i * z i ∧
      ∑ i : Fin I.numItems, I.costs i * z i ≤ I.budget}

/-- Definitional unfolding of `minKnapsackLanguage`. -/
lemma minKnapsackLanguage_def :
    minKnapsackLanguage =
      {I : MinKnapsackDecisionInstance |
        ∃ z : Fin I.numItems → ℕ,
          I.target ≤ ∑ i : Fin I.numItems, I.weights i * z i ∧
          ∑ i : Fin I.numItems, I.costs i * z i ≤ I.budget} := by rfl

/-- Membership characterization for `minKnapsackLanguage`. -/
@[simp, grind =]
lemma mem_minKnapsackLanguage_iff (I : MinKnapsackDecisionInstance) :
    I ∈ minKnapsackLanguage ↔
      ∃ z : Fin I.numItems → ℕ,
        I.target ≤ ∑ i : Fin I.numItems, I.weights i * z i ∧
        ∑ i : Fin I.numItems, I.costs i * z i ≤ I.budget := by rfl

/-- Canonical binary encoding `encodeBinaryNatList` for `MinKnapsackDecisionInstance`. -/
def encodeMinKnapsack (I : MinKnapsackDecisionInstance) : List Bool :=
  encodeBinaryNatList
    ([I.numItems, I.target, I.budget] ++
      (List.finRange I.numItems).flatMap fun i ↦ [I.weights i, I.costs i])

/-- Definitional unfolding of `encodeMinKnapsack`. -/
lemma encodeMinKnapsack_def (I : MinKnapsackDecisionInstance) :
    encodeMinKnapsack I =
      encodeBinaryNatList
        ([I.numItems, I.target, I.budget] ++
          (List.finRange I.numItems).flatMap fun i ↦ [I.weights i, I.costs i]) := by rfl

/-- Injectivity of `encodeMinKnapsack`. -/
theorem encodeMinKnapsack_injective : Function.Injective encodeMinKnapsack := by
  intro I₁ I₂ h
  rw [encodeMinKnapsack_def, encodeMinKnapsack_def] at h
  have hlist := encodeBinaryNatList_injective h
  have hlen1 : ([I₁.numItems, I₁.target, I₁.budget] : List ℕ).length =
      ([I₂.numItems, I₂.target, I₂.budget] : List ℕ).length := rfl
  obtain ⟨hhead, htail⟩ := append_eq_of_length_eq hlist hlen1
  simp only [List.cons.injEq, and_true] at hhead
  obtain ⟨hn, ht, hb⟩ := hhead
  cases I₁ with | mk n₁ hn₁ w₁ hw₁ c₁ t₁ b₁ =>
  cases I₂ with | mk n₂ hn₂ w₂ hw₂ c₂ t₂ b₂ =>
  dsimp at hn ht hb htail
  subst hn ht hb
  have hlen_p : ∀ i ∈ List.finRange n₁, [w₁ i, c₁ i].length = 2 := fun _ _ ↦ rfl
  have hlen_q : ∀ i ∈ List.finRange n₁, [w₂ i, c₂ i].length = 2 := fun _ _ ↦ rfl
  have hpair : ∀ i ∈ List.finRange n₁, [w₁ i, c₁ i] = [w₂ i, c₂ i] :=
    flatMap_eq_of_const_length hlen_p hlen_q htail
  have hw : w₁ = w₂ := funext fun i ↦ (List.cons.inj (hpair i (List.mem_finRange i))).1
  have hc : c₁ = c₂ := funext fun i ↦
    (List.cons.inj (List.cons.inj (hpair i (List.mem_finRange i))).2).1
  subst hw hc
  rfl

/-! ### Zero-Carry Base-`2^r` Karp Reduction from 3-SAT -/

private def mkRadix (n m : ℕ) : ℕ := 2 ^ (n + 2 * m + 4)

private lemma mkRadix_ge_16 (n m : ℕ) : 16 ≤ mkRadix n m := by
  rw [mkRadix, show (16 : ℕ) = 2 ^ 4 by decide]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def litOccursSAT (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))

private lemma litOccursSAT_true_iff {Φ : ThreeSATInstance} {i j : ℕ} {pol : Bool}
    (hj : j < Φ.clauses.length) :
    litOccursSAT Φ i pol j = true ↔
      ((Φ.clauses[j]'hj).1.1.val = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1.val = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1.val = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp [litOccursSAT, hj, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

private lemma litCountSAT_le_three (Φ : ThreeSATInstance) {d : ℕ} (hd : d < Φ.clauses.length) :
    ∑ i ∈ Finset.range Φ.numVars,
      ((if litOccursSAT Φ i true d = true then 1 else 0) +
       (if litOccursSAT Φ i false d = true then 1 else 0)) ≤ 3 := by
  let c := Φ.clauses[d]'hd
  let S : Finset (ℕ × Bool) :=
    {(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)}
  let P (pol : Bool) : Finset (ℕ × Bool) :=
    ((Finset.range Φ.numVars).filter fun i ↦ litOccursSAT Φ i pol d = true).image (·, pol)
  have hcard_eq (pol : Bool) :
      (∑ i ∈ Finset.range Φ.numVars, if litOccursSAT Φ i pol d = true then 1 else 0) =
        (P pol).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_filter]
  have hsub (pol : Bool) : P pol ⊆ S := by
    intro ⟨i, b⟩ h
    rcases Finset.mem_image.mp h with ⟨i', hi', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hocc := (litOccursSAT_true_iff hd).mp (Finset.mem_filter.mp hi').2
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hocc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
  have hdisj : Disjoint (P true) (P false) := Finset.disjoint_left.mpr fun x hxT hxF ↦ by
    rcases Finset.mem_image.mp hxT with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxF with ⟨_, _, h⟩
    exact Bool.noConfusion (Prod.mk.inj h).2
  have hScard : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  rw [Finset.sum_add_distrib, hcard_eq true, hcard_eq false, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card (Finset.union_subset (hsub true) (hsub false))).trans hScard

private def mkBaseWeight (Φ : ThreeSATInstance) (idx : ℕ) : ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let R := mkRadix n m
  R ^ (2 * m + n) +
    if idx < 2 * n then
      let i := idx / 2
      let pol := decide (idx % 2 = 0)
      R ^ (m + i) + ∑ j ∈ Finset.range m, if litOccursSAT Φ i pol j then R ^ j else 0
    else
      let j := (idx - 2 * n) / 2
      let b := (idx - 2 * n) % 2
      R ^ (m + n + j) + if b = 0 then R ^ j else 0

private lemma mkBaseWeight_pos (Φ : ThreeSATInstance) (idx : ℕ) : 0 < mkBaseWeight Φ idx := by
  have hR : 0 < mkRadix Φ.numVars Φ.clauses.length :=
    lt_of_lt_of_le (by decide : 0 < 16) (mkRadix_ge_16 _ _)
  have hp : 0 < mkRadix Φ.numVars Φ.clauses.length ^ (2 * Φ.clauses.length + Φ.numVars) :=
    Nat.pow_pos hR
  dsimp only [mkBaseWeight]
  omega

private def mkTarget (Φ : ThreeSATInstance) : ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let R := mkRadix n m
  (n + 2 * m) * R ^ (2 * m + n) +
    ∑ d ∈ Finset.range (2 * m + n), (if d < m then 3 else if d < m + n then 1 else 2) * R ^ d

private def trivialSatMinKnapsack : MinKnapsackDecisionInstance where
  numItems := 1
  hItems := Nat.one_pos
  weights := fun _ ↦ 1
  weights_pos := fun _ ↦ Nat.one_pos
  costs := fun _ ↦ 0
  target := 0
  budget := 0

/-- Polynomial-time Karp reduction from canonical 3-SAT (`threeSATLanguage`) to positive-weight
nonempty minimum-cost unbounded integer knapsack (`minKnapsackLanguage`). -/
def threeSATToMinKnapsack (Φ : ThreeSATInstance) : MinKnapsackDecisionInstance :=
  if hM : 0 < 2 * Φ.numVars + 2 * Φ.clauses.length then
    { numItems := 2 * Φ.numVars + 2 * Φ.clauses.length
      hItems := hM
      weights := fun k ↦ mkBaseWeight Φ k.val
      weights_pos := fun k ↦ mkBaseWeight_pos Φ k.val
      costs := fun k ↦ mkBaseWeight Φ k.val
      target := mkTarget Φ
      budget := mkTarget Φ }
  else
    trivialSatMinKnapsack

private lemma mkTarget_lt_R_pow (Φ : ThreeSATInstance) :
    mkTarget Φ <
      (Φ.numVars + 2 * Φ.clauses.length + 1) *
        mkRadix Φ.numVars Φ.clauses.length ^ (2 * Φ.clauses.length + Φ.numVars) := by
  let n := Φ.numVars
  let m := Φ.clauses.length
  let R := mkRadix n m
  have hR16 : 16 ≤ R := mkRadix_ge_16 n m
  have htail : ∑ d ∈ Finset.range (2 * m + n),
      (if d < m then 3 else if d < m + n then 1 else 2) * R ^ d < R ^ (2 * m + n) := by
    induction 2 * m + n with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hcoeff : (if q < m then 3 else if q < m + n then 1 else 2) ≤ 3 := by
        split_ifs <;> omega
      have hp : 1 ≤ R ^ q := Nat.one_le_pow q R (by omega)
      nlinarith [Nat.mul_le_mul_right (R ^ q) hcoeff]
  dsimp only [mkTarget]
  rw [show (Φ.numVars + 2 * Φ.clauses.length + 1) * R ^ (2 * Φ.clauses.length + Φ.numVars) =
    (Φ.numVars + 2 * Φ.clauses.length) * R ^ (2 * Φ.clauses.length + Φ.numVars) +
      R ^ (2 * Φ.clauses.length + Φ.numVars) by ring]
  exact Nat.add_lt_add_left htail _

private lemma mkRadix_digits_unique (R k : ℕ) (hR : 1 < R) (a b : ℕ → ℕ)
    (ha : ∀ d < k, a d < R) (hb : ∀ d < k, b d < R)
    (hsum : ∑ d ∈ Finset.range k, a d * R ^ d = ∑ d ∈ Finset.range k, b d * R ^ d) :
    ∀ d < k, a d = b d := by
  induction k generalizing a b with
  | zero => intro d hd; exact (Nat.not_lt_zero d hd).elim
  | succ k ih =>
    have hmul (f : ℕ → ℕ) :
        ∑ d ∈ Finset.range (k + 1), f d * R ^ d =
          R * (∑ d ∈ Finset.range k, f (d + 1) * R ^ d) + f 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_succ']; ring
    rw [hmul a, hmul b] at hsum
    have ha0 := ha 0 (Nat.zero_lt_succ k)
    have hb0 := hb 0 (Nat.zero_lt_succ k)
    have hmod : (R * (∑ d ∈ Finset.range k, a (d + 1) * R ^ d) + a 0) % R =
        (R * (∑ d ∈ Finset.range k, b (d + 1) * R ^ d) + b 0) % R := congrArg (· % R) hsum
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at hmod
    have hrest : ∑ d ∈ Finset.range k, a (d + 1) * R ^ d =
        ∑ d ∈ Finset.range k, b (d + 1) * R ^ d := by
      have hmul_eq : R * (∑ d ∈ Finset.range k, a (d + 1) * R ^ d) =
          R * (∑ d ∈ Finset.range k, b (d + 1) * R ^ d) := by omega
      exact mul_left_cancel₀ (by omega) hmul_eq
    have htail := ih (fun d ↦ a (d + 1)) (fun d ↦ b (d + 1))
      (fun d hd ↦ ha (d + 1) (by omega)) (fun d hd ↦ hb (d + 1) (by omega)) hrest
    intro d hd
    cases d with
    | zero => exact hmod
    | succ d' => exact htail d' (by omega)

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∑ idx : Fin (2 * N), f idx.val) = ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (∑ idx : Fin (2 * (N + 1)), f idx.val) =
        ∑ idx : Fin (2 * N + 2), f idx.val :=
      Fintype.sum_equiv (finCongr (by omega)) (fun idx ↦ f idx.val) (fun idx ↦ f idx.val)
        (fun _ ↦ rfl)
    rw [hsplit, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

/-- Exact soundness and completeness of `threeSATToMinKnapsack`. -/
theorem threeSATToMinKnapsack_mem_iff (Φ : ThreeSATInstance) :
    threeSATToMinKnapsack Φ ∈ minKnapsackLanguage ↔ Φ ∈ threeSATLanguage := by
  by_cases hM_pos : 0 < 2 * Φ.numVars + 2 * Φ.clauses.length
  · rw [threeSATToMinKnapsack, dite_eq_left hM_pos]
    let n := Φ.numVars
    let m := Φ.clauses.length
    let R := mkRadix n m
    have hR16 : 16 ≤ R := mkRadix_ge_16 n m
    have hR1 : 1 < R := by omega
    have hge_base : ∀ k : Fin (2 * n + 2 * m), R ^ (2 * m + n) ≤ mkBaseWeight Φ k.val := fun _ ↦
      Nat.le_add_right _ _
    let zDigit (z : Fin (2 * n + 2 * m) → ℕ) (d : ℕ) : ℕ :=
      if d < m then
        (∑ i ∈ Finset.range n,
          ((if h : 2 * i < 2 * n + 2 * m then
              (if litOccursSAT Φ i true d = true then z ⟨2 * i, h⟩ else 0) else 0) +
           (if h : 2 * i + 1 < 2 * n + 2 * m then
              (if litOccursSAT Φ i false d = true then z ⟨2 * i + 1, h⟩ else 0) else 0))) +
        (if h : 2 * n + 2 * d < 2 * n + 2 * m then z ⟨2 * n + 2 * d, h⟩ else 0)
      else if d < m + n then
        let i := d - m
        (if h : 2 * i < 2 * n + 2 * m then z ⟨2 * i, h⟩ else 0) +
        (if h : 2 * i + 1 < 2 * n + 2 * m then z ⟨2 * i + 1, h⟩ else 0)
      else
        let j := d - (m + n)
        (if h : 2 * n + 2 * j < 2 * n + 2 * m then z ⟨2 * n + 2 * j, h⟩ else 0) +
        (if h : 2 * n + 2 * j + 1 < 2 * n + 2 * m then z ⟨2 * n + 2 * j + 1, h⟩ else 0)
    have hsum_split : ∀ z : Fin (2 * n + 2 * m) → ℕ,
        (∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z k) =
          (∑ k : Fin (2 * n + 2 * m), z k) * R ^ (2 * m + n) +
            ∑ d ∈ Finset.range (2 * m + n), zDigit z d * R ^ d := by
      intro z
      have hsplit_top : (∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z k) =
          (∑ k : Fin (2 * n + 2 * m), z k) * R ^ (2 * m + n) +
            ∑ k : Fin (2 * n + 2 * m), (mkBaseWeight Φ k.val - R ^ (2 * m + n)) * z k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hge := hge_base k
        rw [mul_comm (z k), ← add_mul, Nat.add_sub_of_le hge]
      rw [hsplit_top]
      congr 1
      let baseTail (idx : ℕ) : ℕ := mkBaseWeight Φ idx - R ^ (2 * m + n)
      let zExt (idx : ℕ) : ℕ := if h : idx < 2 * n + 2 * m then z ⟨idx, h⟩ else 0
      have hfin_split : (∑ k : Fin (2 * n + 2 * m), baseTail k.val * z k) =
          (∑ i ∈ Finset.range n,
            ((if h : 2 * i < 2 * n + 2 * m then baseTail (2 * i) * z ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then
                baseTail (2 * i + 1) * z ⟨2 * i + 1, h⟩ else 0))) +
          (∑ j ∈ Finset.range m,
            ((if h : 2 * n + 2 * j < 2 * n + 2 * m then
                baseTail (2 * n + 2 * j) * z ⟨2 * n + 2 * j, h⟩ else 0) +
             (if h : 2 * n + 2 * j + 1 < 2 * n + 2 * m then
                baseTail (2 * n + 2 * j + 1) * z ⟨2 * n + 2 * j + 1, h⟩ else 0))) := by
        rw [Fin.sum_univ_add (a := 2 * n) (b := 2 * m)]
        congr 1
        · have h1 : (∑ k : Fin (2 * n), baseTail (Fin.castAdd (2 * m) k).val *
                z (Fin.castAdd (2 * m) k)) =
              ∑ k : Fin (2 * n), baseTail k.val * zExt k.val :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [zExt]
              rw [dite_eq_left (by omega : k.val < 2 * n + 2 * m)]
              rfl
          rw [h1, sum_fin_two_mul n (fun idx ↦ baseTail idx * zExt idx)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin := Finset.mem_range.mp hi
          have hi1 : 2 * i < 2 * n + 2 * m := by omega
          have hi2 : 2 * i + 1 < 2 * n + 2 * m := by omega
          simp [zExt, hi1, hi2]
        · have h2 : (∑ k : Fin (2 * m), baseTail (Fin.natAdd (2 * n) k).val *
                z (Fin.natAdd (2 * n) k)) =
              ∑ k : Fin (2 * m), baseTail (2 * n + k.val) * zExt (2 * n + k.val) :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [zExt]
              rw [dite_eq_left (by omega : 2 * n + k.val < 2 * n + 2 * m)]
              rfl
          rw [h2, sum_fin_two_mul m (fun idx ↦ baseTail (2 * n + idx) * zExt (2 * n + idx))]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm := Finset.mem_range.mp hj
          have hj1 : 2 * n + 2 * j < 2 * n + 2 * m := by omega
          have hj2 : 2 * n + 2 * j + 1 < 2 * n + 2 * m := by omega
          simp [zExt, hj1, add_assoc]
      have hV : (∑ i ∈ Finset.range n,
            ((if h : 2 * i < 2 * n + 2 * m then baseTail (2 * i) * z ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then
                baseTail (2 * i + 1) * z ⟨2 * i + 1, h⟩ else 0))) =
          (∑ i ∈ Finset.range n,
            ((if h : 2 * i < 2 * n + 2 * m then z ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then z ⟨2 * i + 1, h⟩ else 0)) * R ^ (m + i)) +
          ∑ j ∈ Finset.range m,
            (∑ i ∈ Finset.range n,
              ((if h : 2 * i < 2 * n + 2 * m then
                  (if litOccursSAT Φ i true j = true then z ⟨2 * i, h⟩ else 0) else 0) +
               (if h : 2 * i + 1 < 2 * n + 2 * m then
                  (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h⟩ else 0) else 0))) *
              R ^ j := by
        have hvt : ∀ i ∈ Finset.range n,
            ((if h : 2 * i < 2 * n + 2 * m then baseTail (2 * i) * z ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then
                baseTail (2 * i + 1) * z ⟨2 * i + 1, h⟩ else 0)) =
            ((if h : 2 * i < 2 * n + 2 * m then z ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then z ⟨2 * i + 1, h⟩ else 0)) * R ^ (m + i) +
            ∑ j ∈ Finset.range m,
              ((if h : 2 * i < 2 * n + 2 * m then
                  (if litOccursSAT Φ i true j = true then z ⟨2 * i, h⟩ else 0) else 0) +
               (if h : 2 * i + 1 < 2 * n + 2 * m then
                  (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h⟩ else 0) else 0)) *
                R ^ j := fun i hi ↦ by
          have hin := Finset.mem_range.mp hi
          have h1 : 2 * i < 2 * n + 2 * m := by omega
          have h2 : 2 * i + 1 < 2 * n + 2 * m := by omega
          have hbt1 : baseTail (2 * i) = R ^ (m + i) +
              ∑ j ∈ Finset.range m, if litOccursSAT Φ i true j then R ^ j else 0 := by
            dsimp only [baseTail, mkBaseWeight]
            rw [Nat.add_sub_cancel_left, ite_eq_left (by omega : 2 * i < 2 * n),
              show (2 * i) / 2 = i by omega, decide_eq_true (by omega : (2 * i) % 2 = 0)]
          have hbt2 : baseTail (2 * i + 1) = R ^ (m + i) +
              ∑ j ∈ Finset.range m, if litOccursSAT Φ i false j then R ^ j else 0 := by
            dsimp only [baseTail, mkBaseWeight]
            rw [Nat.add_sub_cancel_left, ite_eq_left (by omega : 2 * i + 1 < 2 * n),
              show (2 * i + 1) / 2 = i by omega,
              decide_eq_false (by omega : (2 * i + 1) % 2 ≠ 0)]
          rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2,
            hbt1, hbt2, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
          have hs1 : (∑ j ∈ Finset.range m,
              (if litOccursSAT Φ i true j = true then R ^ j else 0) * z ⟨2 * i, h1⟩) =
              ∑ j ∈ Finset.range m,
                (if litOccursSAT Φ i true j = true then z ⟨2 * i, h1⟩ else 0) * R ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by
              cases litOccursSAT Φ i true j <;> simp [mul_comm]
          have hs2 : (∑ j ∈ Finset.range m,
              (if litOccursSAT Φ i false j = true then R ^ j else 0) * z ⟨2 * i + 1, h2⟩) =
              ∑ j ∈ Finset.range m,
                (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h2⟩ else 0) * R ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by
              cases litOccursSAT Φ i false j <;> simp [mul_comm]
          rw [hs1, hs2]
          have hadd_sum : (∑ j ∈ Finset.range m,
                (if litOccursSAT Φ i true j = true then z ⟨2 * i, h1⟩ else 0) * R ^ j) +
              (∑ j ∈ Finset.range m,
                (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h2⟩ else 0) * R ^ j) =
              ∑ j ∈ Finset.range m,
                ((if litOccursSAT Φ i true j = true then z ⟨2 * i, h1⟩ else 0) +
                 (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h2⟩ else 0)) * R ^ j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hlt_eq : ∀ j,
              ((if h : 2 * i < 2 * n + 2 * m then
                  (if litOccursSAT Φ i true j = true then z ⟨2 * i, h⟩ else 0) else 0) +
               (if h : 2 * i + 1 < 2 * n + 2 * m then
                  (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h⟩ else 0) else 0)) =
              ((if litOccursSAT Φ i true j = true then z ⟨2 * i, h1⟩ else 0) +
               (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h2⟩ else 0)) := fun _ ↦ by
            rw [dite_eq_left h1, dite_eq_left h2]
          simp_rw [hlt_eq]
          change (R ^ (m + i) * z ⟨2 * i, h1⟩ + _) + (R ^ (m + i) * z ⟨2 * i + 1, h2⟩ + _) = _
          rw [add_mul]
          linarith [hadd_sum]
        rw [Finset.sum_congr rfl hvt, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      have hS : (∑ j ∈ Finset.range m,
            ((if h : 2 * n + 2 * j < 2 * n + 2 * m then
                baseTail (2 * n + 2 * j) * z ⟨2 * n + 2 * j, h⟩ else 0) +
             (if h : 2 * n + 2 * j + 1 < 2 * n + 2 * m then
                baseTail (2 * n + 2 * j + 1) * z ⟨2 * n + 2 * j + 1, h⟩ else 0))) =
          (∑ j ∈ Finset.range m,
            (if h : 2 * n + 2 * j < 2 * n + 2 * m then z ⟨2 * n + 2 * j, h⟩ else 0) * R ^ j) +
          (∑ j ∈ Finset.range m,
            ((if h : 2 * n + 2 * j < 2 * n + 2 * m then z ⟨2 * n + 2 * j, h⟩ else 0) +
             (if h : 2 * n + 2 * j + 1 < 2 * n + 2 * m then z ⟨2 * n + 2 * j + 1, h⟩ else 0)) *
              R ^ (m + n + j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm := Finset.mem_range.mp hj
        have h1 : 2 * n + 2 * j < 2 * n + 2 * m := by omega
        have h2 : 2 * n + 2 * j + 1 < 2 * n + 2 * m := by omega
        have hbt1 : baseTail (2 * n + 2 * j) = R ^ (m + n + j) + R ^ j := by
          dsimp only [baseTail, mkBaseWeight]
          rw [Nat.add_sub_cancel_left, ite_eq_right (by omega : ¬ 2 * n + 2 * j < 2 * n),
            show (2 * n + 2 * j - 2 * n) / 2 = j by omega,
            show (2 * n + 2 * j - 2 * n) % 2 = 0 by omega, ite_eq_left rfl]
        have hbt2 : baseTail (2 * n + 2 * j + 1) = R ^ (m + n + j) := by
          dsimp only [baseTail, mkBaseWeight]
          rw [Nat.add_sub_cancel_left, ite_eq_right (by omega : ¬ 2 * n + 2 * j + 1 < 2 * n),
            show (2 * n + 2 * j + 1 - 2 * n) / 2 = j by omega,
            show (2 * n + 2 * j + 1 - 2 * n) % 2 = 1 by omega,
            ite_eq_right (by omega : (1 : ℕ) ≠ 0), add_zero]
        rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2, hbt1, hbt2]
        ring
      rw [hfin_split, hV, hS, show 2 * m + n = (m + n) + m by omega, Finset.sum_range_add,
        Finset.sum_range_add]
      have hlo : (∑ d ∈ Finset.range m, zDigit z d * R ^ d) =
          (∑ j ∈ Finset.range m,
            (∑ i ∈ Finset.range n,
              ((if h : 2 * i < 2 * n + 2 * m then
                  (if litOccursSAT Φ i true j = true then z ⟨2 * i, h⟩ else 0) else 0) +
               (if h : 2 * i + 1 < 2 * n + 2 * m then
                  (if litOccursSAT Φ i false j = true then z ⟨2 * i + 1, h⟩ else 0) else 0))) *
              R ^ j) +
          (∑ j ∈ Finset.range m,
            (if h : 2 * n + 2 * j < 2 * n + 2 * m then z ⟨2 * n + 2 * j, h⟩ else 0) * R ^ j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hjm := Finset.mem_range.mp hj
          dsimp only [zDigit]
          rw [ite_eq_left hjm]
          ring
      have hmid : (∑ x ∈ Finset.range n, zDigit z (m + x) * R ^ (m + x)) =
          ∑ i ∈ Finset.range n,
            ((if h : 2 * i < 2 * n + 2 * m then z ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then z ⟨2 * i + 1, h⟩ else 0)) * R ^ (m + i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hin := Finset.mem_range.mp hi
          dsimp only [zDigit]
          rw [ite_eq_right (by omega : ¬ m + i < m), ite_eq_left (by omega : m + i < m + n),
            Nat.add_sub_cancel_left]
      have hhi : (∑ j ∈ Finset.range m, zDigit z (m + n + j) * R ^ (m + n + j)) =
          ∑ j ∈ Finset.range m,
            ((if h : 2 * n + 2 * j < 2 * n + 2 * m then z ⟨2 * n + 2 * j, h⟩ else 0) +
             (if h : 2 * n + 2 * j + 1 < 2 * n + 2 * m then z ⟨2 * n + 2 * j + 1, h⟩ else 0)) *
              R ^ (m + n + j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjm := Finset.mem_range.mp hj
          dsimp only [zDigit]
          rw [ite_eq_right (by omega : ¬ m + n + j < m),
            ite_eq_right (by omega : ¬ m + n + j < m + n), Nat.add_sub_cancel_left]
      rw [hlo, hmid, hhi]; omega
    have hn2m_lt_R : 4 * (n + 2 * m) + 1 < R := by
      have hpow_le : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b :=
        fun _ _ h ↦ Nat.pow_le_pow_right (by decide) h
      have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
      have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
      have h2n : 2 ^ n ≤ 2 ^ (n + 2 * m) := hpow_le _ _ (by omega)
      have h2m : 2 ^ m ≤ 2 ^ (n + 2 * m) := hpow_le _ _ (by omega)
      have hR_eq : R = 16 * 2 ^ (n + 2 * m) := by
        dsimp only [R, mkRadix]
        rw [pow_add, show 2 ^ 4 = 16 by decide]
        ring
      omega
    constructor
    · rintro ⟨z, hlo, hhi⟩
      let z' : Fin (2 * n + 2 * m) → ℕ := z
      change mkTarget Φ ≤ ∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z' k at hlo
      change ∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z' k ≤ mkTarget Φ at hhi
      have hW_eq_target : (∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z' k) = mkTarget Φ :=
        le_antisymm hhi hlo
      let S := ∑ k : Fin (2 * n + 2 * m), z' k
      have hW_eq := hsum_split z'
      have hS_le : S ≤ n + 2 * m := by
        have h1 : S * R ^ (2 * m + n) ≤
            ∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z' k := by
          rw [hW_eq]; exact Nat.le_add_right _ _
        have h2 := h1.trans_lt (hW_eq_target.symm ▸ mkTarget_lt_R_pow Φ)
        have h3 : S < n + 2 * m + 1 := Nat.lt_of_mul_lt_mul_right h2
        omega
      have hS_bd : S < R := by omega
      have hzd_le_S : ∀ d < 2 * m + n, zDigit z' d ≤ S := by
        intro d hd
        let zExt (idx : ℕ) : ℕ := if h : idx < 2 * n + 2 * m then z' ⟨idx, h⟩ else 0
        have hsum_var : (∑ i ∈ Finset.range n,
            ((if h : 2 * i < 2 * n + 2 * m then z' ⟨2 * i, h⟩ else 0) +
             (if h : 2 * i + 1 < 2 * n + 2 * m then z' ⟨2 * i + 1, h⟩ else 0))) =
            ∑ k : Fin (2 * n), z' (Fin.castAdd (2 * m) k) := by
          have h1 : (∑ k : Fin (2 * n), z' (Fin.castAdd (2 * m) k)) =
              ∑ k : Fin (2 * n), zExt k.val :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [zExt]
              rw [dite_eq_left (by omega : k.val < 2 * n + 2 * m)]
              exact congrArg z' (Fin.ext (Fin.val_castAdd (2 * m) k))
          rw [h1, sum_fin_two_mul n zExt]
        have hS_split : S = (∑ k : Fin (2 * n), z' (Fin.castAdd (2 * m) k)) +
            ∑ k : Fin (2 * m), z' (Fin.natAdd (2 * n) k) := by
          dsimp only [S]
          rw [Fin.sum_univ_add (a := 2 * n) (b := 2 * m) z']
        dsimp only [zDigit]
        by_cases hdm : d < m
        · rw [ite_eq_left hdm]
          have hsum_part1 : (∑ i ∈ Finset.range n,
              ((if h : 2 * i < 2 * n + 2 * m then
                  (if litOccursSAT Φ i true d = true then z' ⟨2 * i, h⟩ else 0) else 0) +
               (if h : 2 * i + 1 < 2 * n + 2 * m then
                  (if litOccursSAT Φ i false d = true then z' ⟨2 * i + 1, h⟩ else 0) else 0))) ≤
              ∑ k : Fin (2 * n), z' (Fin.castAdd (2 * m) k) := by
            rw [← hsum_var]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            apply Nat.add_le_add <;> (split_ifs <;> simp)
          have hsum_part2 :
              (if h : 2 * n + 2 * d < 2 * n + 2 * m then z' ⟨2 * n + 2 * d, h⟩ else 0) ≤
                ∑ k : Fin (2 * m), z' (Fin.natAdd (2 * n) k) := by
            have h1 : 2 * n + 2 * d < 2 * n + 2 * m := by omega
            rw [dite_eq_left h1]
            exact Finset.single_le_sum (f := fun k : Fin (2 * m) ↦ z' (Fin.natAdd (2 * n) k))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨2 * d, by omega⟩ : Fin (2 * m)))
          omega
        · rw [ite_eq_right hdm]
          by_cases hdmn : d < m + n
          · rw [ite_eq_left hdmn]
            have h1 : 2 * (d - m) < 2 * n + 2 * m := by omega
            have h2 : 2 * (d - m) + 1 < 2 * n + 2 * m := by omega
            rw [dite_eq_left h1, dite_eq_left h2]
            have hne : (⟨2 * (d - m), h1⟩ : Fin (2 * n + 2 * m)) ≠ ⟨2 * (d - m) + 1, h2⟩ := by
              intro h; simp at h
            have hs := Finset.sum_le_sum_of_subset (f := z')
              (Finset.subset_univ {⟨2 * (d - m), h1⟩, ⟨2 * (d - m) + 1, h2⟩})
            rw [Finset.sum_pair hne] at hs
            exact hs
          · rw [ite_eq_right hdmn]
            have h1 : 2 * n + 2 * (d - (m + n)) < 2 * n + 2 * m := by omega
            have h2 : 2 * n + 2 * (d - (m + n)) + 1 < 2 * n + 2 * m := by omega
            rw [dite_eq_left h1, dite_eq_left h2]
            have hne : (⟨2 * n + 2 * (d - (m + n)), h1⟩ : Fin (2 * n + 2 * m)) ≠
                ⟨2 * n + 2 * (d - (m + n)) + 1, h2⟩ := by intro h; simp at h
            have hs := Finset.sum_le_sum_of_subset (f := z')
              (Finset.subset_univ {⟨2 * n + 2 * (d - (m + n)), h1⟩,
                ⟨2 * n + 2 * (d - (m + n)) + 1, h2⟩})
            rw [Finset.sum_pair hne] at hs
            exact hs
      have hzd_lt_R : ∀ d < 2 * m + n, zDigit z' d < R := fun d hd ↦
        (hzd_le_S d hd).trans_lt hS_bd
      have htail_lt_Rmn :
          ∑ d ∈ Finset.range (2 * m + n), zDigit z' d * R ^ d < R ^ (2 * m + n) := by
        have hbound : ∑ d ∈ Finset.range (2 * m + n), zDigit z' d * R ^ d ≤
            S * ∑ d ∈ Finset.range (2 * m + n), R ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [mul_comm S (R ^ d), mul_comm (zDigit z' d) (R ^ d)]
          exact Nat.mul_le_mul_left (R ^ d) (hzd_le_S d (Finset.mem_range.mp hd))
        rcases eq_or_ne (2 * m + n) 0 with hq0 | hqpos
        · simp [hq0]
        · have hgeom_lt : ∀ q, ∑ d ∈ Finset.range q, R ^ d < R ^ q := fun q ↦ by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Finset.sum_range_succ, pow_succ']
              have hp : 1 ≤ R ^ q := Nat.one_le_pow q R (by omega)
              nlinarith
          have hsum_le : ∑ d ∈ Finset.range (2 * m + n), R ^ d < 2 * R ^ (2 * m + n - 1) := by
            nth_rw 1 [show 2 * m + n = (2 * m + n - 1) + 1 by omega]
            rw [Finset.sum_range_succ]
            have h1 := hgeom_lt (2 * m + n - 1)
            omega
          have hmul_lt : S * ∑ d ∈ Finset.range (2 * m + n), R ^ d ≤
              S * (2 * R ^ (2 * m + n - 1)) := Nat.mul_le_mul_left _ hsum_le.le
          have hmul_lt2 : S * (2 * R ^ (2 * m + n - 1)) < R * R ^ (2 * m + n - 1) := by
            have hp : 0 < R ^ (2 * m + n - 1) := by positivity
            nlinarith
          have hpow_eq : R * R ^ (2 * m + n - 1) = R ^ (2 * m + n) := by
            rw [← pow_succ', show 2 * m + n - 1 + 1 = 2 * m + n by omega]
          exact (hbound.trans hmul_lt).trans_lt (hpow_eq ▸ hmul_lt2)
      have htarget_tail_lt :
          ∑ d ∈ Finset.range (2 * m + n),
            (if d < m then 3 else if d < m + n then 1 else 2) * R ^ d < R ^ (2 * m + n) := by
        have h1 := mkTarget_lt_R_pow Φ
        dsimp only [mkTarget] at h1
        rw [show (n + 2 * m + 1) * R ^ (2 * m + n) =
          (n + 2 * m) * R ^ (2 * m + n) + R ^ (2 * m + n) by ring] at h1
        exact Nat.lt_of_add_lt_add_left h1
      have hS_eq : S = n + 2 * m := by
        have hboth : S * R ^ (2 * m + n) + ∑ d ∈ Finset.range (2 * m + n), zDigit z' d * R ^ d =
            (n + 2 * m) * R ^ (2 * m + n) +
              ∑ d ∈ Finset.range (2 * m + n),
                (if d < m then 3 else if d < m + n then 1 else 2) * R ^ d := by
          rw [← hW_eq]; dsimp only [mkTarget] at hW_eq_target; exact hW_eq_target
        have hdiv := congrArg (· / R ^ (2 * m + n)) hboth
        have hp : 0 < R ^ (2 * m + n) := by positivity
        rw [Nat.add_comm (S * _), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt htail_lt_Rmn,
          Nat.zero_add, Nat.add_comm ((n + 2 * m) * _), Nat.add_mul_div_right _ _ hp,
          Nat.div_eq_of_lt htarget_tail_lt, Nat.zero_add] at hdiv
        exact hdiv
      have htail_eq : ∑ d ∈ Finset.range (2 * m + n), zDigit z' d * R ^ d =
          ∑ d ∈ Finset.range (2 * m + n),
            (if d < m then 3 else if d < m + n then 1 else 2) * R ^ d := by
        have hboth : (n + 2 * m) * R ^ (2 * m + n) +
              ∑ d ∈ Finset.range (2 * m + n), zDigit z' d * R ^ d =
            (n + 2 * m) * R ^ (2 * m + n) +
              ∑ d ∈ Finset.range (2 * m + n),
                (if d < m then 3 else if d < m + n then 1 else 2) * R ^ d := by
          nth_rw 1 [← hS_eq]
          rw [← hW_eq]
          dsimp only [mkTarget] at hW_eq_target
          exact hW_eq_target
        exact Nat.add_left_cancel hboth
      have hdig := mkRadix_digits_unique R (2 * m + n) hR1 (zDigit z')
        (fun d ↦ if d < m then 3 else if d < m + n then 1 else 2)
        hzd_lt_R (fun d _ ↦ by split_ifs <;> omega) htail_eq
      let τ : Fin n → Bool := fun v ↦
        if h : 2 * v.val < 2 * n + 2 * m then decide (z' ⟨2 * v.val, h⟩ = 1) else false
      refine ⟨τ, fun c hc ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hdj := hdig j (by omega)
      have hdj_slk := hdig (m + n + j) (by omega)
      dsimp only [zDigit] at hdj hdj_slk
      rw [ite_eq_left hj, ite_eq_left hj] at hdj
      rw [ite_eq_right (by omega : ¬ m + n + j < m), ite_eq_right (by omega : ¬ m + n + j < m + n),
        ite_eq_right (by omega : ¬ m + n + j < m), ite_eq_right (by omega : ¬ m + n + j < m + n),
        Nat.add_sub_cancel_left] at hdj_slk
      have h1j : 2 * n + 2 * j < 2 * n + 2 * m := by omega
      have h2j : 2 * n + 2 * j + 1 < 2 * n + 2 * m := by omega
      rw [dite_eq_left h1j] at hdj
      rw [dite_eq_left h1j, dite_eq_left h2j] at hdj_slk
      have hslk_le2 : z' ⟨2 * n + 2 * j, h1j⟩ ≤ 2 := by omega
      have hsum_pos : ∑ i ∈ Finset.range n,
          ((if h : 2 * i < 2 * n + 2 * m then
              (if litOccursSAT Φ i true j = true then z' ⟨2 * i, h⟩ else 0) else 0) +
           (if h : 2 * i + 1 < 2 * n + 2 * m then
              (if litOccursSAT Φ i false j = true then z' ⟨2 * i + 1, h⟩ else 0) else 0)) ≠ 0 := by
        omega
      obtain ⟨i, hi_mem, hi_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos
      have hin : i < n := Finset.mem_range.mp hi_mem
      have hdi := hdig (m + i) (by omega)
      dsimp only [zDigit] at hdi
      rw [ite_eq_right (by omega : ¬ m + i < m), ite_eq_left (by omega : m + i < m + n),
        ite_eq_right (by omega : ¬ m + i < m), ite_eq_left (by omega : m + i < m + n),
        Nat.add_sub_cancel_left] at hdi
      have h1i : 2 * i < 2 * n + 2 * m := by omega
      have h2i : 2 * i + 1 < 2 * n + 2 * m := by omega
      rw [dite_eq_left h1i, dite_eq_left h2i] at hdi hi_pos
      have hocc : litOccursSAT Φ i (τ ⟨i, hin⟩) j = true := by
        have htau_def : τ ⟨i, hin⟩ = decide (z' ⟨2 * i, h1i⟩ = 1) := dite_eq_left h1i
        by_cases hzT : z' ⟨2 * i, h1i⟩ = 1
        · have hzF : z' ⟨2 * i + 1, h2i⟩ = 0 := by omega
          simp only [hzT, hzF, ite_self, add_zero] at hi_pos
          have hlt : litOccursSAT Φ i true j = true := by by_contra h; simp [h] at hi_pos
          rw [htau_def, decide_eq_true hzT]; exact hlt
        · have hz0 : z' ⟨2 * i, h1i⟩ = 0 := by omega
          have hzF : z' ⟨2 * i + 1, h2i⟩ = 1 := by omega
          simp only [hz0, hzF, ite_self, zero_add] at hi_pos
          have hlt : litOccursSAT Φ i false j = true := by by_contra h; simp [h] at hi_pos
          rw [htau_def, decide_eq_false hzT]; exact hlt
      rw [ThreeSATClause.satisfies_iff]
      rcases (litOccursSAT_true_iff hj).mp hocc with ⟨hv, hp⟩ | ⟨hv, hp⟩ | ⟨hv, hp⟩
      · left; have hfin : (Φ.clauses[j]'hj).1.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfin, hp]
      · right; left; have hfin : (Φ.clauses[j]'hj).2.1.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfin, hp]
      · right; right; have hfin : (Φ.clauses[j]'hj).2.2.1 = ⟨i, hin⟩ := Fin.ext hv; rw [hfin, hp]
    · rintro ⟨τ, hτ⟩
      let τNat (i : ℕ) : Bool := if h : i < n then τ ⟨i, h⟩ else false
      let clauseSatCnt (j : ℕ) : ℕ :=
        ∑ i ∈ Finset.range n, if litOccursSAT Φ i (τNat i) j = true then 1 else 0
      let z : Fin (2 * n + 2 * m) → ℕ := fun k ↦
        if k.val < 2 * n then
          let i := k.val / 2
          let pol := decide (k.val % 2 = 0)
          if τNat i = pol then 1 else 0
        else
          let j := (k.val - 2 * n) / 2
          let b := (k.val - 2 * n) % 2
          if b = 0 then 3 - clauseSatCnt j else clauseSatCnt j - 1
      have hsat_bounds : ∀ j < m, 1 ≤ clauseSatCnt j ∧ clauseSatCnt j ≤ 3 := fun j hj ↦ by
        have hlo : 1 ≤ clauseSatCnt j := by
          have hcsat :=
            ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
          have hex : ∃ v : Fin n, litOccursSAT Φ v.val (τ v) j = true := by
            rcases hcsat with h | h | h
            · exact ⟨(Φ.clauses[j]'hj).1.1, (litOccursSAT_true_iff hj).mpr (Or.inl ⟨rfl, h.symm⟩)⟩
            · exact ⟨(Φ.clauses[j]'hj).2.1.1,
                (litOccursSAT_true_iff hj).mpr (Or.inr (Or.inl ⟨rfl, h.symm⟩))⟩
            · exact ⟨(Φ.clauses[j]'hj).2.2.1,
                (litOccursSAT_true_iff hj).mpr (Or.inr (Or.inr ⟨rfl, h.symm⟩))⟩
          obtain ⟨v, hv⟩ := hex
          have hv' : (if litOccursSAT Φ v.val (τNat v.val) j = true then 1 else 0) = 1 := by
            simp [τNat, v.isLt, hv]
          exact hv'.ge.trans (Finset.single_le_sum
            (f := fun i ↦ if litOccursSAT Φ i (τNat i) j = true then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr v.isLt))
        have hhi : clauseSatCnt j ≤ 3 := by
          have hle : clauseSatCnt j ≤ ∑ i ∈ Finset.range n,
              ((if litOccursSAT Φ i true j = true then 1 else 0) +
               (if litOccursSAT Φ i false j = true then 1 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ by cases τNat i <;> simp
          exact hle.trans (litCountSAT_le_three Φ hj)
        exact ⟨hlo, hhi⟩
      have hz_sum : (∑ k : Fin (2 * n + 2 * m), z k) = n + 2 * m := by
        let zExt (idx : ℕ) : ℕ := if h : idx < 2 * n + 2 * m then z ⟨idx, h⟩ else 0
        rw [Fin.sum_univ_add (a := 2 * n) (b := 2 * m)]
        have hV_sum : (∑ k : Fin (2 * n), z (Fin.castAdd (2 * m) k)) = n := by
          have h1 : (∑ k : Fin (2 * n), z (Fin.castAdd (2 * m) k)) =
              ∑ k : Fin (2 * n), zExt k.val :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [zExt]
              rw [dite_eq_left (by omega : k.val < 2 * n + 2 * m)]
              rfl
          rw [h1, sum_fin_two_mul n zExt]
          have hpair : ∀ i ∈ Finset.range n, zExt (2 * i) + zExt (2 * i + 1) = 1 := fun i hi ↦ by
            have hin := Finset.mem_range.mp hi
            have hi1 : 2 * i < 2 * n + 2 * m := by omega
            have hi2 : 2 * i + 1 < 2 * n + 2 * m := by omega
            have hz1 : zExt (2 * i) = if τNat i = true then 1 else 0 := by
              simp [zExt, hi1, z, show 2 * i < 2 * n by omega, show (2 * i) / 2 = i by omega,
                show (2 * i) % 2 = 0 by omega]
            have hz2 : zExt (2 * i + 1) = if τNat i = false then 1 else 0 := by
              simp [zExt, hi2, z, show 2 * i + 1 < 2 * n by omega,
                show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
            rw [hz1, hz2]; cases τNat i <;> simp
          rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hS_sum : (∑ k : Fin (2 * m), z (Fin.natAdd (2 * n) k)) = 2 * m := by
          have h2 : (∑ k : Fin (2 * m), z (Fin.natAdd (2 * n) k)) =
              ∑ k : Fin (2 * m), zExt (2 * n + k.val) :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [zExt]
              rw [dite_eq_left (by omega : 2 * n + k.val < 2 * n + 2 * m)]
              rfl
          rw [h2, sum_fin_two_mul m (fun idx ↦ zExt (2 * n + idx))]
          have hpair : ∀ j ∈ Finset.range m,
              zExt (2 * n + 2 * j) + zExt (2 * n + (2 * j + 1)) = 2 := fun j hj ↦ by
            have hjm := Finset.mem_range.mp hj
            have hj1 : 2 * n + 2 * j < 2 * n + 2 * m := by omega
            have hj2 : 2 * n + (2 * j + 1) < 2 * n + 2 * m := by omega
            have hz1 : zExt (2 * n + 2 * j) = 3 - clauseSatCnt j := by
              simp only [zExt, dite_eq_left hj1, z,
                ite_eq_right (by omega : ¬ 2 * n + 2 * j < 2 * n),
                show (2 * n + 2 * j - 2 * n) / 2 = j by omega,
                show (2 * n + 2 * j - 2 * n) % 2 = 0 by omega, ↓reduceIte]
            have hz2 : zExt (2 * n + (2 * j + 1)) = clauseSatCnt j - 1 := by
              simp only [zExt, dite_eq_left hj2, z,
                ite_eq_right (by omega : ¬ 2 * n + (2 * j + 1) < 2 * n),
                show (2 * n + (2 * j + 1) - 2 * n) / 2 = j by omega,
                show (2 * n + (2 * j + 1) - 2 * n) % 2 = 1 by omega,
                ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
            have hbd := hsat_bounds j hjm
            rw [hz1, hz2]; omega
          rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        rw [hV_sum, hS_sum]
      have hzd_eq : ∀ d < 2 * m + n,
          zDigit z d = if d < m then 3 else if d < m + n then 1 else 2 := by
        intro d hd
        dsimp only [zDigit]
        by_cases hdm : d < m
        · rw [ite_eq_left hdm, ite_eq_left hdm]
          have h1j : 2 * n + 2 * d < 2 * n + 2 * m := by omega
          rw [dite_eq_left h1j]
          have hslk : z ⟨2 * n + 2 * d, h1j⟩ = 3 - clauseSatCnt d := by
            simp only [z, ite_eq_right (by omega : ¬ 2 * n + 2 * d < 2 * n),
              show (2 * n + 2 * d - 2 * n) / 2 = d by omega,
              show (2 * n + 2 * d - 2 * n) % 2 = 0 by omega, ↓reduceIte]
          have hvar : (∑ i ∈ Finset.range n,
              ((if h : 2 * i < 2 * n + 2 * m then
                  (if litOccursSAT Φ i true d = true then z ⟨2 * i, h⟩ else 0) else 0) +
               (if h : 2 * i + 1 < 2 * n + 2 * m then
                  (if litOccursSAT Φ i false d = true then z ⟨2 * i + 1, h⟩ else 0) else 0))) =
              clauseSatCnt d := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hin := Finset.mem_range.mp hi
            have h1i : 2 * i < 2 * n + 2 * m := by omega
            have h2i : 2 * i + 1 < 2 * n + 2 * m := by omega
            rw [dite_eq_left h1i, dite_eq_left h2i]
            have h1 : z ⟨2 * i, h1i⟩ = if τNat i = true then 1 else 0 := by
              simp [z, show 2 * i < 2 * n by omega, show (2 * i) / 2 = i by omega,
                show (2 * i) % 2 = 0 by omega]
            have h2 : z ⟨2 * i + 1, h2i⟩ = if τNat i = false then 1 else 0 := by
              simp [z, show 2 * i + 1 < 2 * n by omega, show (2 * i + 1) / 2 = i by omega,
                show (2 * i + 1) % 2 = 1 by omega]
            rw [h1, h2]
            cases τNat i <;> simp
          have hbd := hsat_bounds d hdm
          rw [hslk, hvar]; omega
        · rw [ite_eq_right hdm, ite_eq_right hdm]
          by_cases hdmn : d < m + n
          · rw [ite_eq_left hdmn, ite_eq_left hdmn]
            have hdi : d - m < n := by omega
            have h1i : 2 * (d - m) < 2 * n + 2 * m := by omega
            have h2i : 2 * (d - m) + 1 < 2 * n + 2 * m := by omega
            rw [dite_eq_left h1i, dite_eq_left h2i]
            have h1 : z ⟨2 * (d - m), h1i⟩ = if τNat (d - m) = true then 1 else 0 := by
              simp [z, show 2 * (d - m) < 2 * n by omega, show (2 * (d - m)) / 2 = d - m by omega,
                show (2 * (d - m)) % 2 = 0 by omega]
            have h2 : z ⟨2 * (d - m) + 1, h2i⟩ = if τNat (d - m) = false then 1 else 0 := by
              simp [z, show 2 * (d - m) + 1 < 2 * n by omega,
                show (2 * (d - m) + 1) / 2 = d - m by omega,
                show (2 * (d - m) + 1) % 2 = 1 by omega]
            rw [h1, h2]
            cases τNat (d - m) <;> simp
          · rw [ite_eq_right hdmn, ite_eq_right hdmn]
            have hdj : d - (m + n) < m := by omega
            have h1j : 2 * n + 2 * (d - (m + n)) < 2 * n + 2 * m := by omega
            have h2j : 2 * n + 2 * (d - (m + n)) + 1 < 2 * n + 2 * m := by omega
            rw [dite_eq_left h1j, dite_eq_left h2j]
            have h1 : z ⟨2 * n + 2 * (d - (m + n)), h1j⟩ = 3 - clauseSatCnt (d - (m + n)) := by
              simp only [z, ite_eq_right (by omega : ¬ 2 * n + 2 * (d - (m + n)) < 2 * n),
                show (2 * n + 2 * (d - (m + n)) - 2 * n) / 2 = d - (m + n) by omega,
                show (2 * n + 2 * (d - (m + n)) - 2 * n) % 2 = 0 by omega, ↓reduceIte]
            have h2 : z ⟨2 * n + 2 * (d - (m + n)) + 1, h2j⟩ = clauseSatCnt (d - (m + n)) - 1 := by
              simp [z, show ¬ 2 * n + 2 * (d - (m + n)) + 1 < 2 * n by omega,
                show (2 * n + 2 * (d - (m + n)) + 1 - 2 * n) / 2 = d - (m + n) by omega,
                show (2 * n + 2 * (d - (m + n)) + 1 - 2 * n) % 2 = 1 by omega]
            have hbd := hsat_bounds (d - (m + n)) hdj
            rw [h1, h2]; omega
      have hW_exact : (∑ k : Fin (2 * n + 2 * m), mkBaseWeight Φ k.val * z k) = mkTarget Φ := by
        rw [hsum_split z, hz_sum]
        dsimp only [mkTarget]
        congr 1
        exact Finset.sum_congr rfl fun d hd ↦ by rw [hzd_eq d (Finset.mem_range.mp hd)]
      exact ⟨z, hW_exact.ge, hW_exact.le⟩
  · rw [threeSATToMinKnapsack, dite_eq_right hM_pos]
    have hm0 : Φ.clauses.length = 0 := by omega
    have hc0 : Φ.clauses = [] := List.eq_nil_of_length_eq_zero hm0
    have hsat : Φ ∈ threeSATLanguage := by
      rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff, hc0]
      exact ⟨fun _ ↦ false, fun _ hc ↦ (List.not_mem_nil hc).elim⟩
    have hknap : trivialSatMinKnapsack ∈ minKnapsackLanguage :=
      ⟨fun _ ↦ 0, by simp [trivialSatMinKnapsack], by simp [trivialSatMinKnapsack]⟩
    exact ⟨fun _ ↦ hsat, fun _ ↦ hknap⟩

private lemma map_val_finRange (K : ℕ) : (List.finRange K).map Fin.val = List.range K :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

/-- `threeSATToMinKnapsack` is computable in polynomial time from `encodeThreeSAT` to
`encodeMinKnapsack`. -/
theorem computableInPolyTime_threeSATToMinKnapsack :
    ComputableInPolyTime encodeThreeSAT encodeMinKnapsack threeSATToMinKnapsack := by
  let eid := (id : List Bool → List Bool)
  have hn : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
    computableInPolyTime_numVars_threeSAT
  have hm : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length) :=
    computableInPolyTime_numClauses_threeSAT
  have hr : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ Φ.numVars + 2 * Φ.clauses.length + 4) :=
    padd (padd hn (pmul (pconst 2) hm)) (pconst 4)
  have hK : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ 2 * Φ.clauses.length + Φ.numVars) :=
    padd (pmul (pconst 2) hm) hn
  have hM : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ 2 * Φ.numVars + 2 * Φ.clauses.length) :=
    padd (pmul (pconst 2) hn) (pmul (pconst 2) hm)
  have hS : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ Φ.numVars + 2 * Φ.clauses.length) :=
    padd hn (pmul (pconst 2) hm)
  have hOcc : ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) encodeBool) unaryUnit)
      encodeBool (fun p : ((ThreeSATInstance × ℕ) × Bool) × ℕ ↦
        litOccursSAT p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    let enc1 := encodeProdList encodeThreeSAT unaryUnit
    let enc2 := encodeProdList enc1 encodeBool
    let enc3 := encodeProdList enc2 unaryUnit
    have pΦ : ComputableInPolyTime enc3 encodeThreeSAT (fun p ↦ p.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have pi : ComputableInPolyTime enc3 unaryUnit (fun p ↦ p.1.1.2) :=
      pfst.comp (pfst.comp psnd)
    have ppol : ComputableInPolyTime enc3 encodeBool (fun p ↦ p.1.2) :=
      pfst.comp psnd
    have pj : ComputableInPolyTime enc3 unaryUnit (fun p ↦ p.2) := psnd
    have h1 := (peq ((pΦ.prodMk pj).comp computableInPolyTime_clauseLit1Var) pi).and
      ((pΦ.prodMk pj).comp computableInPolyTime_clauseLit1Pol |>.beq_bool ppol)
    have h2 := (peq ((pΦ.prodMk pj).comp computableInPolyTime_clauseLit2Var) pi).and
      ((pΦ.prodMk pj).comp computableInPolyTime_clauseLit2Pol |>.beq_bool ppol)
    have h3 := (peq ((pΦ.prodMk pj).comp computableInPolyTime_clauseLit3Var) pi).and
      ((pΦ.prodMk pj).comp computableInPolyTime_clauseLit3Pol |>.beq_bool ppol)
    exact ((h1.or h2).or h3).of_eq fun _ ↦ rfl
  let digitBaseWeight (Φ : ThreeSATInstance) (idx d : ℕ) : ℕ :=
    let n := Φ.numVars
    let m := Φ.clauses.length
    if idx < 2 * n then
      if d < m then if litOccursSAT Φ (idx / 2) (decide (idx % 2 = 0)) d then 1 else 0
      else if d = m + idx / 2 then 1 else 0
    else
      let j := (idx - 2 * n) / 2
      let b := (idx - 2 * n) % 2
      if d < m then if d = j ∧ b = 0 then 1 else 0
      else if d = m + n + j then 1 else 0
  have hBaseEq : ∀ Φ idx, idx < 2 * Φ.numVars + 2 * Φ.clauses.length →
      mkBaseWeight Φ idx =
        baseTwoPowTop (Φ.numVars + 2 * Φ.clauses.length + 4) 1
          (2 * Φ.clauses.length + Φ.numVars) (digitBaseWeight Φ idx) := by
    intro Φ idx hidx
    let r := Φ.numVars + 2 * Φ.clauses.length + 4
    rw [baseTwoPowTop_def]
    dsimp only [mkBaseWeight, mkRadix]
    change (2 ^ r) ^ (2 * Φ.clauses.length + Φ.numVars) + _ =
      1 * (2 ^ r) ^ (2 * Φ.clauses.length + Φ.numVars) +
        ∑ d ∈ Finset.range (2 * Φ.clauses.length + Φ.numVars),
          digitBaseWeight Φ idx d * (2 ^ r) ^ d
    rw [one_mul]
    congr 1
    by_cases hlt : idx < 2 * Φ.numVars
    · rw [ite_eq_left hlt,
        show 2 * Φ.clauses.length + Φ.numVars =
          (Φ.clauses.length + Φ.numVars) + Φ.clauses.length by omega,
        Finset.sum_range_add, Finset.sum_range_add]
      have hlo : (∑ j ∈ Finset.range Φ.clauses.length,
          if litOccursSAT Φ (idx / 2) (decide (idx % 2 = 0)) j then (2 ^ r) ^ j else 0) =
          ∑ d ∈ Finset.range Φ.clauses.length, digitBaseWeight Φ idx d * (2 ^ r) ^ d :=
        Finset.sum_congr rfl fun d hd ↦ by
          have hdm := Finset.mem_range.mp hd
          dsimp only [digitBaseWeight]
          rw [ite_eq_left hlt, ite_eq_left hdm]
          cases litOccursSAT Φ (idx / 2) (decide (idx % 2 = 0)) d <;> simp
      have hmid : (2 ^ r) ^ (Φ.clauses.length + idx / 2) =
          ∑ x ∈ Finset.range Φ.numVars,
            digitBaseWeight Φ idx (Φ.clauses.length + x) *
              (2 ^ r) ^ (Φ.clauses.length + x) := by
        have hi : idx / 2 < Φ.numVars := by omega
        symm
        rw [Finset.sum_eq_single (idx / 2)]
        · dsimp only [digitBaseWeight]
          rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ Φ.clauses.length + idx / 2 < _),
            ite_eq_left rfl, one_mul]
        · intro x _ hx
          dsimp only [digitBaseWeight]
          rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ Φ.clauses.length + x < _),
            ite_eq_right (by omega : Φ.clauses.length + x ≠ Φ.clauses.length + idx / 2), zero_mul]
        · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
      have hhi : ∑ x ∈ Finset.range Φ.clauses.length,
          digitBaseWeight Φ idx (Φ.clauses.length + Φ.numVars + x) *
            (2 ^ r) ^ (Φ.clauses.length + Φ.numVars + x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          dsimp only [digitBaseWeight]
          rw [ite_eq_left hlt,
            ite_eq_right (by omega : ¬ Φ.clauses.length + Φ.numVars + x < _),
            ite_eq_right (by omega : Φ.clauses.length + Φ.numVars + x ≠ _), zero_mul]
      rw [hlo, hmid, hhi, add_zero, add_comm]
    · rw [ite_eq_right hlt,
        show 2 * Φ.clauses.length + Φ.numVars =
          (Φ.clauses.length + Φ.numVars) + Φ.clauses.length by omega,
        Finset.sum_range_add, Finset.sum_range_add]
      let j := (idx - 2 * Φ.numVars) / 2
      let b := (idx - 2 * Φ.numVars) % 2
      have hjm : j < Φ.clauses.length := by omega
      have hlo : (if b = 0 then (2 ^ r) ^ j else 0) =
          ∑ d ∈ Finset.range Φ.clauses.length, digitBaseWeight Φ idx d * (2 ^ r) ^ d := by
        by_cases hb : b = 0
        · rw [ite_eq_left hb]
          symm
          rw [Finset.sum_eq_single j]
          · dsimp only [digitBaseWeight]
            rw [ite_eq_right hlt, ite_eq_left hjm, ite_eq_left ⟨rfl, hb⟩, one_mul]
          · intro d hd hdj
            have hdm := Finset.mem_range.mp hd
            dsimp only [digitBaseWeight]
            rw [ite_eq_right hlt, ite_eq_left hdm,
              ite_eq_right (fun h : d = j ∧ b = 0 ↦ hdj h.1), zero_mul]
          · intro hmem; exact absurd (Finset.mem_range.mpr hjm) hmem
        · rw [ite_eq_right hb]
          symm
          exact Finset.sum_eq_zero fun d hd ↦ by
            have hdm := Finset.mem_range.mp hd
            dsimp only [digitBaseWeight]
            rw [ite_eq_right hlt, ite_eq_left hdm,
              ite_eq_right (fun h : d = j ∧ b = 0 ↦ hb h.2), zero_mul]
      have hmid : ∑ x ∈ Finset.range Φ.numVars,
          digitBaseWeight Φ idx (Φ.clauses.length + x) * (2 ^ r) ^ (Φ.clauses.length + x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxn := Finset.mem_range.mp hx
          dsimp only [digitBaseWeight]
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ Φ.clauses.length + x < _),
            ite_eq_right (by omega : Φ.clauses.length + x ≠
              Φ.clauses.length + Φ.numVars + (idx - 2 * Φ.numVars) / 2), zero_mul]
      have hhi : (2 ^ r) ^ (Φ.clauses.length + Φ.numVars + j) =
          ∑ x ∈ Finset.range Φ.clauses.length,
            digitBaseWeight Φ idx (Φ.clauses.length + Φ.numVars + x) *
              (2 ^ r) ^ (Φ.clauses.length + Φ.numVars + x) := by
        symm
        rw [Finset.sum_eq_single j]
        · dsimp only [digitBaseWeight]
          rw [ite_eq_right hlt,
            ite_eq_right (by omega : ¬ Φ.clauses.length + Φ.numVars + j < _),
            ite_eq_left rfl, one_mul]
        · intro x _ hxj
          dsimp only [digitBaseWeight]
          rw [ite_eq_right hlt,
            ite_eq_right (by omega : ¬ Φ.clauses.length + Φ.numVars + x < _),
            ite_eq_right (by omega : Φ.clauses.length + Φ.numVars + x ≠
              Φ.clauses.length + Φ.numVars + j), zero_mul]
        · intro hmem; exact absurd (Finset.mem_range.mpr hjm) hmem
      rw [hlo, hmid, hhi, add_zero, add_comm]
  have hDigitBW : ComputableInPolyTime (encodeProdList (encodeProdList encodeThreeSAT unaryUnit)
      unaryUnit) unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ digitBaseWeight q.1.1 q.1.2 q.2) := by
    let encQ := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
    let qΦ : (ThreeSATInstance × ℕ) × ℕ → ThreeSATInstance := fun q ↦ q.1.1
    let qidx : (ThreeSATInstance × ℕ) × ℕ → ℕ := fun q ↦ q.1.2
    let qd : (ThreeSATInstance × ℕ) × ℕ → ℕ := fun q ↦ q.2
    have hqΦ : ComputableInPolyTime encQ encodeThreeSAT qΦ := pfst.comp pfst
    have hqidx : ComputableInPolyTime encQ unaryUnit qidx := pfst.comp psnd
    have hqd : ComputableInPolyTime encQ unaryUnit qd := psnd
    have hqn : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.numVars) := hqΦ.comp hn
    have hqm : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.clauses.length) := hqΦ.comp hm
    have hocc_q : ComputableInPolyTime encQ encodeBool
        (fun q ↦ litOccursSAT q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0)) q.2) :=
      (((hqΦ.prodMk (pdiv hqidx (pconst 2))).prodMk
        (peq (pmod hqidx (pconst 2)) (pconst 0))).prodMk hqd).comp hOcc
    have hA : ComputableInPolyTime encQ encodeBool (fun q ↦ decide (q.1.2 < 2 * q.1.1.numVars)) :=
      plt hqidx (pmul (pconst 2) hqn)
    have hB : ComputableInPolyTime encQ encodeBool (fun q ↦ decide (q.2 < q.1.1.clauses.length)) :=
      plt hqd hqm
    have hEq1 : ComputableInPolyTime encQ encodeBool
        (fun q ↦ decide (q.2 = q.1.1.clauses.length + q.1.2 / 2)) :=
      peq hqd (padd hqm (pdiv hqidx (pconst 2)))
    have hEq2 : ComputableInPolyTime encQ encodeBool
        (fun q ↦ decide (q.2 = (q.1.2 - 2 * q.1.1.numVars) / 2) &&
          decide ((q.1.2 - 2 * q.1.1.numVars) % 2 = 0)) :=
      (peq hqd (pdiv (psub hqidx (pmul (pconst 2) hqn)) (pconst 2))).and
        (peq (pmod (psub hqidx (pmul (pconst 2) hqn)) (pconst 2)) (pconst 0))
    have hEq3 : ComputableInPolyTime encQ encodeBool
        (fun q ↦ decide (q.2 = q.1.1.clauses.length + q.1.1.numVars +
          (q.1.2 - 2 * q.1.1.numVars) / 2)) :=
      peq hqd (padd (padd hqm hqn) (pdiv (psub hqidx (pmul (pconst 2) hqn)) (pconst 2)))
    refine (ComputableInPolyTime.ite hA
      (ComputableInPolyTime.ite hB
        (ComputableInPolyTime.ite hocc_q (pconst 1) (pconst 0))
        (ComputableInPolyTime.ite hEq1 (pconst 1) (pconst 0)))
      (ComputableInPolyTime.ite hB
        (ComputableInPolyTime.ite hEq2 (pconst 1) (pconst 0))
        (ComputableInPolyTime.ite hEq3 (pconst 1) (pconst 0)))).of_eq fun q ↦ ?_
    dsimp only [digitBaseWeight]
    by_cases h1 : q.1.2 < 2 * q.1.1.numVars <;> by_cases h2 : q.2 < q.1.1.clauses.length <;>
      simp [h1, h2]
  have hBaseEnc : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) eid
      (fun p : ThreeSATInstance × ℕ ↦
        if p.2 < 2 * p.1.numVars + 2 * p.1.clauses.length then
          encodeBinaryNatList [mkBaseWeight p.1 p.2]
        else []) := by
    let encP := encodeProdList encodeThreeSAT unaryUnit
    have hdigits := ((pfst.comp hK).build_flatMap_bool
      (computableInPolyTime_encodeTwoPowDigit ((pfst.comp pfst).comp hr) hDigitBW)).of_eq
        fun _ : ThreeSATInstance × ℕ ↦ rfl
    have hfull := papp hdigits (pconst (ea := encP) [true, true, false, false])
    refine (ComputableInPolyTime.ite (plt psnd (pfst.comp hM)) hfull (pconst [])).of_eq
      fun ⟨Φ, idx⟩ ↦ ?_
    by_cases hidx : idx < 2 * Φ.numVars + 2 * Φ.clauses.length
    · rw [ite_eq_left hidx, ite_eq_left (by simpa using hidx), hBaseEq Φ idx hidx,
        encodeBinaryNatList_singleton_baseTwoPowTop _ 1 _ (by decide) _ (fun d _ ↦ by
          have hle1 : digitBaseWeight Φ idx d ≤ 1 := by
            dsimp only [digitBaseWeight]; split_ifs <;> omega
          have h16 : 16 ≤ 2 ^ (Φ.numVars + 2 * Φ.clauses.length + 4) := by
            rw [show (16 : ℕ) = 2 ^ 4 by decide]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          omega)]
      simp [encodeBinaryNat_def, Nat.one_bits, List.append_assoc]
    · rw [ite_eq_right hidx, ite_eq_right (by simpa using hidx)]
  have hTargetEnc : ComputableInPolyTime encodeThreeSAT eid
      (fun Φ ↦ encodeBinaryNatList [mkTarget Φ]) := by
    let digitTgt (Φ : ThreeSATInstance) (d : ℕ) : ℕ :=
      if d < Φ.clauses.length then 3 else if d < Φ.clauses.length + Φ.numVars then 1 else 2
    have hDigitTgt : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
        (fun q : ThreeSATInstance × ℕ ↦ digitTgt q.1 q.2) :=
      (ComputableInPolyTime.ite (plt psnd (pfst.comp hm)) (pconst 3)
        (ComputableInPolyTime.ite (plt psnd (padd (pfst.comp hm) (pfst.comp hn)))
          (pconst 1) (pconst 2))).of_eq fun ⟨_, _⟩ ↦ by
            dsimp only [digitTgt, Function.comp_apply]
            split_ifs <;> simp_all
    have hdigits := hK.build_flatMap_bool
      (computableInPolyTime_encodeTwoPowDigit (pfst.comp hr) hDigitTgt)
    have hC := hS.comp computableInPolyTime_encodeBinaryNatSingleton
    refine (papp hdigits hC).of_eq fun Φ ↦ ?_
    have hmk : mkTarget Φ = baseTwoPowTop (Φ.numVars + 2 * Φ.clauses.length + 4)
        (Φ.numVars + 2 * Φ.clauses.length) (2 * Φ.clauses.length + Φ.numVars) (digitTgt Φ) := by
      rw [baseTwoPowTop_def]; rfl
    by_cases hS0 : Φ.numVars + 2 * Φ.clauses.length = 0
    · have hn0 : Φ.numVars = 0 := by omega
      have hm0 : Φ.clauses.length = 0 := by omega
      simp [mkTarget, hn0, hm0]
    · rw [hmk, encodeBinaryNatList_singleton_baseTwoPowTop _ _ _ hS0 _ (fun d _ ↦ by
          have h16 : 16 ≤ 2 ^ (Φ.numVars + 2 * Φ.clauses.length + 4) := by
            rw [show (16 : ℕ) = 2 ^ 4 by decide]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hle3 : digitTgt Φ d ≤ 3 := by dsimp only [digitTgt]; split_ifs <;> omega
          omega), List.append_assoc]
      congr 1
      dsimp only [Function.comp_apply]
      rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil]
  have hHead := papp (hM.comp computableInPolyTime_encodeBinaryNatSingleton)
    (papp hTargetEnc hTargetEnc)
  have hItemsPair : ComputableInPolyTime encodeThreeSAT eid
      (fun Φ ↦ encodeBinaryNatList
        ((List.finRange (2 * Φ.numVars + 2 * Φ.clauses.length)).flatMap
          fun k ↦ [mkBaseWeight Φ k.val, mkBaseWeight Φ k.val])) := by
    refine (hM.build_flatMap_bool (papp hBaseEnc hBaseEnc)).of_eq fun Φ ↦ ?_
    rw [encodeBinaryNatList_flatMap]
    have hfin := map_val_finRange (2 * Φ.numVars + 2 * Φ.clauses.length)
    calc (List.range (2 * Φ.numVars + 2 * Φ.clauses.length)).flatMap (fun idx ↦
          (if idx < 2 * Φ.numVars + 2 * Φ.clauses.length then
              encodeBinaryNatList [mkBaseWeight Φ idx] else []) ++
          (if idx < 2 * Φ.numVars + 2 * Φ.clauses.length then
              encodeBinaryNatList [mkBaseWeight Φ idx] else []))
        = (List.range (2 * Φ.numVars + 2 * Φ.clauses.length)).flatMap (fun idx ↦
            if idx < 2 * Φ.numVars + 2 * Φ.clauses.length then
              encodeBinaryNatList [mkBaseWeight Φ idx, mkBaseWeight Φ idx] else []) := by
          refine List.flatMap_congr fun idx _ ↦ ?_
          split_ifs
          · exact (encodeBinaryNatList_append [mkBaseWeight Φ idx] [mkBaseWeight Φ idx]).symm
          · rfl
      _ = ((List.finRange (2 * Φ.numVars + 2 * Φ.clauses.length)).map Fin.val).flatMap (fun idx ↦
            if idx < 2 * Φ.numVars + 2 * Φ.clauses.length then
              encodeBinaryNatList [mkBaseWeight Φ idx, mkBaseWeight Φ idx] else []) := by
          rw [← hfin]
      _ = (List.finRange (2 * Φ.numVars + 2 * Φ.clauses.length)).flatMap (fun k ↦
            encodeBinaryNatList [mkBaseWeight Φ k.val, mkBaseWeight Φ k.val]) := by
          rw [List.flatMap_map]
          refine List.flatMap_congr fun k _ ↦ ?_
          rw [ite_eq_left k.isLt]
  refine computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite (peq hM (pconst 0))
      (pconst (eb := eid) (encodeMinKnapsack trivialSatMinKnapsack))
      (papp hHead hItemsPair))
    fun Φ ↦ ?_
  by_cases h0 : 2 * Φ.numVars + 2 * Φ.clauses.length = 0
  · have hnp : ¬ 0 < 2 * Φ.numVars + 2 * Φ.clauses.length := by omega
    rw [threeSATToMinKnapsack, dite_eq_right hnp]
    simp [h0]
  · have hp : 0 < 2 * Φ.numVars + 2 * Φ.clauses.length := Nat.pos_of_ne_zero h0
    rw [threeSATToMinKnapsack, dite_eq_left hp]
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    rw [encodeMinKnapsack_def, encodeBinaryNatList_append]
    congr 1
    rw [← encodeBinaryNatList_append, ← encodeBinaryNatList_append]
    rfl

/-- Polynomial-time many-one reduction `threeSATLanguage ≤_m^p minKnapsackLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_minKnapsack :
    PolyTimeManyOneReducible encodeThreeSAT encodeMinKnapsack
      threeSATLanguage minKnapsackLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToMinKnapsack, computableInPolyTime_threeSATToMinKnapsack,
      fun Φ ↦ (threeSATToMinKnapsack_mem_iff Φ).symm⟩

/-- Unconditional $\mathrm{NP}$-hardness of `minKnapsackLanguage` under `encodeMinKnapsack`. -/
theorem isNPHard_minKnapsackLanguage :
    IsNPHard encodeMinKnapsack minKnapsackLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_minKnapsack

/-- Concrete positive and negative benchmark instances for `minKnapsackLanguage`. -/
theorem exists_mem_and_notMem_minKnapsackLanguage :
    ∃ I₁ I₂ : MinKnapsackDecisionInstance,
      I₁ ∈ minKnapsackLanguage ∧ I₂ ∉ minKnapsackLanguage :=
  ⟨threeSATToMinKnapsack satWitnessThreeSAT, threeSATToMinKnapsack unsatWitnessThreeSAT,
    (threeSATToMinKnapsack_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem,
    mt (threeSATToMinKnapsack_mem_iff unsatWitnessThreeSAT).mp unsatWitnessThreeSAT_not_mem⟩

end Papers.arxiv_2411_01370
