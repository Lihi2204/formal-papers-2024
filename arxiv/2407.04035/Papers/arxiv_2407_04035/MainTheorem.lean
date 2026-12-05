module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Emanuel Juliano, Aldo
   Procacci, "A remark on the Whitney Broken Circuit Theorem", arXiv:2407.04035 (v1),
   https://arxiv.org/abs/2407.04035v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04035.MinimalTree
public import Papers.arxiv_2407_04035.PenroseIdentity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots

/-!
# Partition-Scheme Representation of the Chromatic Polynomial and Whitney's Theorem

This module proves under standard Lean axioms the main partition-scheme representation of the
chromatic polynomial, the scheme-invariance of its forest-size coefficients alongside an explicit
triangle-graph witness demonstrating strong dependence of the scheme-free forest set on the
partition scheme, and the specialization to the minimal-tree partition scheme recovering Whitney's
Broken Circuit Theorem from Paula M. S. Fialho, Emanuel Juliano, and Aldo Procacci,
*"A remark on the Whitney Broken Circuit Theorem"* (`arXiv:2407.04035v1`, Sections 1–2):

1. **Main partition-scheme representation**: positive integer evaluation identities
   `chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests`,
   `pottsZeroTempPartition_eq_sum_schemeFreeForests`, and
   `properColorings_card_eq_sum_schemeFreeForests`, exact polynomial identity
   `chromaticPolynomial_eq_sum_schemeFreeForests` in `Polynomial ℤ`, and general field evaluation
   identity `chromaticPolynomial_aeval_eq_sum_schemeFreeForests` for any nonzero `q ≠ 0`.
2. **Coefficient scheme-invariance and triangle-graph non-vacuity witness**: exact chromatic
   coefficient formula `coeff_chromaticPolynomial_eq_schemeFreeForests_card`, scheme-independence
   `card_schemeFreeForests_filter_card_eq` of the size-`k` forest counts, and two explicit
   partition schemes `triangleScheme₁` and `triangleScheme₂` on `(⊤ : SimpleGraph (Fin 3))` with
   `triangleScheme₁ ≠ triangleScheme₂` and distinct scheme-free forest families
   `schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₁ ≠
   schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₂` whose size-`k` counts agree
   (`1, 3, 2` for `k = 0, 1, 2`).
3. **Minimal-tree specialization and Whitney's Broken Circuit Theorem**: specialization to
   `minimalTreeScheme G` (`chromaticPolynomial_aeval_eq_sum_minimalTreeScheme` and
   `chromaticPolynomial_eq_sum_minimalTreeScheme`), derivation of Whitney's Broken Circuit Theorem
   (`whitney_broken_circuit_theorem`, `chromaticPolynomial_eq_sum_brokenCircuitFreeForests`,
   `chromaticPolynomial_eval_nat_eq_sum_brokenCircuitFreeForests`,
   `properColorings_card_eq_sum_brokenCircuitFreeForests`, and
   `coeff_chromaticPolynomial_eq_brokenCircuitFreeForests_card`), and size-`0` and size-`1`
   broken-circuit-free and scheme-free forest count formulas.

## Main declarations

- `Papers.arxiv_2407_04035.chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests`,
  `Papers.arxiv_2407_04035.properColorings_card_eq_sum_schemeFreeForests`,
  `Papers.arxiv_2407_04035.chromaticPolynomial_eq_sum_schemeFreeForests`,
  `Papers.arxiv_2407_04035.chromaticPolynomial_aeval_eq_sum_schemeFreeForests`
- `Papers.arxiv_2407_04035.coeff_chromaticPolynomial_eq_schemeFreeForests_card`,
  `Papers.arxiv_2407_04035.card_schemeFreeForests_filter_card_eq`,
  `Papers.arxiv_2407_04035.triangleScheme₁`,
  `Papers.arxiv_2407_04035.triangleScheme₂`,
  `Papers.arxiv_2407_04035.triangleScheme₁_ne_triangleScheme₂`,
  `Papers.arxiv_2407_04035.schemeFreeForests_triangleScheme_ne`
- `Papers.arxiv_2407_04035.chromaticPolynomial_aeval_eq_sum_minimalTreeScheme`,
  `Papers.arxiv_2407_04035.whitney_broken_circuit_theorem`,
  `Papers.arxiv_2407_04035.chromaticPolynomial_eq_sum_brokenCircuitFreeForests`,
  `Papers.arxiv_2407_04035.coeff_chromaticPolynomial_eq_brokenCircuitFreeForests_card`,
  `Papers.arxiv_2407_04035.card_brokenCircuitFreeForests_filter_card_zero`,
  `Papers.arxiv_2407_04035.card_brokenCircuitFreeForests_filter_card_one`

## Source correspondence

- `main.tex` (`arXiv:2407.04035v1`, Section 1, lines 335–419, and
  Section 2, line 551):
  - Theorem 1.3, `(1.5)`, and Section 2 conclusion
    (line 551): `chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests`,
    `pottsZeroTempPartition_eq_sum_schemeFreeForests`,
    `properColorings_card_eq_sum_schemeFreeForests`,
    `chromaticPolynomial_eq_sum_schemeFreeForests`,
    `chromaticPolynomial_aeval_eq_sum_schemeFreeForests`,
    `chromaticPolynomial_aeval_eq_polymerPartition`
  - Remark (lines 383–392): `card_schemeFreeForests_filter_eq_zero_of_gt`,
    `coeff_chromaticPolynomial_eq_schemeFreeForests_card`,
    `card_schemeFreeForests_filter_card_eq`, `triangleEdgeOrder₁`, `triangleEdgeOrder₂`,
    `triangleScheme₁`, `triangleScheme₂`, `triangleWitnessForest`,
    `triangleWitnessForest_notMem_schemeFreeForests₁`,
    `triangleWitnessForest_mem_schemeFreeForests₂`, `schemeFreeForests_triangleScheme_ne`,
    `triangleScheme₁_ne_triangleScheme₂`, `card_schemeFreeForests_triangle_zero`,
    `card_schemeFreeForests_triangle_one`, `card_schemeFreeForests_triangle_two`
  - Lines 395–419 and `(1.6)`:
    `chromaticPolynomial_aeval_eq_sum_minimalTreeScheme`,
    `chromaticPolynomial_eq_sum_minimalTreeScheme`
  - Theorem 1.1, `(1.3)`:
    `whitney_broken_circuit_theorem`,
    `chromaticPolynomial_eq_sum_brokenCircuitFreeForests`,
    `chromaticPolynomial_eval_nat_eq_sum_brokenCircuitFreeForests`,
    `properColorings_card_eq_sum_brokenCircuitFreeForests`,
    `coeff_chromaticPolynomial_eq_brokenCircuitFreeForests_card`,
    `card_brokenCircuitFreeForests_filter_card_eq`,
    `brokenCircuitFreeForests_filter_card_zero`,
    `card_brokenCircuitFreeForests_filter_card_zero`,
    `brokenCircuitFreeForests_filter_card_one`,
    `card_brokenCircuitFreeForests_filter_card_one`,
    `card_schemeFreeForests_filter_card_zero`,
    `card_schemeFreeForests_filter_card_one`

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2407_04035

/-! ### 1. Partition-scheme representation of the chromatic polynomial -/

/-- **Partition-scheme representation of the chromatic polynomial at positive integers**: for any
finite simple graph `G`, partition scheme `m` in `G`, and `q : ℕ` with `0 < q`,
`G.chromaticPolynomial.eval (q : ℤ)` equals
`q ^ Fintype.card V * ∑ F ∈ schemeFreeForests G m, (-1 / q) ^ F.card` in `ℝ`. -/
theorem chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) {q : ℕ} (hq : 0 < q) :
    ((G.chromaticPolynomial.eval (q : ℤ) : ℤ) : ℝ) =
      (q : ℝ) ^ Fintype.card V *
        ∑ F ∈ schemeFreeForests G m, (-1 / (q : ℝ)) ^ F.card := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [chromaticPolynomial_eval_nat_eq_polymerPartition G hq,
    polymerPartition_eq_sum_schemeFreeForests m hq0]

/-- Zero-temperature antiferromagnetic Potts partition function expressed via scheme-free forests
for `0 < q`. -/
theorem pottsZeroTempPartition_eq_sum_schemeFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) {q : ℕ} (hq : 0 < q) :
    pottsZeroTempPartition G q =
      (q : ℝ) ^ Fintype.card V *
        ∑ F ∈ schemeFreeForests G m, (-1 / (q : ℝ)) ^ F.card := by
  rw [pottsZeroTempPartition_eq_chromaticPolynomial,
    chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests G m hq]

/-- Number of proper `q`-colorings of `G` expressed via scheme-free forests for `0 < q`. -/
theorem properColorings_card_eq_sum_schemeFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) {q : ℕ} (hq : 0 < q) :
    ((properColorings G q).card : ℝ) =
      (q : ℝ) ^ Fintype.card V *
        ∑ F ∈ schemeFreeForests G m, (-1 / (q : ℝ)) ^ F.card := by
  rw [← pottsZeroTempPartition_eq_card_properColorings,
    pottsZeroTempPartition_eq_sum_schemeFreeForests G m hq]

private lemma pow_mul_neg_one_div_pow {K : Type*} [Field K] {n d : ℕ} (hd : d ≤ n) {q : K}
    (hq : q ≠ 0) :
    q ^ n * (-1 / q) ^ d = (-1 : K) ^ d * q ^ (n - d) := by
  have hsplit : n = (n - d) + d := (Nat.sub_add_cancel hd).symm
  conv_lhs => rw [hsplit, pow_add]
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ (-1 : K) hq, mul_comm]

/-- **Exact polynomial partition-scheme representation of `G.chromaticPolynomial`** in
`Polynomial ℤ`: for any finite simple graph `G` and partition scheme `m` in `G`,
`G.chromaticPolynomial =
∑ F ∈ schemeFreeForests G m, (-1) ^ F.card * X ^ (Fintype.card V - F.card)`. -/
theorem chromaticPolynomial_eq_sum_schemeFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) :
    G.chromaticPolynomial =
      ∑ F ∈ schemeFreeForests G m,
        (-1 : Polynomial ℤ) ^ F.card * X ^ (Fintype.card V - F.card) := by
  let Q : Polynomial ℤ :=
    ∑ F ∈ schemeFreeForests G m,
      (-1 : Polynomial ℤ) ^ F.card * X ^ (Fintype.card V - F.card)
  refine Polynomial.eq_of_infinite_eval_eq G.chromaticPolynomial Q ?_
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) :=
    fun _ _ hab ↦ by dsimp only at hab; omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  change G.chromaticPolynomial.eval ((n + 1 : ℕ) : ℤ) = Q.eval ((n + 1 : ℕ) : ℤ)
  apply Int.cast_injective (α := ℝ)
  have hpos : 0 < n + 1 := Nat.succ_pos n
  have hq0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests G m hpos, Finset.mul_sum]
  have heval : Q.eval ((n + 1 : ℕ) : ℤ) =
      ∑ F ∈ schemeFreeForests G m,
        (-1 : ℤ) ^ F.card * ((n + 1 : ℕ) : ℤ) ^ (Fintype.card V - F.card) := by
    simp [Q, eval_finsetSum]
  rw [heval, Int.cast_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hcard : F.card ≤ Fintype.card V :=
    card_le_card_of_mem_forests (schemeFreeForests_subset_forests G m hF)
  rw [pow_mul_neg_one_div_pow hcard hq0]
  push_cast
  rfl

/-- **Partition-scheme representation of the chromatic polynomial over an arbitrary field**:
for any finite simple graph `G`, partition scheme `m` in `G`, field `K`, and nonzero `q ≠ 0` in
`K`, `Polynomial.aeval q G.chromaticPolynomial =
q ^ Fintype.card V * ∑ F ∈ schemeFreeForests G m, (-1 / q) ^ F.card`. -/
theorem chromaticPolynomial_aeval_eq_sum_schemeFreeForests {V K : Type*} [Fintype V]
    [Field K] (G : SimpleGraph V) (m : PartitionScheme G) {q : K} (hq : q ≠ 0) :
    Polynomial.aeval q G.chromaticPolynomial =
      q ^ Fintype.card V * ∑ F ∈ schemeFreeForests G m, (-1 / q) ^ F.card := by
  rw [chromaticPolynomial_eq_sum_schemeFreeForests G m, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hcard : F.card ≤ Fintype.card V :=
    card_le_card_of_mem_forests (schemeFreeForests_subset_forests G m hF)
  simp only [map_mul, map_pow, map_neg, map_one, aeval_X]
  exact (pow_mul_neg_one_div_pow hcard hq).symm

/-- Polymer gas partition function representation of `G.chromaticPolynomial` over any field `K`
at any nonzero parameter `q ≠ 0`. -/
theorem chromaticPolynomial_aeval_eq_polymerPartition {V K : Type*} [Fintype V] [Field K]
    (G : SimpleGraph V) {q : K} (hq : q ≠ 0) :
    Polynomial.aeval q G.chromaticPolynomial =
      q ^ Fintype.card V * polymerPartition G q := by
  obtain ⟨m⟩ := instNonemptyPartitionScheme G
  rw [chromaticPolynomial_aeval_eq_sum_schemeFreeForests G m hq,
    polymerPartition_eq_sum_schemeFreeForests m hq]

/-! ### 2. Coefficient scheme-invariance and explicit triangle-graph scheme-dependence witness -/

/-- No scheme-free forest of `G` has strictly more than `Fintype.card V` edges. -/
theorem card_schemeFreeForests_filter_eq_zero_of_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) {k : ℕ} (hk : Fintype.card V < k) :
    ((schemeFreeForests G m).filter (fun F ↦ F.card = k)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hcard
  have hle := card_le_card_of_mem_forests (schemeFreeForests_subset_forests G m hF)
  omega

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- **Chromatic coefficient formula via scheme-free forests**: for `k ≤ Fintype.card V`, the
coefficient of `X ^ (Fintype.card V - k)` in `G.chromaticPolynomial` equals `(-1) ^ k` times the
number of `m`-scheme-free forests of `G` with `k` edges. -/
theorem coeff_chromaticPolynomial_eq_schemeFreeForests_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) {k : ℕ} (hk : k ≤ Fintype.card V) :
    G.chromaticPolynomial.coeff (Fintype.card V - k) =
      (-1 : ℤ) ^ k * (((schemeFreeForests G m).filter (fun F ↦ F.card = k)).card : ℤ) := by
  rw [chromaticPolynomial_eq_sum_schemeFreeForests G m, coeff_finset_sum]
  have hterm : ∀ F ∈ schemeFreeForests G m,
      ((-1 : Polynomial ℤ) ^ F.card * X ^ (Fintype.card V - F.card)).coeff
          (Fintype.card V - k) =
        if F.card = k then (-1 : ℤ) ^ k else 0 := by
    intro F hF
    have hle : F.card ≤ Fintype.card V :=
      card_le_card_of_mem_forests (schemeFreeForests_subset_forests G m hF)
    have hC : (-1 : Polynomial ℤ) ^ F.card = C ((-1 : ℤ) ^ F.card) := by simp
    rw [hC, coeff_C_mul, coeff_X_pow]
    split_ifs with hsub hcard hcard
    · rw [hcard, mul_one]
    · omega
    · omega
    · exact mul_zero _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Scheme-invariance of size-`k` forest counts**: for any two partition schemes `m` and `m'`
in `G` and every `k : ℕ`, `schemeFreeForests G m` and `schemeFreeForests G m'` contain the exact
same number of forests of cardinality `k`. -/
theorem card_schemeFreeForests_filter_card_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m m' : PartitionScheme G) (k : ℕ) :
    ((schemeFreeForests G m).filter (fun F ↦ F.card = k)).card =
      ((schemeFreeForests G m').filter (fun F ↦ F.card = k)).card := by
  by_cases hk : k ≤ Fintype.card V
  · have h₁ := coeff_chromaticPolynomial_eq_schemeFreeForests_card G m hk
    have h₂ := coeff_chromaticPolynomial_eq_schemeFreeForests_card G m' hk
    have heq : (-1 : ℤ) ^ k * (((schemeFreeForests G m).filter (fun F ↦ F.card = k)).card : ℤ) =
        (-1 : ℤ) ^ k * (((schemeFreeForests G m').filter (fun F ↦ F.card = k)).card : ℤ) :=
      h₁.symm.trans h₂
    have hne : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by decide)
    exact Nat.cast_inj.mp (mul_left_cancel₀ hne heq)
  · have hgt : Fintype.card V < k := Nat.lt_of_not_ge hk
    rw [card_schemeFreeForests_filter_eq_zero_of_gt G m hgt,
      card_schemeFreeForests_filter_eq_zero_of_gt G m' hgt]

private def trianglePairSum : Sym2 (Fin 3) → ℕ :=
  Sym2.lift ⟨fun a b ↦ a.1 + b.1, fun a b ↦ Nat.add_comm a.1 b.1⟩

private lemma fin3_pair_eq_of_sum_eq :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a.1 + b.1 = c.1 + d.1 →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide

private lemma trianglePairSum_injOn_edgeSet :
    Function.Injective (fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ trianglePairSum e.1) := by
  rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
  apply Subtype.ext
  induction e₁ with | h a b =>
  induction e₂ with | h c d =>
    exact Sym2.eq_iff.mpr (fin3_pair_eq_of_sum_eq a b c d
      ((⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp h₁)
      ((⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp h₂) heq)

private lemma trianglePairSum_le_four (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    trianglePairSum e.1 ≤ 4 := by
  rcases e with ⟨e, _⟩
  induction e with | h a b =>
    change a.1 + b.1 ≤ 4
    omega

private lemma trianglePairRevSum_injOn_edgeSet :
    Function.Injective (fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ 4 - trianglePairSum e.1) := by
  intro e₁ e₂ heq
  dsimp only at heq
  have h₁ := trianglePairSum_le_four e₁
  have h₂ := trianglePairSum_le_four e₂
  have hsum : trianglePairSum e₁.1 = trianglePairSum e₂.1 := by omega
  exact trianglePairSum_injOn_edgeSet hsum

/-- First explicit linear order on the edges of the triangle graph `(⊤ : SimpleGraph (Fin 3))`,
ordering `s(0, 1) < s(0, 2) < s(1, 2)`. -/
@[instance_reducible]
def triangleEdgeOrder₁ : LinearOrder (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  LinearOrder.lift' (fun e ↦ trianglePairSum e.1) trianglePairSum_injOn_edgeSet

/-- Second explicit linear order on the edges of the triangle graph `(⊤ : SimpleGraph (Fin 3))`,
ordering `s(1, 2) < s(0, 2) < s(0, 1)`. -/
@[instance_reducible]
def triangleEdgeOrder₂ : LinearOrder (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  LinearOrder.lift' (fun e ↦ 4 - trianglePairSum e.1) trianglePairRevSum_injOn_edgeSet

/-- Minimal-tree partition scheme on `(⊤ : SimpleGraph (Fin 3))` associated to
`triangleEdgeOrder₁`. -/
noncomputable def triangleScheme₁ : PartitionScheme (⊤ : SimpleGraph (Fin 3)) :=
  @minimalTreeScheme (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₁

/-- Definitional unfolding of `triangleScheme₁`. -/
theorem triangleScheme₁_def :
    triangleScheme₁ =
      @minimalTreeScheme (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₁ := by rfl

/-- Minimal-tree partition scheme on `(⊤ : SimpleGraph (Fin 3))` associated to
`triangleEdgeOrder₂`. -/
noncomputable def triangleScheme₂ : PartitionScheme (⊤ : SimpleGraph (Fin 3)) :=
  @minimalTreeScheme (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₂

/-- Definitional unfolding of `triangleScheme₂`. -/
theorem triangleScheme₂_def :
    triangleScheme₂ =
      @minimalTreeScheme (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₂ := by rfl

/-- Explicit two-edge spanning tree `{s(0, 1), s(0, 2)}` of `(⊤ : SimpleGraph (Fin 3))`
separating `schemeFreeForests` of `triangleScheme₁` and `triangleScheme₂`. -/
def triangleWitnessForest : Finset (Sym2 (Fin 3)) :=
  {s(0, 1), s(0, 2)}

/-- Definitional unfolding of `triangleWitnessForest`. -/
theorem triangleWitnessForest_def :
    triangleWitnessForest = ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by rfl

private lemma graphEdges_triangle_eq :
    graphEdges (⊤ : SimpleGraph (Fin 3)) = {s(0, 1), s(1, 2), s(2, 0)} := by
  ext e
  induction e with | h a b =>
    rw [mk_mem_graphEdges, SimpleGraph.top_adj]
    revert a b
    decide

/-- Under `triangleScheme₁`, `triangleWitnessForest` is the broken circuit obtained by deleting
`s(1, 2)` from the triangle, hence does not belong to
`schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₁`. -/
theorem triangleWitnessForest_notMem_schemeFreeForests₁ :
    triangleWitnessForest ∉ schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₁ := by
  rw [triangleScheme₁_def,
    @schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests
      (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₁,
    @mem_brokenCircuitFreeForests (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₁]
  intro ⟨_, hno⟩
  let h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  let h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  let h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  have hw_cyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, ?_, ?_⟩
    · change ([s(0, 1), s(1, 2), s(2, 0)] : List (Sym2 (Fin 3))).Nodup
      decide
    · intro h
      have hlen : (3 : ℕ) = 0 := congrArg SimpleGraph.Walk.length h
      omega
    · change ([1, 2, 0] : List (Fin 3)).Nodup
      decide
  let C : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(2, 0)}
  have hC : IsSimpleCircuit (⊤ : SimpleGraph (Fin 3)) C := by
    refine isSimpleCircuit_iff.mpr ⟨0, w, hw_cyc, fun e ↦ ?_⟩
    change e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) ↔
      e ∈ ([s(0, 1), s(1, 2), s(2, 0)] : List (Sym2 (Fin 3)))
    revert e
    decide
  let e12 : (⊤ : SimpleGraph (Fin 3)).edgeSet :=
    ⟨s(1, 2), (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mpr h12⟩
  have he12_C : (e12 : Sym2 (Fin 3)) ∈ C := by decide
  have he12_max : ∀ e' : (⊤ : SimpleGraph (Fin 3)).edgeSet,
      (e' : Sym2 (Fin 3)) ∈ C →
        @LE.le (⊤ : SimpleGraph (Fin 3)).edgeSet triangleEdgeOrder₁.toLE e' e12 := by
    rintro ⟨e', he'⟩ _
    induction e' with | h a b =>
      have hab : a ≠ b := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he'
      change a.1 + b.1 ≤ 1 + 2
      omega
  have hBC : ∀ x : Sym2 (Fin 3),
      x ∈ triangleWitnessForest ↔ x ∈ C ∧ x ≠ (e12 : Sym2 (Fin 3)) := by
    rw [triangleWitnessForest_def]
    decide
  exact hno ⟨triangleWitnessForest,
    (@isBrokenCircuit_iff (Fin 3) (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₁
      triangleWitnessForest).mpr ⟨C, hC, e12, he12_C, he12_max, hBC⟩,
    Finset.Subset.rfl⟩

/-- Under `triangleScheme₂`, the maximum edge of the triangle is `s(0, 1)`, so the unique broken
circuit is `{s(0, 2), s(1, 2)}` and `triangleWitnessForest` belongs to
`schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₂`. -/
theorem triangleWitnessForest_mem_schemeFreeForests₂ :
    triangleWitnessForest ∈ schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₂ := by
  rw [triangleScheme₂_def,
    @schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests
      (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₂,
    @mem_brokenCircuitFreeForests_iff_subset_and_no_brokenCircuit
      (Fin 3) _ (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₂]
  refine ⟨?_, ?_⟩
  · rw [triangleWitnessForest_def, graphEdges_triangle_eq]
    decide
  · rintro ⟨B, hB, hBF⟩
    obtain ⟨C, hC, e, heC, hemax, hBC⟩ :=
      (@isBrokenCircuit_iff (Fin 3) (⊤ : SimpleGraph (Fin 3)) triangleEdgeOrder₂ B).mp hB
    have hC_sub : C ⊆ {s(0, 1), s(1, 2), s(2, 0)} :=
      graphEdges_triangle_eq ▸ hC.subset_graphEdges
    have h3 : ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))).card ≤ C.card := by
      have hcard3 : ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))).card = 3 := by decide
      rw [hcard3]
      exact hC.three_le_card
    have hC_eq : C = {s(0, 1), s(1, 2), s(2, 0)} := Finset.eq_of_subset_of_card_le hC_sub h3
    let e01 : (⊤ : SimpleGraph (Fin 3)).edgeSet :=
      ⟨s(0, 1), (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mpr (by decide)⟩
    have he01_C : (e01 : Sym2 (Fin 3)) ∈ C := by rw [hC_eq]; decide
    have hle := hemax e01 he01_C
    change 4 - trianglePairSum s(0, 1) ≤ 4 - trianglePairSum e.1 at hle
    have hsum01 : trianglePairSum e01.1 = 1 := rfl
    have hsum_pos : 1 ≤ trianglePairSum e.1 := by
      rcases e with ⟨e', he'⟩
      induction e' with | h a b =>
        have hab : a ≠ b := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he'
        change 1 ≤ a.1 + b.1
        omega
    have hsum_eq : trianglePairSum e.1 = trianglePairSum e01.1 := by
      rw [hsum01]
      change 4 - 1 ≤ 4 - trianglePairSum e.1 at hle
      omega
    have he_eq : e = e01 := trianglePairSum_injOn_edgeSet hsum_eq
    have hs12_B : s(1, 2) ∈ B := (hBC s(1, 2)).mpr ⟨by rw [hC_eq]; decide, by rw [he_eq]; decide⟩
    have hs12_F : s(1, 2) ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) :=
      triangleWitnessForest_def ▸ hBF hs12_B
    revert hs12_F
    decide

/-- **Strong dependence of `schemeFreeForests` on the partition scheme**: on the triangle graph
`(⊤ : SimpleGraph (Fin 3))`, `triangleScheme₁` and `triangleScheme₂` yield distinct families of
scheme-free forests. -/
theorem schemeFreeForests_triangleScheme_ne :
    schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₁ ≠
      schemeFreeForests (⊤ : SimpleGraph (Fin 3)) triangleScheme₂ := fun heq ↦
  triangleWitnessForest_notMem_schemeFreeForests₁
    (heq ▸ triangleWitnessForest_mem_schemeFreeForests₂)

/-- The two minimal-tree partition schemes `triangleScheme₁` and `triangleScheme₂` on
`(⊤ : SimpleGraph (Fin 3))` are distinct. -/
theorem triangleScheme₁_ne_triangleScheme₂ : triangleScheme₁ ≠ triangleScheme₂ :=
  fun heq ↦ schemeFreeForests_triangleScheme_ne (heq ▸ rfl)

/-- For every partition scheme `m` on `(⊤ : SimpleGraph (Fin 3))`, there is `1` scheme-free
forest of size `0`. -/
theorem card_schemeFreeForests_triangle_zero (m : PartitionScheme (⊤ : SimpleGraph (Fin 3))) :
    ((schemeFreeForests (⊤ : SimpleGraph (Fin 3)) m).filter (fun F ↦ F.card = 0)).card = 1 := by
  have h := coeff_chromaticPolynomial_eq_schemeFreeForests_card (⊤ : SimpleGraph (Fin 3)) m
    (k := 0) (by simp)
  rw [SimpleGraph.chromaticPolynomial_top_fin_three, Fintype.card_fin] at h
  have hcoeff : ((X * (X - 1) * (X - 2) : Polynomial ℤ)).coeff 3 = 1 := by
    have hexp : (X * (X - 1) * (X - 2) : Polynomial ℤ) = X ^ 3 - 3 * X ^ 2 + 2 * X := by ring
    rw [hexp]
    simp [coeff_X_pow, coeff_X]
  rw [Nat.sub_zero, hcoeff, pow_zero, one_mul] at h
  exact Nat.cast_inj.mp h.symm

/-- For every partition scheme `m` on `(⊤ : SimpleGraph (Fin 3))`, there are `3` scheme-free
forests of size `1`. -/
theorem card_schemeFreeForests_triangle_one (m : PartitionScheme (⊤ : SimpleGraph (Fin 3))) :
    ((schemeFreeForests (⊤ : SimpleGraph (Fin 3)) m).filter (fun F ↦ F.card = 1)).card = 3 := by
  have h := coeff_chromaticPolynomial_eq_schemeFreeForests_card (⊤ : SimpleGraph (Fin 3)) m
    (k := 1) (by simp)
  rw [SimpleGraph.chromaticPolynomial_top_fin_three, Fintype.card_fin] at h
  have hcoeff : ((X * (X - 1) * (X - 2) : Polynomial ℤ)).coeff 2 = -3 := by
    have hexp : (X * (X - 1) * (X - 2) : Polynomial ℤ) = X ^ 3 - 3 * X ^ 2 + 2 * X := by ring
    rw [hexp]
    simp [coeff_X_pow, coeff_X]
  change ((X * (X - 1) * (X - 2) : Polynomial ℤ)).coeff 2 = _ at h
  rw [hcoeff] at h
  omega

/-- For every partition scheme `m` on `(⊤ : SimpleGraph (Fin 3))`, there are `2` scheme-free
forests of size `2`. -/
theorem card_schemeFreeForests_triangle_two (m : PartitionScheme (⊤ : SimpleGraph (Fin 3))) :
    ((schemeFreeForests (⊤ : SimpleGraph (Fin 3)) m).filter (fun F ↦ F.card = 2)).card = 2 := by
  have h := coeff_chromaticPolynomial_eq_schemeFreeForests_card (⊤ : SimpleGraph (Fin 3)) m
    (k := 2) (by simp)
  rw [SimpleGraph.chromaticPolynomial_top_fin_three, Fintype.card_fin] at h
  have hcoeff : ((X * (X - 1) * (X - 2) : Polynomial ℤ)).coeff 1 = 2 := by
    have hexp : (X * (X - 1) * (X - 2) : Polynomial ℤ) = X ^ 3 - 3 * X ^ 2 + 2 * X := by ring
    rw [hexp]
    simp [coeff_X_pow, coeff_X]
  change ((X * (X - 1) * (X - 2) : Polynomial ℤ)).coeff 1 = _ at h
  rw [hcoeff] at h
  omega

/-! ### 3. Minimal-tree specialization and Whitney's Broken Circuit Theorem -/

/-- **Minimal-tree partition-scheme representation of `G.chromaticPolynomial`** over a field `K`
at any nonzero `q ≠ 0`. -/
theorem chromaticPolynomial_aeval_eq_sum_minimalTreeScheme {V K : Type*} [Fintype V] [Field K]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] {q : K} (hq : q ≠ 0) :
    Polynomial.aeval q G.chromaticPolynomial =
      q ^ Fintype.card V *
        ∑ F ∈ schemeFreeForests G (minimalTreeScheme G), (-1 / q) ^ F.card :=
  chromaticPolynomial_aeval_eq_sum_schemeFreeForests G (minimalTreeScheme G) hq

/-- Minimal-tree partition-scheme representation of `G.chromaticPolynomial` in `Polynomial ℤ`. -/
theorem chromaticPolynomial_eq_sum_minimalTreeScheme {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] :
    G.chromaticPolynomial =
      ∑ F ∈ schemeFreeForests G (minimalTreeScheme G),
        (-1 : Polynomial ℤ) ^ F.card * X ^ (Fintype.card V - F.card) :=
  chromaticPolynomial_eq_sum_schemeFreeForests G (minimalTreeScheme G)

/-- **Whitney's Broken Circuit Theorem**: for any finite simple graph `G` equipped with a linear
order on `G.edgeSet` and any nonzero parameter `q ≠ 0` in a field `K`,
`Polynomial.aeval q G.chromaticPolynomial =
q ^ Fintype.card V * ∑ F ∈ brokenCircuitFreeForests G, (-1 / q) ^ F.card`. -/
theorem whitney_broken_circuit_theorem {V K : Type*} [Fintype V] [Field K]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] {q : K} (hq : q ≠ 0) :
    Polynomial.aeval q G.chromaticPolynomial =
      q ^ Fintype.card V * ∑ F ∈ brokenCircuitFreeForests G, (-1 / q) ^ F.card := by
  rw [chromaticPolynomial_aeval_eq_sum_minimalTreeScheme G hq,
    schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

/-- **Whitney's Broken Circuit Theorem (`Polynomial ℤ` form)**:
`G.chromaticPolynomial =
∑ F ∈ brokenCircuitFreeForests G, (-1) ^ F.card * X ^ (Fintype.card V - F.card)`. -/
theorem chromaticPolynomial_eq_sum_brokenCircuitFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] :
    G.chromaticPolynomial =
      ∑ F ∈ brokenCircuitFreeForests G,
        (-1 : Polynomial ℤ) ^ F.card * X ^ (Fintype.card V - F.card) := by
  rw [chromaticPolynomial_eq_sum_minimalTreeScheme G,
    schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

/-- **Whitney's Broken Circuit Theorem at positive integers**: for `0 < q`,
`G.chromaticPolynomial.eval (q : ℤ)` equals
`q ^ Fintype.card V * ∑ F ∈ brokenCircuitFreeForests G, (-1 / q) ^ F.card` in `ℝ`. -/
theorem chromaticPolynomial_eval_nat_eq_sum_brokenCircuitFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] {q : ℕ} (hq : 0 < q) :
    ((G.chromaticPolynomial.eval (q : ℤ) : ℤ) : ℝ) =
      (q : ℝ) ^ Fintype.card V *
        ∑ F ∈ brokenCircuitFreeForests G, (-1 / (q : ℝ)) ^ F.card := by
  rw [chromaticPolynomial_eval_nat_eq_sum_schemeFreeForests G (minimalTreeScheme G) hq,
    schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

/-- Number of proper `q`-colorings of `G` expressed via broken-circuit-free forests for `0 < q`.
-/
theorem properColorings_card_eq_sum_brokenCircuitFreeForests {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] {q : ℕ} (hq : 0 < q) :
    ((properColorings G q).card : ℝ) =
      (q : ℝ) ^ Fintype.card V *
        ∑ F ∈ brokenCircuitFreeForests G, (-1 / (q : ℝ)) ^ F.card := by
  rw [properColorings_card_eq_sum_schemeFreeForests G (minimalTreeScheme G) hq,
    schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

/-- **Chromatic coefficient interpretation via broken-circuit-free forests**: for
`k ≤ Fintype.card V`, `G.chromaticPolynomial.coeff (Fintype.card V - k)` equals `(-1) ^ k` times
the number of broken-circuit-free forests of `G` with `k` edges. -/
theorem coeff_chromaticPolynomial_eq_brokenCircuitFreeForests_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] {k : ℕ} (hk : k ≤ Fintype.card V) :
    G.chromaticPolynomial.coeff (Fintype.card V - k) =
      (-1 : ℤ) ^ k *
        (((brokenCircuitFreeForests G).filter (fun F ↦ F.card = k)).card : ℤ) := by
  rw [coeff_chromaticPolynomial_eq_schemeFreeForests_card G (minimalTreeScheme G) hk,
    schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests]

/-- The number of broken-circuit-free forests of size `k` is independent of the chosen linear
order on `G.edgeSet`. -/
theorem card_brokenCircuitFreeForests_filter_card_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ord₁ ord₂ : LinearOrder G.edgeSet) (k : ℕ) :
    ((@brokenCircuitFreeForests V _ G ord₁).filter (fun F ↦ F.card = k)).card =
      ((@brokenCircuitFreeForests V _ G ord₂).filter (fun F ↦ F.card = k)).card := by
  rw [← @schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests V _ G ord₁,
    ← @schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests V _ G ord₂]
  exact card_schemeFreeForests_filter_card_eq G
    (@minimalTreeScheme V _ G ord₁) (@minimalTreeScheme V _ G ord₂) k

/-- The empty edge set is the unique broken-circuit-free forest of cardinality `0`. -/
theorem brokenCircuitFreeForests_filter_card_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] :
    (brokenCircuitFreeForests G).filter (fun F ↦ F.card = 0) = {∅} := by
  ext F
  simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ empty_mem_brokenCircuitFreeForests G, h⟩⟩

/-- There is `1` broken-circuit-free forest of cardinality `0`. -/
@[simp] theorem card_brokenCircuitFreeForests_filter_card_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] :
    ((brokenCircuitFreeForests G).filter (fun F ↦ F.card = 0)).card = 1 := by
  rw [brokenCircuitFreeForests_filter_card_zero, Finset.card_singleton]

/-- Every single-edge subset `{e}` with `e ∈ graphEdges G` is a broken-circuit-free forest. -/
theorem singleton_mem_brokenCircuitFreeForests {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] {e : Sym2 V} (he : e ∈ graphEdges G) :
    {e} ∈ brokenCircuitFreeForests G := by
  rw [mem_brokenCircuitFreeForests_iff_subset_and_no_brokenCircuit G]
  refine ⟨Finset.singleton_subset_iff.mpr he, fun ⟨B, hB, hBsub⟩ ↦ ?_⟩
  have h2 : 2 ≤ B.card := hB.two_le_card G
  have h1 : B.card ≤ 1 := (Finset.card_le_card hBsub).trans (Finset.card_singleton e).le
  omega

/-- The broken-circuit-free forests of cardinality `1` are precisely the singletons `{e}` for
`e ∈ graphEdges G`. -/
theorem brokenCircuitFreeForests_filter_card_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [LinearOrder G.edgeSet] :
    (brokenCircuitFreeForests G).filter (fun F ↦ F.card = 1) =
      (graphEdges G).map ⟨fun e ↦ {e}, fun _ _ h ↦ Finset.singleton_injective h⟩ := by
  ext F
  simp only [Finset.mem_filter, Finset.mem_map]
  refine ⟨fun ⟨hF, hcard⟩ ↦ ?_, fun ⟨e, he, hFeq⟩ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨e, Finset.singleton_subset_iff.mp
      ((mem_brokenCircuitFreeForests_iff_subset_and_no_brokenCircuit G).mp hF).1, rfl⟩
  · subst hFeq
    exact ⟨singleton_mem_brokenCircuitFreeForests G he, Finset.card_singleton e⟩

/-- The number of broken-circuit-free forests of cardinality `1` equals `(graphEdges G).card`. -/
@[simp] theorem card_brokenCircuitFreeForests_filter_card_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder G.edgeSet] :
    ((brokenCircuitFreeForests G).filter (fun F ↦ F.card = 1)).card = (graphEdges G).card := by
  rw [brokenCircuitFreeForests_filter_card_one, Finset.card_map]

/-- For every partition scheme `m` in `G`, there is `1` scheme-free forest of cardinality `0`. -/
@[simp] theorem card_schemeFreeForests_filter_card_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) :
    ((schemeFreeForests G m).filter (fun F ↦ F.card = 0)).card = 1 := by
  have heq : (schemeFreeForests G m).filter (fun F ↦ F.card = 0) = {∅} := by
    ext F
    simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ empty_mem_schemeFreeForests G m, h⟩⟩
  rw [heq, Finset.card_singleton]

/-- For every partition scheme `m` in `G`, the number of scheme-free forests of cardinality `1`
equals `(graphEdges G).card`. -/
@[simp] theorem card_schemeFreeForests_filter_card_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) :
    ((schemeFreeForests G m).filter (fun F ↦ F.card = 1)).card = (graphEdges G).card := by
  classical
  have _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let eqv := Fintype.equivFin G.edgeSet
  let ord : LinearOrder G.edgeSet := LinearOrder.lift' eqv eqv.injective
  rw [card_schemeFreeForests_filter_card_eq G m (@minimalTreeScheme V _ G ord) 1,
    @schemeFreeForests_minimalTreeScheme_eq_brokenCircuitFreeForests V _ G ord,
    @card_brokenCircuitFreeForests_filter_card_one V _ G ord]

end Papers.arxiv_2407_04035
