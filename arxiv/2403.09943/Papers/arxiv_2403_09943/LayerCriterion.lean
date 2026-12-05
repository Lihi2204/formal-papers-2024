module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of a Ball in a
   Hypercube", arXiv:2403.09943, https://arxiv.org/abs/2403.09943v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2403_09943.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted-Chain Layer Criterion, Sublayer Ratios, and KLYM Property of Spheres

This module formalizes the poset-theoretic criteria and sphere width formulas from Section 2 of
Kada Williams, *"The Width of a Ball in a Hypercube"* (`arXiv:2403.09943`), under standard Lean
axioms:

1. **Weighted-chain layer criterion on finite posets**: double-counting chain-hit weights shows
   that an antichain `L` visited by every chain in a weighted family is a maximum-size antichain
   whenever chain-hit weights within `L` do not exceed a positive threshold `κ` and chain-hit
   weights outside `L` are at least `κ` (and `L` is the unique maximum-size antichain under strict
   inequality outside `L`).
2. **Symmetrized sublayer-proportion criterion on `↥(ball p q r)`**: averaging over the transitive
   action of `Equiv.Perm (Fin p) × Equiv.Perm (Fin q)` on each sublayer $X_{i,j}$ converts
   sublayer chain-weight proportions $|\mathcal{C}_{i,j}| / |X_{i,j}|$ into pointwise chain-hit
   weights, proving Sperner optimality and Conjecture 2 (`BallUniqueLargestAntichain`). We also
   establish a concrete counterexample on $B_1[0,2]$ refuting the literal reversed inequality in
   the prose statement of the paper's Lemma.
3. **Adjacent sublayer ratio identities and monotonicity**: cross-multiplied binomial identities,
   exact rational ratios $|X_{i-1,j}| / |X_{i,j-1}| = (q - j + 1) i / ((p - i + 1) j)$, strict
   decrease in `j` at fixed radius, and linear comparison criteria.
4. **KLYM property and exact antichain width of spheres `↥(sphere p q r)`**: exact strict point
   height and height-layer formulas on $S_r[p,q]$, `IsKlymPoset ↥(sphere p q r)`, unimodality of
   sphere sublayers around `spherePeakJ`, and the closed-form width formula
   `antichainWidth ↥(sphere p q r) = p.choose (spherePeakI p q r) * q.choose (spherePeakJ p q r)`.

## Main declarations

- `Papers.arxiv_2403_09943.chainHitWeight`,
  `Papers.arxiv_2403_09943.maxAntichain_of_weightedChains`,
  `Papers.arxiv_2403_09943.uniqueMaxAntichain_of_weightedChains`: weighted-chain optimality and
  uniqueness criteria on general finite posets.
- `Papers.arxiv_2403_09943.sublayerChainWeight`,
  `Papers.arxiv_2403_09943.heightLayer_maxAntichain_of_sublayerProportions`,
  `Papers.arxiv_2403_09943.ballUniqueLargestAntichain_of_sublayerProportions`,
  `Papers.arxiv_2403_09943.ballUniqueLargestAntichain_of_sublayerChainWeight`: sublayer
  proportion criteria on `↥(ball p q r)`.
- `Papers.arxiv_2403_09943.literal_reversed_layerCriterion_false`: counterexample on `ball 0 2 1`
  to the reversed prose direction in `main.tex:97`.
- `Papers.arxiv_2403_09943.card_sublayer_adj_mul_eq`,
  `Papers.arxiv_2403_09943.sublayer_adj_ratio_eq`,
  `Papers.arxiv_2403_09943.sublayer_adj_ratio_strictAnti`,
  `Papers.arxiv_2403_09943.sublayer_adj_ratio_antitone`,
  `Papers.arxiv_2403_09943.card_sublayer_le_adj_iff`,
  `Papers.arxiv_2403_09943.card_sublayer_lt_adj_iff`,
  `Papers.arxiv_2403_09943.card_sublayer_sphere_le_adj_iff`,
  `Papers.arxiv_2403_09943.card_sublayer_sphere_lt_adj_iff`: adjacent sublayer ratio formulas,
  monotonicity, and linear comparison criteria.
- `Papers.arxiv_2403_09943.strictPointHeight_sphere_eq`,
  `Papers.arxiv_2403_09943.instIsKlymPosetSphere`,
  `Papers.arxiv_2403_09943.spherePeakJ`, `Papers.arxiv_2403_09943.spherePeakI`,
  `Papers.arxiv_2403_09943.card_sublayer_le_spherePeak`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_eq_sublayer`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_eq_choose`: KLYM property and exact width of
  spheres.

## Source correspondence

- `main.tex` (`arXiv:2403.09943`):
  - Lemma and proof (`main.tex:96-108`): `maxAntichain_of_weightedChains`,
    `uniqueMaxAntichain_of_weightedChains`, `heightLayer_maxAntichain_of_sublayerProportions`,
    `ballUniqueLargestAntichain_of_sublayerProportions`,
    `ballUniqueLargestAntichain_of_sublayerChainWeight`.
  - Observation (`main.tex:110-118`): `card_sublayer_adj_mul_eq`, `sublayer_adj_ratio_eq`,
    `sublayer_adj_ratio_strictAnti`, `sublayer_adj_ratio_antitone`.
  - Corollary (`main.tex:120-126`): `strictPointHeight_sphere_eq`, `instIsKlymPosetSphere`,
    `antichainWidth_sphere_eq_maxHeightLayerCard`.
  - Peak sublayer determination (`main.tex:128, 186`): `card_sublayer_le_adj_iff`,
    `card_sublayer_lt_adj_iff`, `card_sublayer_sphere_le_adj_iff`, `spherePeakJ`, `spherePeakI`,
    `card_sublayer_le_spherePeak`, `antichainWidth_sphere_eq_sublayer`,
    `antichainWidth_sphere_eq_choose`.

## Formalization Notes

- In Lemma (`main.tex:97`), the prose states *"if there is a layer such that these proportions are
  no larger outside than within, that layer is a maximal antichain"*, whereas the proof
  (`main.tex:105-106`) and downstream application (`main.tex:108`) use the opposite inequality
  (proportions within the target layer `≤` proportions outside). The literal reversed prose
  statement fails on $B_1[0,2]$ (`literal_reversed_layerCriterion_false`); the repaired statements
  are `heightLayer_maxAntichain_of_sublayerProportions` and
  `ballUniqueLargestAntichain_of_sublayerProportions`.
- In the proof of the Corollary (`main.tex:125`), ascending along a maximal chain in $S_r[p,q]$
  proceeds by adding an element of $\{p+1,\dots,p+q\}$ and *re-adding* (reducing the removed set
  of) an element of $\{1,\dots,p\}$, rather than removing an element of $\{1,\dots,p\}$.
-/

public section

namespace Papers.arxiv_2403_09943

open Finset Order

/-! ### General weighted-chain layer criterion on finite posets -/

section WeightedChainCriterion

/-- Total weight of chains in `C` containing a point `x : P`. -/
def chainHitWeight {P ι : Type*} [DecidableEq P] [Fintype ι] (C : ι → Finset P) (w : ι → ℚ)
    (x : P) : ℚ :=
  ∑ c : ι, if x ∈ C c then w c else 0

/-- Definitional characterization of `chainHitWeight`. -/
theorem chainHitWeight_def {P ι : Type*} [DecidableEq P] [Fintype ι] (C : ι → Finset P)
    (w : ι → ℚ) (x : P) :
    chainHitWeight C w x = ∑ c : ι, if x ∈ C c then w c else 0 := by
  unfold chainHitWeight; rfl

/-- Filter-sum expression for `chainHitWeight`. -/
theorem chainHitWeight_eq_sum_filter {P ι : Type*} [DecidableEq P] [Fintype ι]
    (C : ι → Finset P) (w : ι → ℚ) (x : P) :
    chainHitWeight C w x = ∑ c ∈ Finset.univ.filter (fun c ↦ x ∈ C c), w c := by
  rw [chainHitWeight_def, Finset.sum_filter]

/-- Over any antichain `A`, the sum of `chainHitWeight` is at most the total chain weight. -/
theorem sum_chainHitWeight_antichain_le {P ι : Type*} [PartialOrder P] [DecidableEq P]
    [Fintype ι] {C : ι → Finset P} {w : ι → ℚ} {A : Finset P}
    (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set P))
    (hw_nonneg : ∀ c, 0 ≤ w c) :
    ∑ x ∈ A, chainHitWeight C w x ≤ ∑ c : ι, w c := by
  simp only [chainHitWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hle_one : (A.filter (fun x ↦ x ∈ C c)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra hne
    obtain ⟨huA, huC⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hvC⟩ := Finset.mem_filter.mp hv
    rcases hchain c huC hvC hne with hle | hle
    · exact hA huA hvA hne hle
    · exact hA hvA huA (Ne.symm hne) hle
  calc
    ∑ x ∈ A, (if x ∈ C c then w c else 0)
      = ∑ _x ∈ A.filter (fun x ↦ x ∈ C c), w c := (Finset.sum_filter _ _).symm
    _ = ((A.filter (fun x ↦ x ∈ C c)).card : ℚ) * w c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * w c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle_one) (hw_nonneg c)
    _ = w c := one_mul _

/-- Over an antichain `L` met by every chain in `C`, the sum of `chainHitWeight` equals the total
chain weight. -/
theorem sum_chainHitWeight_eq_of_hit {P ι : Type*} [PartialOrder P] [DecidableEq P] [Fintype ι]
    {C : ι → Finset P} (w : ι → ℚ) {L : Finset P}
    (hL : IsAntichain (· ≤ ·) (L : Set P))
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set P))
    (hhit : ∀ c, ∃ x ∈ L, x ∈ C c) :
    ∑ x ∈ L, chainHitWeight C w x = ∑ c : ι, w c := by
  simp only [chainHitWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨x₀, hx₀L, hx₀C⟩ := hhit c
  have hcard_eq : (L.filter (fun x ↦ x ∈ C c)).card = 1 := by
    apply le_antisymm
    · refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      by_contra hne
      obtain ⟨huL, huC⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvL, hvC⟩ := Finset.mem_filter.mp hv
      rcases hchain c huC hvC hne with hle | hle
      · exact hL huL hvL hne hle
      · exact hL hvL huL (Ne.symm hne) hle
    · exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀L, hx₀C⟩⟩
  calc
    ∑ x ∈ L, (if x ∈ C c then w c else 0)
      = ∑ _x ∈ L.filter (fun x ↦ x ∈ C c), w c := (Finset.sum_filter _ _).symm
    _ = ((L.filter (fun x ↦ x ∈ C c)).card : ℚ) * w c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = w c := by rw [hcard_eq, Nat.cast_one, one_mul]

/-- If `∑ c, w c = L.card * κ` for an antichain `L` met by every chain in `C` and
`chainHitWeight C w x ≤ κ` on `L`, then `chainHitWeight C w x = κ` for every `x ∈ L`. -/
theorem chainHitWeight_eq_of_sum_eq {P ι : Type*} [PartialOrder P] [DecidableEq P] [Fintype ι]
    {C : ι → Finset P} {w : ι → ℚ} {L : Finset P} {κ : ℚ}
    (hL : IsAntichain (· ≤ ·) (L : Set P))
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set P))
    (hhit : ∀ c, ∃ x ∈ L, x ∈ C c)
    (hsum : ∑ c : ι, w c = L.card * κ)
    (hle_in : ∀ x ∈ L, chainHitWeight C w x ≤ κ) :
    ∀ x ∈ L, chainHitWeight C w x = κ := by
  have hsumL : ∑ x ∈ L, chainHitWeight C w x = ∑ _x ∈ L, κ := by
    rw [sum_chainHitWeight_eq_of_hit w hL hchain hhit, hsum, Finset.sum_const, nsmul_eq_mul]
  intro x hx
  by_contra hne
  have hlt : chainHitWeight C w x < κ := lt_of_le_of_ne (hle_in x hx) hne
  have hstrict : ∑ y ∈ L, chainHitWeight C w y < ∑ _y ∈ L, κ :=
    Finset.sum_lt_sum hle_in ⟨x, hx, hlt⟩
  exact hstrict.ne hsumL

private lemma sum_eq_sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℚ) :
    ∑ x ∈ s, f x = ∑ x ∈ s ∩ t, f x + ∑ x ∈ s \ t, f x := by
  have hunion : s ∩ t ∪ s \ t = s := by
    ext a
    by_cases ha : a ∈ t <;> simp
  conv_lhs => rw [← hunion]
  exact Finset.sum_union
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)

/-- **Weighted-chain maximum-antichain criterion**: if `L` is an antichain in a finite poset `P`,
every chain `C c` of nonnegative weight `w c` meets `L`, `0 < κ`, `chainHitWeight C w x ≤ κ` for
all `x ∈ L`, and `κ ≤ chainHitWeight C w x` for all `x ∉ L`, then `antichainWidth P = L.card`. -/
theorem maxAntichain_of_weightedChains {P ι : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [Fintype ι] {C : ι → Finset P} {w : ι → ℚ} {L : Finset P} {κ : ℚ}
    (hL : IsAntichain (· ≤ ·) (L : Set P))
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set P))
    (hw_nonneg : ∀ c, 0 ≤ w c)
    (hhit : ∀ c, ∃ x ∈ L, x ∈ C c)
    (hκ_pos : 0 < κ)
    (hle_in : ∀ x ∈ L, chainHitWeight C w x ≤ κ)
    (hge_out : ∀ x ∉ L, κ ≤ chainHitWeight C w x) :
    antichainWidth P = L.card := by
  apply le_antisymm
  · obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    rw [← hAcard]
    by_contra hnot
    have hlt_card : L.card < A.card := Nat.lt_of_not_ge hnot
    have hcard_L : L.card = (A ∩ L).card + (L \ A).card := by
      rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
    have hcard_A : A.card = (A ∩ L).card + (A \ L).card :=
      (Finset.card_inter_add_card_sdiff A L).symm
    have hsdiff_lt : (L \ A).card < (A \ L).card := by omega
    have hsum_LA : ∑ x ∈ L \ A, chainHitWeight C w x ≤ ((L \ A).card : ℚ) * κ := by
      calc
        ∑ x ∈ L \ A, chainHitWeight C w x
          ≤ ∑ _x ∈ L \ A, κ :=
            Finset.sum_le_sum fun x hx ↦ hle_in x (Finset.mem_sdiff.mp hx).1
        _ = ((L \ A).card : ℚ) * κ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_AL : ((A \ L).card : ℚ) * κ ≤ ∑ x ∈ A \ L, chainHitWeight C w x := by
      calc
        ((A \ L).card : ℚ) * κ
          = ∑ _x ∈ A \ L, κ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A \ L, chainHitWeight C w x :=
            Finset.sum_le_sum fun x hx ↦ hge_out x (Finset.mem_sdiff.mp hx).2
    have hstrict_sdiff :
        ∑ x ∈ L \ A, chainHitWeight C w x < ∑ x ∈ A \ L, chainHitWeight C w x := by
      have hmul_lt : ((L \ A).card : ℚ) * κ < ((A \ L).card : ℚ) * κ :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hsdiff_lt) hκ_pos
      linarith
    have hdecomp_L :
        ∑ x ∈ L, chainHitWeight C w x =
          ∑ x ∈ A ∩ L, chainHitWeight C w x + ∑ x ∈ L \ A, chainHitWeight C w x := by
      rw [Finset.inter_comm, sum_eq_sum_inter_add_sum_sdiff L A]
    have hdecomp_A :
        ∑ x ∈ A, chainHitWeight C w x =
          ∑ x ∈ A ∩ L, chainHitWeight C w x + ∑ x ∈ A \ L, chainHitWeight C w x :=
      sum_eq_sum_inter_add_sum_sdiff A L _
    have hsum_L := sum_chainHitWeight_eq_of_hit w hL hchain hhit
    have hsum_A := sum_chainHitWeight_antichain_le hA hchain hw_nonneg
    linarith
  · exact card_le_antichainWidth hL

/-- **Weighted-chain unique-maximum-antichain criterion**: under the hypotheses of
`maxAntichain_of_weightedChains` with strict inequality `κ < chainHitWeight C w x` for all `x ∉ L`,
`L` is the unique largest antichain of `P`. -/
theorem uniqueMaxAntichain_of_weightedChains {P ι : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [Fintype ι] {C : ι → Finset P} {w : ι → ℚ} {L : Finset P} {κ : ℚ}
    (hL : IsAntichain (· ≤ ·) (L : Set P))
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set P))
    (hw_nonneg : ∀ c, 0 ≤ w c)
    (hhit : ∀ c, ∃ x ∈ L, x ∈ C c)
    (hκ_pos : 0 < κ)
    (hle_in : ∀ x ∈ L, chainHitWeight C w x ≤ κ)
    (hgt_out : ∀ x ∉ L, κ < chainHitWeight C w x)
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hA_card : antichainWidth P ≤ A.card) :
    A = L := by
  have hw_eq : antichainWidth P = L.card :=
    maxAntichain_of_weightedChains hL hchain hw_nonneg hhit hκ_pos hle_in
      (fun x hx ↦ (hgt_out x hx).le)
  have hLA_le : L.card ≤ A.card := hw_eq ▸ hA_card
  by_contra hne
  have hnot_sub : ¬ A ⊆ L := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hLA_le)
  have hAL_nonempty : (A \ L).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
  have hcard_L : L.card = (A ∩ L).card + (L \ A).card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hcard_A : A.card = (A ∩ L).card + (A \ L).card :=
    (Finset.card_inter_add_card_sdiff A L).symm
  have hsdiff_le : (L \ A).card ≤ (A \ L).card := by omega
  have hsum_LA : ∑ x ∈ L \ A, chainHitWeight C w x ≤ ((L \ A).card : ℚ) * κ := by
    calc
      ∑ x ∈ L \ A, chainHitWeight C w x
        ≤ ∑ _x ∈ L \ A, κ :=
          Finset.sum_le_sum fun x hx ↦ hle_in x (Finset.mem_sdiff.mp hx).1
      _ = ((L \ A).card : ℚ) * κ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_AL : ((A \ L).card : ℚ) * κ < ∑ x ∈ A \ L, chainHitWeight C w x := by
    calc
      ((A \ L).card : ℚ) * κ
        = ∑ _x ∈ A \ L, κ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ x ∈ A \ L, chainHitWeight C w x :=
          Finset.sum_lt_sum_of_nonempty hAL_nonempty fun x hx ↦
            hgt_out x (Finset.mem_sdiff.mp hx).2
  have hmul_le : ((L \ A).card : ℚ) * κ ≤ ((A \ L).card : ℚ) * κ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_le) hκ_pos.le
  have hdecomp_L :
      ∑ x ∈ L, chainHitWeight C w x =
        ∑ x ∈ A ∩ L, chainHitWeight C w x + ∑ x ∈ L \ A, chainHitWeight C w x := by
    rw [Finset.inter_comm, sum_eq_sum_inter_add_sum_sdiff L A]
  have hdecomp_A :
      ∑ x ∈ A, chainHitWeight C w x =
        ∑ x ∈ A ∩ L, chainHitWeight C w x + ∑ x ∈ A \ L, chainHitWeight C w x :=
    sum_eq_sum_inter_add_sum_sdiff A L _
  have hsum_L := sum_chainHitWeight_eq_of_hit w hL hchain hhit
  have hsum_A := sum_chainHitWeight_antichain_le hA hchain hw_nonneg
  linarith

end WeightedChainCriterion

/-! ### Repaired sublayer-proportion lemma on `↥(ball p q r)` and reversed-prose counterexample -/

section SublayerProportionCriterion

/-- Total weight of chains in `C` meeting `sublayer p q i j`. -/
def sublayerChainWeight {p q r : ℕ} {ι : Type*} [Fintype ι]
    (C : ι → Finset ↥(ball p q r)) (w : ι → ℚ) (i j : ℕ) : ℚ :=
  ∑ c : ι, if ∃ x ∈ C c, x.1 ∈ sublayer p q i j then w c else 0

/-- Definitional characterization of `sublayerChainWeight`. -/
theorem sublayerChainWeight_def {p q r : ℕ} {ι : Type*} [Fintype ι]
    (C : ι → Finset ↥(ball p q r)) (w : ι → ℚ) (i j : ℕ) :
    sublayerChainWeight C w i j =
      ∑ c : ι, if ∃ x ∈ C c, x.1 ∈ sublayer p q i j then w c else 0 := by
  unfold sublayerChainWeight; rfl

private def permActOrderIso {p q : ℕ} {S : Finset (Finset (Fin p ⊕ Fin q))}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (hinv : ∀ s, permAct σ s ∈ S ↔ s ∈ S) : ↥S ≃o ↥S where
  toEquiv := (permAct σ).toEquiv.subtypeEquiv fun s ↦ (hinv s).symm
  map_rel_iff' := (permAct σ).map_rel_iff

private lemma permAct_mul {p q : ℕ} (τ σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (s : Finset (Fin p ⊕ Fin q)) :
    permAct (τ * σ) s = permAct τ (permAct σ s) := by
  ext z
  simp only [permAct_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Equiv.sumCongr σ.1 σ.2 w, ⟨w, hw, rfl⟩, ?_⟩
    rcases w with a | b <;> rfl
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    rcases w with a | b <;> rfl

private lemma chain_sublayer_unique {p q r i j : ℕ} {C : Finset ↥(ball p q r)}
    (hC : IsChain (· ≤ ·) (C : Set ↥(ball p q r)))
    {y₁ y₂ : ↥(ball p q r)} (hy₁C : y₁ ∈ C) (hy₂C : y₂ ∈ C)
    (hy₁S : y₁.1 ∈ sublayer p q i j) (hy₂S : y₂.1 ∈ sublayer p q i j) :
    y₁ = y₂ := by
  by_contra hne
  have hht : strictPointHeight y₁ = strictPointHeight y₂ := by
    rw [strictPointHeight_ball_eq, strictPointHeight_ball_eq,
      (mem_sublayer_iff.mp hy₁S).1, (mem_sublayer_iff.mp hy₁S).2,
      (mem_sublayer_iff.mp hy₂S).1, (mem_sublayer_iff.mp hy₂S).2]
  rcases hC hy₁C hy₂C hne with hle | hle
  · have hlt : y₁ < y₂ := lt_of_le_of_ne hle hne
    have hm := strictPointHeight_strict_mono hlt
    omega
  · have hlt : y₂ < y₁ := lt_of_le_of_ne hle (Ne.symm hne)
    have hm := strictPointHeight_strict_mono hlt
    omega

private lemma card_perm_eq_mul_sublayer {p q i j : ℕ} {z s : Finset (Fin p ⊕ Fin q)}
    (hz : z ∈ sublayer p q i j) (hs : s ∈ sublayer p q i j) :
    (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↦ permAct σ z = s)).card *
        (sublayer p q i j).card =
      Fintype.card (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) := by
  let G := Equiv.Perm (Fin p) × Equiv.Perm (Fin q)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset G), permAct σ z ∈ sublayer p q i j :=
    fun σ _ ↦ (permAct_mem_sublayer_iff σ).mpr hz
  have hfib_eq : ∀ t ∈ sublayer p q i j,
      (Finset.univ.filter (fun σ : G ↦ permAct σ z = t)).card =
        (Finset.univ.filter (fun σ : G ↦ permAct σ z = s)).card := fun t ht ↦ by
    obtain ⟨τ, hτ⟩ := exists_permAct_eq hs ht
    refine (Finset.card_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ hmul ↦ mul_left_cancel hmul) (fun ρ hρ ↦ ?_)).symm
    · rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, by rw [permAct_mul, hσ.2, hτ]⟩
    · rw [Finset.mem_filter] at hρ
      refine ⟨τ⁻¹ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have h1 : permAct τ (permAct (τ⁻¹ * ρ) z) = permAct τ s := by
        rw [← permAct_mul, mul_inv_cancel_left, hρ.2, hτ]
      exact (permAct τ).injective h1
  calc
    (Finset.univ.filter (fun σ : G ↦ permAct σ z = s)).card * (sublayer p q i j).card
      = (sublayer p q i j).card *
          (Finset.univ.filter (fun σ : G ↦ permAct σ z = s)).card := mul_comm _ _
    _ = ∑ _t ∈ sublayer p q i j,
          (Finset.univ.filter (fun σ : G ↦ permAct σ z = s)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ t ∈ sublayer p q i j,
          (Finset.univ.filter (fun σ : G ↦ permAct σ z = t)).card :=
        Finset.sum_congr rfl fun t ht ↦ (hfib_eq t ht).symm
    _ = (Finset.univ : Finset G).card :=
        (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = Fintype.card G := Finset.card_univ

private noncomputable def symmChains {p q r : ℕ} {ι : Type*}
    (C : ι → Finset ↥(ball p q r))
    (idx : ι × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))) : Finset ↥(ball p q r) :=
  (C idx.1).map (permActOrderIso (S := ball p q r) idx.2
    (fun _ ↦ permAct_mem_ball_iff idx.2)).toEquiv.toEmbedding

private def symmWeights {p q : ℕ} {ι : Type*} (w : ι → ℚ)
    (idx : ι × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))) : ℚ :=
  w idx.1 / (Fintype.card (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : ℚ)

private lemma symmChains_isChain {p q r : ℕ} {ι : Type*} {C : ι → Finset ↥(ball p q r)}
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)))
    (idx : ι × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))) :
    IsChain (· ≤ ·) (symmChains C idx : Set ↥(ball p q r)) := by
  rintro u hu v hv hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
  have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
  let e := permActOrderIso (S := ball p q r) idx.2 (fun _ ↦ permAct_mem_ball_iff idx.2)
  rcases hchain idx.1 ha hb hab with hle | hle
  · exact Or.inl (e.map_rel_iff.mpr hle)
  · exact Or.inr (e.map_rel_iff.mpr hle)

private lemma chainHitWeight_symmChains_eq {p q r : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Finset ↥(ball p q r)} (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)))
    (w : ι → ℚ) (x : ↥(ball p q r)) :
    chainHitWeight (symmChains C) (symmWeights (p := p) (q := q) w) x =
      sublayerChainWeight C w (removedCount p q x.1) (addedCount p q x.1) /
        ((sublayer p q (removedCount p q x.1) (addedCount p q x.1)).card : ℚ) := by
  let G := Equiv.Perm (Fin p) × Equiv.Perm (Fin q)
  let i := removedCount p q x.1
  let j := addedCount p q x.1
  have hxS : x.1 ∈ sublayer p q i j := mem_sublayer_iff.mpr ⟨rfl, rfl⟩
  have hS_pos : 0 < ((sublayer p q i j).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.1, hxS⟩)
  have hG_pos : 0 < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [chainHitWeight_eq_sum_filter, sublayerChainWeight_def, eq_div_iff hS_pos.ne']
  have hprod :
      ∑ idx ∈ Finset.univ.filter (fun idx : ι × G ↦ x ∈ symmChains C idx),
          symmWeights (p := p) (q := q) w idx =
        ∑ c : ι, ∑ σ : G,
          if x ∈ symmChains C (c, σ) then w c / (Fintype.card G : ℚ) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hex
  · obtain ⟨z, hzC, hzS⟩ := hex
    have hiff : ∀ σ : G, x ∈ symmChains C (c, σ) ↔ permAct σ z.1 = x.1 := fun σ ↦ by
      constructor
      · intro hxmem
        obtain ⟨y, hyC, hyeq⟩ := Finset.mem_map.mp hxmem
        have hyval : permAct σ y.1 = x.1 := congrArg Subtype.val hyeq
        have hyS : y.1 ∈ sublayer p q i j :=
          (permAct_mem_sublayer_iff σ).mp (hyval.symm ▸ hxS)
        have hyz : y = z := chain_sublayer_unique (hchain c) hyC hzC hyS hzS
        rwa [hyz] at hyval
      · intro hval
        exact Finset.mem_map.mpr ⟨z, hzC, Subtype.ext hval⟩
    have hsum_σ :
        (∑ σ : G, if x ∈ symmChains C (c, σ) then w c / (Fintype.card G : ℚ) else 0) =
          ((Finset.univ.filter (fun σ : G ↦ permAct σ z.1 = x.1)).card : ℚ) *
            (w c / (Fintype.card G : ℚ)) := by
      calc
        (∑ σ : G, if x ∈ symmChains C (c, σ) then w c / (Fintype.card G : ℚ) else 0)
          = ∑ σ : G, if permAct σ z.1 = x.1 then w c / (Fintype.card G : ℚ) else 0 :=
            Finset.sum_congr rfl fun σ _ ↦ if_ctx_congr (hiff σ) (fun _ ↦ rfl) (fun _ ↦ rfl)
        _ = ∑ _σ ∈ Finset.univ.filter (fun σ : G ↦ permAct σ z.1 = x.1),
              (w c / (Fintype.card G : ℚ)) := (Finset.sum_filter _ _).symm
        _ = ((Finset.univ.filter (fun σ : G ↦ permAct σ z.1 = x.1)).card : ℚ) *
              (w c / (Fintype.card G : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_σ]
    have hmul_nat := card_perm_eq_mul_sublayer hzS hxS
    have hmul_rat :
        ((Finset.univ.filter (fun σ : G ↦ permAct σ z.1 = x.1)).card : ℚ) *
          ((sublayer p q i j).card : ℚ) = (Fintype.card G : ℚ) := by
      exact_mod_cast hmul_nat
    calc
      ((Finset.univ.filter (fun σ : G ↦ permAct σ z.1 = x.1)).card : ℚ) *
          (w c / (Fintype.card G : ℚ)) * ((sublayer p q i j).card : ℚ)
        = w c * (((Finset.univ.filter (fun σ : G ↦ permAct σ z.1 = x.1)).card : ℚ) *
            ((sublayer p q i j).card : ℚ)) / (Fintype.card G : ℚ) := by ring
      _ = w c * (Fintype.card G : ℚ) / (Fintype.card G : ℚ) := by rw [hmul_rat]
      _ = w c := mul_div_cancel_right₀ (w c) hG_pos.ne'
  · suffices h0 :
        (∑ σ : G, if x ∈ symmChains C (c, σ) then w c / (Fintype.card G : ℚ) else 0) = 0 by
      rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hnot : x ∉ symmChains C (c, σ) := by
      intro hxmem
      obtain ⟨y, hyC, hyeq⟩ := Finset.mem_map.mp hxmem
      have hyval : permAct σ y.1 = x.1 := congrArg Subtype.val hyeq
      have hyS : y.1 ∈ sublayer p q i j :=
        (permAct_mem_sublayer_iff σ).mp (hyval.symm ▸ hxS)
      exact hex ⟨y, hyC, hyS⟩
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim

private lemma symmChains_hit {p q r h₀ : ℕ} {ι : Type*}
    {C : ι → Finset ↥(ball p q r)}
    (hhit : ∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
      ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h)
    (hh₀ : (heightLayer ↥(ball p q r) h₀).Nonempty)
    (idx : ι × (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))) :
    ∃ x ∈ heightLayer ↥(ball p q r) h₀, x ∈ symmChains C idx := by
  obtain ⟨c, σ⟩ := idx
  obtain ⟨y, hyC, hyL⟩ := hhit c h₀ hh₀
  let e := permActOrderIso (S := ball p q r) σ (fun _ ↦ permAct_mem_ball_iff σ)
  refine ⟨e y, ?_, Finset.mem_map.mpr ⟨y, hyC, rfl⟩⟩
  rw [mem_heightLayer_iff, e.strictPointHeight_apply]
  exact mem_heightLayer_iff.mp hyL

/-- **Repaired sublayer-proportion maximum-antichain criterion on `↥(ball p q r)`**: if `C` is a
nonnegatively weighted family of chains in `↥(ball p q r)` meeting every nonempty height layer, and
around a nonempty layer `h₀` the sublayer proportions `sublayerChainWeight C w i j / |X_{i,j}|` are
`≤ κ` within layer `h₀` and `≥ κ` outside layer `h₀` (`0 < κ`), then layer `h₀` achieves
`antichainWidth ↥(ball p q r)` and `↥(ball p q r)` is a Sperner poset. -/
theorem heightLayer_maxAntichain_of_sublayerProportions {p q r : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Finset ↥(ball p q r)} {w : ι → ℚ} {h₀ : ℕ} {κ : ℚ}
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)))
    (hw_nonneg : ∀ c, 0 ≤ w c)
    (hhit : ∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
      ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h)
    (hh₀ : (heightLayer ↥(ball p q r) h₀).Nonempty)
    (hκ_pos : 0 < κ)
    (hle_in : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j = h₀ + i →
      sublayerChainWeight C w i j / (sublayer p q i j).card ≤ κ)
    (hge_out : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j ≠ h₀ + i →
      κ ≤ sublayerChainWeight C w i j / (sublayer p q i j).card) :
    antichainWidth ↥(ball p q r) = (heightLayer ↥(ball p q r) h₀).card ∧
      IsSpernerPoset ↥(ball p q r) := by
  let L := heightLayer ↥(ball p q r) h₀
  have hw' : ∀ idx, 0 ≤ symmWeights (p := p) (q := q) w idx := fun idx ↦
    div_nonneg (hw_nonneg idx.1) (Nat.cast_nonneg _)
  have hw_eq : antichainWidth ↥(ball p q r) = L.card :=
    maxAntichain_of_weightedChains (isAntichain_heightLayer _ h₀) (symmChains_isChain hchain)
      hw' (symmChains_hit hhit hh₀) hκ_pos
      (fun x hx ↦ by
        rw [chainHitWeight_symmChains_eq hchain]
        exact hle_in _ _ (mem_ball_iff.mp x.2) ⟨x.1, mem_sublayer_iff.mpr ⟨rfl, rfl⟩⟩
          (mem_heightLayer_ball_iff.mp hx))
      (fun x hx ↦ by
        rw [chainHitWeight_symmChains_eq hchain]
        exact hge_out _ _ (mem_ball_iff.mp x.2) ⟨x.1, mem_sublayer_iff.mpr ⟨rfl, rfl⟩⟩
          (fun h ↦ hx (mem_heightLayer_ball_iff.mpr h)))
  have hle_max : L.card ≤ maxHeightLayerCard ↥(ball p q r) :=
    card_heightLayer_le_maxHeightLayerCard h₀
  have hmax_le : maxHeightLayerCard ↥(ball p q r) ≤ antichainWidth ↥(ball p q r) :=
    maxHeightLayerCard_le_antichainWidth
  refine ⟨hw_eq, isSpernerPoset_iff.mpr ?_⟩
  omega

/-- **Repaired sublayer-proportion unique-largest-antichain criterion on `↥(ball p q r)`**: under
strict inequality `κ < sublayerChainWeight C w i j / |X_{i,j}|` outside layer `h₀`, layer `h₀` has
size `maxHeightLayerCard ↥(ball p q r)` and `BallUniqueLargestAntichain p q r` holds. -/
theorem ballUniqueLargestAntichain_of_sublayerProportions {p q r : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Finset ↥(ball p q r)} {w : ι → ℚ} {h₀ : ℕ} {κ : ℚ}
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)))
    (hw_nonneg : ∀ c, 0 ≤ w c)
    (hhit : ∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
      ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h)
    (hh₀ : (heightLayer ↥(ball p q r) h₀).Nonempty)
    (hκ_pos : 0 < κ)
    (hle_in : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j = h₀ + i →
      sublayerChainWeight C w i j / (sublayer p q i j).card ≤ κ)
    (hgt_out : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j ≠ h₀ + i →
      κ < sublayerChainWeight C w i j / (sublayer p q i j).card) :
    (heightLayer ↥(ball p q r) h₀).card = maxHeightLayerCard ↥(ball p q r) ∧
      BallUniqueLargestAntichain p q r := by
  obtain ⟨hw_eq, hsp⟩ :=
    heightLayer_maxAntichain_of_sublayerProportions hchain hw_nonneg hhit hh₀ hκ_pos hle_in
      (fun i j hij hne hne_h ↦ (hgt_out i j hij hne hne_h).le)
  have hcard : (heightLayer ↥(ball p q r) h₀).card = maxHeightLayerCard ↥(ball p q r) := by
    rw [← hw_eq, isSpernerPoset_iff.mp hsp]
  refine ⟨hcard, (ballUniqueLargestAntichain_def p q r).mpr ⟨h₀, hcard, ?_⟩⟩
  intro A hA hA_card
  have hw' : ∀ idx, 0 ≤ symmWeights (p := p) (q := q) w idx := fun idx ↦
    div_nonneg (hw_nonneg idx.1) (Nat.cast_nonneg _)
  exact uniqueMaxAntichain_of_weightedChains (isAntichain_heightLayer _ h₀)
    (symmChains_isChain hchain) hw' (symmChains_hit hhit hh₀) hκ_pos
    (fun x hx ↦ by
      rw [chainHitWeight_symmChains_eq hchain]
      exact hle_in _ _ (mem_ball_iff.mp x.2) ⟨x.1, mem_sublayer_iff.mpr ⟨rfl, rfl⟩⟩
        (mem_heightLayer_ball_iff.mp hx))
    (fun x hx ↦ by
      rw [chainHitWeight_symmChains_eq hchain]
      exact hgt_out _ _ (mem_ball_iff.mp x.2) ⟨x.1, mem_sublayer_iff.mpr ⟨rfl, rfl⟩⟩
        (fun h ↦ hx (mem_heightLayer_ball_iff.mpr h)))
    hA hA_card

/-- Division-free `κ = 1` specialization of `heightLayer_maxAntichain_of_sublayerProportions`:
if `sublayerChainWeight C w i j ≤ |X_{i,j}|` inside layer `h₀` and
`|X_{i,j}| ≤ sublayerChainWeight C w i j` on every nonempty sublayer outside layer `h₀`, then
layer `h₀` achieves `antichainWidth ↥(ball p q r)` and `↥(ball p q r)` is a Sperner poset. -/
theorem heightLayer_maxAntichain_of_sublayerChainWeight {p q r : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Finset ↥(ball p q r)} {w : ι → ℚ} {h₀ : ℕ}
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)))
    (hw_nonneg : ∀ c, 0 ≤ w c)
    (hhit : ∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
      ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h)
    (hh₀ : (heightLayer ↥(ball p q r) h₀).Nonempty)
    (hle_in : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j = h₀ + i →
      sublayerChainWeight C w i j ≤ (sublayer p q i j).card)
    (hge_out : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j ≠ h₀ + i →
      ((sublayer p q i j).card : ℚ) ≤ sublayerChainWeight C w i j) :
    antichainWidth ↥(ball p q r) = (heightLayer ↥(ball p q r) h₀).card ∧
      IsSpernerPoset ↥(ball p q r) := by
  refine heightLayer_maxAntichain_of_sublayerProportions (κ := 1) hchain hw_nonneg hhit hh₀
    zero_lt_one (fun i j hij hne hh ↦ ?_) (fun i j hij hne hh ↦ ?_)
  · have hpos : (0 : ℚ) < (sublayer p q i j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (div_le_iff₀ hpos).mpr (by simpa using hle_in i j hij hne hh)
  · have hpos : (0 : ℚ) < (sublayer p q i j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (le_div_iff₀ hpos).mpr (by simpa using hge_out i j hij hne hh)

/-- Division-free `κ = 1` specialization of `ballUniqueLargestAntichain_of_sublayerProportions`:
if `sublayerChainWeight C w i j ≤ |X_{i,j}|` inside layer `h₀` and
`|X_{i,j}| < sublayerChainWeight C w i j` on every nonempty sublayer outside layer `h₀`, then
`BallUniqueLargestAntichain p q r` holds with peak layer `h₀`. -/
theorem ballUniqueLargestAntichain_of_sublayerChainWeight {p q r : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Finset ↥(ball p q r)} {w : ι → ℚ} {h₀ : ℕ}
    (hchain : ∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r)))
    (hw_nonneg : ∀ c, 0 ≤ w c)
    (hhit : ∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
      ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h)
    (hh₀ : (heightLayer ↥(ball p q r) h₀).Nonempty)
    (hle_in : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j = h₀ + i →
      sublayerChainWeight C w i j ≤ (sublayer p q i j).card)
    (hgt_out : ∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j ≠ h₀ + i →
      ((sublayer p q i j).card : ℚ) < sublayerChainWeight C w i j) :
    (heightLayer ↥(ball p q r) h₀).card = maxHeightLayerCard ↥(ball p q r) ∧
      BallUniqueLargestAntichain p q r := by
  refine ballUniqueLargestAntichain_of_sublayerProportions (κ := 1) hchain hw_nonneg hhit hh₀
    zero_lt_one (fun i j hij hne hh ↦ ?_) (fun i j hij hne hh ↦ ?_)
  · have hpos : (0 : ℚ) < (sublayer p q i j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (div_le_iff₀ hpos).mpr (by simpa using hle_in i j hij hne hh)
  · have hpos : (0 : ℚ) < (sublayer p q i j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (lt_div_iff₀ hpos).mpr (by simpa using hgt_out i j hij hne hh)

/-- **Counterexample to the literal reversed prose direction**: on `ball 0 2 1` (`2 * r ≤ p + q`),
a single weight-`1` chain visiting both nonempty height layers `h = 0` and `h = 1` achieves
proportion `1` within layer `h₀ = 0` and strictly smaller proportion `1 / 2` outside `h₀ = 0`, yet
`(heightLayer ↥(ball 0 2 1) 0).card = 1 < 2 = antichainWidth ↥(ball 0 2 1)`. -/
theorem literal_reversed_layerCriterion_false :
    ∃ (p q r h₀ : ℕ) (C : Unit → Finset ↥(ball p q r)) (w : Unit → ℚ) (κ : ℚ),
      2 * r ≤ p + q ∧
      (∀ c, IsChain (· ≤ ·) (C c : Set ↥(ball p q r))) ∧
      (∀ c, 0 ≤ w c) ∧
      (∀ c h, (heightLayer ↥(ball p q r) h).Nonempty →
        ∃ x ∈ C c, x ∈ heightLayer ↥(ball p q r) h) ∧
      (heightLayer ↥(ball p q r) h₀).Nonempty ∧
      0 < κ ∧
      (∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j = h₀ + i →
        κ ≤ sublayerChainWeight C w i j / (sublayer p q i j).card) ∧
      (∀ i j, i + j ≤ r → (sublayer p q i j).Nonempty → min r p + j ≠ h₀ + i →
        sublayerChainWeight C w i j / (sublayer p q i j).card < κ) ∧
      (heightLayer ↥(ball p q r) h₀).card <
        antichainWidth ↥(ball p q r) := by
  let s₀ : Finset (Fin 0 ⊕ Fin 2) := ∅
  let s₁ : Finset (Fin 0 ⊕ Fin 2) := {Sum.inr 0}
  let s₂ : Finset (Fin 0 ⊕ Fin 2) := {Sum.inr 1}
  have hrc : ∀ s : Finset (Fin 0 ⊕ Fin 2), removedCount 0 2 s = 0 := fun s ↦ by
    have hle := removedCount_le 0 2 s
    omega
  have hs₀_ac : addedCount 0 2 s₀ = 0 := by
    rw [addedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb; simp [s₀] at hb
  have hs₁_ac : addedCount 0 2 s₁ = 1 := by
    have heq : addedElems 0 2 s₁ = {0} := by ext b; simp [s₁]
    rw [addedCount_def, heq, Finset.card_singleton]
  have hs₂_ac : addedCount 0 2 s₂ = 1 := by
    have heq : addedElems 0 2 s₂ = {1} := by ext b; simp [s₂]
    rw [addedCount_def, heq, Finset.card_singleton]
  let x₀ : ↥(ball 0 2 1) := ⟨s₀, mem_ball_iff.mpr (by rw [hrc, hs₀_ac]; exact Nat.zero_le _)⟩
  let x₁ : ↥(ball 0 2 1) := ⟨s₁, mem_ball_iff.mpr (by rw [hrc, hs₁_ac])⟩
  let x₂ : ↥(ball 0 2 1) := ⟨s₂, mem_ball_iff.mpr (by rw [hrc, hs₂_ac])⟩
  let C : Unit → Finset ↥(ball 0 2 1) := fun _ ↦ {x₀, x₁}
  let w : Unit → ℚ := fun _ ↦ 1
  refine ⟨0, 2, 1, 0, C, w, 1, by omega, ?_, fun _ ↦ zero_le_one, ?_, ?_, zero_lt_one,
    ?_, ?_, ?_⟩
  · intro _ u hu v hv _
    simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl (Finset.empty_subset _)
    · exact Or.inr (Finset.empty_subset _)
    · exact Or.inl le_rfl
  · intro _ h ⟨y, hy⟩
    have hyb := mem_ball_iff.mp y.2
    have hy_rc := hrc y.1
    have hy_hl := mem_heightLayer_ball_iff.mp hy
    have hh_le : h ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos h with rfl | hhpos
    · exact ⟨x₀, by simp [C], mem_heightLayer_ball_iff.mpr (by simp [x₀, hrc, hs₀_ac])⟩
    · have hh1 : h = 1 := by omega
      subst hh1
      exact ⟨x₁, by simp [C], mem_heightLayer_ball_iff.mpr (by simp [x₁, hrc, hs₁_ac])⟩
  · exact ⟨x₀, mem_heightLayer_ball_iff.mpr (by simp [x₀, hrc, hs₀_ac])⟩
  · intro i j hij hne hh
    obtain ⟨hi, _⟩ := sublayer_nonempty_iff.mp hne
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    have hhit0 : ∃ x ∈ C (), x.1 ∈ sublayer 0 2 0 0 :=
      ⟨x₀, by simp [C], mem_sublayer_iff.mpr ⟨hrc s₀, hs₀_ac⟩⟩
    have hwt : sublayerChainWeight C w 0 0 = 1 := by
      rw [sublayerChainWeight_def, Fintype.sum_unique]
      exact ite_eq_left_iff.mpr fun h ↦ (h hhit0).elim
    rw [hwt, card_sublayer]
    norm_num
  · intro i j hij hne hh
    obtain ⟨hi, _⟩ := sublayer_nonempty_iff.mp hne
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    have hhit1 : ∃ x ∈ C (), x.1 ∈ sublayer 0 2 0 1 :=
      ⟨x₁, by simp [C], mem_sublayer_iff.mpr ⟨hrc s₁, hs₁_ac⟩⟩
    have hwt : sublayerChainWeight C w 0 1 = 1 := by
      rw [sublayerChainWeight_def, Fintype.sum_unique]
      exact ite_eq_left_iff.mpr fun h ↦ (h hhit1).elim
    rw [hwt, card_sublayer]
    norm_num
  · have hcard0 : (heightLayer ↥(ball 0 2 1) 0).card = 1 := by
      rw [card_heightLayer_ball_eq_sum]
      norm_num
    let A : Finset ↥(ball 0 2 1) := {x₁, x₂}
    have hx12_ne : x₁ ≠ x₂ := by
      intro heq
      have hs12 : s₁ = s₂ := congrArg Subtype.val heq
      have hmem : (Sum.inr 0 : Fin 0 ⊕ Fin 2) ∈ s₂ := hs12 ▸ Finset.mem_singleton_self _
      simp [s₂] at hmem
    have hA_anti : IsAntichain (· ≤ ·) (A : Set ↥(ball 0 2 1)) := by
      intro u hu v hv hne hle
      simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne rfl
      · have hmem : (Sum.inr 0 : Fin 0 ⊕ Fin 2) ∈ s₂ := hle (Finset.mem_singleton_self _)
        simp [s₂] at hmem
      · have hmem : (Sum.inr 1 : Fin 0 ⊕ Fin 2) ∈ s₁ := hle (Finset.mem_singleton_self _)
        simp [s₁] at hmem
      · exact hne rfl
    have hA_card : A.card = 2 := Finset.card_pair hx12_ne
    have hw_ge : 2 ≤ antichainWidth ↥(ball 0 2 1) := hA_card ▸ card_le_antichainWidth hA_anti
    omega

end SublayerProportionCriterion

/-! ### Sublayer ratio identities, monotonicity, and adjacent comparisons -/

section SublayerRatios

private lemma choose_mul_eq_pred (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : n - (m + 1) + 1 = n - m := by omega
  rw [Nat.add_sub_cancel, hsub]
  exact Nat.choose_succ_right_eq n m

/-- Cross-multiplied adjacent sublayer cardinality identity:
`|X_{i-1,j}| * ((p - i + 1) * j) = |X_{i,j-1}| * ((q - j + 1) * i)`. -/
theorem card_sublayer_adj_mul_eq (p q i j : ℕ) (hi : 1 ≤ i) (hip : i ≤ p)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    (sublayer p q (i - 1) j).card * ((p - i + 1) * j) =
      (sublayer p q i (j - 1)).card * ((q - j + 1) * i) := by
  rw [card_sublayer, card_sublayer]
  have hp := choose_mul_eq_pred p i hi hip
  have hq := choose_mul_eq_pred q j hj hjq
  calc
    p.choose (i - 1) * q.choose j * ((p - i + 1) * j)
      = (p.choose (i - 1) * (p - i + 1)) * (q.choose j * j) := by ring
    _ = (p.choose i * i) * (q.choose (j - 1) * (q - j + 1)) := by rw [← hp, hq]
    _ = p.choose i * q.choose (j - 1) * ((q - j + 1) * i) := by ring

/-- Exact rational ratio formula for adjacent sublayers on the same sphere:
`|X_{i-1,j}| / |X_{i,j-1}| = ((q - j + 1) * i) / ((p - i + 1) * j)`. -/
theorem sublayer_adj_ratio_eq (p q i j : ℕ) (hi : 1 ≤ i) (hip : i ≤ p)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    ((sublayer p q (i - 1) j).card : ℚ) / (sublayer p q i (j - 1)).card =
      (((q - j + 1) * i : ℕ) : ℚ) / ((p - i + 1) * j : ℕ) := by
  have hc_pos : 0 < (sublayer p q i (j - 1)).card := by
    rw [card_sublayer]
    exact Nat.mul_pos (Nat.choose_pos hip) (Nat.choose_pos (by omega))
  have hd_pos : 0 < (p - i + 1) * j := Nat.mul_pos (by omega) hj
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hc_pos.ne') (Nat.cast_ne_zero.mpr hd_pos.ne'),
    mul_comm (((q - j + 1) * i : ℕ) : ℚ)]
  exact_mod_cast card_sublayer_adj_mul_eq p q i j hi hip hj hjq

/-- For fixed sum `s = i + j` (radius `s - 1`), the adjacent sublayer ratio
`|X_{s-j-1, j}| / |X_{s-j, j-1}|` is strictly decreasing in `j`. -/
theorem sublayer_adj_ratio_strictAnti (p q s j₁ j₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂)
    (hj₂s : j₂ ≤ s - 1) (hip : s - j₁ ≤ p) (hjq : j₂ ≤ q) :
    ((sublayer p q (s - j₂ - 1) j₂).card : ℚ) / (sublayer p q (s - j₂) (j₂ - 1)).card <
      ((sublayer p q (s - j₁ - 1) j₁).card : ℚ) / (sublayer p q (s - j₁) (j₁ - 1)).card := by
  have hi₂ : 1 ≤ s - j₂ := by omega
  have hi₁ : 1 ≤ s - j₁ := by omega
  have hi₂p : s - j₂ ≤ p := by omega
  have hj₂ : 1 ≤ j₂ := by omega
  have hj₁q : j₁ ≤ q := by omega
  rw [sublayer_adj_ratio_eq p q (s - j₂) j₂ hi₂ hi₂p hj₂ hjq,
    sublayer_adj_ratio_eq p q (s - j₁) j₁ hi₁ hip hj₁ hj₁q]
  have hd₂ : 0 < ((p - (s - j₂) + 1) * j₂ : ℕ) := Nat.mul_pos (by omega) hj₂
  have hd₁ : 0 < ((p - (s - j₁) + 1) * j₁ : ℕ) := Nat.mul_pos (by omega) hj₁
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hd₂) (Nat.cast_pos.mpr hd₁)]
  norm_cast
  have hnum_lt : (q - j₂ + 1) * (s - j₂) < (q - j₁ + 1) * (s - j₁) :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  have hden_lt : (p - (s - j₁) + 1) * j₁ < (p - (s - j₂) + 1) * j₂ :=
    Nat.mul_lt_mul'' (by omega) hj₁₂
  exact Nat.mul_lt_mul'' hnum_lt hden_lt

/-- Antitone version of `sublayer_adj_ratio_strictAnti` for `j₁ ≤ j₂`. -/
theorem sublayer_adj_ratio_antitone (p q s j₁ j₂ : ℕ) (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ ≤ j₂)
    (hj₂s : j₂ ≤ s - 1) (hip : s - j₁ ≤ p) (hjq : j₂ ≤ q) :
    ((sublayer p q (s - j₂ - 1) j₂).card : ℚ) / (sublayer p q (s - j₂) (j₂ - 1)).card ≤
      ((sublayer p q (s - j₁ - 1) j₁).card : ℚ) / (sublayer p q (s - j₁) (j₁ - 1)).card := by
  rcases lt_or_eq_of_le hj₁₂ with hlt | rfl
  · exact (sublayer_adj_ratio_strictAnti p q s j₁ j₂ hj₁ hlt hj₂s hip hjq).le
  · exact le_rfl

/-- Adjacent sublayer weak inequality criterion: for `i ≤ p` and `1 ≤ j ≤ q`,
`|X_{i+1, j-1}| ≤ |X_{i, j}| ↔ (p + 1) * j ≤ (q + 1) * (i + 1)`. -/
theorem card_sublayer_le_adj_iff (p q i j : ℕ) (hip : i ≤ p) (hj : 1 ≤ j) (hjq : j ≤ q) :
    (sublayer p q (i + 1) (j - 1)).card ≤ (sublayer p q i j).card ↔
      (p + 1) * j ≤ (q + 1) * (i + 1) := by
  rcases eq_or_lt_of_le hip with rfl | hilt
  · rw [card_sublayer, Nat.choose_succ_self, zero_mul]
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ Nat.zero_le _⟩
  · have hmul := card_sublayer_adj_mul_eq p q (i + 1) j (by omega) (by omega) hj hjq
    have hsub : p - (i + 1) + 1 = p - i := by omega
    rw [Nat.add_sub_cancel, hsub] at hmul
    have hc_pos : 0 < (sublayer p q i j).card := by
      rw [card_sublayer]
      exact Nat.mul_pos (Nat.choose_pos hip) (Nat.choose_pos hjq)
    have hd_pos : 0 < (q - j + 1) * (i + 1) := Nat.mul_pos (by omega) (by omega)
    have hiff1 :
        (sublayer p q (i + 1) (j - 1)).card ≤ (sublayer p q i j).card ↔
          (p - i) * j ≤ (q - j + 1) * (i + 1) := by
      rw [← Nat.mul_le_mul_right_iff hd_pos, ← hmul, Nat.mul_le_mul_left_iff hc_pos]
    rw [hiff1]
    have h1 : (p - i) * j + (i + 1) * j = (p + 1) * j := by
      have hp1 : p - i + (i + 1) = p + 1 := by omega
      calc (p - i) * j + (i + 1) * j = (p - i + (i + 1)) * j := ( add_mul _ _ _ ).symm
        _ = (p + 1) * j := by rw [hp1]
    have h2 : (q - j + 1) * (i + 1) + (i + 1) * j = (q + 1) * (i + 1) := by
      have hq1 : q - j + 1 + j = q + 1 := by omega
      calc
        (q - j + 1) * (i + 1) + (i + 1) * j
          = (q - j + 1 + j) * (i + 1) := by ring
        _ = (q + 1) * (i + 1) := by rw [hq1]
    omega

/-- Adjacent sublayer strict inequality criterion: for `i ≤ p` and `1 ≤ j ≤ q`,
`|X_{i+1, j-1}| < |X_{i, j}| ↔ (p + 1) * j < (q + 1) * (i + 1)`. -/
theorem card_sublayer_lt_adj_iff (p q i j : ℕ) (hip : i ≤ p) (hj : 1 ≤ j) (hjq : j ≤ q) :
    (sublayer p q (i + 1) (j - 1)).card < (sublayer p q i j).card ↔
      (p + 1) * j < (q + 1) * (i + 1) := by
  rcases eq_or_lt_of_le hip with rfl | hilt
  · rw [card_sublayer, card_sublayer, Nat.choose_succ_self, zero_mul, Nat.choose_self, one_mul]
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ Nat.choose_pos hjq⟩
  · have hmul := card_sublayer_adj_mul_eq p q (i + 1) j (by omega) (by omega) hj hjq
    have hsub : p - (i + 1) + 1 = p - i := by omega
    rw [Nat.add_sub_cancel, hsub] at hmul
    have hc_pos : 0 < (sublayer p q i j).card := by
      rw [card_sublayer]
      exact Nat.mul_pos (Nat.choose_pos hip) (Nat.choose_pos hjq)
    have hd_pos : 0 < (q - j + 1) * (i + 1) := Nat.mul_pos (by omega) (by omega)
    have hiff1 :
        (sublayer p q (i + 1) (j - 1)).card < (sublayer p q i j).card ↔
          (p - i) * j < (q - j + 1) * (i + 1) := by
      rw [← Nat.mul_lt_mul_right hd_pos, ← hmul, Nat.mul_lt_mul_left hc_pos]
    rw [hiff1]
    have h1 : (p - i) * j + (i + 1) * j = (p + 1) * j := by
      have hp1 : p - i + (i + 1) = p + 1 := by omega
      calc (p - i) * j + (i + 1) * j = (p - i + (i + 1)) * j := (add_mul _ _ _).symm
        _ = (p + 1) * j := by rw [hp1]
    have h2 : (q - j + 1) * (i + 1) + (i + 1) * j = (q + 1) * (i + 1) := by
      have hq1 : q - j + 1 + j = q + 1 := by omega
      calc
        (q - j + 1) * (i + 1) + (i + 1) * j
          = (q - j + 1 + j) * (i + 1) := by ring
        _ = (q + 1) * (i + 1) := by rw [hq1]
    omega

/-- Linear-in-`j` weak comparison for adjacent sublayers on `sphere p q r`:
`|X_{r-j+1, j-1}| ≤ |X_{r-j, j}| ↔ (p + q + 2) * j ≤ (q + 1) * (r + 1)`. -/
theorem card_sublayer_sphere_le_adj_iff (p q r j : ℕ) (hjr : j ≤ r) (hrp : r - j ≤ p)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    (sublayer p q (r - j + 1) (j - 1)).card ≤ (sublayer p q (r - j) j).card ↔
      (p + q + 2) * j ≤ (q + 1) * (r + 1) := by
  rw [card_sublayer_le_adj_iff p q (r - j) j hrp hj hjq]
  have hsum : (q + 1) * (r - j + 1) + (q + 1) * j = (q + 1) * (r + 1) := by
    have hr1 : r - j + 1 + j = r + 1 := by omega
    calc
      (q + 1) * (r - j + 1) + (q + 1) * j = (q + 1) * (r - j + 1 + j) := (mul_add _ _ _).symm
      _ = (q + 1) * (r + 1) := by rw [hr1]
  have hlhs : (p + 1) * j + (q + 1) * j = (p + q + 2) * j := by ring
  omega

/-- Linear-in-`j` strict comparison for adjacent sublayers on `sphere p q r`:
`|X_{r-j+1, j-1}| < |X_{r-j, j}| ↔ (p + q + 2) * j < (q + 1) * (r + 1)`. -/
theorem card_sublayer_sphere_lt_adj_iff (p q r j : ℕ) (hjr : j ≤ r) (hrp : r - j ≤ p)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    (sublayer p q (r - j + 1) (j - 1)).card < (sublayer p q (r - j) j).card ↔
      (p + q + 2) * j < (q + 1) * (r + 1) := by
  rw [card_sublayer_lt_adj_iff p q (r - j) j hrp hj hjq]
  have hsum : (q + 1) * (r - j + 1) + (q + 1) * j = (q + 1) * (r + 1) := by
    have hr1 : r - j + 1 + j = r + 1 := by omega
    calc
      (q + 1) * (r - j + 1) + (q + 1) * j = (q + 1) * (r - j + 1 + j) := (mul_add _ _ _).symm
      _ = (q + 1) * (r + 1) := by rw [hr1]
  have hlhs : (p + 1) * j + (q + 1) * j = (p + q + 2) * j := by ring
  omega

end SublayerRatios

/-! ### KLYM property and exact antichain width of spheres `↥(sphere p q r)` -/

section SphereKlymAndWidth

/-- Exact formula for `Order.strictPointHeight` in `↥(sphere p q r)`:
`strictPointHeight x = min r p - removedCount p q x.1`. -/
theorem strictPointHeight_sphere_eq {p q r : ℕ} (x : ↥(sphere p q r)) :
    strictPointHeight x = min r p - removedCount p q x.1 := by
  let d : ↥(sphere p q r) → ℕ := fun y ↦ min r p - removedCount p q y.1
  have hd_mono : ∀ {u v : ↥(sphere p q r)}, u < v → d u + 1 ≤ d v := by
    intro u v huv
    have hss : u.1 ⊂ v.1 := huv
    rw [ssubset_iff_removed_added] at hss
    have hur : removedCount p q v.1 ≤ removedCount p q u.1 := by
      rw [removedCount_def, removedCount_def]
      exact Finset.card_le_card hss.1.1
    have hua : addedCount p q u.1 ≤ addedCount p q v.1 := by
      rw [addedCount_def, addedCount_def]
      exact Finset.card_le_card hss.1.2
    have hstrict : removedCount p q v.1 < removedCount p q u.1 ∨
        addedCount p q u.1 < addedCount p q v.1 := by
      rcases hss.2 with hr | ha
      · rw [removedCount_def, removedCount_def]
        exact Or.inl (Finset.card_lt_card hr)
      · rw [addedCount_def, addedCount_def]
        exact Or.inr (Finset.card_lt_card ha)
    have hum := mem_sphere_iff.mp u.2
    have hvm := mem_sphere_iff.mp v.2
    have hup := removedCount_le p q u.1
    dsimp only [d]
    omega
  apply le_antisymm
  · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    let m := strictPointHeight x
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · change m ≤ d x
      rw [hm0]; exact Nat.zero_le _
    · have hchain : ∀ k : Fin m, d (f ⟨0, hmpos⟩) + k.1 ≤ d (f k) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => simp
        | succ k ih =>
          have hk' : k < m := Nat.lt_of_succ_lt hk
          have h1 := ih hk'
          have hltk : (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
          have h2 := hd_mono (hf hltk)
          dsimp only [Fin.val_mk] at h1 ⊢
          omega
      have hlast := hchain ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩
      have htop := hd_mono (hlt ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩)
      dsimp only [Fin.val_mk] at hlast
      change m ≤ d x
      omega
  · suffices hgen : ∀ n : ℕ, ∀ y : ↥(sphere p q r), n ≤ d y → n ≤ strictPointHeight y from
      hgen _ x le_rfl
    intro n
    induction n with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      intro y hy
      have hym := mem_sphere_iff.mp y.2
      have hrm_lt : removedCount p q y.1 < min r p := by
        dsimp only [d] at hy; omega
      have had_pos : 0 < addedCount p q y.1 := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (addedCount_def p q y.1 ▸ had_pos)
      have hcomp_pos : 0 < (Finset.univ \ removedElems p q y.1).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, ← removedCount_def]
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hcomp_pos
      have ha_not : a ∉ removedElems p q y.1 := (Finset.mem_sdiff.mp ha).2
      have ha_mem : Sum.inl a ∈ y.1 := by
        by_contra hna
        exact ha_not (mem_removedElems_iff.mpr hna)
      let zS : Finset (Fin p ⊕ Fin q) := (y.1.erase (Sum.inl a)).erase (Sum.inr b)
      have hz_rem : removedElems p q zS = insert a (removedElems p q y.1) := by
        ext a'
        simp only [mem_removedElems_iff, zS, Finset.mem_erase, Finset.mem_insert, not_and]
        by_cases haa' : a' = a
        · subst haa'; simp
        · simp [haa']
      have hz_add : addedElems p q zS = (addedElems p q y.1).erase b := by
        ext b'
        simp [zS, Finset.mem_erase]
      have hz_rc : removedCount p q zS = removedCount p q y.1 + 1 := by
        rw [removedCount_def, removedCount_def, hz_rem, Finset.card_insert_of_notMem ha_not]
      have hz_ac : addedCount p q zS = addedCount p q y.1 - 1 := by
        rw [addedCount_def, addedCount_def, hz_add, Finset.card_erase_of_mem hb]
      have hz_sph : zS ∈ sphere p q r := mem_sphere_iff.mpr (by omega)
      let z : ↥(sphere p q r) := ⟨zS, hz_sph⟩
      have hzy : z < y :=
        Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset ha_mem)
      have hdz : n ≤ d z := by
        dsimp only [d, z] at hy ⊢
        omega
      have hih := ih z hdz
      have hst := strictPointHeight_strict_mono hzy
      omega

/-- Equivalent `addedCount` formula for `Order.strictPointHeight` in `↥(sphere p q r)`:
`strictPointHeight x = addedCount p q x.1 - (r - p)`. -/
theorem strictPointHeight_sphere_eq_added {p q r : ℕ} (x : ↥(sphere p q r)) :
    strictPointHeight x = addedCount p q x.1 - (r - p) := by
  rw [strictPointHeight_sphere_eq]
  have hxm := mem_sphere_iff.mp x.2
  have hxp := removedCount_le p q x.1
  omega

/-- Membership in `Order.heightLayer ↥(sphere p q r) h`: `x ∈ heightLayer ↥(sphere p q r) h` iff
`h ≤ min r p` and `x.1 ∈ sublayer p q (min r p - h) (r - min r p + h)`. -/
@[grind =] theorem mem_heightLayer_sphere_iff {p q r h : ℕ} {x : ↥(sphere p q r)} :
    x ∈ heightLayer ↥(sphere p q r) h ↔
      h ≤ min r p ∧ x.1 ∈ sublayer p q (min r p - h) (r - min r p + h) := by
  have hxm := mem_sphere_iff.mp x.2
  have hxp := removedCount_le p q x.1
  rw [mem_heightLayer_iff, strictPointHeight_sphere_eq, mem_sublayer_iff]
  omega

/-- Every height layer `heightLayer ↥(sphere p q r) h` with `h ≤ min r p` has cardinality equal to
the single sublayer `sublayer p q (min r p - h) (r - min r p + h)`. -/
theorem card_heightLayer_sphere_eq (p q r h : ℕ) (hh : h ≤ min r p) :
    (heightLayer ↥(sphere p q r) h).card =
      (sublayer p q (min r p - h) (r - min r p + h)).card := by
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ (mem_heightLayer_sphere_iff.mp hx).2)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun s hs ↦ ?_)
  have hs' := mem_sublayer_iff.mp hs
  have hsph : s ∈ sphere p q r := mem_sphere_iff.mpr (by omega)
  exact ⟨⟨s, hsph⟩, mem_heightLayer_sphere_iff.mpr ⟨hh, hs⟩, rfl⟩

/-- Binomial formula for `(heightLayer ↥(sphere p q r) h).card` when `h ≤ min r p`. -/
theorem card_heightLayer_sphere_eq_choose (p q r h : ℕ) (hh : h ≤ min r p) :
    (heightLayer ↥(sphere p q r) h).card =
      p.choose (min r p - h) * q.choose (r - min r p + h) := by
  rw [card_heightLayer_sphere_eq p q r h hh, card_sublayer]

/-- Every sphere `↥(sphere p q r)` has the KLYM property. -/
instance instIsKlymPosetSphere (p q r : ℕ) : IsKlymPoset ↥(sphere p q r) := by
  refine isKlymPoset_of_exists_chain_of_forall_exists_orderIso (fun huniv ↦ ?_)
    (fun h x hx y hy ↦ ?_)
  · obtain ⟨x₀, _⟩ := huniv
    have hx₀m := mem_sphere_iff.mp x₀.2
    have hx₀p := removedCount_le p q x₀.1
    have hx₀q := addedCount_le p q x₀.1
    have hr_le : r ≤ p + q := by omega
    let H := min r p + min r q - r
    have htop_ne : (sublayer p q (r - min r q) (min r q)).Nonempty :=
      sublayer_nonempty_iff.mpr ⟨by omega, min_le_right r q⟩
    obtain ⟨sTop, hsTop⟩ := htop_ne
    have hsTop_m := mem_sublayer_iff.mp hsTop
    have hsTop_sph : sTop ∈ sphere p q r := mem_sphere_iff.mpr (by omega)
    let yTop : ↥(sphere p q r) := ⟨sTop, hsTop_sph⟩
    have hyTop_ht : strictPointHeight yTop = H := by
      rw [strictPointHeight_sphere_eq]
      change min r p - removedCount p q sTop = H
      omega
    obtain ⟨f, hlt_top, hf_mono⟩ := exists_strictMono_lt_strictPointHeight yTop
    let g : Fin H → ↥(sphere p q r) := fun k ↦ f (Fin.cast hyTop_ht.symm k)
    have hg_mono : StrictMono g := fun a b hab ↦
      hf_mono (by simpa [Fin.ext_iff] using hab)
    have hg_lt : ∀ k : Fin H, g k < yTop := fun k ↦ hlt_top _
    have hg_low : ∀ k : Fin H, k.1 ≤ strictPointHeight (g k) := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk' : k < H := Nat.lt_of_succ_lt hk
        have hstep := strictPointHeight_strict_mono
          (hg_mono (show (⟨k, hk'⟩ : Fin H) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k))
        have hprev := ih hk'
        dsimp only [Fin.val_mk] at hprev ⊢
        omega
    have hg_up : ∀ d : ℕ, ∀ k : Fin H, k.1 + d < H →
        strictPointHeight (g k) + d + 1 ≤ H := by
      intro d
      induction d with
      | zero =>
        intro k _
        have hstep := strictPointHeight_strict_mono (hg_lt k)
        omega
      | succ d ih =>
        intro k hkd
        let k1 : Fin H := ⟨k.1 + 1, by omega⟩
        have hstep := strictPointHeight_strict_mono
          (hg_mono (show k < k1 from Nat.lt_succ_self k.1))
        have hnext := ih k1 (by dsimp [k1]; omega)
        omega
    have hg_ht : ∀ k : Fin H, strictPointHeight (g k) = k.1 := fun k ↦ by
      have h1 := hg_low k
      have h2 := hg_up (H - 1 - k.1) k (by omega)
      omega
    let C : Finset ↥(sphere p q r) := insert yTop (Finset.univ.image g)
    refine ⟨C, ?_, ?_⟩
    · intro u hu v hv hne
      simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hu hv
      rcases hu with rfl | ⟨a, rfl⟩ <;> rcases hv with rfl | ⟨b, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inr (hg_lt b).le
      · exact Or.inl (hg_lt a).le
      · rcases lt_trichotomy a b with hab | rfl | hba
        · exact Or.inl (hg_mono hab).le
        · exact (hne rfl).elim
        · exact Or.inr (hg_mono hba).le
    · intro h ⟨z, hz⟩
      have hzm := mem_sphere_iff.mp z.2
      have hzp := removedCount_le p q z.1
      have hzq := addedCount_le p q z.1
      have hz_ht : strictPointHeight z = h := mem_heightLayer_iff.mp hz
      rw [strictPointHeight_sphere_eq] at hz_ht
      have hh_le : h ≤ H := by omega
      rcases eq_or_lt_of_le hh_le with rfl | hh_lt
      · exact ⟨yTop, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
          mem_heightLayer_iff.mpr hyTop_ht⟩⟩
      · refine ⟨g ⟨h, hh_lt⟩, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨h, hh_lt⟩, Finset.mem_univ _, rfl⟩),
          mem_heightLayer_iff.mpr (hg_ht ⟨h, hh_lt⟩)⟩⟩
  · have hxS := (mem_heightLayer_sphere_iff.mp hx).2
    have hyS := (mem_heightLayer_sphere_iff.mp hy).2
    obtain ⟨σ, hσ⟩ := exists_permAct_eq hxS hyS
    exact ⟨permActOrderIso σ (fun _ ↦ permAct_mem_sphere_iff σ), Subtype.ext hσ⟩

/-- Every sphere `↥(sphere p q r)` satisfies `antichainWidth = maxHeightLayerCard`. -/
theorem antichainWidth_sphere_eq_maxHeightLayerCard (p q r : ℕ) :
    antichainWidth ↥(sphere p q r) = maxHeightLayerCard ↥(sphere p q r) :=
  antichainWidth_eq_maxHeightLayerCard_of_isKlymPoset

/-- Peak `addedCount` index `⌊(q + 1)(r + 1) / (p + q + 2)⌋` maximizing `|X_{r-j, j}|` on
`sphere p q r`. -/
def spherePeakJ (p q r : ℕ) : ℕ :=
  ((q + 1) * (r + 1)) / (p + q + 2)

/-- Peak `removedCount` index `r - spherePeakJ p q r` maximizing `|X_{i, r-i}|` on
`sphere p q r`. -/
def spherePeakI (p q r : ℕ) : ℕ :=
  r - spherePeakJ p q r

/-- Definitional characterization of `spherePeakJ`. -/
theorem spherePeakJ_def (p q r : ℕ) :
    spherePeakJ p q r = ((q + 1) * (r + 1)) / (p + q + 2) := by
  unfold spherePeakJ; rfl

/-- Definitional characterization of `spherePeakI`. -/
theorem spherePeakI_def (p q r : ℕ) :
    spherePeakI p q r = r - spherePeakJ p q r := by
  unfold spherePeakI; rfl

/-- `spherePeakJ p q r ≤ r` for all `p, q, r`. -/
theorem spherePeakJ_le_r (p q r : ℕ) : spherePeakJ p q r ≤ r := by
  rw [spherePeakJ_def]
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by nlinarith))

/-- `spherePeakI p q r + spherePeakJ p q r = r` for all `p, q, r`. -/
@[simp] theorem spherePeakI_add_spherePeakJ (p q r : ℕ) :
    spherePeakI p q r + spherePeakJ p q r = r := by
  rw [spherePeakI_def]
  exact Nat.sub_add_cancel (spherePeakJ_le_r p q r)

/-- When `r ≤ p + q`, `spherePeakJ p q r ≤ q`. -/
theorem spherePeakJ_le_q (p q r : ℕ) (hr : r ≤ p + q) : spherePeakJ p q r ≤ q := by
  rw [spherePeakJ_def]
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by nlinarith))

/-- When `r ≤ p + q`, `spherePeakI p q r ≤ p`. -/
theorem spherePeakI_le_p (p q r : ℕ) (hr : r ≤ p + q) : spherePeakI p q r ≤ p := by
  rw [spherePeakI_def]
  rcases le_or_gt r p with hrp | hpr
  · omega
  · have hle : r - p ≤ spherePeakJ p q r := by
      rw [spherePeakJ_def, Nat.le_div_iff_mul_le (by omega)]
      have hd : r = p + (r - p) := by omega
      have hdq : r - p ≤ q := by omega
      nlinarith
    omega

/-- Upward monotonicity of `|X_{r-j, j}|` for `j ≤ spherePeakJ p q r` when `r ≤ p + q`. -/
theorem card_sublayer_sphere_le_of_le_spherePeakJ (p q r j₁ j₂ : ℕ) (hr : r ≤ p + q)
    (hmin : r - p ≤ j₁) (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ spherePeakJ p q r) :
    (sublayer p q (r - j₁) j₁).card ≤ (sublayer p q (r - j₂) j₂).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hj_le_peak : j₁ + d + 1 ≤ spherePeakJ p q r := hj₂
    have hprev := ih (Nat.le_add_right _ _) (by omega)
    have hpeak_r := spherePeakJ_le_r p q r
    have hpeak_q := spherePeakJ_le_q p q r hr
    have hstep :
        (sublayer p q (r - (j₁ + d)) (j₁ + d)).card ≤
          (sublayer p q (r - (j₁ + d + 1)) (j₁ + d + 1)).card := by
      have hidx : r - (j₁ + d) = r - (j₁ + d + 1) + 1 := by omega
      rw [hidx]
      refine (card_sublayer_sphere_le_adj_iff p q r (j₁ + d + 1)
        (by omega) (by omega) (by omega) (by omega)).mpr ?_
      have hdiv : (j₁ + d + 1) * (p + q + 2) ≤ (q + 1) * (r + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mp (spherePeakJ_def p q r ▸ hj_le_peak)
      nlinarith
    exact hprev.trans hstep

private lemma card_sublayer_sphere_step_down (p q r k : ℕ) (hr : r ≤ p + q)
    (hk_gt : spherePeakJ p q r < k) (hkr : k ≤ r) (hkq : k ≤ q) :
    (sublayer p q (r - k) k).card < (sublayer p q (r - (k - 1)) (k - 1)).card := by
  have hpeak_p := spherePeakI_le_p p q r hr
  rw [spherePeakI_def] at hpeak_p
  have hgt : (q + 1) * (r + 1) < (p + q + 2) * k := by
    have hdiv : ¬ (k ≤ ((q + 1) * (r + 1)) / (p + q + 2)) := by
      rw [← spherePeakJ_def]; omega
    rw [Nat.le_div_iff_mul_le (by omega), not_le] at hdiv
    nlinarith
  have hnot_le : ¬ (sublayer p q (r - k + 1) (k - 1)).card ≤
      (sublayer p q (r - k) k).card := by
    rw [card_sublayer_sphere_le_adj_iff p q r k hkr (by omega) (by omega) hkq]
    omega
  have hidx : r - (k - 1) = r - k + 1 := by omega
  rw [hidx]
  exact Nat.lt_of_not_ge hnot_le

/-- Strict decrease of `|X_{r-j, j}|` for `spherePeakJ p q r ≤ j₁ < j₂ ≤ min r q` when
`r ≤ p + q`. -/
theorem card_sublayer_sphere_lt_of_spherePeakJ_lt (p q r j₁ j₂ : ℕ) (hr : r ≤ p + q)
    (hpeak : spherePeakJ p q r ≤ j₁) (hj₁₂ : j₁ < j₂) (hj₂ : j₂ ≤ min r q) :
    (sublayer p q (r - j₂) j₂).card < (sublayer p q (r - j₁) j₁).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj₁₂)
  induction d with
  | zero =>
    have hz : j₁.succ + 0 = j₁ + 1 := Nat.add_zero _
    rw [hz]
    have hstep := card_sublayer_sphere_step_down p q r (j₁ + 1) hr (by omega)
      (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at hstep
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hs : j₁.succ + (d + 1) = j₁.succ + d + 1 := (Nat.add_assoc _ _ _).symm
    rw [hs]
    have hstep := card_sublayer_sphere_step_down p q r (j₁.succ + d + 1) hr
      (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    exact hstep.trans hprev

/-- Every sublayer `sublayer p q i j` on `sphere p q r` (`i + j = r`, `r ≤ p + q`) has cardinality
at most `(sublayer p q (spherePeakI p q r) (spherePeakJ p q r)).card`. -/
theorem card_sublayer_le_spherePeak (p q r i j : ℕ) (hr : r ≤ p + q) (hij : i + j = r) :
    (sublayer p q i j).card ≤ (sublayer p q (spherePeakI p q r) (spherePeakJ p q r)).card := by
  by_cases hne : i ≤ p ∧ j ≤ q
  · obtain ⟨hip, hjq⟩ := hne
    have hi_eq : i = r - j := by omega
    rw [hi_eq, spherePeakI_def]
    rcases le_or_gt j (spherePeakJ p q r) with hle | hgt
    · exact card_sublayer_sphere_le_of_le_spherePeakJ p q r j (spherePeakJ p q r) hr
        (by omega) hle le_rfl
    · exact (card_sublayer_sphere_lt_of_spherePeakJ_lt p q r (spherePeakJ p q r) j hr
        le_rfl hgt (le_min (by omega) hjq)).le
  · have hemp : sublayer p q i j = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, sublayer_nonempty_iff]
      exact hne
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Exact `maxHeightLayerCard` of `↥(sphere p q r)` when `r ≤ p + q`. -/
theorem maxHeightLayerCard_sphere_eq_sublayer (p q r : ℕ) (hr : r ≤ p + q) :
    maxHeightLayerCard ↥(sphere p q r) =
      (sublayer p q (spherePeakI p q r) (spherePeakJ p q r)).card := by
  apply le_antisymm
  · obtain ⟨h, _, hcard⟩ := exists_heightLayer_card_eq_maxHeightLayerCard ↥(sphere p q r)
    rw [← hcard]
    by_cases hh : h ≤ min r p
    · rw [card_heightLayer_sphere_eq p q r h hh]
      exact card_sublayer_le_spherePeak p q r _ _ hr (by omega)
    · have hemp : heightLayer ↥(sphere p q r) h = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact hh (mem_heightLayer_sphere_iff.mp hx).1
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  · have hi_le : spherePeakI p q r ≤ min r p :=
      le_min (by rw [spherePeakI_def]; omega) (spherePeakI_le_p p q r hr)
    let h₀ := min r p - spherePeakI p q r
    have hh₀ : h₀ ≤ min r p := Nat.sub_le _ _
    have hi_eq : min r p - h₀ = spherePeakI p q r := by omega
    have hj_eq : r - min r p + h₀ = spherePeakJ p q r := by
      have hsum := spherePeakI_add_spherePeakJ p q r
      omega
    rw [← hi_eq, ← hj_eq, ← card_heightLayer_sphere_eq p q r h₀ hh₀]
    exact card_heightLayer_le_maxHeightLayerCard h₀

/-- Exact antichain width of `↥(sphere p q r)` in terms of `spherePeakI` and `spherePeakJ` when
`r ≤ p + q`. -/
theorem antichainWidth_sphere_eq_sublayer (p q r : ℕ) (hr : r ≤ p + q) :
    antichainWidth ↥(sphere p q r) =
      (sublayer p q (spherePeakI p q r) (spherePeakJ p q r)).card := by
  rw [antichainWidth_sphere_eq_maxHeightLayerCard, maxHeightLayerCard_sphere_eq_sublayer p q r hr]

/-- Closed-form binomial formula for `antichainWidth ↥(sphere p q r)` when `r ≤ p + q`. -/
theorem antichainWidth_sphere_eq_choose (p q r : ℕ) (hr : r ≤ p + q) :
    antichainWidth ↥(sphere p q r) =
      p.choose (spherePeakI p q r) * q.choose (spherePeakJ p q r) := by
  rw [antichainWidth_sphere_eq_sublayer p q r hr, card_sublayer]

/-- When `p + q < r`, `sphere p q r` is empty and `antichainWidth ↥(sphere p q r) = 0`. -/
theorem antichainWidth_sphere_eq_zero_of_lt (p q r : ℕ) (hr : p + q < r) :
    antichainWidth ↥(sphere p q r) = 0 := by
  have hemp : sphere p q r = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have hsm := mem_sphere_iff.mp hs
    have hsp := removedCount_le p q s
    have hsq := addedCount_le p q s
    omega
  have hcard : Fintype.card ↥(sphere p q r) = 0 := by
    rw [Fintype.card_coe, hemp, Finset.card_empty]
  have hle := antichainWidth_le_card (P := ↥(sphere p q r))
  rw [hcard] at hle
  exact Nat.eq_zero_of_le_zero hle

end SphereKlymAndWidth

end Papers.arxiv_2403_09943
