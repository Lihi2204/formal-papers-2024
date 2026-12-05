module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Papers.arxiv_2405_16271.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Single-Element Closed Products for Multiple Complexes

This module formalizes all single-element closed product constructions and Leibniz expansions for
multiple complexes from Levin and Zuevsky, *The hierarchies of identities and closed products for
multiple complexes* (`arXiv:2405.16271`, Section 4).

## Main declarations

* `Papers.arxiv_2405_16271.apply_multiProd_const_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_const_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_diff_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_diff_and_base_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_diff_and_base_slots`:
  single-differential, single-element closed products of first and second maximal differential
  order, including mixed `(D φ, φ)` products independent of the multiplicity of `φ`.
* `Papers.arxiv_2405_16271.apply_multiProd_iterate_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_iterate_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_iterate_slots_hasMaxDiffOrder`,
  `Papers.arxiv_2405_16271.apply_multiProd_iterate_and_base_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_iterate_and_base_slots`:
  higher-order single-differential Leibniz expansions and closedness criteria.
* `Papers.arxiv_2405_16271.apply_multiProd_block_iterate_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_max_order`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_self_pair`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_self_ideal`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_other_pair`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_other_vanishes`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_other_ideal`,
  `Papers.arxiv_2405_16271.apply_multiProd_paired_block_iterate_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_paired_block_matching_sum`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_paired_block_matching_order`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_paired_block_max_power`:
  block-partitioned powers of iterated differentials, all five distributed-ideal and maximal-order
  closedness criteria, and paired-order block closed products.
* `Papers.arxiv_2405_16271.apply_multiProd_two_slots_and_base`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_two_slots_and_base`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_opp_and_diff_slots`,
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_opp_diff_and_diff_slots`:
  two-differential, single-element closed products involving opposite-direction derivatives
  `d a.opp φ` and `d a.opp (d a φ)`.
* `Papers.arxiv_2405_16271.multiProd_eq_pow_mul_compl_comm`,
  `Papers.arxiv_2405_16271.map_pow_comm`, `Papers.arxiv_2405_16271.map_iterate_pow_comm`,
  `Papers.arxiv_2405_16271.apply_multiProd_const_slots_comm`:
  gathering distributed powers and the classical derivation power rule in a commutative `R`-algebra.

## Source correspondence

* `identZ.tex` (Section 4, lines 2713–3200):
  - Section 4.1, Case 1 (lines 2811–2826): `apply_multiProd_const_slots`,
    `apply_multiProd_eq_zero_of_const_slots`.
  - Section 4.1, Case 2 (lines 2838–2861): `apply_multiProd_eq_zero_of_diff_slots`.
  - Section 4.1, Case 3 (lines 2865–2896): `apply_multiProd_diff_and_base_slots`,
    `apply_multiProd_eq_zero_of_diff_and_base_slots`.
  - Section 4.2, Case 1 (lines 2912–2935): `apply_multiProd_iterate_slots`,
    `apply_multiProd_eq_zero_of_iterate_slots`,
    `apply_multiProd_eq_zero_of_iterate_slots_hasMaxDiffOrder`.
  - Section 4.2, Case 2 (`\eqref{pordon}`, lines 2939–2979):
    `apply_multiProd_iterate_and_base_slots`, `apply_multiProd_eq_zero_of_iterate_and_base_slots`.
  - Section 4.3, Case 1 (lines 2998–3048): `apply_multiProd_block_iterate_slots` and the five
    closedness criteria `apply_multiProd_eq_zero_of_block_max_order`,
    `apply_multiProd_eq_zero_of_block_self_pair`, `apply_multiProd_eq_zero_of_block_self_ideal`,
    `apply_multiProd_eq_zero_of_block_other_pair`,
    `apply_multiProd_eq_zero_of_block_other_vanishes` (with
    `apply_multiProd_eq_zero_of_block_other_ideal` as corollary).
  - Section 4.3, Case 2 (lines 3052–3102): `apply_multiProd_paired_block_iterate_slots`,
    `apply_multiProd_eq_zero_of_paired_block_max_power`,
    `apply_multiProd_eq_zero_of_paired_block_matching_order`,
    `apply_multiProd_eq_zero_of_paired_block_matching_sum`.
  - Section 4.4, Cases 1–2 (lines 3105–3173): `apply_multiProd_two_slots_and_base`,
    `apply_multiProd_eq_zero_of_two_slots_and_base`,
    `apply_multiProd_eq_zero_of_opp_and_diff_slots`,
    `apply_multiProd_eq_zero_of_opp_diff_and_diff_slots`.
  - Section 4.4, commutative power rule (lines 3177–3200): `multiProd_eq_pow_mul_compl_comm`,
    `map_pow_comm`, `map_iterate_pow_comm`, `apply_multiProd_const_slots_comm`.

## Formalization Notes

* In Section 4.3, Case 1, Condition 2 (lines 3036–3037), the pair vanishing condition on
  `D^{p_s + 1} φ` and `D^{p_s} φ` requires at least two slots in the `s`-th block (`2 ≤ (B s).card`)
  so that one unmodified copy of `D^{p_s} φ` remains after differentiating a slot in `B s`; a
  `ℚ`-algebra counterexample for `q_s = 1` is proved in `Papers.arxiv_2405_16271.Counterexamples`.
* In Section 4.3, Case 2, Condition 2 (lines 3099–3102), the literal order inequality
  `p_i + 1 = p(\phi)` and `2 p_i ≥ p(\phi)` does not annihilate the second Leibniz sum without a
  distributed maximal-power bound on `D^{p_s} φ`; the sharp matching-order and matching-sum
  conditions are proved in `apply_multiProd_eq_zero_of_paired_block_matching_order` and
  `apply_multiProd_eq_zero_of_paired_block_matching_sum`, with a `ℚ`-algebra counterexample in
  `Papers.arxiv_2405_16271.Counterexamples`.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators

private lemma iterate_succ_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (D : TauCeti.derivationLieAlgebra R A) (n : ℕ) (x : A) :
    ((D : Module.End R A) ^ (n + 1)) x =
      (D : Module.End R A) (((D : Module.End R A) ^ n) x) := by
  rw [pow_succ', mul_apply_eq_comp]

/-! ### Single differential, single element -/

section SingleDiffSingleElem

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Applying `D` to a multiple product with a closed completion on `S`, where every slot in `S`
holds `φ`, expands as the sum over `s ∈ S` of replacing slot `s` by `D φ`. -/
theorem apply_multiProd_const_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} {φ : A} (hS : IsClosedCompletion R D f S)
    (hf : ∀ s ∈ S, f s = φ) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ s ∈ S, multiProd R l (Function.update f s ((D : Module.End R A) φ)) := by
  rw [apply_multiProd_of_isClosedCompletion hS]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hf s hs]

/-- If a multiple product has a closed completion on `S`, every slot in `S` holds `φ`, and
`D φ = 0`, then the product is closed under `D`. -/
theorem apply_multiProd_eq_zero_of_const_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} {φ : A} (hS : IsClosedCompletion R D f S)
    (hf : ∀ s ∈ S, f s = φ) (hφ : (D : Module.End R A) φ = 0) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_const_slots hS hf, hφ]
  exact Finset.sum_eq_zero fun s _ ↦ multiProd_update_zero R f s

/-- If a multiple product has a closed completion on `S`, every slot in `S` holds `D φ`, and
`D (D φ) = 0`, then the product is closed under `D`. -/
theorem apply_multiProd_eq_zero_of_diff_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} {φ : A} (hS : IsClosedCompletion R D f S)
    (hf : ∀ s ∈ S, f s = (D : Module.End R A) φ)
    (hDD : (D : Module.End R A) ((D : Module.End R A) φ) = 0) :
    (D : Module.End R A) (multiProd R l f) = 0 :=
  apply_multiProd_eq_zero_of_const_slots hS hf hDD

/-- On disjoint slot sets `S₁` holding `D φ` and `S₂` holding `φ` with a closed completion on
`S₁ ∪ S₂`, if `D (D φ) = 0`, then `D (multiProd R l f)` reduces to the sum over `t ∈ S₂` of
replacing slot `t` by `D φ`. -/
theorem apply_multiProd_diff_and_base_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S₁ S₂ : Finset (Fin l)} {φ : A} (hdisj : Disjoint S₁ S₂)
    (hS : IsClosedCompletion R D f (S₁ ∪ S₂)) (hf₁ : ∀ s ∈ S₁, f s = (D : Module.End R A) φ)
    (hf₂ : ∀ t ∈ S₂, f t = φ) (hDD : (D : Module.End R A) ((D : Module.End R A) φ) = 0) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ t ∈ S₂, multiProd R l (Function.update f t ((D : Module.End R A) φ)) := by
  rw [apply_multiProd_of_isClosedCompletion hS, Finset.sum_union hdisj]
  have hzero₁ :
      ∑ s ∈ S₁, multiProd R l (Function.update f s ((D : Module.End R A) (f s))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hf₁ s hs, hDD, multiProd_update_zero]
  rw [hzero₁, zero_add]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hf₂ t ht]

/-- On disjoint slot sets `S₁` holding `D φ` and `S₂` holding `φ` with a closed completion on
`S₁ ∪ S₂`, if `D (D φ) = 0` and `D φ` has distributed maximal power `S₁.card + 1`, then the
product is closed under `D`, independently of `S₂.card`. -/
theorem apply_multiProd_eq_zero_of_diff_and_base_slots {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {S₁ S₂ : Finset (Fin l)} {φ : A} (hdisj : Disjoint S₁ S₂)
    (hS : IsClosedCompletion R D f (S₁ ∪ S₂)) (hf₁ : ∀ s ∈ S₁, f s = (D : Module.End R A) φ)
    (hf₂ : ∀ t ∈ S₂, f t = φ) (hDD : (D : Module.End R A) ((D : Module.End R A) φ) = 0)
    (hq : HasDistributedMaxPower R ((D : Module.End R A) φ) (S₁.card + 1)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_diff_and_base_slots hdisj hS hf₁ hf₂ hDD]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have htS₁ : t ∉ S₁ := Finset.disjoint_right.mp hdisj ht
  have hcard : (insert t S₁).card = S₁.card + 1 := Finset.card_insert_of_notMem htS₁
  refine hq.apply l (Function.update f t ((D : Module.End R A) φ)) (insert t S₁) hcard fun i hi ↦ ?_
  rcases Finset.mem_insert.mp hi with rfl | hiS₁
  · exact Function.update_self i ((D : Module.End R A) φ) f
  · have hit : i ≠ t := fun hEq ↦ htS₁ (hEq ▸ hiS₁)
    rw [Function.update_of_ne hit, hf₁ i hiS₁]

end SingleDiffSingleElem

/-! ### Higher orders of a single differential, single element -/

section HigherOrderSingleElem

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Applying `D` to a multiple product with a closed completion on `S`, where each slot `s ∈ S`
holds `((D : Module.End R A) ^ (p s)) φ`, expands as the sum over `s ∈ S` of replacing slot `s`
by `((D : Module.End R A) ^ (p s + 1)) φ`. -/
theorem apply_multiProd_iterate_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} {p : Fin l → ℕ} {φ : A}
    (hS : IsClosedCompletion R D f S)
    (hf : ∀ s ∈ S, f s = ((D : Module.End R A) ^ (p s)) φ) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ s ∈ S, multiProd R l (Function.update f s (((D : Module.End R A) ^ (p s + 1)) φ)) := by
  rw [apply_multiProd_of_isClosedCompletion hS]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hf s hs, ← iterate_succ_apply]

/-- If every slot `s ∈ S` of a closed completion holds `((D : Module.End R A) ^ (p s)) φ` and
`((D : Module.End R A) ^ (p s + 1)) φ = 0` for all `s ∈ S`, then the product is closed under
`D`. -/
theorem apply_multiProd_eq_zero_of_iterate_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)} {p : Fin l → ℕ} {φ : A}
    (hS : IsClosedCompletion R D f S) (hf : ∀ s ∈ S, f s = ((D : Module.End R A) ^ (p s)) φ)
    (hvan : ∀ s ∈ S, ((D : Module.End R A) ^ (p s + 1)) φ = 0) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_iterate_slots hS hf]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [hvan s hs, multiProd_update_zero]

/-- Specialization of higher-order iterate closedness when `φ` has maximal differential order `m`
and `m ≤ p s + 1` for every `s ∈ S`. -/
theorem apply_multiProd_eq_zero_of_iterate_slots_hasMaxDiffOrder
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    {p : Fin l → ℕ} {φ : A} {m : ℕ} (hS : IsClosedCompletion R D f S)
    (hf : ∀ s ∈ S, f s = ((D : Module.End R A) ^ (p s)) φ)
    (hm : HasMaxDiffOrder D φ m) (hp : ∀ s ∈ S, m ≤ p s + 1) :
    (D : Module.End R A) (multiProd R l f) = 0 :=
  apply_multiProd_eq_zero_of_iterate_slots hS hf fun s hs ↦
    Module.End.pow_map_zero_of_le (hp s hs) ((hasMaxDiffOrder_iff D φ m).mp hm)

/-- Leibniz expansion on disjoint slot sets `S₁` holding `((D : Module.End R A) ^ (p s)) φ` and
`S₂` holding `φ` with a closed completion on `S₁ ∪ S₂`. -/
theorem apply_multiProd_iterate_and_base_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {S₁ S₂ : Finset (Fin l)} {p : Fin l → ℕ} {φ : A} (hdisj : Disjoint S₁ S₂)
    (hS : IsClosedCompletion R D f (S₁ ∪ S₂))
    (hf₁ : ∀ s ∈ S₁, f s = ((D : Module.End R A) ^ (p s)) φ) (hf₂ : ∀ t ∈ S₂, f t = φ) :
    (D : Module.End R A) (multiProd R l f) =
      (∑ s ∈ S₁, multiProd R l (Function.update f s (((D : Module.End R A) ^ (p s + 1)) φ))) +
        ∑ t ∈ S₂, multiProd R l (Function.update f t ((D : Module.End R A) φ)) := by
  rw [apply_multiProd_of_isClosedCompletion hS, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hf₁ s hs, ← iterate_succ_apply]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hf₂ t ht]

/-- Vanishing criterion for mixed iterate and base slots: if `p s = 1` for all `s ∈ S₁`,
`HasMaxDiffOrder D φ 2`, and `HasDistributedMaxPower R ((D : Module.End R A) φ) (S₁.card + 1)`,
then both groups of summands in the Leibniz expansion vanish, independently of `S₂.card`. -/
theorem apply_multiProd_eq_zero_of_iterate_and_base_slots {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {S₁ S₂ : Finset (Fin l)} {p : Fin l → ℕ} {φ : A}
    (hdisj : Disjoint S₁ S₂) (hS : IsClosedCompletion R D f (S₁ ∪ S₂))
    (hf₁ : ∀ s ∈ S₁, f s = ((D : Module.End R A) ^ (p s)) φ) (hf₂ : ∀ t ∈ S₂, f t = φ)
    (hp : ∀ s ∈ S₁, p s = 1) (hord : HasMaxDiffOrder D φ 2)
    (hq : HasDistributedMaxPower R ((D : Module.End R A) φ) (S₁.card + 1)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_iterate_and_base_slots hdisj hS hf₁ hf₂]
  have hsum₁ :
      ∑ s ∈ S₁, multiProd R l (Function.update f s (((D : Module.End R A) ^ (p s + 1)) φ)) =
        0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hp s hs, (hasMaxDiffOrder_iff D φ 2).mp hord, multiProd_update_zero]
  have hsum₂ :
      ∑ t ∈ S₂, multiProd R l (Function.update f t ((D : Module.End R A) φ)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htS₁ : t ∉ S₁ := Finset.disjoint_right.mp hdisj ht
    have hcard : (insert t S₁).card = S₁.card + 1 := Finset.card_insert_of_notMem htS₁
    refine hq.apply l (Function.update f t ((D : Module.End R A) φ)) (insert t S₁) hcard
      fun i hi ↦ ?_
    rcases Finset.mem_insert.mp hi with rfl | hiS₁
    · exact Function.update_self i ((D : Module.End R A) φ) f
    · have hit : i ≠ t := fun hEq ↦ htS₁ (hEq ▸ hiS₁)
      rw [Function.update_of_ne hit, hf₁ i hiS₁, hp i hiS₁, pow_one]
  rw [hsum₁, hsum₂, add_zero]

end HigherOrderSingleElem

/-! ### Powers of iterated differentials of a single element -/

section BlockIterates

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Block Leibniz expansion on pairwise disjoint slot blocks `B s` (`s ∈ I`), where each slot
`t ∈ B s` holds `((D : Module.End R A) ^ (p s)) φ` and `I.biUnion B` has a closed completion. -/
theorem apply_multiProd_block_iterate_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ s ∈ I, ∑ t ∈ B s,
        multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ)) := by
  rw [apply_multiProd_of_isClosedCompletion hS, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hf s hs t ht, ← iterate_succ_apply]

/-- Block closedness under maximal differential order: if `((D : Module.End R A) ^ (p s + 1)) φ = 0`
for every `s ∈ I`, then the block-iterated product is closed under `D`. -/
theorem apply_multiProd_eq_zero_of_block_max_order {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hvan : ∀ s ∈ I, ((D : Module.End R A) ^ (p s + 1)) φ = 0) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_block_iterate_slots hdisj hS hf]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  rw [hvan s hs, multiProd_update_zero]

/-- Block closedness under intra-block pair vanishing: if every block `B s` (`s ∈ I`) has at least
two slots and the pair `(((D : Module.End R A) ^ (p s + 1)) φ, ((D : Module.End R A) ^ (p s)) φ)`
vanishes when distributed, then the product is closed under `D`. -/
theorem apply_multiProd_eq_zero_of_block_self_pair {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hcard : ∀ s ∈ I, 2 ≤ (B s).card)
    (hpair : ∀ s ∈ I,
      VanishesPair R (((D : Module.End R A) ^ (p s + 1)) φ) (((D : Module.End R A) ^ (p s)) φ)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_block_iterate_slots hdisj hS hf]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
  have herase_pos : 0 < ((B s).erase t).card := by
    rw [Finset.card_erase_of_mem ht]
    have h2 := hcard s hs
    omega
  obtain ⟨t', ht'⟩ := Finset.card_pos.mp herase_pos
  have ht'ne : t' ≠ t := Finset.ne_of_mem_erase ht'
  have ht'B : t' ∈ B s := Finset.mem_of_mem_erase ht'
  refine (hpair s hs).apply l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ)) t t'
    ht'ne.symm (Function.update_self t _ f) ?_
  rw [Function.update_of_ne ht'ne, hf s hs t' ht'B]

/-- Block closedness under intra-block distributed ideal membership: if for every nonempty block
`B s` (`s ∈ I`), the pair `{((D : Module.End R A) ^ (p s + 1)) φ, ((D : Module.End R A) ^ (p s)) φ}`
lies in the distributed ideal of order `(B s).card`, then the product is closed under `D`. -/
theorem apply_multiProd_eq_zero_of_block_self_ideal {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hideal : ∀ s ∈ I, (B s).Nonempty →
      IsDistributedIdeal R (B s).card
        {((D : Module.End R A) ^ (p s + 1)) φ, ((D : Module.End R A) ^ (p s)) φ}) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_block_iterate_slots hdisj hS hf]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
  refine (hideal s hs ⟨t, ht⟩).apply l
    (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ)) (B s) rfl fun u hu ↦ ?_
  by_cases hut : u = t
  · subst hut
    simp [Function.update_self]
  · simp [Function.update_of_ne hut, hf s hs u hu]

/-- Block closedness under cross-block pair vanishing: if for every `s ∈ I` there is another
nonempty block `B s'` (`s' ∈ I`, `s' ≠ s`) such that `(((D : Module.End R A) ^ (p s + 1)) φ,
((D : Module.End R A) ^ (p s')) φ)` vanishes when distributed, then the product is closed under
`D`. -/
theorem apply_multiProd_eq_zero_of_block_other_pair {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hpair : ∀ s ∈ I, ∃ s' ∈ I, s' ≠ s ∧ (B s').Nonempty ∧
      VanishesPair R (((D : Module.End R A) ^ (p s + 1)) φ)
        (((D : Module.End R A) ^ (p s')) φ)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_block_iterate_slots hdisj hS hf]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
  obtain ⟨s', hs', hne, ⟨t', ht'⟩, hvp⟩ := hpair s hs
  have hdisj_ss' : Disjoint (B s) (B s') := hdisj hs hs' hne.symm
  have ht'ne : t' ≠ t := fun hEq ↦ Finset.disjoint_left.mp hdisj_ss' ht (hEq ▸ ht')
  refine hvp.apply l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ)) t t' ht'ne.symm
    (Function.update_self t _ f) ?_
  rw [Function.update_of_ne ht'ne, hf s' hs' t' ht']

/-- Block closedness under cross-block distributed vanishing: if for every `s ∈ I` there is
another block `B s'` (`s' ∈ I`, `s' ≠ s`) such that 1 copy of `((D : Module.End R A) ^ (p s + 1)) φ`
together with `(B s').card` copies of `((D : Module.End R A) ^ (p s')) φ` vanish whenever
distributed across a multiple product, then the product is closed under `D`. -/
theorem apply_multiProd_eq_zero_of_block_other_vanishes {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hvan : ∀ s ∈ I, ∃ s' ∈ I, s' ≠ s ∧
      VanishesWhenDistributed R
        (fun k : Fin ((B s').card + 1) ↦
          if k.val = 0 then ((D : Module.End R A) ^ (p s + 1)) φ
          else ((D : Module.End R A) ^ (p s')) φ)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_block_iterate_slots hdisj hS hf]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
  obtain ⟨s', hs', hne, hdist⟩ := hvan s hs
  have hdisj_ss' : Disjoint (B s) (B s') := hdisj hs hs' hne.symm
  have ht_notMem : t ∉ B s' := Finset.disjoint_left.mp hdisj_ss' ht
  let eB : Fin (B s').card ≃ B s' := (B s').equivFin.symm
  let embFun : Fin ((B s').card + 1) → Fin l := fun k ↦
    if hk : k.val = 0 then t
    else (eB ⟨k.val - 1, by omega⟩).val
  have hemb_inj : Function.Injective embFun := by
    intro k₁ k₂ hEq
    dsimp only [embFun] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exact absurd (hEq ▸ (eB ⟨k₂.val - 1, by omega⟩).property) ht_notMem
    · exact absurd (hEq.symm ▸ (eB ⟨k₁.val - 1, by omega⟩).property) ht_notMem
    · have hsub : eB ⟨k₁.val - 1, by omega⟩ = eB ⟨k₂.val - 1, by omega⟩ := Subtype.ext hEq
      have hidx : k₁.val - 1 = k₂.val - 1 := congrArg Fin.val (eB.injective hsub)
      exact Fin.ext (by omega)
  refine hdist.apply l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ))
    ⟨embFun, hemb_inj⟩ fun k ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk, embFun]
  split_ifs with hk
  · exact Function.update_self t _ f
  · have hmemB : (eB ⟨k.val - 1, by omega⟩).val ∈ B s' := (eB ⟨k.val - 1, by omega⟩).property
    have hne_t : (eB ⟨k.val - 1, by omega⟩).val ≠ t := fun hEq ↦ ht_notMem (hEq ▸ hmemB)
    rw [Function.update_of_ne hne_t, hf s' hs' _ hmemB]

/-- Corollary of `apply_multiProd_eq_zero_of_block_other_vanishes` under the stronger hypothesis
that `{((D : Module.End R A) ^ (p s + 1)) φ, ((D : Module.End R A) ^ (p s')) φ}` lies in the
distributed ideal of order `(B s').card + 1`. -/
theorem apply_multiProd_eq_zero_of_block_other_ideal {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hdisj : (I : Set ι).PairwiseDisjoint B) (hS : IsClosedCompletion R D f (I.biUnion B))
    (hf : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hideal : ∀ s ∈ I, ∃ s' ∈ I, s' ≠ s ∧
      IsDistributedIdeal R ((B s').card + 1)
        {((D : Module.End R A) ^ (p s + 1)) φ, ((D : Module.End R A) ^ (p s')) φ}) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  refine apply_multiProd_eq_zero_of_block_other_vanishes hdisj hS hf fun s hs ↦ ?_
  obtain ⟨s', hs', hne, hid⟩ := hideal s hs
  refine ⟨s', hs', hne, ?_⟩
  rw [vanishesWhenDistributed_iff]
  intro l' g emb hge
  refine hid.apply l' g (Finset.univ.map emb) (by simp) fun u hu ↦ ?_
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hu
  rw [hge k]
  split_ifs <;> simp

/-- Two-sum Leibniz expansion on paired disjoint block families `B s` holding
`((D : Module.End R A) ^ (p s)) φ` and `C s` holding `((D : Module.End R A) ^ (p s - 1)) φ`
(`1 ≤ p s`). -/
theorem apply_multiProd_paired_block_iterate_slots {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {I : Finset ι} {B C : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A}
    (hp : ∀ s ∈ I, 1 ≤ p s) (hdisjB : (I : Set ι).PairwiseDisjoint B)
    (hdisjC : (I : Set ι).PairwiseDisjoint C) (hdisjBC : Disjoint (I.biUnion B) (I.biUnion C))
    (hS : IsClosedCompletion R D f (I.biUnion B ∪ I.biUnion C))
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hfC : ∀ s ∈ I, ∀ t ∈ C s, f t = ((D : Module.End R A) ^ (p s - 1)) φ) :
    (D : Module.End R A) (multiProd R l f) =
      (∑ s ∈ I, ∑ t ∈ B s,
          multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ))) +
        ∑ s ∈ I, ∑ t ∈ C s,
          multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s)) φ)) := by
  rw [apply_multiProd_of_isClosedCompletion hS, Finset.sum_union hdisjBC,
    Finset.sum_biUnion hdisjB, Finset.sum_biUnion hdisjC]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hfB s hs t ht, ← iterate_succ_apply]
  · refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hfC s hs t ht, ← iterate_succ_apply, Nat.sub_add_cancel (hp s hs)]

/-- Closedness of paired block iterates when each `((D : Module.End R A) ^ (p s + 1)) φ` vanishes
and for every `s ∈ I`, some subfamily `J ⊆ I` of blocks of matching order `p i = p s` has combined
cardinality plus one reaching a distributed maximal power of
`((D : Module.End R A) ^ (p s)) φ`. -/
theorem apply_multiProd_eq_zero_of_paired_block_matching_sum
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A} {I : Finset ι}
    {B C : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A} (hp : ∀ s ∈ I, 1 ≤ p s)
    (hdisjB : (I : Set ι).PairwiseDisjoint B) (hdisjC : (I : Set ι).PairwiseDisjoint C)
    (hdisjBC : Disjoint (I.biUnion B) (I.biUnion C))
    (hS : IsClosedCompletion R D f (I.biUnion B ∪ I.biUnion C))
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hfC : ∀ s ∈ I, ∀ t ∈ C s, f t = ((D : Module.End R A) ^ (p s - 1)) φ)
    (hvan : ∀ s ∈ I, ((D : Module.End R A) ^ (p s + 1)) φ = 0)
    (hq : ∀ s ∈ I, ∃ J ⊆ I, (∀ i ∈ J, p i = p s) ∧
      HasDistributedMaxPower R (((D : Module.End R A) ^ (p s)) φ)
        ((∑ i ∈ J, (B i).card) + 1)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_paired_block_iterate_slots hp hdisjB hdisjC hdisjBC hS hfB hfC]
  have hsumB :
      ∑ s ∈ I, ∑ t ∈ B s,
          multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) φ)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hvan s hs, multiProd_update_zero]
  have hsumC :
      ∑ s ∈ I, ∑ t ∈ C s,
          multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s)) φ)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    obtain ⟨J, hJI, hpJ, hqJ⟩ := hq s hs
    have ht_notMem : t ∉ J.biUnion B := by
      intro htJ
      have htB : t ∈ I.biUnion B := Finset.biUnion_subset_biUnion_of_subset_left B hJI htJ
      have htC : t ∈ I.biUnion C := Finset.mem_biUnion.mpr ⟨s, hs, ht⟩
      exact Finset.disjoint_left.mp hdisjBC htB htC
    have hcard : (insert t (J.biUnion B)).card = (∑ i ∈ J, (B i).card) + 1 := by
      rw [Finset.card_insert_of_notMem ht_notMem, Finset.card_biUnion (hdisjB.subset hJI)]
    refine hqJ.apply l (Function.update f t (((D : Module.End R A) ^ (p s)) φ))
      (insert t (J.biUnion B)) hcard fun u hu ↦ ?_
    rcases Finset.mem_insert.mp hu with rfl | huJ
    · exact Function.update_self u _ f
    · have hut : u ≠ t := fun hEq ↦ ht_notMem (hEq ▸ huJ)
      obtain ⟨i, hiJ, hui⟩ := Finset.mem_biUnion.mp huJ
      rw [Function.update_of_ne hut, hfB i (hJI hiJ) u hui, hpJ i hiJ]
  rw [hsumB, hsumC, add_zero]

/-- Closedness of paired block iterates when each `((D : Module.End R A) ^ (p s + 1)) φ` vanishes
and for every `s ∈ I` there is a block `B i` (`i ∈ I`) with `p i = p s` and distributed maximal
power `(B i).card + 1` for `((D : Module.End R A) ^ (p s)) φ`. -/
theorem apply_multiProd_eq_zero_of_paired_block_matching_order
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A} {I : Finset ι}
    {B C : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A} (hp : ∀ s ∈ I, 1 ≤ p s)
    (hdisjB : (I : Set ι).PairwiseDisjoint B) (hdisjC : (I : Set ι).PairwiseDisjoint C)
    (hdisjBC : Disjoint (I.biUnion B) (I.biUnion C))
    (hS : IsClosedCompletion R D f (I.biUnion B ∪ I.biUnion C))
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hfC : ∀ s ∈ I, ∀ t ∈ C s, f t = ((D : Module.End R A) ^ (p s - 1)) φ)
    (hvan : ∀ s ∈ I, ((D : Module.End R A) ^ (p s + 1)) φ = 0)
    (hq : ∀ s ∈ I, ∃ i ∈ I, p i = p s ∧
      HasDistributedMaxPower R (((D : Module.End R A) ^ (p s)) φ) ((B i).card + 1)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  refine apply_multiProd_eq_zero_of_paired_block_matching_sum hp hdisjB hdisjC hdisjBC hS hfB hfC
    hvan fun s hs ↦ ?_
  obtain ⟨i, hi, hpi, hqi⟩ := hq s hs
  refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, ?_, by simpa using hqi⟩
  intro j hj
  rw [Finset.mem_singleton.mp hj, hpi]

/-- Closedness of paired block iterates when each `((D : Module.End R A) ^ (p s + 1)) φ` vanishes
and each `((D : Module.End R A) ^ (p s)) φ` has distributed maximal power `(B s).card + 1`. -/
theorem apply_multiProd_eq_zero_of_paired_block_max_power
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A} {I : Finset ι}
    {B C : ι → Finset (Fin l)} {p : ι → ℕ} {φ : A} (hp : ∀ s ∈ I, 1 ≤ p s)
    (hdisjB : (I : Set ι).PairwiseDisjoint B) (hdisjC : (I : Set ι).PairwiseDisjoint C)
    (hdisjBC : Disjoint (I.biUnion B) (I.biUnion C))
    (hS : IsClosedCompletion R D f (I.biUnion B ∪ I.biUnion C))
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) φ)
    (hfC : ∀ s ∈ I, ∀ t ∈ C s, f t = ((D : Module.End R A) ^ (p s - 1)) φ)
    (hvan : ∀ s ∈ I, ((D : Module.End R A) ^ (p s + 1)) φ = 0)
    (hq : ∀ s ∈ I,
      HasDistributedMaxPower R (((D : Module.End R A) ^ (p s)) φ) ((B s).card + 1)) :
    (D : Module.End R A) (multiProd R l f) = 0 :=
  apply_multiProd_eq_zero_of_paired_block_matching_order hp hdisjB hdisjC hdisjBC hS hfB hfC hvan
    fun s hs ↦ ⟨s, hs, rfl, hq s hs⟩

end BlockIterates

/-! ### Two differentials, single element -/

section TwoDiffSingleElem

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Three-part Leibniz expansion on two distinguished slots `i₁, i₂` holding `ψ` and `D φ` together
with a disjoint slot set `T` holding `φ`, under a closed completion on `insert i₁ (insert i₂ T)`. -/
theorem apply_multiProd_two_slots_and_base {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)} {ψ φ : A} (hi : i₁ ≠ i₂) (hi₁ : i₁ ∉ T)
    (hi₂ : i₂ ∉ T) (hS : IsClosedCompletion R D f (insert i₁ (insert i₂ T))) (hf₁ : f i₁ = ψ)
    (hf₂ : f i₂ = (D : Module.End R A) φ) (hfT : ∀ t ∈ T, f t = φ) :
    (D : Module.End R A) (multiProd R l f) =
      multiProd R l (Function.update f i₁ ((D : Module.End R A) ψ)) +
        multiProd R l (Function.update f i₂ ((D : Module.End R A) ((D : Module.End R A) φ))) +
        ∑ t ∈ T, multiProd R l (Function.update f t ((D : Module.End R A) φ)) := by
  have hi₁_notMem : i₁ ∉ insert i₂ T := by
    simp [hi, hi₁]
  rw [apply_multiProd_of_isClosedCompletion hS, Finset.sum_insert hi₁_notMem,
    Finset.sum_insert hi₂, ← add_assoc, hf₁, hf₂]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hfT t ht]

/-- General vanishing criterion on two distinguished slots `i₁, i₂` holding `ψ` and `D φ` together
with a disjoint slot set `T` holding `φ`: if `D ψ = 0`, `D (D φ) = 0`, and `D φ` has distributed
maximal power `2`, then `D (multiProd R l f) = 0`, independently of `T.card`. -/
theorem apply_multiProd_eq_zero_of_two_slots_and_base {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)} {ψ φ : A} (hi : i₁ ≠ i₂)
    (hi₁ : i₁ ∉ T) (hi₂ : i₂ ∉ T) (hS : IsClosedCompletion R D f (insert i₁ (insert i₂ T)))
    (hf₁ : f i₁ = ψ) (hf₂ : f i₂ = (D : Module.End R A) φ) (hfT : ∀ t ∈ T, f t = φ)
    (hψ : (D : Module.End R A) ψ = 0)
    (hDD : (D : Module.End R A) ((D : Module.End R A) φ) = 0)
    (hq : HasDistributedMaxPower R ((D : Module.End R A) φ) 2) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_two_slots_and_base hi hi₁ hi₂ hS hf₁ hf₂ hfT, hψ, hDD,
    multiProd_update_zero, multiProd_update_zero, add_zero, zero_add]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hne : i₂ ≠ t := fun hEq ↦ hi₂ (hEq ▸ ht)
  have hcard : ({i₂, t} : Finset (Fin l)).card = 2 := Finset.card_pair hne
  refine hq.apply l (Function.update f t ((D : Module.End R A) φ)) {i₂, t} hcard
    fun u hu ↦ ?_
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · rw [Function.update_of_ne hne, hf₂]
  · rw [Finset.mem_singleton.mp hu', Function.update_self]

/-- Closed product for two differentials on a single element with slots holding `d a.opp φ`,
`d a φ`, and arbitrarily many copies of `φ`, under `d a (d a.opp φ) = 0`, `d a (d a φ) = 0`, and
distributed maximal power `2` for `d a φ`. -/
theorem apply_multiProd_eq_zero_of_opp_and_diff_slots
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} (a : DiffDir) {l : ℕ} {f : Fin l → A}
    {i₁ i₂ : Fin l} {T : Finset (Fin l)} {φ : A} (hi : i₁ ≠ i₂) (hi₁ : i₁ ∉ T) (hi₂ : i₂ ∉ T)
    (hS : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T)))
    (hf₁ : f i₁ = (d a.opp : Module.End R A) φ) (hf₂ : f i₂ = (d a : Module.End R A) φ)
    (hfT : ∀ t ∈ T, f t = φ)
    (hopp : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0)
    (hDD : (d a : Module.End R A) ((d a : Module.End R A) φ) = 0)
    (hq : HasDistributedMaxPower R ((d a : Module.End R A) φ) 2) :
    (d a : Module.End R A) (multiProd R l f) = 0 :=
  apply_multiProd_eq_zero_of_two_slots_and_base hi hi₁ hi₂ hS hf₁ hf₂ hfT hopp hDD hq

/-- Closed product for two differentials on a single element with slots holding `d a.opp (d a φ)`,
`d a φ`, and arbitrarily many copies of `φ`, under `d a (d a.opp (d a φ)) = 0`, `d a (d a φ) = 0`,
and distributed maximal power `2` for `d a φ`. -/
theorem apply_multiProd_eq_zero_of_opp_diff_and_diff_slots
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} (a : DiffDir) {l : ℕ} {f : Fin l → A}
    {i₁ i₂ : Fin l} {T : Finset (Fin l)} {φ : A} (hi : i₁ ≠ i₂) (hi₁ : i₁ ∉ T) (hi₂ : i₂ ∉ T)
    (hS : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T)))
    (hf₁ : f i₁ = (d a.opp : Module.End R A) ((d a : Module.End R A) φ))
    (hf₂ : f i₂ = (d a : Module.End R A) φ) (hfT : ∀ t ∈ T, f t = φ)
    (hopp : (d a : Module.End R A)
      ((d a.opp : Module.End R A) ((d a : Module.End R A) φ)) = 0)
    (hDD : (d a : Module.End R A) ((d a : Module.End R A) φ) = 0)
    (hq : HasDistributedMaxPower R ((d a : Module.End R A) φ) 2) :
    (d a : Module.End R A) (multiProd R l f) = 0 :=
  apply_multiProd_eq_zero_of_two_slots_and_base hi hi₁ hi₂ hS hf₁ hf₂ hfT hopp hDD hq

end TwoDiffSingleElem

/-! ### Classical power rule in a commutative algebra -/

section CommutativePowerRule

variable (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]

/-- In a commutative `R`-algebra `B`, a multiple product whose slots in `S` all hold `x` gathers
those distributed copies into `x ^ S.card` times the product over the complement `Sᶜ`. -/
theorem multiProd_eq_pow_mul_compl_comm {l : ℕ} {f : Fin l → B} {S : Finset (Fin l)} {x : B}
    (hf : ∀ s ∈ S, f s = x) : multiProd R l f = x ^ S.card * ∏ j ∈ Sᶜ, f j := by
  rw [multiProd_apply, Fin.prod_ofFn, ← Finset.prod_mul_prod_compl S]
  congr 1
  calc
    ∏ s ∈ S, f s = ∏ _s ∈ S, x := Finset.prod_congr rfl hf
    _ = x ^ S.card := Finset.prod_const x

variable {R}

/-- Classical derivation power rule in a commutative `R`-algebra `B`: for every `q : ℕ`,
`D (x ^ q) = q • (D x * x ^ (q - 1))`. -/
theorem map_pow_comm (D : TauCeti.derivationLieAlgebra R B) (x : B) (q : ℕ) :
    (D : Module.End R B) (x ^ q) = q • ((D : Module.End R B) x * x ^ (q - 1)) := by
  induction q with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ', TauCeti.derivationLieAlgebra.leibniz, ih, Nat.add_sub_cancel,
        Nat.add_sub_cancel, mul_smul_comm, mul_left_comm, ← pow_succ', add_comm, ← succ_nsmul]

/-- Classical power rule specialized to a directional differential `d b` applied to the `q`-th
power of an iterated directional differential `((d a : Module.End R B) ^ p) φ` in a commutative
`R`-algebra `B`. -/
theorem map_iterate_pow_comm (d : DiffDir → TauCeti.derivationLieAlgebra R B) (a b : DiffDir)
    (φ : B) (p q : ℕ) :
    (d b : Module.End R B) (((d a : Module.End R B) ^ p) φ ^ q) =
      q • ((d b : Module.End R B) (((d a : Module.End R B) ^ p) φ) *
        ((d a : Module.End R B) ^ p) φ ^ (q - 1)) :=
  map_pow_comm (d b) (((d a : Module.End R B) ^ p) φ) q

/-- In a commutative `R`-algebra `B`, applying `D` to a multiple product with a closed completion
on `S`, where every slot in `S` holds `x`, yields the gathered power-rule derivative
`S.card • (D x * x ^ (S.card - 1)) * ∏ j ∈ Sᶜ, f j`. -/
theorem apply_multiProd_const_slots_comm {D : TauCeti.derivationLieAlgebra R B} {l : ℕ}
    {f : Fin l → B} {S : Finset (Fin l)} {x : B} (hS : IsClosedCompletion R D f S)
    (hf : ∀ s ∈ S, f s = x) :
    (D : Module.End R B) (multiProd R l f) =
      S.card • ((D : Module.End R B) x * x ^ (S.card - 1)) * ∏ j ∈ Sᶜ, f j := by
  rw [apply_multiProd_const_slots hS hf]
  have hterm : ∀ s ∈ S,
      multiProd R l (Function.update f s ((D : Module.End R B) x)) =
        (D : Module.End R B) x * x ^ (S.card - 1) * ∏ j ∈ Sᶜ, f j := by
    intro s hs
    rw [multiProd_apply, Fin.prod_ofFn, ← Finset.prod_mul_prod_compl S]
    have hS_prod :
        ∏ i ∈ S, Function.update f s ((D : Module.End R B) x) i =
          (D : Module.End R B) x * x ^ (S.card - 1) := by
      rw [← Finset.mul_prod_erase S _ hs, Function.update_self]
      congr 1
      calc
        ∏ i ∈ S.erase s, Function.update f s ((D : Module.End R B) x) i =
            ∏ _i ∈ S.erase s, x := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
            hf i (Finset.mem_of_mem_erase hi)]
        _ = x ^ (S.erase s).card := Finset.prod_const x
        _ = x ^ (S.card - 1) := by rw [Finset.card_erase_of_mem hs]
    have hSc_prod :
        ∏ j ∈ Sᶜ, Function.update f s ((D : Module.End R B) x) j = ∏ j ∈ Sᶜ, f j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjs : j ≠ s := fun hEq ↦ (Finset.mem_compl.mp hj) (hEq ▸ hs)
      exact Function.update_of_ne hjs ((D : Module.End R B) x) f
    rw [hS_prod, hSc_prod]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_mul_assoc]

end CommutativePowerRule

end Papers.arxiv_2405_16271
