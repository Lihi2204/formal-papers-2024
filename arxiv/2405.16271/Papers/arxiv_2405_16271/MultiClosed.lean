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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-!
# Multi-Element Block Closed Products

This module formalizes the multi-element block closed-product criteria from Sections 5.3 and 5.4
of Levin and Zuevsky, *The hierarchies of identities and closed products for
multiple complexes* (`arXiv:2405.16271`), stated on canonical noncommutative algebra derivations
`TauCeti.derivationLieAlgebra R A`.

## Main declarations

* Orders of a single differential and powers of several elements (Section 5.3):
  `Papers.arxiv_2405_16271.apply_multiProd_singleDiff_blocks`,
  `Papers.arxiv_2405_16271.closed_singleDiff_blocks_case1`,
  `Papers.arxiv_2405_16271.closed_singleDiff_blocks_case2`,
  `Papers.arxiv_2405_16271.closed_singleDiff_blocks_case3`.
* Powers of orders of multiple differentials and multiple elements (Section 5.4):
  `Papers.arxiv_2405_16271.pow_apply_multiProd_eq_zero_of_sum_pred_lt`,
  `Papers.arxiv_2405_16271.closed_multiDiff_blocks_of_sum_bound`,
  `Papers.arxiv_2405_16271.closed_multiDiff_blocks_of_deriv_eq_zero`,
  `Papers.arxiv_2405_16271.closed_multiDiff_blocks_of_match_or_vanish`.

## Source correspondence

* `identZ.tex` (Section 5, lines 3334–3493):
  - Orders of a single differential, powers of several elements (lines 3334–3422):
    `apply_multiProd_singleDiff_blocks`, `closed_singleDiff_blocks_case1` through
    `closed_singleDiff_blocks_case3`.
  - Powers of orders of multiple differentials, multiple elements (lines 3425–3493):
    `pow_apply_multiProd_eq_zero_of_sum_pred_lt`, `closed_multiDiff_blocks_of_sum_bound`,
    `closed_multiDiff_blocks_of_deriv_eq_zero`, `closed_multiDiff_blocks_of_match_or_vanish`.

## Formalization Notes

* In Section 5.3, Case 2 (lines 3377–3379), the condition `d_a \phi_i, \phi_j \in \mathcal{I}(2)`
  leaves no remaining copy of `\phi_j` when there is only a single undifferentiated block of size
  `1` (`k' = 1`, `q_1 = 1`); `closed_singleDiff_blocks_case2` requires either a distinct nonempty
  block `s'' ≠ s'` or multiplicity `2 ≤ (C s').card`, with a `ℚ`-algebra counterexample for
  `k' = 1, q_1 = 1` in `Papers.arxiv_2405_16271.Counterexamples`.
* In Section 5.4, conditions 1 and 2 (lines 3475–3492), existential quantification over a single
  block `i` does not force `d_{a_{n+1}}^{p_{n+1}}` of a multi-block product to vanish, because the
  iterated Leibniz rule distributes derivatives across all blocks; condition 2 also requires the
  target block `j` to lie one below its distributed maximal power. The sharp universal and
  sum-bound criteria are proved here in `closed_multiDiff_blocks_of_sum_bound`,
  `closed_multiDiff_blocks_of_deriv_eq_zero`, and `closed_multiDiff_blocks_of_match_or_vanish`,
  with counterexamples to the existential formulations in
  `Papers.arxiv_2405_16271.Counterexamples`.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators

/-! ### Orders of a single differential, powers of several elements -/

section SingleDiffBlocks

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Two-sum Leibniz expansion for a product with disjoint families of differentiated blocks
`((D : Module.End R A) ^ (p s)) (φ s)` on `B s` (`s ∈ I₁`) and undifferentiated blocks `ψ s'` on
`C s'` (`s' ∈ I₂`), with a `D`-closed completion outside `I₁.biUnion B ∪ I₂.biUnion C`. -/
theorem apply_multiProd_singleDiff_blocks
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    {B : ι₁ → Finset (Fin l)} {C : ι₂ → Finset (Fin l)}
    {p : ι₁ → ℕ} {φ : ι₁ → A} {ψ : ι₂ → A}
    (hB_disj : (I₁ : Set ι₁).PairwiseDisjoint B)
    (hC_disj : (I₂ : Set ι₂).PairwiseDisjoint C)
    (hBC_disj : Disjoint (I₁.biUnion B) (I₂.biUnion C))
    (hfB : ∀ s ∈ I₁, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) (φ s))
    (hfC : ∀ s' ∈ I₂, ∀ t ∈ C s', f t = ψ s')
    (hclosed : IsClosedCompletion R D f (I₁.biUnion B ∪ I₂.biUnion C)) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ s ∈ I₁, ∑ t ∈ B s,
        multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) (φ s))) +
      ∑ s' ∈ I₂, ∑ t ∈ C s',
        multiProd R l (Function.update f t ((D : Module.End R A) (ψ s'))) := by
  rw [apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_union hBC_disj,
    Finset.sum_biUnion hB_disj, Finset.sum_biUnion hC_disj]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    have hpow :
        (D : Module.End R A) (((D : Module.End R A) ^ (p s)) (φ s)) =
          ((D : Module.End R A) ^ (p s + 1)) (φ s) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hfB s hs t ht, hpow]
  · refine Finset.sum_congr rfl fun s' hs' ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hfC s' hs' t ht]

private lemma apply_multiProd_singleDiff_blocks_of_maxOrder
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    {B : ι₁ → Finset (Fin l)} {C : ι₂ → Finset (Fin l)}
    {p : ι₁ → ℕ} {φ : ι₁ → A} {ψ : ι₂ → A}
    (hB_disj : (I₁ : Set ι₁).PairwiseDisjoint B)
    (hC_disj : (I₂ : Set ι₂).PairwiseDisjoint C)
    (hBC_disj : Disjoint (I₁.biUnion B) (I₂.biUnion C))
    (hfB : ∀ s ∈ I₁, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) (φ s))
    (hfC : ∀ s' ∈ I₂, ∀ t ∈ C s', f t = ψ s')
    (hclosed : IsClosedCompletion R D f (I₁.biUnion B ∪ I₂.biUnion C))
    (hp : ∀ s ∈ I₁, HasMaxDiffOrder D (φ s) (p s + 1)) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ s' ∈ I₂, ∑ t ∈ C s',
        multiProd R l (Function.update f t ((D : Module.End R A) (ψ s'))) := by
  rw [apply_multiProd_singleDiff_blocks hB_disj hC_disj hBC_disj hfB hfC hclosed]
  have hsum1 :
      ∑ s ∈ I₁, ∑ t ∈ B s,
        multiProd R l (Function.update f t (((D : Module.End R A) ^ (p s + 1)) (φ s))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [(hasMaxDiffOrder_iff D (φ s) (p s + 1)).mp (hp s hs), multiProd_update_zero]
  rw [hsum1, zero_add]

/-- Single-differential multi-block closed product via matching first-order blocks: every
differentiated block has maximal order `p s + 1`, and for every nonempty undifferentiated block
`s' ∈ I₂` there is a first-order block `s ∈ I₁` with `φ s = ψ s'` whose multiplicity is one below
the distributed maximal power of `D (ψ s')`. -/
theorem closed_singleDiff_blocks_case1
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    {B : ι₁ → Finset (Fin l)} {C : ι₂ → Finset (Fin l)}
    {p : ι₁ → ℕ} {φ : ι₁ → A} {ψ : ι₂ → A}
    (hB_disj : (I₁ : Set ι₁).PairwiseDisjoint B)
    (hC_disj : (I₂ : Set ι₂).PairwiseDisjoint C)
    (hBC_disj : Disjoint (I₁.biUnion B) (I₂.biUnion C))
    (hfB : ∀ s ∈ I₁, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) (φ s))
    (hfC : ∀ s' ∈ I₂, ∀ t ∈ C s', f t = ψ s')
    (hclosed : IsClosedCompletion R D f (I₁.biUnion B ∪ I₂.biUnion C))
    (hp : ∀ s ∈ I₁, HasMaxDiffOrder D (φ s) (p s + 1))
    (hmax : ∀ s' ∈ I₂, (C s').Nonempty →
      ∃ s ∈ I₁, p s = 1 ∧ φ s = ψ s' ∧
        HasDistributedMaxPower R ((D : Module.End R A) (ψ s')) ((B s).card + 1)) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_singleDiff_blocks_of_maxOrder hB_disj hC_disj hBC_disj hfB hfC hclosed hp]
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  by_cases hne : (C s').Nonempty
  · obtain ⟨s, hs, hps, hφψ, hpow⟩ := hmax s' hs' hne
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_notMem : t ∉ B s := by
      intro htB
      have ht1 : t ∈ I₁.biUnion B := Finset.mem_biUnion.mpr ⟨s, hs, htB⟩
      have ht2 : t ∈ I₂.biUnion C := Finset.mem_biUnion.mpr ⟨s', hs', ht⟩
      exact Finset.disjoint_left.mp hBC_disj ht1 ht2
    refine hpow.apply l (Function.update f t ((D : Module.End R A) (ψ s'))) (insert t (B s))
      (Finset.card_insert_of_notMem ht_notMem) fun u hu ↦ ?_
    rcases Finset.mem_insert.mp hu with rfl | huB
    · exact Function.update_self u ((D : Module.End R A) (ψ s')) f
    · have hut : u ≠ t := fun hEq ↦ ht_notMem (hEq ▸ huB)
      rw [Function.update_of_ne hut, hfB s hs u huB, hps, hφψ, pow_one]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-- Single-differential multi-block closed product via pair vanishing: every differentiated block
has maximal order `p s + 1`, and for every nonempty undifferentiated block `s' ∈ I₂`, `D (ψ s')`
forms a distributed vanishing pair either with some other nonempty block `ψ s''` (`s'' ≠ s'`) or
with `ψ s'` itself when `2 ≤ (C s').card`. -/
theorem closed_singleDiff_blocks_case2
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    {B : ι₁ → Finset (Fin l)} {C : ι₂ → Finset (Fin l)}
    {p : ι₁ → ℕ} {φ : ι₁ → A} {ψ : ι₂ → A}
    (hB_disj : (I₁ : Set ι₁).PairwiseDisjoint B)
    (hC_disj : (I₂ : Set ι₂).PairwiseDisjoint C)
    (hBC_disj : Disjoint (I₁.biUnion B) (I₂.biUnion C))
    (hfB : ∀ s ∈ I₁, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) (φ s))
    (hfC : ∀ s' ∈ I₂, ∀ t ∈ C s', f t = ψ s')
    (hclosed : IsClosedCompletion R D f (I₁.biUnion B ∪ I₂.biUnion C))
    (hp : ∀ s ∈ I₁, HasMaxDiffOrder D (φ s) (p s + 1))
    (hpair : ∀ s' ∈ I₂, (C s').Nonempty →
      (∃ s'' ∈ I₂, s'' ≠ s' ∧ (C s'').Nonempty ∧
        VanishesPair R ((D : Module.End R A) (ψ s')) (ψ s'')) ∨
      (2 ≤ (C s').card ∧ VanishesPair R ((D : Module.End R A) (ψ s')) (ψ s'))) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_singleDiff_blocks_of_maxOrder hB_disj hC_disj hBC_disj hfB hfC hclosed hp]
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  by_cases hne : (C s').Nonempty
  · rcases hpair s' hs' hne with ⟨s'', hs'', hne_s, ⟨u, hu⟩, hvan⟩ | ⟨hcard, hvan⟩
    · refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htu : t ≠ u := by
        intro hEq
        have hdisj := hC_disj hs'' hs' hne_s
        exact Finset.disjoint_left.mp hdisj hu (hEq ▸ ht)
      exact hvan.apply l (Function.update f t ((D : Module.End R A) (ψ s'))) t u htu
        (Function.update_self t ((D : Module.End R A) (ψ s')) f)
        (by rw [Function.update_of_ne htu.symm, hfC s'' hs'' u hu])
    · refine Finset.sum_eq_zero fun t ht ↦ ?_
      have herase_pos : 0 < ((C s').erase t).card := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp herase_pos
      have hut : u ≠ t := Finset.ne_of_mem_erase hu
      have huC : u ∈ C s' := Finset.mem_of_mem_erase hu
      exact hvan.apply l (Function.update f t ((D : Module.End R A) (ψ s'))) t u hut.symm
        (Function.update_self t ((D : Module.End R A) (ψ s')) f)
        (by rw [Function.update_of_ne hut, hfC s' hs' u huC])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-- Single-differential multi-block closed product via higher-order distributed vanishing: every
differentiated block has maximal order `p s + 1`, and for every nonempty undifferentiated block
`s' ∈ I₂` there is a nonempty block `s'' ∈ I₂` such that one copy of `D (ψ s')` together with
`(C s'').card - 1` copies of `ψ s''` vanishes when distributed. -/
theorem closed_singleDiff_blocks_case3
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    {B : ι₁ → Finset (Fin l)} {C : ι₂ → Finset (Fin l)}
    {p : ι₁ → ℕ} {φ : ι₁ → A} {ψ : ι₂ → A}
    (hB_disj : (I₁ : Set ι₁).PairwiseDisjoint B)
    (hC_disj : (I₂ : Set ι₂).PairwiseDisjoint C)
    (hBC_disj : Disjoint (I₁.biUnion B) (I₂.biUnion C))
    (hfB : ∀ s ∈ I₁, ∀ t ∈ B s, f t = ((D : Module.End R A) ^ (p s)) (φ s))
    (hfC : ∀ s' ∈ I₂, ∀ t ∈ C s', f t = ψ s')
    (hclosed : IsClosedCompletion R D f (I₁.biUnion B ∪ I₂.biUnion C))
    (hp : ∀ s ∈ I₁, HasMaxDiffOrder D (φ s) (p s + 1))
    (hvan : ∀ s' ∈ I₂, (C s').Nonempty →
      ∃ s'' ∈ I₂, (C s'').Nonempty ∧
        VanishesWhenDistributed R
          (fun k : Fin (C s'').card ↦
            if k.val = 0 then (D : Module.End R A) (ψ s') else ψ s'')) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  classical
  rw [apply_multiProd_singleDiff_blocks_of_maxOrder hB_disj hC_disj hBC_disj hfB hfC hclosed hp]
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  by_cases hne : (C s').Nonempty
  · obtain ⟨s'', hs'', hne'', hdist⟩ := hvan s' hs' hne
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hexists_u : ∃ u ∈ C s'', t ∉ (C s'').erase u := by
      by_cases hts : t ∈ C s''
      · exact ⟨t, hts, Finset.notMem_erase t (C s'')⟩
      · obtain ⟨u, hu⟩ := hne''
        exact ⟨u, hu, fun hmem ↦ hts (Finset.mem_of_mem_erase hmem)⟩
    obtain ⟨u, hu, ht_notMem⟩ := hexists_u
    let E : Finset (Fin l) := (C s'').erase u
    have hcard_eq : E.card + 1 = (C s'').card := by
      simpa [E] using Finset.card_erase_add_one hu
    let eE : Fin E.card ≃ E := E.equivFin.symm
    let embFun : Fin (C s'').card → Fin l := fun k ↦
      if hk : k.val = 0 then t
      else (eE ⟨k.val - 1, by omega⟩).val
    have hemb_inj : Function.Injective embFun := by
      intro k₁ k₂ hEq
      dsimp only [embFun] at hEq
      split_ifs at hEq with h1 h2 h2
      · exact Fin.ext (h1.trans h2.symm)
      · exact absurd (hEq ▸ (eE ⟨k₂.val - 1, by omega⟩).property) ht_notMem
      · exact absurd (hEq.symm ▸ (eE ⟨k₁.val - 1, by omega⟩).property) ht_notMem
      · have hsub : eE ⟨k₁.val - 1, by omega⟩ = eE ⟨k₂.val - 1, by omega⟩ :=
          Subtype.ext hEq
        have hidx : k₁.val - 1 = k₂.val - 1 := congrArg Fin.val (eE.injective hsub)
        exact Fin.ext (by omega)
    refine hdist.apply l (Function.update f t ((D : Module.End R A) (ψ s')))
      ⟨embFun, hemb_inj⟩ fun k ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk, embFun]
    split_ifs with hk
    · exact Function.update_self t ((D : Module.End R A) (ψ s')) f
    · have hmemE : (eE ⟨k.val - 1, by omega⟩).val ∈ E := (eE ⟨k.val - 1, by omega⟩).property
      have hne_t : (eE ⟨k.val - 1, by omega⟩).val ≠ t := fun hEq ↦ ht_notMem (hEq ▸ hmemE)
      have hmemC : (eE ⟨k.val - 1, by omega⟩).val ∈ C s'' := Finset.mem_of_mem_erase hmemE
      rw [Function.update_of_ne hne_t, hfC s'' hs'' _ hmemC]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

end SingleDiffBlocks

/-! ### Powers of orders of multiple differentials, multiple elements -/

section MultiDiffBlocks

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Sharp `l`-ary iterated Leibniz vanishing theorem: if completions matching `f` outside `S` are
`D`-closed, each slot `t ∈ S` satisfies `HasMaxDiffOrder D (f t) (m t)`, and
`∑ t ∈ S, (m t - 1) < r`, then `((D : Module.End R A) ^ r) (multiProd R l f) = 0`. -/
theorem pow_apply_multiProd_eq_zero_of_sum_pred_lt
    {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {S : Finset (Fin l)} :
    ∀ {r : ℕ} {f : Fin l → A} {m : Fin l → ℕ},
      (∀ g : Fin l → A, (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R D g S) →
      (∀ t ∈ S, HasMaxDiffOrder D (f t) (m t)) →
      ∑ t ∈ S, (m t - 1) < r →
      ((D : Module.End R A) ^ r) (multiProd R l f) = 0 := by
  intro r
  induction r with
  | zero =>
    intro f m _ _ hr
    exact absurd hr (Nat.not_lt_zero _)
  | succ r ih =>
    intro f m hclosed hm hr
    by_cases hzero : ∃ t ∈ S, m t = 0
    · obtain ⟨t, ht, hmt⟩ := hzero
      have hft : f t = 0 := by
        simpa [hmt] using (hasMaxDiffOrder_iff D (f t) (m t)).mp (hm t ht)
      rw [multiProd_eq_zero_of_exists_zero R ⟨t, hft⟩, map_zero]
    · push Not at hzero
      have hcl_f : IsClosedCompletion R D f S := hclosed f fun _ _ ↦ rfl
      rw [pow_succ, mul_apply_eq_comp, apply_multiProd_of_isClosedCompletion hcl_f, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (hzero i hi)
      by_cases hmi1 : m i = 1
      · have hDfi : (D : Module.End R A) (f i) = 0 := by
          simpa [hmi1] using (hasMaxDiffOrder_iff D (f i) (m i)).mp (hm i hi)
        rw [hDfi, multiProd_update_zero, map_zero]
      · have hmi2 : 2 ≤ m i := by omega
        let f' : Fin l → A := Function.update f i ((D : Module.End R A) (f i))
        let m' : Fin l → ℕ := Function.update m i (m i - 1)
        refine ih (f := f') (m := m') ?_ ?_ ?_
        · intro g hg
          refine hclosed g fun j hj ↦ ?_
          have hji : j ≠ i := fun hEq ↦ (Finset.mem_compl.mp hj) (hEq ▸ hi)
          rw [hg j hj]
          simp [f', hji]
        · intro t ht
          rw [hasMaxDiffOrder_iff]
          by_cases hti : t = i
          · subst hti
            simp only [f', m', Function.update_self]
            have hpow :
                ((D : Module.End R A) ^ (m t - 1)) ((D : Module.End R A) (f t)) =
                  ((D : Module.End R A) ^ (m t)) (f t) := by
              have hsucc : m t - 1 + 1 = m t := Nat.sub_add_cancel hmi_pos
              rw [← mul_apply_eq_comp, ← pow_succ, hsucc]
            rw [hpow]
            exact (hasMaxDiffOrder_iff D (f t) (m t)).mp (hm t ht)
          · simp only [f', m', Function.update_of_ne hti]
            exact (hasMaxDiffOrder_iff D (f t) (m t)).mp (hm t ht)
        · have hsum_m :
              ∑ t ∈ S, (m t - 1) = (∑ t ∈ S.erase i, (m t - 1)) + (m i - 1) := by
            rw [← Finset.add_sum_erase S (fun t ↦ m t - 1) hi, add_comm]
          have hsum_m' :
              ∑ t ∈ S, (m' t - 1) = (∑ t ∈ S.erase i, (m t - 1)) + (m i - 1 - 1) := by
            rw [← Finset.add_sum_erase S (fun t ↦ m' t - 1) hi, add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun t ht ↦ ?_
              simp [m', Finset.ne_of_mem_erase ht]
            · simp [m']
          omega

/-- Multi-differential multi-block closed product via the sharp order-sum bound: if disjoint blocks
`B s` (`s ∈ I`) hold `evalDiffWord d (J s) (φ s)` with `d a`-differential order at most `m s`,
completions matching `f` outside `I.biUnion B` are `d a`-closed, and
`∑ s ∈ I, (B s).card * (m s - 1) < r`, then
`((d a : Module.End R A) ^ r) (multiProd R l f) = 0`. -/
theorem closed_multiDiff_blocks_of_sum_bound
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir} {r : ℕ}
    {l : ℕ} {f : Fin l → A} {ι : Type*} {I : Finset ι}
    {B : ι → Finset (Fin l)} {J : ι → DiffWord} {φ : ι → A} {m : ι → ℕ}
    (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = evalDiffWord d (J s) (φ s))
    (hm : ∀ s ∈ I, HasMaxDiffOrder (d a) (evalDiffWord d (J s) (φ s)) (m s))
    (hclosed : ∀ g : Fin l → A,
      (∀ j ∈ (I.biUnion B)ᶜ, g j = f j) → IsClosedCompletion R (d a) g (I.biUnion B))
    (hr : ∑ s ∈ I, (B s).card * (m s - 1) < r) :
    ((d a : Module.End R A) ^ r) (multiProd R l f) = 0 := by
  classical
  let mSlot : Fin l → ℕ := fun t ↦
    if h : ∃ s ∈ I, t ∈ B s then m h.choose else 1
  have hmSlot_eq : ∀ s ∈ I, ∀ t ∈ B s, mSlot t = m s := by
    intro s hs t ht
    have hex : ∃ s' ∈ I, t ∈ B s' := ⟨s, hs, ht⟩
    simp only [mSlot, hex, ↓reduceDIte]
    have hch_mem : hex.choose ∈ I := hex.choose_spec.1
    have hch_t : t ∈ B hex.choose := hex.choose_spec.2
    have hEq : hex.choose = s := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj hch_mem hs hne) hch_t ht
    rw [hEq]
  refine pow_apply_multiProd_eq_zero_of_sum_pred_lt (m := mSlot) hclosed ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.mp ht
    rw [hmSlot_eq s hs t hts, hfB s hs t hts]
    exact hm s hs
  · rw [Finset.sum_biUnion hB_disj]
    have hsum :
        ∑ s ∈ I, ∑ t ∈ B s, (mSlot t - 1) = ∑ s ∈ I, (B s).card * (m s - 1) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      calc
        ∑ t ∈ B s, (mSlot t - 1) = ∑ _t ∈ B s, (m s - 1) :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hmSlot_eq s hs t ht]
        _ = (B s).card * (m s - 1) := by simp
    rwa [hsum]

/-- Multi-differential multi-block closed product when `d a` annihilates every nonempty block
factor: requires only a single `d a`-closed completion on `I.biUnion B` and holds for all
`r ≥ 1`. -/
theorem closed_multiDiff_blocks_of_deriv_eq_zero
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir} {r : ℕ} (hr : 1 ≤ r)
    {l : ℕ} {f : Fin l → A} {ι : Type*} {I : Finset ι}
    {B : ι → Finset (Fin l)} {J : ι → DiffWord} {φ : ι → A}
    (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = evalDiffWord d (J s) (φ s))
    (hclosed : IsClosedCompletion R (d a) f (I.biUnion B))
    (hd : ∀ s ∈ I, (B s).Nonempty →
      (d a : Module.End R A) (evalDiffWord d (J s) (φ s)) = 0) :
    ((d a : Module.End R A) ^ r) (multiProd R l f) = 0 := by
  have hd1 : ((d a : Module.End R A) ^ 1) (multiProd R l f) = 0 := by
    rw [pow_one, apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_biUnion hB_disj]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    rw [hfB s hs t ht, hd s hs ⟨t, ht⟩, multiProd_update_zero]
  exact Module.End.pow_map_zero_of_le hr hd1

/-- Multi-differential multi-block closed product combining order vanishing and block-matching
maximal powers: if for every nonempty block `s ∈ I`, either `d a` annihilates its factor or
`evalDiffWord d ((a, 1) :: J s) (φ s)` coincides with the factor of a distinct block `j ∈ I` whose
multiplicity is one below its distributed maximal power, then
`((d a : Module.End R A) ^ r) (multiProd R l f) = 0` for all `r ≥ 1`. -/
theorem closed_multiDiff_blocks_of_match_or_vanish
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir} {r : ℕ} (hr : 1 ≤ r)
    {l : ℕ} {f : Fin l → A} {ι : Type*} {I : Finset ι}
    {B : ι → Finset (Fin l)} {J : ι → DiffWord} {φ : ι → A}
    (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (hfB : ∀ s ∈ I, ∀ t ∈ B s, f t = evalDiffWord d (J s) (φ s))
    (hclosed : IsClosedCompletion R (d a) f (I.biUnion B))
    (hstep : ∀ s ∈ I, (B s).Nonempty →
      (d a : Module.End R A) (evalDiffWord d (J s) (φ s)) = 0 ∨
      ∃ j ∈ I, j ≠ s ∧
        evalDiffWord d ((a, 1) :: J s) (φ s) = evalDiffWord d (J j) (φ j) ∧
        HasDistributedMaxPower R (evalDiffWord d (J j) (φ j)) ((B j).card + 1)) :
    ((d a : Module.End R A) ^ r) (multiProd R l f) = 0 := by
  have hd1 : ((d a : Module.End R A) ^ 1) (multiProd R l f) = 0 := by
    rw [pow_one, apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_biUnion hB_disj]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases hne : (B s).Nonempty
    · rcases hstep s hs hne with hzero | ⟨j, hj, hjs, hmatch, hpow⟩
      · refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [hfB s hs t ht, hzero, multiProd_update_zero]
      · refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hstep_eq : (d a : Module.End R A) (f t) = evalDiffWord d (J j) (φ j) := by
          rw [hfB s hs t ht, ← hmatch]
          simp [evalDiffWord_cons]
        have ht_notMem : t ∉ B j :=
          fun htj ↦ Finset.disjoint_left.mp (hB_disj hj hs hjs) htj ht
        refine hpow.apply l (Function.update f t ((d a : Module.End R A) (f t))) (insert t (B j))
          (Finset.card_insert_of_notMem ht_notMem) fun u hu ↦ ?_
        rcases Finset.mem_insert.mp hu with rfl | huj
        · rw [Function.update_self, hstep_eq]
        · have hut : u ≠ t := fun hEq ↦ ht_notMem (hEq ▸ huj)
          rw [Function.update_of_ne hut, hfB j hj u huj]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  exact Module.End.pow_map_zero_of_le hr hd1

end MultiDiffBlocks

end Papers.arxiv_2405_16271
