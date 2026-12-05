module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2401_09585.RandomGraph
import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conductance Expansion and Diameter Bounds for the Random 6-Regular Graph (Section 3.1)

This module proves Lemma 3.4 (`lem:expansion`) and Corollary 3.5 (`cor: diam`) of Yu Chen and
Zihan Tan, *Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`) unconditionally
under standard Lean axioms.

## Main results

* `Papers.arxiv_2401_09585.card_perm_exit_eq`: exact hypergeometric count for a single random
  permutation exiting a subset `S ⊆ Fin n`.
* `Papers.arxiv_2401_09585.prob_permConductance_lt_le` and
  `Papers.arxiv_2401_09585.tendsto_prob_poor_expansion` (Lemma 3.4, `lem:expansion`): the
  probability that three uniform random permutations have conductance `< 1 / 12` is at most
  `6 / n` for all `n ≥ 700`, tending to `0` as `n → ∞`.
* `Papers.arxiv_2401_09585.connected_of_permConductance_ge`: `Φ(G') ≥ 1 / 12` implies `G'` is
  connected.
* `Papers.arxiv_2401_09585.diam_permSimpleGraph_le_of_conductance` and
  `Papers.arxiv_2401_09585.diam_highGirthGraph_le_of_conductance` (Corollary 3.5, `cor: diam`):
  `Φ(G') ≥ 1 / 12` implies `diam(G') ≤ 26 · log₂ n + 26` and `diam(G) ≤ 52 · log₂ n + 52`.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph Equiv
open scoped Nat

/-! ### Lemma 3.4 (`lem:expansion`): unconditional proof that `Φ(G') ≥ 1/12` w.h.p. -/

section Lemma34Expansion

/-- Exact hypergeometric count for a single random permutation: for any `S ⊆ Fin n` of size `s`,
the number of `π : Perm (Fin n)` with `#{v ∈ S | π v ∉ S} = r` equals
`C(s, r) * C(n - s, r) * s! * (n - s)!`. -/
theorem card_perm_exit_eq {n : ℕ} (S : Finset (Fin n)) (r : ℕ) :
    #{π : Equiv.Perm (Fin n) | #{v ∈ S | π v ∉ S} = r} =
      S.card.choose r * (n - S.card).choose r * S.card ! * (n - S.card)! := by
  classical
  let Ts : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun T ↦
      T.card = S.card ∧ (T \ S).card = r
  have hfib : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ #{v ∈ S | π v ∉ S} = r) =
      Ts.biUnion fun T ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.image π = T := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, Ts]
    have himg : S.image π \ S = (S.filter fun v ↦ π v ∉ S).image π := by
      ext w
      simp only [mem_sdiff, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨v, hv, hvw⟩, hw⟩; exact ⟨v, ⟨hv, hvw ▸ hw⟩, hvw⟩
      · rintro ⟨v, ⟨hv, hw⟩, hvw⟩; exact ⟨⟨v, hv, hvw⟩, hvw ▸ hw⟩
    constructor
    · intro hr
      refine ⟨S.image π, ⟨Finset.card_image_of_injective S π.injective, ?_⟩, rfl⟩
      rw [himg, Finset.card_image_of_injective _ π.injective, hr]
    · rintro ⟨T, ⟨_, hTr⟩, hEq⟩
      rw [← hEq, himg, Finset.card_image_of_injective _ π.injective] at hTr
      exact hTr
  have hdisj : (Ts : Set (Finset (Fin n))).PairwiseDisjoint
      (fun T ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.image π = T) := by
    intro T₁ _ T₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hper_T : ∀ T ∈ Ts,
      #{π : Equiv.Perm (Fin n) | S.image π = T} = S.card ! * (n - S.card)! := by
    intro T hT
    have hTc : T.card = S.card := (mem_filter.mp hT).2.1
    have hcomp_c : (Sᶜ : Finset (Fin n)).card = n - S.card := by
      rw [card_compl, Fintype.card_fin]
    have hTcomp_c : (Tᶜ : Finset (Fin n)).card = n - S.card := by
      rw [card_compl, Fintype.card_fin, hTc]
    let Sc : Finset (Fin n) := Sᶜ
    let Tc : Finset (Fin n) := Tᶜ
    have hbij : #{π : Equiv.Perm (Fin n) | S.image π = T} =
        Fintype.card ((S ≃ T) × (Sc ≃ Tc)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun π hπ ↦
        (Equiv.ofBijective (fun x : S ↦ ⟨π x.1, by
            have h := (mem_filter.mp hπ).2; rw [← h]; exact mem_image_of_mem _ x.2⟩)
          ⟨fun a b hab ↦ Subtype.ext (π.injective (congrArg Subtype.val hab)),
           fun y ↦ by
            have h := (mem_filter.mp hπ).2
            have hy' : y.1 ∈ S.image π := by rw [h]; exact y.2
            obtain ⟨x, hx, hxy⟩ := mem_image.mp hy'
            exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩,
         Equiv.ofBijective (fun x : Sc ↦ ⟨π x.1, by
            have h := (mem_filter.mp hπ).2
            change π x.1 ∈ Tᶜ
            rw [mem_compl]
            intro hmem
            have hmem' : π x.1 ∈ S.image π := by rw [h]; exact hmem
            obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem'
            exact (mem_compl.mp x.2) (π.injective hyx ▸ hy)⟩)
          ⟨fun a b hab ↦ Subtype.ext (π.injective (congrArg Subtype.val hab)),
           fun y ↦ by
            have h := (mem_filter.mp hπ).2
            refine ⟨⟨π.symm y.1, ?_⟩, Subtype.ext (π.apply_symm_apply y.1)⟩
            change π.symm y.1 ∈ Sᶜ
            rw [mem_compl]
            intro hmem
            have : y.1 ∈ T := by
              rw [← h]; exact mem_image.mpr ⟨π.symm y.1, hmem, π.apply_symm_apply y.1⟩
            exact (mem_compl.mp y.2) this⟩)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro π₁ _ π₂ _ hEq
        refine Equiv.ext fun x ↦ ?_
        by_cases hx : x ∈ S
        · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst hEq) ⟨x, hx⟩)
        · exact congrArg Subtype.val
            (Equiv.congr_fun (congrArg Prod.snd hEq) ⟨x, mem_compl.mpr hx⟩)
      · rintro ⟨e1, e2⟩ _
        let π : Equiv.Perm (Fin n) :=
          { toFun := fun x ↦ if h : x ∈ S then (e1 ⟨x, h⟩).1 else (e2 ⟨x, mem_compl.mpr h⟩).1
            invFun := fun y ↦
              if h : y ∈ T then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, mem_compl.mpr h⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x ∈ S
              · simp [hx, (e1 ⟨x, hx⟩).2]
              · have hnotT : (e2 ⟨x, mem_compl.mpr hx⟩).1 ∉ T :=
                  mem_compl.mp (e2 ⟨x, mem_compl.mpr hx⟩).2
                simp [hx, hnotT]
            right_inv := fun y ↦ by
              by_cases hy : y ∈ T
              · simp [hy, (e1.symm ⟨y, hy⟩).2]
              · have hnotS : (e2.symm ⟨y, mem_compl.mpr hy⟩).1 ∉ S :=
                  mem_compl.mp (e2.symm ⟨y, mem_compl.mpr hy⟩).2
                simp [hy, hnotS] }
        refine ⟨π, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · ext y
          simp only [mem_image, π]
          constructor
          · rintro ⟨x, hx, rfl⟩; simp [hx, (e1 ⟨x, hx⟩).2]
          · intro hy
            refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
            simp [(e1.symm ⟨y, hy⟩).2]
        · ext x
          · simp [π]
          · simp [π, mem_compl.mp x.2]
    rw [hbij, Fintype.card_prod]
    have h1 : Fintype.card (S ≃ T) = S.card ! := by
      have e : S ≃ T := Fintype.equivOfCardEq (by simp [hTc])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl S) e.symm), Fintype.card_perm,
        Fintype.card_coe]
    have h2 : Fintype.card (Sc ≃ Tc) = (n - S.card)! := by
      have e : Sc ≃ Tc := Fintype.equivOfCardEq (by simp [Sc, Tc, hTc])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm,
        Fintype.card_coe, hcomp_c]
    rw [h1, h2]
  have hTs_card : Ts.card = S.card.choose r * (n - S.card).choose r := by
    by_cases hrs : r ≤ S.card
    · have hbij : Ts.card = (S.powersetCard (S.card - r) ×ˢ (Sᶜ).powersetCard r).card := by
        refine Finset.card_bij (fun T _ ↦ (T ∩ S, T \ S)) ?_ ?_ ?_
        · intro T hT
          obtain ⟨hTc, hTr⟩ := (mem_filter.mp hT).2
          have hadd := Finset.card_inter_add_card_sdiff T S
          refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩,
            mem_powersetCard.mpr ⟨fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2, hTr⟩⟩
          dsimp only; omega
        · intro T₁ _ T₂ _ hEq
          have h1 : T₁ ∩ S = T₂ ∩ S := congrArg Prod.fst hEq
          have h2 : T₁ \ S = T₂ \ S := congrArg Prod.snd hEq
          ext x
          by_cases hx : x ∈ S
          · have : x ∈ T₁ ∩ S ↔ x ∈ T₂ ∩ S := by rw [h1]
            simpa [hx] using this
          · have : x ∈ T₁ \ S ↔ x ∈ T₂ \ S := by rw [h2]
            simpa [hx] using this
        · rintro ⟨A, B⟩ hAB
          obtain ⟨hA, hB⟩ := mem_product.mp hAB
          obtain ⟨hAS, hAc⟩ := mem_powersetCard.mp hA
          obtain ⟨hBSc, hBc⟩ := mem_powersetCard.mp hB
          have hdisjAB : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦
            (mem_compl.mp (hBSc hxB)) (hAS hxA)
          have hAuB_inter : (A ∪ B) ∩ S = A := by
            ext x
            simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hxA | hxB, hxS⟩
              · exact hxA
              · exact absurd hxS (mem_compl.mp (hBSc hxB))
            · intro hxA; exact ⟨Or.inl hxA, hAS hxA⟩
          have hAuB_sdiff : (A ∪ B) \ S = B := by
            ext x
            simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨hxA | hxB, hxS⟩
              · exact absurd (hAS hxA) hxS
              · exact hxB
            · intro hxB; exact ⟨Or.inr hxB, mem_compl.mp (hBSc hxB)⟩
          refine ⟨A ∪ B, mem_filter.mpr ⟨mem_univ _, ?_, by rw [hAuB_sdiff, hBc]⟩,
            Prod.ext hAuB_inter hAuB_sdiff⟩
          rw [card_union_of_disjoint hdisjAB, hAc, hBc]; omega
      rw [hbij, card_product, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin,
        Nat.choose_symm hrs]
    · have hempty : Ts = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        obtain ⟨hTc, hTr⟩ := (mem_filter.mp hT).2
        have hle : (T \ S).card ≤ T.card := card_le_card sdiff_subset
        omega
      rw [hempty, card_empty, Nat.choose_eq_zero_of_lt (not_le.mp hrs), zero_mul]
  rw [hfib, card_biUnion hdisj, sum_congr rfl hper_T, sum_const, smul_eq_mul, hTs_card]
  ring

/-- Generating-function bound: for `0 < x, y` with `x * y ≤ 1` and `s ≤ n`, the sum of
`∏ i : Fin 3, C(s, r i) * C(n - s, r i)` over `r : Fin 3 → ℕ` with `4 * (r 0 + r 1 + r 2) ≤ s`,
raised to the 4th power, is at most `(x * y)⁻¹ ^ s * ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12`. -/
private theorem hypergeom_triple_sum_pow_four_le (n s : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y ≤ 1) :
    (∑ r ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (s + 1)).filter
        (fun r ↦ 4 * (r 0 + r 1 + r 2) ≤ s),
      ∏ i : Fin 3, ((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ)) ^ 4 ≤
      (x * y)⁻¹ ^ s * ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12 := by
  have hsingle : (∑ r ∈ Finset.range (s + 1),
      ((s.choose r * (n - s).choose r : ℕ) : ℝ) * (x * y) ^ r) ≤
      (1 + x) ^ s * (1 + y) ^ (n - s) := by
    have hbin1 : (1 + x) ^ s = ∑ a ∈ Finset.range (s + 1), (s.choose a : ℝ) * x ^ a := by
      rw [add_comm, add_pow]
      refine sum_congr rfl fun a _ ↦ by ring
    have hbin2 : (1 + y) ^ (n - s) =
        ∑ b ∈ Finset.range (n - s + 1), ((n - s).choose b : ℝ) * y ^ b := by
      rw [add_comm, add_pow]
      refine sum_congr rfl fun b _ ↦ by ring
    rw [hbin1, hbin2, Finset.sum_mul_sum]
    have hdiag : (∑ r ∈ Finset.range (s + 1),
        ((s.choose r * (n - s).choose r : ℕ) : ℝ) * (x * y) ^ r) =
        ∑ r ∈ Finset.range (min s (n - s) + 1),
          ((s.choose r : ℝ) * x ^ r) * (((n - s).choose r : ℝ) * y ^ r) := by
      have hsub : Finset.range (min s (n - s) + 1) ⊆ Finset.range (s + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine sum_congr rfl fun r _ ↦ by push_cast; rw [mul_pow]; ring
      · intro r hr hnot
        rw [mem_range] at hr hnot
        have hgt : n - s < r := by omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hdiag]
    let f : ℕ → ℕ × ℕ := fun r ↦ (r, r)
    have hf_inj : Set.InjOn f (Finset.range (min s (n - s) + 1)) := fun _ _ _ _ h ↦
      (Prod.mk.inj h).1
    have hsub : (Finset.range (min s (n - s) + 1)).image f ⊆
        Finset.range (s + 1) ×ˢ Finset.range (n - s + 1) := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      rw [mem_range] at hr
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩ <;> (dsimp only [f]; omega)
    calc ∑ r ∈ Finset.range (min s (n - s) + 1),
            ((s.choose r : ℝ) * x ^ r) * (((n - s).choose r : ℝ) * y ^ r)
        = ∑ p ∈ (Finset.range (min s (n - s) + 1)).image f,
            ((s.choose p.1 : ℝ) * x ^ p.1) * (((n - s).choose p.2 : ℝ) * y ^ p.2) := by
          rw [Finset.sum_image hf_inj]
      _ ≤ ∑ p ∈ Finset.range (s + 1) ×ˢ Finset.range (n - s + 1),
            ((s.choose p.1 : ℝ) * x ^ p.1) * (((n - s).choose p.2 : ℝ) * y ^ p.2) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (n - s + 1),
            ((s.choose i : ℝ) * x ^ i) * (((n - s).choose j : ℝ) * y ^ j) :=
          Finset.sum_product ..
  let U : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (s + 1)
  let A : Finset (Fin 3 → ℕ) := U.filter fun r ↦ 4 * (r 0 + r 1 + r 2) ≤ s
  set S : ℝ := ∑ r ∈ A, ∏ i : Fin 3, ((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ)
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hxy_pos : 0 < x * y := mul_pos hx hy
  have hweighted : (x * y) ^ (s / 4) * S ≤ ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 3 := by
    calc (x * y) ^ (s / 4) * S
        = ∑ r ∈ A, (x * y) ^ (s / 4) *
            ∏ i : Fin 3, ((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ r ∈ A, (x * y) ^ (r 0 + r 1 + r 2) *
            ∏ i : Fin 3, ((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ) := by
          refine sum_le_sum fun r hr ↦ ?_
          have hle : r 0 + r 1 + r 2 ≤ s / 4 := by have := (mem_filter.mp hr).2; omega
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hxy_pos.le hxy hle) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ ≤ ∑ r ∈ U, (x * y) ^ (r 0 + r 1 + r 2) *
            ∏ i : Fin 3, ((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ U) fun _ _ _ ↦ by
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = ∑ r ∈ U, ∏ i : Fin 3,
            (((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ) * (x * y) ^ (r i)) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [Finset.prod_mul_distrib, Fin.prod_univ_three, Fin.prod_univ_three]
          ring
      _ = (∑ r ∈ Finset.range (s + 1),
            ((s.choose r * (n - s).choose r : ℕ) : ℝ) * (x * y) ^ r) ^ 3 := by
          rw [show (∑ r ∈ Finset.range (s + 1),
              ((s.choose r * (n - s).choose r : ℕ) : ℝ) * (x * y) ^ r) ^ 3 =
              ∏ _i : Fin 3, ∑ r ∈ Finset.range (s + 1),
                ((s.choose r * (n - s).choose r : ℕ) : ℝ) * (x * y) ^ r by simp]
          exact (Finset.prod_univ_sum (t := fun _ : Fin 3 ↦ Finset.range (s + 1))
            (f := fun _ r ↦ ((s.choose r * (n - s).choose r : ℕ) : ℝ) * (x * y) ^ r)).symm
      _ ≤ ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 3 := by gcongr
  have hpow4 : ((x * y) ^ (s / 4) * S) ^ 4 ≤ (((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 3) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) hS_nn) hweighted 4
  have hpow_ge : (x * y) ^ s ≤ ((x * y) ^ (s / 4)) ^ 4 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hxy_pos.le hxy (show s / 4 * 4 ≤ s by omega)
  have hmul_le : (x * y) ^ s * S ^ 4 ≤ ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12 := by
    calc (x * y) ^ s * S ^ 4
        ≤ ((x * y) ^ (s / 4)) ^ 4 * S ^ 4 := mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      _ = ((x * y) ^ (s / 4) * S) ^ 4 := by ring
      _ ≤ (((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 3) ^ 4 := hpow4
      _ = ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12 := by ring
  calc S ^ 4 = (x * y)⁻¹ ^ s * ((x * y) ^ s * S ^ 4) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hxy_pos.ne', one_pow, one_mul]
    _ ≤ (x * y)⁻¹ ^ s * ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12 :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)

/-- Elementary binomial lower bound: `(n / s)^s ≤ C(n, s)` for `1 ≤ s ≤ n`. -/
private theorem pow_div_pow_le_choose {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    ((n : ℝ) / (s : ℝ)) ^ s ≤ (n.choose s : ℝ) := by
  have hnat : n ^ s * s ! ≤ s ^ s * n.descFactorial s := by
    have haux : ∀ k ≤ s, n ^ k * s.descFactorial k ≤ s ^ k * n.descFactorial k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
        have h1 : n ^ k * s.descFactorial k ≤ s ^ k * n.descFactorial k := ih (by omega)
        have h2 : n * (s - k) ≤ s * (n - k) := by
          have hk1 : k ≤ s := by omega
          have hk2 : k ≤ n := by omega
          zify [hk1, hk2]
          nlinarith
        calc n ^ k * n * ((s - k) * s.descFactorial k)
            = (n ^ k * s.descFactorial k) * (n * (s - k)) := by ring
          _ ≤ (s ^ k * n.descFactorial k) * (s * (n - k)) := Nat.mul_le_mul h1 h2
          _ = s ^ k * s * ((n - k) * n.descFactorial k) := by ring
    simpa [Nat.descFactorial_self] using haux s le_rfl
  have hchoose_eq : (n.choose s : ℝ) * (s ! : ℝ) = (n.descFactorial s : ℝ) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
    have hR : (s ! : ℝ) * (n.choose s : ℝ) = (n.descFactorial s : ℝ) := by exact_mod_cast h
    linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_pos : (0 : ℝ) < (s : ℝ) ^ s := pow_pos hs0 s
  have hfac_pos : (0 : ℝ) < (s ! : ℝ) := by positivity
  rw [div_pow, div_le_iff₀ hs_pos]
  have hcast : (n : ℝ) ^ s * (s ! : ℝ) ≤ (s : ℝ) ^ s * (n.descFactorial s : ℝ) := by
    exact_mod_cast hnat
  nlinarith

/-- Elementary entropy binomial lower bound: `C(n, s) ≥ (1 / (n + 1)) (n/s)^s (n/(n-s))^{n-s}`
for `1 ≤ s < n`. -/
private theorem entropy_div_le_choose {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    (1 / ((n : ℝ) + 1)) * ((n : ℝ) / (s : ℝ)) ^ s *
        ((n : ℝ) / ((n - s : ℕ) : ℝ)) ^ (n - s) ≤ (n.choose s : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - s)
  let p : ℝ := (s : ℝ) / (n : ℝ)
  let q : ℝ := ((n - s : ℕ) : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := div_pos hs_pos hn_pos
  have hq_pos : 0 < q := div_pos hns_pos hn_pos
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, Nat.cast_sub (by omega : s ≤ n)]
    field_simp [hn_pos.ne']; ring
  let T : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * p ^ j * q ^ (n - j)
  have hstep_up : ∀ j, j < s → T j ≤ T (j + 1) := by
    intro j hj
    have hrec : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hsub_eq : n - j = (n - (j + 1)) + 1 := by omega
    dsimp only [T]
    rw [hsub_eq, pow_succ q, pow_succ p]
    have hineq : ((j + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) * (s : ℝ) := by
      have hnat : (j + 1) * (n - s) ≤ (n - j) * s := by
        zify [show s ≤ n by omega, show j ≤ n by omega]
        nlinarith
      exact_mod_cast hnat
    have hmul_pq : ((j + 1 : ℕ) : ℝ) * q ≤ ((n - j : ℕ) : ℝ) * p := by
      dsimp only [p, q]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hineq hn_pos.le
    have h1 : (n.choose j : ℝ) * p ^ j * (q ^ (n - (j + 1)) * q) * ((j + 1 : ℕ) : ℝ) ≤
        (n.choose (j + 1) : ℝ) * (p ^ j * p) * q ^ (n - (j + 1)) * ((j + 1 : ℕ) : ℝ) := by
      have hcomm : (n.choose (j + 1) : ℝ) * (p ^ j * p) * q ^ (n - (j + 1)) * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * p ^ j * q ^ (n - (j + 1)) * (((n - j : ℕ) : ℝ) * p) := by
        calc _ = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p ^ j * p * q ^ (n - (j + 1)) := by
              ring
          _ = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) * p ^ j * p * q ^ (n - (j + 1)) := by rw [hrec]
          _ = _ := by ring
      rw [hcomm]
      have hcomm2 : (n.choose j : ℝ) * p ^ j * (q ^ (n - (j + 1)) * q) * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * p ^ j * q ^ (n - (j + 1)) * (((j + 1 : ℕ) : ℝ) * q) := by ring
      rw [hcomm2]
      exact mul_le_mul_of_nonneg_left hmul_pq (by positivity)
    exact le_of_mul_le_mul_right h1 hj_pos
  have hstep_dn : ∀ j, s ≤ j → j < n → T (j + 1) ≤ T j := by
    intro j hjs hjn
    have hrec : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hsub_eq : n - j = (n - (j + 1)) + 1 := by omega
    dsimp only [T]
    rw [hsub_eq, pow_succ q, pow_succ p]
    have hineq : ((n - j : ℕ) : ℝ) * (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) := by
      have hnat : (n - j) * s ≤ (j + 1) * (n - s) := by
        zify [show s ≤ n by omega, show j ≤ n by omega]
        nlinarith
      exact_mod_cast hnat
    have hmul_pq : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * q := by
      dsimp only [p, q]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hineq hn_pos.le
    have h1 : (n.choose (j + 1) : ℝ) * (p ^ j * p) * q ^ (n - (j + 1)) * ((j + 1 : ℕ) : ℝ) ≤
        (n.choose j : ℝ) * p ^ j * (q ^ (n - (j + 1)) * q) * ((j + 1 : ℕ) : ℝ) := by
      have hcomm : (n.choose (j + 1) : ℝ) * (p ^ j * p) * q ^ (n - (j + 1)) * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * p ^ j * q ^ (n - (j + 1)) * (((n - j : ℕ) : ℝ) * p) := by
        calc _ = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p ^ j * p * q ^ (n - (j + 1)) := by
              ring
          _ = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) * p ^ j * p * q ^ (n - (j + 1)) := by rw [hrec]
          _ = _ := by ring
      rw [hcomm]
      have hcomm2 : (n.choose j : ℝ) * p ^ j * (q ^ (n - (j + 1)) * q) * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * p ^ j * q ^ (n - (j + 1)) * (((j + 1 : ℕ) : ℝ) * q) := by ring
      rw [hcomm2]
      exact mul_le_mul_of_nonneg_left hmul_pq (by positivity)
    exact le_of_mul_le_mul_right h1 hj_pos
  have hmax : ∀ j ≤ n, T j ≤ T s := by
    intro j hj
    rcases le_or_gt j s with hle | hgt
    · have hup : ∀ d, j + d ≤ s → T j ≤ T (j + d) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hstep_up (j + d) (by omega))
      simpa [Nat.add_sub_of_le hle] using hup (s - j) (by omega)
    · have hdn : ∀ d, s + d ≤ n → T (s + d) ≤ T s := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (hstep_dn (s + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le hgt.le] using hdn (j - s) (by omega)
  have hsum1 : ∑ j ∈ Finset.range (n + 1), T j = 1 := by
    have hbin := add_pow p q n
    rw [hpq, one_pow] at hbin
    rw [hbin]
    refine sum_congr rfl fun j _ ↦ by dsimp only [T]; ring
  have hle_sum : 1 ≤ ((n : ℝ) + 1) * T s := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), T j := hsum1.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), T s :=
          sum_le_sum fun j hj ↦ hmax j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = ((n : ℝ) + 1) * T s := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hinv_p : p⁻¹ = (n : ℝ) / (s : ℝ) := inv_div _ _
  have hinv_q : q⁻¹ = (n : ℝ) / ((n - s : ℕ) : ℝ) := inv_div _ _
  have hpq_pos : 0 < p ^ s * q ^ (n - s) := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ (n.choose s : ℝ) * (p ^ s * q ^ (n - s)) := by
    rw [div_le_iff₀ (by positivity)]
    dsimp only [T] at hle_sum
    linarith
  calc (1 / ((n : ℝ) + 1)) * ((n : ℝ) / (s : ℝ)) ^ s * ((n : ℝ) / ((n - s : ℕ) : ℝ)) ^ (n - s)
      = (1 / ((n : ℝ) + 1)) * (p ^ s * q ^ (n - s))⁻¹ := by
        rw [← hinv_p, ← hinv_q, inv_pow, inv_pow, mul_inv, mul_assoc]
    _ ≤ ((n.choose s : ℝ) * (p ^ s * q ^ (n - s))) * (p ^ s * q ^ (n - s))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (n.choose s : ℝ) := by
        rw [mul_assoc, mul_inv_cancel₀ hpq_pos.ne', mul_one]

/-- Helper arithmetic: `s^4 ≤ 4^s` for all `s ≥ 4`. -/
private theorem pow_four_le_four_pow (s : ℕ) (hs : 4 ≤ s) : s ^ 4 ≤ 4 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 4 * k ^ 4 := by
      have h1 : 4 * k ^ 3 ≤ k ^ 4 := by
        calc 4 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
          _ = k ^ 4 := by ring
      have h2 : 6 * k ^ 2 ≤ k ^ 4 := by
        have hk2 : 16 ≤ k ^ 2 := by nlinarith
        calc 6 * k ^ 2 ≤ 16 * k ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ hk2
          _ = k ^ 4 := by ring
      have h3 : 4 * k + 1 ≤ k ^ 4 := by
        have hk3 : 64 ≤ k ^ 3 := by
          have hk2 : 16 ≤ k ^ 2 := by nlinarith
          calc 64 = 4 * 16 := by norm_num
            _ ≤ k * k ^ 2 := Nat.mul_le_mul hk hk2
            _ = k ^ 3 := by ring
        calc 4 * k + 1 ≤ 5 * k := by omega
          _ ≤ 64 * k := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ k ^ 3 * k := Nat.mul_le_mul_right _ hk3
          _ = k ^ 4 := by ring
      linarith [show (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 by ring]
    calc (k + 1) ^ 4 ≤ 4 * k ^ 4 := hstep
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by ring

/-- Helper arithmetic: `12100 * k^4 ≤ (3/2)^k` for all `k ≥ 70`. -/
private theorem poly_le_three_halves_pow (k : ℕ) (hk : 70 ≤ k) :
    (12100 : ℝ) * (k : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmR : (70 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : ((m : ℝ) + 1) ^ 4 ≤ (3 / 2 : ℝ) * (m : ℝ) ^ 4 := by
      have h1 : 4 * (m : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * (m : ℝ) ^ 4 := by
        calc 4 * (m : ℝ) ^ 3 ≤ ((1 / 4 : ℝ) * (m : ℝ)) * (m : ℝ) ^ 3 := by gcongr; linarith
          _ = (1 / 4 : ℝ) * (m : ℝ) ^ 4 := by ring
      have h2 : 6 * (m : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * (m : ℝ) ^ 4 := by
        have hm2 : (48 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        calc 6 * (m : ℝ) ^ 2 ≤ ((1 / 8 : ℝ) * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 := by gcongr; linarith
          _ = (1 / 8 : ℝ) * (m : ℝ) ^ 4 := by ring
      have h3 : 4 * (m : ℝ) + 1 ≤ (1 / 8 : ℝ) * (m : ℝ) ^ 4 := by
        have hm3 : (40 : ℝ) ≤ (m : ℝ) ^ 3 := by
          calc (40 : ℝ) ≤ (70 : ℝ) ^ 3 := by norm_num
            _ ≤ (m : ℝ) ^ 3 := by gcongr
        calc 4 * (m : ℝ) + 1 ≤ 5 * (m : ℝ) := by linarith
          _ ≤ ((1 / 8 : ℝ) * (m : ℝ) ^ 3) * (m : ℝ) := by gcongr; linarith
          _ = (1 / 8 : ℝ) * (m : ℝ) ^ 4 := by ring
      linarith [show ((m : ℝ) + 1) ^ 4 =
        (m : ℝ) ^ 4 + 4 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1 by ring]
    rw [pow_succ, Nat.cast_succ]
    calc (12100 : ℝ) * ((m : ℝ) + 1) ^ 4
        ≤ (12100 : ℝ) * ((3 / 2 : ℝ) * (m : ℝ) ^ 4) := by gcongr
      _ = (3 / 2 : ℝ) * (12100 * (m : ℝ) ^ 4) := by ring
      _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := by gcongr
      _ = (3 / 2 : ℝ) ^ m * (3 / 2 : ℝ) := mul_comm _ _

private theorem const_1030_le :
    (121 : ℝ) * (12 / 11 : ℝ) ^ 12 * Real.exp (12 / 11 : ℝ) ≤ 1030 := by
  have hexp1 : Real.exp 1 ≤ 2.7183 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp_frac : Real.exp (1 / 11 : ℝ) ≤ 11 / 10 := by
    have h1 : 1 - (1 / 11 : ℝ) ≤ Real.exp (-(1 / 11 : ℝ)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / 11 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < 1 - 1 / 11 := by norm_num
    have h2 := inv_anti₀ hpos h1
    rw [inv_inv] at h2
    linarith [show (1 - (1 / 11 : ℝ))⁻¹ = 11 / 10 by norm_num]
  have hexp12 : Real.exp (12 / 11 : ℝ) = Real.exp 1 * Real.exp (1 / 11 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hexp12]
  have hmul : Real.exp 1 * Real.exp (1 / 11 : ℝ) ≤ 2.7183 * (11 / 10) :=
    mul_le_mul hexp1 hexp_frac (Real.exp_pos _).le (by norm_num)
  have hpow : (12 / 11 : ℝ) ^ 12 ≤ 2.841 := by norm_num
  calc (121 : ℝ) * (12 / 11 : ℝ) ^ 12 * (Real.exp 1 * Real.exp (1 / 11 : ℝ))
      ≤ 121 * 2.841 * (2.7183 * (11 / 10)) := by gcongr
    _ ≤ 1030 := by norm_num

private theorem sumA_fourth_le_small {n s : ℕ} (hn : 700 ≤ n) (hs4 : 4 ≤ s) (hsmall : 10 * s ≤ n)
    {sumA : ℝ} (hgf2 : sumA ^ 4 ≤ (1030 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s) :
    ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4 ≤ (1 / (n : ℝ) ^ 2) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hch_lo : ((n : ℝ) / (s : ℝ)) ^ s ≤ (n.choose s : ℝ) :=
    pow_div_pow_le_choose (by omega) (by omega)
  have hch8 : ((n : ℝ) / (s : ℝ)) ^ (8 * s) ≤ (n.choose s : ℝ) ^ 8 := by
    rw [mul_comm 8 s, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hch_lo 8
  have hns_le_n : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
  have hbase : (((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4) ≤
      (1030 * ((s : ℝ) / (n : ℝ)) ^ 7) ^ s := by
    have hinv8 : ((n.choose s : ℝ) ^ (2 * 4))⁻¹ ≤ ((s : ℝ) / (n : ℝ)) ^ (8 * s) := by
      have hpos : (0 : ℝ) < ((n : ℝ) / (s : ℝ)) ^ (8 * s) := by positivity
      have h1 : ((n.choose s : ℝ) ^ 8)⁻¹ ≤ (((n : ℝ) / (s : ℝ)) ^ (8 * s))⁻¹ :=
        inv_anti₀ hpos hch8
      rw [← inv_pow ((n : ℝ) / (s : ℝ)), inv_div] at h1
      exact h1
    calc ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4
        ≤ ((s : ℝ) / (n : ℝ)) ^ (8 * s) * (1030 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s :=
          mul_le_mul hinv8 hgf2 (by positivity) (by positivity)
      _ ≤ ((s : ℝ) / (n : ℝ)) ^ (8 * s) * (1030 * (n : ℝ) / (s : ℝ)) ^ s := by gcongr
      _ = (((s : ℝ) / (n : ℝ)) ^ 8 * (1030 * (n : ℝ) / (s : ℝ))) ^ s := by
          rw [pow_mul, ← mul_pow]
      _ = (1030 * ((s : ℝ) / (n : ℝ)) ^ 7) ^ s := by
          congr 1; field_simp [hs_pos.ne', hn_pos.ne']
  have hsn_10 : (s : ℝ) / (n : ℝ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have hsmallR : 10 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
    linarith
  by_cases hsq : s * s ≤ n
  · have hsn2 : ((s : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos]
      have hcast : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
      nlinarith
    have hsn7 : 1030 * ((s : ℝ) / (n : ℝ)) ^ 7 ≤ 1 / (n : ℝ) ^ 2 := by
      have h6 : ((s : ℝ) / (n : ℝ)) ^ 6 ≤ 1 / (n : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) hsn2 3
        simpa [← pow_mul, one_div, inv_pow] using this
      have h7 : ((s : ℝ) / (n : ℝ)) ^ 7 ≤ (1 / 10) * (1 / (n : ℝ) ^ 3) := by
        rw [pow_succ']
        exact mul_le_mul hsn_10 h6 (by positivity) (by positivity)
      have hn103 : (103 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 103 ≤ n)
      calc 1030 * ((s : ℝ) / (n : ℝ)) ^ 7
          ≤ 1030 * ((1 / 10) * (1 / (n : ℝ) ^ 3)) := by gcongr
        _ = 103 / (n : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) / (n : ℝ) ^ 3 := by gcongr
        _ = 1 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4
        ≤ (1030 * ((s : ℝ) / (n : ℝ)) ^ 7) ^ s := hbase
      _ ≤ (1 / (n : ℝ) ^ 2) ^ s := pow_le_pow_left₀ (by positivity) hsn7 s
      _ ≤ (1 / (n : ℝ) ^ 2) ^ 4 := pow_le_pow_of_le_one (by positivity)
          (div_le_one_of_le₀ (by nlinarith) (by positivity)) hs4
  · have hbase_le : 1030 * ((s : ℝ) / (n : ℝ)) ^ 7 ≤ (1 / 4 : ℝ) ^ 4 := by
      have h7 : ((s : ℝ) / (n : ℝ)) ^ 7 ≤ (1 / 10 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (by positivity) hsn_10 7
      linarith [show (1030 : ℝ) * (1 / 10 : ℝ) ^ 7 ≤ (1 / 4 : ℝ) ^ 4 by norm_num]
    have h4s : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ s := by
      have hnat : n ^ 2 ≤ 4 ^ s := by
        calc n ^ 2 ≤ (s * s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = s ^ 4 := by ring
          _ ≤ 4 ^ s := pow_four_le_four_pow s hs4
      exact_mod_cast hnat
    have h14 : (1 / 4 : ℝ) ^ s ≤ 1 / (n : ℝ) ^ 2 := by
      rw [one_div, inv_pow, one_div]
      exact inv_anti₀ (by positivity) h4s
    calc ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4
        ≤ (1030 * ((s : ℝ) / (n : ℝ)) ^ 7) ^ s := hbase
      _ ≤ ((1 / 4 : ℝ) ^ 4) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
      _ = ((1 / 4 : ℝ) ^ s) ^ 4 := by rw [← pow_mul, mul_comm 4 s, pow_mul]
      _ ≤ (1 / (n : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h14 4

private theorem sumA_fourth_le_large {n s : ℕ} (hn : 700 ≤ n) (hs2 : 2 * s ≤ n)
    (hbig : ¬ 10 * s ≤ n) {sumA : ℝ}
    (hgf2 : sumA ^ 4 ≤ (1030 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s) :
    ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4 ≤ (1 / (n : ℝ) ^ 2) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hch_lo := entropy_div_le_choose (by omega : 1 ≤ s) (by omega : s < n)
  have hch8 : ((n.choose s : ℝ) ^ (2 * 4))⁻¹ ≤
      ((n : ℝ) + 1) ^ 8 * ((s : ℝ) / (n : ℝ)) ^ (8 * s) *
        (((n - s : ℕ) : ℝ) / (n : ℝ)) ^ (8 * (n - s)) := by
    have hpos_lo : 0 < (1 / ((n : ℝ) + 1)) * ((n : ℝ) / (s : ℝ)) ^ s *
        ((n : ℝ) / ((n - s : ℕ) : ℝ)) ^ (n - s) := by
      have : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - s)
      positivity
    have h8 := pow_le_pow_left₀ hpos_lo.le hch_lo 8
    have hinv := inv_anti₀ (by positivity) h8
    refine hinv.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm s 8, mul_comm (n - s) 8]
    rw [mul_inv, mul_inv, one_div, inv_pow, inv_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  have hexp_ns : (((n - s : ℕ) : ℝ) / (n : ℝ)) ^ (8 * (n - s)) ≤ (Real.exp (-4)) ^ s := by
    have h1sub : ((n - s : ℕ) : ℝ) / (n : ℝ) = 1 + (-((s : ℝ) / (n : ℝ))) := by
      rw [Nat.cast_sub (by omega : s ≤ n)]; field_simp [hn_pos.ne']; ring
    have hle_exp : ((n - s : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (-((s : ℝ) / (n : ℝ))) := by
      rw [h1sub, add_comm]; exact Real.add_one_le_exp _
    calc (((n - s : ℕ) : ℝ) / (n : ℝ)) ^ (8 * (n - s))
        ≤ (Real.exp (-((s : ℝ) / (n : ℝ)))) ^ (8 * (n - s)) :=
          pow_le_pow_left₀ (by positivity) hle_exp _
      _ = Real.exp (((8 * (n - s) : ℕ) : ℝ) * (-((s : ℝ) / (n : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((s : ℝ) * (-4)) := by
          apply Real.exp_le_exp.mpr
          have h2ns : (n : ℝ) ≤ 2 * ((n - s : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ 2 * (n - s))
          have hmul : 4 * (s : ℝ) ≤ ((8 * (n - s) : ℕ) : ℝ) * ((s : ℝ) / (n : ℝ)) := by
            push_cast
            rw [mul_div_assoc', le_div_iff₀ hn_pos]
            nlinarith
          linarith
      _ = (Real.exp (-4)) ^ s := Real.exp_nat_mul _ s
  have hbase_B : 1030 * ((s : ℝ) / (n : ℝ)) ^ 7 * Real.exp (-4) ≤ (2 / 3 : ℝ) ^ 4 := by
    have hp2 : (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have hs2R : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs2
      linarith
    have hp7 : ((s : ℝ) / (n : ℝ)) ^ 7 ≤ (1 / 2 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by positivity) hp2 7
    have hexp4 : Real.exp (-4) ≤ (1 / 2.7 : ℝ) ^ 4 := by
      rw [show (-4 : ℝ) = -(((4 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul,
        one_div, inv_pow]
      exact inv_anti₀ (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) 4)
    have hprod : 1030 * ((s : ℝ) / (n : ℝ)) ^ 7 * Real.exp (-4) ≤
        1030 * (1 / 2 : ℝ) ^ 7 * (1 / 2.7 : ℝ) ^ 4 := by gcongr
    linarith [show (1030 : ℝ) * (1 / 2 : ℝ) ^ 7 * (1 / 2.7 : ℝ) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 by norm_num]
  have hns_le_n : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
  have hterm_B : ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4 ≤
      (((n : ℝ) + 1) ^ 2 * (2 / 3 : ℝ) ^ s) ^ 4 := by
    calc ((n.choose s : ℝ) ^ (2 * 4))⁻¹ * sumA ^ 4
        ≤ (((n : ℝ) + 1) ^ 8 * ((s : ℝ) / (n : ℝ)) ^ (8 * s) *
            (((n - s : ℕ) : ℝ) / (n : ℝ)) ^ (8 * (n - s))) *
            (1030 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s :=
          mul_le_mul hch8 hgf2 (by positivity) (by positivity)
      _ ≤ (((n : ℝ) + 1) ^ 8 * ((s : ℝ) / (n : ℝ)) ^ (8 * s) * (Real.exp (-4)) ^ s) *
            (1030 * (n : ℝ) / (s : ℝ)) ^ s := by gcongr
      _ = ((n : ℝ) + 1) ^ 8 *
            (((s : ℝ) / (n : ℝ)) ^ 8 * (1030 * (n : ℝ) / (s : ℝ)) * Real.exp (-4)) ^ s := by
          rw [pow_mul, mul_assoc (((n : ℝ) + 1) ^ 8),
            mul_assoc (((n : ℝ) + 1) ^ 8), ← mul_pow, ← mul_pow]
          congr 2; ring
      _ = ((n : ℝ) + 1) ^ 8 * (1030 * ((s : ℝ) / (n : ℝ)) ^ 7 * Real.exp (-4)) ^ s := by
          congr 2; field_simp [hs_pos.ne', hn_pos.ne']
      _ ≤ ((n : ℝ) + 1) ^ 8 * ((2 / 3 : ℝ) ^ 4) ^ s := by gcongr
      _ = (((n : ℝ) + 1) ^ 2 * (2 / 3 : ℝ) ^ s) ^ 4 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 s, ← pow_mul]
  have hs_ge_k : n / 10 ≤ s := by omega
  have hk70 : 70 ≤ n / 10 := by omega
  have hpoly := poly_le_three_halves_pow (n / 10) hk70
  have hfin : ((n : ℝ) + 1) ^ 2 * (2 / 3 : ℝ) ^ s ≤ 1 / (n : ℝ) ^ 2 := by
    have h23 : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ (n / 10) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hs_ge_k
    have h102 : (n : ℝ) + 1 ≤ (102 / 10 : ℝ) * ((n / 10 : ℕ) : ℝ) := by
      have : 10 * (n + 1) ≤ 102 * (n / 10) := by omega
      have hR : (10 : ℝ) * ((n : ℝ) + 1) ≤ (102 : ℝ) * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hn102 : (n : ℝ) ≤ (102 / 10 : ℝ) * ((n / 10 : ℕ) : ℝ) := by linarith
    have hprod_le : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (n / 10) := by
      have h102_4 : (102 / 10 : ℝ) ^ 4 ≤ 12100 := by norm_num
      calc ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2
          ≤ ((102 / 10 : ℝ) * ((n / 10 : ℕ) : ℝ)) ^ 2 *
              ((102 / 10 : ℝ) * ((n / 10 : ℕ) : ℝ)) ^ 2 := by gcongr
        _ = (102 / 10 : ℝ) ^ 4 * ((n / 10 : ℕ) : ℝ) ^ 4 := by ring
        _ ≤ 12100 * ((n / 10 : ℕ) : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right h102_4 (by positivity)
        _ ≤ (3 / 2 : ℝ) ^ (n / 10) := hpoly
    calc ((n : ℝ) + 1) ^ 2 * (2 / 3 : ℝ) ^ s
        ≤ ((n : ℝ) + 1) ^ 2 * (2 / 3 : ℝ) ^ (n / 10) := by gcongr
      _ = ((n : ℝ) + 1) ^ 2 * ((3 / 2 : ℝ) ^ (n / 10))⁻¹ := by rw [← inv_pow]; norm_num
      _ ≤ ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2)⁻¹ := by gcongr
      _ = 1 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  exact hterm_B.trans (pow_le_pow_left₀ (by positivity) hfin 4)

/-- **Lemma 3.4 (`lem:expansion`, `main.tex` line 388)**: for all `n ≥ 700`, the probability that
three independent uniform random permutations on `Fin n` fail to have conductance `≥ 1/12` is at
most `6 / n`. -/
theorem prob_permConductance_lt_le {n : ℕ} (hn : 700 ≤ n) :
    (#{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12} : ℝ) / ((n ! : ℝ) ^ 3) ≤
      6 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) ^ 3 := by positivity
  let BadS (S : Finset (Fin n)) : Finset (Fin 3 → Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦
      4 * (∑ k : Fin 3, #{v ∈ S | σ k v ∉ S}) ≤ S.card
  have hsub_bad : (Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
      permConductance σ < 1 / 12) ⊆
      (Finset.Icc 1 (n / 2)).biUnion fun s ↦
        ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion BadS := by
    intro σ hσ
    have hlt : permConductance σ < 1 / 12 := (mem_filter.mp hσ).2
    have hnot : ¬ ∀ S : Finset (Fin n), 2 * S.card ≤ n →
        (1 / 4 : ℝ) * (S.card : ℝ) ≤ ∑ k : Fin 3, (#{v ∈ S | σ k v ∉ S} : ℝ) := by
      intro hall
      have hge := le_permConductance_of_exit (by omega) σ hall
      linarith
    push Not at hnot
    obtain ⟨S, hS2, hSlt⟩ := hnot
    have hS1 : 1 ≤ S.card := by
      by_contra h0
      have hcz : S.card = 0 := by omega
      simp [hcz] at hSlt
      have hnn : (0 : ℝ) ≤ ∑ k : Fin 3, (#{v ∈ S | σ k v ∉ S} : ℝ) :=
        sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hS4 : 4 * (∑ k : Fin 3, #{v ∈ S | σ k v ∉ S}) ≤ S.card := by
      have hR : 4 * (∑ k : Fin 3, (#{v ∈ S | σ k v ∉ S} : ℝ)) < (S.card : ℝ) := by linarith
      have hnat : 4 * (∑ k : Fin 3, #{v ∈ S | σ k v ∉ S}) < S.card := by
        exact_mod_cast (by simpa [Nat.cast_sum] using hR :
          ((4 * ∑ k : Fin 3, #{v ∈ S | σ k v ∉ S} : ℕ) : ℝ) < (S.card : ℝ))
      omega
    exact mem_biUnion.mpr ⟨S.card, mem_Icc.mpr ⟨hS1, by omega⟩,
      mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ S, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, hS4⟩⟩⟩
  have hBadS_eq : ∀ (S : Finset (Fin n)),
      ((BadS S).card : ℝ) / ((n ! : ℝ) ^ 3) =
        ((n.choose S.card : ℝ) ^ 3)⁻¹ *
          ∑ r ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (S.card + 1)).filter
            (fun r ↦ 4 * (r 0 + r 1 + r 2) ≤ S.card),
            ∏ i : Fin 3, ((S.card.choose (r i) * (n - S.card).choose (r i) : ℕ) : ℝ) := by
    intro S
    let A := (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (S.card + 1)).filter
      fun r ↦ 4 * (r 0 + r 1 + r 2) ≤ S.card
    have hpart : BadS S = A.biUnion fun r ↦
        Fintype.piFinset fun k : Fin 3 ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ #{v ∈ S | π v ∉ S} = r k := by
      ext σ
      simp only [BadS, A, mem_filter, mem_univ, true_and, mem_biUnion, Fintype.mem_piFinset,
        mem_range]
      constructor
      · intro h4
        refine ⟨fun k ↦ #{v ∈ S | σ k v ∉ S}, ⟨fun k ↦ ?_, ?_⟩, fun _ ↦ rfl⟩
        · exact Nat.lt_succ_of_le (card_filter_le S _)
        · simpa [Fin.sum_univ_three] using h4
      · rintro ⟨r, ⟨_, h4⟩, hEq⟩
        simpa [Fin.sum_univ_three, hEq] using h4
    have hdisj : (A : Set (Fin 3 → ℕ)).PairwiseDisjoint (fun r ↦
        Fintype.piFinset fun k : Fin 3 ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ #{v ∈ S | π v ∉ S} = r k) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      apply hne; funext k
      have a1 := (mem_filter.mp (Fintype.mem_piFinset.mp h1 k)).2
      have a2 := (mem_filter.mp (Fintype.mem_piFinset.mp h2 k)).2
      exact a1.symm.trans a2
    have hcard_nat : (BadS S).card =
        (S.card ! * (n - S.card)!) ^ 3 *
          ∑ r ∈ A, ∏ i : Fin 3, (S.card.choose (r i) * (n - S.card).choose (r i)) := by
      rw [hpart, card_biUnion hdisj, Finset.mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.card_piFinset]
      have hprod : ∏ k : Fin 3, #{π : Equiv.Perm (Fin n) | #{v ∈ S | π v ∉ S} = r k} =
          ∏ k : Fin 3, ((S.card.choose (r k) * (n - S.card).choose (r k)) *
            (S.card ! * (n - S.card)!)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [card_perm_exit_eq S (r k)]; ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
      ring
    have hchoose_fac :
        (n.choose S.card : ℝ) * ((S.card ! : ℝ) * ((n - S.card)! : ℝ)) = (n ! : ℝ) := by
      have hle : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
      have hnat : n.choose S.card * (S.card ! * (n - S.card)!) = n ! := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hle
      exact_mod_cast hnat
    have hchoose_pos : (0 : ℝ) < (n.choose S.card : ℝ) := by
      have hle : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
      exact_mod_cast Nat.choose_pos hle
    have hratio : (((S.card ! : ℝ) * ((n - S.card)! : ℝ)) ^ 3) / ((n ! : ℝ) ^ 3) =
        ((n.choose S.card : ℝ) ^ 3)⁻¹ := by
      rw [← hchoose_fac, mul_pow]
      field_simp [hchoose_pos.ne']
    rw [show ((BadS S).card : ℝ) = (((S.card ! : ℝ) * ((n - S.card)! : ℝ)) ^ 3) *
        ∑ r ∈ A, ∏ i : Fin 3, ((S.card.choose (r i) * (n - S.card).choose (r i) : ℕ) : ℝ) by
      exact_mod_cast hcard_nat]
    rw [mul_div_right_comm, hratio]
  have hconst_1030 := const_1030_le
  have hper_s : ∀ s ∈ Finset.Icc 1 (n / 2),
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ((BadS S).card : ℝ) / ((n ! : ℝ) ^ 3)) ≤
        if s ≤ 3 then 1 / (n : ℝ) else 1 / ((n : ℝ) ^ 2) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hs2 : 2 * s ≤ n := by have := (mem_Icc.mp hs).2; omega
    have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    let A := (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (s + 1)).filter
      fun r ↦ 4 * (r 0 + r 1 + r 2) ≤ s
    set sumA : ℝ := ∑ r ∈ A, ∏ i : Fin 3, ((s.choose (r i) * (n - s).choose (r i) : ℕ) : ℝ)
    have hsumA_nn : 0 ≤ sumA := sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    have hsum_eq : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ((BadS S).card : ℝ) / ((n ! : ℝ) ^ 3)) = ((n.choose s : ℝ) ^ 2)⁻¹ * sumA := by
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((BadS S).card : ℝ) / ((n ! : ℝ) ^ 3) = ((n.choose s : ℝ) ^ 3)⁻¹ * sumA := fun S hS ↦ by
        have hSc : S.card = s := (mem_powersetCard.mp hS).2
        rw [hBadS_eq S, hSc]
      rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hchoose_pos.ne']
    rw [hsum_eq]
    by_cases hs3 : s ≤ 3
    · simp only [hs3, ↓reduceIte]
      have hA_eq : A = {fun _ ↦ 0} := by
        ext r
        simp only [A, mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
        constructor
        · rintro ⟨_, h4⟩
          funext i; fin_cases i <;> dsimp <;> omega
        · rintro rfl
          exact ⟨fun _ ↦ by dsimp; omega, by dsimp; omega⟩
      have hsumA1 : sumA = 1 := by simp [sumA, hA_eq]
      rw [hsumA1, mul_one]
      have hn_le_ch : (n : ℝ) ≤ (n.choose s : ℝ) := by
        have h1 : n = n.choose 1 := (Nat.choose_one_right n).symm
        have h2 : n.choose 1 ≤ n.choose s := by
          have : s = 1 ∨ s = 2 ∨ s = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact le_rfl
          · rw [Nat.choose_one_right, Nat.choose_two_right]
            have h2n : 2 * n ≤ n * (n - 1) := by
              simpa [Nat.mul_comm] using Nat.mul_le_mul_left n (by omega : 2 ≤ n - 1)
            omega
          · rw [Nat.choose_one_right]
            have h3 := Nat.choose_succ_right_eq n 2
            have h2 := Nat.choose_two_right n
            have h6n : 2 * (3 * n) ≤ n * (n - 1) := by
              have := Nat.mul_le_mul_left n (by omega : 6 ≤ n - 1)
              omega
            have hdiv : 3 * n ≤ n * (n - 1) / 2 := by omega
            have hmul : 3 * n ≤ n.choose 2 * (n - 2) := by
              rw [h2]
              exact hdiv.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < n - 2))
            change n.choose 3 * 3 = n.choose 2 * (n - 2) at h3
            omega
        exact_mod_cast h1.le.trans h2
      rw [inv_eq_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) hn_pos ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    · simp only [hs3, ↓reduceIte]
      have hs4 : 4 ≤ s := by omega
      have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - s)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      let x : ℝ := 1 / 11
      let y : ℝ := (s : ℝ) / (11 * ((n - s : ℕ) : ℝ))
      have hx : 0 < x := by positivity
      have hy : 0 < y := by positivity
      have hxy_le : x * y ≤ 1 := by
        have hsn_le : (s : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ n - s)
        dsimp only [x, y]
        rw [div_mul_div_comm, div_le_one (by positivity)]
        linarith
      have hgf := hypergeom_triple_sum_pow_four_le n s x y hx hy hxy_le
      have hy_exp : (1 + y) ^ (n - s) ≤ Real.exp ((s : ℝ) / 11) := by
        have h1 : 1 + y ≤ Real.exp y := by simpa [add_comm] using Real.add_one_le_exp y
        calc (1 + y) ^ (n - s) ≤ (Real.exp y) ^ (n - s) := pow_le_pow_left₀ (by positivity) h1 _
          _ = Real.exp (((n - s : ℕ) : ℝ) * y) := (Real.exp_nat_mul y (n - s)).symm
          _ = Real.exp ((s : ℝ) / 11) := by
              congr 1; dsimp only [y]; field_simp [hns_pos.ne']
      have hgf2 : sumA ^ 4 ≤ (1030 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s := by
        have h12 : ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12 ≤
            ((12 / 11 : ℝ) ^ 12 * Real.exp (12 / 11 : ℝ)) ^ s := by
          have h1x : 1 + x = 12 / 11 := by dsimp [x]; norm_num
          rw [h1x, mul_pow, ← pow_mul, mul_comm s 12, pow_mul]
          have h12y : ((1 + y) ^ (n - s)) ^ 12 ≤ (Real.exp (12 / 11 : ℝ)) ^ s := by
            calc ((1 + y) ^ (n - s)) ^ 12
                ≤ (Real.exp ((s : ℝ) / 11)) ^ 12 := pow_le_pow_left₀ (by positivity) hy_exp 12
              _ = Real.exp (12 * ((s : ℝ) / 11)) := (Real.exp_nat_mul _ 12).symm
              _ = Real.exp ((s : ℝ) * (12 / 11 : ℝ)) := by congr 1; ring
              _ = (Real.exp (12 / 11 : ℝ)) ^ s := Real.exp_nat_mul _ s
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h12y (by positivity)
        have hinv_xy : (x * y)⁻¹ = 121 * ((n - s : ℕ) : ℝ) / (s : ℝ) := by
          dsimp only [x, y]; field_simp [hs_pos.ne', hns_pos.ne']; ring
        calc sumA ^ 4 ≤ (x * y)⁻¹ ^ s * ((1 + x) ^ s * (1 + y) ^ (n - s)) ^ 12 := hgf
          _ ≤ (121 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s *
                ((12 / 11 : ℝ) ^ 12 * Real.exp (12 / 11 : ℝ)) ^ s := by
              rw [hinv_xy]; gcongr
          _ = ((121 * (12 / 11 : ℝ) ^ 12 * Real.exp (12 / 11 : ℝ)) *
                ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (1030 * ((n - s : ℕ) : ℝ) / (s : ℝ)) ^ s := by gcongr
      suffices h4 : (((n.choose s : ℝ) ^ 2)⁻¹ * sumA) ^ 4 ≤ (1 / (n : ℝ) ^ 2) ^ 4 by
        by_contra hgt
        push Not at hgt
        have hstrict : (1 / (n : ℝ) ^ 2) ^ 4 < (((n.choose s : ℝ) ^ 2)⁻¹ * sumA) ^ 4 :=
          pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
        linarith
      rw [mul_pow, inv_pow, ← pow_mul]
      by_cases hsmall : 10 * s ≤ n
      · exact sumA_fourth_le_small hn hs4 hsmall hgf2
      · exact sumA_fourth_le_large hn hs2 hsmall hgf2
  have hcard_ub :
      (#{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12} : ℝ) / ((n ! : ℝ) ^ 3) ≤
      ∑ s ∈ Finset.Icc 1 (n / 2),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((BadS S).card : ℝ) / ((n ! : ℝ) ^ 3) := by
    have hnat : #{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12} ≤
        ∑ s ∈ Finset.Icc 1 (n / 2),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (BadS S).card := by
      calc #{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12}
          ≤ ((Finset.Icc 1 (n / 2)).biUnion fun s ↦
              ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion BadS).card :=
            card_le_card hsub_bad
        _ ≤ ∑ s ∈ Finset.Icc 1 (n / 2),
              (((Finset.univ : Finset (Fin n)).powersetCard s).biUnion BadS).card := card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc 1 (n / 2),
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (BadS S).card :=
            sum_le_sum fun _ _ ↦ card_biUnion_le
    have hR : (#{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12} : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 (n / 2),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ((BadS S).card : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hR hfac_pos.le
    refine hdiv.trans_eq ?_
    simp only [div_eq_mul_inv, Finset.sum_mul]
  calc (#{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12} : ℝ) / ((n ! : ℝ) ^ 3)
      ≤ ∑ s ∈ Finset.Icc 1 (n / 2),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ((BadS S).card : ℝ) / ((n ! : ℝ) ^ 3) := hcard_ub
    _ ≤ ∑ s ∈ Finset.Icc 1 (n / 2), (if s ≤ 3 then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) :=
        sum_le_sum hper_s
    _ ≤ (∑ _s ∈ Finset.Icc 1 3, (1 / (n : ℝ))) +
          (∑ _s ∈ Finset.Icc 1 (n / 2), (1 / (n : ℝ) ^ 2)) := by
        have hpt : ∀ s ∈ Finset.Icc 1 (n / 2),
            (if s ≤ 3 then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) ≤
            (if s ∈ Finset.Icc 1 3 then 1 / (n : ℝ) else 0) + 1 / (n : ℝ) ^ 2 := by
          intro s hs
          have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
          by_cases h3 : s ≤ 3
          · have hmem : s ∈ Finset.Icc 1 3 := mem_Icc.mpr ⟨hs1, h3⟩
            simp only [h3, hmem, ↓reduceIte]
            linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity]
          · have hnot : s ∉ Finset.Icc 1 3 := fun hm ↦ h3 (mem_Icc.mp hm).2
            simp only [h3, hnot, ↓reduceIte, zero_add, le_rfl]
        calc ∑ s ∈ Finset.Icc 1 (n / 2), (if s ≤ 3 then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2)
            ≤ ∑ s ∈ Finset.Icc 1 (n / 2),
                ((if s ∈ Finset.Icc 1 3 then 1 / (n : ℝ) else 0) + 1 / (n : ℝ) ^ 2) :=
              sum_le_sum hpt
          _ = (∑ s ∈ Finset.Icc 1 (n / 2), if s ∈ Finset.Icc 1 3 then 1 / (n : ℝ) else 0) +
                ∑ _s ∈ Finset.Icc 1 (n / 2), (1 / (n : ℝ) ^ 2) := Finset.sum_add_distrib
          _ = (∑ _s ∈ Finset.Icc 1 3, (1 / (n : ℝ))) +
                ∑ _s ∈ Finset.Icc 1 (n / 2), (1 / (n : ℝ) ^ 2) := by
              congr 1
              rw [← Finset.sum_filter]
              have hfilt : (Finset.Icc 1 (n / 2)).filter (fun s ↦ s ∈ Finset.Icc 1 3) =
                  Finset.Icc 1 3 := by
                ext x; simp only [mem_filter, mem_Icc]; omega
              rw [hfilt]
    _ ≤ 6 / (n : ℝ) := by
        rw [sum_const, sum_const, Nat.card_Icc, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
        have hhalf : ((n / 2 + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : n / 2 + 1 - 1 ≤ n)
        have hterm2 : ((n / 2 + 1 - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
          calc ((n / 2 + 1 - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2)
              ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := by gcongr
            _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
        have h3 : ((3 + 1 - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = 3 / (n : ℝ) := by norm_num; ring
        rw [h3]
        have h1 : 1 / (n : ℝ) ≤ 3 / (n : ℝ) := by
          rw [div_le_div_iff_of_pos_right hn_pos]; norm_num
        linarith [show 3 / (n : ℝ) + 3 / (n : ℝ) = 6 / (n : ℝ) by ring]

/-- Asymptotic form of **Lemma 3.4 (`lem:expansion`)**: the probability that `Φ(G') < 1 / 12`
tends to `0` as `n → ∞`. -/
theorem tendsto_prob_poor_expansion :
    Filter.Tendsto
      (fun n : ℕ ↦
        (#{σ : Fin 3 → Equiv.Perm (Fin n) | permConductance σ < 1 / 12} : ℝ) / ((n ! : ℝ) ^ 3))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 6)
  rw [Filter.eventually_atTop]
  refine ⟨700, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact prob_permConductance_lt_le hn

end Lemma34Expansion

/-! ### Corollary 3.5 (`cor: diam`): `Φ(G') ≥ 1/12` implies `diam(G) = O(log n)` -/

section Corollary35Diam

/-- Positive conductance (`Φ(G') ≥ 1 / 12`) implies `permSimpleGraph σ` is connected for `n ≥ 1`. -/
theorem connected_of_permConductance_ge {n : ℕ} (hn : 1 ≤ n)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hΦ : 1 / 12 ≤ permConductance σ) :
    (permSimpleGraph σ).Connected := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_contra hnr
  let S : Finset (Fin n) := Finset.univ.filter fun w ↦ (permSimpleGraph σ).Reachable u w
  have huS : u ∈ S := mem_filter.mpr ⟨mem_univ _, Reachable.refl u⟩
  have hvS : v ∉ S := fun h ↦ hnr (mem_filter.mp h).2
  have hS_ne : S.Nonempty := ⟨u, huS⟩
  have hSc_ne : (Sᶜ : Finset (Fin n)).Nonempty := ⟨v, mem_compl.mpr hvS⟩
  have hno_cross : ∀ (T : Finset (Fin n)), (∀ a ∈ T, ∀ b ∈ Tᶜ, ¬ (permSimpleGraph σ).Adj a b) →
      #((permMultiGraph σ).interedges T Tᶜ) = 0 := by
    intro T hT
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Cslib.RotationMap.mem_interedges] at hp
    have hne : p.1 ≠ (permMultiGraph σ).neighbor p.1 p.2 := fun hEq ↦
      (mem_compl.mp hp.2) (hEq ▸ hp.1)
    have hadj : (permSimpleGraph σ).Adj p.1 ((permMultiGraph σ).neighbor p.1 p.2) :=
      permSimpleGraph_adj_of_neighbor σ hne
    exact hT p.1 hp.1 _ hp.2 hadj
  have hnoS : ∀ a ∈ S, ∀ b ∈ Sᶜ, ¬ (permSimpleGraph σ).Adj a b := fun a ha b hb hadj ↦
    (mem_compl.mp hb) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans hadj.reachable⟩)
  have hnoSc : ∀ a ∈ Sᶜ, ∀ b ∈ (Sᶜ : Finset (Fin n))ᶜ, ¬ (permSimpleGraph σ).Adj a b :=
    fun a ha b hb hadj ↦ hnoS b (by simpa using hb) a ha hadj.symm
  rcases le_total (2 * S.card) n with hle | hge
  · have hlb := permConductance_mul_six_le_interedges σ hle
    rw [hno_cross S hnoS, Nat.cast_zero] at hlb
    have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
    nlinarith
  · have hSc_le : 2 * (Sᶜ : Finset (Fin n)).card ≤ n := by
      rw [card_compl, Fintype.card_fin]; omega
    have hlb := permConductance_mul_six_le_interedges σ hSc_le
    rw [hno_cross Sᶜ hnoSc, Nat.cast_zero] at hlb
    have hpos : (0 : ℝ) < ((Sᶜ : Finset (Fin n)).card : ℝ) := by exact_mod_cast hSc_ne.card_pos
    nlinarith

/-- **Corollary 3.5 (`cor: diam`, part 1)**: if `Φ(G') ≥ 1 / 12` and `n ≥ 2`, then
`diam(G') ≤ 26 · log₂ n + 26`. -/
theorem diam_permSimpleGraph_le_of_conductance {n : ℕ} (hn : 2 ≤ n)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hΦ : 1 / 12 ≤ permConductance σ) :
    ((permSimpleGraph σ).diam : ℝ) ≤ 26 * Real.logb 2 (n : ℝ) + 26 := by
  classical
  have hconn := connected_of_permConductance_ge (by omega) hΦ
  let tStar : ℕ := 13 * (Nat.floor (Real.logb 2 (n : ℝ)) + 1)
  have hball_big : ∀ v : Fin n,
      n < 2 * (Finset.univ.filter fun u ↦ (permSimpleGraph σ).dist v u ≤ tStar).card := by
    intro v
    let B : ℕ → Finset (Fin n) := fun t ↦
      Finset.univ.filter fun u ↦ (permSimpleGraph σ).dist v u ≤ t
    have hB_mono : ∀ t, B t ⊆ B (t + 1) := fun t u hu ↦
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans (Nat.le_succ t)⟩
    have hB0 : 1 ≤ (B 0).card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    have hstep : ∀ t, 2 * (B t).card ≤ n →
        (13 / 12 : ℝ) * ((B t).card : ℝ) ≤ ((B (t + 1)).card : ℝ) := by
      intro t ht
      have hlb := permConductance_mul_six_le_interedges σ ht
      have hinj_rot : Function.Injective (permMultiGraph σ).rot :=
        (permMultiGraph σ).rot_involutive.injective
      have himg_sub : ((permMultiGraph σ).interedges (B t) (B t)ᶜ).image (permMultiGraph σ).rot ⊆
          (B (t + 1) \ B t) ×ˢ (Finset.univ : Finset (Fin 3 × Bool)) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        rw [Cslib.RotationMap.mem_interedges] at hp
        refine mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, mem_compl.mp hp.2⟩, mem_univ _⟩
        have hne : p.1 ≠ (permMultiGraph σ).neighbor p.1 p.2 := fun hEq ↦
          (mem_compl.mp hp.2) (hEq ▸ hp.1)
        have hadj : (permSimpleGraph σ).Adj p.1 ((permMultiGraph σ).neighbor p.1 p.2) :=
          permSimpleGraph_adj_of_neighbor σ hne
        have htri := simpleGraph_dist_triangle (hconn v p.1) hadj.reachable
        have h1 : (permSimpleGraph σ).dist p.1 ((permMultiGraph σ).neighbor p.1 p.2) ≤ 1 := by
          simpa using (permSimpleGraph σ).dist_le hadj.toWalk
        have hdt : (permSimpleGraph σ).dist v p.1 ≤ t := (mem_filter.mp hp.1).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change (permSimpleGraph σ).dist v ((permMultiGraph σ).neighbor p.1 p.2) ≤ t + 1
        omega
      have hub_nat : #((permMultiGraph σ).interedges (B t) (B t)ᶜ) ≤
          6 * (B (t + 1) \ B t).card := by
        calc #((permMultiGraph σ).interedges (B t) (B t)ᶜ)
            = (((permMultiGraph σ).interedges (B t) (B t)ᶜ).image (permMultiGraph σ).rot).card :=
              (card_image_of_injective _ hinj_rot).symm
          _ ≤ ((B (t + 1) \ B t) ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).card :=
              card_le_card himg_sub
          _ = (B (t + 1) \ B t).card * 6 := by
              rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          _ = 6 * (B (t + 1) \ B t).card := Nat.mul_comm _ _
      have hsdiff : (B (t + 1) \ B t).card + (B t).card = (B (t + 1)).card :=
        Finset.card_sdiff_add_card_eq_card (hB_mono t)
      have hub : (#((permMultiGraph σ).interedges (B t) (B t)ᶜ) : ℝ) ≤
          6 * (((B (t + 1)).card : ℝ) - ((B t).card : ℝ)) := by
        have hR : (#((permMultiGraph σ).interedges (B t) (B t)ᶜ) : ℝ) ≤
            6 * ((B (t + 1) \ B t).card : ℝ) := by exact_mod_cast hub_nat
        have hR2 : ((B (t + 1) \ B t).card : ℝ) + ((B t).card : ℝ) = ((B (t + 1)).card : ℝ) := by
          exact_mod_cast hsdiff
        linarith
      nlinarith [show (0 : ℝ) ≤ ((B t).card : ℝ) by positivity]
    by_contra hle_star
    push Not at hle_star
    change 2 * (B tStar).card ≤ n at hle_star
    have hgrow : ∀ t ≤ tStar, (13 / 12 : ℝ) ^ t ≤ ((B t).card : ℝ) := by
      intro t ht
      induction t with
      | zero => simpa using (by exact_mod_cast hB0 : (1 : ℝ) ≤ ((B 0).card : ℝ))
      | succ k ih =>
        have hle_k : 2 * (B k).card ≤ n := by
          have hsub : B k ⊆ B tStar := by
            intro x hx
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (by omega)⟩
          have := card_le_card hsub; omega
        calc (13 / 12 : ℝ) ^ (k + 1)
            = (13 / 12 : ℝ) * (13 / 12 : ℝ) ^ k := by rw [pow_succ, mul_comm]
          _ ≤ (13 / 12 : ℝ) * ((B k).card : ℝ) := by gcongr; exact ih (by omega)
          _ ≤ ((B (k + 1)).card : ℝ) := hstep k hle_k
    have hfinal := hgrow tStar le_rfl
    have h13 : (2 : ℝ) ≤ (13 / 12 : ℝ) ^ 13 := by norm_num
    have hpow_big : (n : ℝ) < (13 / 12 : ℝ) ^ tStar := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_lt : Real.logb 2 (n : ℝ) < (Nat.floor (Real.logb 2 (n : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2lt : (n : ℝ) < (2 : ℝ) ^ (Nat.floor (Real.logb 2 (n : ℝ)) + 1) := by
        have h1 : (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) <
            (2 : ℝ) ^ ((Nat.floor (Real.logb 2 (n : ℝ)) : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
        rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos] at h1
        have h2 : (2 : ℝ) ^ ((Nat.floor (Real.logb 2 (n : ℝ)) : ℝ) + 1) =
            (2 : ℝ) ^ (Nat.floor (Real.logb 2 (n : ℝ)) + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        linarith
      calc (n : ℝ) < (2 : ℝ) ^ (Nat.floor (Real.logb 2 (n : ℝ)) + 1) := h2lt
        _ ≤ ((13 / 12 : ℝ) ^ 13) ^ (Nat.floor (Real.logb 2 (n : ℝ)) + 1) :=
            pow_le_pow_left₀ (by norm_num) h13 _
        _ = (13 / 12 : ℝ) ^ tStar := by rw [← pow_mul]
    have hB_le_n : ((B tStar).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (card_le_univ (B tStar)).trans_eq (Fintype.card_fin n)
    linarith
  have hdist_le : ∀ u v : Fin n, (permSimpleGraph σ).dist u v ≤ 2 * tStar := by
    intro u v
    let Bu := Finset.univ.filter fun w ↦ (permSimpleGraph σ).dist u w ≤ tStar
    let Bv := Finset.univ.filter fun w ↦ (permSimpleGraph σ).dist v w ≤ tStar
    have hne_inter : (Bu ∩ Bv).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint Bu Bv := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hcard := card_union_of_disjoint hdisj
      have hle_n : (Bu ∪ Bv).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      have hu : n < 2 * Bu.card := hball_big u
      have hv : n < 2 * Bv.card := hball_big v
      omega
    obtain ⟨w, hw⟩ := hne_inter
    have hwu : (permSimpleGraph σ).dist u w ≤ tStar := (mem_filter.mp (mem_inter.mp hw).1).2
    have hwv : (permSimpleGraph σ).dist w v ≤ tStar := by
      rw [SimpleGraph.dist_comm]; exact (mem_filter.mp (mem_inter.mp hw).2).2
    exact (simpleGraph_dist_triangle (hconn u w) (hconn w v)).trans (by omega)
  have hdiam_nat : (permSimpleGraph σ).diam ≤ 2 * tStar := by
    rw [SimpleGraph.diam]
    have hed : (permSimpleGraph σ).ediam ≤ (2 * tStar : ℕ∞) := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
      exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp.le.trans (hdist_le u v))
    exact ENat.toNat_le_of_le_natCast hed
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hfl : (Nat.floor (Real.logb 2 (n : ℝ)) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Nat.floor_le hlog_nn
  have hcast : ((permSimpleGraph σ).diam : ℝ) ≤ 2 * (tStar : ℝ) := by exact_mod_cast hdiam_nat
  have htR : (tStar : ℝ) = 13 * ((Nat.floor (Real.logb 2 (n : ℝ)) : ℝ) + 1) := by
    dsimp only [tStar]; push_cast; ring
  linarith

/-- **Corollary 3.5 (`cor: diam`, part 2)**: if `Φ(G') ≥ 1 / 12` and `n ≥ 2`, then the high-girth
graph `G = highGirthGraph (permSimpleGraph σ) hconn r L` has `diam(G) ≤ 52 · log₂ n + 52`. -/
theorem diam_highGirthGraph_le_of_conductance {n : ℕ} (hn : 2 ≤ n)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hΦ : 1 / 12 ≤ permConductance σ)
    (r : Fin n) (L : ℕ) :
    ((highGirthGraph (permSimpleGraph σ)
      (connected_of_permConductance_ge (by omega) hΦ) r L).diam : ℝ) ≤
      52 * Real.logb 2 (n : ℝ) + 52 := by
  have h1 : ((highGirthGraph (permSimpleGraph σ)
      (connected_of_permConductance_ge (by omega) hΦ) r L).diam : ℝ) ≤
      2 * ((permSimpleGraph σ).diam : ℝ) := by
    exact_mod_cast highGirthGraph_diam_le (permSimpleGraph σ)
      (connected_of_permConductance_ge (by omega) hΦ) r L
  have h2 := diam_permSimpleGraph_le_of_conductance hn hΦ
  linarith

end Corollary35Diam

end Papers.arxiv_2401_09585
