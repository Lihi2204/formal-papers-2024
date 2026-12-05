module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Kaviani, Masoud Seddighin,
   AmirMohammad Shahrezaei, "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
   Valuations", arXiv:2407.05139, https://arxiv.org/abs/2407.05139. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05139.RestrictedP2Rules34
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 7 (`sec:8`) Final Step and Theorem `\label{thm8}` (`PQRAX`)

This module completes the formalization of Section 7 (`sec:8`) of Kaviani, Seddighin, and
Shahrezaei (`arXiv:2407.05139`):

* `PQRAXInv`: the full inductive invariant maintained across Update Rules 1–4 of algorithm `PQRAX`
  (Properties `\ref{prop42}` and `\ref{prop43}`, positivity on remaining agents, EFX among
  satisfied agents, no envy from satisfied agents toward remaining goods, and no strong envy from
  remaining agents toward satisfied agents).
* `pqraxInv_init`, `pqraxInv_step`, `pqraxInv_finalStep`: initialization from a positive-value
  basic feasible allocation, progress step increasing `pqraxPotential`, and Final Step when
  `|rem| = 1` (`main.tex:893-895`).
* **Theorem `\label{thm8}`** (`pqrax_isComplete_and_isEFX` and the unconditional
  `exists_complete_efx_of_restrictedAdditive_two_bounded`, `main.tex:896-901`): every instance
  (`n > 0`) with restricted additive `(2, ∞)`-bounded valuations admits a complete `EFX`
  allocation, proved unconditionally via `PQRAX` and Lemma `\label{lem:bfa}`.
* `restrictedAdditive_two_bounded_witness`: a concrete non-degenerate 3-agent, 4-good witness
  (every good relevant to 2 distinct agents, positive-value BFA forming a 3-cycle in `G_{0, A}`).
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

section PQRAXMain

variable {n m : ℕ}

/-- Full inductive invariant maintained by algorithm `PQRAX` (`main.tex:628-901`) on the remaining
agent set `rem` and current partial allocation `A`. -/
structure PQRAXInv (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : Prop where
  /-- At least one agent remains active until the Final Step. -/
  rem_nonempty : rem.Nonempty
  /-- Property `\ref{prop42}` on `rem`. -/
  prop42 : Property42 W rem A
  /-- Property `\ref{prop43}` on `rem`. -/
  prop43 : Property43 W rem A
  /-- Every remaining agent currently holds a bundle of strictly positive value. -/
  val_pos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k)
  /-- Already-satisfied agents satisfy the EFX condition pairwise among themselves. -/
  sat_efx : ∀ s₁ ∉ rem, ∀ s₂ ∉ rem, ∀ g ∈ A.bundle s₂,
    W.bundleVal s₁ (A.bundle s₂ \ {g}) ≤ W.bundleVal s₁ (A.bundle s₁)
  /-- No satisfied agent envies the entire pool of goods still available to remaining agents. -/
  sat_no_envy_rem : ∀ s ∉ rem, W.bundleVal s (remGoods rem A) ≤ W.bundleVal s (A.bundle s)
  /-- No remaining agent strongly envies any satisfied agent relative to their virtual value. -/
  rem_no_se_sat : ∀ k ∈ rem, ∀ s ∉ rem, ∀ g ∈ A.bundle s,
    W.bundleVal k (A.bundle s \ {g}) ≤ virtualValueOn W.toMonotoneValuation A rem k

/-- Initialization of `PQRAXInv` on `rem = Finset.univ` from a basic feasible allocation with
strictly positive bundle values (`main.tex:634-650`). -/
theorem pqraxInv_init {W : RestrictedAdditive n m} (hn : 0 < n) {A : BundleAllocation n m}
    (hBFA : IsBasicFeasibleAllocation W.toMonotoneValuation A)
    (hpos : ∀ k : Fin n, 0 < W.bundleVal k (A.bundle k)) :
    PQRAXInv W Finset.univ A := by
  have h42 : Property42 W Finset.univ A := by
    rw [property42_iff]
    intro k _
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (hBFA.card_eq_one k)
    have hwk : 0 < W.weight k g := by
      have hp := hpos k
      rwa [hg, AdditiveValuation.bundleVal_singleton] at hp
    by_cases hex : ∃ j : Fin n, j ≠ k ∧ 0 < W.weight j g
    · obtain ⟨j, hjk, hwj⟩ := hex
      refine ⟨j, Finset.mem_univ j, fun x hx => ?_⟩
      rw [hg, Finset.mem_singleton] at hx
      rw [hx]
      exact (mem_p2RelevantPair_ne hjk.symm).2 ⟨Finset.mem_univ g, hwk, hwj⟩
    · push Not at hex
      refine ⟨k, Finset.mem_univ k, fun x hx => ?_⟩
      rw [hg, Finset.mem_singleton] at hx
      rw [hx]
      refine mem_p2RelevantPair_self.2 ⟨Finset.mem_univ g, hwk, fun j _ hjk => ?_⟩
      exact le_antisymm (hex j hjk) (W.weight_nonneg j g)
  have h43 : Property43 W Finset.univ A := by
    rw [property43_iff]
    intro i _ k _ g hg
    obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 (hBFA.card_eq_one k)
    have hgg₀ : g = g₀ := by simpa [hg₀] using hg
    subst hgg₀
    have hemp : A.bundle k \ {g} = ∅ := by simp [hg₀]
    rw [hemp, AdditiveValuation.bundleVal_empty, virtualValueOn_eq_div]
    exact div_nonneg (W.isNormalized.val_nonneg i _) (rankOn_pos (Finset.mem_univ i)).le
  exact
    { rem_nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      prop42 := h42
      prop43 := h43
      val_pos := fun k _ => hpos k
      sat_efx := fun s₁ hs₁ => absurd (Finset.mem_univ s₁) hs₁
      sat_no_envy_rem := fun s hs => absurd (Finset.mem_univ s) hs
      rem_no_se_sat := fun _ _ s hs => absurd (Finset.mem_univ s) hs }

private theorem virtualValueOn_le_bundleVal {W : RestrictedAdditive n m}
    {rem : Finset (Fin n)} {A : BundleAllocation n m} {k : Fin n} (hk : k ∈ rem) :
    virtualValueOn W.toMonotoneValuation A rem k ≤ W.bundleVal k (A.bundle k) := by
  rw [virtualValueOn_eq_div, AdditiveValuation.toMonotoneValuation_val]
  exact div_le_self (W.isNormalized.val_nonneg k _) (one_le_rankOn hk)

/-- **Final Step** of `PQRAX` (`main.tex:893-895`): when `|rem| = 1`, allocating all remaining pool
goods `pool A` to the sole remaining agent produces a complete `EFX` allocation. -/
theorem pqraxInv_finalStep {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (inv : PQRAXInv W rem A) (hcard : rem.card = 1) :
    ∃ A' : BundleAllocation n m, A'.IsComplete ∧ W.toMonotoneValuation.IsEFX A' := by
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.1 hcard
  have haRem : a ∈ rem := haEq.symm ▸ Finset.mem_singleton_self a
  let A' := replaceBundle A a (A.bundle a ∪ pool A) (subset_refl _)
  have hcomp : A'.IsComplete := by
    rw [isComplete_iff_pool_eq_empty]
    ext g
    simp only [mem_pool, Finset.notMem_empty, iff_false]
    intro hall
    by_cases hgPool : g ∈ pool A
    · exact hall a (by rw [replaceBundle_self]; exact Finset.mem_union_right _ hgPool)
    · rw [mem_pool] at hgPool
      push Not at hgPool
      obtain ⟨j, hgj⟩ := hgPool
      by_cases hja : j = a
      · subst hja
        exact hall j (by rw [replaceBundle_self]; exact Finset.mem_union_left _ hgj)
      · exact hall j (by rw [replaceBundle_ne A _ _ hja]; exact hgj)
  have hremA : remGoods rem A = A.bundle a ∪ pool A := by
    ext g
    simp only [mem_remGoods, Finset.mem_union, mem_pool, haEq, Finset.mem_singleton]
    constructor
    · intro h
      by_cases hga : g ∈ A.bundle a
      · exact Or.inl hga
      · right
        intro j hgj
        by_cases hja : j = a
        · exact hga (hja ▸ hgj)
        · exact h j hja hgj
    · rintro (hga | hpool) s hsa hgs
      · exact hsa (A.eq_of_mem_bundle hgs hga)
      · exact hpool s hgs
  have hEFX : W.toMonotoneValuation.IsEFX A' := by
    intro x y g hg
    simp only [AdditiveValuation.toMonotoneValuation_val]
    by_cases hxa : x = a <;> by_cases hya : y = a
    · rw [hxa, hya]
      exact W.toMonotoneValuation.mono a Finset.sdiff_subset
    · have hyNot : y ∉ rem := by simp [haEq, hya]
      have hAy : A'.bundle y = A.bundle y := replaceBundle_ne A _ _ hya
      rw [hAy] at hg ⊢
      rw [hxa]
      calc W.bundleVal a (A.bundle y \ {g})
          ≤ virtualValueOn W.toMonotoneValuation A rem a := inv.rem_no_se_sat a haRem y hyNot g hg
        _ ≤ W.bundleVal a (A.bundle a) := virtualValueOn_le_bundleVal haRem
        _ ≤ W.bundleVal a (A.bundle a ∪ pool A) :=
            W.toMonotoneValuation.mono a Finset.subset_union_left
        _ = W.bundleVal a (A'.bundle a) := by rw [replaceBundle_self]
    · have hxNot : x ∉ rem := by simp [haEq, hxa]
      have hAx : A'.bundle x = A.bundle x := replaceBundle_ne A _ _ hxa
      rw [hAx, hya]
      calc W.bundleVal x (A'.bundle a \ {g})
          ≤ W.bundleVal x (A'.bundle a) := W.toMonotoneValuation.mono x Finset.sdiff_subset
        _ = W.bundleVal x (remGoods rem A) := by rw [replaceBundle_self, hremA]
        _ ≤ W.bundleVal x (A.bundle x) := inv.sat_no_envy_rem x hxNot
    · have hxNot : x ∉ rem := by simp [haEq, hxa]
      have hyNot : y ∉ rem := by simp [haEq, hya]
      have hAx : A'.bundle x = A.bundle x := replaceBundle_ne A _ _ hxa
      have hAy : A'.bundle y = A.bundle y := replaceBundle_ne A _ _ hya
      rw [hAy] at hg ⊢
      rw [hAx]
      exact inv.sat_efx x hxNot y hyNot g hg
  exact ⟨A', hcomp, hEFX⟩

/-- One progress step of `PQRAX` when `2 ≤ |rem|`: applying whichever of Update Rules 1–4 is
first applicable preserves `PQRAXInv` and strictly increases `pqraxPotential`. -/
theorem pqraxInv_step {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (inv : PQRAXInv W rem A) (hcard : 2 ≤ rem.card) :
    ∃ rem' : Finset (Fin n), ∃ A' : BundleAllocation n m,
      PQRAXInv W rem' A' ∧
      Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem' A') := by
  by_cases hR1 : Rule1Applicable W rem A
  · obtain ⟨i, hi, j, hj, hrank1, hsub, g, hgPool⟩ := rule1Applicable_iff.1 hR1
    have hgt : W.inherentVal (A.bundle i) < W.inherentVal (insert g (A.bundle i)) := by
      have hgNot : g ∉ A.bundle i := fun hgi =>
        Finset.disjoint_left.1 (disjoint_pool_bundle A i)
          (p2RelevantPair_subset W rem (pool A) i j hgPool) hgi
      rw [W.inherentVal_insert hgNot]
      have hgPos : 0 < W.inherent g := by
        have hwi := (weight_pos_of_mem_p2RelevantPair hgPool).1
        rwa [W.weight_eq_inherent_of_pos hwi] at hwi
      linarith
    obtain ⟨S, hSsub, hSgt, hSmin⟩ := exists_minimal_subset_inherentVal_gt W hgt
    have hSalloc : S ⊆ A.bundle i ∪ pool A := fun x hx => by
      rcases Finset.mem_insert.1 (hSsub hx) with rfl | hxi
      · exact Finset.mem_union_right _ (p2RelevantPair_subset W rem (pool A) i j hgPool)
      · exact Finset.mem_union_left _ hxi
    let A' := replaceBundle A i S hSalloc
    obtain ⟨h42', h43', hpos', hpot, hvv_ge⟩ :=
      rule1_preserves_invariants hP2 inv.prop42 inv.prop43 inv.val_pos hi hj hrank1 hsub hgPool
        hSsub hSgt hSmin
    have hout : ∀ s ∉ rem, A'.bundle s = A.bundle s := fun s hs =>
      replaceBundle_ne A S hSalloc fun hEq => hs (hEq ▸ hi)
    have hremEq : remGoods rem A' = remGoods rem A := remGoods_eq_of_outside_eq hout
    refine ⟨rem, A', ?_, hpot⟩
    exact
      { rem_nonempty := inv.rem_nonempty
        prop42 := h42'
        prop43 := h43'
        val_pos := hpos'
        sat_efx := fun s₁ hs₁ s₂ hs₂ g' hg' => by
          rw [hout s₂ hs₂] at hg' ⊢
          rw [hout s₁ hs₁]
          exact inv.sat_efx s₁ hs₁ s₂ hs₂ g' hg'
        sat_no_envy_rem := fun s hs => by
          rw [hout s hs, hremEq]
          exact inv.sat_no_envy_rem s hs
        rem_no_se_sat := fun k hk s hs g' hg' => by
          rw [hout s hs] at hg' ⊢
          exact (inv.rem_no_se_sat k hk s hs g' hg').trans (hvv_ge k hk) }
  · by_cases hR2 : Rule2Applicable W rem A
    · obtain ⟨i, hi, j, hj, hvv_le, hlt⟩ := exists_rule2_ordered_pair hR2
      obtain ⟨T, hTsub, hTgt, hTmin⟩ := exists_minimal_subset_inherentVal_gt W hlt
      let p := rankPathOn W.toMonotoneValuation A rem i
      have hpNe : p ≠ [] := rankPathOn_ne_nil hi
      have hpNodup : p.Nodup := (mem_simplePathsEndingAt.1 (rankPathOn_mem hi)).1
      have hTpool : T ⊆ pool A := hTsub.trans (p2RelevantPair_subset W rem (pool A) i j)
      let A' := shiftAlongPath A p hpNe hpNodup T hTpool
      obtain ⟨h42', h43', hpos', hpot, hvv_ge, hout⟩ :=
        rule2_preserves_invariants hP2 inv.prop42 inv.prop43 inv.val_pos hi hj hvv_le
          hTsub hTgt hTmin
      have hremEq : remGoods rem A' = remGoods rem A := remGoods_eq_of_outside_eq hout
      refine ⟨rem, A', ?_, hpot⟩
      exact
        { rem_nonempty := inv.rem_nonempty
          prop42 := h42'
          prop43 := h43'
          val_pos := hpos'
          sat_efx := fun s₁ hs₁ s₂ hs₂ g' hg' => by
            rw [hout s₂ hs₂] at hg' ⊢
            rw [hout s₁ hs₁]
            exact inv.sat_efx s₁ hs₁ s₂ hs₂ g' hg'
          sat_no_envy_rem := fun s hs => by
            rw [hout s hs, hremEq]
            exact inv.sat_no_envy_rem s hs
          rem_no_se_sat := fun k hk s hs g' hg' => by
            rw [hout s hs] at hg' ⊢
            exact (inv.rem_no_se_sat k hk s hs g' hg').trans (hvv_ge k hk) }
    · by_cases hR3 : Rule3Applicable W rem A
      · obtain ⟨i, hi, hzero⟩ := rule3Applicable_iff.1 hR3
        let rem' := rem.erase i
        let A' := applyRule3 W A i
        obtain ⟨h42', h43', hpos', hpot, hvv_eq, hout⟩ :=
          rule3_preserves_invariants hP2 inv.prop42 inv.prop43 inv.val_pos hi hzero
        obtain ⟨hi_no_envy, hothers_no_se⟩ :=
          rule3_no_strong_envy hP2 inv.prop42 inv.prop43 inv.val_pos hR2 hi hzero
        have hrem'_ne : rem'.Nonempty := Finset.card_pos.1 (by
          have h : rem'.card + 1 = rem.card := Finset.card_erase_add_one hi
          omega)
        have hval_i_le : W.bundleVal i (A.bundle i) ≤ W.bundleVal i (A'.bundle i) := by
          rw [applyRule3_bundle_self]
          split_ifs with hcmp
          · exact le_rfl
          · exact le_of_not_ge hcmp
        have hAi'_sub : A'.bundle i ⊆ remGoods rem A := by
          rw [applyRule3_bundle_self]
          split_ifs
          · exact bundle_subset_remGoods A hi
          · exact (relevantGoods_subset W.toMonotoneValuation (pool A) i).trans
              (pool_subset_remGoods rem A)
        refine ⟨rem', A', ?_, hpot⟩
        refine
          { rem_nonempty := hrem'_ne
            prop42 := h42'
            prop43 := h43'
            val_pos := hpos'
            sat_efx := fun s₁ hs₁ s₂ hs₂ g hg => ?_
            sat_no_envy_rem := fun s hs => ?_
            rem_no_se_sat := fun k hk s hs g hg => ?_ }
        · by_cases h1 : s₁ = i <;> by_cases h2 : s₂ = i
          · rw [h1, h2]
            exact W.toMonotoneValuation.mono i Finset.sdiff_subset
          · have hs₂Rem : s₂ ∉ rem := fun h => hs₂ (Finset.mem_erase.2 ⟨h2, h⟩)
            rw [hout s₂ hs₂Rem] at hg ⊢
            rw [h1]
            calc W.bundleVal i (A.bundle s₂ \ {g})
                ≤ virtualValueOn W.toMonotoneValuation A rem i :=
                  inv.rem_no_se_sat i hi s₂ hs₂Rem g hg
              _ ≤ W.bundleVal i (A.bundle i) := virtualValueOn_le_bundleVal hi
              _ ≤ W.bundleVal i (A'.bundle i) := hval_i_le
          · have hs₁Rem : s₁ ∉ rem := fun h => hs₁ (Finset.mem_erase.2 ⟨h1, h⟩)
            rw [hout s₁ hs₁Rem, h2]
            calc W.bundleVal s₁ (A'.bundle i \ {g})
                ≤ W.bundleVal s₁ (A'.bundle i) :=
                  W.toMonotoneValuation.mono s₁ Finset.sdiff_subset
              _ ≤ W.bundleVal s₁ (remGoods rem A) := W.toMonotoneValuation.mono s₁ hAi'_sub
              _ ≤ W.bundleVal s₁ (A.bundle s₁) := inv.sat_no_envy_rem s₁ hs₁Rem
          · have hs₁Rem : s₁ ∉ rem := fun h => hs₁ (Finset.mem_erase.2 ⟨h1, h⟩)
            have hs₂Rem : s₂ ∉ rem := fun h => hs₂ (Finset.mem_erase.2 ⟨h2, h⟩)
            rw [hout s₂ hs₂Rem] at hg ⊢
            rw [hout s₁ hs₁Rem]
            exact inv.sat_efx s₁ hs₁Rem s₂ hs₂Rem g hg
        · by_cases hsi : s = i
          · subst hsi; exact hi_no_envy
          · have hsRem : s ∉ rem := fun h => hs (Finset.mem_erase.2 ⟨hsi, h⟩)
            rw [hout s hsRem]
            exact (W.toMonotoneValuation.mono s (remGoods_erase_subset hout)).trans
              (inv.sat_no_envy_rem s hsRem)
        · by_cases hsi : s = i
          · subst hsi; exact hothers_no_se k hk g hg
          · have hsRem : s ∉ rem := fun h => hs (Finset.mem_erase.2 ⟨hsi, h⟩)
            rw [hout s hsRem] at hg ⊢
            rw [hvv_eq k hk]
            exact inv.rem_no_se_sat k (Finset.mem_of_mem_erase hk) s hsRem g hg
      · -- Update Rule 4
        obtain ⟨σ, hσ_out, hσ_mem, hσ_edge, hσ_pair⟩ :=
          posEnvyGraph_disjoint_cycles hP2 inv.prop42 hR3
        obtain ⟨u, hu⟩ := inv.rem_nonempty
        set i := rootOn W.toMonotoneValuation A rem u
        have hi : i ∈ rem := rootOn_mem hu
        have hrank1 : rankOn W.toMonotoneValuation A rem i = 1 :=
          rankOn_rootOn_eq_one W.isNormalized (inv.prop42.noCycleWeightGtOneOn inv.val_pos) hu
        let rem' := rem.erase i
        let A' := applyRule4 W A σ i
        obtain ⟨h42', h43', hpos', hpot, hvv_ge, hout⟩ :=
          rule4_preserves_invariants hP2 inv.prop42 inv.prop43 inv.val_pos
            hσ_out hσ_mem hσ_edge hσ_pair hi
        obtain ⟨hi_no_envy, hothers_no_se⟩ :=
          rule4_no_strong_envy hP2 inv.prop42 inv.prop43 inv.val_pos hR1 hR2
            hσ_out hσ_mem hσ_edge hσ_pair hi hrank1
        have hrem'_ne : rem'.Nonempty := Finset.card_pos.1 (by
          have h : rem'.card + 1 = rem.card := Finset.card_erase_add_one hi
          omega)
        have hval_i_le : W.bundleVal i (A.bundle i) ≤ W.bundleVal i (A'.bundle i) := by
          rw [applyRule4_bundle_self]
          split_ifs with hcmp
          · exact W.toMonotoneValuation.mono i Finset.subset_union_left
          · exact (W.toMonotoneValuation.mono i Finset.subset_union_left).trans (le_of_not_ge hcmp)
        have hAi'_sub : A'.bundle i ⊆ remGoods rem A := by
          rw [applyRule4_bundle_self]
          split_ifs
          · exact Finset.union_subset (bundle_subset_remGoods A hi)
              ((relevantGoods_subset W.toMonotoneValuation (pool A) i).trans
                (pool_subset_remGoods rem A))
          · exact bundle_subset_remGoods A (hσ_mem i hi).1
        refine ⟨rem', A', ?_, hpot⟩
        refine
          { rem_nonempty := hrem'_ne
            prop42 := h42'
            prop43 := h43'
            val_pos := hpos'
            sat_efx := fun s₁ hs₁ s₂ hs₂ g hg => ?_
            sat_no_envy_rem := fun s hs => ?_
            rem_no_se_sat := fun k hk s hs g hg => ?_ }
        · by_cases h1 : s₁ = i <;> by_cases h2 : s₂ = i
          · rw [h1, h2]
            exact W.toMonotoneValuation.mono i Finset.sdiff_subset
          · have hs₂Rem : s₂ ∉ rem := fun h => hs₂ (Finset.mem_erase.2 ⟨h2, h⟩)
            rw [hout s₂ hs₂Rem] at hg ⊢
            rw [h1]
            calc W.bundleVal i (A.bundle s₂ \ {g})
                ≤ virtualValueOn W.toMonotoneValuation A rem i :=
                  inv.rem_no_se_sat i hi s₂ hs₂Rem g hg
              _ ≤ W.bundleVal i (A.bundle i) := virtualValueOn_le_bundleVal hi
              _ ≤ W.bundleVal i (A'.bundle i) := hval_i_le
          · have hs₁Rem : s₁ ∉ rem := fun h => hs₁ (Finset.mem_erase.2 ⟨h1, h⟩)
            rw [hout s₁ hs₁Rem, h2]
            calc W.bundleVal s₁ (A'.bundle i \ {g})
                ≤ W.bundleVal s₁ (A'.bundle i) :=
                  W.toMonotoneValuation.mono s₁ Finset.sdiff_subset
              _ ≤ W.bundleVal s₁ (remGoods rem A) := W.toMonotoneValuation.mono s₁ hAi'_sub
              _ ≤ W.bundleVal s₁ (A.bundle s₁) := inv.sat_no_envy_rem s₁ hs₁Rem
          · have hs₁Rem : s₁ ∉ rem := fun h => hs₁ (Finset.mem_erase.2 ⟨h1, h⟩)
            have hs₂Rem : s₂ ∉ rem := fun h => hs₂ (Finset.mem_erase.2 ⟨h2, h⟩)
            rw [hout s₂ hs₂Rem] at hg ⊢
            rw [hout s₁ hs₁Rem]
            exact inv.sat_efx s₁ hs₁Rem s₂ hs₂Rem g hg
        · by_cases hsi : s = i
          · subst hsi; exact hi_no_envy
          · have hsRem : s ∉ rem := fun h => hs (Finset.mem_erase.2 ⟨hsi, h⟩)
            rw [hout s hsRem]
            exact (W.toMonotoneValuation.mono s (remGoods_erase_subset hout)).trans
              (inv.sat_no_envy_rem s hsRem)
        · by_cases hsi : s = i
          · subst hsi; exact hothers_no_se k hk g hg
          · have hsRem : s ∉ rem := fun h => hs (Finset.mem_erase.2 ⟨hsi, h⟩)
            rw [hout s hsRem] at hg ⊢
            exact (inv.rem_no_se_sat k (Finset.mem_of_mem_erase hk) s hsRem g hg).trans
              (hvv_ge k hk)

/-- **Theorem `\label{thm8}`** (`main.tex:896-901`, `PQRAX` phase from a positive-value basic
feasible allocation): starting from a positive-value basic feasible allocation of a restricted
additive `(2, ∞)`-bounded valuation, `PQRAX` terminates in finitely many steps and returns a
complete `EFX` allocation. -/
theorem pqrax_isComplete_and_isEFX {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) (hn : 0 < n)
    {A : BundleAllocation n m} (hBFA : IsBasicFeasibleAllocation W.toMonotoneValuation A)
    (hpos : ∀ k : Fin n, 0 < W.bundleVal k (A.bundle k)) :
    ∃ A' : BundleAllocation n m, A'.IsComplete ∧ W.toMonotoneValuation.IsEFX A' := by
  have : Finite (BundleAllocation n m) :=
    Finite.of_injective (fun B : BundleAllocation n m => B.bundle) fun B₁ B₂ h => by
      cases B₁; cases B₂; simp only at h; subst h; rfl
  let stepRel : (Finset (Fin n) × BundleAllocation n m) →
      (Finset (Fin n) × BundleAllocation n m) → Prop :=
    fun s' s => Prod.Lex (· < ·) (· < ·) (pqraxPotential W s.1 s.2) (pqraxPotential W s'.1 s'.2)
  have : IsTrans _ stepRel := ⟨fun _ _ _ h1 h2 => Prod.Lex.trans h2 h1⟩
  have : Std.Irrefl stepRel := ⟨fun s h => by
    have hne : ∀ {p : ℕ × ℝ}, ¬ Prod.Lex (· < ·) (· < ·) p p := by
      rintro ⟨a, b⟩ hlex
      cases hlex with
      | left _ _ hlt => exact lt_irrefl _ hlt
      | right _ hlt => exact lt_irrefl _ hlt
    exact hne h⟩
  have hwf : WellFounded stepRel := Finite.wellFounded_of_trans_of_irrefl stepRel
  have hrun : ∀ s : Finset (Fin n) × BundleAllocation n m, PQRAXInv W s.1 s.2 →
      ∃ A' : BundleAllocation n m, A'.IsComplete ∧ W.toMonotoneValuation.IsEFX A' := by
    intro s
    induction s using hwf.induction with
    | h s ih =>
      rcases s with ⟨rem, B⟩
      intro inv
      have hge1 : 1 ≤ rem.card := Finset.card_pos.2 inv.rem_nonempty
      by_cases h1 : rem.card = 1
      · exact pqraxInv_finalStep inv h1
      · have hge2 : 2 ≤ rem.card := by omega
        obtain ⟨rem', B', inv', hpot⟩ := pqraxInv_step hP2 inv hge2
        exact ih (rem', B') hpot inv'
  exact hrun (Finset.univ, A) (pqraxInv_init hn hBFA hpos)

end PQRAXMain

/-- **Theorem `\label{thm8}`** (`main.tex:896-901`, unconditional existence): every fair division
instance with `n > 0` agents and restricted additive `(2, ∞)`-bounded valuations admits a complete
`EFX` allocation (combining `PQRAX` with Lemma `\label{lem:bfa}` via strong induction on `n`). -/
theorem exists_complete_efx_of_restrictedAdditive_two_bounded {n m : ℕ}
    (hn : 0 < n) (W : RestrictedAdditive n m)
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ W.toMonotoneValuation.IsEFX A := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
  by_cases hmn : m < n
  · exact exists_complete_efx_of_lt W.toMonotoneValuation W.isNormalized hmn
  · have hnm : n ≤ m := not_lt.1 hmn
    obtain ⟨A, hBFA⟩ := exists_basicFeasibleAllocation W.toMonotoneValuation hnm
    by_cases hall : ∀ k : Fin n, 0 < W.bundleVal k (A.bundle k)
    · exact pqrax_isComplete_and_isEFX hP2 hn hBFA hall
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hzero : W.toMonotoneValuation.val i₀ (A.bundle i₀) = 0 :=
        le_antisymm hi₀ (W.isNormalized.val_nonneg i₀ _)
      obtain ⟨n', m', eN, eM, hn'lt, hm'zero, hlift⟩ :=
        bfa_zero_val_reduction W.isNormalized W.isStrictlyMonotoneRelevant hBFA hzero
      have hY' : ∃ Y' : BundleAllocation n' m', Y'.IsComplete ∧
          (inducedMonotoneValuation W.toMonotoneValuation eN eM).IsEFX Y' := by
        by_cases hn'0 : n' = 0
        · subst hn'0
          have hm'0 : m' = 0 := hm'zero rfl
          subst hm'0
          exact ⟨{ bundle := fun i => Fin.elim0 i
                   pairwiseDisjoint := fun i => Fin.elim0 i },
            fun g => Fin.elim0 g, fun i => Fin.elim0 i⟩
        · have hn'pos : 0 < n' := Nat.pos_of_ne_zero hn'0
          let W' := inducedRestrictedAdditive W eN eM
          have hP2' : IsPQBounded W'.toMonotoneValuation 2 ⊤ := by
            rw [inducedRestrictedAdditive_toMonotoneValuation]
            exact isPQBounded_inducedMonotoneValuation hP2 eN eM
          obtain ⟨Y', hcomp', hEFX'⟩ := ih n' hn'lt hn'pos W' hP2'
          rw [inducedRestrictedAdditive_toMonotoneValuation] at hEFX'
          exact ⟨Y', hcomp', hEFX'⟩
      obtain ⟨Y', hcomp', hEFX'⟩ := hY'
      obtain ⟨Y, hcomp, _, hEFX, _⟩ := hlift 1 zero_le_one Y'
      refine ⟨Y, hcomp hcomp', ?_⟩
      rw [← isApproxEFX_one_iff_isEFX] at hEFX' ⊢
      exact hEFX hEFX'

/-! ### Non-degenerate joint non-vacuity witness -/

/-- Non-degenerate 3-agent, 4-good witness demonstrating joint satisfiability of all hypotheses of
Theorem `\label{thm8}` (`pqrax_isComplete_and_isEFX`, `posEnvyGraph_disjoint_cycles`, and
`exists_complete_efx_of_restrictedAdditive_two_bounded`): every good has a distinct positive
inherent value (`10, 6, 4, 3`) and is relevant to `2` distinct agents (tight `(2, ∞)`-boundedness),
and the positive-value basic feasible allocation forms a directed 3-cycle `0 → 2 → 1 → 0` in
`G_{0, A}`. -/
theorem restrictedAdditive_two_bounded_witness :
    ∃ (W : RestrictedAdditive 3 4) (A : BundleAllocation 3 4),
      IsPQBounded W.toMonotoneValuation 2 ⊤ ∧
      (∀ g : Fin 4, ∃ i j : Fin 3, i ≠ j ∧
        IsRelevant W.toMonotoneValuation i g ∧ IsRelevant W.toMonotoneValuation j g) ∧
      IsBasicFeasibleAllocation W.toMonotoneValuation A ∧
      (∀ k : Fin 3, 0 < W.bundleVal k (A.bundle k)) ∧
      IsPosEnvyEdge W.toMonotoneValuation A 0 2 ∧
      IsPosEnvyEdge W.toMonotoneValuation A 2 1 ∧
      IsPosEnvyEdge W.toMonotoneValuation A 1 0 := by
  let inh : Fin 4 → ℝ := ![10, 6, 4, 3]
  let wt : Fin 3 → Fin 4 → ℝ :=
    ![![10, 0, 4, 3],
      ![10, 6, 0, 3],
      ![0, 6, 4, 0]]
  let W : RestrictedAdditive 3 4 :=
    { weight := wt
      weight_nonneg := fun i g => by fin_cases i <;> fin_cases g <;> norm_num [wt]
      inherent := inh
      inherent_nonneg := fun g => by fin_cases g <;> norm_num [inh]
      weight_eq_zero_or_inherent := fun i g => by
        fin_cases i <;> fin_cases g <;> simp [wt, inh] }
  let A : BundleAllocation 3 4 :=
    { bundle := fun i => match i with | 0 => {0} | 1 => {1} | 2 => {2}
      pairwiseDisjoint := fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hrel_pair : ∀ g : Fin 4, ∃ i j : Fin 3, i ≠ j ∧
      IsRelevant W.toMonotoneValuation i g ∧ IsRelevant W.toMonotoneValuation j g := by
    intro g
    fin_cases g
    · exact ⟨0, 1, by decide,
        (W.isRelevant_iff 0 0).2 (by change 0 < wt 0 0; norm_num [wt]),
        (W.isRelevant_iff 1 0).2 (by change 0 < wt 1 0; norm_num [wt])⟩
    · exact ⟨1, 2, by decide,
        (W.isRelevant_iff 1 1).2 (by change 0 < wt 1 1; norm_num [wt]),
        (W.isRelevant_iff 2 1).2 (by change 0 < wt 2 1; norm_num [wt])⟩
    · exact ⟨0, 2, by decide,
        (W.isRelevant_iff 0 2).2 (by change 0 < wt 0 2; norm_num [wt]),
        (W.isRelevant_iff 2 2).2 (by change 0 < wt 2 2; norm_num [wt])⟩
    · exact ⟨0, 1, by decide,
        (W.isRelevant_iff 0 3).2 (by change 0 < wt 0 3; norm_num [wt]),
        (W.isRelevant_iff 1 3).2 (by change 0 < wt 1 3; norm_num [wt])⟩
  have hPQ : IsPQBounded W.toMonotoneValuation 2 ⊤ := by
    refine ⟨fun g S hS => ?_, fun _ _ _ _ _ => le_top⟩
    have hle : S.card ≤ 2 := by
      have hnot_all : ∃ k : Fin 3, k ∉ S := by
        fin_cases g
        · refine ⟨2, fun h2 => ?_⟩
          have hw := (W.isRelevant_iff 2 0).1 (hS 2 h2)
          change 0 < wt 2 0 at hw; norm_num [wt] at hw
        · refine ⟨0, fun h0 => ?_⟩
          have hw := (W.isRelevant_iff 0 1).1 (hS 0 h0)
          change 0 < wt 0 1 at hw; norm_num [wt] at hw
        · refine ⟨1, fun h1 => ?_⟩
          have hw := (W.isRelevant_iff 1 2).1 (hS 1 h1)
          change 0 < wt 1 2 at hw; norm_num [wt] at hw
        · refine ⟨2, fun h2 => ?_⟩
          have hw := (W.isRelevant_iff 2 3).1 (hS 2 h2)
          change 0 < wt 2 3 at hw; norm_num [wt] at hw
      obtain ⟨k, hk⟩ := hnot_all
      have hsub : S ⊆ Finset.univ.erase k := fun x hx =>
        Finset.mem_erase.2 ⟨fun hEq => hk (hEq ▸ hx), Finset.mem_univ x⟩
      calc S.card ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
        _ = 2 := by simp
    exact_mod_cast hle
  have hBFA : IsBasicFeasibleAllocation W.toMonotoneValuation A := by
    refine ⟨fun i => by fin_cases i <;> simp [A], fun B hB => ?_⟩
    have hAprod : ∏ i : Fin 3, W.toMonotoneValuation.val i (A.bundle i) = 240 := by
      rw [Fin.prod_univ_three]
      simp only [A, W, AdditiveValuation.toMonotoneValuation_val,
        AdditiveValuation.bundleVal_singleton, wt]
      norm_num
    rw [hAprod]
    choose f hf using fun i : Fin 3 => Finset.card_eq_one.1 (hB i)
    have hfinj : Function.Injective f := by
      intro i j hEq
      by_contra hne
      exact Finset.disjoint_left.1 (B.pairwiseDisjoint hne)
        (by rw [hf i]; exact Finset.mem_singleton_self _)
        (by rw [hf j, hEq]; exact Finset.mem_singleton_self _)
    have hle_inh : ∏ i : Fin 3, W.toMonotoneValuation.val i (B.bundle i) ≤
        ∏ i : Fin 3, inh (f i) := by
      refine Finset.prod_le_prod₀ (fun i _ => W.isNormalized.val_nonneg i _) fun i _ => ?_
      rw [hf i, AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.bundleVal_singleton]
      exact W.weight_le_inherent i (f i)
    let img : Finset (Fin 4) := Finset.univ.image f
    have himg_card : img.card = 3 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hcomp_card : (Finset.univ \ img).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ img)
      simp only [Finset.card_univ, Fintype.card_fin, himg_card] at h
      omega
    obtain ⟨g0, hg0⟩ := Finset.card_eq_one.1 hcomp_card
    have hprod_split : (∏ g ∈ img, inh g) * inh g0 = 720 := by
      have hdisj : Disjoint img {g0} := by
        rw [← hg0]
        exact Finset.disjoint_sdiff
      have hunion : img ∪ {g0} = Finset.univ := by
        rw [← hg0]
        exact Finset.union_sdiff_of_subset (Finset.subset_univ img)
      calc (∏ g ∈ img, inh g) * inh g0
          = (∏ g ∈ img, inh g) * (∏ g ∈ ({g0} : Finset (Fin 4)), inh g) := by simp
        _ = ∏ g ∈ img ∪ {g0}, inh g := (Finset.prod_union hdisj).symm
        _ = ∏ g : Fin 4, inh g := by rw [hunion]
        _ = 720 := by rw [Fin.prod_univ_four]; norm_num [inh]
    have himg_prod : ∏ i : Fin 3, inh (f i) = ∏ g ∈ img, inh g :=
      (Finset.prod_image fun _ _ _ _ h => hfinj h).symm
    have hg0_ge : (3 : ℝ) ≤ inh g0 := by fin_cases g0 <;> norm_num [inh]
    have hprod_nn : 0 ≤ ∏ g ∈ img, inh g := Finset.prod_nonneg fun g _ => W.inherent_nonneg g
    have hle240 : ∏ g ∈ img, inh g ≤ 240 := by nlinarith
    exact hle_inh.trans (himg_prod.symm ▸ hle240)
  have hpos : ∀ k : Fin 3, 0 < W.bundleVal k (A.bundle k) := fun k => by
    fin_cases k <;> simp only [A, W, AdditiveValuation.bundleVal_singleton, wt] <;> norm_num
  have he02 : IsPosEnvyEdge W.toMonotoneValuation A 0 2 :=
    ⟨by decide, by
      simp only [A, W, AdditiveValuation.toMonotoneValuation_val,
        AdditiveValuation.bundleVal_singleton, wt]
      norm_num⟩
  have he21 : IsPosEnvyEdge W.toMonotoneValuation A 2 1 :=
    ⟨by decide, by
      simp only [A, W, AdditiveValuation.toMonotoneValuation_val,
        AdditiveValuation.bundleVal_singleton, wt]
      norm_num⟩
  have he10 : IsPosEnvyEdge W.toMonotoneValuation A 1 0 :=
    ⟨by decide, by
      simp only [A, W, AdditiveValuation.toMonotoneValuation_val,
        AdditiveValuation.bundleVal_singleton, wt]
      norm_num⟩
  exact ⟨W, A, hPQ, hrel_pair, hBFA, hpos, he02, he21, he10⟩

end Papers.arxiv_2407_05139
