module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.Defs
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import Papers.arxiv_2409_01963.MMSAndEFX
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ensuring `2/3`-MMS and EFX with Little Charity

This module formalizes Section 5.1 (`main.tex:681-709`) of Hannaneh Akrami and Nidhi Rathi,
*Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`), including a
complete self-contained proof of Theorem `thm:charity` (Chaudhury, Kavitha, Mehlhorn, and
Sgouritsa 2021) under standard Lean axioms.

## Main results

* `Papers.arxiv_2409_01963.exists_charity_efx_of_isEFX`: Theorem `thm:charity`
  (`main.tex:684-693`, Chaudhury et al. 2021) — given any partial `EFX` allocation `Y`, there
  exists a partial `EFX` allocation `X` such that: (1) `X` is `1 / (2 - |P(X)| / n)`-`MMS`,
  (2) `v_i(X_i) ≥ v_i(Y_i)` for all `i`, (3) `v_i(X_i) ≥ v_i(P(X))` for all `i`, and
  (4) `|P(X)| < s`, where `s` is the number of sources in the envy-graph `G_X`.
* `Papers.arxiv_2409_01963.exists_efx_max_two_thirds_charity_mms`: Theorem `thm:efx+MMS-2`
  (`main.tex:697-709`) — there exists a partial `EFX` allocation `X` that is
  `max (2/3) (1 / (2 - |P(X)| / n))`-`MMS`, satisfies `v_i(X_i) ≥ v_i(P(X))` for all `i`, and
  leaves fewer than `s` goods unallocated.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section PotentialAndCycle

private noncomputable def charityAllSums {n m : ℕ} (W : AdditiveValuation n m ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Fin n → Finset (Fin m))).image fun B =>
    ∑ a : Fin n, W.bundleVal a (B a)

private noncomputable def charityDeficit {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (X : BundleAllocation n m) : ℕ := by
  classical
  exact ((charityAllSums W).filter fun s => (∑ a : Fin n, W.bundleVal a (X.bundle a)) < s).card

private theorem charityDeficit_le_of_le {n m : ℕ} (W : AdditiveValuation n m ℝ)
    {X Y : BundleAllocation n m}
    (hle : ∑ a : Fin n, W.bundleVal a (X.bundle a) ≤ ∑ a : Fin n, W.bundleVal a (Y.bundle a)) :
    charityDeficit W Y ≤ charityDeficit W X := by
  classical
  refine Finset.card_le_card fun s hs => ?_
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hmem, lt_of_le_of_lt hle hlt⟩

private theorem charityDeficit_lt_of_lt {n m : ℕ} (W : AdditiveValuation n m ℝ)
    {X Y : BundleAllocation n m}
    (hlt : ∑ a : Fin n, W.bundleVal a (X.bundle a) < ∑ a : Fin n, W.bundleVal a (Y.bundle a)) :
    charityDeficit W Y < charityDeficit W X := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun s hs => ?_, fun hEq => ?_⟩)
  · obtain ⟨hmem, hs⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hmem, lt_trans hlt hs⟩
  · have hmemY : (∑ a : Fin n, W.bundleVal a (Y.bundle a)) ∈ charityAllSums W :=
      Finset.mem_image.2 ⟨Y.bundle, Finset.mem_univ _, rfl⟩
    have hmemX : (∑ a : Fin n, W.bundleVal a (Y.bundle a)) ∈
        (charityAllSums W).filter fun s => (∑ a : Fin n, W.bundleVal a (X.bundle a)) < s :=
      Finset.mem_filter.2 ⟨hmemY, hlt⟩
    rw [← hEq] at hmemX
    exact lt_irrefl _ (Finset.mem_filter.1 hmemX).2

/-- Given any predecessor function `pred : Fin n → Fin n` (`0 < n`), extracts a nonempty directed
cycle `O : Finset (Fin n)` and a permutation `σ : Equiv.Perm (Fin n)` fixing `Oᶜ` and mapping
`O` to `O` with `pred (σ x) = x` for every `x ∈ O`. Handles both `1`-cycles and longer cycles. -/
private theorem exists_cycle_perm_of_pred {n : ℕ} (hn : 0 < n) (pred : Fin n → Fin n) :
    ∃ (O : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      O.Nonempty ∧
      (∀ x ∈ O, σ x ∈ O ∧ pred (σ x) = x) ∧
      (∀ x ∉ O, σ x = x) := by
  classical
  let j₀ : Fin n := pred^[n] ⟨0, hn⟩
  let O : Finset (Fin n) := (Finset.range n).image fun k => pred^[k] j₀
  have hj₀O : j₀ ∈ O := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩
  have hper : j₀ ∈ Function.periodicPts pred :=
    (Cslib.FunctionalGraph.iterate_mem_periodicPts_iff pred ⟨0, hn⟩ n).2
      ((Cslib.FunctionalGraph.transientDepth_lt_card pred ⟨0, hn⟩).le.trans_eq (Fintype.card_fin n))
  let p := Function.minimalPeriod pred j₀
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hp_le : p ≤ n := by
    simpa only [Fintype.card_fin] using Function.minimalPeriod_le_card (f := pred) (x := j₀)
  have hO_closed : ∀ y ∈ O, pred y ∈ O := by
    rintro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    rw [← Function.iterate_succ_apply' pred, ← Function.iterate_mod_minimalPeriod_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 ((Nat.mod_lt _ hp_pos).trans_le hp_le))
  have hO_per : ∀ y ∈ O, pred^[p] y = y := by
    rintro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    have hfp : pred^[p] j₀ = j₀ := Function.iterate_minimalPeriod (f := pred) (x := j₀)
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfp]
  let g (y : Fin n) : Fin n := if y ∈ O then pred y else y
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ hy
    dsimp only [g] at hy
    by_cases h₁ : y₁ ∈ O <;> by_cases h₂ : y₂ ∈ O
    · rw [ite_eq_left h₁, ite_eq_left h₂] at hy
      have hp1 : (p - 1).succ = p := by omega
      have hleft : ∀ y ∈ O, pred^[p - 1] (pred y) = y := fun y hyO => by
        rw [← Function.iterate_succ_apply pred, hp1]
        exact hO_per y hyO
      rw [← hleft y₁ h₁, hy, hleft y₂ h₂]
    · rw [ite_eq_left h₁, ite_eq_right h₂] at hy
      exact absurd (hy ▸ hO_closed y₁ h₁) h₂
    · rw [ite_eq_right h₁, ite_eq_left h₂] at hy
      exact absurd (hy.symm ▸ hO_closed y₂ h₂) h₁
    · rwa [ite_eq_right h₁, ite_eq_right h₂] at hy
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
  let σ : Equiv.Perm (Fin n) := τ.symm
  have hτ_apply : ∀ y : Fin n, τ y = if y ∈ O then pred y else y := fun _ => rfl
  refine ⟨O, σ, ⟨j₀, hj₀O⟩, ?_, ?_⟩
  · intro x hx
    have hτsx : (if σ x ∈ O then pred (σ x) else σ x) = x := by
      simpa only [hτ_apply] using τ.apply_symm_apply x
    by_cases hsx : σ x ∈ O
    · rw [ite_eq_left hsx] at hτsx
      exact ⟨hsx, hτsx⟩
    · rw [ite_eq_right hsx] at hτsx
      exact absurd (hτsx.symm ▸ hx) hsx
  · intro x hx
    have hτx : τ x = x := by rw [hτ_apply, ite_eq_right hx]
    calc
      σ x = τ.symm x := rfl
      _ = τ.symm (τ x) := by rw [hτx]
      _ = x := τ.symm_apply_apply x

end PotentialAndCycle

section CharityMMSBound

private theorem bundleVal_le_two_mul_of_efx_card_ge_two {n m : ℕ}
    {W : AdditiveValuation n m ℝ} {X : BundleAllocation n m} (hEFX : IsEFX W X)
    (i j : Fin n) (hcard : 2 ≤ (X.bundle j).card) :
    W.bundleVal i (X.bundle j) ≤ 2 * W.bundleVal i (X.bundle i) := by
  have hne : (X.bundle j).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (X.bundle j) (W.weight i) hne
  have hsum_ge : ((X.bundle j).card : ℝ) * W.weight i g₀ ≤ W.bundleVal i (X.bundle j) := by
    calc
      ((X.bundle j).card : ℝ) * W.weight i g₀ = ∑ _g ∈ X.bundle j, W.weight i g₀ := by simp
      _ ≤ ∑ g ∈ X.bundle j, W.weight i g := Finset.sum_le_sum fun g hg => hmin g hg
  have h2_le : (2 : ℝ) ≤ (X.bundle j).card := by exact_mod_cast hcard
  have h2w : 2 * W.weight i g₀ ≤ W.bundleVal i (X.bundle j) :=
    (mul_le_mul_of_nonneg_right h2_le (W.weight_nonneg i g₀)).trans hsum_ge
  have hefx : W.bundleVal i (X.bundle j \ {g₀}) ≤ W.bundleVal i (X.bundle i) := hEFX i j g₀ hg₀
  have hsplit := W.bundleVal_sdiff_singleton_add (i := i) hg₀
  linarith

/-- Any partial `EFX` allocation `X` where no agent envies `pool X` and `|pool X| < s` (the number
of sources in `G_X`) is automatically `1 / (2 - |pool X| / n)`-`MMS` (Chaudhury et al. 2021). -/
private theorem isApproxMMS_charity_of_efx_pool_sources {n m : ℕ}
    {W : AdditiveValuation n m ℝ} (hn : 0 < n) {X : BundleAllocation n m}
    (hEFX : IsEFX W X)
    (hpool_le : ∀ i : Fin n, W.bundleVal i (pool X) ≤ W.bundleVal i (X.bundle i))
    (hpool_lt : (pool X).card < (envySources W X).card) :
    IsApproxMMS W hn (1 / (2 - ((pool X).card : ℝ) / (n : ℝ))) X := by
  classical
  rw [isApproxMMS_iff]
  intro i
  set x : ℝ := W.bundleVal i (X.bundle i)
  set μ : ℝ := mmsValue W hn i
  set p : ℕ := (pool X).card
  set S : Finset (Fin n) := envySources W X
  have hx0 : 0 ≤ x := W.bundleVal_nonneg i (X.bundle i)
  have hS_le_n : S.card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hp_lt_n : p < n := lt_of_lt_of_le hpool_lt hS_le_n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < 2 - (p : ℝ) / (n : ℝ) := by
    have hlt : (p : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).2 (by exact_mod_cast hp_lt_n)
    linarith
  -- Step 1: Remove high-value singleton bundles `H` (disjoint from `insert i S`).
  let H : Finset (Fin n) :=
    Finset.univ.filter fun j => (X.bundle j).card = 1 ∧ 2 * x < W.bundleVal i (X.bundle j)
  let S₁ : Finset (Fin m) := H.biUnion X.bundle
  have hS₁_card : S₁.card ≤ H.card := by
    calc
      S₁.card ≤ ∑ j ∈ H, (X.bundle j).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ H, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2.1
      _ = H.card := by simp
  obtain ⟨P, hP⟩ := exists_isMMSPartition W hn i
  have hPmms : ∀ r : Fin n, μ ≤ W.bundleVal i (P.bundle r) :=
    ((isMMSPartition_iff W hn i P).1 hP).2
  let hit : Finset (Fin n) := Finset.univ.filter fun r => (P.bundle r ∩ S₁).Nonempty
  have hhit_card : hit.card ≤ S₁.card := by
    by_cases hm0 : m = 0
    · subst hm0
      have hhit0 : hit = ∅ := Finset.filter_eq_empty_iff.2 fun r _ ⟨g, _⟩ => Fin.elim0 g
      simp [hhit0]
    · have hm : 0 < m := by omega
      let pick : Fin n → Fin m := fun r =>
        if h : (P.bundle r ∩ S₁).Nonempty then h.choose else ⟨0, hm⟩
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro r hr
        have hne : (P.bundle r ∩ S₁).Nonempty := (Finset.mem_filter.1 hr).2
        have hmem : pick r ∈ P.bundle r ∩ S₁ := by simpa [pick, hne] using hne.choose_spec
        exact (Finset.mem_inter.1 hmem).2
      · intro r₁ hr₁ r₂ hr₂ hEq
        have hne₁ : (P.bundle r₁ ∩ S₁).Nonempty := (Finset.mem_filter.1 hr₁).2
        have hne₂ : (P.bundle r₂ ∩ S₁).Nonempty := (Finset.mem_filter.1 hr₂).2
        have hm₁ : pick r₁ ∈ P.bundle r₁ :=
          (Finset.mem_inter.1 (by simpa [pick, hne₁] using hne₁.choose_spec)).1
        have hm₂ : pick r₂ ∈ P.bundle r₂ :=
          (Finset.mem_inter.1 (by simpa [pick, hne₂] using hne₂.choose_spec)).1
        exact P.eq_of_mem_bundle hm₁ (hEq ▸ hm₂)
  let T : Finset (Fin n) := Finset.univ \ hit
  let I' : Finset (Fin n) := Finset.univ \ H
  let S_i : Finset (Fin n) := insert i S
  have hSi_sub_I' : S_i ⊆ I' := by
    intro j hj
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ j, fun hjH => ?_⟩
    have hgt : 2 * x < W.bundleVal i (X.bundle j) := (Finset.mem_filter.1 hjH).2.2
    rcases Finset.mem_insert.1 hj with rfl | hjS
    · linarith
    · have hle := (mem_envySources_iff W X j).1 hjS i
      linarith
  have hSi_ge : p + 1 ≤ S_i.card := by
    have hle : S.card ≤ S_i.card := Finset.card_le_card (Finset.subset_insert i S)
    omega
  have hI'_le_n : I'.card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I'
  have hI'_ge_Si : S_i.card ≤ I'.card := Finset.card_le_card hSi_sub_I'
  have hI'_pos : 0 < I'.card := by omega
  have hI'_le_T : I'.card ≤ T.card := by
    have hI'_card : I'.card = n - H.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hT_card : T.card = n - hit.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  -- Step 2: Lower bound `W.bundleVal i M'` via untouched MMS bundles `T`.
  let M' : Finset (Fin m) := Finset.univ \ S₁
  have hT_sub_M' : ∀ r ∈ T, P.bundle r ⊆ M' := by
    intro r hr g hgP
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ g, fun hgS => ?_⟩
    have hnot : r ∉ hit := (Finset.mem_sdiff.1 hr).2
    exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ r, ⟨g, Finset.mem_inter.2 ⟨hgP, hgS⟩⟩⟩)
  have hlower : (I'.card : ℝ) * μ ≤ W.bundleVal i M' := by
    have hdisjP : Set.PairwiseDisjoint (T : Set (Fin n)) P.bundle :=
      fun a _ b _ hab => P.pairwiseDisjoint hab
    have hsub : T.biUnion P.bundle ⊆ M' := Finset.biUnion_subset.2 hT_sub_M'
    calc
      (I'.card : ℝ) * μ ≤ (T.card : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hI'_le_T) (mmsValue_nonneg W hn i)
      _ = ∑ _r ∈ T, μ := by simp
      _ ≤ ∑ r ∈ T, W.bundleVal i (P.bundle r) := Finset.sum_le_sum fun r _ => hPmms r
      _ = W.bundleVal i (T.biUnion P.bundle) := (bundleVal_biUnion W i T P.bundle hdisjP).symm
      _ ≤ W.bundleVal i M' := bundleVal_mono W i hsub
  -- Step 3: Upper bound `W.bundleVal i M'` using `pool X`, `S_i`, and `I' \ S_i`.
  have hM'_eq : M' = pool X ∪ I'.biUnion X.bundle := by
    ext g
    simp only [M', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, mem_pool_iff, S₁, I']
    constructor
    · intro hnotH
      by_cases hex : ∃ j : Fin n, g ∈ X.bundle j
      · obtain ⟨j, hgj⟩ := hex
        exact Or.inr ⟨j, fun hjH => hnotH ⟨j, hjH, hgj⟩, hgj⟩
      · push Not at hex
        exact Or.inl hex
    · rintro (hpool | ⟨j, hjnot, hgj⟩) ⟨k, hkH, hgk⟩
      · exact hpool k hgk
      · exact hjnot (X.eq_of_mem_bundle hgj hgk ▸ hkH)
  have hdisj_pool_I' : Disjoint (pool X) (I'.biUnion X.bundle) :=
    (Finset.disjoint_biUnion_right (pool X) I' X.bundle).2 fun j _ => disjoint_pool_bundle X j
  have hupper : W.bundleVal i M' ≤ (2 * (I'.card : ℝ) - (p : ℝ)) * x := by
    have hdisjX : Set.PairwiseDisjoint (I' : Set (Fin n)) X.bundle :=
      fun a _ b _ hab => X.pairwiseDisjoint hab
    rw [hM'_eq, bundleVal_union_of_disjoint W i hdisj_pool_I',
      bundleVal_biUnion W i I' X.bundle hdisjX]
    have hsplitI' : S_i ∪ (I' \ S_i) = I' := Finset.union_sdiff_of_subset hSi_sub_I'
    have hsum_split : ∑ j ∈ I', W.bundleVal i (X.bundle j) =
        (∑ j ∈ S_i, W.bundleVal i (X.bundle j)) + ∑ j ∈ I' \ S_i, W.bundleVal i (X.bundle j) := by
      conv_lhs => rw [← hsplitI']
      exact Finset.sum_union Finset.disjoint_sdiff
    rw [hsum_split]
    have hsum_Si : ∑ j ∈ S_i, W.bundleVal i (X.bundle j) ≤ (S_i.card : ℝ) * x := by
      calc
        ∑ j ∈ S_i, W.bundleVal i (X.bundle j) ≤ ∑ _j ∈ S_i, x := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Finset.mem_insert.1 hj with rfl | hjS
          · exact le_rfl
          · exact (mem_envySources_iff W X j).1 hjS i
        _ = (S_i.card : ℝ) * x := by simp
    have hsum_rest : ∑ j ∈ I' \ S_i, W.bundleVal i (X.bundle j) ≤
        ((I' \ S_i).card : ℝ) * (2 * x) := by
      calc
        ∑ j ∈ I' \ S_i, W.bundleVal i (X.bundle j) ≤ ∑ _j ∈ I' \ S_i, (2 * x) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjI' : j ∈ I' := (Finset.mem_sdiff.1 hj).1
          have hjnotH : j ∉ H := (Finset.mem_sdiff.1 hjI').2
          by_cases hcard0 : (X.bundle j).card = 0
          · rw [Finset.card_eq_zero.1 hcard0, W.bundleVal_empty]; linarith
          · by_cases hcard1 : (X.bundle j).card = 1
            · by_contra hgt
              push Not at hgt
              exact hjnotH (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcard1, hgt⟩)
            · exact bundleVal_le_two_mul_of_efx_card_ge_two hEFX i j (by omega)
        _ = ((I' \ S_i).card : ℝ) * (2 * x) := by simp
    have hcard_diff : ((I' \ S_i).card : ℝ) = (I'.card : ℝ) - (S_i.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hSi_sub_I', Nat.cast_sub hI'_ge_Si]
    have hSi_ge_real : (p : ℝ) + 1 ≤ (S_i.card : ℝ) := by exact_mod_cast hSi_ge
    have hpool_x : W.bundleVal i (pool X) ≤ x := hpool_le i
    have hsum_comb : W.bundleVal i (pool X) +
        (∑ j ∈ S_i, W.bundleVal i (X.bundle j) + ∑ j ∈ I' \ S_i, W.bundleVal i (X.bundle j)) ≤
        x + ((S_i.card : ℝ) * x + ((I'.card : ℝ) - (S_i.card : ℝ)) * (2 * x)) := by
      linarith [hcard_diff ▸ hsum_rest]
    have htail : x + ((S_i.card : ℝ) * x + ((I'.card : ℝ) - (S_i.card : ℝ)) * (2 * x)) ≤
        (2 * (I'.card : ℝ) - (p : ℝ)) * x := by
      nlinarith
    exact hsum_comb.trans htail
  -- Step 4: Conclude `1 / (2 - p / n) * μ ≤ x`.
  have hI'_pos_real : (0 : ℝ) < (I'.card : ℝ) := by exact_mod_cast hI'_pos
  have hI'_le_real : (I'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI'_le_n
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hkey : (n : ℝ) * μ ≤ (2 * (n : ℝ) - (p : ℝ)) * x := by
    have hcomb : (I'.card : ℝ) * μ ≤ (2 * (I'.card : ℝ) - (p : ℝ)) * x := hlower.trans hupper
    have hmul : (n : ℝ) * ((I'.card : ℝ) * μ) ≤ (n : ℝ) * ((2 * (I'.card : ℝ) - (p : ℝ)) * x) :=
      mul_le_mul_of_nonneg_left hcomb (le_of_lt hn_pos)
    have hmon : (n : ℝ) * (2 * (I'.card : ℝ) - (p : ℝ)) * x ≤
        (2 * (n : ℝ) - (p : ℝ)) * (I'.card : ℝ) * x := by
      have hcoef : (n : ℝ) * (2 * (I'.card : ℝ) - (p : ℝ)) ≤
          (2 * (n : ℝ) - (p : ℝ)) * (I'.card : ℝ) := by
        have hdiff : (2 * (n : ℝ) - (p : ℝ)) * (I'.card : ℝ) -
            (n : ℝ) * (2 * (I'.card : ℝ) - (p : ℝ)) = (p : ℝ) * ((n : ℝ) - (I'.card : ℝ)) := by
          ring
        have hnn : 0 ≤ (p : ℝ) * ((n : ℝ) - (I'.card : ℝ)) :=
          mul_nonneg hp_nonneg (sub_nonneg.2 hI'_le_real)
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hx0
    nlinarith
  rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
  have hmul_eq : (2 - (p : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * (n : ℝ) - (p : ℝ) := by
    field_simp [hn_pos.ne']
  nlinarith

end CharityMMSBound

section CharityAlgorithm

/-- State maintained by the Chaudhury–Kavitha–Mehlhorn–Sgouritsa (2021) charity loop. -/
private structure CharityState {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (Y : BundleAllocation n m) where
  alloc : BundleAllocation n m
  efx : IsEFX W alloc
  ge_init : ∀ i : Fin n, W.bundleVal i (Y.bundle i) ≤ W.bundleVal i (alloc.bundle i)

private noncomputable def CharityState.rank {n m : ℕ} {W : AdditiveValuation n m ℝ}
    {Y : BundleAllocation n m} (st : CharityState W Y) : ℕ :=
  (m + 1) * charityDeficit W st.alloc + (pool st.alloc).card

/-- Single improvement step of CKMS (2021): applies Rules `U₀` (envy cycle), `U₁` (envied pool),
or `U₂` (`|P(X)| ≥ |sources(G_X)|`), strictly decreasing `CharityState.rank` whenever any rule
applies. -/
private theorem exists_charity_step {n m : ℕ} {W : AdditiveValuation n m ℝ}
    {Y : BundleAllocation n m}
    (hn : 0 < n) (st : CharityState W Y)
    (hnotdone : ¬ ((∀ i : Fin n, W.bundleVal i (pool st.alloc) ≤ W.bundleVal i (st.alloc.bundle i))
      ∧ (pool st.alloc).card < (envySources W st.alloc).card)) :
    ∃ st' : CharityState W Y, st'.rank < st.rank := by
  classical
  set X := st.alloc
  -- Rule U₀: If the envy-graph has no source, rotate along a directed envy cycle.
  by_cases hSrc : (envySources W X).Nonempty
  · -- Rule U₁: If some agent envies the unallocated pool `pool X`, allocate a minimal unenvied
    -- subset of `pool X` to a most envious agent (or the whole pool if none strongly envies it).
    by_cases hPoolEnvy : ∃ i : Fin n, W.bundleVal i (X.bundle i) < W.bundleVal i (pool X)
    · have hex_pair : ∃ (iStar : Fin n) (B' : Finset (Fin m)),
          B' ⊆ pool X ∧
          W.bundleVal iStar (X.bundle iStar) < W.bundleVal iStar B' ∧
          ∀ j : Fin n, ¬ StronglyEnviesBundle W j (X.bundle j) B' := by
        by_cases hStrong : ∃ i : Fin n, StronglyEnviesBundle W i (X.bundle i) (pool X)
        · have hStrong' : ∃ i ∈ (Finset.univ : Finset (Fin n)),
              ApproxStronglyEnviesBundle W 1 i (X.bundle i) (pool X) := by
            obtain ⟨i, hi⟩ := hStrong
            exact ⟨i, Finset.mem_univ i, (approxStronglyEnviesBundle_one_iff W i _ _).2 hi⟩
          obtain ⟨iStar, _, B', hB'ssub, hlt, hno⟩ :=
            exists_minCard_approxMostEnviousAgent W X Finset.univ 1 (pool X) hStrong'
          exact ⟨iStar, B', hB'ssub.subset, by simpa using hlt, fun j hj =>
            hno j (Finset.mem_univ j) ((approxStronglyEnviesBundle_one_iff W j _ B').2 hj)⟩
        · push Not at hStrong
          obtain ⟨i₀, hi₀⟩ := hPoolEnvy
          exact ⟨i₀, pool X, Finset.Subset.rfl, hi₀, hStrong⟩
      obtain ⟨iStar, B', hB'sub, hlt, hno⟩ := hex_pair
      let newBundle : Fin n → Finset (Fin m) := fun b => if b = iStar then B' else X.bundle b
      have hB'_disj : ∀ b : Fin n, Disjoint B' (X.bundle b) := fun b =>
        (disjoint_pool_bundle X b).mono_left hB'sub
      let X' : BundleAllocation n m :=
        { bundle := newBundle
          pairwiseDisjoint := fun a b hab => by
            dsimp only [newBundle]
            by_cases ha : a = iStar <;> by_cases hb : b = iStar
            · exact absurd (ha.trans hb.symm) hab
            · rw [ite_eq_left ha, ite_eq_right hb]; exact hB'_disj b
            · rw [ite_eq_right ha, ite_eq_left hb]; exact (hB'_disj a).symm
            · rw [ite_eq_right ha, ite_eq_right hb]; exact X.pairwiseDisjoint hab }
      have hval_ge : ∀ b : Fin n, W.bundleVal b (X.bundle b) ≤ W.bundleVal b (X'.bundle b) := by
        intro b
        change W.bundleVal b (X.bundle b) ≤ W.bundleVal b (newBundle b)
        dsimp only [newBundle]
        by_cases hb : b = iStar
        · subst hb; rw [ite_eq_left rfl]; exact le_of_lt hlt
        · rw [ite_eq_right hb]
      have hEFX' : IsEFX W X' := by
        intro a b g hg
        change g ∈ newBundle b at hg
        change W.bundleVal a (newBundle b \ {g}) ≤ W.bundleVal a (X'.bundle a)
        dsimp only [newBundle] at hg ⊢
        by_cases hb : b = iStar
        · rw [ite_eq_left hb] at hg ⊢
          have hna := hno a
          rw [stronglyEnviesBundle_iff] at hna
          push Not at hna
          exact (hna g hg).trans (hval_ge a)
        · rw [ite_eq_right hb] at hg ⊢
          exact (st.efx a b g hg).trans (hval_ge a)
      have hsum_lt : ∑ b : Fin n, W.bundleVal b (X.bundle b) <
          ∑ b : Fin n, W.bundleVal b (X'.bundle b) := by
        refine Finset.sum_lt_sum (fun b _ => hval_ge b) ⟨iStar, Finset.mem_univ iStar, ?_⟩
        change W.bundleVal iStar (X.bundle iStar) < W.bundleVal iStar (newBundle iStar)
        dsimp only [newBundle]; rw [ite_eq_left rfl]; exact hlt
      have hdef_lt : charityDeficit W X' < charityDeficit W X := charityDeficit_lt_of_lt W hsum_lt
      have hpool_le_m : (pool X').card ≤ m := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (pool X')
      refine ⟨⟨X', hEFX', fun i => (st.ge_init i).trans (hval_ge i)⟩, ?_⟩
      change (m + 1) * charityDeficit W X' + (pool X').card <
        (m + 1) * charityDeficit W X + (pool X).card
      have hstep : charityDeficit W X' + 1 ≤ charityDeficit W X := hdef_lt
      have hmul : (m + 1) * (charityDeficit W X' + 1) ≤ (m + 1) * charityDeficit W X :=
        Nat.mul_le_mul_left (m + 1) hstep
      rw [Nat.mul_succ] at hmul
      omega
    · -- Rule U₂: Every agent values its bundle at least as much as `pool X`, so
      -- `|envySources W X| ≤ |pool X|`. Assign a distinct pool item `g_s` to each source `s`.
      push Not at hPoolEnvy
      have hcard_le : (envySources W X).card ≤ (pool X).card := by
        by_contra hlt
        exact hnotdone ⟨hPoolEnvy, by omega⟩
      let S := envySources W X
      let eS : S ≃ Fin S.card := S.equivFin
      let eP : Fin (pool X).card ≃ pool X := (pool X).equivFin.symm
      let gOf : ∀ s ∈ S, Fin m := fun s hs =>
        (eP ⟨(eS ⟨s, hs⟩).val, lt_of_lt_of_le (eS ⟨s, hs⟩).isLt hcard_le⟩).1
      have hgOf_mem : ∀ s (hs : s ∈ S), gOf s hs ∈ pool X := fun s hs =>
        (eP ⟨(eS ⟨s, hs⟩).val, lt_of_lt_of_le (eS ⟨s, hs⟩).isLt hcard_le⟩).2
      have hgOf_inj : ∀ s₁ (hs₁ : s₁ ∈ S) s₂ (hs₂ : s₂ ∈ S), gOf s₁ hs₁ = gOf s₂ hs₂ → s₁ = s₂ := by
        intro s₁ hs₁ s₂ hs₂ hEq
        have hv := congrArg Fin.val (eP.injective (Subtype.ext hEq))
        dsimp only at hv
        exact congrArg Subtype.val (eS.injective (Fin.ext hv))
      -- Case 2a: Some source `s ∈ S` has no agent strongly envying `insert (gOf s hs) (X.bundle s)`
      by_cases hEasy : ∃ s, ∃ hs : s ∈ S,
          ∀ j : Fin n, ¬ StronglyEnviesBundle W j (X.bundle j) (insert (gOf s hs) (X.bundle s))
      · obtain ⟨s, hs, hno⟩ := hEasy
        have hg_notAlloc : gOf s hs ∉ X.allocatedGoods := (Finset.mem_sdiff.1 (hgOf_mem s hs)).2
        let X' : BundleAllocation n m := X.giveGood s (gOf s hs) hg_notAlloc
        have hval_ge : ∀ b : Fin n, W.bundleVal b (X.bundle b) ≤ W.bundleVal b (X'.bundle b) := by
          intro b
          by_cases hbs : b = s
          · subst hbs
            rw [BundleAllocation.giveGood_bundle_self]
            exact bundleVal_mono W b (Finset.subset_insert _ _)
          · rw [BundleAllocation.giveGood_bundle_of_ne X _ hg_notAlloc hbs]
        have hEFX' : IsEFX W X' := by
          intro a b g hg
          by_cases hbs : b = s
          · subst hbs
            rw [BundleAllocation.giveGood_bundle_self] at hg ⊢
            have hna := hno a
            rw [stronglyEnviesBundle_iff] at hna
            push Not at hna
            exact (hna g hg).trans (hval_ge a)
          · rw [BundleAllocation.giveGood_bundle_of_ne X _ hg_notAlloc hbs] at hg ⊢
            exact (st.efx a b g hg).trans (hval_ge a)
        have hdef_le : charityDeficit W X' ≤ charityDeficit W X :=
          charityDeficit_le_of_le W (Finset.sum_le_sum fun b _ => hval_ge b)
        have hpool_eq : pool X' = (pool X).erase (gOf s hs) :=
          pool_giveGood X s (gOf s hs) hg_notAlloc
        have hpool_lt : (pool X').card < (pool X).card := by
          rw [hpool_eq, Finset.card_erase_of_mem (hgOf_mem s hs)]
          have hpos : 0 < (pool X).card := Finset.card_pos.2 ⟨_, hgOf_mem s hs⟩
          omega
        refine ⟨⟨X', hEFX', fun i => (st.ge_init i).trans (hval_ge i)⟩, ?_⟩
        change (m + 1) * charityDeficit W X' + (pool X').card <
          (m + 1) * charityDeficit W X + (pool X).card
        have hmul : (m + 1) * charityDeficit W X' ≤ (m + 1) * charityDeficit W X :=
          Nat.mul_le_mul_left (m + 1) hdef_le
        omega
      · -- Case 2b: Every source `s ∈ S` has a most envious agent `a_s` for `X_s ∪ {g_s}`.
        push Not at hEasy
        have hmost : ∀ s (hs : s ∈ S),
            ∃ (a : Fin n) (Z : Finset (Fin m)),
              Z ⊂ insert (gOf s hs) (X.bundle s) ∧
              W.bundleVal a (X.bundle a) < W.bundleVal a Z ∧
              ∀ j : Fin n, ¬ StronglyEnviesBundle W j (X.bundle j) Z := by
          intro s hs
          obtain ⟨j, hj⟩ := hEasy s hs
          have hStrong' : ∃ i ∈ (Finset.univ : Finset (Fin n)),
              ApproxStronglyEnviesBundle W 1 i (X.bundle i) (insert (gOf s hs) (X.bundle s)) :=
            ⟨j, Finset.mem_univ j, (approxStronglyEnviesBundle_one_iff W j _ _).2 hj⟩
          obtain ⟨a, _, Z, hZssub, hlt, hno⟩ :=
            exists_minCard_approxMostEnviousAgent W X Finset.univ 1
              (insert (gOf s hs) (X.bundle s)) hStrong'
          exact ⟨a, Z, hZssub, by simpa using hlt, fun b hb =>
            hno b (Finset.mem_univ b) ((approxStronglyEnviesBundle_one_iff W b _ Z).2 hb)⟩
        have hnonSrc : ∀ u : Fin n, u ∉ S →
            ∃ a : Fin n, W.bundleVal a (X.bundle a) < W.bundleVal a (X.bundle u) := by
          intro u hu
          rw [mem_envySources_iff] at hu
          push Not at hu
          exact hu
        let pred : Fin n → Fin n := fun u =>
          if h : u ∈ S then (hmost u h).choose else (hnonSrc u h).choose
        obtain ⟨O, σ, hOne, hO_spec, hO_fix⟩ := exists_cycle_perm_of_pred hn pred
        let ZOf : ∀ s (hs : s ∈ S), Finset (Fin m) := fun s hs =>
          (hmost s hs).choose_spec.choose
        have hZOf_sub : ∀ s (hs : s ∈ S), ZOf s hs ⊆ insert (gOf s hs) (X.bundle s) := fun s hs =>
          (hmost s hs).choose_spec.choose_spec.1.subset
        have hZOf_lt : ∀ s (hs : s ∈ S),
            W.bundleVal (pred s) (X.bundle (pred s)) < W.bundleVal (pred s) (ZOf s hs) := by
          intro s hs
          have hp : pred s = (hmost s hs).choose := by simp [pred, hs]
          rw [hp]
          exact (hmost s hs).choose_spec.choose_spec.2.1
        have hZOf_no : ∀ s (hs : s ∈ S) (j : Fin n),
            ¬ StronglyEnviesBundle W j (X.bundle j) (ZOf s hs) := fun s hs =>
          (hmost s hs).choose_spec.choose_spec.2.2
        let newBundle : Fin n → Finset (Fin m) := fun x =>
          if x ∈ O then
            if h : σ x ∈ S then ZOf (σ x) h else X.bundle (σ x)
          else X.bundle x
        have hsub_aug : ∀ x : Fin n,
            newBundle x ⊆ X.bundle (σ x) ∪ (if h : σ x ∈ S then {gOf (σ x) h} else ∅) := by
          intro x g hg
          dsimp only [newBundle] at hg
          by_cases hxO : x ∈ O
          · rw [ite_eq_left hxO] at hg
            by_cases hsx : σ x ∈ S
            · rw [dite_eq_left hsx] at hg
              rw [dite_eq_left hsx]
              have hm := hZOf_sub (σ x) hsx hg
              rcases Finset.mem_insert.1 hm with rfl | hmem
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
              · exact Finset.mem_union_left _ hmem
            · rw [dite_eq_right hsx] at hg
              exact Finset.mem_union_left _ hg
          · rw [ite_eq_right hxO] at hg
            rw [hO_fix x hxO]
            exact Finset.mem_union_left _ hg
        let X' : BundleAllocation n m :=
          { bundle := newBundle
            pairwiseDisjoint := fun a b hab => by
              have hσne : σ a ≠ σ b := σ.injective.ne hab
              have hdisj_aug : Disjoint
                  (X.bundle (σ a) ∪ (if h : σ a ∈ S then {gOf (σ a) h} else ∅))
                  (X.bundle (σ b) ∪ (if h : σ b ∈ S then {gOf (σ b) h} else ∅)) := by
                refine Finset.disjoint_union_left.2
                  ⟨Finset.disjoint_union_right.2 ⟨X.pairwiseDisjoint hσne, ?_⟩,
                    Finset.disjoint_union_right.2 ⟨?_, ?_⟩⟩
                · split_ifs with hb
                  · exact (disjoint_pool_bundle X (σ a)).symm.mono_right
                      (Finset.singleton_subset_iff.2 (hgOf_mem _ hb))
                  · exact Finset.disjoint_empty_right _
                · split_ifs with ha
                  · exact (disjoint_pool_bundle X (σ b)).mono_left
                      (Finset.singleton_subset_iff.2 (hgOf_mem _ ha))
                  · exact Finset.disjoint_empty_left _
                · split_ifs with ha hb
                  · refine Finset.disjoint_singleton.2 fun hEq =>
                      hσne (hgOf_inj _ ha _ hb hEq)
                  · exact Finset.disjoint_empty_right _
                  · exact Finset.disjoint_empty_left _
                  · exact Finset.disjoint_empty_left _
              exact hdisj_aug.mono (hsub_aug a) (hsub_aug b) }
        have hval_lt_O : ∀ x ∈ O, W.bundleVal x (X.bundle x) < W.bundleVal x (X'.bundle x) := by
          intro x hxO
          change W.bundleVal x (X.bundle x) < W.bundleVal x (newBundle x)
          have hpred_eq : pred (σ x) = x := (hO_spec x hxO).2
          dsimp only [newBundle]
          rw [ite_eq_left hxO]
          by_cases hsx : σ x ∈ S
          · rw [dite_eq_left hsx]
            have hlt := hZOf_lt (σ x) hsx
            rwa [hpred_eq] at hlt
          · rw [dite_eq_right hsx]
            have hlt : W.bundleVal (pred (σ x)) (X.bundle (pred (σ x))) <
                W.bundleVal (pred (σ x)) (X.bundle (σ x)) := by
              have hp : pred (σ x) = (hnonSrc (σ x) hsx).choose := by simp [pred, hsx]
              rw [hp]
              exact (hnonSrc (σ x) hsx).choose_spec
            rwa [hpred_eq] at hlt
        have hval_ge : ∀ x : Fin n, W.bundleVal x (X.bundle x) ≤ W.bundleVal x (X'.bundle x) := by
          intro x
          by_cases hxO : x ∈ O
          · exact le_of_lt (hval_lt_O x hxO)
          · change W.bundleVal x (X.bundle x) ≤ W.bundleVal x (newBundle x)
            dsimp only [newBundle]; rw [ite_eq_right hxO]
        have hEFX' : IsEFX W X' := by
          intro a b g hg
          change g ∈ newBundle b at hg
          change W.bundleVal a (newBundle b \ {g}) ≤ W.bundleVal a (X'.bundle a)
          dsimp only [newBundle] at hg ⊢
          by_cases hbO : b ∈ O
          · rw [ite_eq_left hbO] at hg ⊢
            by_cases hsb : σ b ∈ S
            · rw [dite_eq_left hsb] at hg ⊢
              have hna := hZOf_no (σ b) hsb a
              rw [stronglyEnviesBundle_iff] at hna
              push Not at hna
              exact (hna g hg).trans (hval_ge a)
            · rw [dite_eq_right hsb] at hg ⊢
              exact (st.efx a (σ b) g hg).trans (hval_ge a)
          · rw [ite_eq_right hbO] at hg ⊢
            exact (st.efx a b g hg).trans (hval_ge a)
        obtain ⟨x₀, hx₀⟩ := hOne
        have hsum_lt : ∑ x : Fin n, W.bundleVal x (X.bundle x) <
            ∑ x : Fin n, W.bundleVal x (X'.bundle x) :=
          Finset.sum_lt_sum (fun x _ => hval_ge x) ⟨x₀, Finset.mem_univ x₀, hval_lt_O x₀ hx₀⟩
        have hdef_lt : charityDeficit W X' < charityDeficit W X := charityDeficit_lt_of_lt W hsum_lt
        have hpool_le_m : (pool X').card ≤ m := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (pool X')
        refine ⟨⟨X', hEFX', fun i => (st.ge_init i).trans (hval_ge i)⟩, ?_⟩
        change (m + 1) * charityDeficit W X' + (pool X').card <
          (m + 1) * charityDeficit W X + (pool X).card
        have hstep : charityDeficit W X' + 1 ≤ charityDeficit W X := hdef_lt
        have hmul : (m + 1) * (charityDeficit W X' + 1) ≤ (m + 1) * charityDeficit W X :=
          Nat.mul_le_mul_left (m + 1) hstep
        rw [Nat.mul_succ] at hmul
        omega
  · -- Rule U₀: `envySources W X = ∅`, so every agent is envied; rotate along a directed cycle.
    have hEnv : ∀ u : Fin n,
        ∃ a : Fin n, W.bundleVal a (X.bundle a) < W.bundleVal a (X.bundle u) := by
      intro u
      have hu : u ∉ envySources W X := fun hmem => hSrc ⟨u, hmem⟩
      rw [mem_envySources_iff] at hu
      push Not at hu
      exact hu
    let pred : Fin n → Fin n := fun u => (hEnv u).choose
    obtain ⟨O, σ, hOne, hO_spec, hO_fix⟩ := exists_cycle_perm_of_pred hn pred
    let X' : BundleAllocation n m := X.relabel σ
    have hval_lt_O : ∀ x ∈ O, W.bundleVal x (X.bundle x) < W.bundleVal x (X'.bundle x) := by
      intro x hxO
      have hpred_eq : pred (σ x) = x := (hO_spec x hxO).2
      have hlt : W.bundleVal (pred (σ x)) (X.bundle (pred (σ x))) <
          W.bundleVal (pred (σ x)) (X.bundle (σ x)) := (hEnv (σ x)).choose_spec
      simpa only [X', BundleAllocation.relabel_bundle, hpred_eq] using hlt
    have hval_ge : ∀ x : Fin n, W.bundleVal x (X.bundle x) ≤ W.bundleVal x (X'.bundle x) := by
      intro x
      by_cases hxO : x ∈ O
      · exact le_of_lt (hval_lt_O x hxO)
      · simp only [X', BundleAllocation.relabel_bundle, hO_fix x hxO, le_rfl]
    have hEFX' : IsEFX W X' := fun a b g hg => by
      simp only [X', BundleAllocation.relabel_bundle] at hg ⊢
      exact (st.efx a (σ b) g hg).trans (hval_ge a)
    obtain ⟨x₀, hx₀⟩ := hOne
    have hsum_lt : ∑ x : Fin n, W.bundleVal x (X.bundle x) <
        ∑ x : Fin n, W.bundleVal x (X'.bundle x) :=
      Finset.sum_lt_sum (fun x _ => hval_ge x) ⟨x₀, Finset.mem_univ x₀, hval_lt_O x₀ hx₀⟩
    have hdef_lt : charityDeficit W X' < charityDeficit W X := charityDeficit_lt_of_lt W hsum_lt
    have hpool_le_m : (pool X').card ≤ m := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (pool X')
    refine ⟨⟨X', hEFX', fun i => (st.ge_init i).trans (hval_ge i)⟩, ?_⟩
    change (m + 1) * charityDeficit W X' + (pool X').card <
      (m + 1) * charityDeficit W X + (pool X).card
    have hstep : charityDeficit W X' + 1 ≤ charityDeficit W X := hdef_lt
    have hmul : (m + 1) * (charityDeficit W X' + 1) ≤ (m + 1) * charityDeficit W X :=
      Nat.mul_le_mul_left (m + 1) hstep
    rw [Nat.mul_succ] at hmul
    omega

private theorem exists_charity_fixedPoint {n m : ℕ} {W : AdditiveValuation n m ℝ}
    {Y : BundleAllocation n m} (hn : 0 < n) (st : CharityState W Y) :
    ∃ X : BundleAllocation n m,
      IsEFX W X ∧
      (∀ i : Fin n, W.bundleVal i (Y.bundle i) ≤ W.bundleVal i (X.bundle i)) ∧
      (∀ i : Fin n, W.bundleVal i (pool X) ≤ W.bundleVal i (X.bundle i)) ∧
      (pool X).card < (envySources W X).card := by
  classical
  by_cases hdone :
      (∀ i : Fin n, W.bundleVal i (pool st.alloc) ≤ W.bundleVal i (st.alloc.bundle i)) ∧
      (pool st.alloc).card < (envySources W st.alloc).card
  · exact ⟨st.alloc, st.efx, st.ge_init, hdone.1, hdone.2⟩
  · have hstep := exists_charity_step hn st hdone
    exact exists_charity_fixedPoint hn hstep.choose
termination_by st.rank
decreasing_by exact hstep.choose_spec

/-- **Theorem `thm:charity` (`main.tex:684-693`, Chaudhury, Kavitha, Mehlhorn, and Sgouritsa
2021)**: Given any partial `EFX` allocation `Y`, there exists a partial `EFX` allocation `X` such
that:
1. `X` is `1 / (2 - |P(X)| / n)`-`MMS`,
2. `v_i(X_i) ≥ v_i(Y_i)` for all `i`,
3. `v_i(X_i) ≥ v_i(P(X))` for all `i`, and
4. `|P(X)| < s`, where `s` is the number of sources in the envy-graph `G_X`. -/
theorem exists_charity_efx_of_isEFX {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    {Y : BundleAllocation n m} (hY : IsEFX W Y) :
    ∃ X : BundleAllocation n m,
      IsEFX W X ∧
      IsApproxMMS W hn (1 / (2 - ((pool X).card : ℝ) / (n : ℝ))) X ∧
      (∀ i : Fin n, W.bundleVal i (Y.bundle i) ≤ W.bundleVal i (X.bundle i)) ∧
      (∀ i : Fin n, W.bundleVal i (pool X) ≤ W.bundleVal i (X.bundle i)) ∧
      (pool X).card < (envySources W X).card := by
  obtain ⟨X, hEFX, hgeY, hpool_le, hpool_lt⟩ :=
    exists_charity_fixedPoint hn ⟨Y, hY, fun _ => le_rfl⟩
  exact ⟨X, hEFX, isApproxMMS_charity_of_efx_pool_sources hn hEFX hpool_le hpool_lt,
    hgeY, hpool_le, hpool_lt⟩

/-- **Theorem `thm:efx+MMS-2` (`main.tex:697-709`)**: For any fair division instance with
additive valuations, there exists a (partial) `EFX` allocation `X` such that:
1. `X` is `max (2/3) (1 / (2 - |P(X)| / n))`-`MMS`,
2. `v_i(X_i) ≥ v_i(P(X))` for all `i`, and
3. `|P(X)| < s`, where `s` is the number of sources in the envy-graph `G_X`. -/
theorem exists_efx_max_two_thirds_charity_mms {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (hn : 0 < n) :
    ∃ X : BundleAllocation n m,
      IsEFX W X ∧
      IsApproxMMS W hn (max (2 / 3 : ℝ) (1 / (2 - ((pool X).card : ℝ) / (n : ℝ)))) X ∧
      (∀ i : Fin n, W.bundleVal i (pool X) ≤ W.bundleVal i (X.bundle i)) ∧
      (pool X).card < (envySources W X).card := by
  obtain ⟨hY_efx, hY_mms⟩ := approxMMSandEFX_spec W hn
  obtain ⟨X, hX_efx, hX_charity_mms, hgeY, hpool_le, hpool_lt⟩ :=
    exists_charity_efx_of_isEFX W hn hY_efx
  refine ⟨X, hX_efx, ?_, hpool_le, hpool_lt⟩
  rw [isApproxMMS_iff] at hY_mms hX_charity_mms ⊢
  intro i
  rw [max_mul_of_nonneg _ _ (mmsValue_nonneg W hn i)]
  exact max_le ((hY_mms i).trans (hgeY i)) (hX_charity_mms i)

end CharityAlgorithm

end Papers.arxiv_2409_01963
