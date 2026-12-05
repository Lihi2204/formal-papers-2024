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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relations Between EFX / EF1 and MMS Guarantees

This module formalizes Section 3 (`sec:relation`, `main.tex:443-470`) of Hannaneh Akrami and
Nidhi Rathi, *Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`).

## Main results

* `Papers.arxiv_2409_01963.IsEFX.isApproxMMS_four_sevenths`: Proposition (`comparing-efx`,
  Part 1, `main.tex:446-447`) — for arbitrary `n ≥ 1`, every complete `EFX` allocation is
  `4 / 7`-`MMS`.
* `Papers.arxiv_2409_01963.exists_isEFX_not_isApproxMMS`: Proposition (`comparing-efx`,
  Part 2, `main.tex:447-448`) — for any `α > 0.5914` and all sufficiently large `n`, there exists
  a complete `EFX` allocation that is not `α`-`MMS` (via the 5-term Sylvester construction
  `1 + 1/2 + 1/6 + 1/42 + 1/1806 = 509/301`, giving ratio `301/509 < 0.5914`).
* `Papers.arxiv_2409_01963.exists_isEF1_not_isApproxMMS`: Proposition `propone`
  (`comparing-efx`, `main.tex:453-459`) — for any `n ≥ 1` and `α > 1 / n`, an `EF1` allocation is
  not necessarily `α`-`MMS`.
* `Papers.arxiv_2409_01963.exists_isApproxMMS_not_isApproxEF1`: Proposition `proptwo`
  (`main.tex:462-468`) — for `n ≥ 3` and any `α : ℝ`, `β > 0`, an `α`-`MMS` allocation is not
  necessarily `β`-`EF1`.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section EFXImpliesFourSeventhsMMS

private theorem two_mul_bundleVal_le_three_mul_of_card_ge_three {n m : ℕ}
    {W : AdditiveValuation n m ℝ} {X : BundleAllocation n m} (hEFX : IsEFX W X)
    (i j : Fin n) (hcard : 3 ≤ (X.bundle j).card) :
    2 * W.bundleVal i (X.bundle j) ≤ 3 * W.bundleVal i (X.bundle i) := by
  have hne : (X.bundle j).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (X.bundle j) (W.weight i) hne
  have hsum_ge : ((X.bundle j).card : ℝ) * W.weight i g₀ ≤ W.bundleVal i (X.bundle j) := by
    calc
      ((X.bundle j).card : ℝ) * W.weight i g₀ = ∑ _g ∈ X.bundle j, W.weight i g₀ := by simp
      _ ≤ ∑ g ∈ X.bundle j, W.weight i g := Finset.sum_le_sum fun g hg => hmin g hg
  have h3_le : (3 : ℝ) ≤ (X.bundle j).card := by exact_mod_cast hcard
  have h3w : 3 * W.weight i g₀ ≤ W.bundleVal i (X.bundle j) :=
    (mul_le_mul_of_nonneg_right h3_le (W.weight_nonneg i g₀)).trans hsum_ge
  have hefx : W.bundleVal i (X.bundle j \ {g₀}) ≤ W.bundleVal i (X.bundle i) := hEFX i j g₀ hg₀
  have hsplit := W.bundleVal_sdiff_singleton_add (i := i) hg₀
  linarith

private theorem three_mul_le_capped_sum {n m : ℕ} {W : AdditiveValuation n m ℝ} (i : Fin n)
    {C : Finset (Fin m)} {x μ : ℝ} (hx : 0 ≤ x) (h47 : 7 * x < 4 * μ)
    (hCval : μ ≤ W.bundleVal i C) (hle : ∀ g ∈ C, W.weight i g ≤ x) :
    3 * x ≤ ∑ g ∈ C, min (2 * W.weight i g) (3 / 2 * x) := by
  classical
  let B := C.filter fun g => 3 / 2 * x < 2 * W.weight i g
  have hBsub : B ⊆ C := Finset.filter_subset _ _
  have hnonneg : ∀ g ∈ C, 0 ≤ min (2 * W.weight i g) (3 / 2 * x) := fun g _ =>
    le_min (mul_nonneg (by norm_num) (W.weight_nonneg i g)) (by linarith)
  by_cases hB2 : 2 ≤ B.card
  · have hB2' : (2 : ℝ) ≤ B.card := by exact_mod_cast hB2
    have hsumB : ∑ g ∈ B, min (2 * W.weight i g) (3 / 2 * x) = (B.card : ℝ) * (3 / 2 * x) := by
      calc
        ∑ g ∈ B, min (2 * W.weight i g) (3 / 2 * x) = ∑ _g ∈ B, (3 / 2 * x) :=
          Finset.sum_congr rfl fun g hg => min_eq_right (le_of_lt (Finset.mem_filter.1 hg).2)
        _ = (B.card : ℝ) * (3 / 2 * x) := by simp
    have hle_sum : ∑ g ∈ B, min (2 * W.weight i g) (3 / 2 * x) ≤
        ∑ g ∈ C, min (2 * W.weight i g) (3 / 2 * x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBsub fun g hg _ => hnonneg g hg
    nlinarith
  · have hB_cases : B.card = 0 ∨ B.card = 1 := by omega
    rcases hB_cases with hB0 | hB1
    · have hBeq : B = ∅ := Finset.card_eq_zero.1 hB0
      have hcap : ∀ g ∈ C, min (2 * W.weight i g) (3 / 2 * x) = 2 * W.weight i g := by
        intro g hg
        apply min_eq_left
        by_contra hlt
        push Not at hlt
        have hgB : g ∈ B := Finset.mem_filter.2 ⟨hg, hlt⟩
        rw [hBeq] at hgB
        exact Finset.notMem_empty g hgB
      have hsum : ∑ g ∈ C, min (2 * W.weight i g) (3 / 2 * x) = 2 * W.bundleVal i C := by
        rw [Finset.sum_congr rfl hcap, ← Finset.mul_sum]
        rfl
      linarith
    · obtain ⟨g₁, hg₁_eq⟩ := Finset.card_eq_one.1 hB1
      have hg₁B : g₁ ∈ B := by simp [hg₁_eq]
      have hg₁C : g₁ ∈ C := (Finset.mem_filter.1 hg₁B).1
      have hg₁_gt : 3 / 2 * x < 2 * W.weight i g₁ := (Finset.mem_filter.1 hg₁B).2
      have hrest : ∀ g ∈ C \ {g₁}, min (2 * W.weight i g) (3 / 2 * x) = 2 * W.weight i g := by
        intro g hg
        obtain ⟨hgC, hgne⟩ := Finset.mem_sdiff.1 hg
        apply min_eq_left
        by_contra hlt
        push Not at hlt
        have hgB : g ∈ B := Finset.mem_filter.2 ⟨hgC, hlt⟩
        rw [hg₁_eq] at hgB
        exact hgne hgB
      have hsplit_psi :
          ∑ g ∈ C, min (2 * W.weight i g) (3 / 2 * x) =
            min (2 * W.weight i g₁) (3 / 2 * x) +
              ∑ g ∈ C \ {g₁}, min (2 * W.weight i g) (3 / 2 * x) := by
        rw [← Finset.add_sum_erase C (fun g => min (2 * W.weight i g) (3 / 2 * x)) hg₁C,
          Finset.sdiff_singleton_eq_erase]
      have hsum_rest : ∑ g ∈ C \ {g₁}, min (2 * W.weight i g) (3 / 2 * x) =
          2 * W.bundleVal i (C \ {g₁}) := by
        rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum]
        rfl
      have hval_split := W.bundleVal_sdiff_singleton_add (i := i) hg₁C
      have hg₁_le : W.weight i g₁ ≤ x := hle g₁ hg₁C
      rw [hsplit_psi, min_eq_right (le_of_lt hg₁_gt), hsum_rest]
      linarith

/-- **Proposition (`comparing-efx`, Part 1, `main.tex:446-447`)**: For arbitrary `n ≥ 1`, any
complete `EFX` allocation is a `4 / 7`-`MMS` allocation. -/
theorem IsEFX.isApproxMMS_four_sevenths {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (hn : 0 < n) {X : BundleAllocation n m} (hcomp : X.IsComplete) (hEFX : IsEFX W X) :
    IsApproxMMS W hn (4 / 7) X := by
  classical
  rw [isApproxMMS_iff]
  intro i
  set x : ℝ := W.bundleVal i (X.bundle i)
  set μ : ℝ := mmsValue W hn i
  have hx0 : 0 ≤ x := W.bundleVal_nonneg i (X.bundle i)
  by_contra hlt
  push Not at hlt
  have h47 : 7 * x < 4 * μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  -- Step 1: Remove high-value singleton bundles `H₁` and pass to untouched MMS bundles `T`.
  let H₁ : Finset (Fin n) :=
    Finset.univ.filter fun j => j ≠ i ∧ (X.bundle j).card = 1 ∧ x < W.bundleVal i (X.bundle j)
  let S₁ : Finset (Fin m) := H₁.biUnion X.bundle
  have hS₁_card : S₁.card ≤ H₁.card := by
    calc
      S₁.card ≤ ∑ j ∈ H₁, (X.bundle j).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ H₁, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2.2.1
      _ = H₁.card := by simp
  obtain ⟨P, hP⟩ := exists_isMMSPartition W hn i
  have hPmms : ∀ j : Fin n, μ ≤ W.bundleVal i (P.bundle j) :=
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
        have hmem : pick r ∈ P.bundle r ∩ S₁ := by
          simpa [pick, hne] using hne.choose_spec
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
  let I' : Finset (Fin n) := Finset.univ \ H₁
  have hi_mem_I' : i ∈ I' := by simp [I', H₁]
  have hI'_pos : 0 < I'.card := Finset.card_pos.2 ⟨i, hi_mem_I'⟩
  have hI'_le_T : I'.card ≤ T.card := by
    have hI'_card : I'.card = n - H₁.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hT_card : T.card = n - hit.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  -- Step 2: Every remaining item `g ∈ M' = univ \ S₁` has weight at most `x`.
  let M' : Finset (Fin m) := Finset.univ \ S₁
  have hM'_eq : I'.biUnion X.bundle = M' := by
    ext g
    simp only [Finset.mem_biUnion, M', Finset.mem_sdiff, Finset.mem_univ, true_and, S₁, I']
    constructor
    · rintro ⟨j, hj, hgj⟩ ⟨k, hk, hgk⟩
      have hjk : j = k := X.eq_of_mem_bundle hgj hgk
      exact hj (hjk ▸ hk)
    · intro hgnot
      obtain ⟨j, hgj⟩ := hcomp g
      exact ⟨j, fun hjH => hgnot ⟨j, hjH, hgj⟩, hgj⟩
  have hT_sub_M' : ∀ r ∈ T, P.bundle r ⊆ M' := by
    intro r hr g hgP
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ g, fun hgS => ?_⟩
    have hnot : r ∉ hit := (Finset.mem_sdiff.1 hr).2
    exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ r, ⟨g, Finset.mem_inter.2 ⟨hgP, hgS⟩⟩⟩)
  have hweight_le_x : ∀ g ∈ M', W.weight i g ≤ x := by
    intro g hgM'
    rw [← hM'_eq] at hgM'
    obtain ⟨j, hjI', hgj⟩ := Finset.mem_biUnion.1 hgM'
    by_cases hji : j = i
    · subst hji
      exact Finset.single_le_sum (fun k _ => W.weight_nonneg j k) hgj
    · by_cases hcard1 : (X.bundle j).card = 1
      · have hjnot : j ∉ H₁ := (Finset.mem_sdiff.1 hjI').2
        have hle : W.bundleVal i (X.bundle j) ≤ x := by
          by_contra hgt
          push Not at hgt
          exact hjnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji, hcard1, hgt⟩)
        exact (Finset.single_le_sum (fun k _ => W.weight_nonneg i k) hgj).trans hle
      · have hcard2 : 1 < (X.bundle j).card := by
          have hpos : 0 < (X.bundle j).card := Finset.card_pos.2 ⟨g, hgj⟩
          omega
        obtain ⟨h, hhmem, hhg⟩ := Finset.exists_mem_ne hcard2 g
        have hg_sdiff : g ∈ X.bundle j \ {h} :=
          Finset.mem_sdiff.2 ⟨hgj, Finset.notMem_singleton.2 hhg.symm⟩
        exact (Finset.single_le_sum (fun k _ => W.weight_nonneg i k) hg_sdiff).trans
          (hEFX i j h hhmem)
  -- Rule out `x = 0` immediately since `T` is nonempty.
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx0 with hxzero | hpos
    · exfalso
      obtain ⟨r, hrT⟩ := Finset.card_pos.1 (lt_of_lt_of_le hI'_pos hI'_le_T)
      have hzero : W.bundleVal i (P.bundle r) ≤ 0 := by
        calc
          W.bundleVal i (P.bundle r) = ∑ g ∈ P.bundle r, W.weight i g := rfl
          _ ≤ ∑ _g ∈ P.bundle r, (0 : ℝ) := Finset.sum_le_sum fun g hg =>
              (hweight_le_x g (hT_sub_M' r hrT hg)).trans_eq hxzero.symm
          _ = 0 := by simp
      linarith [hPmms r]
    · exact hpos
  -- Step 3: Double-count the capped weight `ψ(g) = min (2 * v_i(g)) (3/2 * x)` on `M'`.
  let ψ : Fin m → ℝ := fun g => min (2 * W.weight i g) (3 / 2 * x)
  have hψ_nonneg : ∀ g : Fin m, 0 ≤ ψ g := fun g =>
    le_min (mul_nonneg (by norm_num) (W.weight_nonneg i g)) (by linarith)
  have hlower : (I'.card : ℝ) * (3 * x) ≤ ∑ g ∈ M', ψ g := by
    have hdisjP : Set.PairwiseDisjoint (T : Set (Fin n)) P.bundle :=
      fun a _ b _ hab => P.pairwiseDisjoint hab
    have hsub : T.biUnion P.bundle ⊆ M' := Finset.biUnion_subset.2 hT_sub_M'
    calc
      (I'.card : ℝ) * (3 * x) ≤ (T.card : ℝ) * (3 * x) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hI'_le_T) (by linarith)
      _ = ∑ _r ∈ T, (3 * x) := by simp
      _ ≤ ∑ r ∈ T, ∑ g ∈ P.bundle r, ψ g := Finset.sum_le_sum fun r hr =>
          three_mul_le_capped_sum i hx0 h47 (hPmms r) fun g hg =>
            hweight_le_x g (hT_sub_M' r hr hg)
      _ = ∑ g ∈ T.biUnion P.bundle, ψ g := (Finset.sum_biUnion hdisjP).symm
      _ ≤ ∑ g ∈ M', ψ g := Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hψ_nonneg g
  have hupper : ∑ g ∈ M', ψ g ≤ ((I'.card : ℝ) * 3 - 1) * x := by
    have hdisjX : Set.PairwiseDisjoint (I' : Set (Fin n)) X.bundle :=
      fun a _ b _ hab => X.pairwiseDisjoint hab
    rw [← hM'_eq, Finset.sum_biUnion hdisjX]
    have hsplit : ∑ j ∈ I', ∑ g ∈ X.bundle j, ψ g =
        (∑ g ∈ X.bundle i, ψ g) + ∑ j ∈ I'.erase i, ∑ g ∈ X.bundle j, ψ g :=
      (Finset.add_sum_erase I' (fun j => ∑ g ∈ X.bundle j, ψ g) hi_mem_I').symm
    have hbound_i : ∑ g ∈ X.bundle i, ψ g ≤ 2 * x := by
      calc
        ∑ g ∈ X.bundle i, ψ g ≤ ∑ g ∈ X.bundle i, (2 * W.weight i g) :=
          Finset.sum_le_sum fun g _ => min_le_left _ _
        _ = 2 * W.bundleVal i (X.bundle i) := by rw [← Finset.mul_sum]; rfl
        _ = 2 * x := rfl
    have hbound_other : ∀ j ∈ I'.erase i, ∑ g ∈ X.bundle j, ψ g ≤ 3 * x := by
      intro j _
      by_cases hcard3 : 3 ≤ (X.bundle j).card
      · calc
          ∑ g ∈ X.bundle j, ψ g ≤ ∑ g ∈ X.bundle j, (2 * W.weight i g) :=
            Finset.sum_le_sum fun g _ => min_le_left _ _
          _ = 2 * W.bundleVal i (X.bundle j) := by rw [← Finset.mul_sum]; rfl
          _ ≤ 3 * x := two_mul_bundleVal_le_three_mul_of_card_ge_three hEFX i j hcard3
      · have hcard2 : ((X.bundle j).card : ℝ) ≤ 2 := by
          exact_mod_cast (by omega : (X.bundle j).card ≤ 2)
        calc
          ∑ g ∈ X.bundle j, ψ g ≤ ∑ _g ∈ X.bundle j, (3 / 2 * x) :=
            Finset.sum_le_sum fun g _ => min_le_right _ _
          _ = ((X.bundle j).card : ℝ) * (3 / 2 * x) := by simp
          _ ≤ 2 * (3 / 2 * x) := mul_le_mul_of_nonneg_right hcard2 (by linarith)
          _ = 3 * x := by ring
    have hcard_erase : ((I'.erase i).card : ℝ) = (I'.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi_mem_I', Nat.cast_sub (by omega : 1 ≤ I'.card), Nat.cast_one]
    have hsum_other : ∑ j ∈ I'.erase i, ∑ g ∈ X.bundle j, ψ g ≤ ((I'.card : ℝ) - 1) * (3 * x) := by
      calc
        ∑ j ∈ I'.erase i, ∑ g ∈ X.bundle j, ψ g ≤ ∑ _j ∈ I'.erase i, (3 * x) :=
          Finset.sum_le_sum hbound_other
        _ = ((I'.erase i).card : ℝ) * (3 * x) := by simp
        _ = ((I'.card : ℝ) - 1) * (3 * x) := by rw [hcard_erase]
    linarith
  linarith

end EFXImpliesFourSeventhsMMS

section EFXUpperBound

private def sylvesterWeightNat (n x : ℕ) : ℝ :=
  if x < n then 1806
  else if x < 2 * n then 903
  else if x < 3 * n then 301
  else if x < 4 * n then 43
  else 1

private theorem sylvesterWeightNat_nonneg (n x : ℕ) : 0 ≤ sylvesterWeightNat n x := by
  unfold sylvesterWeightNat
  split_ifs <;> norm_num

private theorem sylvesterWeightNat_le (n x : ℕ) : sylvesterWeightNat n x ≤ 1806 := by
  unfold sylvesterWeightNat
  split_ifs <;> norm_num

private def sylvesterValuation (n : ℕ) : AdditiveValuation n (5 * n) ℝ where
  weight _ g := sylvesterWeightNat n g.val
  weight_nonneg _ g := sylvesterWeightNat_nonneg n g.val

private theorem sylvester_mms_ge (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (3054 : ℝ) ≤ mmsValue (sylvesterValuation n) hn i := by
  let assignP : Fin (5 * n) → Fin n := fun g => ⟨g.val % n, Nat.mod_lt g.val hn⟩
  let P : BundleAllocation n (5 * n) := BundleAllocation.ofAssignment assignP
  refine le_mmsValue_of_partition (sylvesterValuation n) hn i (P := P)
    (BundleAllocation.isComplete_ofAssignment assignP) fun j => ?_
  let f : Fin 5 → Fin (5 * n) := fun t => ⟨t.val * n + j.val, by
    have ht : t.val ≤ 4 := by omega
    have hj := j.isLt
    nlinarith⟩
  have hsub : (Finset.univ.image f) ⊆ P.bundle j := by
    intro g hg
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg
    rw [BundleAllocation.mem_ofAssignment]
    ext
    simp [assignP, f, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hinj : Function.Injective f := by
    intro t₁ t₂ hEq
    have hval : t₁.val * n + j.val = t₂.val * n + j.val := congrArg Fin.val hEq
    have hmul : t₁.val * n = t₂.val * n := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn hmul)
  have hsum_img : (sylvesterValuation n).bundleVal i (Finset.univ.image f) = 3054 := by
    rw [AdditiveValuation.bundleVal, Finset.sum_image (fun _ _ _ _ h => hinj h),
      Fin.sum_univ_five]
    change sylvesterWeightNat n (0 * n + j.val) + sylvesterWeightNat n (1 * n + j.val) +
      sylvesterWeightNat n (2 * n + j.val) + sylvesterWeightNat n (3 * n + j.val) +
      sylvesterWeightNat n (4 * n + j.val) = 3054
    have hj := j.isLt
    have hw0 : sylvesterWeightNat n (0 * n + j.val) = 1806 := by
      unfold sylvesterWeightNat; rw [ite_eq_left (by omega)]
    have hw1 : sylvesterWeightNat n (1 * n + j.val) = 903 := by
      unfold sylvesterWeightNat; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hw2 : sylvesterWeightNat n (2 * n + j.val) = 301 := by
      unfold sylvesterWeightNat
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hw3 : sylvesterWeightNat n (3 * n + j.val) = 43 := by
      unfold sylvesterWeightNat
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    have hw4 : sylvesterWeightNat n (4 * n + j.val) = 1 := by
      unfold sylvesterWeightNat
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    rw [hw0, hw1, hw2, hw3, hw4]
    norm_num
  exact hsum_img ▸ bundleVal_mono (sylvesterValuation n) i hsub

private theorem nat_div_eq_of_bounds {k d t : ℕ} (hd : 0 < d) (hlo : d * t ≤ k)
    (hhi : k < d * t + d) : k / d = t := by
  have h1 : k = d * t + (k - d * t) := by omega
  rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]

private theorem nat_bounds_of_div_eq {k d t : ℕ} (hd : 0 < d) (h : k / d = t) :
    d * t ≤ k ∧ k < d * t + d := by
  have hdm := Nat.div_add_mod k d
  have hlt := Nat.mod_lt k hd
  rw [h] at hdm
  omega

private theorem nat_div_lt_of_lt_mul {k d q : ℕ} (_hd : 0 < d) (h : k < d * q) : k / d < q := by
  have hdm := Nat.div_add_mod k d
  by_contra hge
  push Not at hge
  have hmul : d * q ≤ d * (k / d) := Nat.mul_le_mul_left d hge
  omega

/-- Bundle assignment index for the 5-term Sylvester EFX counterexample, parameterized by
quotients and remainders so arithmetic proofs stay purely linear. -/
private def sylvesterAssignCore (n q3 q4 q5 q6 r3 r4 r5 r6 x : ℕ) : ℕ :=
  let L := r3 + r4 + r5 + r6
  let Q := q3 + q4 + q5 + q6
  let b1 := n - L - 2 * Q
  if x < n then
    if x < b1 then x
    else if x < b1 + 2 * Q then b1 + (x - b1) / 2
    else b1 + Q + (x - b1 - 2 * Q)
  else if x < 2 * n then
    let k := x - n
    if k < 3 * q3 then b1 + Q + L + k / 3
    else b1 + Q + (k - 3 * q3)
  else if x < 3 * n then
    let k := x - 2 * n
    if k < 7 * q4 then b1 + Q + L + q3 + k / 7
    else b1 + Q + r3 + (k - 7 * q4)
  else if x < 4 * n then
    let k := x - 3 * n
    if k < 43 * q5 then b1 + Q + L + q3 + q4 + k / 43
    else b1 + Q + r3 + r4 + (k - 43 * q5)
  else
    let k := x - 4 * n
    if k < 1807 * q6 then b1 + Q + L + q3 + q4 + q5 + k / 1807
    else b1 + Q + r3 + r4 + r5 + (k - 1807 * q6)

private def sylvesterAssign (n x : ℕ) : ℕ :=
  sylvesterAssignCore n (n / 3) (n / 7) (n / 43) (n / 1807) (n % 3) (n % 7) (n % 43) (n % 1807) x

private theorem sylvester_param_bound {n : ℕ} (hn : 3030105897 ≤ n) :
    (n % 3 + n % 7 + n % 43 + n % 1807) +
      2 * (n / 3 + n / 7 + n / 43 + n / 1807) + 1 ≤ n := by
  have h3 := Nat.mul_div_le n 3
  have h4 := Nat.mul_div_le n 7
  have h5 := Nat.mul_div_le n 43
  have h6 := Nat.mul_div_le n 1807
  have r3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  have r4 : n % 7 < 7 := Nat.mod_lt n (by decide)
  have r5 : n % 43 < 43 := Nat.mod_lt n (by decide)
  have r6 : n % 1807 < 1807 := Nat.mod_lt n (by decide)
  have hQ : 1631721 * (2 * (n / 3 + n / 7 + n / 43 + n / 1807)) ≤ 1631720 * n := by
    calc
      1631721 * (2 * (n / 3 + n / 7 + n / 43 + n / 1807))
          = 2 * (543907 * (3 * (n / 3)) + 233103 * (7 * (n / 7)) +
              37947 * (43 * (n / 43)) + 903 * (1807 * (n / 1807))) := by ring
      _ ≤ 2 * (543907 * n + 233103 * n + 37947 * n + 903 * n) := by
          gcongr
      _ = 1631720 * n := by ring
  have hrem : 1857 * 1631721 ≤ n := by omega
  have hdiff : 1857 ≤ n - 2 * (n / 3 + n / 7 + n / 43 + n / 1807) := by
    have hmul : 1631721 * 1857 ≤ 1631721 * (n - 2 * (n / 3 + n / 7 + n / 43 + n / 1807)) := by
      have hle : 2 * (n / 3 + n / 7 + n / 43 + n / 1807) ≤ n := by
        have : 1631721 * (2 * (n / 3 + n / 7 + n / 43 + n / 1807)) ≤ 1631721 * n := by omega
        exact Nat.le_of_mul_le_mul_left this (by decide)
      rw [Nat.mul_sub]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  omega

private theorem sylvesterAssignCore_lt {n q3 q4 q5 q6 r3 r4 r5 r6 x : ℕ}
    (hp : (r3 + r4 + r5 + r6) + 2 * (q3 + q4 + q5 + q6) + 1 ≤ n)
    (hd3 : 3 * q3 + r3 = n) (hd4 : 7 * q4 + r4 = n)
    (hd5 : 43 * q5 + r5 = n) (hd6 : 1807 * q6 + r6 = n) (hx : x < 5 * n) :
    sylvesterAssignCore n q3 q4 q5 q6 r3 r4 r5 r6 x < n := by
  unfold sylvesterAssignCore
  dsimp only
  set L := r3 + r4 + r5 + r6
  set Q := q3 + q4 + q5 + q6
  set b1 := n - L - 2 * Q
  by_cases h0 : x < n
  · rw [ite_eq_left h0]
    by_cases ha : x < b1
    · rw [ite_eq_left ha]; omega
    · rw [ite_eq_right ha]
      by_cases hb : x < b1 + 2 * Q
      · rw [ite_eq_left hb]
        have hlt := nat_div_lt_of_lt_mul (k := x - b1) (d := 2) (q := Q) (by decide) (by omega)
        omega
      · rw [ite_eq_right hb]; omega
  · rw [ite_eq_right h0]
    by_cases h1 : x < 2 * n
    · rw [ite_eq_left h1]
      by_cases ha : x - n < 3 * q3
      · rw [ite_eq_left ha]
        have hlt := nat_div_lt_of_lt_mul (k := x - n) (d := 3) (q := q3) (by decide) ha
        omega
      · rw [ite_eq_right ha]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : x < 3 * n
      · rw [ite_eq_left h2]
        by_cases ha : x - 2 * n < 7 * q4
        · rw [ite_eq_left ha]
          have hlt := nat_div_lt_of_lt_mul (k := x - 2 * n) (d := 7) (q := q4) (by decide) ha
          omega
        · rw [ite_eq_right ha]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : x < 4 * n
        · rw [ite_eq_left h3]
          by_cases ha : x - 3 * n < 43 * q5
          · rw [ite_eq_left ha]
            have hlt := nat_div_lt_of_lt_mul (k := x - 3 * n) (d := 43) (q := q5) (by decide) ha
            omega
          · rw [ite_eq_right ha]; omega
        · rw [ite_eq_right h3]
          by_cases ha : x - 4 * n < 1807 * q6
          · rw [ite_eq_left ha]
            have hlt := nat_div_lt_of_lt_mul (k := x - 4 * n) (d := 1807) (q := q6) (by decide) ha
            omega
          · rw [ite_eq_right ha]; omega

private theorem sylvesterAssign_lt {n x : ℕ} (hN : 3030105897 ≤ n) (hx : x < 5 * n) :
    sylvesterAssign n x < n :=
  sylvesterAssignCore_lt (sylvester_param_bound hN) (Nat.div_add_mod n 3) (Nat.div_add_mod n 7)
    (Nat.div_add_mod n 43) (Nat.div_add_mod n 1807) hx

private theorem sylvesterAssignCore_cases {n q3 q4 q5 q6 r3 r4 r5 r6 x j : ℕ}
    (hp : (r3 + r4 + r5 + r6) + 2 * (q3 + q4 + q5 + q6) + 1 ≤ n)
    (hd3 : 3 * q3 + r3 = n) (hd4 : 7 * q4 + r4 = n)
    (hd5 : 43 * q5 + r5 = n) (hd6 : 1807 * q6 + r6 = n)
    (hx : x < 5 * n) (heq : sylvesterAssignCore n q3 q4 q5 q6 r3 r4 r5 r6 x = j) :
    let L := r3 + r4 + r5 + r6; let Q := q3 + q4 + q5 + q6; let b1 := n - L - 2 * Q
    (j < b1 ∧ x = j) ∨
    (b1 ≤ j ∧ j < b1 + Q ∧ (x = b1 + 2 * (j - b1) ∨ x = b1 + 2 * (j - b1) + 1)) ∨
    (b1 + Q ≤ j ∧ j < b1 + Q + L ∧
      (x = b1 + 2 * Q + (j - b1 - Q) ∨
       (j - b1 - Q < r3 ∧ x = n + 3 * q3 + (j - b1 - Q)) ∨
       (r3 ≤ j - b1 - Q ∧ j - b1 - Q < r3 + r4 ∧ x = 2 * n + 7 * q4 + (j - b1 - Q - r3)) ∨
       (r3 + r4 ≤ j - b1 - Q ∧ j - b1 - Q < r3 + r4 + r5 ∧
         x = 3 * n + 43 * q5 + (j - b1 - Q - r3 - r4)) ∨
       (r3 + r4 + r5 ≤ j - b1 - Q ∧ x = 4 * n + 1807 * q6 + (j - b1 - Q - r3 - r4 - r5)))) ∨
    (b1 + Q + L ≤ j ∧ j < b1 + Q + L + q3 ∧
      n + 3 * (j - (b1 + Q + L)) ≤ x ∧ x < n + 3 * (j - (b1 + Q + L)) + 3) ∨
    (b1 + Q + L + q3 ≤ j ∧ j < b1 + Q + L + q3 + q4 ∧
      2 * n + 7 * (j - (b1 + Q + L + q3)) ≤ x ∧ x < 2 * n + 7 * (j - (b1 + Q + L + q3)) + 7) ∨
    (b1 + Q + L + q3 + q4 ≤ j ∧ j < b1 + Q + L + q3 + q4 + q5 ∧
      3 * n + 43 * (j - (b1 + Q + L + q3 + q4)) ≤ x ∧
        x < 3 * n + 43 * (j - (b1 + Q + L + q3 + q4)) + 43) ∨
    (b1 + Q + L + q3 + q4 + q5 ≤ j ∧ j < n ∧
      4 * n + 1807 * (j - (b1 + Q + L + q3 + q4 + q5)) ≤ x ∧
        x < 4 * n + 1807 * (j - (b1 + Q + L + q3 + q4 + q5)) + 1807) := by
  unfold sylvesterAssignCore at heq
  dsimp only at heq ⊢
  set L := r3 + r4 + r5 + r6
  set Q := q3 + q4 + q5 + q6
  set b1 := n - L - 2 * Q
  by_cases h0 : x < n
  · rw [ite_eq_left h0] at heq
    by_cases ha : x < b1
    · rw [ite_eq_left ha] at heq
      exact Or.inl ⟨by omega, heq⟩
    · rw [ite_eq_right ha] at heq
      by_cases hb : x < b1 + 2 * Q
      · rw [ite_eq_left hb] at heq
        have hlt := nat_div_lt_of_lt_mul (k := x - b1) (d := 2) (q := Q) (by decide) (by omega)
        have hbd := nat_bounds_of_div_eq (k := x - b1) (d := 2) (t := j - b1) (by decide) (by omega)
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · rw [ite_eq_right hb] at heq
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩))
  · rw [ite_eq_right h0] at heq
    by_cases h1 : x < 2 * n
    · rw [ite_eq_left h1] at heq
      by_cases ha : x - n < 3 * q3
      · rw [ite_eq_left ha] at heq
        have hlt := nat_div_lt_of_lt_mul (k := x - n) (d := 3) (q := q3) (by decide) ha
        have hbd := nat_bounds_of_div_eq (k := x - n) (d := 3) (t := j - (b1 + Q + L))
          (by decide) (by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
      · rw [ite_eq_right ha] at heq
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩))
    · rw [ite_eq_right h1] at heq
      by_cases h2 : x < 3 * n
      · rw [ite_eq_left h2] at heq
        by_cases ha : x - 2 * n < 7 * q4
        · rw [ite_eq_left ha] at heq
          have hlt := nat_div_lt_of_lt_mul (k := x - 2 * n) (d := 7) (q := q4) (by decide) ha
          have hbd := nat_bounds_of_div_eq (k := x - 2 * n) (d := 7) (t := j - (b1 + Q + L + q3))
            (by decide) (by omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))
        · rw [ite_eq_right ha] at heq
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega,
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩))
      · rw [ite_eq_right h2] at heq
        by_cases h3 : x < 4 * n
        · rw [ite_eq_left h3] at heq
          by_cases ha : x - 3 * n < 43 * q5
          · rw [ite_eq_left ha] at heq
            have hlt := nat_div_lt_of_lt_mul (k := x - 3 * n) (d := 43) (q := q5) (by decide) ha
            have hbd := nat_bounds_of_div_eq (k := x - 3 * n) (d := 43)
              (t := j - (b1 + Q + L + q3 + q4)) (by decide) (by omega)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by omega, by omega, by omega, by omega⟩)))))
          · rw [ite_eq_right ha] at heq
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩))
        · rw [ite_eq_right h3] at heq
          by_cases ha : x - 4 * n < 1807 * q6
          · rw [ite_eq_left ha] at heq
            have hlt := nat_div_lt_of_lt_mul (k := x - 4 * n) (d := 1807) (q := q6) (by decide) ha
            have hbd := nat_bounds_of_div_eq (k := x - 4 * n) (d := 1807)
              (t := j - (b1 + Q + L + q3 + q4 + q5)) (by decide) (by omega)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by omega, by omega, by omega, by omega⟩)))))
          · rw [ite_eq_right ha] at heq
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩))

/-- Helper for symbolic cardinality & sum bounds on contiguous blocks `Finset.range k` mapped into
`Fin (5 * n)`, avoiding kernel evaluation of large `Fin k` universes. -/
private theorem block_bundleVal_ge {n : ℕ} (i : Fin n) {B : Finset (Fin (5 * n))}
    {base k : ℕ} (hbound : base + k ≤ 5 * n) {w : ℝ}
    (hmem : ∀ (a : ℕ) (ha : a < k), (⟨base + a, by omega⟩ : Fin (5 * n)) ∈ B)
    (hw : ∀ a < k, sylvesterWeightNat n (base + a) = w) :
    (k : ℝ) * w ≤ (sylvesterValuation n).bundleVal i B := by
  have h5n : 0 < 5 * n := by have := i.pos; omega
  let g : ℕ → Fin (5 * n) := fun a =>
    if h : a < k then ⟨base + a, by omega⟩ else ⟨0, h5n⟩
  let S : Finset (Fin (5 * n)) := (Finset.range k).image g
  have hsub : S ⊆ B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have hak : a < k := Finset.mem_range.1 ha
    simpa [g, dite_eq_left hak] using hmem a hak
  have hinj : Set.InjOn g (Finset.range k) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    have h1 : a₁ < k := Finset.mem_range.1 ha₁
    have h2 : a₂ < k := Finset.mem_range.1 ha₂
    simp only [g, dite_eq_left h1, dite_eq_left h2, Fin.ext_iff] at hEq
    omega
  have hsumS : (sylvesterValuation n).bundleVal i S = (k : ℝ) * w := by
    rw [AdditiveValuation.bundleVal, Finset.sum_image hinj]
    have hcongr : ∀ a ∈ Finset.range k, (sylvesterValuation n).weight i (g a) = w := by
      intro a ha
      have hak : a < k := Finset.mem_range.1 ha
      simp only [sylvesterValuation, g, dite_eq_left hak]
      exact hw a hak
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact hsumS ▸ bundleVal_mono (sylvesterValuation n) i hsub

private theorem block_sdiff_bundleVal_le {n : ℕ} (i : Fin n) {B : Finset (Fin (5 * n))}
    {g : Fin (5 * n)} (hg : g ∈ B) {base k : ℕ} {w : ℝ} (hw0 : 0 ≤ w)
    (hsub : ∀ x ∈ B, base ≤ x.val ∧ x.val < base + k)
    (hw : ∀ x ∈ B, sylvesterWeightNat n x.val ≤ w) :
    (sylvesterValuation n).bundleVal i (B \ {g}) ≤ ((k - 1 : ℕ) : ℝ) * w := by
  have hcard : B.card ≤ k := by
    have hinj : Set.InjOn (fun x : Fin (5 * n) => x.val - base) B := by
      intro x₁ hx₁ x₂ hx₂ hEq
      dsimp only at hEq
      have h1 := hsub x₁ hx₁
      have h2 := hsub x₂ hx₂
      exact Fin.ext (by omega)
    have hmaps : Set.MapsTo (fun x : Fin (5 * n) => x.val - base) B (Finset.range k) := by
      intro x hx
      have h1 := hsub x hx
      exact Finset.mem_range.2 (by dsimp only; omega)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range k)
  have hcardsdiff : (B \ {g}).card ≤ k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton]
    omega
  calc
    (sylvesterValuation n).bundleVal i (B \ {g}) ≤ ∑ _x ∈ B \ {g}, w :=
      Finset.sum_le_sum fun x hx => hw x (Finset.mem_sdiff.1 hx).1
    _ = ((B \ {g}).card : ℝ) * w := by simp
    _ ≤ ((k - 1 : ℕ) : ℝ) * w := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardsdiff) hw0

private theorem sylvester_block_ge_large {n q3 q4 q5 q6 r3 r4 r5 r6 : ℕ}
    (i j : Fin n) {B : Finset (Fin (5 * n))}
    (hp : (r3 + r4 + r5 + r6) + 2 * (q3 + q4 + q5 + q6) + 1 ≤ n)
    (hd3 : 3 * q3 + r3 = n) (hd4 : 7 * q4 + r4 = n)
    (hd5 : 43 * q5 + r5 = n) (hd6 : 1807 * q6 + r6 = n)
    (hmem_of : ∀ (x : ℕ) (hx : x < 5 * n),
      sylvesterAssignCore n q3 q4 q5 q6 r3 r4 r5 r6 x = j.val → (⟨x, hx⟩ : Fin (5 * n)) ∈ B)
    (hj_ge : n - (r3 + r4 + r5 + r6) - 2 * (q3 + q4 + q5 + q6) + (q3 + q4 + q5 + q6) +
      (r3 + r4 + r5 + r6) ≤ j.val) :
    (1806 : ℝ) ≤ (sylvesterValuation n).bundleVal i B := by
  have hj := j.isLt
  set L := r3 + r4 + r5 + r6; set Q := q3 + q4 + q5 + q6; set b1 := n - L - 2 * Q
  by_cases h3 : j.val < b1 + Q + L + q3
  · let t := j.val - (b1 + Q + L)
    have ht : t < q3 := by clear hd3 hd4 hd5 hd6; omega
    have hmul : 3 * t + 3 ≤ 3 * q3 := by have := Nat.mul_le_mul_left 3 ht; omega
    have hge := block_bundleVal_ge (n := n) i (B := B) (base := n + 3 * t)
      (k := 3) (by clear hd4 hd5 hd6; omega) (w := 903)
      (fun a ha => hmem_of (n + 3 * t + a) (by clear hd4 hd5 hd6; omega) (by
        rw [sylvesterAssignCore]; dsimp only
        rw [ite_eq_right (by clear hd4 hd5 hd6; omega), ite_eq_left (by clear hd4 hd5 hd6; omega),
          ite_eq_left (by clear hd4 hd5 hd6; omega)]
        have hdiv := nat_div_eq_of_bounds (k := n + 3 * t + a - n) (d := 3) (t := t)
          (by decide) (by omega) (by omega)
        clear hd3 hd4 hd5 hd6; omega))
      (fun a ha => by
        unfold sylvesterWeightNat
        rw [ite_eq_right (by clear hd4 hd5 hd6; omega), ite_eq_left (by clear hd4 hd5 hd6; omega)])
    norm_num at hge; linarith
  · by_cases h4 : j.val < b1 + Q + L + q3 + q4
    · let t := j.val - (b1 + Q + L + q3)
      have ht : t < q4 := by clear hd3 hd4 hd5 hd6; omega
      have hmul : 7 * t + 7 ≤ 7 * q4 := by have := Nat.mul_le_mul_left 7 ht; omega
      have hge := block_bundleVal_ge (n := n) i (B := B) (base := 2 * n + 7 * t)
        (k := 7) (by clear hd3 hd5 hd6; omega) (w := 301)
        (fun a ha => hmem_of (2 * n + 7 * t + a) (by clear hd3 hd5 hd6; omega) (by
          rw [sylvesterAssignCore]; dsimp only
          rw [ite_eq_right (by clear hd3 hd5 hd6; omega),
            ite_eq_right (by clear hd3 hd5 hd6; omega),
            ite_eq_left (by clear hd3 hd5 hd6; omega),
            ite_eq_left (by clear hd3 hd5 hd6; omega)]
          have hdiv := nat_div_eq_of_bounds (k := 2 * n + 7 * t + a - 2 * n) (d := 7) (t := t)
            (by decide) (by omega) (by omega)
          clear hd3 hd4 hd5 hd6; omega))
        (fun a ha => by
          unfold sylvesterWeightNat
          rw [ite_eq_right (by clear hd3 hd5 hd6; omega),
            ite_eq_right (by clear hd3 hd5 hd6; omega),
            ite_eq_left (by clear hd3 hd5 hd6; omega)])
      norm_num at hge; linarith
    · by_cases h5 : j.val < b1 + Q + L + q3 + q4 + q5
      · let t := j.val - (b1 + Q + L + q3 + q4)
        have ht : t < q5 := by clear hd3 hd4 hd5 hd6; omega
        have hmul : 43 * t + 43 ≤ 43 * q5 := by have := Nat.mul_le_mul_left 43 ht; omega
        have hge := block_bundleVal_ge (n := n) i (B := B) (base := 3 * n + 43 * t)
          (k := 43) (by clear hd3 hd4 hd6; omega) (w := 43)
          (fun a ha => hmem_of (3 * n + 43 * t + a) (by clear hd3 hd4 hd6; omega) (by
            rw [sylvesterAssignCore]; dsimp only
            rw [ite_eq_right (by clear hd3 hd4 hd6; omega),
              ite_eq_right (by clear hd3 hd4 hd6; omega),
              ite_eq_right (by clear hd3 hd4 hd6; omega),
              ite_eq_left (by clear hd3 hd4 hd6; omega),
              ite_eq_left (by clear hd3 hd4 hd6; omega)]
            have hdiv := nat_div_eq_of_bounds (k := 3 * n + 43 * t + a - 3 * n) (d := 43)
              (t := t) (by decide) (by omega) (by omega)
            clear hd3 hd4 hd5 hd6; omega))
          (fun a ha => by
            unfold sylvesterWeightNat
            rw [ite_eq_right (by clear hd3 hd4 hd6; omega),
              ite_eq_right (by clear hd3 hd4 hd6; omega),
              ite_eq_right (by clear hd3 hd4 hd6; omega),
              ite_eq_left (by clear hd3 hd4 hd6; omega)])
        norm_num at hge; linarith
      · let t := j.val - (b1 + Q + L + q3 + q4 + q5)
        have ht : t < q6 := by clear hd3 hd4 hd5 hd6; omega
        have hmul : 1807 * t + 1807 ≤ 1807 * q6 := by have := Nat.mul_le_mul_left 1807 ht; omega
        have hge := block_bundleVal_ge (n := n) i (B := B)
          (base := 4 * n + 1807 * t) (k := 1807) (by clear hd3 hd4 hd5; omega) (w := 1)
          (fun a ha => hmem_of (4 * n + 1807 * t + a) (by clear hd3 hd4 hd5; omega) (by
            rw [sylvesterAssignCore]; dsimp only
            rw [ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_left (by clear hd3 hd4 hd5; omega)]
            have hdiv := nat_div_eq_of_bounds (k := 4 * n + 1807 * t + a - 4 * n) (d := 1807)
              (t := t) (by decide) (by omega) (by omega)
            clear hd3 hd4 hd5 hd6; omega))
          (fun a ha => by
            unfold sylvesterWeightNat
            rw [ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_right (by clear hd3 hd4 hd5; omega),
              ite_eq_right (by clear hd3 hd4 hd5; omega)])
        norm_num at hge; linarith

private theorem sylvester_block_ge {n : ℕ} (hN : 3030105897 ≤ n) (i j : Fin n) :
    let f : Fin (5 * n) → Fin n := fun g => ⟨sylvesterAssign n g.val, sylvesterAssign_lt hN g.isLt⟩
    (1806 : ℝ) ≤
      (sylvesterValuation n).bundleVal i ((BundleAllocation.ofAssignment f).bundle j) := by
  intro f
  have hp := sylvester_param_bound hN
  have hd3 := Nat.div_add_mod n 3
  have hd4 := Nat.div_add_mod n 7
  have hd5 := Nat.div_add_mod n 43
  have hd6 := Nat.div_add_mod n 1807
  have hj := j.isLt
  let W := sylvesterValuation n
  let X := BundleAllocation.ofAssignment f
  change (1806 : ℝ) ≤ W.bundleVal i (X.bundle j)
  have hmem_of : ∀ (x : ℕ) (hx : x < 5 * n), sylvesterAssign n x = j.val →
      (⟨x, hx⟩ : Fin (5 * n)) ∈ X.bundle j := fun x hx hEq => by
    rw [BundleAllocation.mem_ofAssignment]
    exact Fin.ext hEq
  generalize hq3 : n / 3 = q3, hq4 : n / 7 = q4, hq5 : n / 43 = q5, hq6 : n / 1807 = q6,
    hr3 : n % 3 = r3, hr4 : n % 7 = r4, hr5 : n % 43 = r5, hr6 : n % 1807 = r6 at hp hd3 hd4 hd5 hd6
  have hcore : ∀ x : ℕ, sylvesterAssign n x = sylvesterAssignCore n q3 q4 q5 q6 r3 r4 r5 r6 x :=
    fun x => by simp only [sylvesterAssign, hq3, hq4, hq5, hq6, hr3, hr4, hr5, hr6]
  clear hq3 hq4 hq5 hq6 hr3 hr4 hr5 hr6
  set L := r3 + r4 + r5 + r6; set Q := q3 + q4 + q5 + q6; set b1 := n - L - 2 * Q
  by_cases h0 : j.val < b1
  · let g₁ : Fin (5 * n) := ⟨j.val, by omega⟩
    have hmem : g₁ ∈ X.bundle j := hmem_of j.val (by omega) (by
      rw [hcore, sylvesterAssignCore]; dsimp only
      rw [ite_eq_left (by omega), ite_eq_left h0])
    have hw : W.weight i g₁ = 1806 := by
      simp only [W, sylvesterValuation, sylvesterWeightNat, g₁, ite_eq_left (by omega : j.val < n)]
    exact hw ▸ Finset.single_le_sum (fun g _ => W.weight_nonneg i g) hmem
  · by_cases h1 : j.val < b1 + Q
    · let x := b1 + 2 * (j.val - b1)
      let g₁ : Fin (5 * n) := ⟨x, by omega⟩
      have hmem : g₁ ∈ X.bundle j := hmem_of x (by omega) (by
        rw [hcore, sylvesterAssignCore]; dsimp only
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hdiv := nat_div_eq_of_bounds (k := x - b1) (d := 2) (t := j.val - b1)
          (by decide) (by omega) (by omega)
        omega)
      have hw : W.weight i g₁ = 1806 := by
        simp only [W, sylvesterValuation, sylvesterWeightNat, g₁, ite_eq_left (by omega : x < n)]
      exact hw ▸ Finset.single_le_sum (fun g _ => W.weight_nonneg i g) hmem
    · by_cases h2 : j.val < b1 + Q + L
      · let x := b1 + 2 * Q + (j.val - b1 - Q)
        let g₁ : Fin (5 * n) := ⟨x, by omega⟩
        have hmem : g₁ ∈ X.bundle j := hmem_of x (by omega) (by
          rw [hcore, sylvesterAssignCore]; dsimp only
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega)
        have hw : W.weight i g₁ = 1806 := by
          simp only [W, sylvesterValuation, sylvesterWeightNat, g₁, ite_eq_left (by omega : x < n)]
        exact hw ▸ Finset.single_le_sum (fun g _ => W.weight_nonneg i g) hmem
      · exact sylvester_block_ge_large i j hp hd3 hd4 hd5 hd6
          (fun x hx hEq => hmem_of x hx ((hcore x).trans hEq)) (by omega)

private theorem sylvester_sdiff_le {n : ℕ} (hN : 3030105897 ≤ n) (i j : Fin n)
    (g : Fin (5 * n)) :
    let f : Fin (5 * n) → Fin n := fun x => ⟨sylvesterAssign n x.val, sylvesterAssign_lt hN x.isLt⟩
    g ∈ (BundleAllocation.ofAssignment f).bundle j →
      (sylvesterValuation n).bundleVal i
        ((BundleAllocation.ofAssignment f).bundle j \ {g}) ≤ 1806 := by
  intro f hg
  have hp := sylvester_param_bound hN
  have hd3 := Nat.div_add_mod n 3
  have hd4 := Nat.div_add_mod n 7
  have hd5 := Nat.div_add_mod n 43
  have hd6 := Nat.div_add_mod n 1807
  have hj := j.isLt
  let W := sylvesterValuation n
  let X := BundleAllocation.ofAssignment f
  change W.bundleVal i (X.bundle j \ {g}) ≤ 1806
  generalize hq3 : n / 3 = q3, hq4 : n / 7 = q4, hq5 : n / 43 = q5, hq6 : n / 1807 = q6,
    hr3 : n % 3 = r3, hr4 : n % 7 = r4, hr5 : n % 43 = r5, hr6 : n % 1807 = r6 at hp hd3 hd4 hd5 hd6
  have hcases : ∀ x ∈ X.bundle j,
      let L := r3 + r4 + r5 + r6; let Q := q3 + q4 + q5 + q6; let b1 := n - L - 2 * Q
      (j.val < b1 ∧ x.val = j.val) ∨
      (b1 ≤ j.val ∧ j.val < b1 + Q ∧
        (x.val = b1 + 2 * (j.val - b1) ∨ x.val = b1 + 2 * (j.val - b1) + 1)) ∨
      (b1 + Q ≤ j.val ∧ j.val < b1 + Q + L ∧
        (x.val = b1 + 2 * Q + (j.val - b1 - Q) ∨
         (j.val - b1 - Q < r3 ∧ x.val = n + 3 * q3 + (j.val - b1 - Q)) ∨
         (r3 ≤ j.val - b1 - Q ∧ j.val - b1 - Q < r3 + r4 ∧
           x.val = 2 * n + 7 * q4 + (j.val - b1 - Q - r3)) ∨
         (r3 + r4 ≤ j.val - b1 - Q ∧ j.val - b1 - Q < r3 + r4 + r5 ∧
           x.val = 3 * n + 43 * q5 + (j.val - b1 - Q - r3 - r4)) ∨
         (r3 + r4 + r5 ≤ j.val - b1 - Q ∧
           x.val = 4 * n + 1807 * q6 + (j.val - b1 - Q - r3 - r4 - r5)))) ∨
      (b1 + Q + L ≤ j.val ∧ j.val < b1 + Q + L + q3 ∧
        n + 3 * (j.val - (b1 + Q + L)) ≤ x.val ∧ x.val < n + 3 * (j.val - (b1 + Q + L)) + 3) ∨
      (b1 + Q + L + q3 ≤ j.val ∧ j.val < b1 + Q + L + q3 + q4 ∧
        2 * n + 7 * (j.val - (b1 + Q + L + q3)) ≤ x.val ∧
          x.val < 2 * n + 7 * (j.val - (b1 + Q + L + q3)) + 7) ∨
      (b1 + Q + L + q3 + q4 ≤ j.val ∧ j.val < b1 + Q + L + q3 + q4 + q5 ∧
        3 * n + 43 * (j.val - (b1 + Q + L + q3 + q4)) ≤ x.val ∧
          x.val < 3 * n + 43 * (j.val - (b1 + Q + L + q3 + q4)) + 43) ∨
      (b1 + Q + L + q3 + q4 + q5 ≤ j.val ∧ j.val < n ∧
        4 * n + 1807 * (j.val - (b1 + Q + L + q3 + q4 + q5)) ≤ x.val ∧
          x.val < 4 * n + 1807 * (j.val - (b1 + Q + L + q3 + q4 + q5)) + 1807) := by
    intro x hx
    have hEq : sylvesterAssignCore n q3 q4 q5 q6 r3 r4 r5 r6 x.val = j.val := by
      have hv := congrArg Fin.val (BundleAllocation.mem_ofAssignment.1 hx)
      simpa only [f, sylvesterAssign, hq3, hq4, hq5, hq6, hr3, hr4, hr5, hr6] using hv
    exact sylvesterAssignCore_cases hp hd3 hd4 hd5 hd6 x.isLt hEq
  clear hq3 hq4 hq5 hq6 hr3 hr4 hr5 hr6
  set L := r3 + r4 + r5 + r6; set Q := q3 + q4 + q5 + q6; set b1 := n - L - 2 * Q
  by_cases h0 : j.val < b1
  · have hx_eq : ∀ x ∈ X.bundle j, x.val = j.val := fun x hx => by
      rcases hcases x hx with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact h | omega
    have hemp : X.bundle j \ {g} = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and, not_not]
      intro hx
      exact Fin.ext ((hx_eq x hx).trans (hx_eq g hg).symm)
    rw [hemp, W.bundleVal_empty]; norm_num
  · by_cases h1 : j.val < b1 + Q
    · let S : Finset (Fin (5 * n)) :=
        {⟨b1 + 2 * (j.val - b1), by omega⟩, ⟨b1 + 2 * (j.val - b1) + 1, by omega⟩}
      have hsub : X.bundle j ⊆ S := fun x hx => by
        have hxv : x.val = b1 + 2 * (j.val - b1) ∨ x.val = b1 + 2 * (j.val - b1) + 1 := by
          rcases hcases x hx with
            ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            first | exact h | omega
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hxv
      have hcardsdiff : (X.bundle j \ {g}).card ≤ 1 := by
        have hcard : (X.bundle j).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        have hs := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg)
        change (X.bundle j \ {g}).card =
          (X.bundle j).card - ({g} : Finset (Fin (5 * n))).card at hs
        rw [Finset.card_singleton] at hs
        omega
      calc
        W.bundleVal i (X.bundle j \ {g}) ≤ ∑ _x ∈ X.bundle j \ {g}, (1806 : ℝ) :=
          Finset.sum_le_sum fun x _ => sylvesterWeightNat_le n x.val
        _ = ((X.bundle j \ {g}).card : ℝ) * 1806 := by simp
        _ ≤ 1 * 1806 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardsdiff) (by norm_num)
        _ = 1806 := by ring
    · by_cases h2 : j.val < b1 + Q + L
      · let off := j.val - b1 - Q
        let x₁ : Fin (5 * n) := ⟨b1 + 2 * Q + off, by omega⟩
        let x₂ : Fin (5 * n) :=
          if ho3 : off < r3 then ⟨n + 3 * q3 + off, by omega⟩
          else if ho4 : off < r3 + r4 then ⟨2 * n + 7 * q4 + (off - r3), by omega⟩
          else if ho5 : off < r3 + r4 + r5 then ⟨3 * n + 43 * q5 + (off - r3 - r4), by omega⟩
          else ⟨4 * n + 1807 * q6 + (off - r3 - r4 - r5), by omega⟩
        have hsub : X.bundle j ⊆ {x₁, x₂} := fun x hx => by
          have hxv : x.val = b1 + 2 * Q + off ∨
              (off < r3 ∧ x.val = n + 3 * q3 + off) ∨
              (r3 ≤ off ∧ off < r3 + r4 ∧ x.val = 2 * n + 7 * q4 + (off - r3)) ∨
              (r3 + r4 ≤ off ∧ off < r3 + r4 + r5 ∧ x.val = 3 * n + 43 * q5 + (off - r3 - r4)) ∨
              (r3 + r4 + r5 ≤ off ∧ x.val = 4 * n + 1807 * q6 + (off - r3 - r4 - r5)) := by
            rcases hcases x hx with
              ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              first | exact h | omega
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          rcases hxv with hx1 | ⟨ho, hx2⟩ | ⟨ho1, ho2, hx2⟩ | ⟨ho1, ho2, hx2⟩ | ⟨ho1, hx2⟩
          · exact Or.inl hx1
          · right; dsimp only [x₂]; rw [dite_eq_left ho]; exact hx2
          · right; dsimp only [x₂]; rw [dite_eq_right (by omega), dite_eq_left ho2]; exact hx2
          · right; dsimp only [x₂]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ho2]; exact hx2
          · right; dsimp only [x₂]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            exact hx2
        have hcardsdiff : (X.bundle j \ {g}).card ≤ 1 := by
          have hcard : (X.bundle j).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
          have hs := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg)
          change (X.bundle j \ {g}).card =
            (X.bundle j).card - ({g} : Finset (Fin (5 * n))).card at hs
          rw [Finset.card_singleton] at hs
          omega
        calc
          W.bundleVal i (X.bundle j \ {g}) ≤ ∑ _x ∈ X.bundle j \ {g}, (1806 : ℝ) :=
            Finset.sum_le_sum fun x _ => sylvesterWeightNat_le n x.val
          _ = ((X.bundle j \ {g}).card : ℝ) * 1806 := by simp
          _ ≤ 1 * 1806 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardsdiff) (by norm_num)
          _ = 1806 := by ring
      · by_cases h3 : j.val < b1 + Q + L + q3
        · let t := j.val - (b1 + Q + L)
          have hxr : ∀ x ∈ X.bundle j, n + 3 * t ≤ x.val ∧ x.val < n + 3 * t + 3 := fun x hx => by
            rcases hcases x hx with
              ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              first | exact ⟨h1, h2⟩ | omega
          have hle := block_sdiff_bundleVal_le (n := n) i (B := X.bundle j) hg (base := n + 3 * t)
            (k := 3) (w := 903) (by norm_num) hxr
            (fun x hx => by
              have := hxr x hx
              unfold sylvesterWeightNat
              rw [ite_eq_right (by omega), ite_eq_left (by omega)])
          norm_num at hle; linarith
        · by_cases h4 : j.val < b1 + Q + L + q3 + q4
          · let t := j.val - (b1 + Q + L + q3)
            have hxr : ∀ x ∈ X.bundle j, 2 * n + 7 * t ≤ x.val ∧ x.val < 2 * n + 7 * t + 7 :=
              fun x hx => by
                rcases hcases x hx with
                  ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                  first | exact ⟨h1, h2⟩ | omega
            have hle := block_sdiff_bundleVal_le (n := n) i (B := X.bundle j) hg
              (base := 2 * n + 7 * t) (k := 7) (w := 301) (by norm_num) hxr
              (fun x hx => by
                have := hxr x hx
                unfold sylvesterWeightNat
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])
            norm_num at hle; linarith
          · by_cases h5 : j.val < b1 + Q + L + q3 + q4 + q5
            · let t := j.val - (b1 + Q + L + q3 + q4)
              have hxr : ∀ x ∈ X.bundle j, 3 * n + 43 * t ≤ x.val ∧ x.val < 3 * n + 43 * t + 43 :=
                fun x hx => by
                  rcases hcases x hx with
                    ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h1, h2⟩ |
                    ⟨h, _⟩ <;>
                    first | exact ⟨h1, h2⟩ | omega
              have hle := block_sdiff_bundleVal_le (n := n) i (B := X.bundle j) hg
                (base := 3 * n + 43 * t) (k := 43) (w := 43) (by norm_num) hxr
                (fun x hx => by
                  have := hxr x hx
                  unfold sylvesterWeightNat
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_left (by omega)])
              norm_num at hle; linarith
            · let t := j.val - (b1 + Q + L + q3 + q4 + q5)
              have hxr : ∀ x ∈ X.bundle j,
                  4 * n + 1807 * t ≤ x.val ∧ x.val < 4 * n + 1807 * t + 1807 := fun x hx => by
                rcases hcases x hx with
                  ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
                  ⟨_, _, h1, h2⟩ <;>
                  first | exact ⟨h1, h2⟩ | omega
              have hle := block_sdiff_bundleVal_le (n := n) i (B := X.bundle j) hg
                (base := 4 * n + 1807 * t) (k := 1807) (w := 1) (by norm_num) hxr
                (fun x hx => by
                  have := hxr x hx
                  unfold sylvesterWeightNat
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega)])
              norm_num at hle; linarith

/-- **Proposition (`comparing-efx`, Part 2, `main.tex:447-448`)**: An `EFX` allocation is not
necessarily an `α`-`MMS` allocation for any `α > 0.5914` and sufficiently large `n`. -/
theorem exists_isEFX_not_isApproxMMS {α : ℝ} (hα : (5914 : ℝ) / 10000 < α) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (hn : 0 < n) (m : ℕ) (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m),
        X.IsComplete ∧ IsEFX W X ∧ ¬ IsApproxMMS W hn α X := by
  refine ⟨3030105897, fun n hN => ?_⟩
  have hn : 0 < n := by omega
  have hp := sylvester_param_bound hN
  let f : Fin (5 * n) → Fin n := fun g => ⟨sylvesterAssign n g.val, sylvesterAssign_lt hN g.isLt⟩
  let W := sylvesterValuation n
  let X := BundleAllocation.ofAssignment f
  refine ⟨hn, 5 * n, W, X, BundleAllocation.isComplete_ofAssignment f, ?_, ?_⟩
  · intro i j g hg
    exact (sylvester_sdiff_le hN i j g hg).trans (sylvester_block_ge hN i i)
  · intro hMMS
    rw [isApproxMMS_iff] at hMMS
    let a0 : Fin n := ⟨0, hn⟩
    have h0_bundle : X.bundle a0 = {⟨0, by omega⟩} := by
      ext g
      simp only [X, BundleAllocation.mem_ofAssignment, Finset.mem_singleton, Fin.ext_iff, f, a0]
      constructor
      · intro hg
        have hc := sylvesterAssignCore_cases hp (Nat.div_add_mod n 3) (Nat.div_add_mod n 7)
          (Nat.div_add_mod n 43) (Nat.div_add_mod n 1807) g.isLt hg
        generalize n / 3 = q3, n / 7 = q4, n / 43 = q5, n / 1807 = q6,
          n % 3 = r3, n % 7 = r4, n % 43 = r5, n % 1807 = r6 at hp hc
        rcases hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact h | omega
      · intro hg
        rw [hg]
        unfold sylvesterAssign sylvesterAssignCore
        dsimp only
        rw [ite_eq_left hn, ite_eq_left (by omega)]
    have hval0 : W.bundleVal a0 (X.bundle a0) = 1806 := by
      rw [h0_bundle, W.bundleVal_singleton]
      simp only [W, sylvesterValuation, sylvesterWeightNat, ite_eq_left hn]
    have hmms0 := sylvester_mms_ge n hn a0
    have hbound := hMMS a0
    rw [hval0] at hbound
    have hαpos : 0 < α := by linarith
    nlinarith

end EFXUpperBound

section EF1AndMMSIncomparability

/-- **Proposition `propone` (`comparing-efx`, `main.tex:453-459`)**: For any `n ≥ 1` and any
`α > 1 / n`, there exists a fair division instance with additive valuations and a complete `EF1`
allocation that is not `α`-`MMS`. -/
theorem exists_isEF1_not_isApproxMMS {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 1 / (n : ℝ) < α) :
    ∃ (m : ℕ) (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m),
      X.IsComplete ∧ IsEF1 W X ∧ ¬ IsApproxMMS W hn α X := by
  let m := 2 * n - 1
  let W : AdditiveValuation n m ℝ :=
    { weight _ g := if g.val < n - 1 then 1 else 1 / (n : ℝ)
      weight_nonneg _ g := by
        split_ifs
        · norm_num
        · positivity }
  let assignX : Fin m → Fin n := fun g =>
    if h : g.val < n - 1 then ⟨g.val, by omega⟩
    else ⟨g.val - (n - 1), by omega⟩
  let X := BundleAllocation.ofAssignment assignX
  let assignP : Fin m → Fin n := fun g =>
    if h : g.val < n - 1 then ⟨g.val, by omega⟩
    else ⟨n - 1, by omega⟩
  let P := BundleAllocation.ofAssignment assignP
  refine ⟨m, W, X, BundleAllocation.isComplete_ofAssignment assignX, ?_, ?_⟩
  · -- Verify `IsEF1 W X`.
    intro i j
    simp only [AdditiveValuation.toMonotoneValuation_val]
    have hge_own : 1 / (n : ℝ) ≤ W.bundleVal i (X.bundle i) := by
      let g_own : Fin m := ⟨n - 1 + i.val, by omega⟩
      have hmem : g_own ∈ X.bundle i := by
        rw [BundleAllocation.mem_ofAssignment]
        ext
        simp only [assignX, g_own, dite_eq_right (by omega : ¬ n - 1 + i.val < n - 1)]
        omega
      calc
        1 / (n : ℝ) = W.weight i g_own := by
          simp only [W, g_own, ite_eq_right (by omega : ¬ n - 1 + i.val < n - 1)]
        _ ≤ W.bundleVal i (X.bundle i) :=
          Finset.single_le_sum (fun g _ => W.weight_nonneg i g) hmem
    by_cases hj : j.val < n - 1
    · right
      let g_big : Fin m := ⟨j.val, by omega⟩
      have hg_big : g_big ∈ X.bundle j := by
        rw [BundleAllocation.mem_ofAssignment]
        ext
        simp only [assignX, g_big, dite_eq_left hj]
      refine ⟨g_big, hg_big, ?_⟩
      have hsdiff : X.bundle j \ {g_big} = {⟨n - 1 + j.val, by omega⟩} := by
        ext x
        simp only [X, BundleAllocation.mem_ofAssignment, Finset.mem_sdiff, Finset.mem_singleton,
          Fin.ext_iff, assignX, g_big]
        constructor
        · rintro ⟨hx, hne⟩
          by_cases hxl : x.val < n - 1
          · simp only [dite_eq_left hxl] at hx; omega
          · simp only [dite_eq_right hxl] at hx; omega
        · intro hx
          refine ⟨?_, by omega⟩
          rw [dite_eq_right (by omega : ¬ x.val < n - 1)]
          dsimp only; omega
      rw [hsdiff, W.bundleVal_singleton]
      have hw : W.weight i ⟨n - 1 + j.val, by omega⟩ = 1 / (n : ℝ) := by
        simp only [W, ite_eq_right (by omega : ¬ n - 1 + j.val < n - 1)]
      linarith
    · left
      have hlast : X.bundle j = {⟨2 * n - 2, by omega⟩} := by
        ext x
        simp only [X, BundleAllocation.mem_ofAssignment, Finset.mem_singleton, Fin.ext_iff,
          assignX]
        constructor
        · intro hx
          by_cases hxl : x.val < n - 1
          · simp only [dite_eq_left hxl] at hx; omega
          · simp only [dite_eq_right hxl] at hx; omega
        · intro hx
          rw [dite_eq_right (by omega : ¬ x.val < n - 1)]
          dsimp only; omega
      rw [hlast, W.bundleVal_singleton]
      have hw : W.weight i ⟨2 * n - 2, by omega⟩ = 1 / (n : ℝ) := by
        simp only [W, ite_eq_right (by omega : ¬ 2 * n - 2 < n - 1)]
      linarith
  · -- Verify `¬ IsApproxMMS W hn α X`.
    intro hMMS
    rw [isApproxMMS_iff] at hMMS
    let last : Fin n := ⟨n - 1, by omega⟩
    have hmms_ge : (1 : ℝ) ≤ mmsValue W hn last := by
      refine le_mmsValue_of_partition W hn last (P := P)
        (BundleAllocation.isComplete_ofAssignment assignP) fun j => ?_
      by_cases hj : j.val < n - 1
      · have hmem : (⟨j.val, by omega⟩ : Fin m) ∈ P.bundle j := by
          rw [BundleAllocation.mem_ofAssignment]
          ext
          simp only [assignP, dite_eq_left hj]
        calc
          (1 : ℝ) = W.weight last ⟨j.val, by omega⟩ := by
            simp only [W, ite_eq_left hj]
          _ ≤ W.bundleVal last (P.bundle j) :=
            Finset.single_le_sum (fun g _ => W.weight_nonneg last g) hmem
      · have hP_last : P.bundle j =
            (Finset.univ : Finset (Fin n)).image fun k => ⟨n - 1 + k.val, by omega⟩ := by
          ext x
          simp only [P, BundleAllocation.mem_ofAssignment, Finset.mem_image, Finset.mem_univ,
            true_and, Fin.ext_iff, assignP]
          constructor
          · intro hx
            by_cases hxl : x.val < n - 1
            · simp only [dite_eq_left hxl] at hx; omega
            · exact ⟨⟨x.val - (n - 1), by omega⟩, by dsimp; omega⟩
          · rintro ⟨k, hk⟩
            rw [dite_eq_right (by omega : ¬ x.val < n - 1)]
            dsimp only; omega
        rw [hP_last, AdditiveValuation.bundleVal, Finset.sum_image]
        · have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin n)),
              W.weight last ⟨n - 1 + k.val, by omega⟩ = 1 / (n : ℝ) := fun k _ => by
            simp only [W, ite_eq_right (by omega : ¬ n - 1 + k.val < n - 1)]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          rw [one_div, mul_inv_cancel₀ hn_ne]
        · intro k₁ _ k₂ _ hEq
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          exact Fin.ext (by omega)
    have hX_last : X.bundle last = {⟨2 * n - 2, by omega⟩} := by
      ext x
      simp only [X, BundleAllocation.mem_ofAssignment, Finset.mem_singleton, Fin.ext_iff,
        assignX, last]
      constructor
      · intro hx
        by_cases hxl : x.val < n - 1
        · simp only [dite_eq_left hxl] at hx; omega
        · simp only [dite_eq_right hxl] at hx; omega
      · intro hx
        rw [dite_eq_right (by omega : ¬ x.val < n - 1)]
        dsimp only; omega
    have hval_last : W.bundleVal last (X.bundle last) = 1 / (n : ℝ) := by
      rw [hX_last, W.bundleVal_singleton]
      simp only [W, ite_eq_right (by omega : ¬ 2 * n - 2 < n - 1)]
    have hbound := hMMS last
    rw [hval_last] at hbound
    have hα_pos : 0 < α := lt_trans (by positivity) hα
    nlinarith

/-- **Proposition `proptwo` (`main.tex:462-468`)**: For `n ≥ 3` and any `α : ℝ` (in particular
any `α > 0`) and `β > 0`, there exists a fair division instance with additive valuations and a
complete `α`-`MMS` allocation that is not `β`-`EF1`. -/
theorem exists_isApproxMMS_not_isApproxEF1 {n : ℕ} (hn3 : 3 ≤ n) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ (hn : 0 < n) (m : ℕ) (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m),
      X.IsComplete ∧ IsApproxMMS W hn α X ∧ ¬ IsApproxEF1 W β X := by
  have hn : 0 < n := by omega
  let W : AdditiveValuation n 2 ℝ :=
    { weight _ _ := 1
      weight_nonneg _ _ := by norm_num }
  let a0 : Fin n := ⟨0, hn⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let X : BundleAllocation n 2 := BundleAllocation.ofAssignment fun _ => a0
  refine ⟨hn, 2, W, X, BundleAllocation.isComplete_ofAssignment _, ?_, ?_⟩
  · rw [isApproxMMS_iff]
    intro i
    have hmms0 : mmsValue W hn i ≤ 0 := by
      rw [mmsValue_le_iff]
      intro P hP
      by_contra hall
      push Not at hall
      have hcard_ge : ∀ j : Fin n, 1 ≤ (P.bundle j).card := by
        intro j
        by_contra hlt
        have hemp : P.bundle j = ∅ := Finset.card_eq_zero.1 (by omega)
        have := hall j
        rw [hemp, W.bundleVal_empty] at this
        linarith
      have hsum_card : ∑ j : Fin n, (P.bundle j).card = 2 := by
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) P.bundle :=
          fun a _ b _ hab => P.pairwiseDisjoint hab
        rw [← Finset.card_biUnion hdisj]
        have huniv : P.allocatedGoods = Finset.univ :=
          BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hP
        simpa [BundleAllocation.allocatedGoods] using congrArg Finset.card huniv
      have hsum_ge : n ≤ ∑ j : Fin n, (P.bundle j).card := by
        calc
          n = ∑ _j : Fin n, 1 := by simp
          _ ≤ ∑ j : Fin n, (P.bundle j).card := Finset.sum_le_sum fun j _ => hcard_ge j
      omega
    have hmms_eq : mmsValue W hn i = 0 := le_antisymm hmms0 (mmsValue_nonneg W hn i)
    rw [hmms_eq, mul_zero]
    exact W.bundleVal_nonneg i _
  · intro hEF1
    rw [isApproxEF1_iff] at hEF1
    have hX0 : X.bundle a0 = Finset.univ := by
      ext g
      simp [X, BundleAllocation.mem_ofAssignment]
    have hX1 : X.bundle a1 = ∅ := by
      ext g
      simp [X, BundleAllocation.mem_ofAssignment, a0, a1]
    have hval1 : W.bundleVal a1 (X.bundle a1) = 0 := by rw [hX1, W.bundleVal_empty]
    have hval0 : W.bundleVal a1 (X.bundle a0) = 2 := by
      rw [hX0, AdditiveValuation.bundleVal]
      simp [W]
    rcases hEF1 a1 a0 with hle | ⟨g, hg, hle⟩
    · rw [hval0, hval1] at hle
      linarith
    · have hsdiff_card : (X.bundle a0 \ {g}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton,
          hX0, Finset.card_univ, Fintype.card_fin]
      have hvalsdiff : W.bundleVal a1 (X.bundle a0 \ {g}) = 1 := by
        rw [AdditiveValuation.bundleVal]
        simp [W, hsdiff_card]
      rw [hvalsdiff, hval1] at hle
      linarith

end EF1AndMMSIncomparability

end Papers.arxiv_2409_01963
