module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.DynamicMISBatch
public import Papers.arxiv_2410_11470.DynKCenterCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recourse, Update Time, and Theorem 1.1 for `Dynk` (Section 2, Part 2)

This module completes the analysis of `Dynk` from Section 2 of `arXiv:2410.11470` (`thm:result1`),
building on `DynKCenterCore.lean` and `DynamicMISBatch.lean`:

* **Lemma `lem:rec bound`** (`lem_rec_bound`): expected recourse of each layer `I_i` is at most
  `|A ∆ B|` (`≤ 1` for a single valid update).
* **Claim (Section 2.3)** (`claim_output_symmDiff_le`): deterministic bound
  `|S(A) ∆ S(B)| ≤ 2 |I_j(A) ∆ I_j(B)| + 2 |I_{j-1}(A) ∆ I_{j-1}(B)|` for `j = i⋆(A) > 0`.
* **3-value metric trapping** (`starIndex_mem_three_values`) and **Doob optional stopping**
  (`avgPermTuple_starIndex_recourse_le`): `i⋆(A)` takes at most 3 deterministic values depending
  only on `Opt_k(A)`, and `𝔼[|I_{i⋆}(A) ∆ I_{i⋆}(B)|] ≤ |A ∆ B|`.
* **Lemma `lem:exp Delta S bound`** (`lem_exp_delta_S_bound`): unconditional expected worst-case
  output recourse `≤ 8` (plus `≤ 4` on fixed-index steps via
  `lem_exp_delta_S_bound_of_fixed_level`).
* **Operational update time** (`dynKCenterStepWork_expected_le`) and **Theorem 1.1**
  (`theorem_result1`): `8`-approximation, `O(1)` expected worst-case recourse (`≤ 8`), and
  `O(n log Δ)` (hence `O(n log⁴ n log Δ)`) expected worst-case update time.

## Main definitions

* `Papers.arxiv_2410_11470.dynKCenterLevelUpdate`, `dynKCenterStepWork`: concrete per-level and
  total operational update work across all `τ` threshold scales.

## Main results

* `lem_rec_bound`, `claim_output_symmDiff_le`, `starIndex_mem_three_values`,
  `avgPermTuple_starIndex_recourse_le`, `lem_exp_delta_S_bound`,
  `lem_exp_delta_S_bound_of_fixed_level`.
* `dynKCenterLevelUpdate_spec`, `dynKCenterStepWork_expected_le`, `theorem_result1`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

section DynKCenterAnalysis

variable {V : Type*} [PseudoMetricSpace V]

/-- **Lemma `lem:rec bound`** (Section 2.3): For any two subsets `A, B ⊆ U` and any fixed level
`i ≤ τ`, the expected symmetric difference of `I_i` is at most `|A ∆ B|`. In particular, for a
single valid update (`|A ∆ B| = 1`), `𝔼[|δ_t(I_i)|] ≤ 1`. -/
theorem lem_rec_bound [DecidableEq V] (dMin : ℝ≥0) {U A B : Finset V}
    (hAU : A ⊆ U) (hBU : B ⊆ U) {τ i : ℕ} (hi : i ≤ τ) :
    avgPermTuple U τ (fun π =>
      ((dynMISLevel dMin π A i ∆ dynMISLevel dMin π B i).card : ℝ)) ≤
      ((A ∆ B).card : ℝ) := by
  let recF : ∀ (r : ℕ), (Fin r → List V) → ℝ := fun r πr =>
    ((dynMISLevel dMin πr A r ∆ dynMISLevel dMin πr B r).card : ℝ)
  have hmarg : avgPermTuple U τ (fun π =>
      ((dynMISLevel dMin π A i ∆ dynMISLevel dMin π B i).card : ℝ)) =
      avgPermTuple U i (recF i) := by
    rw [← avgPermTuple_prefix U hi (recF i)]
    refine avgPermTuple_congr fun π _ => ?_
    simp only [recF, dynMISLevel_tuplePrefix dMin hi π A, dynMISLevel_tuplePrefix dMin hi π B]
  rw [hmarg]
  clear hmarg hi τ
  induction i with
  | zero =>
    rw [avgPermTuple_zero]
    simp [recF]
  | succ i ih =>
    rw [avgPermTuple_succ]
    have hstep : avgPermTuple U i (fun head =>
        avgPerm U fun last => recF (i + 1) (Fin.snoc head last)) ≤
        avgPermTuple U i (recF i) := by
      refine avgPermTuple_mono fun head _ => ?_
      classical
      have hcongr : avgPerm U (fun last => recF (i + 1) (Fin.snoc head last)) =
          avgPerm U (fun last =>
            ((lexMIS (thresholdGraph V (levelLambda dMin (i + 1)))
                (last.filter fun z => decide (z ∈ dynMISLevel dMin head A i)) ∆
              lexMIS (thresholdGraph V (levelLambda dMin (i + 1)))
                (last.filter fun z => decide (z ∈ dynMISLevel dMin head B i))).card : ℝ)) := by
        refine avgPerm_congr fun last _ => ?_
        simp only [recF]
        rw [dynMISLevel_succ_of_lt dMin (Fin.snoc head last) A (Nat.lt_succ_self i),
          dynMISLevel_succ_of_lt dMin (Fin.snoc head last) B (Nat.lt_succ_self i),
          dynMISLevel_snoc dMin head last A, dynMISLevel_snoc dMin head last B]
        have hlast :
            (Fin.snoc head last : Fin (i + 1) → List V) ⟨i, Nat.lt_succ_self i⟩ = last := by
          rw [show (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i from rfl]
          exact Fin.snoc_last (α := fun _ => List V) last head
        rw [hlast]
      rw [hcongr]
      exact avgPerm_lexMIS_batch_recourse_le (thresholdGraph V (levelLambda dMin (i + 1)))
        ((dynMISLevel_subset dMin head A i).trans hAU)
        ((dynMISLevel_subset dMin head B i).trans hBU)
    exact hstep.trans ih

omit [PseudoMetricSpace V] in
/-- Prefix stability helper: for any two finite sets `D₁, D₂` and budgets `c₁, c₂`, the initial
segments of `D₁.sort (· ≤ ·)` and `D₂.sort (· ≤ ·)` restricted to `D₁ ∩ D₂` are nested. -/
private theorem take_sort_inter_nested [LinearOrder V] (D₁ D₂ : Finset V) (c₁ c₂ : ℕ) :
    ((D₁.sort (· ≤ ·)).take c₁).toFinset ∩ (D₁ ∩ D₂) ⊆
      ((D₂.sort (· ≤ ·)).take c₂).toFinset ∩ (D₁ ∩ D₂) ∨
    ((D₂.sort (· ≤ ·)).take c₂).toFinset ∩ (D₁ ∩ D₂) ⊆
      ((D₁.sort (· ≤ ·)).take c₁).toFinset ∩ (D₁ ∩ D₂) := by
  have hinit : ∀ (D : Finset V) (c : ℕ) {x y : V},
      x ∈ D → y ∈ ((D.sort (· ≤ ·)).take c).toFinset → x ≤ y →
      x ∈ ((D.sort (· ≤ ·)).take c).toFinset := by
    intro D c x y hxD hy hxy
    set l := D.sort (· ≤ ·)
    have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort D (· ≤ ·)
    have hnd : l.Nodup := Finset.sort_nodup _ _
    have hx_l : x ∈ l := (Finset.mem_sort _).2 hxD
    obtain ⟨iy, hiy, hyeq⟩ := List.getElem_of_mem (List.mem_toFinset.1 hy)
    have hiy_l : iy < l.length := by
      have := List.length_take (i := c) (l := l); omega
    have hiy_c : iy < c := by
      have := List.length_take (i := c) (l := l); omega
    have hyeq_l : l[iy]'hiy_l = y := by
      have htk : (l.take c)[iy]'hiy = l[iy]'hiy_l := List.getElem_take
      exact htk.symm.trans hyeq
    obtain ⟨ix, hix, hxeq⟩ := List.getElem_of_mem hx_l
    have hix_le : ix ≤ iy := by
      by_contra hgt
      push Not at hgt
      have hyx : y ≤ x := by
        have := List.pairwise_iff_getElem.1 hsorted iy ix hiy_l hix hgt
        rwa [hyeq_l, hxeq] at this
      have heq : x = y := le_antisymm hxy hyx
      have hidx_eq : (⟨ix, hix⟩ : Fin l.length) = ⟨iy, hiy_l⟩ :=
        (List.nodup_iff_injective_getElem.1 hnd) (by dsimp only; rw [hxeq, hyeq_l, heq])
      have : ix = iy := congrArg Fin.val hidx_eq
      omega
    have hix_t : ix < (l.take c).length := by
      rw [List.length_take]; omega
    refine List.mem_toFinset.2 ?_
    have htk : (l.take c)[ix]'hix_t = x := List.getElem_take.trans hxeq
    exact htk ▸ List.getElem_mem hix_t
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  rw [Finset.not_subset] at h1 h2
  obtain ⟨a, ha1, ha2⟩ := h1
  obtain ⟨b, hb2, hb1⟩ := h2
  obtain ⟨haT1, haP⟩ := Finset.mem_inter.1 ha1
  obtain ⟨hbT2, hbP⟩ := Finset.mem_inter.1 hb2
  have ha_notT2 : a ∉ ((D₂.sort (· ≤ ·)).take c₂).toFinset := fun hm =>
    ha2 (Finset.mem_inter.2 ⟨hm, haP⟩)
  have hb_notT1 : b ∉ ((D₁.sort (· ≤ ·)).take c₁).toFinset := fun hm =>
    hb1 (Finset.mem_inter.2 ⟨hm, hbP⟩)
  rcases le_total a b with hab | hba
  · exact ha_notT2 (hinit D₂ c₂ (Finset.mem_inter.1 haP).2 hbT2 hab)
  · exact hb_notT1 (hinit D₁ c₁ (Finset.mem_inter.1 hbP).1 haT1 hba)

/-- **Claim (Section 2.3, L350)**: Let `j = starIndex dMin k π A`. If `j > 0` and `|A ∆ B| ≤ 1`,
then `|S(A) ∆ S(B)| ≤ 2 |I_j(A) ∆ I_j(B)| + 2 |I_{j-1}(A) ∆ I_{j-1}(B)|`. -/
theorem claim_output_symmDiff_le [LinearOrder V] (dMin : ℝ≥0) {τ k : ℕ}
    (π : Fin τ → List V) {A B : Finset V} (hAB : (A ∆ B).card ≤ 1)
    (htopA : (dynMISLevel dMin π A τ).card ≤ k) (htopB : (dynMISLevel dMin π B τ).card ≤ k)
    (hjpos : 0 < starIndex dMin k π A) :
    let j := starIndex dMin k π A
    (dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card ≤
      2 * (dynMISLevel dMin π A j ∆ dynMISLevel dMin π B j).card +
      2 * (dynMISLevel dMin π A (j - 1) ∆ dynMISLevel dMin π B (j - 1)).card := by
  set j₁ := starIndex dMin k π A
  set j₂ := starIndex dMin k π B
  set S₁ := dynKCenterOutput dMin k π A
  set S₂ := dynKCenterOutput dMin k π B
  have hkA : k < A.card := by
    by_contra hle; push Not at hle
    have h0 := (starIndex_eq_zero_iff dMin k π A htopA).2 hle
    omega
  have hkB : k ≤ B.card := by
    have hdiff : A.card ≤ B.card + (A \ B).card := by
      have hsub : A ⊆ B ∪ (A \ B) := fun x hx => by
        by_cases hxB : x ∈ B <;> simp [hx, hxB]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsd : (A \ B).card ≤ (A ∆ B).card :=
      Finset.card_le_card fun x hx => Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hx))
    omega
  have hcardS₁ : S₁.card = k := by
    rw [dynKCenterOutput_card_eq_min dMin k π A htopA]; omega
  have hcardS₂ : S₂.card = k := by
    rw [dynKCenterOutput_card_eq_min dMin k π B htopB]; omega
  have hbal_card : ∀ (X Y : Finset V), X.card = Y.card → (X ∆ Y).card = 2 * (X \ Y).card := by
    intro X Y hXY
    have hdj : Disjoint (X \ Y) (Y \ X) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
    have hEq : X ∆ Y = (X \ Y) ∪ (Y \ X) := by ext x; simp [Finset.mem_symmDiff]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2
    rw [hEq, Finset.card_union_of_disjoint hdj]
    omega
  have hsymm_left : (S₁ ∆ S₂).card = 2 * (S₁ \ S₂).card :=
    hbal_card S₁ S₂ (hcardS₁.trans hcardS₂.symm)
  have hsymm_right : (S₁ ∆ S₂).card = 2 * (S₂ \ S₁).card := by
    rw [symmDiff_comm]
    exact hbal_card S₂ S₁ (hcardS₂.trans hcardS₁.symm)
  have hS_sub_prev : ∀ (W : Finset V), 0 < starIndex dMin k π W →
      dynKCenterOutput dMin k π W ⊆ dynMISLevel dMin π W (starIndex dMin k π W - 1) := by
    intro W hpos
    rw [dynKCenterOutput_of_starIndex_ne_zero dMin k π W (Nat.ne_of_gt hpos)]
    refine Finset.union_subset (dynMISLevel_antitone dMin π W (Nat.sub_le _ 1)) ?_
    intro x hx
    have hm := List.mem_of_mem_take (List.mem_toFinset.1 hx)
    rw [Finset.mem_sort] at hm
    exact (Finset.mem_sdiff.1 hm).1
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · have hsub : S₂ \ S₁ ⊆ dynMISLevel dMin π A j₁ ∆ dynMISLevel dMin π B j₁ := by
      intro x hx
      obtain ⟨hx2, hx1⟩ := Finset.mem_sdiff.1 hx
      have hxB : x ∈ dynMISLevel dMin π B j₁ :=
        dynMISLevel_antitone dMin π B (by omega : j₁ ≤ j₂ - 1) (hS_sub_prev B (by omega) hx2)
      have hxnotA : x ∉ dynMISLevel dMin π A j₁ := fun hm =>
        hx1 (dynMISLevel_starIndex_subset_output dMin k π A hm)
      exact Finset.mem_symmDiff.2 (Or.inr ⟨hxB, hxnotA⟩)
    rw [hsymm_right]
    have hcard := Finset.card_le_card hsub
    omega
  · have hj₁_ne : j₁ ≠ 0 := Nat.ne_of_gt hjpos
    have hj₂_ne : j₂ ≠ 0 := heq ▸ hj₁_ne
    set A₁ := dynMISLevel dMin π A j₁
    set A₀ := dynMISLevel dMin π A (j₁ - 1)
    set B₁ := dynMISLevel dMin π B j₁
    set B₀ := dynMISLevel dMin π B (j₁ - 1)
    have hS₁_def : S₁ = A₁ ∪ (((A₀ \ A₁).sort (· ≤ ·)).take (k - A₁.card)).toFinset :=
      dynKCenterOutput_of_starIndex_ne_zero dMin k π A hj₁_ne
    have hS₂_def : S₂ = B₁ ∪ (((B₀ \ B₁).sort (· ≤ ·)).take (k - B₁.card)).toFinset := by
      have h := dynKCenterOutput_of_starIndex_ne_zero dMin k π B hj₂_ne
      simpa [S₂, B₁, B₀, j₂, ← heq] using h
    change (S₁ ∆ S₂).card ≤ 2 * (A₁ ∆ B₁).card + 2 * (A₀ ∆ B₀).card
    rcases take_sort_inter_nested (A₀ \ A₁) (B₀ \ B₁) (k - A₁.card) (k - B₁.card) with hnest | hnest
    · have hsub : S₁ \ S₂ ⊆ (A₁ ∆ B₁) ∪ (A₀ ∆ B₀) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
        have hxnotB₁ : x ∉ B₁ := fun hm => hx2 (hS₂_def ▸ Finset.mem_union_left _ hm)
        rw [hS₁_def] at hx1
        rcases Finset.mem_union.1 hx1 with hxA₁ | hxT₁
        · exact Finset.mem_union_left _ (Finset.mem_symmDiff.2 (Or.inl ⟨hxA₁, hxnotB₁⟩))
        · have hxA01 : x ∈ A₀ \ A₁ := by
            have hm := List.mem_of_mem_take (List.mem_toFinset.1 hxT₁)
            rwa [Finset.mem_sort] at hm
          by_cases hxB₀ : x ∈ B₀
          · have hxP : x ∈ (A₀ \ A₁) ∩ (B₀ \ B₁) :=
              Finset.mem_inter.2 ⟨hxA01, Finset.mem_sdiff.2 ⟨hxB₀, hxnotB₁⟩⟩
            have hxT₂ := (Finset.mem_inter.1 (hnest (Finset.mem_inter.2 ⟨hxT₁, hxP⟩))).1
            exact absurd (hS₂_def ▸ Finset.mem_union_right _ hxT₂) hx2
          · exact Finset.mem_union_right _
              (Finset.mem_symmDiff.2 (Or.inl ⟨(Finset.mem_sdiff.1 hxA01).1, hxB₀⟩))
      rw [hsymm_left]
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    · have hsub : S₂ \ S₁ ⊆ (A₁ ∆ B₁) ∪ (A₀ ∆ B₀) := by
        intro x hx
        obtain ⟨hx2, hx1⟩ := Finset.mem_sdiff.1 hx
        have hxnotA₁ : x ∉ A₁ := fun hm => hx1 (hS₁_def ▸ Finset.mem_union_left _ hm)
        rw [hS₂_def] at hx2
        rcases Finset.mem_union.1 hx2 with hxB₁ | hxT₂
        · exact Finset.mem_union_left _ (Finset.mem_symmDiff.2 (Or.inr ⟨hxB₁, hxnotA₁⟩))
        · have hxB01 : x ∈ B₀ \ B₁ := by
            have hm := List.mem_of_mem_take (List.mem_toFinset.1 hxT₂)
            rwa [Finset.mem_sort] at hm
          by_cases hxA₀ : x ∈ A₀
          · have hxP : x ∈ (A₀ \ A₁) ∩ (B₀ \ B₁) :=
              Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hxA₀, hxnotA₁⟩, hxB01⟩
            have hxT₁ := (Finset.mem_inter.1 (hnest (Finset.mem_inter.2 ⟨hxT₂, hxP⟩))).1
            exact absurd (hS₁_def ▸ Finset.mem_union_right _ hxT₁) hx1
          · exact Finset.mem_union_right _
              (Finset.mem_symmDiff.2 (Or.inr ⟨(Finset.mem_sdiff.1 hxB01).1, hxA₀⟩))
      rw [hsymm_right]
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
  · have hsub : S₁ \ S₂ ⊆ dynMISLevel dMin π A (j₁ - 1) ∆ dynMISLevel dMin π B (j₁ - 1) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      have hxA : x ∈ dynMISLevel dMin π A (j₁ - 1) := hS_sub_prev A hjpos hx1
      have hxnotB : x ∉ dynMISLevel dMin π B (j₁ - 1) := fun hm =>
        hx2 (dynMISLevel_starIndex_subset_output dMin k π B
          (dynMISLevel_antitone dMin π B (by omega : j₂ ≤ j₁ - 1) hm))
      exact Finset.mem_symmDiff.2 (Or.inl ⟨hxA, hxnotB⟩)
    rw [hsymm_left]
    have hcard := Finset.card_le_card hsub
    omega

/-- **3-value metric trapping of `starIndex`**: for any finite set `A ⊆ U` with `k < |A|`, there
exists a deterministic index `i₀` (depending only on `Opt_k(A)`) such that for every valid
permutation tuple `π`, `starIndex dMin k π A ∈ {i₀, i₀ + 1, i₀ + 2}`. -/
theorem starIndex_mem_three_values [DecidableEq V] {dMin dMax : ℝ≥0} {U A : Finset V}
    (hAU : A ⊆ U) (hb : HasBoundedDistances A dMin dMax) {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    (htop : dMax ≤ levelLambda dMin τ) (hkA : k < A.card) :
    ∃ i₀ : ℕ, ∀ (π : Fin τ → List V), IsPermTuple U π →
      starIndex dMin k π A = i₀ ∨ starIndex dMin k π A = i₀ + 1 ∨
        starIndex dMin k π A = i₀ + 2 := by
  have hopt_lt_top : optKCenter k A < ⊤ := optKCenter_lt_top hk A
  set r : ℝ≥0 := (optKCenter k A).toNNReal
  have hr : (r : ℝ≥0∞) = optKCenter k A := ENNReal.coe_toNNReal hopt_lt_top.ne
  have hex : ∃ i : ℕ, r ≤ 2 * levelLambda dMin i := by
    refine ⟨τ, ?_⟩
    have hA_ne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x₀, hx₀⟩ := hA_ne
    have hopt_le : optKCenter k A ≤ (dMax : ℝ≥0∞) := by
      refine (optKCenter_le_clusterCost (S := {x₀}) (Finset.singleton_subset_iff.2 hx₀)
        (by simpa using hk)).trans ?_
      rw [clusterCost_le_coe_iff]
      intro y hy
      exact ⟨x₀, Finset.mem_singleton_self x₀, hb.le_dMax y hy x₀ hx₀⟩
    have hrd : r ≤ dMax := by rwa [← ENNReal.coe_le_coe, hr]
    calc r ≤ dMax := hrd
      _ ≤ levelLambda dMin τ := htop
      _ = 1 * levelLambda dMin τ := (one_mul _).symm
      _ ≤ 2 * levelLambda dMin τ := mul_le_mul_of_nonneg_right (by norm_num) bot_le
  classical
  set i₀ := Nat.find hex
  have hi₀_spec : r ≤ 2 * levelLambda dMin i₀ := Nat.find_spec hex
  refine ⟨i₀, fun π hπ => ?_⟩
  set j := starIndex dMin k π A
  have hj_le : j ≤ τ := starIndex_le dMin k π A
  have htop_card : (dynMISLevel dMin π A τ).card ≤ k :=
    (card_dynMISLevel_top_le_one hb hτ htop π).trans hk
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    exact (not_le_of_gt hkA) ((starIndex_eq_zero_iff dMin k π A htop_card).1 hj0)
  have hr_le_j : r ≤ 2 * levelLambda dMin j := by
    have h1 := optKCenter_le_clusterCost (dynMISLevel_subset dMin π A j)
      (card_dynMISLevel_starIndex_le dMin k π A htop_card)
    have h2 := h1.trans (lem_apx_1 dMin hAU hπ hj_le)
    rw [← hr] at h2
    have hcoe : (2 * levelLambda dMin j : ℝ≥0∞) = ((2 * levelLambda dMin j : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rwa [hcoe, ENNReal.coe_le_coe] at h2
  have hi₀_le_j : i₀ ≤ j := Nat.find_min' hex hr_le_j
  have hj_le_i₀2 : j ≤ i₀ + 2 := by
    by_cases hj1 : j = 1
    · omega
    · have hjm1_ge1 : 1 ≤ j - 1 := by omega
      have hjm1_le : j - 1 ≤ τ := by omega
      have hgt : k < (dynMISLevel dMin π A (j - 1)).card :=
        lt_card_dynMISLevel_of_lt_starIndex dMin k π A (by omega)
      have hstrict := lem_apx_2_strict (dynMISLevel_subset dMin π A (j - 1))
        (dynMISLevel_isIndepSet dMin π A hjm1_ge1 hjm1_le) hgt
      rw [← hr] at hstrict
      have h2r : 2 * (r : ℝ≥0∞) = ((2 * r : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [h2r, ENNReal.coe_lt_coe] at hstrict
      have hlt_lam : levelLambda dMin (j - 1) < levelLambda dMin (i₀ + 2) := by
        calc levelLambda dMin (j - 1) < 2 * r := hstrict
          _ ≤ 2 * (2 * levelLambda dMin i₀) := by gcongr
          _ = levelLambda dMin (i₀ + 2) := by rw [levelLambda_succ, levelLambda_succ]
      have hlt_idx : j - 1 < i₀ + 2 := (levelLambda_strictMono hb.dMin_pos).lt_iff_lt.1 hlt_lam
      omega
  omega

/-- Expected recourse of `I_{i⋆}` at the random stopping time `i⋆ = starIndex dMin k π A` is at
most `|A ∆ B|` (in particular `≤ 1` for a single update), by Doob's optional stopping theorem. -/
theorem avgPermTuple_starIndex_recourse_le [DecidableEq V] (dMin : ℝ≥0) {U A B : Finset V}
    (hAU : A ⊆ U) (hBU : B ⊆ U) {τ k : ℕ}
    (htopA : ∀ π : Fin τ → List V, (dynMISLevel dMin π A τ).card ≤ k) :
    avgPermTuple U τ (fun π =>
      ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
        dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ)) ≤
      ((A ∆ B).card : ℝ) := by
  let X : ∀ (i : ℕ), (Fin i → List V) → ℝ := fun i πi =>
    ((dynMISLevel dMin πi A i ∆ dynMISLevel dMin πi B i).card : ℝ)
  have hsuper : ∀ (i : ℕ), i < τ → ∀ (h : Fin i → List V), IsPermTuple U h →
      avgPerm U (fun last => X (i + 1) (Fin.snoc h last)) ≤ X i h := by
    intro i _ h _
    classical
    have hcongr : avgPerm U (fun last => X (i + 1) (Fin.snoc h last)) =
        avgPerm U (fun last =>
          ((lexMIS (thresholdGraph V (levelLambda dMin (i + 1)))
              (last.filter fun z => decide (z ∈ dynMISLevel dMin h A i)) ∆
            lexMIS (thresholdGraph V (levelLambda dMin (i + 1)))
              (last.filter fun z => decide (z ∈ dynMISLevel dMin h B i))).card : ℝ)) := by
      refine avgPerm_congr fun last _ => ?_
      simp only [X]
      rw [dynMISLevel_succ_of_lt dMin (Fin.snoc h last) A (Nat.lt_succ_self i),
        dynMISLevel_succ_of_lt dMin (Fin.snoc h last) B (Nat.lt_succ_self i),
        dynMISLevel_snoc dMin h last A, dynMISLevel_snoc dMin h last B]
      have hlast : (Fin.snoc h last : Fin (i + 1) → List V) ⟨i, Nat.lt_succ_self i⟩ = last := by
        rw [show (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i from rfl]
        exact Fin.snoc_last (α := fun _ => List V) last h
      rw [hlast]
    rw [hcongr]
    exact avgPerm_lexMIS_batch_recourse_le (thresholdGraph V (levelLambda dMin (i + 1)))
      ((dynMISLevel_subset dMin h A i).trans hAU)
      ((dynMISLevel_subset dMin h B i).trans hBU)
  have hdoob := avgPermTuple_optional_stopping U τ X hsuper
    (fun π => starIndex dMin k π A)
    (fun π _ => starIndex_le dMin k π A)
    (fun i hi π₁ π₂ _ _ hpref => starIndex_is_stopping_time dMin k A htopA i hi π₁ π₂ hpref)
  have hcongr : avgPermTuple U τ (fun π =>
      ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
        dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ)) =
      avgPermTuple U τ (fun π =>
        if h : starIndex dMin k π A ≤ τ then
          X (starIndex dMin k π A) (tuplePrefix h π)
        else 0) := by
    refine avgPermTuple_congr fun π _ => ?_
    have hle := starIndex_le dMin k π A
    simp only [hle, ↓reduceDIte, X,
      ← dynMISLevel_tuplePrefix dMin hle π A, ← dynMISLevel_tuplePrefix dMin hle π B]
  rw [hcongr]
  simpa [X] using hdoob

/-- **Lemma `lem:exp Delta S bound`** (Section 2.3, repaired unconditional bound): For any single
valid update from `A` to `B` (`|A ∆ B| ≤ 1`), the expected worst-case recourse of `Dynk` satisfies
`𝔼[|δ_t(S)|] ≤ 8`. (See `## Formalization Notes` for the stopping-time analysis of `j - 1` and
`lem_exp_delta_S_bound_of_fixed_level` for the `≤ 4` bound when `i⋆(t-1)` is fixed.) -/
theorem lem_exp_delta_S_bound [LinearOrder V] {dMin dMax : ℝ≥0} {U A B : Finset V}
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hbA : HasBoundedDistances A dMin dMax) (hbB : HasBoundedDistances B dMin dMax)
    {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) (htop : dMax ≤ levelLambda dMin τ)
    (hAB : (A ∆ B).card ≤ 1) :
    avgPermTuple U τ (fun π =>
      ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ)) ≤ 8 := by
  have htopA : ∀ π : Fin τ → List V, (dynMISLevel dMin π A τ).card ≤ k := fun π =>
    (card_dynMISLevel_top_le_one hbA hτ htop π).trans hk
  have htopB : ∀ π : Fin τ → List V, (dynMISLevel dMin π B τ).card ≤ k := fun π =>
    (card_dynMISLevel_top_le_one hbB hτ htop π).trans hk
  by_cases hAk : A.card ≤ k
  · have hdet : ∀ π : Fin τ → List V, IsPermTuple U π →
        ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ) ≤ 8 := by
      intro π _
      have hj0 : starIndex dMin k π A = 0 := (starIndex_eq_zero_iff dMin k π A (htopA π)).2 hAk
      have hSA : dynKCenterOutput dMin k π A = A :=
        dynKCenterOutput_of_starIndex_eq_zero dMin k π A hj0
      have hSB_sub : dynKCenterOutput dMin k π B ⊆ B := dynKCenterOutput_subset dMin k π B
      have hSB_card : (dynKCenterOutput dMin k π B).card = min k B.card :=
        dynKCenterOutput_card_eq_min dMin k π B (htopB π)
      have hcard_bound : (A ∆ dynKCenterOutput dMin k π B).card ≤ 2 := by
        by_cases hBk : B.card ≤ k
        · have hjB0 : starIndex dMin k π B = 0 :=
            (starIndex_eq_zero_iff dMin k π B (htopB π)).2 hBk
          have hSB : dynKCenterOutput dMin k π B = B :=
            dynKCenterOutput_of_starIndex_eq_zero dMin k π B hjB0
          rw [hSB]; omega
        · have h1 : B.card ≤ A.card + (B \ A).card := by
            have hsub : B ⊆ A ∪ (B \ A) := fun x hx => by
              by_cases hxA : x ∈ A <;> simp [hx, hxA]
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 : (B \ A).card ≤ (A ∆ B).card :=
            Finset.card_le_card fun x hx => Finset.mem_symmDiff.2 (Or.inr (Finset.mem_sdiff.1 hx))
          have hAk_eq : A.card = k := by omega
          have hSB_k : (dynKCenterOutput dMin k π B).card = k := by omega
          have hSB_diff : (dynKCenterOutput dMin k π B \ A).card ≤ 1 :=
            (Finset.card_le_card (Finset.sdiff_subset_sdiff hSB_sub (Finset.Subset.refl A))).trans
              (h2.trans hAB)
          have hbal : (A \ dynKCenterOutput dMin k π B).card =
              (dynKCenterOutput dMin k π B \ A).card := by
            have ha := Finset.card_sdiff_add_card_inter A (dynKCenterOutput dMin k π B)
            have hb := Finset.card_sdiff_add_card_inter (dynKCenterOutput dMin k π B) A
            rw [Finset.inter_comm] at hb
            omega
          have hEq : A ∆ dynKCenterOutput dMin k π B =
              (A \ dynKCenterOutput dMin k π B) ∪ (dynKCenterOutput dMin k π B \ A) := by
            ext x; simp [Finset.mem_symmDiff]
          rw [hEq]
          exact (Finset.card_union_le _ _).trans (by omega)
      rw [hSA]
      exact_mod_cast (hcard_bound.trans (by norm_num : 2 ≤ 8))
    exact (avgPermTuple_mono hdet).trans_eq (avgPermTuple_const U τ 8)
  · push Not at hAk
    obtain ⟨i₀, hi₀⟩ := starIndex_mem_three_values hAU hbA hτ hk htop hAk
    have hAB_real : ((A ∆ B).card : ℝ) ≤ 1 := by exact_mod_cast hAB
    have hstop : avgPermTuple U τ (fun π =>
        ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
          dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ)) ≤ 1 :=
      (avgPermTuple_starIndex_recourse_le dMin hAU hBU htopA).trans hAB_real
    have hprev_le : ∀ (r : ℕ),
        avgPermTuple U τ (fun π =>
          ((dynMISLevel dMin π A (min r τ) ∆ dynMISLevel dMin π B (min r τ)).card : ℝ)) ≤ 1 :=
      fun r => (lem_rec_bound dMin hAU hBU (Nat.min_le_right r τ)).trans hAB_real
    have hpt : ∀ π : Fin τ → List V, IsPermTuple U π →
        ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ) ≤
          2 * ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
                dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ) +
          2 * (((dynMISLevel dMin π A (min (i₀ - 1) τ) ∆
                  dynMISLevel dMin π B (min (i₀ - 1) τ)).card : ℝ) +
               ((dynMISLevel dMin π A (min i₀ τ) ∆
                  dynMISLevel dMin π B (min i₀ τ)).card : ℝ) +
               ((dynMISLevel dMin π A (min (i₀ + 1) τ) ∆
                  dynMISLevel dMin π B (min (i₀ + 1) τ)).card : ℝ)) := by
      intro π hπ
      have hj_pos : 0 < starIndex dMin k π A := by
        by_contra h0
        have hj0 : starIndex dMin k π A = 0 := by omega
        exact (not_le_of_gt hAk) ((starIndex_eq_zero_iff dMin k π A (htopA π)).1 hj0)
      have hj_le : starIndex dMin k π A ≤ τ := starIndex_le dMin k π A
      have hcl : ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ) ≤
          2 * ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
                dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ) +
          2 * ((dynMISLevel dMin π A (starIndex dMin k π A - 1) ∆
                dynMISLevel dMin π B (starIndex dMin k π A - 1)).card : ℝ) := by
        exact_mod_cast claim_output_symmDiff_le dMin π hAB (htopA π) (htopB π) hj_pos
      have hjm1_bound :
          ((dynMISLevel dMin π A (starIndex dMin k π A - 1) ∆
            dynMISLevel dMin π B (starIndex dMin k π A - 1)).card : ℝ) ≤
          ((dynMISLevel dMin π A (min (i₀ - 1) τ) ∆
            dynMISLevel dMin π B (min (i₀ - 1) τ)).card : ℝ) +
          ((dynMISLevel dMin π A (min i₀ τ) ∆
            dynMISLevel dMin π B (min i₀ τ)).card : ℝ) +
          ((dynMISLevel dMin π A (min (i₀ + 1) τ) ∆
            dynMISLevel dMin π B (min (i₀ + 1) τ)).card : ℝ) := by
        have hn0 : (0 : ℝ) ≤ ((dynMISLevel dMin π A (min (i₀ - 1) τ) ∆
            dynMISLevel dMin π B (min (i₀ - 1) τ)).card : ℝ) := Nat.cast_nonneg _
        have hn1 : (0 : ℝ) ≤ ((dynMISLevel dMin π A (min i₀ τ) ∆
            dynMISLevel dMin π B (min i₀ τ)).card : ℝ) := Nat.cast_nonneg _
        have hn2 : (0 : ℝ) ≤ ((dynMISLevel dMin π A (min (i₀ + 1) τ) ∆
            dynMISLevel dMin π B (min (i₀ + 1) τ)).card : ℝ) := Nat.cast_nonneg _
        rcases hi₀ π hπ with h | h | h
        · have heq : starIndex dMin k π A - 1 = min (i₀ - 1) τ := by omega
          rw [heq]; linarith
        · have heq : starIndex dMin k π A - 1 = min i₀ τ := by omega
          rw [heq]; linarith
        · have heq : starIndex dMin k π A - 1 = min (i₀ + 1) τ := by omega
          rw [heq]; linarith
      linarith
    calc avgPermTuple U τ (fun π =>
            ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ))
        ≤ avgPermTuple U τ (fun π =>
            2 * ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
                  dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ) +
            2 * (((dynMISLevel dMin π A (min (i₀ - 1) τ) ∆
                    dynMISLevel dMin π B (min (i₀ - 1) τ)).card : ℝ) +
                 ((dynMISLevel dMin π A (min i₀ τ) ∆
                    dynMISLevel dMin π B (min i₀ τ)).card : ℝ) +
                 ((dynMISLevel dMin π A (min (i₀ + 1) τ) ∆
                    dynMISLevel dMin π B (min (i₀ + 1) τ)).card : ℝ))) :=
          avgPermTuple_mono hpt
      _ = 2 * avgPermTuple U τ (fun π =>
            ((dynMISLevel dMin π A (starIndex dMin k π A) ∆
              dynMISLevel dMin π B (starIndex dMin k π A)).card : ℝ)) +
          2 * (avgPermTuple U τ (fun π =>
                ((dynMISLevel dMin π A (min (i₀ - 1) τ) ∆
                  dynMISLevel dMin π B (min (i₀ - 1) τ)).card : ℝ)) +
               avgPermTuple U τ (fun π =>
                ((dynMISLevel dMin π A (min i₀ τ) ∆
                  dynMISLevel dMin π B (min i₀ τ)).card : ℝ)) +
               avgPermTuple U τ (fun π =>
                ((dynMISLevel dMin π A (min (i₀ + 1) τ) ∆
                  dynMISLevel dMin π B (min (i₀ + 1) τ)).card : ℝ))) := by
          rw [avgPermTuple_add, avgPermTuple_const_mul, avgPermTuple_const_mul,
            avgPermTuple_add, avgPermTuple_add]
      _ ≤ 2 * 1 + 2 * (1 + 1 + 1) := by
          have h0 := hprev_le (i₀ - 1)
          have h1 := hprev_le i₀
          have h2 := hprev_le (i₀ + 1)
          linarith
      _ = 8 := by norm_num

/-- Conditional exact constant `4` in `lem:exp Delta S bound`: whenever `i⋆(t-1)` is deterministic
(equals a fixed level `j` across all valid permutation tuples), `𝔼[|δ_t(S)|] ≤ 4`. -/
theorem lem_exp_delta_S_bound_of_fixed_level [LinearOrder V] {dMin dMax : ℝ≥0} {U A B : Finset V}
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hbA : HasBoundedDistances A dMin dMax) (hbB : HasBoundedDistances B dMin dMax)
    {τ k j : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) (htop : dMax ≤ levelLambda dMin τ)
    (hAB : (A ∆ B).card ≤ 1) (hjpos : 0 < j) (hjle : j ≤ τ)
    (hfixed : ∀ π : Fin τ → List V, IsPermTuple U π → starIndex dMin k π A = j) :
    avgPermTuple U τ (fun π =>
      ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ)) ≤ 4 := by
  have htopA : ∀ π : Fin τ → List V, (dynMISLevel dMin π A τ).card ≤ k := fun π =>
    (card_dynMISLevel_top_le_one hbA hτ htop π).trans hk
  have htopB : ∀ π : Fin τ → List V, (dynMISLevel dMin π B τ).card ≤ k := fun π =>
    (card_dynMISLevel_top_le_one hbB hτ htop π).trans hk
  have hAB_real : ((A ∆ B).card : ℝ) ≤ 1 := by exact_mod_cast hAB
  calc avgPermTuple U τ (fun π =>
          ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ))
      ≤ avgPermTuple U τ (fun π =>
          2 * ((dynMISLevel dMin π A j ∆ dynMISLevel dMin π B j).card : ℝ) +
          2 * ((dynMISLevel dMin π A (j - 1) ∆ dynMISLevel dMin π B (j - 1)).card : ℝ)) := by
        refine avgPermTuple_mono fun π hπ => ?_
        have hcl := claim_output_symmDiff_le dMin π hAB (htopA π) (htopB π)
          ((hfixed π hπ).symm ▸ hjpos)
        rw [hfixed π hπ] at hcl
        exact_mod_cast hcl
    _ = 2 * avgPermTuple U τ (fun π =>
          ((dynMISLevel dMin π A j ∆ dynMISLevel dMin π B j).card : ℝ)) +
        2 * avgPermTuple U τ (fun π =>
          ((dynMISLevel dMin π A (j - 1) ∆ dynMISLevel dMin π B (j - 1)).card : ℝ)) := by
        rw [avgPermTuple_add, avgPermTuple_const_mul, avgPermTuple_const_mul]
    _ ≤ 2 * 1 + 2 * 1 := by
        have h1 := (lem_rec_bound dMin hAU hBU hjle).trans hAB_real
        have h2 := (lem_rec_bound dMin hAU hBU (Nat.le_trans (Nat.sub_le j 1) hjle)).trans hAB_real
        linarith
    _ = 4 := by norm_num

/-! ### Section 2.3: Concrete Operational Update Time and Theorem 1.1 (`thm:result1`) -/

/-- Concrete per-level operational update state and work for level `idx + 1` (`1 ≤ idx + 1 ≤ τ`)
of `Dynk` when transitioning from `A` to `B`: runs `batchMISExec` on `thresholdGraph V λ_{idx+1}`,
plus adjacency discovery `|I_{idx}(B) \ I_{idx}(A)| * (n + 1)` and BST maintenance
`(|δ(I_{idx})| + |δ(I_{idx+1})|) * (n + 1)`. -/
noncomputable def dynKCenterLevelUpdate [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (A B : Finset V) (n : ℕ) (idx : Fin τ) : MISState V × ℕ := by
  classical
  let G := thresholdGraph V (levelLambda dMin (idx.1 + 1))
  let prevA := dynMISLevel dMin π A idx.1
  let prevB := dynMISLevel dMin π B idx.1
  let dlist := (prevA \ prevB).sort (· ≤ ·)
  let ilist := (prevB \ prevA).sort (· ≤ ·)
  let st0 := mkMISState G ((π idx).filter fun z => decide (z ∈ prevA))
  let misRes := batchMISExec G (π idx) st0 dlist ilist
  let adjWork := (prevB \ prevA).card * (n + 1)
  let bstWork := ((prevA ∆ prevB).card + (st0.mis ∆ misRes.1.mis).card) * (n + 1)
  exact (misRes.1, misRes.2 + adjWork + bstWork)

/-- Total concrete operational update work of `Dynk` across all `τ` threshold levels. -/
noncomputable def dynKCenterStepWork [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (A B : Finset V) (n : ℕ) : ℕ :=
  ∑ idx : Fin τ, (dynKCenterLevelUpdate dMin π A B n idx).2

/-- Correctness and expected work bound for a single level `idx` of `Dynk`: `dynKCenterLevelUpdate`
maintains a valid `MISState` for `thresholdGraph V λ_{idx+1}` with output MIS equal to
`dynMISLevel dMin π B (idx + 1)` and expected operational work at most
`9 * (n + 1) * |A ∆ B|`. -/
theorem dynKCenterLevelUpdate_spec [LinearOrder V] (dMin : ℝ≥0) {U A B : Finset V} {n τ : ℕ}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAn : A.card ≤ n) (hBn : B.card ≤ n) (idx : Fin τ) :
    (∀ π : Fin τ → List V, IsPermTuple U π →
      ∀ [DecidableRel (thresholdGraph V (levelLambda dMin (idx.1 + 1))).Adj],
      let res := dynKCenterLevelUpdate dMin π A B n idx
      res.1.Valid (thresholdGraph V (levelLambda dMin (idx.1 + 1))) ∧
      res.1.mis = dynMISLevel dMin π B (idx.1 + 1)) ∧
    avgPermTuple U τ (fun π => ((dynKCenterLevelUpdate dMin π A B n idx).2 : ℝ)) ≤
      9 * ((n : ℝ) + 1) * ((A ∆ B).card : ℝ) := by
  classical
  have hinv_all : ∀ π : Fin τ → List V, IsPermTuple U π →
      ∀ [DecidableRel (thresholdGraph V (levelLambda dMin (idx.1 + 1))).Adj],
      let G := thresholdGraph V (levelLambda dMin (idx.1 + 1))
      let res := dynKCenterLevelUpdate dMin π A B n idx
      res.1.Valid G ∧
      res.1.order = (π idx).filter (fun z => decide (z ∈ dynMISLevel dMin π B idx.1)) ∧
      res.1.mis = dynMISLevel dMin π B (idx.1 + 1) := by
    intro π hπ instDec
    set G := thresholdGraph V (levelLambda dMin (idx.1 + 1))
    set pA := dynMISLevel dMin π A idx.1
    set pB := dynMISLevel dMin π B idx.1
    have hpAU : pA ⊆ U := (dynMISLevel_subset dMin π A idx.1).trans hAU
    have hpBU : pB ⊆ U := (dynMISLevel_subset dMin π B idx.1).trans hBU
    have hpAn : pA.card ≤ n := (Finset.card_le_card (dynMISLevel_subset dMin π A idx.1)).trans hAn
    have hpBn : pB.card ≤ n := (Finset.card_le_card (dynMISLevel_subset dMin π B idx.1)).trans hBn
    have hdnd : ((pA \ pB).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hd : ((pA \ pB).sort (· ≤ ·)).toFinset = pA \ pB := by ext x; simp
    have hind : ((pB \ pA).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hi : ((pB \ pA).sort (· ≤ ·)).toFinset = pB \ pA := by ext x; simp
    have hb := (avgPerm_batchMISExec_spec G hpAU hpBU hpAn hpBn hdnd hd hind hi).1 (π idx)
      (hπ.mem idx)
    have hfst : (dynKCenterLevelUpdate dMin π A B n idx).1 =
        (batchMISExec G (π idx) (mkMISState G ((π idx).filter fun z => decide (z ∈ pA)))
          ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).1 := by
      unfold dynKCenterLevelUpdate
      simp only [G, pA, pB]
      convert rfl
    dsimp only
    rw [hfst]
    refine ⟨by convert hb.1, hb.2, ?_⟩
    rw [hb.1.mis_eq, hb.2, dynMISLevel_succ_of_lt dMin π B idx.2]
  refine ⟨fun π hπ _ => ⟨(hinv_all π hπ).1, (hinv_all π hπ).2.2⟩, ?_⟩
  have hle_tau : idx.1 + 1 ≤ τ := idx.2
  let workPrefix : (Fin (idx.1 + 1) → List V) → ℝ := fun p =>
    ((dynKCenterLevelUpdate dMin p A B n ⟨idx.1, Nat.lt_succ_self idx.1⟩).2 : ℝ)
  have hmarg : avgPermTuple U τ (fun π => ((dynKCenterLevelUpdate dMin π A B n idx).2 : ℝ)) =
      avgPermTuple U (idx.1 + 1) workPrefix := by
    rw [← avgPermTuple_prefix U hle_tau workPrefix]
    refine avgPermTuple_congr fun π _ => ?_
    have hA : dynMISLevel dMin (tuplePrefix hle_tau π) A idx.1 = dynMISLevel dMin π A idx.1 := by
      rw [dynMISLevel_tuplePrefix dMin (Nat.le_succ idx.1) (tuplePrefix hle_tau π) A,
        tuplePrefix_comp, ← dynMISLevel_tuplePrefix dMin (Nat.le_of_succ_le hle_tau) π A]
    have hB : dynMISLevel dMin (tuplePrefix hle_tau π) B idx.1 = dynMISLevel dMin π B idx.1 := by
      rw [dynMISLevel_tuplePrefix dMin (Nat.le_succ idx.1) (tuplePrefix hle_tau π) B,
        tuplePrefix_comp, ← dynMISLevel_tuplePrefix dMin (Nat.le_of_succ_le hle_tau) π B]
    have hidx : tuplePrefix hle_tau π ⟨idx.1, Nat.lt_succ_self idx.1⟩ = π idx := by
      rw [tuplePrefix_apply]; rfl
    simp only [workPrefix, dynKCenterLevelUpdate, hA, hB, hidx]
  rw [hmarg, avgPermTuple_succ]
  have hinner : avgPermTuple U idx.1 (fun head => avgPerm U fun last =>
      workPrefix (Fin.snoc head last)) ≤
      avgPermTuple U idx.1 (fun head =>
        9 * ((n : ℝ) + 1) *
          ((dynMISLevel dMin head A idx.1 ∆ dynMISLevel dMin head B idx.1).card : ℝ)) := by
    refine avgPermTuple_mono fun head _ => ?_
    set G := thresholdGraph V (levelLambda dMin (idx.1 + 1))
    set pA := dynMISLevel dMin head A idx.1
    set pB := dynMISLevel dMin head B idx.1
    have hpAU : pA ⊆ U := (dynMISLevel_subset dMin head A idx.1).trans hAU
    have hpBU : pB ⊆ U := (dynMISLevel_subset dMin head B idx.1).trans hBU
    have hpAn : pA.card ≤ n :=
      (Finset.card_le_card (dynMISLevel_subset dMin head A idx.1)).trans hAn
    have hpBn : pB.card ≤ n :=
      (Finset.card_le_card (dynMISLevel_subset dMin head B idx.1)).trans hBn
    have hdnd : ((pA \ pB).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hd : ((pA \ pB).sort (· ≤ ·)).toFinset = pA \ pB := by ext x; simp
    have hind : ((pB \ pA).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hi : ((pB \ pA).sort (· ≤ ·)).toFinset = pB \ pA := by ext x; simp
    have hbatch := avgPerm_batchMISExec_spec G hpAU hpBU hpAn hpBn hdnd hd hind hi
    have hrec_next := avgPerm_lexMIS_batch_recourse_le G hpAU hpBU
    have hcongr_inner : avgPerm U (fun last => workPrefix (Fin.snoc head last)) =
        avgPerm U (fun last =>
          ((batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
              ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).2 : ℝ)) +
        ((pB \ pA).card : ℝ) * ((n : ℝ) + 1) +
        ((pA ∆ pB).card : ℝ) * ((n : ℝ) + 1) +
        avgPerm U (fun last =>
          ((lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
            lexMIS G (last.filter fun z => decide (z ∈ pB))).card : ℝ)) * ((n : ℝ) + 1) := by
      have hmul_pull :
          avgPerm U (fun last =>
            ((lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
              lexMIS G (last.filter fun z => decide (z ∈ pB))).card : ℝ) * ((n : ℝ) + 1)) =
          avgPerm U (fun last =>
            ((lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
              lexMIS G (last.filter fun z => decide (z ∈ pB))).card : ℝ)) * ((n : ℝ) + 1) := by
        rw [mul_comm, ← avgPerm_const_mul]
        refine avgPerm_congr fun _ _ => mul_comm _ _
      have hrhs :
          avgPerm U (fun last =>
            ((batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
                ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).2 : ℝ)) +
          ((pB \ pA).card : ℝ) * ((n : ℝ) + 1) +
          ((pA ∆ pB).card : ℝ) * ((n : ℝ) + 1) +
          avgPerm U (fun last =>
            ((lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
              lexMIS G (last.filter fun z => decide (z ∈ pB))).card : ℝ)) * ((n : ℝ) + 1) =
          avgPerm U (fun last =>
            ((batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
                ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).2 : ℝ) +
            ((pB \ pA).card : ℝ) * ((n : ℝ) + 1) +
            ((pA ∆ pB).card : ℝ) * ((n : ℝ) + 1) +
            ((lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
              lexMIS G (last.filter fun z => decide (z ∈ pB))).card : ℝ) * ((n : ℝ) + 1)) := by
        rw [avgPerm_add, avgPerm_add, avgPerm_add, avgPerm_const, avgPerm_const, hmul_pull]
      rw [hrhs]
      refine avgPerm_congr fun last hl => ?_
      have hlast :
          (Fin.snoc head last : Fin (idx.1 + 1) → List V) ⟨idx.1, Nat.lt_succ_self idx.1⟩ =
            last := by
        rw [show (⟨idx.1, Nat.lt_succ_self idx.1⟩ : Fin (idx.1 + 1)) = Fin.last idx.1 from rfl]
        exact Fin.snoc_last (α := fun _ => List V) last head
      have hbinv := hbatch.1 last hl
      have hmis_eq : (batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
          ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).1.mis =
          lexMIS G (last.filter fun z => decide (z ∈ pB)) := by
        rw [hbinv.1.mis_eq, hbinv.2]
      have hstep_val : (dynKCenterLevelUpdate dMin (Fin.snoc head last) A B n
            ⟨idx.1, Nat.lt_succ_self idx.1⟩).2 =
          (batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
              ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).2 +
            (pB \ pA).card * (n + 1) +
            ((pA ∆ pB).card +
              (lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
                lexMIS G (last.filter fun z => decide (z ∈ pB))).card) * (n + 1) := by
        unfold dynKCenterLevelUpdate
        simp only [dynMISLevel_snoc dMin head last A, dynMISLevel_snoc dMin head last B,
          hlast, mkMISState_mis]
        change (batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
            ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).2 +
          (pB \ pA).card * (n + 1) +
          ((pA ∆ pB).card +
            (lexMIS G (last.filter fun z => decide (z ∈ pA)) ∆
              (batchMISExec G last (mkMISState G (last.filter fun z => decide (z ∈ pA)))
                ((pA \ pB).sort (· ≤ ·)) ((pB \ pA).sort (· ≤ ·))).1.mis).card) * (n + 1) = _
        rw [hmis_eq]
      simp only [workPrefix, hstep_val]
      push_cast
      ring
    rw [hcongr_inner]
    have hsub_card : ((pB \ pA).card : ℝ) ≤ ((pA ∆ pB).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun x hx =>
        Finset.mem_symmDiff.2 (Or.inr (Finset.mem_sdiff.1 hx))
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hbw := hbatch.2
    nlinarith
  refine hinner.trans ?_
  rw [avgPermTuple_const_mul]
  have hrec := lem_rec_bound dMin hAU hBU (le_refl idx.1)
  have hpos : (0 : ℝ) ≤ 9 * ((n : ℝ) + 1) := by positivity
  nlinarith

/-- Expected worst-case operational update time of `Dynk` across all `τ` levels: at most
`9 * (n + 1) * τ * |A ∆ B|` (`≤ 9 * (n + 1) * τ = O(n log Δ)` for each single update). -/
theorem dynKCenterStepWork_expected_le [LinearOrder V] (dMin : ℝ≥0) {U A B : Finset V} {n τ : ℕ}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAn : A.card ≤ n) (hBn : B.card ≤ n) :
    avgPermTuple U τ (fun π => ((dynKCenterStepWork dMin π A B n : ℕ) : ℝ)) ≤
      9 * ((n : ℝ) + 1) * (τ : ℝ) * ((A ∆ B).card : ℝ) := by
  have hsum : avgPermTuple U τ (fun π => ((dynKCenterStepWork dMin π A B n : ℕ) : ℝ)) =
      ∑ idx : Fin τ, avgPermTuple U τ (fun π =>
        ((dynKCenterLevelUpdate dMin π A B n idx).2 : ℝ)) := by
    rw [← avgPermTuple_sum]
    refine avgPermTuple_congr fun π _ => ?_
    simp [dynKCenterStepWork]
  rw [hsum]
  calc ∑ idx : Fin τ, avgPermTuple U τ (fun π =>
          ((dynKCenterLevelUpdate dMin π A B n idx).2 : ℝ))
      ≤ ∑ _idx : Fin τ, (9 * ((n : ℝ) + 1) * ((A ∆ B).card : ℝ)) := by
        refine Finset.sum_le_sum fun idx _ =>
          (dynKCenterLevelUpdate_spec dMin hAU hBU hAn hBn idx).2
    _ = (τ : ℝ) * (9 * ((n : ℝ) + 1) * ((A ∆ B).card : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 9 * ((n : ℝ) + 1) * (τ : ℝ) * ((A ∆ B).card : ℝ) := by ring

/-- **Theorem 1.1 (`thm:result1`)**: On any fully dynamic metric space `(V, d)` undergoing a valid
update sequence `σ` with bounded distances `0 < dMin ≤ dMax` on `U = updateUniverse W₀ σ` and
active size `|V^(t)| ≤ n` at every step `t`, `Dynk` with `τ = tauOfBounds dMin dMax = O(log Δ)`
explicitly maintains:
1. A deterministic `8`-approximate `k`-center solution `S^(t) ⊆ V^(t)` with `|S^(t)| ≤ k`;
2. Valid executable `MISState` representations across all `τ` threshold levels;
3. `O(1)` expected worst-case recourse (`≤ 8` unconditionally, and `≤ 4` on deterministic-index
   steps via `lem_exp_delta_S_bound_of_fixed_level`);
4. `O(n log Δ)` (hence `O(n log⁴ n log Δ)`) expected worst-case operational update time
   (`≤ 9 * (n + 1) * τ`). -/
theorem theorem_result1 [LinearOrder V] {W₀ : Finset V} {σ : List (DynamicUpdate V)}
    (hvalid : ValidUpdateSeq W₀ σ) {dMin dMax : ℝ≥0}
    (hb : HasBoundedDistances (updateUniverse W₀ σ) dMin dMax)
    {k n : ℕ} (hk : 1 ≤ k) (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    let U := updateUniverse W₀ σ
    let τ := tauOfBounds dMin dMax
    (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U π →
      dynKCenterOutput dMin k π (spaceAt W₀ σ t) ⊆ spaceAt W₀ σ t ∧
      (dynKCenterOutput dMin k π (spaceAt W₀ σ t)).card ≤ k ∧
      clusterCost (dynKCenterOutput dMin k π (spaceAt W₀ σ t)) (spaceAt W₀ σ t) ≤
        8 * optKCenter k (spaceAt W₀ σ t)) ∧
    (∀ t < σ.length,
      (∀ idx : Fin τ, ∀ π : Fin τ → List V, IsPermTuple U π →
        ∀ [DecidableRel (thresholdGraph V (levelLambda dMin (idx.1 + 1))).Adj],
        let res := dynKCenterLevelUpdate dMin π (spaceAt W₀ σ t) (spaceAt W₀ σ (t + 1)) n idx
        res.1.Valid (thresholdGraph V (levelLambda dMin (idx.1 + 1))) ∧
        res.1.mis = dynMISLevel dMin π (spaceAt W₀ σ (t + 1)) (idx.1 + 1)) ∧
      avgPermTuple U τ (fun π =>
        ((dynKCenterOutput dMin k π (spaceAt W₀ σ t) ∆
          dynKCenterOutput dMin k π (spaceAt W₀ σ (t + 1))).card : ℝ)) ≤ 8 ∧
      avgPermTuple U τ (fun π =>
        ((dynKCenterStepWork dMin π (spaceAt W₀ σ t) (spaceAt W₀ σ (t + 1)) n : ℕ) : ℝ)) ≤
        9 * ((n : ℝ) + 1) * (τ : ℝ)) := by
  set U := updateUniverse W₀ σ
  set τ := tauOfBounds dMin dMax
  have hτ : 1 ≤ τ := le_trans (by norm_num : 1 ≤ 2) (two_le_tauOfBounds dMin dMax)
  have htop : dMax ≤ levelLambda dMin τ := dMax_le_levelLambda_tauOfBounds hb.dMin_pos
  have hb_step : ∀ t, HasBoundedDistances (spaceAt W₀ σ t) dMin dMax := fun t =>
    let hsub := subset_updateUniverse_of_step W₀ σ t
    ⟨hb.dMin_pos, hb.dMin_le_dMax,
      fun x hx y hy => hb.dMin_le x (hsub hx) y (hsub hy),
      fun x hx y hy => hb.le_dMax x (hsub hx) y (hsub hy)⟩
  refine ⟨fun t _ π hπ => ?_, fun t ht => ?_⟩
  · have hsub := subset_updateUniverse_of_step W₀ σ t
    have htop_card : (dynMISLevel dMin π (spaceAt W₀ σ t) τ).card ≤ k :=
      (card_dynMISLevel_top_le_one (hb_step t) hτ htop π).trans hk
    exact ⟨dynKCenterOutput_subset dMin k π _,
      dynKCenterOutput_card_le dMin k π _ htop_card,
      dynKCenterOutput_eight_approx hsub (hb_step t) hτ hk htop hπ⟩
  · have hsub0 := subset_updateUniverse_of_step W₀ σ t
    have hsub1 := subset_updateUniverse_of_step W₀ σ (t + 1)
    have hcard_diff : (spaceAt W₀ σ t ∆ spaceAt W₀ σ (t + 1)).card = 1 := by
      rw [spaceAt_succ W₀ σ ht]
      exact card_symmDiff_applyUpdate (hvalid.valid_at ht)
    have hwork := dynKCenterStepWork_expected_le dMin hsub0 hsub1 (hn t (Nat.le_of_lt ht))
      (hn (t + 1) ht) (τ := τ)
    rw [hcard_diff, Nat.cast_one, mul_one] at hwork
    refine ⟨fun idx => (dynKCenterLevelUpdate_spec dMin hsub0 hsub1 (hn t (Nat.le_of_lt ht))
        (hn (t + 1) ht) idx).1,
      lem_exp_delta_S_bound hsub0 hsub1 (hb_step t) (hb_step (t + 1)) hτ hk htop hcard_diff.le,
      hwork⟩

end DynKCenterAnalysis

end Papers.arxiv_2410_11470
