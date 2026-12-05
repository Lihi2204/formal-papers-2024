module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.Defs

import Mathlib.Tactic.Linarith

/-!
# FFD, HFFD, and First-Fit-Valid Characterization (`arXiv:2411.04391`, Section 2)

This module formalizes the bin-by-bin and item-by-item First Fit Decreasing (FFD) algorithms,
their exact equivalence, the Heterogeneous First Fit Decreasing (HFFD) algorithm, and the
Section 2 propositions connecting FFD and HFFD to benchmark bundles and First-Fit-Valid (FFV)
allocations.

## Main definitions

* `Papers.arxiv_2411_04391.ffdBundle`, `ffdAlloc`, `ffdBins`: bin-by-bin and item-by-item
  First Fit Decreasing algorithms (`main.tex:182`).
* `Papers.arxiv_2411_04391.hffdBundleAlloc`, `hffdAgentAlloc`, `hffdLastAgent`: Heterogeneous
  First Fit Decreasing (`main.tex:186`).

## Main results

* `Papers.arxiv_2411_04391.ffd_eq_benchmark`: Proposition `prop-lexiffd` (`main.tex:220-225`).
* `Papers.arxiv_2411_04391.ffdBins_getD_eq_ffdBinAt`: equivalence between item-by-item and
  bin-by-bin FFD (`main.tex:182`).
* `Papers.arxiv_2411_04391.hffd_firstFitValid`: Proposition `prop-HFFD-first-fit`
  (`main.tex:252-259`).
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Greedy single-bin FFD scan and `IsLexMax` -/

/-- Greedy single-bin FFD scan: processes chores of `l` in descending `v`-cost order, adding a
chore whenever its cost plus the current bundle cost is at most `τ`. -/
noncomputable def ffdScanList {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], acc => acc
  | c :: cs, acc =>
      if bundleCost v acc + v c ≤ τ then
        ffdScanList v τ cs (insert c acc)
      else
        ffdScanList v τ cs acc

theorem ffdScanList_nil {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (acc : Finset (Fin m)) :
    ffdScanList v τ [] acc = acc := by rfl

theorem ffdScanList_cons {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (c : Fin m) (cs : List (Fin m))
    (acc : Finset (Fin m)) :
    ffdScanList v τ (c :: cs) acc =
      if bundleCost v acc + v c ≤ τ then
        ffdScanList v τ cs (insert c acc)
      else
        ffdScanList v τ cs acc := by rfl

/-- Single-bin greedy FFD selection on remaining chores `rem`. -/
noncomputable def ffdBundle {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (rem : Finset (Fin m)) :
    Finset (Fin m) :=
  ffdScanList v τ (sortedBundle v rem) ∅

theorem ffdBundle_eq_ffdScanList {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (rem : Finset (Fin m)) :
    ffdBundle v τ rem = ffdScanList v τ (sortedBundle v rem) ∅ := by rfl

private theorem ffdScanList_spec {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) (τ : ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      l.Nodup →
      l.Pairwise (choreOrd v) →
      (∀ c ∈ acc, ∀ d ∈ l, choreOrd v c d) →
      (∀ c ∈ acc, c ∉ l) →
      bundleCost v acc ≤ τ →
      (ffdScanList v τ l acc ⊆ acc ∪ l.toFinset) ∧
      (acc ⊆ ffdScanList v τ l acc) ∧
      (bundleCost v (ffdScanList v τ l acc) ≤ τ) ∧
      (∀ c ∈ l, c ∉ ffdScanList v τ l acc →
        τ < bundleCost v ((ffdScanList v τ l acc).filter fun d ↦ v c ≤ v d) + v c) := by
  intro l
  induction l with
  | nil =>
      intro acc _ _ _ _ hacc
      exact ⟨by simp [ffdScanList], by simp [ffdScanList], hacc, by simp⟩
  | cons a cs ih =>
      intro acc hnd hpw hord hdisj hacc
      obtain ⟨ha_not, hcs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ha_pw, hcs_pw⟩ := List.pairwise_cons.mp hpw
      have ha_not_acc : a ∉ acc := fun h ↦ hdisj a h List.mem_cons_self
      rw [ffdScanList]
      split_ifs with hfit
      · have hord' : ∀ c ∈ insert a acc, ∀ d ∈ cs, choreOrd v c d := by
          intro c hc d hd
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ha_pw d hd
          · exact hord c hc d (List.mem_cons_of_mem a hd)
        have hdisj' : ∀ c ∈ insert a acc, c ∉ cs := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ha_not
          · exact fun h ↦ hdisj c hc (List.mem_cons_of_mem a h)
        have hcost' : bundleCost v (insert a acc) ≤ τ := by
          rw [bundleCost_insert v ha_not_acc]
          linarith
        obtain ⟨hsub, hacc', hle, hrej⟩ := ih (insert a acc) hcs_nd hcs_pw hord' hdisj' hcost'
        refine ⟨?_, (Finset.subset_insert a acc).trans hacc', hle, ?_⟩
        · intro x hx
          have hx' := hsub hx
          simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx' ⊢
          tauto
        · intro c hc hcnot
          rcases List.mem_cons.mp hc with rfl | hcs
          · exact (hcnot (hacc' (Finset.mem_insert_self c acc))).elim
          · exact hrej c hcs hcnot
      · have hord' : ∀ c ∈ acc, ∀ d ∈ cs, choreOrd v c d :=
          fun c hc d hd ↦ hord c hc d (List.mem_cons_of_mem a hd)
        have hdisj' : ∀ c ∈ acc, c ∉ cs :=
          fun c hc h ↦ hdisj c hc (List.mem_cons_of_mem a h)
        obtain ⟨hsub, hacc', hle, hrej⟩ := ih acc hcs_nd hcs_pw hord' hdisj' hacc
        refine ⟨?_, hacc', hle, ?_⟩
        · intro x hx
          have hx' := hsub hx
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx' ⊢
          tauto
        · intro c hc hcnot
          rcases List.mem_cons.mp hc with rfl | hcs
          · have hsub_filt : acc ⊆ (ffdScanList v τ cs acc).filter fun d ↦ v c ≤ v d := by
              intro d hd
              exact Finset.mem_filter.mpr
                ⟨hacc' hd, cost_ge_of_choreOrd (hord d hd c List.mem_cons_self)⟩
            have hle_filt := bundleCost_mono hv hsub_filt
            linarith
          · exact hrej c hcs hcnot

theorem ffdBundle_subset {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ)
    (rem : Finset (Fin m)) : ffdBundle v τ rem ⊆ rem := by
  have hspec := ffdScanList_spec hv τ (sortedBundle v rem) ∅
    (nodup_sortedBundle v rem) (pairwise_sortedBundle v rem)
    (by simp) (by simp) (by simpa using hτ)
  intro c hc
  have := hspec.1 hc
  simpa [mem_sortedBundle] using this

theorem ffdBundle_cost_le {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ)
    (rem : Finset (Fin m)) : bundleCost v (ffdBundle v τ rem) ≤ τ :=
  (ffdScanList_spec hv τ (sortedBundle v rem) ∅
    (nodup_sortedBundle v rem) (pairwise_sortedBundle v rem)
    (by simp) (by simp) (by simpa using hτ)).2.2.1

theorem ffdBundle_reject_gt {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ)
    {rem : Finset (Fin m)} {c : Fin m} (hc : c ∈ rem) (hcnot : c ∉ ffdBundle v τ rem) :
    τ < bundleCost v ((ffdBundle v τ rem).filter fun d ↦ v c ≤ v d) + v c :=
  (ffdScanList_spec hv τ (sortedBundle v rem) ∅
    (nodup_sortedBundle v rem) (pairwise_sortedBundle v rem)
    (by simp) (by simp) (by simpa using hτ)).2.2.2 c ((mem_sortedBundle v rem c).mpr hc) hcnot

/-- The greedy FFD bundle `ffdBundle v τ rem` is a lexicographically maximal subset of `rem`
with respect to `v` and `τ`. -/
theorem isLexMax_ffdBundle {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v) {τ : ℝ} (hτ : 0 ≤ τ)
    (rem : Finset (Fin m)) : IsLexMax v τ rem (ffdBundle v τ rem) := by
  have hv0 : ∀ c, 0 ≤ v c := hv.nonneg
  rw [isLexMax_iff]
  refine ⟨ffdBundle_subset hv0 hτ rem, ffdBundle_cost_le hv0 hτ rem, fun B' hB' hcost ↦ ?_⟩
  rw [← not_lexLt_iff_lexLe]
  intro hlt
  obtain ⟨q, heq, hq⟩ := lexLt_iff.mp hlt
  obtain ⟨c, hc_sdiff, _, hfilt_le, hpref_le⟩ :=
    exists_mem_sdiff_eq_nthCost_of_lexLt hv heq hq
  obtain ⟨hcB', hcnot⟩ := Finset.mem_sdiff.mp hc_sdiff
  have hgt := ffdBundle_reject_gt hv0 hτ (hB' hcB') hcnot
  linarith

/-- Characterization of `IsFirstFitValid`: `A` is FFV iff for every `k : Fin n` and every
feasible `B' ⊆ remainingBefore A k` with `bundleCost v B' ≤ τ`, we have `lexLe v B' (A.bundle k)`.
-/
theorem isFirstFitValid_iff {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsFirstFitValid A v τ ↔
      ∀ k : Fin n, ∀ B' ⊆ remainingBefore A k, bundleCost v B' ≤ τ → lexLe v B' (A.bundle k) := by
  constructor
  · intro hFFV k B' hB' hcost
    have hlex : IsLexMax v τ (remainingBefore A k) (ffdBundle v τ (remainingBefore A k)) :=
      isLexMax_ffdBundle hv hτ (remainingBefore A k)
    have hbm : IsBenchmarkBundle A v τ k (ffdBundle v τ (remainingBefore A k)) :=
      isBenchmarkBundle_iff.mpr hlex
    exact lexLe_trans (hlex.lexLe hB' hcost) (hFFV.lexLe_benchmark k hbm)
  · intro h
    refine isFirstFitValid_of_forall fun k B hB ↦ ?_
    have hlex := isBenchmarkBundle_iff.mp hB
    exact h k B hlex.subset hlex.cost_le

/-- If `Q` is First Fit Valid for `(v, τ)`, `P` matches `Q` lexicographically on indices `< k`,
and `bundleCost v (P.bundle k) ≤ τ`, then `lexLe v (P.bundle k) (Q.bundle k)`. -/
theorem lexLe_of_isFirstFitValid_of_prefix_lexEq {n m : ℕ} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) {τ : ℝ} (hτ : 0 ≤ τ) {P Q : BundleAllocation n m}
    (hQ : IsFirstFitValid Q v τ) {k : Fin n}
    (hpref : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i))
    (hcost : bundleCost v (P.bundle k) ≤ τ) :
    lexLe v (P.bundle k) (Q.bundle k) := by
  obtain ⟨B', hB'sub, hB'eq⟩ := exists_subset_remainingBefore_lexEq hv hpref
  have hB'cost : bundleCost v B' ≤ τ := by
    rwa [← lexEq_bundleCost hv hB'eq]
  exact lexLe_trans (lexLe_of_lexEq hB'eq) ((isFirstFitValid_iff hv hτ).mp hQ k B' hB'sub hB'cost)

/-! ### Bin-by-bin and item-by-item FFD algorithms (`main.tex:182, 220-239`) -/

/-- Remaining chores after running `k` greedy FFD bins. -/
noncomputable def ffdRem {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) : ℕ → Finset (Fin m)
  | 0 => Finset.univ
  | k + 1 => ffdRem v τ k \ ffdBundle v τ (ffdRem v τ k)

theorem ffdRem_zero {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) : ffdRem v τ 0 = Finset.univ := by rfl

theorem ffdRem_succ {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (k : ℕ) :
    ffdRem v τ (k + 1) = ffdRem v τ k \ ffdBundle v τ (ffdRem v τ k) := by rfl

/-- The `k`-th bin (0-indexed) produced by bin-by-bin FFD. -/
noncomputable def ffdBinAt {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (k : ℕ) : Finset (Fin m) :=
  ffdBundle v τ (ffdRem v τ k)

theorem ffdBinAt_eq_ffdBundle {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (k : ℕ) :
    ffdBinAt v τ k = ffdBundle v τ (ffdRem v τ k) := by rfl

private theorem ffdRem_antitone {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ∀ {a b : ℕ}, a ≤ b → ffdRem v τ b ⊆ ffdRem v τ a := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.sdiff_subset.trans ih

theorem ffdBinAt_disjoint {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (ffdBinAt v τ i) (ffdBinAt v τ j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  refine Finset.disjoint_left.mpr fun c hci hcj ↦ ?_
  have hcj_rem : c ∈ ffdRem v τ j := ffdBundle_subset hv hτ _ hcj
  have hcj_succ : c ∈ ffdRem v τ (i + 1) := ffdRem_antitone v τ hlt hcj_rem
  exact (Finset.mem_sdiff.mp hcj_succ).2 hci

theorem ffdRem_eq_sdiff_biUnion {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ∀ k : ℕ, ffdRem v τ k = Finset.univ \ (Finset.range k).biUnion (ffdBinAt v τ)
  | 0 => by simp [ffdRem]
  | k + 1 => by
      have ih := ffdRem_eq_sdiff_biUnion v τ k
      ext c
      simp only [ffdRem, ffdBinAt, ih, Finset.range_add_one, Finset.biUnion_insert,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
      tauto

/-- The `n`-bin FFD allocation `FFD(M, v, τ)` (`main.tex:182`). -/
noncomputable def ffdAlloc (n : ℕ) {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c)
    {τ : ℝ} (hτ : 0 ≤ τ) : BundleAllocation n m where
  bundle k := ffdBinAt v τ k.val
  pairwiseDisjoint _ _ hij := ffdBinAt_disjoint hv hτ (Fin.val_ne_of_ne hij)

theorem ffdAlloc_bundle {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ)
    (k : Fin n) : (ffdAlloc n hv hτ).bundle k = ffdBinAt v τ k.val := by
  rfl

theorem ffdAlloc_bundle_eq_ffdBundle {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ}
    (hτ : 0 ≤ τ) (k : Fin n) : (ffdAlloc n hv hτ).bundle k = ffdBundle v τ (ffdRem v τ k.val) := by
  rfl

theorem ffdAlloc_cost_le {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ)
    (k : Fin n) : bundleCost v ((ffdAlloc n hv hτ).bundle k) ≤ τ :=
  ffdBundle_cost_le hv hτ _

theorem remainingBefore_ffdAlloc {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin n) :
    remainingBefore (ffdAlloc n hv hτ) k = ffdRem v τ k.val := by
  rw [ffdRem_eq_sdiff_biUnion v τ k.val]
  ext c
  rw [mem_remainingBefore, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range, not_exists, not_and,
    ffdAlloc_bundle]
  constructor
  · intro h j hjk
    exact h ⟨j, hjk.trans k.isLt⟩ hjk
  · intro h j hjk
    exact h j.val hjk

/-- **Proposition `prop-lexiffd`** ([Huang and Segal-Halevi 2023], `main.tex:220-225`):
Let `D` be the bundle collection output by `FFD(M, v, τ)`. Then for every `i : Fin n`,
`D_i =_lex B_i`, where `B_i` is the `i`-th benchmark bundle of `D`. -/
theorem ffd_eq_benchmark {n m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v) {τ : ℝ} (hτ : 0 ≤ τ)
    (i : Fin n) (B : Finset (Fin m))
    (hB : IsBenchmarkBundle (ffdAlloc n hv.nonneg hτ) v τ i B) :
    lexEq v ((ffdAlloc n hv.nonneg hτ).bundle i) B := by
  have hv0 : ∀ c, 0 ≤ v c := hv.nonneg
  have hBlex : IsLexMax v τ (remainingBefore (ffdAlloc n hv0 hτ) i) B :=
    isBenchmarkBundle_iff.mp hB
  have hlex : IsLexMax v τ (remainingBefore (ffdAlloc n hv0 hτ) i)
      ((ffdAlloc n hv0 hτ).bundle i) := by
    rw [remainingBefore_ffdAlloc hv0 hτ i, ffdAlloc_bundle, ffdBinAt]
    exact isLexMax_ffdBundle hv hτ (ffdRem v τ i.val)
  have h₁ : lexLe v ((ffdAlloc n hv0 hτ).bundle i) B := hBlex.lexLe hlex.subset hlex.cost_le
  have h₂ : lexLe v B ((ffdAlloc n hv0 hτ).bundle i) := hlex.lexLe hBlex.subset hBlex.cost_le
  rcases lexLe_iff.mp h₁ with heq | hlt
  · exact heq
  · exact (((not_lexLt_iff_lexLe v _ _).mpr h₂) hlt).elim

/-- The output of `FFD(M, v, τ)` is First Fit Valid for any threshold `τ' ≤ τ`. -/
theorem ffdAlloc_firstFitValid {n m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {τ τ' : ℝ} (hτ' : 0 ≤ τ') (hle : τ' ≤ τ) :
    IsFirstFitValid (ffdAlloc n hv.nonneg (hτ'.trans hle)) v τ' := by
  have hv0 : ∀ c, 0 ≤ v c := hv.nonneg
  have hτ : 0 ≤ τ := hτ'.trans hle
  rw [isFirstFitValid_iff hv hτ']
  intro k B' hB' hcost
  have hlex : IsLexMax v τ (remainingBefore (ffdAlloc n hv0 hτ) k)
      ((ffdAlloc n hv0 hτ).bundle k) := by
    rw [remainingBefore_ffdAlloc hv0 hτ k, ffdAlloc_bundle, ffdBinAt]
    exact isLexMax_ffdBundle hv hτ (ffdRem v τ k.val)
  exact hlex.lexLe hB' (hcost.trans hle)

/-! ### Item-by-item FFD and equivalence with bin-by-bin FFD (`main.tex:182`) -/

/-- Insert a chore `c` into the first bin of `bins` where `bundleCost v b + v c ≤ τ`, opening a
new bin `{c}` if no existing bin fits (`main.tex:182`). -/
noncomputable def ffdInsert {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (c : Fin m) :
    List (Finset (Fin m)) → List (Finset (Fin m))
  | [] => [{c}]
  | b :: bs =>
      if bundleCost v b + v c ≤ τ then
        insert c b :: bs
      else
        b :: ffdInsert v τ c bs

theorem ffdInsert_nil {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (c : Fin m) :
    ffdInsert v τ c [] = [{c}] := by rfl

theorem ffdInsert_cons {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (c : Fin m)
    (b : Finset (Fin m)) (bs : List (Finset (Fin m))) :
    ffdInsert v τ c (b :: bs) =
      if bundleCost v b + v c ≤ τ then
        insert c b :: bs
      else
        b :: ffdInsert v τ c bs := by rfl

/-- Item-by-item First Fit Decreasing (`main.tex:182`): processes all chores of `rem` in descending
`v`-cost order, placing each into the first bin where it fits (or opening a new bin). -/
noncomputable def ffdBinsOn {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (rem : Finset (Fin m)) :
    List (Finset (Fin m)) :=
  (sortedBundle v rem).foldl (fun bins c ↦ ffdInsert v τ c bins) []

theorem ffdBinsOn_eq_foldl {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (rem : Finset (Fin m)) :
    ffdBinsOn v τ rem = (sortedBundle v rem).foldl (fun bins c ↦ ffdInsert v τ c bins) [] := by
  rfl

/-- Item-by-item FFD on all chores `Finset.univ`. -/
noncomputable def ffdBins {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) : List (Finset (Fin m)) :=
  ffdBinsOn v τ Finset.univ

theorem ffdBins_eq_foldl {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ffdBins v τ = (sortedBundle v Finset.univ).foldl (fun bins c ↦ ffdInsert v τ c bins) [] := by
  rfl

/-- List of chores rejected during `ffdScanList v τ l acc`. -/
noncomputable def ffdRejected {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    List (Fin m) → Finset (Fin m) → List (Fin m)
  | [], _ => []
  | c :: cs, acc =>
      if bundleCost v acc + v c ≤ τ then
        ffdRejected v τ cs (insert c acc)
      else
        c :: ffdRejected v τ cs acc

private theorem ffdRejected_spec {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      l.Nodup →
      (∀ c ∈ acc, c ∉ l) →
      (ffdRejected v τ l acc).Sublist l ∧
      (∀ c, c ∈ ffdRejected v τ l acc ↔ c ∈ l ∧ c ∉ ffdScanList v τ l acc) := by
  intro l
  induction l with
  | nil =>
      intro acc _ _
      exact ⟨List.Sublist.slnil, by simp [ffdRejected]⟩
  | cons a cs ih =>
      intro acc hnd hdisj
      obtain ⟨ha_not, hcs_nd⟩ := List.nodup_cons.mp hnd
      rw [ffdRejected, ffdScanList]
      split_ifs with hfit
      · have hdisj' : ∀ c ∈ insert a acc, c ∉ cs := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ha_not
          · exact fun h ↦ hdisj c hc (List.mem_cons_of_mem a h)
        obtain ⟨hsub, hmem⟩ := ih (insert a acc) hcs_nd hdisj'
        refine ⟨hsub.trans (List.sublist_cons_self a cs), fun c ↦ ?_⟩
        rw [hmem c]
        constructor
        · rintro ⟨hc, hcnot⟩
          exact ⟨List.mem_cons_of_mem a hc, hcnot⟩
        · rintro ⟨hc, hcnot⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · have hmono : ∀ (l' : List (Fin m)) (s : Finset (Fin m)),
                s ⊆ ffdScanList v τ l' s := by
              intro l'
              induction l' with
              | nil => intro s; exact Finset.Subset.rfl
              | cons x xs ihx =>
                  intro s
                  rw [ffdScanList]
                  split_ifs
                  · exact (Finset.subset_insert x s).trans (ihx _)
                  · exact ihx _
            exact (hcnot (hmono cs (insert c acc) (Finset.mem_insert_self c acc))).elim
          · exact ⟨hc', hcnot⟩
      · have hdisj' : ∀ c ∈ acc, c ∉ cs :=
          fun c hc h ↦ hdisj c hc (List.mem_cons_of_mem a h)
        obtain ⟨hsub, hmem⟩ := ih acc hcs_nd hdisj'
        refine ⟨List.Sublist.cons_cons a hsub, fun c ↦ ?_⟩
        simp only [List.mem_cons, hmem c]
        constructor
        · rintro (rfl | ⟨hc, hcnot⟩)
          · refine ⟨Or.inl rfl, fun ha_in ↦ ?_⟩
            have hsub_u : ∀ (l' : List (Fin m)) (s : Finset (Fin m)),
                ffdScanList v τ l' s ⊆ s ∪ l'.toFinset := by
              intro l'
              induction l' with
              | nil => intro s; simp [ffdScanList]
              | cons x xs ihx =>
                  intro s
                  rw [ffdScanList]
                  split_ifs
                  · intro y hy
                    have := ihx _ hy
                    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
                      List.mem_cons] at this ⊢
                    tauto
                  · intro y hy
                    have := ihx _ hy
                    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at this ⊢
                    tauto
            have := hsub_u cs acc ha_in
            simp only [Finset.mem_union, List.mem_toFinset] at this
            rcases this with hacc_a | hcs_a
            · exact hdisj c hacc_a List.mem_cons_self
            · exact ha_not hcs_a
          · exact ⟨Or.inr hc, hcnot⟩
        · rintro ⟨rfl | hc, hcnot⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hc, hcnot⟩

private theorem foldl_ffdInsert_cons {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ∀ (l : List (Fin m)) (b₀ : Finset (Fin m)) (bs : List (Finset (Fin m))),
      l.foldl (fun bins c ↦ ffdInsert v τ c bins) (b₀ :: bs) =
        ffdScanList v τ l b₀ ::
          (ffdRejected v τ l b₀).foldl (fun bins c ↦ ffdInsert v τ c bins) bs := by
  intro l
  induction l with
  | nil => intro b₀ bs; rfl
  | cons a cs ih =>
      intro b₀ bs
      simp only [List.foldl_cons, ffdInsert, ffdScanList, ffdRejected]
      split_ifs with hfit
      · exact ih (insert a b₀) bs
      · rw [ih b₀ (ffdInsert v τ a bs), List.foldl_cons]

private theorem foldl_ffdInsert_nil {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) :
    ∀ (l : List (Fin m)),
      (∀ c ∈ l, v c ≤ τ) →
      l = [] ∧ l.foldl (fun bins c ↦ ffdInsert v τ c bins) [] = [] ∨
      ∃ a cs, l = a :: cs ∧
        l.foldl (fun bins c ↦ ffdInsert v τ c bins) [] =
          ffdScanList v τ l ∅ ::
            (ffdRejected v τ l ∅).foldl (fun bins c ↦ ffdInsert v τ c bins) [] := by
  intro l hl
  cases l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons a cs =>
      right
      refine ⟨a, cs, rfl, ?_⟩
      have ha : bundleCost v ∅ + v a ≤ τ := by
        simpa using hl a List.mem_cons_self
      simp only [List.foldl_cons, ffdInsert, ffdScanList, ffdRejected, ha, ↓reduceIte]
      exact foldl_ffdInsert_cons v τ cs {a} []

/-- **Equivalence between item-by-item and bin-by-bin FFD** (`main.tex:182`):
Whenever every chore has cost `≤ τ`, the `k`-th bin of item-by-item `ffdBins v τ` (extended by `∅`
beyond its length) is identically equal to the bin-by-bin greedy bundle `ffdBinAt v τ k`. -/
theorem ffdBins_getD_eq_ffdBinAt {m : ℕ} (v : Fin m → ℝ) (τ : ℝ)
    (hle : ∀ c : Fin m, v c ≤ τ) :
    ∀ k : ℕ, (ffdBins v τ).getD k ∅ = ffdBinAt v τ k := by
  have hmain : ∀ (k : ℕ) (rem : Finset (Fin m)),
      (ffdBinsOn v τ rem).getD k ∅ =
        (Nat.iterate (fun r ↦ r \ ffdBundle v τ r) k rem |> ffdBundle v τ) := by
    intro k
    induction k with
    | zero =>
        intro rem
        rw [Function.iterate_zero_apply, ffdBinsOn]
        rcases foldl_ffdInsert_nil v τ (sortedBundle v rem) (fun c _ ↦ hle c) with
          ⟨hnil, hfold⟩ | ⟨a, cs, _, hfold⟩
        · rw [hfold, ffdBundle, hnil]
          rfl
        · rw [hfold]
          rfl
    | succ k ih =>
        intro rem
        rw [Function.iterate_succ_apply, ffdBinsOn]
        rcases foldl_ffdInsert_nil v τ (sortedBundle v rem) (fun c _ ↦ hle c) with
          ⟨hnil, hfold⟩ | ⟨a, cs, _, hfold⟩
        · have hrem_empty : rem = ∅ := by
            ext c
            simp [← mem_sortedBundle v rem c, hnil]
          rw [hfold, hrem_empty]
          have hiter : Nat.iterate (fun r ↦ r \ ffdBundle v τ r) k
              (∅ \ ffdBundle v τ ∅) = ∅ := by
            have h0 : (∅ : Finset (Fin m)) \ ffdBundle v τ ∅ = ∅ := Finset.empty_sdiff _
            rw [h0]
            clear h0 hfold hnil hrem_empty rem hle ih
            induction k with
            | zero => rfl
            | succ j ihj => rw [Function.iterate_succ_apply', ihj, Finset.empty_sdiff]
          rw [hiter, ffdBundle]
          have hs : sortedBundle v (∅ : Finset (Fin m)) = [] := by
            rw [List.eq_nil_iff_length_eq_zero, length_sortedBundle, Finset.card_empty]
          rw [hs]
          rfl
        · rw [hfold, List.getD_cons_succ]
          have hspec := ffdRejected_spec v τ (sortedBundle v rem) ∅
            (nodup_sortedBundle v rem) (by simp)
          have hrem' : sortedBundle v (rem \ ffdBundle v τ rem) =
              ffdRejected v τ (sortedBundle v rem) ∅ := by
            have hpw_r : (ffdRejected v τ (sortedBundle v rem) ∅).Pairwise (choreOrd v) :=
              (pairwise_sortedBundle v rem).sublist hspec.1
            have hnd_r : (ffdRejected v τ (sortedBundle v rem) ∅).Nodup :=
              (nodup_sortedBundle v rem).sublist hspec.1
            have hperm : (ffdRejected v τ (sortedBundle v rem) ∅).Perm
                (sortedBundle v (rem \ ffdBundle v τ rem)) := by
              refine (List.perm_ext_iff_of_nodup hnd_r (nodup_sortedBundle v _)).mpr fun c ↦ ?_
              rw [hspec.2 c, mem_sortedBundle, mem_sortedBundle, Finset.mem_sdiff, ffdBundle]
            exact (hperm.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm v) hpw_r
              (pairwise_sortedBundle v _)).symm
          rw [← hrem']
          exact ih (rem \ ffdBundle v τ rem)
  intro k
  have hiter : ∀ j, Nat.iterate (fun r ↦ r \ ffdBundle v τ r) j Finset.univ = ffdRem v τ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ihj => rw [Function.iterate_succ_apply', ihj, ffdRem]
  simpa [ffdBins, ffdBinAt, hiter k] using hmain k Finset.univ

theorem ffdAlloc_isComplete_iff_ffdBins_length_le {n m : ℕ} {v : Fin m → ℝ}
    (hv : ∀ c, 0 ≤ v c) {τ : ℝ} (hτ : 0 ≤ τ) (hle : ∀ c : Fin m, v c ≤ τ) :
    (ffdAlloc n hv hτ).IsComplete ↔ (ffdBins v τ).length ≤ n := by
  have hdisj : ∀ b ∈ ffdBins v τ, b ≠ ∅ := by
    have haux : ∀ (l : List (Fin m)) (acc : List (Finset (Fin m))),
        (∀ b ∈ acc, b ≠ ∅) → ∀ b ∈ l.foldl (fun bins c ↦ ffdInsert v τ c bins) acc, b ≠ ∅ := by
      intro l
      induction l with
      | nil => intro acc hacc b hb; exact hacc b hb
      | cons a cs ih =>
          intro acc hacc
          refine ih (ffdInsert v τ a acc) fun b hb ↦ ?_
          clear ih cs
          induction acc with
          | nil =>
              simp only [ffdInsert, List.mem_singleton] at hb
              subst hb
              exact Finset.singleton_ne_empty a
          | cons hd tl ihtl =>
              simp only [ffdInsert] at hb
              split_ifs at hb
              · rcases List.mem_cons.mp hb with rfl | hb'
                · exact Finset.insert_ne_empty a hd
                · exact hacc b (List.mem_cons_of_mem hd hb')
              · rcases List.mem_cons.mp hb with rfl | hb'
                · exact hacc b List.mem_cons_self
                · exact ihtl (fun x hx ↦ hacc x (List.mem_cons_of_mem hd hx)) hb'
    exact haux (sortedBundle v Finset.univ) [] (by simp)
  have hcov : ∀ c : Fin m, ∃ k < (ffdBins v τ).length, c ∈ (ffdBins v τ).getD k ∅ := by
    have haux : ∀ (l : List (Fin m)) (acc : List (Finset (Fin m))),
        ∀ c ∈ l, ∃ b ∈ l.foldl (fun bins x ↦ ffdInsert v τ x bins) acc, c ∈ b := by
      intro l
      induction l with
      | nil => simp
      | cons a cs ih =>
          intro acc c hc
          have hpres : ∀ (l' : List (Fin m)) (bs : List (Finset (Fin m))) (x : Fin m),
              (∃ b ∈ bs, x ∈ b) →
              ∃ b ∈ l'.foldl (fun bins y ↦ ffdInsert v τ y bins) bs, x ∈ b := by
            intro l'
            induction l' with
            | nil => intro bs x hx; exact hx
            | cons y ys ihy =>
                intro bs x ⟨b, hb, hxb⟩
                refine ihy (ffdInsert v τ y bs) x ?_
                clear ihy ys
                induction bs with
                | nil => simp at hb
                | cons hd tl ihtl =>
                    simp only [ffdInsert]
                    split_ifs
                    · rcases List.mem_cons.mp hb with rfl | hb'
                      · exact ⟨insert y b, List.mem_cons_self, Finset.mem_insert_of_mem hxb⟩
                      · exact ⟨b, List.mem_cons_of_mem _ hb', hxb⟩
                    · rcases List.mem_cons.mp hb with rfl | hb'
                      · exact ⟨b, List.mem_cons_self, hxb⟩
                      · obtain ⟨b', hb', hxb'⟩ := ihtl hb'
                        exact ⟨b', List.mem_cons_of_mem _ hb', hxb'⟩
          rcases List.mem_cons.mp hc with rfl | hcs
          · refine hpres cs (ffdInsert v τ c acc) c ?_
            clear ih hpres hc cs
            induction acc with
            | nil => exact ⟨{c}, List.mem_cons_self, Finset.mem_singleton_self c⟩
            | cons hd tl ihtl =>
                simp only [ffdInsert]
                split_ifs
                · exact ⟨insert c hd, List.mem_cons_self, Finset.mem_insert_self c hd⟩
                · obtain ⟨b, hb, hab⟩ := ihtl
                  exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩
          · exact ih (ffdInsert v τ a acc) c hcs
    intro c
    obtain ⟨b, hb, hcb⟩ := haux (sortedBundle v Finset.univ) [] c
      ((mem_sortedBundle v Finset.univ c).mpr (Finset.mem_univ c))
    change b ∈ ffdBins v τ at hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    exact ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using hcb⟩
  constructor
  · intro hcomp
    by_contra hgt
    have hlt : n < (ffdBins v τ).length := lt_of_not_ge hgt
    have hne : (ffdBins v τ)[n] ≠ ∅ := hdisj _ (List.getElem_mem hlt)
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcn : c ∈ ffdBinAt v τ n := by
      rw [← ffdBins_getD_eq_ffdBinAt v τ hle n]
      simpa [List.getD_eq_getElem?_getD, hlt] using hc
    obtain ⟨i, hi⟩ := hcomp c
    exact Finset.disjoint_left.mp (ffdBinAt_disjoint hv hτ (ne_of_lt i.isLt)) hi hcn
  · intro hlen c
    obtain ⟨k, hk, hck⟩ := hcov c
    refine ⟨⟨k, hk.trans_le hlen⟩, ?_⟩
    rw [ffdAlloc_bundle, ← ffdBins_getD_eq_ffdBinAt v τ hle k]
    exact hck

/-! ### Heterogeneous First Fit Decreasing (HFFD) (`main.tex:186, 252-276`) -/

/-- One-bin greedy scan of HFFD (`main.tex:186`): scans chores of `l` (in universal descending
order), adding `c` whenever there exists at least one remaining agent `i ∈ remAgents` for whom
`bundleCost (W.weight i) (insert c acc) ≤ τ i`. -/
noncomputable def hffdScanBin {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (remAgents : Finset (Fin n)) :
    List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], acc => acc
  | c :: cs, acc =>
      if ∃ i ∈ remAgents, bundleCost (W.weight i) acc + W.weight i c ≤ τ i then
        hffdScanBin W τ remAgents cs (insert c acc)
      else
        hffdScanBin W τ remAgents cs acc

/-- State of the HFFD algorithm after `k` bins have been constructed (`main.tex:186`). -/
structure HffdState (n m : ℕ) where
  /-- Remaining unallocated chores. -/
  remChores : Finset (Fin m)
  /-- Remaining unassigned agents. -/
  remAgents : Finset (Fin n)
  /-- Bundles constructed so far, indexed by step `0, …, k - 1` (empty for later indices). -/
  bundles : Fin n → Finset (Fin m)
  /-- Agent assigned to each completed step `0, …, k - 1` (default `0` before completion). -/
  agentAt : Fin n → Fin n

/-- Select a remaining agent accepting `B` (defaulting to the smallest remaining agent if `B` is
empty or no agent accepts; when `B` is formed by `hffdScanBin`, the agent accepting the last chore
always accepts `B`). -/
noncomputable def hffdPickAgent {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (remAgents : Finset (Fin n)) (hrem : remAgents.Nonempty) (B : Finset (Fin m)) : Fin n := by
  classical
  let ok := remAgents.filter fun i ↦ bundleCost (W.weight i) B ≤ τ i
  exact if hok : ok.Nonempty then ok.min' hok else remAgents.min' hrem

/-- One iteration `k` of the HFFD algorithm (`main.tex:186`). -/
noncomputable def hffdStep {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (st : HffdState n m) (k : Fin n) : HffdState n m := by
  classical
  exact if hrem : st.remAgents.Nonempty then
    let B := hffdScanBin W τ st.remAgents (st.remChores.sort (· ≤ ·)) ∅
    let a := hffdPickAgent W τ st.remAgents hrem B
    { remChores := st.remChores \ B
      remAgents := st.remAgents.erase a
      bundles := Function.update st.bundles k B
      agentAt := Function.update st.agentAt k a }
  else
    st

/-- Execute the first `k` iterations of HFFD (`0 ≤ k ≤ n`). -/
noncomputable def hffdLoop {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) : ∀ k ≤ n, HffdState n m
  | 0, _ =>
      { remChores := Finset.univ
        remAgents := Finset.univ
        bundles := fun _ ↦ ∅
        agentAt := fun _ ↦ ⟨0, hn⟩ }
  | k + 1, hk => hffdStep W τ (hffdLoop W τ hn k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

private theorem hffdScanBin_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hIDO : IsIDO W) (remAgents : Finset (Fin n)) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      l.Nodup →
      l.Pairwise (· ≤ ·) →
      (∀ c ∈ acc, ∀ d ∈ l, c ≤ d) →
      (∀ c ∈ acc, c ∉ l) →
      (acc = ∅ ∨ ∃ i ∈ remAgents, bundleCost (W.weight i) acc ≤ τ i) →
      (hffdScanBin W τ remAgents l acc ⊆ acc ∪ l.toFinset) ∧
      (acc ⊆ hffdScanBin W τ remAgents l acc) ∧
      (hffdScanBin W τ remAgents l acc = ∅ ∨
        ∃ i ∈ remAgents, bundleCost (W.weight i) (hffdScanBin W τ remAgents l acc) ≤ τ i) ∧
      (∀ c ∈ l, c ∉ hffdScanBin W τ remAgents l acc →
        ∀ i ∈ remAgents,
          τ i < bundleCost (W.weight i)
            ((hffdScanBin W τ remAgents l acc).filter fun d ↦ W.weight i c ≤ W.weight i d) +
            W.weight i c) := by
  intro l
  induction l with
  | nil =>
      intro acc _ _ _ _ hacc
      exact ⟨by simp [hffdScanBin], by simp [hffdScanBin], hacc, by simp⟩
  | cons a cs ih =>
      intro acc hnd hpw hord hdisj hacc
      obtain ⟨ha_not, hcs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ha_pw, hcs_pw⟩ := List.pairwise_cons.mp hpw
      have ha_not_acc : a ∉ acc := fun h ↦ hdisj a h List.mem_cons_self
      rw [hffdScanBin]
      split_ifs with hfit
      · obtain ⟨i₀, hi₀, hcost₀⟩ := hfit
        have hord' : ∀ c ∈ insert a acc, ∀ d ∈ cs, c ≤ d := by
          intro c hc d hd
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ha_pw d hd
          · exact hord c hc d (List.mem_cons_of_mem a hd)
        have hdisj' : ∀ c ∈ insert a acc, c ∉ cs := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ha_not
          · exact fun h ↦ hdisj c hc (List.mem_cons_of_mem a h)
        have hacc' : insert a acc = ∅ ∨
            ∃ i ∈ remAgents, bundleCost (W.weight i) (insert a acc) ≤ τ i :=
          Or.inr ⟨i₀, hi₀, by rw [bundleCost_insert _ ha_not_acc]; linarith⟩
        obtain ⟨hsub, hsub_acc, hok, hrej⟩ := ih (insert a acc) hcs_nd hcs_pw hord' hdisj' hacc'
        refine ⟨?_, (Finset.subset_insert a acc).trans hsub_acc, hok, ?_⟩
        · intro x hx
          have hx' := hsub hx
          simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx' ⊢
          tauto
        · intro c hc hcnot i hi
          rcases List.mem_cons.mp hc with rfl | hcs
          · exact (hcnot (hsub_acc (Finset.mem_insert_self c acc))).elim
          · exact hrej c hcs hcnot i hi
      · have hord' : ∀ c ∈ acc, ∀ d ∈ cs, c ≤ d :=
          fun c hc d hd ↦ hord c hc d (List.mem_cons_of_mem a hd)
        have hdisj' : ∀ c ∈ acc, c ∉ cs :=
          fun c hc h ↦ hdisj c hc (List.mem_cons_of_mem a h)
        obtain ⟨hsub, hsub_acc, hok, hrej⟩ := ih acc hcs_nd hcs_pw hord' hdisj' hacc
        refine ⟨?_, hsub_acc, hok, ?_⟩
        · intro x hx
          have hx' := hsub hx
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx' ⊢
          tauto
        · intro c hc hcnot i hi
          rcases List.mem_cons.mp hc with rfl | hcs
          · push Not at hfit
            have hlt_a : τ i < bundleCost (W.weight i) acc + W.weight i c := hfit i hi
            have hsub_filt : acc ⊆
                (hffdScanBin W τ remAgents cs acc).filter fun d ↦
                  W.weight i c ≤ W.weight i d := by
              intro d hd
              exact Finset.mem_filter.mpr
                ⟨hsub_acc hd, hIDO.antitone i (hord d hd c List.mem_cons_self)⟩
            have hle_filt := bundleCost_mono (W.weight_nonneg i) hsub_filt
            linarith
          · exact hrej c hcs hcnot i hi

private theorem hffdLoop_inv {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) :
    ∀ k (hk : k ≤ n),
      let st := hffdLoop W τ hn k hk
      st.remAgents.card = n - k ∧
      (∀ j : Fin n, k ≤ j.val → st.bundles j = ∅) ∧
      (Pairwise fun i j : Fin n ↦ Disjoint (st.bundles i) (st.bundles j)) ∧
      st.remChores = Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < k).biUnion
        st.bundles ∧
      (∀ j : Fin n, j.val < k → st.agentAt j ∉ st.remAgents) ∧
      (∀ i j : Fin n, i.val < k → j.val < k → st.agentAt i = st.agentAt j → i = j) ∧
      (∀ j : Fin n, j.val < k →
        bundleCost (W.weight (st.agentAt j)) (st.bundles j) ≤ τ (st.agentAt j)) ∧
      (∀ j : Fin n, j.val < k → ∀ i : Fin n,
        (i ∈ st.remAgents ∨ ∃ r : Fin n, j.val ≤ r.val ∧ r.val < k ∧ st.agentAt r = i) →
        ∀ c, (∀ r : Fin n, r < j → c ∉ st.bundles r) → c ∉ st.bundles j →
        τ i < bundleCost (W.weight i)
            ((st.bundles j).filter fun d ↦ W.weight i c ≤ W.weight i d) + W.weight i c) := by
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨by simp [hffdLoop], fun _ _ ↦ rfl, fun _ _ _ ↦ Finset.disjoint_empty_left _,
        by simp [hffdLoop], by simp, by simp, by simp, by simp⟩
  | succ k ih =>
      intro hk
      classical
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨hcard, hempty, hdisj, hremC, hnotA, hinj, hcost, hrej_all⟩ := ih hk'
      set st := hffdLoop W τ hn k hk'
      have hneA : st.remAgents.Nonempty := Finset.card_pos.mp (by omega)
      set B := hffdScanBin W τ st.remAgents (st.remChores.sort (· ≤ ·)) ∅
      set a := hffdPickAgent W τ st.remAgents hneA B
      have hspec := hffdScanBin_spec W τ hIDO st.remAgents (st.remChores.sort (· ≤ ·)) ∅
        (st.remChores.sort_nodup (· ≤ ·)) (st.remChores.pairwise_sort (· ≤ ·))
        (by simp) (by simp) (Or.inl rfl)
      have hB_sub : B ⊆ st.remChores := by
        intro c hc
        have := hspec.1 hc
        simpa using this
      have ha_mem : a ∈ st.remAgents := by
        simp only [a, hffdPickAgent]
        split_ifs with hok
        · exact (Finset.mem_filter.mp (Finset.min'_mem _ hok)).1
        · exact Finset.min'_mem _ hneA
      have ha_cost : bundleCost (W.weight a) B ≤ τ a := by
        simp only [a, hffdPickAgent]
        split_ifs with hok
        · exact (Finset.mem_filter.mp (Finset.min'_mem _ hok)).2
        · rcases hspec.2.2.1 with hB0 | ⟨i₀, hi₀, hc₀⟩
          · change B = ∅ at hB0
            rw [hB0, bundleCost_empty]
            exact hτ _
          · exact (hok ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hc₀⟩⟩).elim
      have hstep : hffdLoop W τ hn (k + 1) hk =
          { remChores := st.remChores \ B
            remAgents := st.remAgents.erase a
            bundles := Function.update st.bundles ⟨k, hk⟩ B
            agentAt := Function.update st.agentAt ⟨k, hk⟩ a } := by
        simp [hffdLoop, hffdStep, hneA, st, B, a]
      rw [hstep]
      dsimp only
      have hk_val : (⟨k, hk⟩ : Fin n).val = k := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem ha_mem, hcard]; omega
      · intro j hj
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; omega
        rw [Function.update_of_ne hne]
        exact hempty j (by omega)
      · intro x y hxy
        by_cases hx : x = ⟨k, hk⟩
        · subst hx
          rw [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
          refine Finset.disjoint_left.mpr fun c hcB hcy ↦ ?_
          have hcrem : c ∈ st.remChores := hB_sub hcB
          rw [hremC] at hcrem
          by_cases hyk : y.val < k
          · exact (Finset.mem_sdiff.mp hcrem).2
              (Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyk⟩, hcy⟩)
          · rw [hempty y (le_of_not_gt hyk)] at hcy
            exact Finset.notMem_empty c hcy
        · by_cases hy : y = ⟨k, hk⟩
          · subst hy
            rw [Function.update_self, Function.update_of_ne hx]
            refine Finset.disjoint_right.mpr fun c hcB hcx ↦ ?_
            have hcrem : c ∈ st.remChores := hB_sub hcB
            rw [hremC] at hcrem
            by_cases hxk : x.val < k
            · exact (Finset.mem_sdiff.mp hcrem).2
                (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxk⟩, hcx⟩)
            · rw [hempty x (le_of_not_gt hxk)] at hcx
              exact Finset.notMem_empty c hcx
          · rw [Function.update_of_ne hx, Function.update_of_ne hy]
            exact hdisj hxy
      · ext c
        rw [hremC]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_filter, not_exists, not_and]
        constructor
        · rintro ⟨hprev, hcnotB⟩ j hj
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk
            simpa using hcnotB
          · have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
            rw [Function.update_of_ne hjk]
            exact hprev j (by omega)
        · intro hall
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; omega
            have := hall j (by omega)
            rwa [Function.update_of_ne hne] at this
          · have := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
            simpa using this
      · intro j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          simp
        · have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          rw [Function.update_of_ne hjk]
          exact fun h ↦ hnotA j (by omega) (Finset.mem_of_mem_erase h)
      · intro i j hi hj hEq
        by_cases hik : i = ⟨k, hk⟩ <;> by_cases hjk : j = ⟨k, hk⟩
        · exact hik.trans hjk.symm
        · subst hik
          have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          rw [Function.update_self, Function.update_of_ne hjk] at hEq
          exact (hnotA j (by omega) (hEq ▸ ha_mem)).elim
        · subst hjk
          have hine : i.val ≠ k := fun h ↦ hik (Fin.ext h)
          rw [Function.update_self, Function.update_of_ne hik] at hEq
          exact (hnotA i (by omega) (hEq.symm ▸ ha_mem)).elim
        · have hine : i.val ≠ k := fun h ↦ hik (Fin.ext h)
          have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hEq
          exact hinj i j (by omega) (by omega) hEq
      · intro j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          simpa using ha_cost
        · have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
          exact hcost j (by omega)
      · intro j hj i hi c hprev hcnot
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          rw [Function.update_self] at hcnot ⊢
          have hi_in : i ∈ st.remAgents := by
            rcases hi with hrem_i | ⟨r, hr1, hr2, hEq⟩
            · exact Finset.mem_of_mem_erase hrem_i
            · have hrk : r = ⟨k, hk⟩ := Fin.ext (by omega)
              subst hrk
              rw [Function.update_self] at hEq
              exact hEq ▸ ha_mem
          have hc_rem : c ∈ st.remChores := by
            rw [hremC]
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩
            intro hmem
            obtain ⟨r, hr, hcr⟩ := Finset.mem_biUnion.mp hmem
            have hrlt : r < ⟨k, hk⟩ := (Finset.mem_filter.mp hr).2
            have hne : r ≠ ⟨k, hk⟩ := ne_of_lt hrlt
            have := hprev r hrlt
            rw [Function.update_of_ne hne] at this
            exact this hcr
          exact hspec.2.2.2 c (by simp [hc_rem]) hcnot i hi_in
        · have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          rw [Function.update_of_ne hjk] at hcnot ⊢
          have hi_prev : i ∈ st.remAgents ∨
              ∃ r : Fin n, j.val ≤ r.val ∧ r.val < k ∧ st.agentAt r = i := by
            rcases hi with hrem_i | ⟨r, hr1, hr2, hEq⟩
            · exact Or.inl (Finset.mem_of_mem_erase hrem_i)
            · by_cases hrk : r = ⟨k, hk⟩
              · subst hrk
                rw [Function.update_self] at hEq
                exact Or.inl (hEq ▸ ha_mem)
              · have hrne : r.val ≠ k := fun h ↦ hrk (Fin.ext h)
                rw [Function.update_of_ne hrk] at hEq
                exact Or.inr ⟨r, hr1, by omega, hEq⟩
          refine hrej_all j (by omega) i hi_prev c ?_ hcnot
          intro r hr
          have hne : r ≠ ⟨k, hk⟩ := fun h ↦ by
            have hlt : r.val < j.val := hr
            subst h
            omega
          have := hprev r hr
          rwa [Function.update_of_ne hne] at this

/-- Bundle collection (indexed by step `0, …, n - 1`) produced by HFFD (`main.tex:186`). -/
noncomputable def hffdBundleAlloc {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) : BundleAllocation n m where
  bundle := (hffdLoop W τ hn n le_rfl).bundles
  pairwiseDisjoint := (hffdLoop_inv W τ hn hIDO hτ n le_rfl).2.2.1

/-- The agent assigned to step `k` of HFFD (`0 ≤ k < n`). -/
noncomputable def hffdAgentAt {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (k : Fin n) : Fin n :=
  (hffdLoop W τ hn n le_rfl).agentAt k

/-- The last agent `ω` assigned a bundle by HFFD (`main.tex:251`). -/
noncomputable def hffdLastAgent {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) : Fin n :=
  hffdAgentAt W τ hn ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

theorem hffdAgentAt_bijective {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) :
    Function.Bijective (hffdAgentAt W τ hn) := by
  refine Finite.injective_iff_bijective.mp fun i j hEq ↦ ?_
  exact (hffdLoop_inv W τ hn hIDO hτ n le_rfl).2.2.2.2.2.1 i j i.isLt j.isLt hEq

theorem hffd_agent_cost_le {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) (k : Fin n) :
    bundleCost (W.weight (hffdAgentAt W τ hn k))
      ((hffdBundleAlloc W τ hn hIDO hτ).bundle k) ≤ τ (hffdAgentAt W τ hn k) :=
  (hffdLoop_inv W τ hn hIDO hτ n le_rfl).2.2.2.2.2.2.1 k k.isLt

/-- Agent-indexed allocation produced by HFFD, assigning each agent `i : Fin n` their own bundle.
-/
noncomputable def hffdAgentAlloc {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) : BundleAllocation n m :=
  (hffdBundleAlloc W τ hn hIDO hτ).relabel
    (Equiv.ofBijective (hffdAgentAt W τ hn) (hffdAgentAt_bijective W τ hn hIDO hτ)).symm

theorem hffdAgentAlloc_cost_le {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) (i : Fin n) :
    bundleCost (W.weight i) ((hffdAgentAlloc W τ hn hIDO hτ).bundle i) ≤ τ i := by
  set e := Equiv.ofBijective (hffdAgentAt W τ hn) (hffdAgentAt_bijective W τ hn hIDO hτ)
  have h := hffd_agent_cost_le W τ hn hIDO hτ (e.symm i)
  have heq : hffdAgentAt W τ hn (e.symm i) = i := e.apply_symm_apply i
  simpa [hffdAgentAlloc, e, heq] using h

theorem hffdAgentAlloc_isComplete_iff {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i) :
    (hffdAgentAlloc W τ hn hIDO hτ).IsComplete ↔ (hffdBundleAlloc W τ hn hIDO hτ).IsComplete :=
  BundleAllocation.isComplete_relabel _

/-- **Proposition `prop-HFFD-first-fit`** ([Huang and Segal-Halevi 2023], `main.tex:252-259`):
For any IDO instance `W` and any threshold vector `τ`, if HFFD produces bundle collection `A`,
then for any `τ₀ ≤ τ ω` (where `ω` is the last agent in HFFD), the tuple `(M, A, v_ω, τ₀)` is
First Fit Valid. -/
theorem hffd_firstFitValid {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hn : 0 < n) (hpos : IsPositiveProfile W) (hIDO : IsIDO W) (hτ : ∀ i, 0 ≤ τ i)
    {τ₀ : ℝ} (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τ (hffdLastAgent W τ hn)) :
    IsFirstFitValid (hffdBundleAlloc W τ hn hIDO hτ)
      (W.weight (hffdLastAgent W τ hn)) τ₀ := by
  set ω := hffdLastAgent W τ hn
  rw [isFirstFitValid_iff (hpos.agent ω) hτ₀_nonneg]
  intro k B' hB' hcost
  rw [← not_lexLt_iff_lexLe]
  intro hlt
  obtain ⟨q, heq, hq⟩ := lexLt_iff.mp hlt
  obtain ⟨c, hc_sdiff, _, hfilt_le, hpref_le⟩ :=
    exists_mem_sdiff_eq_nthCost_of_lexLt (hpos.agent ω) heq hq
  obtain ⟨hcB', hcnot⟩ := Finset.mem_sdiff.mp hc_sdiff
  have hprev : ∀ r : Fin n, r < k → c ∉ (hffdBundleAlloc W τ hn hIDO hτ).bundle r :=
    mem_remainingBefore.mp (hB' hcB')
  have hlast_idx : k.val ≤ (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).val := by
    change k.val ≤ n - 1
    omega
  have hrej := (hffdLoop_inv W τ hn hIDO hτ n le_rfl).2.2.2.2.2.2.2 k k.isLt ω
    (Or.inr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, hlast_idx, Nat.sub_lt hn Nat.one_pos, rfl⟩)
    c hprev hcnot
  change τ ω < bundleCost (W.weight ω)
      (((hffdBundleAlloc W τ hn hIDO hτ).bundle k).filter fun d ↦
        W.weight ω c ≤ W.weight ω d) + W.weight ω c at hrej
  linarith

end Papers.arxiv_2411_04391
