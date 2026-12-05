module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2406_18932.BraidPartitionOrder
public import Papers.arxiv_2406_18932.BraidPermutations
public import Papers.arxiv_2406_18932.RLabeling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# Björner's Max-of-Min Positive $R$-Labeling and Maximal Chain Counts on $\Pi_n$

This module formalizes Björner's max-of-min edge labeling `braidMaxOfMinLabel` on the set-partition
lattice `BraidPartitionLattice n` ($\Pi_n$), proves that it is a positive $R$-labeling taking
bijective edge-label values in $\{2, \dots, n+1\}$ along every maximal chain, defines the
extracted permutation `MaxChain.braidPerm` and its descent-set bridge to `invSeq`, and proves
Proposition 3.5 (`prop:countingmaxchains`) counting maximal chains with prescribed edge-label
permutation.

## Main declarations

- `Papers.«arxiv-2406.18932».braidMaxOfMinLabel`,
  `Papers.«arxiv-2406.18932».braidMaxOfMinLabel_mem_sdiff`,
  `Papers.«arxiv-2406.18932».braidMaxOfMinLabel_eq_max`,
  `Papers.«arxiv-2406.18932».blockMinSet_covBy_eq_erase`,
  `Papers.«arxiv-2406.18932».one_mem_blockMinSet`,
  `Papers.«arxiv-2406.18932».braidMaxOfMinLabel_mem_Icc`,
  `Papers.«arxiv-2406.18932».braidMaxOfMinLabel_pos`: Björner's max-of-min edge labeling on
  `BraidPartitionLattice n` and its block-minimum disappearance characterization.
- `Papers.«arxiv-2406.18932».IntervalMaxChain.edgeLabel_braidMaxOfMinLabel_injective`,
  `Papers.«arxiv-2406.18932».IntervalMaxChain.image_edgeLabel_braidMaxOfMinLabel`,
  `Papers.«arxiv-2406.18932».MaxChain.braidPerm`,
  `Papers.«arxiv-2406.18932».MaxChain.braidPerm_apply`,
  `Papers.«arxiv-2406.18932».MaxChain.mem_desSet_braidMaxOfMinLabel_iff`,
  `Papers.«arxiv-2406.18932».MaxChain.succ_mem_desSet_braidMaxOfMinLabel_iff`,
  `Papers.«arxiv-2406.18932».MaxChain.succ_mem_desSet_braidMaxOfMinLabel_iff_invSeq`,
  `Papers.«arxiv-2406.18932».MaxChain.one_notMem_desSet_braidMaxOfMinLabel_iff`: injectivity
  and image of edge labels on intervals, extracted permutation `MaxChain.braidPerm`, and descent
  transfer to `invSeq`.
- `Papers.«arxiv-2406.18932».braidMaxOfMinLabel_isPosRLabeling`,
  `Papers.«arxiv-2406.18932».braidMaxOfMinLabel_isRLabeling`: Björner's positive $R$-labeling
  theorem for `BraidPartitionLattice n`.
- `Papers.«arxiv-2406.18932».card_maxChain_braidPerm_eq`,
  `Papers.«arxiv-2406.18932».ncard_maxChain_braidPerm_eq`: Proposition 3.5 counting maximal chains
  in $\Pi_n$ with given max-of-min permutation $\sigma$ via the product of entries of
  $\mathrm{Inv}(\sigma)$.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:typeA}`):

- Lines 615--616 (max-of-min $R$-labeling $\lambda$ on $\Pi_n$ and permutation along maximal
  chains): `braidMaxOfMinLabel`, `braidMaxOfMinLabel_eq_max`,
  `IntervalMaxChain.edgeLabel_braidMaxOfMinLabel_injective`, `MaxChain.braidPerm`,
  `braidMaxOfMinLabel_isPosRLabeling`.
- Proposition 3.5 (`\label{prop:countingmaxchains}`, lines 652--680): `card_maxChain_braidPerm_eq`,
  `ncard_maxChain_braidPerm_eq`.

-/

public section

open Finset

namespace Papers.arxiv_2406_18932

/-! ### 1. Björner's Max-of-Min Edge Labeling on `BraidPartitionLattice n` -/

section MaxOfMinLabel

/-- **Björner's max-of-min edge labeling** on the set-partition lattice `BraidPartitionLattice n`:
assigns to each covering relation `P ⋖ Q` the unique block minimum of `P` that disappears when
two blocks of `P` are merged into `Q` ($\max\{\min B, \min B'\}$). -/
def braidMaxOfMinLabel (n : ℕ) : EdgeLabeling (BraidPartitionLattice n) :=
  fun P Q h ↦
    (P.blockMinSet \ Q.blockMinSet).min'
      (card_pos.mp
        (Nat.lt_of_lt_of_eq Nat.zero_lt_one
          (Finpartition.exists_unique_blockMinSet_sdiff_of_covBy h).2.1.symm))

/-- Definitional formula for `braidMaxOfMinLabel`. -/
theorem braidMaxOfMinLabel_def {n : ℕ} {P Q : BraidPartitionLattice n} (h : P ⋖ Q) :
    braidMaxOfMinLabel n h =
      (P.blockMinSet \ Q.blockMinSet).min'
        (card_pos.mp
          (Nat.lt_of_lt_of_eq Nat.zero_lt_one
            (Finpartition.exists_unique_blockMinSet_sdiff_of_covBy h).2.1.symm)) := by
  rw [braidMaxOfMinLabel]

/-- The edge label `braidMaxOfMinLabel n h` belongs to `P.blockMinSet \ Q.blockMinSet`. -/
theorem braidMaxOfMinLabel_mem_sdiff {n : ℕ} {P Q : BraidPartitionLattice n} (h : P ⋖ Q) :
    braidMaxOfMinLabel n h ∈ P.blockMinSet \ Q.blockMinSet := by
  rw [braidMaxOfMinLabel_def]
  exact min'_mem _ _

/-- For any cover `P ⋖ Q` in `BraidPartitionLattice n`, `P.blockMinSet \ Q.blockMinSet` is the
singleton `{braidMaxOfMinLabel n h}`. -/
theorem blockMinSet_sdiff_covBy_eq_singleton {n : ℕ} {P Q : BraidPartitionLattice n}
    (h : P ⋖ Q) :
    P.blockMinSet \ Q.blockMinSet = {braidMaxOfMinLabel n h} := by
  obtain ⟨_, hcard, _⟩ := Finpartition.exists_unique_blockMinSet_sdiff_of_covBy h
  obtain ⟨m, hm⟩ := card_eq_one.mp hcard
  have hmem := braidMaxOfMinLabel_mem_sdiff h
  rw [hm, mem_singleton] at hmem
  rw [hm, hmem]

/-- When a cover `P ⋖ Q` is realized by merging distinct blocks `I, J ∈ P.parts`, the label
`braidMaxOfMinLabel n h` equals `max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩)`. -/
theorem braidMaxOfMinLabel_eq_max {n : ℕ} {P Q : BraidPartitionLattice n} (h : P ⋖ Q)
    {I J : Finset ℕ} (hI : I ∈ P.parts) (hJ : J ∈ P.parts) (hIJ : I ≠ J)
    (hQ : Q = P.mergeParts hI hJ) :
    braidMaxOfMinLabel n h = max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) :=
  Finpartition.mem_blockMinSet_sdiff_eq_max hI hJ hIJ hQ (braidMaxOfMinLabel_mem_sdiff h)

/-- Across a cover `P ⋖ Q` in `BraidPartitionLattice n`, `Q.blockMinSet` is obtained from
`P.blockMinSet` by erasing `braidMaxOfMinLabel n h`. -/
theorem blockMinSet_covBy_eq_erase {n : ℕ} {P Q : BraidPartitionLattice n} (h : P ⋖ Q) :
    Q.blockMinSet = P.blockMinSet.erase (braidMaxOfMinLabel n h) := by
  obtain ⟨I, J, hI, hJ, hIJ, rfl⟩ := Finpartition.covBy_iff_exists_mergeParts.mp h
  rw [braidMaxOfMinLabel_eq_max h hI hJ hIJ rfl, Finpartition.blockMinSet_mergeParts P hI hJ hIJ,
    sdiff_singleton_eq_erase]

/-- For every partition `P : BraidPartitionLattice n`, the global minimum `1` belongs to
`P.blockMinSet`. -/
theorem one_mem_blockMinSet {n : ℕ} (P : BraidPartitionLattice n) : 1 ∈ P.blockMinSet := by
  have h1 : 1 ∈ Icc 1 (n + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hpart : P.part 1 ∈ P.parts := P.part_mem.mpr h1
  refine _root_.Finpartition.mem_blockMinSet_iff.mpr ⟨⟨P.part 1, hpart⟩, ?_⟩
  exact le_antisymm
    (_root_.Finpartition.blockMin_le P ⟨P.part 1, hpart⟩ (P.mem_part h1))
    (mem_Icc.mp (P.le hpart (_root_.Finpartition.blockMin_mem P ⟨P.part 1, hpart⟩))).1

/-- Every edge label `braidMaxOfMinLabel n h` lies in `Finset.Icc 2 (n + 1)`. -/
theorem braidMaxOfMinLabel_mem_Icc {n : ℕ} {P Q : BraidPartitionLattice n} (h : P ⋖ Q) :
    braidMaxOfMinLabel n h ∈ Icc 2 (n + 1) := by
  obtain ⟨hmP, hmQ⟩ := mem_sdiff.mp (braidMaxOfMinLabel_mem_sdiff h)
  have hIcc := mem_Icc.mp (P.blockMinSet_subset hmP)
  have hne1 : braidMaxOfMinLabel n h ≠ 1 := fun heq ↦ by
    have hmem : braidMaxOfMinLabel n h ∈ Q.blockMinSet := by
      rw [heq]
      exact one_mem_blockMinSet Q
    exact hmQ hmem
  exact mem_Icc.mpr ⟨by omega, hIcc.2⟩

/-- Every edge label `braidMaxOfMinLabel n h` is strictly positive. -/
theorem braidMaxOfMinLabel_pos {n : ℕ} {P Q : BraidPartitionLattice n} (h : P ⋖ Q) :
    0 < braidMaxOfMinLabel n h := by
  have hIcc := mem_Icc.mp (braidMaxOfMinLabel_mem_Icc h)
  omega

end MaxOfMinLabel

/-! ### 2. Interval Chain Invariants and `MaxChain.braidPerm` -/

section ChainPerm

private lemma edgeLabel_eq_of_eq {P : Type*} [PartialOrder P] (lam : EdgeLabeling P)
    {u₁ u₂ v₁ v₂ : P} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : u₁ ⋖ v₁) (h₂ : u₂ ⋖ v₂) :
    lam h₁ = lam h₂ := by
  subst hu hv; rfl

private lemma intervalMaxChain_blockMinSet_prefix {n : ℕ} {P Q : BraidPartitionLattice n}
    (c : IntervalMaxChain (BraidPartitionLattice n) P Q) :
    ∀ (k : ℕ) (hk : k ≤ grade ℕ Q - grade ℕ P),
      (c.1 ⟨k, Nat.lt_succ_of_le hk⟩).blockMinSet =
        P.blockMinSet \
          (univ.filter fun j : Fin (grade ℕ Q - grade ℕ P) ↦ j.1 < k).image
            (c.edgeLabel (braidMaxOfMinLabel n)) ∧
      Set.InjOn (c.edgeLabel (braidMaxOfMinLabel n))
        {j : Fin (grade ℕ Q - grade ℕ P) | j.1 < k} := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, ?_⟩
    · have hc0 : c.1 ⟨0, Nat.lt_succ_of_le hk⟩ = P := c.apply_zero
      rw [hc0]
      have hemp : (univ.filter fun j : Fin (grade ℕ Q - grade ℕ P) ↦ j.1 < 0) = ∅ := by
        ext j; simp
      rw [hemp, image_empty, sdiff_empty]
    · intro a ha
      exact absurd ha (Nat.not_lt_zero _)
  | succ m ih =>
    intro hk
    obtain ⟨ih_set, ih_inj⟩ := ih (Nat.le_of_succ_le hk)
    let i : Fin (grade ℕ Q - grade ℕ P) := ⟨m, hk⟩
    let S : Finset ℕ :=
      (univ.filter fun j : Fin (grade ℕ Q - grade ℕ P) ↦ j.1 < m).image
        (c.edgeLabel (braidMaxOfMinLabel n))
    have hcov := c.covBy i
    have hmem_sdiff := braidMaxOfMinLabel_mem_sdiff hcov
    have hlabel_eq : braidMaxOfMinLabel n hcov = c.edgeLabel (braidMaxOfMinLabel n) i := by
      rw [IntervalMaxChain.edgeLabel_def]
    have hcast : c.1 i.castSucc = c.1 ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
    have hsucc : c.1 i.succ = c.1 ⟨m + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rw [hlabel_eq, hcast, ih_set] at hmem_sdiff
    obtain ⟨hc_in, _⟩ := mem_sdiff.mp hmem_sdiff
    obtain ⟨_, hnotS⟩ := mem_sdiff.mp hc_in
    have himg_succ :
        (univ.filter fun j : Fin (grade ℕ Q - grade ℕ P) ↦ j.1 < m + 1).image
          (c.edgeLabel (braidMaxOfMinLabel n)) =
        insert (c.edgeLabel (braidMaxOfMinLabel n) i) S := by
      ext x
      simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl (congrArg _ (Fin.ext heq))
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨i, Nat.lt_succ_self m, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hsucc, blockMinSet_covBy_eq_erase hcov, hlabel_eq, hcast, ih_set,
        ← sdiff_singleton_eq_erase, sdiff_sdiff_left, union_comm, ← insert_eq, himg_succ]
    · intro a ha b hb hab
      change a.1 < m + 1 at ha
      change b.1 < m + 1 at hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha' <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact ih_inj ha' hb' hab
      · exfalso
        have hb_eq : b = i := Fin.ext hb'
        subst hb_eq
        exact hnotS (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha'⟩, hab⟩)
      · exfalso
        have ha_eq : a = i := Fin.ext ha'
        subst ha_eq
        exact hnotS (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb'⟩, hab.symm⟩)
      · exact Fin.ext (ha'.trans hb'.symm)

/-- Along any interval maximal chain in `BraidPartitionLattice n`, the edge labels
`c.edgeLabel (braidMaxOfMinLabel n)` are pairwise distinct (injective). -/
theorem IntervalMaxChain.edgeLabel_braidMaxOfMinLabel_injective {n : ℕ}
    {P Q : BraidPartitionLattice n} (c : IntervalMaxChain (BraidPartitionLattice n) P Q) :
    Function.Injective (c.edgeLabel (braidMaxOfMinLabel n)) := by
  intro a b hab
  exact (intervalMaxChain_blockMinSet_prefix c (grade ℕ Q - grade ℕ P) le_rfl).2 a.2 b.2 hab

/-- The image of `Finset.univ` under `c.edgeLabel (braidMaxOfMinLabel n)` along an interval maximal
chain from `P` to `Q` equals `P.blockMinSet \ Q.blockMinSet`. -/
theorem IntervalMaxChain.image_edgeLabel_braidMaxOfMinLabel {n : ℕ}
    {P Q : BraidPartitionLattice n} (c : IntervalMaxChain (BraidPartitionLattice n) P Q) :
    univ.image (c.edgeLabel (braidMaxOfMinLabel n)) = P.blockMinSet \ Q.blockMinSet := by
  have hpref := (intervalMaxChain_blockMinSet_prefix c (grade ℕ Q - grade ℕ P) le_rfl).1
  have hlast : c.1 ⟨grade ℕ Q - grade ℕ P, Nat.lt_succ_self _⟩ = Q := c.apply_last
  have hfilt : (univ.filter fun j : Fin (grade ℕ Q - grade ℕ P) ↦
      j.1 < grade ℕ Q - grade ℕ P) = univ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact j.2
  rw [hlast, hfilt] at hpref
  have himg_sub : univ.image (c.edgeLabel (braidMaxOfMinLabel n)) ⊆ P.blockMinSet := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have hi := (intervalMaxChain_blockMinSet_prefix c i.1 (Nat.le_of_lt i.2)).1
    have hmem := (mem_sdiff.mp (braidMaxOfMinLabel_mem_sdiff (c.covBy i))).1
    have hlab : c.edgeLabel (braidMaxOfMinLabel n) i = braidMaxOfMinLabel n (c.covBy i) := by
      rw [IntervalMaxChain.edgeLabel_def]
    rw [← hlab] at hmem
    change c.edgeLabel (braidMaxOfMinLabel n) i ∈
      (c.1 ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt i.2)⟩).blockMinSet at hmem
    rw [hi] at hmem
    exact (mem_sdiff.mp hmem).1
  rw [hpref, Finset.sdiff_sdiff_eq_self himg_sub]

/-- For every edge index `i` along `c : IntervalMaxChain (BraidPartitionLattice n) P Q`, the
suffix edge labels `{c.edgeLabel (braidMaxOfMinLabel n) j | i ≤ j}` equal
`(c.1 i.castSucc).blockMinSet \ Q.blockMinSet`. -/
theorem IntervalMaxChain.image_Ici_edgeLabel_braidMaxOfMinLabel {n : ℕ}
    {P Q : BraidPartitionLattice n} (c : IntervalMaxChain (BraidPartitionLattice n) P Q)
    (i : Fin (grade ℕ Q - grade ℕ P)) :
    (Ici i).image (c.edgeLabel (braidMaxOfMinLabel n)) =
      (c.1 i.castSucc).blockMinSet \ Q.blockMinSet := by
  have hi_pref := (intervalMaxChain_blockMinSet_prefix c i.1 (Nat.le_of_lt i.2)).1
  have hcast : c.1 i.castSucc = c.1 ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt i.2)⟩ := rfl
  rw [← hcast] at hi_pref
  have hfull := c.image_edgeLabel_braidMaxOfMinLabel
  ext x
  simp only [mem_image, mem_Ici, mem_sdiff]
  constructor
  · rintro ⟨j, hij, rfl⟩
    have hx_full : c.edgeLabel (braidMaxOfMinLabel n) j ∈ P.blockMinSet \ Q.blockMinSet := by
      rw [← hfull]; exact mem_image_of_mem _ (mem_univ j)
    obtain ⟨hxP, hxQ⟩ := mem_sdiff.mp hx_full
    refine ⟨?_, hxQ⟩
    rw [hi_pref, mem_sdiff]
    refine ⟨hxP, ?_⟩
    rw [mem_image]
    rintro ⟨k, hk, hkj⟩
    have hkeq := c.edgeLabel_braidMaxOfMinLabel_injective hkj
    have hklt : k.1 < i.1 := (mem_filter.mp hk).2
    have hile : i.1 ≤ j.1 := hij
    have hval : k.1 = j.1 := congrArg Fin.val hkeq
    omega
  · rintro ⟨hxR, hxQ⟩
    rw [hi_pref, mem_sdiff, mem_image] at hxR
    have hx_full : x ∈ P.blockMinSet \ Q.blockMinSet := mem_sdiff.mpr ⟨hxR.1, hxQ⟩
    rw [← hfull, mem_image] at hx_full
    obtain ⟨j, -, rfl⟩ := hx_full
    refine ⟨j, ?_, rfl⟩
    by_contra hij
    exact hxR.2 ⟨j, mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge hij⟩, rfl⟩

private def castTotalRank {n : ℕ} (i : Fin n) :
    Fin (grade ℕ (⊤ : BraidPartitionLattice n) - grade ℕ (⊥ : BraidPartitionLattice n)) :=
  ⟨i.1, Nat.lt_of_lt_of_eq i.2 (totalRank_braidPartitionLattice n).symm⟩

/-- Permutation of `{2, ..., n + 1}` in `BraidPerm n` obtained by reading the `braidMaxOfMinLabel`
edge labels along a maximal chain `F : MaxChain (BraidPartitionLattice n)`. -/
def MaxChain.braidPerm {n : ℕ} (F : MaxChain (BraidPartitionLattice n)) : BraidPerm n :=
  ⟨fun i ↦ F.edgeLabel (braidMaxOfMinLabel n) (castTotalRank i),
   fun i j hij ↦ by
     have hinj : castTotalRank i = castTotalRank j :=
       F.edgeLabel_braidMaxOfMinLabel_injective hij
     have hval : (castTotalRank i).1 = (castTotalRank j).1 := congrArg Fin.val hinj
     exact Fin.ext hval,
   fun i ↦ by
     dsimp only
     rw [IntervalMaxChain.edgeLabel_def]
     exact braidMaxOfMinLabel_mem_Icc _⟩

/-- Unfolding formula for `MaxChain.braidPerm`. -/
theorem MaxChain.braidPerm_def {n : ℕ} (F : MaxChain (BraidPartitionLattice n)) :
    F.braidPerm.1 =
      fun i : Fin n ↦
        F.edgeLabel (braidMaxOfMinLabel n)
          ⟨i.1, Nat.lt_of_lt_of_eq i.2 (totalRank_braidPartitionLattice n).symm⟩ := by
  rw [MaxChain.braidPerm]
  rfl

/-- Entrywise evaluation of `MaxChain.braidPerm` at `i : Fin n`. -/
@[simp, grind =]
theorem MaxChain.braidPerm_apply {n : ℕ} (F : MaxChain (BraidPartitionLattice n)) (i : Fin n) :
    F.braidPerm.1 i =
      F.edgeLabel (braidMaxOfMinLabel n)
        ⟨i.1, Nat.lt_of_lt_of_eq i.2 (totalRank_braidPartitionLattice n).symm⟩ := by
  rw [MaxChain.braidPerm_def]

/-- Characterization of `k ∈ F.desSet (braidMaxOfMinLabel n)` in terms of `F.braidPerm`. -/
theorem MaxChain.mem_desSet_braidMaxOfMinLabel_iff {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) {k : ℕ} :
    k ∈ F.desSet (braidMaxOfMinLabel n) ↔
      1 ≤ k ∧ ∃ hk : k < n,
        F.braidPerm.1 ⟨k, hk⟩ <
          F.braidPerm.1 ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ := by
  rw [MaxChain.mem_desSet_iff]
  constructor
  · rintro ⟨hk1, hk2, hlt⟩
    have hk : k < n := Nat.lt_of_lt_of_eq hk2 (totalRank_braidPartitionLattice n)
    refine ⟨hk1, hk, ?_⟩
    simpa [MaxChain.braidPerm_apply] using hlt
  · rintro ⟨hk1, hk, hlt⟩
    have hk2 : k < totalRank (BraidPartitionLattice n) :=
      Nat.lt_of_lt_of_eq hk (totalRank_braidPartitionLattice n).symm
    refine ⟨hk1, hk2, ?_⟩
    simpa [MaxChain.braidPerm_apply] using hlt

/-- Adjacent-index characterization of `i + 1 ∈ F.desSet (braidMaxOfMinLabel n)` via
`F.braidPerm`. -/
theorem MaxChain.succ_mem_desSet_braidMaxOfMinLabel_iff {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) {i : ℕ} (hi : i + 1 < n) :
    i + 1 ∈ F.desSet (braidMaxOfMinLabel n) ↔
      F.braidPerm.1 ⟨i + 1, hi⟩ < F.braidPerm.1 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rw [MaxChain.mem_desSet_braidMaxOfMinLabel_iff]
  refine ⟨fun ⟨_, hk, hlt⟩ ↦ ?_, fun hlt ↦ ⟨Nat.succ_pos i, hi, ?_⟩⟩
  · have hidx : (⟨i + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i + 1) 1) hk⟩ : Fin n) =
        ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext (Nat.add_sub_cancel i 1)
    exact hidx ▸ hlt
  · have hidx : (⟨i + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i + 1) 1) hi⟩ : Fin n) =
        ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext (Nat.add_sub_cancel i 1)
    exact hidx ▸ hlt

/-- Adjacent-index characterization of `i + 1 ∈ F.desSet (braidMaxOfMinLabel n)` via the
inversion sequence `invSeq F.braidPerm`. -/
theorem MaxChain.succ_mem_desSet_braidMaxOfMinLabel_iff_invSeq {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) {i : ℕ} (hi : i + 1 < n) :
    i + 1 ∈ F.desSet (braidMaxOfMinLabel n) ↔
      (invSeq F.braidPerm).1 ⟨i + 1, hi⟩ <
        (invSeq F.braidPerm).1 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rw [MaxChain.succ_mem_desSet_braidMaxOfMinLabel_iff F hi, invSeq_lt_iff F.braidPerm hi]

/-- Characterization of `k ∈ F.desSet (braidMaxOfMinLabel n)` via `invSeq F.braidPerm`. -/
theorem MaxChain.mem_desSet_braidMaxOfMinLabel_iff_invSeq {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) {k : ℕ} :
    k ∈ F.desSet (braidMaxOfMinLabel n) ↔
      1 ≤ k ∧ ∃ hk : k < n,
        (invSeq F.braidPerm).1 ⟨k, hk⟩ <
          (invSeq F.braidPerm).1 ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ := by
  rw [MaxChain.mem_desSet_braidMaxOfMinLabel_iff]
  constructor
  · rintro ⟨hk1, hk, hlt⟩
    refine ⟨hk1, hk, ?_⟩
    have hidx : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
    have hlt' : F.braidPerm.1 ⟨k - 1 + 1, by omega⟩ <
        F.braidPerm.1 ⟨k - 1, Nat.lt_of_succ_lt (by omega : k - 1 + 1 < n)⟩ :=
      hidx ▸ hlt
    have heq := (invSeq_lt_iff F.braidPerm (i := k - 1) (by omega)).mpr hlt'
    exact hidx ▸ heq
  · rintro ⟨hk1, hk, hlt⟩
    refine ⟨hk1, hk, ?_⟩
    have hidx : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
    have hlt' : (invSeq F.braidPerm).1 ⟨k - 1 + 1, by omega⟩ <
        (invSeq F.braidPerm).1 ⟨k - 1, Nat.lt_of_succ_lt (by omega : k - 1 + 1 < n)⟩ :=
      hidx ▸ hlt
    have heq := (invSeq_lt_iff F.braidPerm (i := k - 1) (by omega)).mp hlt'
    exact hidx ▸ heq

/-- Characterization of `1 ∉ F.desSet (braidMaxOfMinLabel n)` via `F.braidPerm`. -/
theorem MaxChain.one_notMem_desSet_braidMaxOfMinLabel_iff {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) :
    1 ∉ F.desSet (braidMaxOfMinLabel n) ↔
      ∀ h : 1 < n, F.braidPerm.1 ⟨0, Nat.zero_lt_one.trans h⟩ ≤ F.braidPerm.1 ⟨1, h⟩ := by
  rw [MaxChain.mem_desSet_braidMaxOfMinLabel_iff]
  push Not
  exact ⟨fun h h1n ↦ h le_rfl h1n, fun h _ h1n ↦ h h1n⟩

/-- Characterization of `1 ∉ F.desSet (braidMaxOfMinLabel n)` via `invSeq F.braidPerm`. -/
theorem MaxChain.one_notMem_desSet_braidMaxOfMinLabel_iff_invSeq {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) :
    1 ∉ F.desSet (braidMaxOfMinLabel n) ↔
      ∀ h : 1 < n,
        (invSeq F.braidPerm).1 ⟨0, Nat.zero_lt_one.trans h⟩ ≤ (invSeq F.braidPerm).1 ⟨1, h⟩ := by
  rw [MaxChain.one_notMem_desSet_braidMaxOfMinLabel_iff]
  refine ⟨fun h h1n ↦ ?_, fun h h1n ↦ ?_⟩
  · by_contra! hlt
    have hlt' := (invSeq_lt_iff F.braidPerm (i := 0) h1n).mp hlt
    exact not_lt_of_ge (h h1n) hlt'
  · by_contra! hlt
    have hlt' := (invSeq_lt_iff F.braidPerm (i := 0) h1n).mpr hlt
    exact not_lt_of_ge (h h1n) hlt'

/-- Maximal chains with equal `braidPerm` have identical `desSet` under
`braidMaxOfMinLabel n`. -/
theorem MaxChain.desSet_eq_of_braidPerm_eq {n : ℕ}
    {F₁ F₂ : MaxChain (BraidPartitionLattice n)} (h : F₁.braidPerm = F₂.braidPerm) :
    F₁.desSet (braidMaxOfMinLabel n) = F₂.desSet (braidMaxOfMinLabel n) := by
  ext k
  simp only [MaxChain.mem_desSet_braidMaxOfMinLabel_iff, h]

end ChainPerm

/-! ### 3. Björner's Positive $R$-Labeling Theorem for `BraidPartitionLattice n` -/

section PosRLabeling

private lemma eq_of_le_of_grade_eq {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {x y : P}
    (hxy : x ≤ y) (hg : grade ℕ x = grade ℕ y) : x = y :=
  hxy.eq_or_lt.elim id fun hlt ↦ absurd hg (grade_strictMono hlt).ne

private lemma blockMinSet_sdiff_nonempty_of_lt {n : ℕ} {P Q : BraidPartitionLattice n}
    (hPQ : P < Q) : (P.blockMinSet \ Q.blockMinSet).Nonempty := by
  have hcard : #Q.blockMinSet < #P.blockMinSet := by
    rw [P.card_blockMinSet, Q.card_blockMinSet]
    exact Finpartition.card_parts_lt_of_lt hPQ
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
  have hle := card_le_card hemp
  omega

private def greedyMin {n : ℕ} (P Q : BraidPartitionLattice n)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty) : ℕ :=
  (P.blockMinSet \ Q.blockMinSet).min' hne

private def greedyPartner {n : ℕ} (P Q : BraidPartitionLattice n)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty) : ℕ :=
  let m := greedyMin P Q hne
  have hm : m ∈ Icc 1 (n + 1) := P.blockMinSet_subset (mem_sdiff.mp (min'_mem _ hne)).1
  Q.blockMin ⟨Q.part m, Q.part_mem.mpr hm⟩

private def greedyStep {n : ℕ} (P Q : BraidPartitionLattice n)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty) : BraidPartitionLattice n :=
  have hm : greedyMin P Q hne ∈ Icc 1 (n + 1) :=
    P.blockMinSet_subset (mem_sdiff.mp (min'_mem _ hne)).1
  have hq : greedyPartner P Q hne ∈ Icc 1 (n + 1) :=
    Q.le (Q.part_mem.mpr hm) (_root_.Finpartition.blockMin_mem Q _)
  P.mergeParts (P.part_mem.mpr hm) (P.part_mem.mpr hq)

private lemma greedyStep_eq_mergeParts {n : ℕ} (P Q : BraidPartitionLattice n)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty)
    (hm : greedyMin P Q hne ∈ Icc 1 (n + 1)) (hq : greedyPartner P Q hne ∈ Icc 1 (n + 1)) :
    greedyStep P Q hne = P.mergeParts (P.part_mem.mpr hm) (P.part_mem.mpr hq) :=
  rfl

private lemma greedyStep_lt_pair {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty)
    (hm_Icc : greedyMin P Q hne ∈ Icc 1 (n + 1))
    (hq_Icc : greedyPartner P Q hne ∈ Icc 1 (n + 1)) :
    greedyPartner P Q hne < greedyMin P Q hne ∧
      P.part (greedyMin P Q hne) ≠ P.part (greedyPartner P Q hne) ∧
      P.blockMin ⟨P.part (greedyMin P Q hne), P.part_mem.mpr hm_Icc⟩ = greedyMin P Q hne ∧
      P.blockMin ⟨P.part (greedyPartner P Q hne), P.part_mem.mpr hq_Icc⟩ =
        greedyPartner P Q hne := by
  set m := greedyMin P Q hne
  set q := greedyPartner P Q hne
  have hm_sdiff : m ∈ P.blockMinSet \ Q.blockMinSet := min'_mem _ hne
  obtain ⟨hmP, hmQ⟩ := mem_sdiff.mp hm_sdiff
  have hq_mem_Q : q ∈ Q.part m := _root_.Finpartition.blockMin_mem Q _
  have hq_le : q ≤ m := _root_.Finpartition.blockMin_le Q _ (Q.mem_part hm_Icc)
  have hq_ne : q ≠ m := fun heq ↦
    hmQ (heq ▸ _root_.Finpartition.mem_blockMinSet_iff.mpr ⟨⟨Q.part m, Q.part_mem.mpr hm_Icc⟩, rfl⟩)
  have hqm : q < m := lt_of_le_of_ne hq_le hq_ne
  obtain ⟨⟨B, hBP⟩, hBm⟩ := _root_.Finpartition.mem_blockMinSet_iff.mp hmP
  have hPm_eq : P.part m = B := P.part_eq_of_mem hBP (hBm ▸ _root_.Finpartition.blockMin_mem P _)
  have hm_blockMin : P.blockMin ⟨P.part m, P.part_mem.mpr hm_Icc⟩ = m := by
    have hsub : (⟨P.part m, P.part_mem.mpr hm_Icc⟩ : P.parts) = ⟨B, hBP⟩ := Subtype.ext hPm_eq
    rw [hsub, hBm]
  have hPQ_part : P.part q ⊆ Q.part m := by
    have hq_sub := _root_.Finpartition.part_mono hPQ q
    have hQq : Q.part q = Q.part m := Q.part_eq_of_mem (Q.part_mem.mpr hm_Icc) hq_mem_Q
    rwa [← hQq]
  have hq_blockMin : P.blockMin ⟨P.part q, P.part_mem.mpr hq_Icc⟩ = q := by
    refine le_antisymm
      (_root_.Finpartition.blockMin_le P ⟨_, P.part_mem.mpr hq_Icc⟩ (P.mem_part hq_Icc)) ?_
    exact _root_.Finpartition.blockMin_le Q ⟨Q.part m, Q.part_mem.mpr hm_Icc⟩
      (hPQ_part (_root_.Finpartition.blockMin_mem P ⟨_, P.part_mem.mpr hq_Icc⟩))
  have hparts_ne : P.part m ≠ P.part q := fun heq ↦ by
    have hqm' : q ∈ P.part m := heq ▸ P.mem_part hq_Icc
    have hm_le_q : m ≤ q :=
      hm_blockMin ▸ _root_.Finpartition.blockMin_le P ⟨P.part m, P.part_mem.mpr hm_Icc⟩ hqm'
    exact not_le_of_gt hqm hm_le_q
  exact ⟨hqm, hparts_ne, hm_blockMin, hq_blockMin⟩

private lemma greedyStep_covBy {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty) : P ⋖ greedyStep P Q hne := by
  have hm : greedyMin P Q hne ∈ Icc 1 (n + 1) :=
    P.blockMinSet_subset (mem_sdiff.mp (min'_mem _ hne)).1
  have hq : greedyPartner P Q hne ∈ Icc 1 (n + 1) :=
    Q.le (Q.part_mem.mpr hm) (_root_.Finpartition.blockMin_mem Q _)
  obtain ⟨_, hne_parts, _, _⟩ := greedyStep_lt_pair hPQ hne hm hq
  exact Finpartition.covBy_iff_exists_mergeParts.mpr
    ⟨P.part (greedyMin P Q hne), P.part (greedyPartner P Q hne),
      P.part_mem.mpr hm, P.part_mem.mpr hq, hne_parts, greedyStep_eq_mergeParts P Q hne hm hq⟩

private lemma greedyStep_le {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty) : greedyStep P Q hne ≤ Q := by
  have hm : greedyMin P Q hne ∈ Icc 1 (n + 1) :=
    P.blockMinSet_subset (mem_sdiff.mp (min'_mem _ hne)).1
  have hq : greedyPartner P Q hne ∈ Icc 1 (n + 1) :=
    Q.le (Q.part_mem.mpr hm) (_root_.Finpartition.blockMin_mem Q _)
  have hparts : (greedyStep P Q hne).parts =
      insert (P.part (greedyMin P Q hne) ∪ P.part (greedyPartner P Q hne))
        ((P.parts.erase (P.part (greedyMin P Q hne))).erase
          (P.part (greedyPartner P Q hne))) :=
    _root_.Finpartition.parts_mergeParts P (P.part_mem.mpr hm) (P.part_mem.mpr hq)
  have hq_mem_Q : greedyPartner P Q hne ∈ Q.part (greedyMin P Q hne) :=
    _root_.Finpartition.blockMin_mem Q _
  intro K hK
  rw [hparts, mem_insert] at hK
  rcases hK with rfl | hK
  · refine ⟨Q.part (greedyMin P Q hne), Q.part_mem.mpr hm, union_subset ?_ ?_⟩
    · exact _root_.Finpartition.part_mono hPQ (greedyMin P Q hne)
    · have hQq : Q.part (greedyPartner P Q hne) = Q.part (greedyMin P Q hne) :=
        Q.part_eq_of_mem (Q.part_mem.mpr hm) hq_mem_Q
      exact hQq ▸ _root_.Finpartition.part_mono hPQ (greedyPartner P Q hne)
  · exact hPQ (mem_of_mem_erase (mem_of_mem_erase hK))

private lemma greedyStep_label {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q)
    (hne : (P.blockMinSet \ Q.blockMinSet).Nonempty) (hcov : P ⋖ greedyStep P Q hne) :
    braidMaxOfMinLabel n hcov = greedyMin P Q hne := by
  have hm : greedyMin P Q hne ∈ Icc 1 (n + 1) :=
    P.blockMinSet_subset (mem_sdiff.mp (min'_mem _ hne)).1
  have hq : greedyPartner P Q hne ∈ Icc 1 (n + 1) :=
    Q.le (Q.part_mem.mpr hm) (_root_.Finpartition.blockMin_mem Q _)
  obtain ⟨hqm, hne_parts, hm_b, hq_b⟩ := greedyStep_lt_pair hPQ hne hm hq
  rw [braidMaxOfMinLabel_eq_max hcov (P.part_mem.mpr hm) (P.part_mem.mpr hq) hne_parts
      (greedyStep_eq_mergeParts P Q hne hm hq),
    hm_b, hq_b, max_eq_left hqm.le]

private def greedyPart {n : ℕ} (P Q : BraidPartitionLattice n) : ℕ → BraidPartitionLattice n
  | 0 => P
  | i + 1 =>
    let R := greedyPart P Q i
    if hne : (R.blockMinSet \ Q.blockMinSet).Nonempty then greedyStep R Q hne else Q

private lemma greedyPart_succ_eq {n : ℕ} (P Q : BraidPartitionLattice n) (i : ℕ)
    (hne : ((greedyPart P Q i).blockMinSet \ Q.blockMinSet).Nonempty) :
    greedyPart P Q (i + 1) = greedyStep (greedyPart P Q i) Q hne := by
  dsimp only [greedyPart]
  rw [dite_eq_left hne]

private lemma greedyPart_le_and_grade {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q) :
    ∀ i : ℕ, i ≤ grade ℕ Q - grade ℕ P →
      greedyPart P Q i ≤ Q ∧ grade ℕ (greedyPart P Q i) = grade ℕ P + i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hPQ, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨hm_le, hm_gr⟩ := ih (Nat.le_of_succ_le hm)
    have hm_lt : greedyPart P Q m < Q :=
      hm_le.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hm_gr; omega) id
    have hne : ((greedyPart P Q m).blockMinSet \ Q.blockMinSet).Nonempty :=
      blockMinSet_sdiff_nonempty_of_lt hm_lt
    have hstep := greedyPart_succ_eq P Q m hne
    have hcov : greedyPart P Q m ⋖ greedyPart P Q (m + 1) :=
      hstep ▸ greedyStep_covBy hm_le hne
    have hg := Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) hcov)
    exact ⟨hstep ▸ greedyStep_le hm_le hne, by omega⟩

private def greedyChain {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q) :
    IntervalMaxChain (BraidPartitionLattice n) P Q :=
  ⟨fun i ↦ greedyPart P Q i.1,
   rfl,
   by
     obtain ⟨hle, hgr⟩ := greedyPart_le_and_grade hPQ (grade ℕ Q - grade ℕ P) le_rfl
     have := grade_mono (𝕆 := ℕ) hPQ
     dsimp only
     exact eq_of_le_of_grade_eq hle (by omega),
   fun i ↦ by
     obtain ⟨hm_le, hm_gr⟩ := greedyPart_le_and_grade hPQ i.1 (Nat.le_of_lt i.2)
     have hm_lt : greedyPart P Q i.1 < Q :=
       hm_le.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hm_gr; omega) id
     have hne : ((greedyPart P Q i.1).blockMinSet \ Q.blockMinSet).Nonempty :=
       blockMinSet_sdiff_nonempty_of_lt hm_lt
     have hstep := greedyPart_succ_eq P Q i.1 hne
     change greedyPart P Q i.1 ⋖ greedyPart P Q (i.1 + 1)
     exact hstep ▸ greedyStep_covBy hm_le hne⟩

private lemma greedyChain_isWeaklyInc {n : ℕ} {P Q : BraidPartitionLattice n} (hPQ : P ≤ Q) :
    (greedyChain hPQ).IsWeaklyInc (braidMaxOfMinLabel n) := by
  rw [IntervalMaxChain.isWeaklyInc_iff_adj]
  rintro ⟨i, hi⟩
  let i₀ : Fin (grade ℕ Q - grade ℕ P) := ⟨i, Nat.lt_of_lt_pred hi⟩
  let i₁ : Fin (grade ℕ Q - grade ℕ P) := ⟨i + 1, Nat.add_lt_of_lt_sub hi⟩
  obtain ⟨hle₀, hgr₀⟩ := greedyPart_le_and_grade hPQ i (Nat.le_of_lt i₀.2)
  have hlt₀ : greedyPart P Q i < Q :=
    hle₀.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hgr₀; omega) id
  have hne₀ : ((greedyPart P Q i).blockMinSet \ Q.blockMinSet).Nonempty :=
    blockMinSet_sdiff_nonempty_of_lt hlt₀
  have hstep₀ := greedyPart_succ_eq P Q i hne₀
  have hcov₀ : (greedyChain hPQ).1 i₀.castSucc ⋖ (greedyChain hPQ).1 i₀.succ :=
    (greedyChain hPQ).covBy i₀
  have hcov₀' : greedyPart P Q i ⋖ greedyStep (greedyPart P Q i) Q hne₀ :=
    greedyStep_covBy hle₀ hne₀
  have hl₀ : (greedyChain hPQ).edgeLabel (braidMaxOfMinLabel n) i₀ =
      greedyMin (greedyPart P Q i) Q hne₀ := by
    rw [IntervalMaxChain.edgeLabel_def]
    have hlab := greedyStep_label hle₀ hne₀ hcov₀'
    have ha : (greedyChain hPQ).1 i₀.castSucc = greedyPart P Q i := rfl
    have hb : (greedyChain hPQ).1 i₀.succ = greedyStep (greedyPart P Q i) Q hne₀ := hstep₀
    exact (edgeLabel_eq_of_eq (braidMaxOfMinLabel n) ha hb hcov₀ hcov₀').trans hlab
  have hl₁_mem : (greedyChain hPQ).edgeLabel (braidMaxOfMinLabel n) i₁ ∈
      ((greedyChain hPQ).1 i₁.castSucc).blockMinSet \ Q.blockMinSet := by
    rw [← (greedyChain hPQ).image_Ici_edgeLabel_braidMaxOfMinLabel i₁]
    exact mem_image_of_mem _ (mem_Ici.mpr le_rfl)
  have hc_cast : (greedyChain hPQ).1 i₁.castSucc = (greedyChain hPQ).1 i₀.succ :=
    congrArg (greedyChain hPQ).1 (Fin.ext rfl)
  have hsub : ((greedyChain hPQ).1 i₁.castSucc).blockMinSet \ Q.blockMinSet ⊆
      ((greedyChain hPQ).1 i₀.castSucc).blockMinSet \ Q.blockMinSet := by
    rw [hc_cast, blockMinSet_covBy_eq_erase hcov₀]
    exact sdiff_subset_sdiff (erase_subset _ _) Subset.rfl
  have hmem' : (greedyChain hPQ).edgeLabel (braidMaxOfMinLabel n) i₁ ∈
      (greedyPart P Q i).blockMinSet \ Q.blockMinSet := hsub hl₁_mem
  rw [hl₀]
  exact min'_le _ _ hmem'

private lemma eq_greedyStep_of_mergeParts {n : ℕ} {R R' Q : BraidPartitionLattice n}
    (hne : (R.blockMinSet \ Q.blockMinSet).Nonempty) (hR'Q : R' ≤ Q)
    {I J : Finset ℕ} (hI : I ∈ R.parts) (hJ : J ∈ R.parts) (_hIJ : I ≠ J)
    (hR' : R' = R.mergeParts hI hJ)
    (hmI : R.blockMin ⟨I, hI⟩ = greedyMin R Q hne)
    (hmJ : R.blockMin ⟨J, hJ⟩ < greedyMin R Q hne) :
    R' = greedyStep R Q hne := by
  set m := greedyMin R Q hne
  have hm_sdiff : m ∈ R.blockMinSet \ Q.blockMinSet := min'_mem _ hne
  have hm_Icc : m ∈ Icc 1 (n + 1) := R.blockMinSet_subset (mem_sdiff.mp hm_sdiff).1
  set q := greedyPartner R Q hne
  have hq_Icc : q ∈ Icc 1 (n + 1) :=
    Q.le (Q.part_mem.mpr hm_Icc) (_root_.Finpartition.blockMin_mem Q _)
  have hm_in_I : m ∈ I := hmI ▸ _root_.Finpartition.blockMin_mem R ⟨I, hI⟩
  have hI_eq : I = R.part m := (R.part_eq_of_mem hI hm_in_I).symm
  set b := R.blockMin ⟨J, hJ⟩
  have hb_R : b ∈ R.blockMinSet := _root_.Finpartition.mem_blockMinSet_iff.mpr ⟨⟨J, hJ⟩, rfl⟩
  have hb_Q : b ∈ Q.blockMinSet := by
    by_contra hnot
    have hle := min'_le _ b (mem_sdiff.mpr ⟨hb_R, hnot⟩)
    exact not_le_of_gt hmJ hle
  have hIJ_mem : I ∪ J ∈ R'.parts := hR' ▸ Finpartition.mem_mergeParts_union hI hJ
  obtain ⟨C, hCQ, hIJC⟩ := hR'Q hIJ_mem
  have hm_in_C : m ∈ C := hIJC (mem_union_left J hm_in_I)
  have hC_eq : C = Q.part m := (Q.part_eq_of_mem hCQ hm_in_C).symm
  have hb_in_Qm : b ∈ Q.part m :=
    hC_eq ▸ hIJC (mem_union_right I (_root_.Finpartition.blockMin_mem R ⟨J, hJ⟩))
  obtain ⟨⟨D, hDQ⟩, hDb⟩ := _root_.Finpartition.mem_blockMinSet_iff.mp hb_Q
  have hD_eq : D = Q.part m :=
    Q.eq_of_mem_parts hDQ (Q.part_mem.mpr hm_Icc) (hDb ▸ _root_.Finpartition.blockMin_mem Q _)
      hb_in_Qm
  have hbq : b = q := by
    have hsub : (⟨D, hDQ⟩ : Q.parts) = ⟨Q.part m, Q.part_mem.mpr hm_Icc⟩ := Subtype.ext hD_eq
    rw [← hDb, hsub]
    rfl
  have hq_in_J : q ∈ J := hbq ▸ _root_.Finpartition.blockMin_mem R ⟨J, hJ⟩
  have hJ_eq : J = R.part q := (R.part_eq_of_mem hJ hq_in_J).symm
  rw [hR', greedyStep_eq_mergeParts R Q hne hm_Icc hq_Icc]
  ext K
  simp only [_root_.Finpartition.parts_mergeParts, hI_eq, hJ_eq]
  rfl

private lemma isWeaklyInc_step_eq_greedyStep {n : ℕ} {P Q : BraidPartitionLattice n}
    (c : IntervalMaxChain (BraidPartitionLattice n) P Q)
    (hc : c.IsWeaklyInc (braidMaxOfMinLabel n)) (i : Fin (grade ℕ Q - grade ℕ P)) :
    let R := c.1 i.castSucc
    let hlt : R < Q := lt_of_lt_of_le (c.covBy i).lt (c.mem_Icc i.succ).2
    c.1 i.succ = greedyStep R Q (blockMinSet_sdiff_nonempty_of_lt hlt) := by
  dsimp only
  set R := c.1 i.castSucc
  set R' := c.1 i.succ
  have hcov : R ⋖ R' := c.covBy i
  have hR'Q : R' ≤ Q := (c.mem_Icc i.succ).2
  have hlt : R < Q := lt_of_lt_of_le hcov.lt hR'Q
  have hne := blockMinSet_sdiff_nonempty_of_lt hlt
  set m := greedyMin R Q hne
  have hlab_eq : c.edgeLabel (braidMaxOfMinLabel n) i = m := by
    have hmem : c.edgeLabel (braidMaxOfMinLabel n) i ∈ R.blockMinSet \ Q.blockMinSet := by
      rw [← c.image_Ici_edgeLabel_braidMaxOfMinLabel i]
      exact mem_image_of_mem _ (mem_Ici.mpr le_rfl)
    refine le_antisymm (le_min' _ _ _ fun x hx ↦ ?_) (min'_le _ _ hmem)
    rw [← c.image_Ici_edgeLabel_braidMaxOfMinLabel i, mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact (IntervalMaxChain.isWeaklyInc_def.mp hc) (mem_Ici.mp hj)
  obtain ⟨I, J, hI, hJ, hIJ, hR'⟩ := Finpartition.covBy_iff_exists_mergeParts.mp hcov
  have hmax : m = max (R.blockMin ⟨I, hI⟩) (R.blockMin ⟨J, hJ⟩) := by
    rw [← hlab_eq, IntervalMaxChain.edgeLabel_def]
    exact braidMaxOfMinLabel_eq_max hcov hI hJ hIJ hR'
  have hne_min : R.blockMin ⟨I, hI⟩ ≠ R.blockMin ⟨J, hJ⟩ :=
    Finpartition.blockMin_ne_of_ne R hI hJ hIJ
  rcases lt_trichotomy (R.blockMin ⟨I, hI⟩) (R.blockMin ⟨J, hJ⟩) with hlt_m | heq_m | hgt_m
  · have hmJ : R.blockMin ⟨J, hJ⟩ = m := (hmax.trans (max_eq_right hlt_m.le)).symm
    have hmI : R.blockMin ⟨I, hI⟩ < m := hmJ ▸ hlt_m
    rw [Finpartition.mergeParts_comm R hI hJ] at hR'
    exact eq_greedyStep_of_mergeParts hne hR'Q hJ hI hIJ.symm hR' hmJ hmI
  · exact absurd heq_m hne_min
  · have hmI : R.blockMin ⟨I, hI⟩ = m := (hmax.trans (max_eq_left hgt_m.le)).symm
    have hmJ : R.blockMin ⟨J, hJ⟩ < m := hmI ▸ hgt_m
    exact eq_greedyStep_of_mergeParts hne hR'Q hI hJ hIJ hR' hmI hmJ

private lemma eq_greedyChain_of_isWeaklyInc {n : ℕ} {P Q : BraidPartitionLattice n}
    (hPQ : P ≤ Q) (c : IntervalMaxChain (BraidPartitionLattice n) P Q)
    (hc : c.IsWeaklyInc (braidMaxOfMinLabel n)) : c = greedyChain hPQ := by
  refine IntervalMaxChain.ext (funext fun ⟨k, hk⟩ ↦ ?_)
  have hval : ∀ m : ℕ, ∀ hm : m ≤ grade ℕ Q - grade ℕ P,
      c.1 ⟨m, Nat.lt_succ_of_le hm⟩ = greedyPart P Q m := by
    intro m
    induction m with
    | zero => intro _; exact c.apply_zero
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.le_of_succ_le hr)
      let j : Fin (grade ℕ Q - grade ℕ P) := ⟨r, hr⟩
      have hstep := isWeaklyInc_step_eq_greedyStep c hc j
      have hc_eq : c.1 j.castSucc = greedyPart P Q r := ih'
      have hsucc : c.1 j.succ = c.1 ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      have hlt_gr : greedyPart P Q r < Q := by
        rw [← hc_eq]
        exact lt_of_lt_of_le (c.covBy j).lt (c.mem_Icc j.succ).2
      have hne_gr := blockMinSet_sdiff_nonempty_of_lt hlt_gr
      have hpart_succ := greedyPart_succ_eq P Q r hne_gr
      rw [← hsucc, hstep, hpart_succ]
      have hgs : ∀ (R₁ R₂ : BraidPartitionLattice n)
          (h₁ : (R₁.blockMinSet \ Q.blockMinSet).Nonempty)
          (h₂ : (R₂.blockMinSet \ Q.blockMinSet).Nonempty),
          R₁ = R₂ → greedyStep R₁ Q h₁ = greedyStep R₂ Q h₂ := by
        rintro R₁ _ h₁ h₂ rfl; rfl
      exact hgs _ _ _ _ hc_eq
  exact hval k (Nat.lt_succ_iff.mp hk)

/-- **Björner's $R$-labeling theorem**: `braidMaxOfMinLabel n` is an $R$-labeling on
`BraidPartitionLattice n`. -/
theorem braidMaxOfMinLabel_isRLabeling (n : ℕ) :
    IsRLabeling (BraidPartitionLattice n) (braidMaxOfMinLabel n) := by
  rw [isRLabeling_def]
  intro P Q hPQ
  exact ⟨greedyChain hPQ, greedyChain_isWeaklyInc hPQ,
    fun c hc ↦ eq_greedyChain_of_isWeaklyInc hPQ c hc⟩

/-- **Björner's positive $R$-labeling theorem**: `braidMaxOfMinLabel n` is a positive
$R$-labeling on `BraidPartitionLattice n`. -/
theorem braidMaxOfMinLabel_isPosRLabeling (n : ℕ) :
    IsPosRLabeling (BraidPartitionLattice n) (braidMaxOfMinLabel n) := by
  rw [isPosRLabeling_def]
  exact ⟨braidMaxOfMinLabel_isRLabeling n, fun _ _ h ↦ braidMaxOfMinLabel_pos h⟩

end PosRLabeling

/-! ### 4. Counting Maximal Chains with Prescribed Label Permutation -/

section CountingMaxChains

private structure PartialBraidChain (n k : ℕ) where
  toFun : Fin (k + 1) → BraidPartitionLattice n
  apply_zero : toFun 0 = ⊥
  covBy : ∀ i : Fin k, toFun i.castSucc ⋖ toFun i.succ

private lemma PartialBraidChain.ext {n k : ℕ} {c₁ c₂ : PartialBraidChain n k}
    (h : c₁.toFun = c₂.toFun) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [PartialBraidChain.mk.injEq]
  exact h

private instance instFinitePartialBraidChain (n k : ℕ) : Finite (PartialBraidChain n k) :=
  Finite.of_injective PartialBraidChain.toFun fun _ _ h ↦ PartialBraidChain.ext h

private instance instDecidableEqPartialBraidChain (n k : ℕ) :
    DecidableEq (PartialBraidChain n k) :=
  fun a b ↦ decidable_of_iff (a.toFun = b.toFun) ⟨PartialBraidChain.ext, congrArg _⟩

private def PartialBraidChain.MatchesPrefix {n k : ℕ} (c : PartialBraidChain n k)
    (σ : BraidPerm n) (hk : k ≤ n) : Prop :=
  ∀ i : Fin k, braidMaxOfMinLabel n (c.covBy i) = σ.1 ⟨i.1, i.2.trans_le hk⟩

private def prefixImage {n : ℕ} (σ : BraidPerm n) {k : ℕ} (hk : k ≤ n) : Finset ℕ :=
  (univ : Finset (Fin k)).image fun j ↦ σ.1 ⟨j.1, j.2.trans_le hk⟩

private lemma prefixImage_zero {n : ℕ} (σ : BraidPerm n) (h0 : 0 ≤ n) :
    prefixImage σ h0 = ∅ := by
  ext x
  simp [prefixImage]

private lemma prefixImage_succ {n : ℕ} (σ : BraidPerm n) {k : ℕ} (hk1 : k + 1 ≤ n) :
    prefixImage σ hk1 = insert (σ.1 ⟨k, hk1⟩) (prefixImage σ (Nat.le_of_succ_le hk1)) := by
  ext x
  simp only [prefixImage, mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hlt | heq
    · exact Or.inr ⟨⟨j.1, hlt⟩, rfl⟩
    · exact Or.inl (congrArg σ.1 (Fin.ext heq))
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
    · exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩

private lemma partialBraidChain_blockMinSet_eq {n k : ℕ} (c : PartialBraidChain n k)
    (σ : BraidPerm n) (hk : k ≤ n) (hc : c.MatchesPrefix σ hk) :
    ∀ m : ℕ, ∀ hm : m ≤ k,
      (c.toFun ⟨m, Nat.lt_succ_of_le hm⟩).blockMinSet =
        Icc 1 (n + 1) \ prefixImage σ (hm.trans hk) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hc0 : c.toFun ⟨0, Nat.lt_succ_of_le hm⟩ = ⊥ := c.apply_zero
    rw [hc0, Finpartition.blockMinSet_bot, prefixImage_zero, sdiff_empty]
  | succ r ih =>
    intro hr
    have ih' := ih (Nat.le_of_succ_le hr)
    let j : Fin k := ⟨r, hr⟩
    have hcov : c.toFun j.castSucc ⋖ c.toFun j.succ := c.covBy j
    have hlab : braidMaxOfMinLabel n hcov = σ.1 ⟨r, j.2.trans_le hk⟩ := hc j
    have hcast : c.toFun j.castSucc = c.toFun ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ :=
      rfl
    have hsucc : c.toFun j.succ = c.toFun ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
    rw [← hsucc, blockMinSet_covBy_eq_erase hcov, hlab, hcast, ih', ← sdiff_singleton_eq_erase,
      sdiff_sdiff_left, union_comm, ← insert_eq, ← prefixImage_succ σ (Nat.le_trans hr hk)]

private lemma mem_Icc_sdiff_prefixImage {n k : ℕ} (σ : BraidPerm n) (hk1 : k + 1 ≤ n) :
    σ.1 ⟨k, hk1⟩ ∈ Icc 1 (n + 1) \ prefixImage σ (Nat.le_of_succ_le hk1) := by
  rw [mem_sdiff, prefixImage, mem_image]
  refine ⟨?_, ?_⟩
  · have h2 := mem_Icc.mp (σ.apply_mem_Icc ⟨k, hk1⟩)
    exact mem_Icc.mpr ⟨by omega, h2.2⟩
  · rintro ⟨j, -, heq⟩
    have hj : (⟨j.1, j.2.trans_le (Nat.le_of_succ_le hk1)⟩ : Fin n).1 = (⟨k, hk1⟩ : Fin n).1 :=
      congrArg Fin.val (σ.2.1 heq)
    dsimp only at hj
    omega

private lemma stepMinSet_card_eq_invSeq {n k : ℕ} (σ : BraidPerm n) (hk1 : k + 1 ≤ n) :
    #((Icc 1 (n + 1) \ prefixImage σ (Nat.le_of_succ_le hk1)).filter (· < σ.1 ⟨k, hk1⟩)) =
      (invSeq σ).1 ⟨k, hk1⟩ := by
  let hk : k ≤ n := Nat.le_of_succ_le hk1
  let sk : ℕ := σ.1 ⟨k, hk1⟩
  let T : Finset ℕ := (Icc 1 (n + 1) \ prefixImage σ hk).filter (· < sk)
  let P : Finset ℕ := (prefixImage σ hk).filter (· < sk)
  have hsk_le : sk ≤ n + 1 := σ.apply_le_succ ⟨k, hk1⟩
  have hsk_ge : 2 ≤ sk := σ.two_le_apply ⟨k, hk1⟩
  have hunion : T ∪ P = Ico 1 sk := by
    ext m
    simp only [T, P, mem_union, mem_filter, mem_sdiff, mem_Icc, mem_Ico]
    constructor
    · rintro (⟨⟨⟨hm1, _⟩, _⟩, hmsk⟩ | ⟨hmP, hmsk⟩)
      · exact ⟨hm1, hmsk⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hmP
        have h2 := σ.two_le_apply ⟨j.1, j.2.trans_le hk⟩
        exact ⟨by omega, hmsk⟩
    · rintro ⟨hm1, hmsk⟩
      by_cases hmP : m ∈ prefixImage σ hk
      · exact Or.inr ⟨hmP, hmsk⟩
      · exact Or.inl ⟨⟨⟨hm1, hmsk.le.trans hsk_le⟩, hmP⟩, hmsk⟩
  have hdisj : Disjoint T P := disjoint_left.mpr fun m hmT hmP ↦
    (mem_sdiff.mp (mem_filter.mp hmT).1).2 (mem_filter.mp hmP).1
  have hcard_TP : #T + #P = sk - 1 := by
    rw [← card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
  have hP_card : #P = #(univ.filter fun j : Fin k ↦ σ.1 ⟨j.1, j.2.trans_le hk⟩ < sk) := by
    dsimp only [P, prefixImage]
    rw [filter_image, card_image_of_injective]
    intro a b hab
    have hval : (⟨a.1, a.2.trans_le hk⟩ : Fin n).1 = (⟨b.1, b.2.trans_le hk⟩ : Fin n).1 :=
      congrArg Fin.val (σ.2.1 hab)
    exact Fin.ext hval
  have hpref_card :
      #(univ.filter fun j : Fin n ↦ j ≤ ⟨k, hk1⟩ ∧ σ.1 j ≤ sk) =
        #(univ.filter fun j : Fin k ↦ σ.1 ⟨j.1, j.2.trans_le hk⟩ < sk) + 1 := by
    let Q := univ.filter fun j : Fin k ↦ σ.1 ⟨j.1, j.2.trans_le hk⟩ < sk
    let emb : Fin k ↪ Fin n :=
      ⟨fun j ↦ ⟨j.1, j.2.trans_le hk⟩, fun a b hab ↦
        Fin.ext (congrArg Fin.val hab : (⟨a.1, a.2.trans_le hk⟩ : Fin n).1 = _)⟩
    have heq : (univ.filter fun j : Fin n ↦ j ≤ ⟨k, hk1⟩ ∧ σ.1 j ≤ sk) =
        insert ⟨k, hk1⟩ (Q.map emb) := by
      ext j
      simp only [Q, emb, mem_filter, mem_univ, true_and, mem_insert, mem_map]
      constructor
      · rintro ⟨hj_le, hσ_le⟩
        rcases eq_or_lt_of_le (Fin.le_def.mp hj_le) with heq_val | hlt_val
        · exact Or.inl (Fin.ext heq_val)
        · refine Or.inr ⟨⟨j.1, hlt_val⟩, ?_, Fin.ext rfl⟩
          have hne_idx : (⟨j.1, hlt_val.trans_le hk⟩ : Fin n) ≠ ⟨k, hk1⟩ := fun h ↦ by
            have hval : (⟨j.1, hlt_val.trans_le hk⟩ : Fin n).1 = (⟨k, hk1⟩ : Fin n).1 :=
              congrArg Fin.val h
            exact absurd hval (ne_of_lt hlt_val)
          have hne_val : σ.1 ⟨j.1, hlt_val.trans_le hk⟩ ≠ sk := fun h ↦ hne_idx (σ.2.1 h)
          exact lt_of_le_of_ne hσ_le hne_val
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨Fin.le_def.mpr a.2.le, ha.le⟩
    have hnot : ⟨k, hk1⟩ ∉ Q.map emb := by
      rw [mem_map]
      rintro ⟨a, -, ha⟩
      have hval : a.1 = k := congrArg Fin.val ha
      exact absurd hval (ne_of_lt a.2)
    rw [heq, card_insert_of_notMem hnot, card_map]
  rw [invSeq_apply_eq_sub_prefix σ ⟨k, hk1⟩, hpref_card, ← hP_card]
  change #T = sk - (#P + 1)
  omega

private lemma blockMin_part_eq_of_mem_blockMinSet {n : ℕ} (P : BraidPartitionLattice n)
    {x : ℕ} (hxIcc : x ∈ Icc 1 (n + 1)) (hx : x ∈ P.blockMinSet) :
    P.blockMin ⟨P.part x, P.part_mem.mpr hxIcc⟩ = x := by
  obtain ⟨⟨B, hB⟩, hBm⟩ := _root_.Finpartition.mem_blockMinSet_iff.mp hx
  have hmem : x ∈ B := by
    rw [← hBm]
    exact _root_.Finpartition.blockMin_mem P ⟨B, hB⟩
  have hsub : (⟨P.part x, P.part_mem.mpr hxIcc⟩ : P.parts) = ⟨B, hB⟩ :=
    Subtype.ext (P.part_eq_of_mem hB hmem)
  rw [hsub, hBm]

private lemma part_ne_of_mem_blockMinSet_ne {n : ℕ} (P : BraidPartitionLattice n)
    {a b : ℕ} (haIcc : a ∈ Icc 1 (n + 1)) (hbIcc : b ∈ Icc 1 (n + 1))
    (ha : a ∈ P.blockMinSet) (hb : b ∈ P.blockMinSet) (hab : a ≠ b) :
    P.part a ≠ P.part b := fun heq ↦ by
  have hsub : (⟨P.part a, P.part_mem.mpr haIcc⟩ : P.parts) =
      ⟨P.part b, P.part_mem.mpr hbIcc⟩ := Subtype.ext heq
  have ha_eq := blockMin_part_eq_of_mem_blockMinSet P haIcc ha
  have hb_eq := blockMin_part_eq_of_mem_blockMinSet P hbIcc hb
  exact hab (ha_eq.symm.trans ((congrArg P.blockMin hsub).trans hb_eq))

private lemma blockMin_mergeParts_of_mem_blockMinSet {n : ℕ} (P : BraidPartitionLattice n)
    {a b : ℕ} (haIcc : a ∈ Icc 1 (n + 1)) (hbIcc : b ∈ Icc 1 (n + 1))
    (ha : a ∈ P.blockMinSet) (hb : b ∈ P.blockMinSet) (hba : b < a) :
    let Q := P.mergeParts (P.part_mem.mpr haIcc) (P.part_mem.mpr hbIcc)
    Q.blockMin ⟨Q.part a, Q.part_mem.mpr haIcc⟩ = b := by
  intro Q
  have hQ_part : Q.part a = P.part a ∪ P.part b :=
    Q.part_eq_of_mem (Finpartition.mem_mergeParts_union _ _)
      (mem_union_left _ (P.mem_part haIcc))
  have hs : (⟨Q.part a, Q.part_mem.mpr haIcc⟩ : Q.parts) =
      ⟨P.part a ∪ P.part b, Finpartition.mem_mergeParts_union _ _⟩ :=
    Subtype.ext hQ_part
  rw [hs, Finpartition.blockMin_mergeParts_union,
    blockMin_part_eq_of_mem_blockMinSet P haIcc ha,
    blockMin_part_eq_of_mem_blockMinSet P hbIcc hb, min_eq_right hba.le]

private lemma label_mergeParts_of_mem_blockMinSet {n : ℕ} (P : BraidPartitionLattice n)
    {a b : ℕ} (haIcc : a ∈ Icc 1 (n + 1)) (hbIcc : b ∈ Icc 1 (n + 1))
    (ha : a ∈ P.blockMinSet) (hb : b ∈ P.blockMinSet) (hba : b < a)
    (hcov : P ⋖ P.mergeParts (P.part_mem.mpr haIcc) (P.part_mem.mpr hbIcc)) :
    braidMaxOfMinLabel n hcov = a := by
  have hne := part_ne_of_mem_blockMinSet_ne P haIcc hbIcc ha hb (ne_of_gt hba)
  rw [braidMaxOfMinLabel_eq_max hcov (P.part_mem.mpr haIcc) (P.part_mem.mpr hbIcc) hne rfl,
    blockMin_part_eq_of_mem_blockMinSet P haIcc ha,
    blockMin_part_eq_of_mem_blockMinSet P hbIcc hb, max_eq_left hba.le]

private def snocPartialChain {n k : ℕ} (c : PartialBraidChain n k)
    (Q : BraidPartitionLattice n) (hcov : c.toFun ⟨k, Nat.lt_succ_self k⟩ ⋖ Q) :
    PartialBraidChain n (k + 1) where
  toFun i := if hi : i.1 ≤ k then c.toFun ⟨i.1, Nat.lt_succ_of_le hi⟩ else Q
  apply_zero := by simp [c.apply_zero]
  covBy i := by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hlt | heq
    · have h1 : i.castSucc.1 ≤ k := hlt.le
      have h2 : i.succ.1 ≤ k := by change i.1 + 1 ≤ k; exact hlt
      rw [dite_eq_left h1, dite_eq_left h2]
      exact c.covBy ⟨i.1, hlt⟩
    · have h1 : i.castSucc.1 ≤ k := heq.le
      have h2 : ¬ (i.succ.1 ≤ k) := by change ¬ (i.1 + 1 ≤ k); omega
      rw [dite_eq_left h1, dite_eq_right h2]
      have hcast : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hcast]
      exact hcov

private lemma snocPartialChain_castSucc {n k : ℕ} (c : PartialBraidChain n k)
    (Q : BraidPartitionLattice n) (hcov : c.toFun ⟨k, Nat.lt_succ_self k⟩ ⋖ Q)
    (i : Fin (k + 2)) (hi : i.1 ≤ k) :
    (snocPartialChain c Q hcov).toFun i = c.toFun ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  dsimp only [snocPartialChain]
  rw [dite_eq_left hi]

private lemma snocPartialChain_last {n k : ℕ} (c : PartialBraidChain n k)
    (Q : BraidPartitionLattice n) (hcov : c.toFun ⟨k, Nat.lt_succ_self k⟩ ⋖ Q) :
    (snocPartialChain c Q hcov).toFun ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = Q := by
  dsimp only [snocPartialChain]
  rw [dite_eq_right (by omega)]

private def initPartialChain {n k : ℕ} (c : PartialBraidChain n (k + 1)) :
    PartialBraidChain n k where
  toFun i := c.toFun i.castSucc
  apply_zero := c.apply_zero
  covBy i := c.covBy i.castSucc

private noncomputable def matchingPartialChains (n k : ℕ) (σ : BraidPerm n) (hk : k ≤ n) :
    Finset (PartialBraidChain n k) :=
  let _ : Fintype (PartialBraidChain n k) := Fintype.ofFinite _
  let _ : DecidablePred (fun c : PartialBraidChain n k ↦ c.MatchesPrefix σ hk) :=
    Classical.decPred _
  univ.filter fun c ↦ c.MatchesPrefix σ hk

private lemma mem_matchingPartialChains_iff {n k : ℕ} {σ : BraidPerm n} {hk : k ≤ n}
    {c : PartialBraidChain n k} :
    c ∈ matchingPartialChains n k σ hk ↔ c.MatchesPrefix σ hk := by
  let _ : Fintype (PartialBraidChain n k) := Fintype.ofFinite _
  let _ : DecidablePred (fun c : PartialBraidChain n k ↦ c.MatchesPrefix σ hk) :=
    Classical.decPred _
  change c ∈ univ.filter (fun c ↦ c.MatchesPrefix σ hk) ↔ c.MatchesPrefix σ hk
  simp

private def snocMerge {n k : ℕ} (σ : BraidPerm n) (hk1 : k + 1 ≤ n)
    (c : PartialBraidChain n k) (hc : c.MatchesPrefix σ (Nat.le_of_succ_le hk1))
    (m : ℕ)
    (hm : m ∈ (Icc 1 (n + 1) \ prefixImage σ (Nat.le_of_succ_le hk1)).filter
      (· < σ.1 ⟨k, hk1⟩)) : PartialBraidChain n (k + 1) :=
  let hk : k ≤ n := Nat.le_of_succ_le hk1
  let sk : ℕ := σ.1 ⟨k, hk1⟩
  have hsk_sdiff := mem_Icc_sdiff_prefixImage σ hk1
  have hsk_Icc : sk ∈ Icc 1 (n + 1) := (mem_sdiff.mp hsk_sdiff).1
  have hmT := mem_filter.mp hm
  have hm_Icc : m ∈ Icc 1 (n + 1) := (mem_sdiff.mp hmT.1).1
  have hPmin : (c.toFun ⟨k, Nat.lt_succ_self k⟩).blockMinSet =
      Icc 1 (n + 1) \ prefixImage σ hk :=
    partialBraidChain_blockMinSet_eq c σ hk hc k le_rfl
  let P := c.toFun ⟨k, Nat.lt_succ_self k⟩
  have hne_parts : P.part sk ≠ P.part m :=
    part_ne_of_mem_blockMinSet_ne P hsk_Icc hm_Icc (hPmin ▸ hsk_sdiff) (hPmin ▸ hmT.1)
      (ne_of_gt hmT.2)
  have hcov : P ⋖ P.mergeParts (P.part_mem.mpr hsk_Icc) (P.part_mem.mpr hm_Icc) :=
    Finpartition.covBy_iff_exists_mergeParts.mpr
      ⟨P.part sk, P.part m, P.part_mem.mpr hsk_Icc, P.part_mem.mpr hm_Icc, hne_parts, rfl⟩
  snocPartialChain c (P.mergeParts (P.part_mem.mpr hsk_Icc) (P.part_mem.mpr hm_Icc)) hcov

private lemma snocMerge_castSucc {n k : ℕ} (σ : BraidPerm n) (hk1 : k + 1 ≤ n)
    (c : PartialBraidChain n k) (hc : c.MatchesPrefix σ (Nat.le_of_succ_le hk1))
    (m : ℕ)
    (hm : m ∈ (Icc 1 (n + 1) \ prefixImage σ (Nat.le_of_succ_le hk1)).filter
      (· < σ.1 ⟨k, hk1⟩))
    (i : Fin (k + 2)) (hi : i.1 ≤ k) :
    (snocMerge σ hk1 c hc m hm).toFun i = c.toFun ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  dsimp only [snocMerge]
  exact snocPartialChain_castSucc c _ _ i hi

private lemma snocMerge_last {n k : ℕ} (σ : BraidPerm n) (hk1 : k + 1 ≤ n)
    (c : PartialBraidChain n k) (hc : c.MatchesPrefix σ (Nat.le_of_succ_le hk1))
    (m : ℕ)
    (hm : m ∈ (Icc 1 (n + 1) \ prefixImage σ (Nat.le_of_succ_le hk1)).filter
      (· < σ.1 ⟨k, hk1⟩)) :
    (snocMerge σ hk1 c hc m hm).toFun ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
      (c.toFun ⟨k, Nat.lt_succ_self k⟩).mergeParts
        ((c.toFun ⟨k, Nat.lt_succ_self k⟩).part_mem.mpr
          (mem_sdiff.mp (mem_Icc_sdiff_prefixImage σ hk1)).1)
        ((c.toFun ⟨k, Nat.lt_succ_self k⟩).part_mem.mpr
          (mem_sdiff.mp (mem_filter.mp hm).1).1) := by
  dsimp only [snocMerge]
  exact snocPartialChain_last c _ _

private lemma matchingPartialChains_card (n : ℕ) (σ : BraidPerm n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      #(matchingPartialChains n k σ hk) = ∏ j : Fin k, (invSeq σ).1 ⟨j.1, j.2.trans_le hk⟩
  | 0, hk => by
    let c₀ : PartialBraidChain n 0 := ⟨fun _ ↦ ⊥, rfl, fun i ↦ Fin.elim0 i⟩
    have huniq : matchingPartialChains n 0 σ hk = {c₀} := by
      ext c
      rw [mem_matchingPartialChains_iff, mem_singleton]
      constructor
      · intro _
        refine PartialBraidChain.ext (funext fun i ↦ ?_)
        have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2))
        rw [hi, c.apply_zero]
      · rintro rfl i
        exact Fin.elim0 i
    rw [huniq, card_singleton, Fin.prod_univ_zero]
  | k + 1, hk1 => by
    have hk : k ≤ n := Nat.le_of_succ_le hk1
    let sk : ℕ := σ.1 ⟨k, hk1⟩
    let T : Finset ℕ := (Icc 1 (n + 1) \ prefixImage σ hk).filter (· < sk)
    have hsk_sdiff := mem_Icc_sdiff_prefixImage σ hk1
    have hsk_Icc : sk ∈ Icc 1 (n + 1) := (mem_sdiff.mp hsk_sdiff).1
    have hcard_bij : #(matchingPartialChains n (k + 1) σ hk1) =
        #(matchingPartialChains n k σ hk ×ˢ T) := by
      symm
      refine Finset.card_bij
        (fun p hp ↦
          snocMerge σ hk1 p.1 (mem_matchingPartialChains_iff.mp (mem_product.mp hp).1)
            p.2 (mem_product.mp hp).2)
        ?_ ?_ ?_
      · intro p hp
        rw [mem_matchingPartialChains_iff]
        have hpc := mem_matchingPartialChains_iff.mp (mem_product.mp hp).1
        have hm_prod : p.2 ∈ T := (mem_product.mp hp).2
        have hmT := mem_filter.mp hm_prod
        have hm_Icc : p.2 ∈ Icc 1 (n + 1) := (mem_sdiff.mp hmT.1).1
        have hPmin : (p.1.toFun ⟨k, Nat.lt_succ_self k⟩).blockMinSet =
            Icc 1 (n + 1) \ prefixImage σ hk :=
          partialBraidChain_blockMinSet_eq p.1 σ hk hpc k le_rfl
        set P := p.1.toFun ⟨k, Nat.lt_succ_self k⟩
        intro i
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hlt | heq
        · have he₁ := snocMerge_castSucc σ hk1 p.1 hpc p.2 hm_prod i.castSucc hlt.le
          have he₂ := snocMerge_castSucc σ hk1 p.1 hpc p.2 hm_prod i.succ hlt
          exact (edgeLabel_eq_of_eq (braidMaxOfMinLabel n) he₁ he₂ _ _).trans (hpc ⟨i.1, hlt⟩)
        · have he₁ :
              (snocMerge σ hk1 p.1 hpc p.2 hm_prod).toFun i.castSucc = P := by
            rw [snocMerge_castSucc σ hk1 p.1 hpc p.2 hm_prod i.castSucc heq.le]
            exact congrArg p.1.toFun (Fin.ext heq)
          have hsucc_eq : i.succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
            Fin.ext (by change i.1 + 1 = k + 1; omega)
          have he₂ : (snocMerge σ hk1 p.1 hpc p.2 hm_prod).toFun i.succ =
              P.mergeParts (P.part_mem.mpr hsk_Icc) (P.part_mem.mpr hm_Icc) := by
            rw [hsucc_eq, snocMerge_last σ hk1 p.1 hpc p.2 hm_prod]
          have hcov' : P ⋖ P.mergeParts (P.part_mem.mpr hsk_Icc) (P.part_mem.mpr hm_Icc) :=
            Finpartition.covBy_iff_exists_mergeParts.mpr
              ⟨P.part sk, P.part p.2, P.part_mem.mpr hsk_Icc, P.part_mem.mpr hm_Icc,
                part_ne_of_mem_blockMinSet_ne P hsk_Icc hm_Icc (hPmin ▸ hsk_sdiff)
                  (hPmin ▸ hmT.1) (ne_of_gt hmT.2), rfl⟩
          have hlab' := label_mergeParts_of_mem_blockMinSet P hsk_Icc hm_Icc
            (hPmin ▸ hsk_sdiff) (hPmin ▸ hmT.1) hmT.2 hcov'
          have hidx : (⟨i.1, i.2.trans_le hk1⟩ : Fin n) = ⟨k, hk1⟩ := Fin.ext heq
          rw [edgeLabel_eq_of_eq (braidMaxOfMinLabel n) he₁ he₂ _ hcov', hlab', hidx]
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hpc₁ := mem_matchingPartialChains_iff.mp (mem_product.mp hp₁).1
        have hpc₂ := mem_matchingPartialChains_iff.mp (mem_product.mp hp₂).1
        have hm₁_prod : p₁.2 ∈ T := (mem_product.mp hp₁).2
        have hm₂_prod : p₂.2 ∈ T := (mem_product.mp hp₂).2
        have hc_eq : p₁.1 = p₂.1 := by
          refine PartialBraidChain.ext (funext fun i ↦ ?_)
          have hv := congrArg (fun c ↦ c.toFun i.castSucc) hEq
          have hi : i.castSucc.1 ≤ k := Nat.lt_succ_iff.mp i.2
          rwa [snocMerge_castSucc σ hk1 p₁.1 hpc₁ p₁.2 hm₁_prod _ hi,
            snocMerge_castSucc σ hk1 p₂.1 hpc₂ p₂.2 hm₂_prod _ hi] at hv
        have hm₁ := mem_filter.mp hm₁_prod
        have hm₂ := mem_filter.mp hm₂_prod
        have hm₁_Icc : p₁.2 ∈ Icc 1 (n + 1) := (mem_sdiff.mp hm₁.1).1
        have hm₂_Icc : p₂.2 ∈ Icc 1 (n + 1) := (mem_sdiff.mp hm₂.1).1
        have hP₁_min := partialBraidChain_blockMinSet_eq p₁.1 σ hk hpc₁ k le_rfl
        have hP₂_min := partialBraidChain_blockMinSet_eq p₂.1 σ hk hpc₂ k le_rfl
        set P₁ := p₁.1.toFun ⟨k, Nat.lt_succ_self k⟩
        set P₂ := p₂.1.toFun ⟨k, Nat.lt_succ_self k⟩
        set Q₁ := P₁.mergeParts (P₁.part_mem.mpr hsk_Icc) (P₁.part_mem.mpr hm₁_Icc)
        set Q₂ := P₂.mergeParts (P₂.part_mem.mpr hsk_Icc) (P₂.part_mem.mpr hm₂_Icc)
        have hQ_eq : Q₁ = Q₂ := by
          have hv := congrArg (fun c ↦ c.toFun ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) hEq
          rwa [snocMerge_last σ hk1 p₁.1 hpc₁ p₁.2 hm₁_prod,
            snocMerge_last σ hk1 p₂.1 hpc₂ p₂.2 hm₂_prod] at hv
        have hmin₁ := blockMin_mergeParts_of_mem_blockMinSet P₁ hsk_Icc hm₁_Icc
          (hP₁_min ▸ hsk_sdiff) (hP₁_min ▸ hm₁.1) hm₁.2
        have hmin₂ := blockMin_mergeParts_of_mem_blockMinSet P₂ hsk_Icc hm₂_Icc
          (hP₂_min ▸ hsk_sdiff) (hP₂_min ▸ hm₂.1) hm₂.2
        have hm_eq : p₁.2 = p₂.2 := hmin₁.symm.trans
          ((congrArg (fun R : BraidPartitionLattice n ↦
            R.blockMin ⟨R.part sk, R.part_mem.mpr hsk_Icc⟩) hQ_eq).trans hmin₂)
        exact Prod.ext hc_eq hm_eq
      · intro c' hc'
        have hc'_match := mem_matchingPartialChains_iff.mp hc'
        let c := initPartialChain c'
        have hc_match : c.MatchesPrefix σ hk := fun i ↦ hc'_match i.castSucc
        have hPmin := partialBraidChain_blockMinSet_eq c σ hk hc_match k le_rfl
        set P := c.toFun ⟨k, Nat.lt_succ_self k⟩
        set Q := c'.toFun ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
        have hcov : P ⋖ Q := c'.covBy ⟨k, Nat.lt_succ_self k⟩
        have hlab : braidMaxOfMinLabel n hcov = sk := hc'_match ⟨k, Nat.lt_succ_self k⟩
        obtain ⟨I, J, hI, hJ, hIJ, hQ⟩ := Finpartition.covBy_iff_exists_mergeParts.mp hcov
        have hmax : sk = max (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) :=
          hlab ▸ braidMaxOfMinLabel_eq_max hcov hI hJ hIJ hQ
        have hne_min : P.blockMin ⟨I, hI⟩ ≠ P.blockMin ⟨J, hJ⟩ :=
          Finpartition.blockMin_ne_of_ne P hI hJ hIJ
        have hbranch : ∀ (I' J' : Finset ℕ) (hI' : I' ∈ P.parts) (hJ' : J' ∈ P.parts),
            Q = P.mergeParts hI' hJ' →
            P.blockMin ⟨I', hI'⟩ = sk → P.blockMin ⟨J', hJ'⟩ < sk →
            ∃ m : ℕ, ∃ hmT : m ∈ T,
              Q = P.mergeParts (P.part_mem.mpr hsk_Icc)
                (P.part_mem.mpr (mem_sdiff.mp (mem_filter.mp hmT).1).1) := by
          intro I' J' hI' hJ' hQ' ha hb
          let m := P.blockMin ⟨J', hJ'⟩
          have hm_P : m ∈ P.blockMinSet :=
            _root_.Finpartition.mem_blockMinSet_iff.mpr ⟨⟨J', hJ'⟩, rfl⟩
          have hmT : m ∈ T := mem_filter.mpr ⟨hPmin ▸ hm_P, hb⟩
          have hm_Icc : m ∈ Icc 1 (n + 1) := (mem_sdiff.mp (mem_filter.mp hmT).1).1
          have hI'_eq : I' = P.part sk :=
            (P.part_eq_of_mem hI' (ha ▸ _root_.Finpartition.blockMin_mem P ⟨I', hI'⟩)).symm
          have hJ'_eq : J' = P.part m :=
            (P.part_eq_of_mem hJ' (_root_.Finpartition.blockMin_mem P ⟨J', hJ'⟩)).symm
          refine ⟨m, hmT, ?_⟩
          rw [hQ']
          ext K
          simp only [_root_.Finpartition.parts_mergeParts, hI'_eq, hJ'_eq]
        obtain ⟨m, hmT, hQ_eq⟩ : ∃ m : ℕ, ∃ hmT : m ∈ T,
            Q = P.mergeParts (P.part_mem.mpr hsk_Icc)
              (P.part_mem.mpr (mem_sdiff.mp (mem_filter.mp hmT).1).1) := by
          rcases lt_trichotomy (P.blockMin ⟨I, hI⟩) (P.blockMin ⟨J, hJ⟩) with hlt | heq | hgt
          · exact hbranch J I hJ hI ((Finpartition.mergeParts_comm P hI hJ).symm ▸ hQ)
              (hmax.trans (max_eq_right hlt.le)).symm
              ((hmax.trans (max_eq_right hlt.le)).symm ▸ hlt)
          · exact absurd heq hne_min
          · exact hbranch I J hI hJ hQ (hmax.trans (max_eq_left hgt.le)).symm
              ((hmax.trans (max_eq_left hgt.le)).symm ▸ hgt)
        refine ⟨(c, m), mem_product.mpr ⟨mem_matchingPartialChains_iff.mpr hc_match, hmT⟩, ?_⟩
        refine PartialBraidChain.ext (funext fun ⟨i, hi⟩ ↦ ?_)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · rw [snocMerge_castSucc σ hk1 c hc_match m hmT ⟨i, hi⟩ (Nat.le_of_lt_succ hlt)]
          rfl
        · have hidx : (⟨i, hi⟩ : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext heq
          rw [hidx, snocMerge_last σ hk1 c hc_match m hmT]
          exact hQ_eq.symm
    have hprod : ∏ j : Fin (k + 1), (invSeq σ).1 ⟨j.1, j.2.trans_le hk1⟩ =
        (∏ j : Fin k, (invSeq σ).1 ⟨j.1, j.2.trans_le hk⟩) * (invSeq σ).1 ⟨k, hk1⟩ := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hcard_bij, card_product, matchingPartialChains_card n σ k hk,
      stepMinSet_card_eq_invSeq σ hk1, hprod]

private lemma partialBraidChain_grade_apply {n k : ℕ} (c : PartialBraidChain n k) :
    ∀ (i : ℕ) (hi : i ≤ k), grade ℕ (c.toFun ⟨i, Nat.lt_succ_of_le hi⟩) = i
  | 0, hi => by
    have hc0 : c.toFun ⟨0, Nat.lt_succ_of_le hi⟩ = ⊥ := c.apply_zero
    rw [hc0]
    exact (grade_finpartition_eq _).trans ((relRank_finpartition _).symm.trans relRank_bot)
  | m + 1, hi => by
    have ih := partialBraidChain_grade_apply c m (Nat.le_of_succ_le hi)
    have hcov : c.toFun ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ ⋖
        c.toFun ⟨m + 1, Nat.lt_succ_of_le hi⟩ := c.covBy ⟨m, hi⟩
    have hg := Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) hcov)
    omega

private lemma partialBraidChain_top {n : ℕ} (c : PartialBraidChain n n) :
    c.toFun ⟨n, Nat.lt_succ_self n⟩ = ⊤ := by
  have hgn := partialBraidChain_grade_apply c n le_rfl
  have hgb : grade ℕ (⊥ : BraidPartitionLattice n) = 0 :=
    (grade_finpartition_eq _).trans ((relRank_finpartition _).symm.trans relRank_bot)
  have htot : grade ℕ (⊤ : BraidPartitionLattice n) -
      grade ℕ (⊥ : BraidPartitionLattice n) = n := totalRank_braidPartitionLattice n
  exact eq_of_le_of_grade_eq le_top (by omega)

private def partialChainToMaxChain {n : ℕ} (c : PartialBraidChain n n) :
    MaxChain (BraidPartitionLattice n) :=
  have ht : grade ℕ (⊤ : BraidPartitionLattice n) -
      grade ℕ (⊥ : BraidPartitionLattice n) = n := totalRank_braidPartitionLattice n
  ⟨fun i ↦ c.toFun (i.cast (congrArg (· + 1) ht)),
   by
     have h0 : ((0 : Fin (grade ℕ (⊤ : BraidPartitionLattice n) -
         grade ℕ (⊥ : BraidPartitionLattice n) + 1)).cast (congrArg (· + 1) ht)) = 0 :=
       Fin.ext (by rw [Fin.val_cast, Fin.val_zero, Fin.val_zero])
     exact (congrArg c.toFun h0).trans c.apply_zero,
   by
     have hlast : (⟨grade ℕ (⊤ : BraidPartitionLattice n) -
         grade ℕ (⊥ : BraidPartitionLattice n), Nat.lt_succ_self _⟩ :
         Fin (grade ℕ (⊤ : BraidPartitionLattice n) -
           grade ℕ (⊥ : BraidPartitionLattice n) + 1)).cast (congrArg (· + 1) ht) =
         ⟨n, Nat.lt_succ_self n⟩ :=
       Fin.ext (by rw [Fin.val_cast]; exact ht)
     exact (congrArg c.toFun hlast).trans (partialBraidChain_top c),
   fun i ↦ by
     have h1 : i.castSucc.cast (congrArg (· + 1) ht) = (i.cast ht).castSucc :=
       Fin.ext (by rw [Fin.val_cast, Fin.val_castSucc, Fin.val_castSucc, Fin.val_cast])
     have h2 : i.succ.cast (congrArg (· + 1) ht) = (i.cast ht).succ :=
       Fin.ext (by rw [Fin.val_cast, Fin.val_succ, Fin.val_succ, Fin.val_cast])
     exact Eq.mp (congrArg₂ (· ⋖ ·) (congrArg c.toFun h1.symm) (congrArg c.toFun h2.symm))
       (c.covBy (i.cast ht))⟩

private lemma partialChainToMaxChain_apply {n : ℕ} (c : PartialBraidChain n n)
    (ht : grade ℕ (⊤ : BraidPartitionLattice n) - grade ℕ (⊥ : BraidPartitionLattice n) = n)
    (i : Fin (grade ℕ (⊤ : BraidPartitionLattice n) - grade ℕ (⊥ : BraidPartitionLattice n) + 1)) :
    (partialChainToMaxChain c).1 i = c.toFun (i.cast (congrArg (· + 1) ht)) :=
  rfl

/-- For any `n : ℕ` and any permutation `σ : BraidPerm n` of `{2, ..., n + 1}`, the number of
maximal chains `F` in `BraidPartitionLattice n` whose `braidMaxOfMinLabel` sequence
`F.braidPerm` equals `σ` is the product of the entries of the inversion sequence `invSeq σ`. -/
theorem card_maxChain_braidPerm_eq (n : ℕ) (σ : BraidPerm n)
    [Fintype (MaxChain (BraidPartitionLattice n))] :
    #(univ.filter fun F : MaxChain (BraidPartitionLattice n) ↦ F.braidPerm = σ) =
      ∏ i : Fin n, (invSeq σ).1 i := by
  have ht : grade ℕ (⊤ : BraidPartitionLattice n) -
      grade ℕ (⊥ : BraidPartitionLattice n) = n := totalRank_braidPartitionLattice n
  have hbij : #(matchingPartialChains n n σ le_rfl) =
      #(univ.filter fun F : MaxChain (BraidPartitionLattice n) ↦ F.braidPerm = σ) := by
    refine Finset.card_bij (fun c _ ↦ partialChainToMaxChain c) ?_ ?_ ?_
    · intro c hc
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      apply BraidPerm.ext
      intro j
      rw [MaxChain.braidPerm_apply, IntervalMaxChain.edgeLabel_def]
      have hpc := mem_matchingPartialChains_iff.mp hc
      let i : Fin (grade ℕ (⊤ : BraidPartitionLattice n) -
          grade ℕ (⊥ : BraidPartitionLattice n)) := ⟨j.1, Nat.lt_of_lt_of_eq j.2 ht.symm⟩
      have h1 : (partialChainToMaxChain c).1 i.castSucc = c.toFun j.castSucc :=
        (partialChainToMaxChain_apply c ht i.castSucc).trans
          (congrArg c.toFun (Fin.ext (by rw [Fin.val_cast, Fin.val_castSucc]; rfl)))
      have h2 : (partialChainToMaxChain c).1 i.succ = c.toFun j.succ :=
        (partialChainToMaxChain_apply c ht i.succ).trans
          (congrArg c.toFun (Fin.ext (by rw [Fin.val_cast, Fin.val_succ]; rfl)))
      exact (edgeLabel_eq_of_eq (braidMaxOfMinLabel n) h1 h2 _ _).trans (hpc j)
    · intro c₁ _ c₂ _ hEq
      refine PartialBraidChain.ext (funext fun j ↦ ?_)
      have hv := congrArg
        (fun F : MaxChain (BraidPartitionLattice n) ↦ F.1 (j.cast (congrArg (· + 1) ht.symm)))
        hEq
      rw [partialChainToMaxChain_apply c₁ ht, partialChainToMaxChain_apply c₂ ht] at hv
      have hj : (j.cast (congrArg (· + 1) ht.symm)).cast (congrArg (· + 1) ht) = j :=
        Fin.ext (by rw [Fin.val_cast, Fin.val_cast])
      exact (congrArg c₁.toFun hj.symm).trans (hv.trans (congrArg c₂.toFun hj))
    · intro F hF
      have hperm := (mem_filter.mp hF).2
      let c : PartialBraidChain n n :=
        ⟨fun j ↦ F.1 (j.cast (congrArg (· + 1) ht.symm)),
         by
           have h0 : (0 : Fin (n + 1)).cast (congrArg (· + 1) ht.symm) = 0 :=
             Fin.ext (by rw [Fin.val_cast, Fin.val_zero, Fin.val_zero])
           exact (congrArg F.1 h0).trans F.apply_zero,
         fun j ↦ by
           have h1 : (j.castSucc.cast (congrArg (· + 1) ht.symm)) =
               (j.cast ht.symm).castSucc :=
             Fin.ext (by rw [Fin.val_cast, Fin.val_castSucc, Fin.val_castSucc, Fin.val_cast])
           have h2 : (j.succ.cast (congrArg (· + 1) ht.symm)) = (j.cast ht.symm).succ :=
             Fin.ext (by rw [Fin.val_cast, Fin.val_succ, Fin.val_succ, Fin.val_cast])
           exact Eq.mp (congrArg₂ (· ⋖ ·) (congrArg F.1 h1.symm) (congrArg F.1 h2.symm))
             (F.covBy (j.cast ht.symm))⟩
      have hc_match : c.MatchesPrefix σ le_rfl := fun j ↦ by
        have hstep : braidMaxOfMinLabel n (c.covBy j) = F.braidPerm.1 j := by
          rw [MaxChain.braidPerm_apply, IntervalMaxChain.edgeLabel_def]
        rw [hstep, hperm]
      refine ⟨c, mem_matchingPartialChains_iff.mpr hc_match, ?_⟩
      refine IntervalMaxChain.ext (funext fun i ↦ ?_)
      rw [partialChainToMaxChain_apply c ht]
      exact congrArg F.1 (Fin.ext (by rw [Fin.val_cast, Fin.val_cast]))
  rw [← hbij, matchingPartialChains_card n σ n le_rfl]

/-- Classical `Set.ncard` count of maximal chains in `BraidPartitionLattice n` with prescribed
edge-label permutation `σ`, without a `Fintype` instance argument. -/
theorem ncard_maxChain_braidPerm_eq (n : ℕ) (σ : BraidPerm n) :
    {F : MaxChain (BraidPartitionLattice n) | F.braidPerm = σ}.ncard =
      ∏ i : Fin n, (invSeq σ).1 i := by
  classical
  let _ : Fintype (MaxChain (BraidPartitionLattice n)) := Fintype.ofFinite _
  rw [← card_maxChain_braidPerm_eq n σ, ← Set.ncard_coe_finset]
  congr 1
  ext F
  simp

end CountingMaxChains

end Papers.arxiv_2406_18932
