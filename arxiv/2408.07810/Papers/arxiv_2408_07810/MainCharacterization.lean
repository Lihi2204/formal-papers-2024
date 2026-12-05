module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Threshold
public import Papers.arxiv_2408_07810.BlockDecomposition
public import Papers.arxiv_2408_07810.GapAndColoopShifts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_07810.MainCharacterizationNonThreshold
import Papers.arxiv_2408_07810.ShiftedCircuits
import Papers.arxiv_2408_07810.UniformAsummability

/-!
# Main Characterization of Threshold Matroids and Two-Trade Equivalence

Formalizes the constructive thresholdness proofs and the two main characterizations from Section 1
and Section 5 of Ethan Partida, *Shifted and threshold matroids* (`arXiv:2408.07810v2`,
`submission.tex`, L110–131, L543–555, L638–742), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.thrm_two_blocks_isThreshold`
- `Papers.arxiv_2408_07810.prop_threeBlocks_midBlock_one_isThreshold`
- `Papers.arxiv_2408_07810.cor_threeBlocks_midGap_one_isThreshold` (L720–727)
- `Papers.arxiv_2408_07810.thrm_threeBlocks_midBlock_or_midGap_one_isThreshold`,
  `Papers.arxiv_2408_07810.thrm_threeBlocks_threshold_iff`
- `Papers.arxiv_2408_07810.coloopless_lowerSchubertMatroid_isThreshold_iff`
- `Papers.arxiv_2408_07810.main_characterization`,
  `Papers.arxiv_2408_07810.main_characterization_iff`
- `Papers.arxiv_2408_07810.threshold_iff_twoUniformAsummable`,
  `Papers.arxiv_2408_07810.threshold_iff_set_two_trade`,
  `Papers.arxiv_2408_07810.threshold_iff_two_trade`
-/

public section

namespace Papers.arxiv_2408_07810

open Matroid

/-! ### Shared List, Block, and Monotone-Weight Helpers -/

private lemma blocks_eq_one {n : ℕ} {T : Finset (Fin n)} (h : (blocks T).length = 1) :
    blocks T = [(blocks T)[0]'(by omega)] :=
  List.ext_getElem (by simpa using h) fun i hi _ ↦ by
    have : i = 0 := by omega
    subst this; rfl

private lemma blocks_eq_two {n : ℕ} {T : Finset (Fin n)} (h : (blocks T).length = 2) :
    blocks T = [(blocks T)[0]'(by omega), (blocks T)[1]'(by omega)] :=
  List.ext_getElem (by simpa using h) fun i hi _ ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

private lemma blocks_eq_three {n : ℕ} {T : Finset (Fin n)} (h : (blocks T).length = 3) :
    blocks T =
      [(blocks T)[0]'(by omega), (blocks T)[1]'(by omega), (blocks T)[2]'(by omega)] :=
  List.ext_getElem (by simpa using h) fun i hi _ ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl

private lemma getElem_gaps_nonempty {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r < (gaps T).length) : ((gaps T)[r]'hr).Nonempty := by
  let B := (gaps T)[r]'hr
  have hmem : B ∈ gaps T := List.getElem_mem hr
  rw [gaps_def] at hmem
  exact nonempty_of_mem_blocks hmem

private lemma sum_le_of_galeLe_of_antitone {n : ℕ} {B T : Finset (Fin n)} {w : Fin n → ℝ}
    (hw : Antitone w) (hBT : B.GaleLe T) : ∑ t ∈ T, w t ≤ ∑ b ∈ B, w b := by
  have hcard : B.card = T.card := hBT.card_eq
  have hsum_eq : ∀ {S : Finset (Fin n)} {k : ℕ} (hk : S.card = k),
      ∑ x ∈ S, w x = ∑ i : Fin k, w (S.orderEmbOfFin hk i) := fun {S k} hk ↦ by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S hk]
    rw [Finset.sum_image fun i _ j _ h ↦ (S.orderEmbOfFin hk).injective h]
  rw [hsum_eq hcard, hsum_eq rfl]
  exact Finset.sum_le_sum fun i _ ↦ hw (((Finset.galeLe_iff_orderEmbOfFin hcard rfl).mp hBT) i)

private lemma getElem_of_eq_lists {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) {i : ℕ}
    (hi₁ : i < L₁.length) (hi₂ : i < L₂.length) : L₁[i]'hi₁ = L₂[i]'hi₂ := by
  subst h; rfl

private lemma delete_loops_isBase_iff_local {α : Type*} {M : Matroid α} {L B : Set α}
    (hL : ∀ e ∈ L, M.IsLoop e) : (M ＼ L).IsBase B ↔ M.IsBase B ∧ Disjoint B L := by
  rw [Matroid.delete_isBase_iff]
  refine ⟨fun hB ↦ ?_, fun ⟨hB, hdisj⟩ ↦ ?_⟩
  · have hsub : B ⊆ M.E \ L := hB.subset
    refine ⟨?_, Set.disjoint_sdiff_left.mono_left hsub⟩
    rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨hB.indep, fun I hI hBI ↦ hB.eq_of_subset_indep hI hBI (Set.subset_sdiff.mpr
      ⟨hI.subset_ground, Set.disjoint_left.mpr fun e heI heL ↦
        (hL e heL).not_indep_of_mem heI hI⟩)⟩
  · refine hB.indep.isBasis_of_subset_of_subset_closure
      (Set.subset_sdiff.mpr ⟨hB.subset_ground, hdisj⟩) ?_
    rw [hB.closure_eq]; exact Set.sdiff_subset

private lemma card_Ioc_fin_eq {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    (Finset.Ioc a b).card = b.val - a.val := by
  have hsum : (Finset.Icc a b).card = (Finset.Ioc a b).card + 1 := by
    have heq : Finset.Icc a b = insert a (Finset.Ioc a b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      exact ⟨fun ⟨hax, hxb⟩ ↦ (eq_or_lt_of_le hax).elim (fun h ↦ Or.inl h.symm)
          (fun h ↦ Or.inr ⟨h, hxb⟩),
        by rintro (rfl | ⟨hax, hxb⟩); exacts [⟨le_rfl, hab⟩, ⟨hax.le, hxb⟩]⟩
    rw [heq, Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_Ioc.mp h).1.ne rfl)]
  rw [Fin.card_Icc] at hsum
  have := Fin.le_def.mp hab; omega

private lemma filter_le_Icc_of_lt {n : ℕ} {a b z : Fin n} (hz : z < b) :
    (Finset.Icc a b).filter (· ≤ z) = Finset.Icc a z := by
  ext y; simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hz.le⟩, h2⟩⟩

private lemma neZero_of_finset_nonempty {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty) :
    NeZero n := ⟨(Nat.zero_lt_of_lt hT.choose.isLt).ne'⟩

private lemma zero_notMem_of_iso_contract_coloops {α : Type*} {M : Matroid α} {n : ℕ} [NeZero n]
    {T : Finset (Fin n)} (hTiso : (M ／ M.coloops).IsIso (Matroid.lowerSchubertMatroid T)) :
    (0 : Fin n) ∉ T := by
  intro h0; obtain ⟨e⟩ := hTiso
  have hcol_M : (M ／ M.coloops).coloops = ∅ := by
    rw [Matroid.contract_coloops_eq, Set.sdiff_self]
  have hcol_T := e.image_coloops
  rw [hcol_M, e.image_empty, Matroid.lowerSchubertMatroid_coloops_eq] at hcol_T
  have h0_mem : (0 : Fin n) ∈ (FlaggedWeyl.initialPrefixFinset T : Set (Fin n)) := by
    rw [Finset.mem_coe, FlaggedWeyl.mem_initialPrefixFinset_iff]
    exact fun k hk ↦ (le_antisymm hk (Fin.zero_le k)) ▸ h0
  rw [← hcol_T] at h0_mem; exact Set.notMem_empty 0 h0_mem

/-! ### Case (ii): At Most Two Blocks -/

private lemma one_block_galeLe_iff {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (hlen : (blocks T).length = 1) (B : Finset (Fin n)) :
    B.GaleLe T ↔ (∀ b ∈ B, b ≤ T.max' hT) ∧ B.card = T.card := by
  have hBT : T = (blocks T)[0]'(by omega) := by
    have h1 := foldr_union_blocks T; rw [blocks_eq_one hlen] at h1; simpa using h1.symm
  have hT_cont : IsContiguousFinset T := hBT ▸ getElem_blocks_isContiguousFinset 0 (by omega)
  let x₁ := T.min' hT; let t₀ := T.max' hT
  have hT_Icc : T = Finset.Icc x₁ t₀ := hT_cont.eq_Icc_min'_max' hT
  have hT_card : T.card = t₀.val + 1 - x₁.val := hT_cont.card_eq hT
  have hx1_le : x₁.val ≤ t₀.val := Fin.le_def.mp (Finset.min'_le T t₀ (Finset.max'_mem T hT))
  constructor
  · intro hBT
    refine ⟨fun b hb ↦ ?_, hBT.card_eq⟩
    have hflt := ((Finset.galeLe_iff_card_filter_le B T).mp hBT).2 t₀
    have hTall : T.filter (· ≤ t₀) = T := Finset.filter_true_of_mem fun t ht ↦ Finset.le_max' T t ht
    rw [hTall, ← hBT.card_eq] at hflt
    have hBall := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ≤ t₀) B) hflt
    have hb' : b ∈ B.filter (· ≤ t₀) := by rw [hBall]; exact hb
    exact (Finset.mem_filter.mp hb').2
  · rintro ⟨hle, hcard⟩
    rw [Finset.galeLe_iff_card_filter_le]; refine ⟨hcard, fun z ↦ ?_⟩
    rcases lt_or_ge z x₁ with hzx | hxz
    · have hTe : T.filter (· ≤ z) = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht htz ↦
        not_le_of_gt hzx ((Finset.min'_le T t ht).trans htz)
      rw [hTe, Finset.card_empty]; exact Nat.zero_le _
    · rcases le_or_gt t₀ z with htz | hzt
      · rw [Finset.filter_true_of_mem fun b hb ↦ (hle b hb).trans htz, hcard]
        exact Finset.card_filter_le _ _
      · have hTflt : (T.filter (· ≤ z)).card = z.val + 1 - x₁.val := by
          rw [hT_Icc, filter_le_Icc_of_lt hzt, Fin.card_Icc]
        have hBsplit : (B.filter (· ≤ z)).card + (B.filter (z < ·)).card = B.card := by
          simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := B) (p := (· ≤ z))
        have hBle : (B.filter (z < ·)).card ≤ t₀.val - z.val :=
          (Finset.card_le_card fun b hb ↦ Finset.mem_Ioc.mpr
            ⟨(Finset.mem_filter.mp hb).2, hle b (Finset.mem_filter.mp hb).1⟩).trans_eq
            (card_Ioc_fin_eq z t₀ hzt.le)
        have hxz' := Fin.le_def.mp hxz; have hzt' := Fin.lt_def.mp hzt; omega

private lemma one_block_isThreshold {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (hlen : (blocks T).length = 1) : (Matroid.lowerSchubertMatroid T).IsThreshold := by
  let M := Matroid.lowerSchubertMatroid T; let t₀ := T.max' hT
  let L : Set (Fin n) := {s : Fin n | t₀ < s}; let E₀ : Set (Fin n) := {x : Fin n | x ≤ t₀}
  have hL_loop : ∀ s ∈ L, M.IsLoop s := fun s hs ↦
    (Matroid.lowerSchubertMatroid_isLoop_iff T s).mpr
      (Or.inr fun t ht ↦ lt_of_le_of_lt (Finset.le_max' T t ht) hs)
  have hEq : M ＼ L = Matroid.unifOn E₀ T.card := by
    have hE : (M ＼ L).E = E₀ := by
      ext x; simp [M, L, E₀, Matroid.delete_ground, Matroid.lowerSchubertMatroid_ground]
    refine Matroid.ext_isBase hE fun B hBE ↦ ?_
    have hBE₀ : B ⊆ E₀ := hE ▸ hBE
    let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
    have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
    have hE₀_eq : E₀ = ((Finset.univ.filter (· ≤ t₀) : Finset (Fin n)) : Set (Fin n)) := by
      ext x; simp [E₀]
    have hTsub : T ⊆ Finset.univ.filter (· ≤ t₀) := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' T t ht⟩
    have hTle : (T.card : ℕ∞) ≤ E₀.encard := by
      rw [hE₀_eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact Finset.card_le_card hTsub
    rw [delete_loops_isBase_iff_local hL_loop, Matroid.unifOn_isBase_iff_of_le hTle, ← hBf,
      Matroid.lowerSchubertMatroid_isBase_coe_iff, one_block_galeLe_iff hT hlen Bf,
      Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
    refine ⟨fun ⟨⟨_, hcard⟩, _⟩ ↦ ⟨hBf ▸ hBE₀, hcard⟩, fun ⟨hBsub, hcard⟩ ↦ ?_⟩
    have hle' : ∀ b ∈ Bf, b ≤ t₀ := fun b hb ↦ hBsub (hBf ▸ Finset.mem_coe.mpr hb)
    exact ⟨⟨hle', hcard⟩, Set.disjoint_left.mpr fun b hb hbL ↦
      not_le_of_gt hbL (hle' b (Finset.mem_coe.mp hb))⟩
  have hTle_ncard : T.card ≤ E₀.ncard := by
    have hE₀_eq : E₀ = ((Finset.univ.filter (· ≤ t₀) : Finset (Fin n)) : Set (Fin n)) := by
      ext x; simp [E₀]
    rw [hE₀_eq, Set.ncard_coe_finset]
    exact Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.le_max' T t ht⟩
  have hunif : (M ＼ L).IsThreshold :=
    hEq ▸ Matroid.isThreshold_unifOn (Set.toFinite E₀) hT.card_pos hTle_ncard
  have _ : M.Finite := Matroid.finite_of_isShifted (Matroid.isShifted_lowerSchubertMatroid T)
  exact (Matroid.isThreshold_delete_loops_iff hL_loop).mp hunif

private lemma two_blocks_galeLe_iff {n : ℕ} {T : Finset (Fin n)} (hlen : (blocks T).length = 2)
    {A : Finset (Fin n)} (hA : A.card = T.card) :
    A.GaleLe T ↔
      (∀ a ∈ A, a ≤ ((blocks T)[1]'(by omega)).max' (getElem_blocks_nonempty 1 (by omega))) ∧
        ((blocks T)[0]'(by omega)).card ≤
          (A.filter (· ≤ ((blocks T)[0]'(by omega)).max'
            (getElem_blocks_nonempty 0 (by omega)))).card := by
  have hB0 := getElem_blocks_nonempty 0 (by omega : 0 < (blocks T).length)
  have hB1 := getElem_blocks_nonempty 1 (by omega : 1 < (blocks T).length)
  let B₀ := (blocks T)[0]'(by omega); let B₁ := (blocks T)[1]'(by omega)
  let t₁ := B₀.max' hB0; let t₂ := B₁.max' hB1; let l₁ := B₀.card
  let x₁ := B₀.min' hB0; let x₂ := B₁.min' hB1
  change A.GaleLe T ↔ (∀ a ∈ A, a ≤ t₂) ∧ l₁ ≤ (A.filter (· ≤ t₁)).card
  have hT_eq : T = B₀ ∪ B₁ := by
    have h1 := foldr_union_blocks T; rw [blocks_eq_two hlen] at h1; simpa [B₀, B₁] using h1.symm
  have hdisj : Disjoint B₀ B₁ := by
    have hpw := pairwise_disjoint_blocks T; rw [blocks_eq_two hlen] at hpw
    exact (List.pairwise_cons.mp hpw).1 _ List.mem_cons_self
  have hB0_Icc : B₀ = Finset.Icc x₁ t₁ :=
    (getElem_blocks_isContiguousFinset 0 (by omega)).eq_Icc_min'_max'
  have hB1_Icc : B₁ = Finset.Icc x₂ t₂ :=
    (getElem_blocks_isContiguousFinset 1 (by omega)).eq_Icc_min'_max'
  have hB0_card : l₁ = t₁.val + 1 - x₁.val :=
    (getElem_blocks_isContiguousFinset 0 (by omega)).card_eq hB0
  have hB1_card : B₁.card = t₂.val + 1 - x₂.val :=
    (getElem_blocks_isContiguousFinset 1 (by omega)).card_eq hB1
  have hT_card : T.card = l₁ + B₁.card := by rw [hT_eq, Finset.card_union_of_disjoint hdisj]
  have ht1_x2 : t₁.val + 1 < x₂.val := by
    have h := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := 0) (by omega) hB0 hB1
    simpa only [Nat.zero_add] using h
  have hx1_t1 : x₁.val ≤ t₁.val := Fin.le_def.mp (Finset.min'_le B₀ t₁ (Finset.max'_mem B₀ hB0))
  have hx2_t2 : x₂.val ≤ t₂.val := Fin.le_def.mp (Finset.min'_le B₁ t₂ (Finset.max'_mem B₁ hB1))
  have ht1_le_t2 : t₁ ≤ t₂ := Fin.le_def.mpr (by
    dsimp only [t₁, t₂, x₂, B₀, B₁] at ht1_x2 hx2_t2 ⊢; omega)
  have hB1_gt : ∀ z < x₂, B₁.filter (· ≤ z) = ∅ := fun z hz ↦
    Finset.filter_eq_empty_iff.mpr fun y hy hyz ↦ by
      have := Fin.le_def.mp (Finset.min'_le B₁ y hy); have := Fin.le_def.mp hyz
      have := Fin.lt_def.mp hz; dsimp only [x₂, B₁] at *; omega
  have hT_flt_t1 : T.filter (· ≤ t₁) = B₀ := by
    rw [hT_eq, Finset.filter_union,
      Finset.filter_true_of_mem fun x hx ↦ Finset.le_max' B₀ x hx,
      hB1_gt t₁ (Fin.lt_def.mpr (by dsimp only [t₁, x₂, B₀, B₁] at ht1_x2 ⊢; omega)),
      Finset.union_empty]
  have hT_flt_t2 : T.filter (· ≤ t₂) = T := Finset.filter_true_of_mem fun x hx ↦ by
    rw [hT_eq, Finset.mem_union] at hx
    exact hx.elim (fun h ↦ (Finset.le_max' B₀ x h).trans ht1_le_t2) (Finset.le_max' B₁ x)
  constructor
  · intro hAT; have hflt := (Finset.galeLe_iff_card_filter_le A T).mp hAT
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · have h2 := hflt.2 t₂; rw [hT_flt_t2, ← hA] at h2
      have ha' : a ∈ A.filter (· ≤ t₂) := by
        rw [Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h2]; exact ha
      exact (Finset.mem_filter.mp ha').2
    · have h1 := hflt.2 t₁; rw [hT_flt_t1] at h1; exact h1
  · rintro ⟨hle, hc1⟩; rw [Finset.galeLe_iff_card_filter_le]; refine ⟨hA, fun z ↦ ?_⟩
    rcases lt_or_ge z x₁ with hzx | hxz
    · have hTe : T.filter (· ≤ z) = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht htz ↦ by
        rw [hT_eq, Finset.mem_union] at ht
        rcases ht with ht0 | ht1
        · exact not_le_of_gt hzx ((Finset.min'_le B₀ t ht0).trans htz)
        · have := Fin.le_def.mp (Finset.min'_le B₁ t ht1); have := Fin.lt_def.mp hzx
          have := Fin.le_def.mp htz
          dsimp only [x₁, x₂, t₁, B₀, B₁] at *; omega
      rw [hTe, Finset.card_empty]; exact Nat.zero_le _
    · rcases lt_or_ge z x₂ with hzx2 | hx2z
      · rcases le_or_gt t₁ z with ht1z | hzt1
        · have hTeq : T.filter (· ≤ z) = B₀ := by
            rw [hT_eq, Finset.filter_union,
              Finset.filter_true_of_mem fun y hy ↦ (Finset.le_max' B₀ y hy).trans ht1z,
              hB1_gt z hzx2, Finset.union_empty]
          exact hTeq ▸ hc1.trans (Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans ht1z⟩)
        · have hTflt : (T.filter (· ≤ z)).card = z.val + 1 - x₁.val := by
            rw [hT_eq, Finset.filter_union, hB0_Icc, filter_le_Icc_of_lt hzt1,
              hB1_gt z hzx2, Finset.union_empty, Fin.card_Icc]
          have hAsplit : (A.filter (· ≤ t₁)).card =
              (A.filter (· ≤ z)).card + (A.filter fun a ↦ z < a ∧ a ≤ t₁).card := by
            have hsub : A.filter (· ≤ z) ⊆ A.filter (· ≤ t₁) := fun a ha ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
                (Finset.mem_filter.mp ha).2.trans hzt1.le⟩
            have hsdiff : A.filter (· ≤ t₁) \ A.filter (· ≤ z) =
                A.filter fun a ↦ z < a ∧ a ≤ t₁ := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
              exact ⟨fun ⟨⟨haA, ha1⟩, hn⟩ ↦ ⟨haA, hn haA, ha1⟩,
                fun ⟨haA, hza, ha1⟩ ↦ ⟨⟨haA, ha1⟩, fun _ ↦ hza⟩⟩
            rw [← hsdiff, add_comm, Finset.card_sdiff_add_card_eq_card hsub]
          have hAloc : (A.filter fun a ↦ z < a ∧ a ≤ t₁).card ≤ t₁.val - z.val :=
            (Finset.card_le_card fun a ha ↦ Finset.mem_Ioc.mpr
              (Finset.mem_filter.mp ha).2).trans_eq (card_Ioc_fin_eq z t₁ hzt1.le)
          have hxz' := Fin.le_def.mp hxz; have hzt1' := Fin.lt_def.mp hzt1
          dsimp only [t₁, x₁, B₀] at *; omega
      · rcases le_or_gt t₂ z with ht2z | hzt2
        · rw [Finset.filter_true_of_mem fun a ha ↦ (hle a ha).trans ht2z, hA]
          exact Finset.card_filter_le _ _
        · have ht1_le_z : t₁ ≤ z := Fin.le_def.mpr (by
            have hxz_val := Fin.le_def.mp hx2z
            dsimp only [t₁, x₂, B₀, B₁] at ht1_x2 hxz_val ⊢; omega)
          have hTeq : T.filter (· ≤ z) = B₀ ∪ Finset.Icc x₂ z := by
            rw [hT_eq, Finset.filter_union, hB1_Icc, filter_le_Icc_of_lt hzt2,
              Finset.filter_true_of_mem fun y hy ↦ (Finset.le_max' B₀ y hy).trans ht1_le_z]
          have hdisj2 : Disjoint B₀ (Finset.Icc x₂ z) := Finset.disjoint_left.mpr fun y hy0 hy2 ↦ by
            have := Fin.le_def.mp (Finset.le_max' B₀ y hy0)
            have := Fin.le_def.mp (Finset.mem_Icc.mp hy2).1
            dsimp only [t₁, x₂, B₀, B₁] at *; omega
          have hTflt : (T.filter (· ≤ z)).card = l₁ + (z.val + 1 - x₂.val) := by
            rw [hTeq, Finset.card_union_of_disjoint hdisj2, Fin.card_Icc]
          have hAsplit : (A.filter (· ≤ z)).card + (A.filter (z < ·)).card = A.card := by
            simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := A) (p := (· ≤ z))
          have hBloc : (A.filter (z < ·)).card ≤ t₂.val - z.val :=
            (Finset.card_le_card fun a ha ↦ Finset.mem_Ioc.mpr
              ⟨(Finset.mem_filter.mp ha).2, hle a (Finset.mem_filter.mp ha).1⟩).trans_eq
              (card_Ioc_fin_eq z t₂ hzt2.le)
          have hx2z' := Fin.le_def.mp hx2z; have hzt2' := Fin.lt_def.mp hzt2
          dsimp only [t₂, x₂, l₁, B₀, B₁] at *; omega

private lemma two_blocks_isThreshold {n : ℕ} {T : Finset (Fin n)} (hlen : (blocks T).length = 2) :
    (Matroid.lowerSchubertMatroid T).IsThreshold := by
  have hB0 := getElem_blocks_nonempty 0 (by omega : 0 < (blocks T).length)
  have hB1 := getElem_blocks_nonempty 1 (by omega : 1 < (blocks T).length)
  let B₀ := (blocks T)[0]'(by omega); let B₁ := (blocks T)[1]'(by omega)
  let t₁ := B₀.max' hB0; let t₂ := B₁.max' hB1
  let l₁ := B₀.card; let l₂ := B₁.card; let k := T.card
  have hT_eq : T = B₀ ∪ B₁ := by
    have h1 := foldr_union_blocks T; rw [blocks_eq_two hlen] at h1; simpa [B₀, B₁] using h1.symm
  have hdisj : Disjoint B₀ B₁ := by
    have hpw := pairwise_disjoint_blocks T; rw [blocks_eq_two hlen] at hpw
    exact (List.pairwise_cons.mp hpw).1 _ List.mem_cons_self
  have hk_eq : k = l₁ + l₂ := by rw [← Finset.card_union_of_disjoint hdisj, ← hT_eq]
  have hl1_pos : 1 ≤ l₁ := Finset.card_pos.mpr hB0
  have hl2_pos : 1 ≤ l₂ := Finset.card_pos.mpr hB1
  have ht1_lt_t2 : t₁ < t₂ := Fin.lt_def.mpr (by
    have h1 := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := 0) (by omega) hB0 hB1
    have h2 := Fin.le_def.mp (Finset.min'_le B₁ t₂ (Finset.max'_mem B₁ hB1))
    simp only [Nat.zero_add] at h1
    dsimp only [t₁, t₂, B₀, B₁] at h1 h2 ⊢; omega)
  let w : Fin n → ℝ := fun j ↦
    if j ≤ t₁ then (l₂ : ℝ) + 1 / (2 * (k : ℝ))
    else if j ≤ t₂ then -(l₁ : ℝ) + 1 / (2 * (k : ℝ))
    else -((k : ℝ) * ((l₂ : ℝ) + 1) + 1)
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hw_le : ∀ j : Fin n, w j ≤ (l₂ : ℝ) + 1 := fun j ↦ by
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp only [w]
    split_ifs <;> nlinarith [show (0 : ℝ) ≤ l₁ by positivity, show (0 : ℝ) ≤ l₂ by positivity]
  have hsum_le_t2 : ∀ B : Finset (Fin n), B.card = k → (∀ b ∈ B, b ≤ t₂) →
      ∑ b ∈ B, w b = ((B.filter (· ≤ t₁)).card : ℝ) * (k : ℝ) - (l₁ : ℝ) * (k : ℝ) + 1 / 2 :=
    fun B hB hle ↦ by
      let B₁' := B.filter (· ≤ t₁); let B₂' := B.filter (fun b ↦ ¬ b ≤ t₁)
      have hc_split : B₁'.card + B₂'.card = k := by
        simpa [B₁', B₂', hB] using
          Finset.card_filter_add_card_filter_not (s := B) (p := (· ≤ t₁))
      have hs1 : ∑ b ∈ B₁', w b = (B₁'.card : ℝ) * ((l₂ : ℝ) + 1 / (2 * (k : ℝ))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun b hb ↦ by
          dsimp only [w]; simp only [(Finset.mem_filter.mp hb).2, ↓reduceIte]
      have hs2 : ∑ b ∈ B₂', w b = (B₂'.card : ℝ) * (-(l₁ : ℝ) + 1 / (2 * (k : ℝ))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun b hb ↦ by
          have hb' := Finset.mem_filter.mp hb
          dsimp only [w]; simp only [hb'.2, hle b hb'.1, ↓reduceIte]
      rw [← Finset.sum_filter_add_sum_filter_not B (· ≤ t₁) w, hs1, hs2]
      have hcR : (B₁'.card : ℝ) + (B₂'.card : ℝ) = (k : ℝ) := by exact_mod_cast hc_split
      have hkR : (k : ℝ) = (l₁ : ℝ) + (l₂ : ℝ) := by exact_mod_cast hk_eq
      have hk_ne : (k : ℝ) ≠ 0 := hk_real.ne'
      calc (B₁'.card : ℝ) * ((l₂ : ℝ) + 1 / (2 * (k : ℝ))) +
            (B₂'.card : ℝ) * (-(l₁ : ℝ) + 1 / (2 * (k : ℝ)))
          = (B₁'.card : ℝ) * ((l₁ : ℝ) + (l₂ : ℝ)) -
              ((B₁'.card : ℝ) + (B₂'.card : ℝ)) * (l₁ : ℝ) +
              ((B₁'.card : ℝ) + (B₂'.card : ℝ)) / (2 * (k : ℝ)) := by ring
        _ = (B₁'.card : ℝ) * (k : ℝ) - (l₁ : ℝ) * (k : ℝ) + 1 / 2 := by
            rw [hcR, ← hkR, mul_comm (2 : ℝ) (k : ℝ), ← div_div, div_self hk_ne]; ring
  rw [isThreshold_iff_exists_weight]; refine ⟨w, fun B _ hBcard ↦ ?_⟩
  rw [Matroid.lowerSchubertMatroid_rank] at hBcard
  rw [Matroid.lowerSchubertMatroid_isBase_coe_iff, two_blocks_galeLe_iff hlen hBcard]
  change (∀ a ∈ B, a ≤ t₂) ∧ l₁ ≤ (B.filter (· ≤ t₁)).card ↔ 0 < ∑ b ∈ B, w b
  constructor
  · rintro ⟨hle, hc1⟩; rw [hsum_le_t2 B hBcard hle]
    have hc1R : (l₁ : ℝ) ≤ ((B.filter (· ≤ t₁)).card : ℝ) := by exact_mod_cast hc1
    nlinarith
  · intro hpos; by_contra hnot
    by_cases hle : ∀ b ∈ B, b ≤ t₂
    · have hc1_lt : (B.filter (· ≤ t₁)).card < l₁ := by
        by_contra hge; exact hnot ⟨hle, not_lt.mp hge⟩
      have hc1R : ((B.filter (· ≤ t₁)).card : ℝ) + 1 ≤ (l₁ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hc1_lt
      rw [hsum_le_t2 B hBcard hle] at hpos; nlinarith
    · push Not at hle; obtain ⟨b₀, hb₀B, hbt2⟩ := hle
      have hwb0 : w b₀ = -((k : ℝ) * ((l₂ : ℝ) + 1) + 1) := by
        dsimp only [w]
        simp only [not_le_of_gt (ht1_lt_t2.trans hbt2), not_le_of_gt hbt2, ↓reduceIte]
      have hrest : ∑ b ∈ B.erase b₀, w b ≤ ((B.erase b₀).card : ℝ) * ((l₂ : ℝ) + 1) := by
        calc ∑ b ∈ B.erase b₀, w b ≤ ∑ _b ∈ B.erase b₀, ((l₂ : ℝ) + 1) :=
              Finset.sum_le_sum fun b _ ↦ hw_le b
          _ = ((B.erase b₀).card : ℝ) * ((l₂ : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_er : ((B.erase b₀).card : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hb₀B).trans hBcard
      rw [← Finset.add_sum_erase B w hb₀B] at hpos
      nlinarith [show (0 : ℝ) ≤ l₂ by positivity]

/-- **Two-or-fewer blocks sufficiency**: if `T` is nonempty and has at
most `2` blocks, then `Matroid.lowerSchubertMatroid T` is threshold. -/
theorem thrm_two_blocks_isThreshold {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    (hlen : (blocks T).length ≤ 2) : (Matroid.lowerSchubertMatroid T).IsThreshold := by
  have hpos := length_blocks_pos_iff.mpr hT
  rcases (by omega : (blocks T).length = 1 ∨ (blocks T).length = 2) with h1 | h2
  · exact one_block_isThreshold hT h1
  · exact two_blocks_isThreshold h2

/-! ### Case (iii.a): Three Blocks with Second Block or Gap Size One -/

private lemma card_blockSuffix_three {n : ℕ} {T : Finset (Fin n)} (hlen : (blocks T).length = 3) :
    (blockSuffix T 1).card =
      ((blocks T)[1]'(by omega)).card + ((blocks T)[2]'(by omega)).card ∧
    (blockSuffix T 2).card = ((blocks T)[2]'(by omega)).card := by
  have hb := blocks_eq_three hlen
  have hd1 : (blocks T).drop 1 = [(blocks T)[1]'(by omega), (blocks T)[2]'(by omega)] := by
    conv_lhs => rw [hb]
    rfl
  have hd2 : (blocks T).drop 2 = [(blocks T)[2]'(by omega)] := by
    conv_lhs => rw [hb]
    rfl
  rw [card_blockSuffix, card_blockSuffix, hd1, hd2]; simp

/-- **Three blocks with middle block of size `1`** (`\label{prop:3block_w}`, generalized without
requiring `0 ∉ T`): if `T` has `3` blocks and `(blocks T)[1]` has size `1`, then
`Matroid.lowerSchubertMatroid T` is threshold. -/
theorem prop_threeBlocks_midBlock_one_isThreshold {n : ℕ} {T : Finset (Fin n)}
    (hlen : (blocks T).length = 3) (hb1 : ((blocks T)[1]'(by omega)).card = 1) :
    (Matroid.lowerSchubertMatroid T).IsThreshold := by
  have hB0 := getElem_blocks_nonempty 0 (by omega : 0 < (blocks T).length)
  have hB1 := getElem_blocks_nonempty 1 (by omega : 1 < (blocks T).length)
  have hB2 := getElem_blocks_nonempty 2 (by omega : 2 < (blocks T).length)
  let B₀ := (blocks T)[0]'(by omega); let B₁ := (blocks T)[1]'(by omega)
  let B₂ := (blocks T)[2]'(by omega)
  let t₁ := B₀.max' hB0; let t₂ := B₁.max' hB1; let t₃ := B₂.max' hB2
  let l₁ := B₀.card; let l₃ := B₂.card; let k := T.card
  have hB1_eq : B₁ = {t₂} := Finset.card_eq_one.mp hb1 |>.elim fun a ha ↦ by
    have : t₂ = a := by
      have hm := Finset.max'_mem B₁ hB1
      change t₂ ∈ (blocks T)[1]'(by omega) at hm
      rw [ha, Finset.mem_singleton] at hm
      exact hm
    rwa [this]
  have hT_eq : T = B₀ ∪ (B₁ ∪ B₂) := by
    have h1 := foldr_union_blocks T; rw [blocks_eq_three hlen] at h1
    simpa [B₀, B₁, B₂] using h1.symm
  have hpw := pairwise_disjoint_blocks T; rw [blocks_eq_three hlen] at hpw
  obtain ⟨hB0_pw, hpw1⟩ := List.pairwise_cons.mp hpw
  have hdisj12 : Disjoint B₁ B₂ := (List.pairwise_cons.mp hpw1).1 _ List.mem_cons_self
  have hdisj0_12 : Disjoint B₀ (B₁ ∪ B₂) := Finset.disjoint_union_right.mpr
    ⟨hB0_pw _ List.mem_cons_self, hB0_pw _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have hk_eq : k = l₁ + 1 + l₃ := by
    change T.card = B₀.card + 1 + B₂.card
    rw [hT_eq, Finset.card_union_of_disjoint hdisj0_12, Finset.card_union_of_disjoint hdisj12, hb1]
    omega
  have hl1_pos : (1 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB0
  have hl3_pos : (1 : ℝ) ≤ (l₃ : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB2
  have ht12 : t₁ < t₂ := Fin.lt_def.mpr (by
    have h1 := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := 0) (by omega) hB0 hB1
    have h2 := Fin.le_def.mp (Finset.min'_le B₁ t₂ (Finset.max'_mem B₁ hB1))
    simp only [Nat.zero_add] at h1
    dsimp only [t₁, t₂, B₀, B₁] at h1 h2 ⊢; omega)
  have ht23 : t₂ < t₃ := Fin.lt_def.mpr (by
    have h1 := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := 1) (by omega) hB1 hB2
    have h2 := Fin.le_def.mp (Finset.min'_le B₂ t₃ (Finset.max'_mem B₂ hB2))
    simp only [Nat.reduceAdd] at h1
    dsimp only [t₂, t₃, B₁, B₂] at h1 h2 ⊢; omega)
  let w₁ : ℝ := 2 * (l₃ : ℝ) ^ 3 + 6 * (l₃ : ℝ) ^ 2 + 4 * (l₃ : ℝ) + 1
  let w₂ : ℝ := (1 - 2 * (l₁ : ℝ)) * (l₃ : ℝ) ^ 2 + (1 - 3 * (l₁ : ℝ)) * (l₃ : ℝ)
  let w₃ : ℝ := -2 * (l₁ : ℝ) * (l₃ : ℝ) ^ 2 - (4 * (l₁ : ℝ) + 1) * (l₃ : ℝ) - ((l₁ : ℝ) + 1)
  let w₄ : ℝ := -((k : ℝ) * w₁ + 1)
  have hw12 : w₂ < w₁ := by
    have hd : w₁ - w₂ = 2 * (l₃ : ℝ) ^ 3 + (2 * (l₁ : ℝ) + 5) * (l₃ : ℝ) ^ 2 +
        (3 * (l₁ : ℝ) + 3) * (l₃ : ℝ) + 1 := by dsimp [w₁, w₂]; ring
    linarith [show 0 < w₁ - w₂ by rw [hd]; positivity]
  have hw23 : w₃ < w₂ := by
    have hd : w₂ - w₃ = (l₃ : ℝ) ^ 2 + ((l₁ : ℝ) + 2) * (l₃ : ℝ) + (l₁ : ℝ) + 1 := by
      dsimp [w₂, w₃]; ring
    linarith [show 0 < w₂ - w₃ by rw [hd]; positivity]
  have hw34 : w₄ < w₃ := by
    have hkR : (k : ℝ) = (l₁ : ℝ) + 1 + (l₃ : ℝ) := by exact_mod_cast hk_eq
    have hd : w₃ - w₄ = 2 * (l₁ : ℝ) * (l₃ : ℝ) ^ 3 + 4 * (l₁ : ℝ) * (l₃ : ℝ) ^ 2 +
        2 * (l₃ : ℝ) ^ 4 + 8 * (l₃ : ℝ) ^ 3 + 10 * (l₃ : ℝ) ^ 2 + 4 * (l₃ : ℝ) + 1 := by
      dsimp [w₃, w₄, w₁]; rw [hkR]; ring
    linarith [show 0 < w₃ - w₄ by rw [hd]; positivity]
  let w : Fin n → ℝ := fun j ↦
    if j ≤ t₁ then w₁ else if j ≤ t₂ then w₂ else if j ≤ t₃ then w₃ else w₄
  have hw_anti : Antitone w := fun x y hxy ↦ by
    dsimp only [w]
    by_cases hy1 : y ≤ t₁
    · simp only [hxy.trans hy1, hy1, ↓reduceIte, le_rfl]
    by_cases hy2 : y ≤ t₂
    · simp only [hy1, hy2, ↓reduceIte]
      split_ifs with hx1 hx2
      · exact hw12.le
      · exact le_rfl
      · exact absurd (hxy.trans hy2) hx2
      · exact absurd (hxy.trans hy2) hx2
    by_cases hy3 : y ≤ t₃
    · simp only [hy1, hy2, hy3, ↓reduceIte]
      split_ifs with hx1 hx2 hx3
      · linarith
      · exact hw23.le
      · exact le_rfl
      · exact absurd (hxy.trans hy3) hx3
    · simp only [hy1, hy2, hy3, ↓reduceIte]
      split_ifs <;> linarith
  have hw_le1 : ∀ j : Fin n, w j ≤ w₁ := fun j ↦ by dsimp only [w]; split_ifs <;> linarith
  have hw_gt_t1 : ∀ j : Fin n, t₁ < j → w j ≤ w₂ := fun j hj ↦ by
    dsimp only [w]; simp only [not_le_of_gt hj, ↓reduceIte]; split_ifs <;> linarith
  have hw_gt_t2 : ∀ j : Fin n, t₂ < j → w j ≤ w₃ := fun j hj ↦ by
    dsimp only [w]; simp only [not_le_of_gt (ht12.trans hj), not_le_of_gt hj, ↓reduceIte]
    split_ifs <;> linarith
  have hwT : ∑ t ∈ T, w t = (l₁ : ℝ) := by
    have hs0 : ∑ t ∈ B₀, w t = (l₁ : ℝ) * w₁ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have ht1 : t ≤ t₁ := Finset.le_max' B₀ t ht
        dsimp only [w]; simp only [ht1, ↓reduceIte]
    have hs1 : ∑ t ∈ B₁, w t = w₂ := by
      rw [hB1_eq, Finset.sum_singleton]; dsimp only [w]
      simp only [not_le_of_gt ht12, le_rfl, ↓reduceIte]
    have hs2 : ∑ t ∈ B₂, w t = (l₃ : ℝ) * w₃ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have hgt : t₂ < t := Fin.lt_def.mpr (by
          have h1 := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := 1) (by omega) hB1 hB2
          have h2 := Fin.le_def.mp (Finset.min'_le B₂ t ht)
          simp only [Nat.reduceAdd] at h1
          dsimp only [t₂, B₁, B₂] at h1 h2 ⊢; omega)
        have ht3 : t ≤ t₃ := Finset.le_max' B₂ t ht
        dsimp only [w]
        simp only [not_le_of_gt (ht12.trans hgt), not_le_of_gt hgt, ht3, ↓reduceIte]
    rw [hT_eq, Finset.sum_union hdisj0_12, Finset.sum_union hdisj12, hs0, hs1, hs2]
    dsimp only [w₁, w₂, w₃]; ring
  rw [isThreshold_iff_exists_weight]; refine ⟨w, fun A _ hAcard ↦ ?_⟩
  rw [Matroid.lowerSchubertMatroid_rank] at hAcard
  constructor
  · intro hAB
    have hle := sum_le_of_galeLe_of_antitone hw_anti
      ((Matroid.lowerSchubertMatroid_isBase_coe_iff T A).mp hAB)
    linarith
  · intro hpos; by_contra hnotBase
    have hnotInd : ¬ (Matroid.lowerSchubertMatroid T).Indep (A : Set (Fin n)) := fun hInd ↦ by
      obtain ⟨B, hBT, hAB⟩ := (Matroid.lowerSchubertMatroid_indep_finset_iff T A).mp hInd
      exact hnotBase ((Matroid.lowerSchubertMatroid_isBase_coe_iff T A).mpr
        ((Finset.eq_of_subset_of_card_le hAB (by rw [hBT.card_eq, hAcard])) ▸ hBT))
    have hDep : (Matroid.lowerSchubertMatroid T).Dep (A : Set (Fin n)) :=
      (Matroid.dep_iff).mpr ⟨hnotInd, by simp [Matroid.lowerSchubertMatroid_ground]⟩
    obtain ⟨C, hCA, hCcirc⟩ := hDep.exists_isCircuit_subset
    let Cf : Finset (Fin n) := (Set.toFinite C).toFinset
    have hCf_coe : (Cf : Set (Fin n)) = C := (Set.toFinite C).coe_toFinset
    have hCf_sub : Cf ⊆ A := Finset.coe_subset.mp (hCf_coe ▸ hCA)
    obtain ⟨hCne, hlp | ⟨_, _, i, hCcard, _, hprev⟩⟩ :=
      (lowerSchubertMatroid_isCircuit_iff T Cf).mp (hCf_coe ▸ hCcirc)
    · let c := Cf.min' hCne; have hcA : c ∈ A := hCf_sub (Finset.min'_mem Cf hCne)
      have ht3c : t₃ < c := hlp.2 t₃ (getElem_blocks_subset 2 (by omega) (Finset.max'_mem B₂ hB2))
      have hwc : w c = w₄ := by
        dsimp only [w]
        simp only [not_le_of_gt ((ht12.trans ht23).trans ht3c),
          not_le_of_gt (ht23.trans ht3c), not_le_of_gt ht3c, ↓reduceIte]
      have hrest : ∑ a ∈ A.erase c, w a ≤ ((A.erase c).card : ℝ) * w₁ := by
        calc ∑ a ∈ A.erase c, w a ≤ ∑ _a ∈ A.erase c, w₁ := Finset.sum_le_sum fun a _ ↦ hw_le1 a
          _ = ((A.erase c).card : ℝ) * w₁ := by simp
      have hcard_er : ((A.erase c).card : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hcA).trans hAcard
      rw [← Finset.add_sum_erase A w hcA] at hpos
      have hw1_pos : 0 < w₁ := by dsimp [w₁]; positivity
      nlinarith
    · have hcutoff : ∀ {u : Fin n} {w_u : ℝ} {m : ℕ}, u < Cf.min' hCne → m ≤ Cf.card →
          (∀ j, u < j → w j ≤ w_u) → w_u ≤ w₁ → ((k : ℝ) - m) * w₁ + (m : ℝ) * w_u < 0 →
          False := fun {u w_u m} hu hm hwu hwu1 hneg ↦ by
        let S := A.filter (u < ·)
        have hScard : m ≤ S.card := hm.trans (Finset.card_le_card fun x hx ↦
          Finset.mem_filter.mpr ⟨hCf_sub hx, lt_of_lt_of_le hu (Finset.min'_le Cf x hx)⟩)
        have hc_split : S.card + (A.filter (fun x ↦ ¬ u < x)).card = k := by
          simpa [S, hAcard] using Finset.card_filter_add_card_filter_not (s := A) (p := (u < ·))
        have hs_S : ∑ a ∈ S, w a ≤ (S.card : ℝ) * w_u :=
          (Finset.sum_le_sum fun a ha ↦ hwu a (Finset.mem_filter.mp ha).2).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hs_rest : ∑ a ∈ A.filter (fun x ↦ ¬ u < x), w a ≤
            ((A.filter (fun x ↦ ¬ u < x)).card : ℝ) * w₁ :=
          (Finset.sum_le_sum fun a _ ↦ hw_le1 a).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hS_real : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard
        have hcR : (S.card : ℝ) + ((A.filter (fun x ↦ ¬ u < x)).card : ℝ) = (k : ℝ) := by
          exact_mod_cast hc_split
        have hsum_split : ∑ a ∈ S, w a + ∑ a ∈ A.filter (fun x ↦ ¬ u < x), w a =
            ∑ a ∈ A, w a := Finset.sum_filter_add_sum_filter_not A (u < ·) w
        have hcomb : ∑ a ∈ A, w a ≤ ((k : ℝ) - m) * w₁ + (m : ℝ) * w_u := by
          have hdiff : ((k : ℝ) - m) * w₁ + (m : ℝ) * w_u -
              ((S.card : ℝ) * w_u + ((A.filter (fun x ↦ ¬ u < x)).card : ℝ) * w₁) =
              ((S.card : ℝ) - m) * (w₁ - w_u) := by rw [← hcR]; ring
          have hmul : 0 ≤ ((S.card : ℝ) - m) * (w₁ - w_u) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        linarith
      obtain ⟨hsuf1, hsuf2⟩ := card_blockSuffix_three hlen
      have hkR : (k : ℝ) = (l₁ : ℝ) + 1 + (l₃ : ℝ) := by exact_mod_cast hk_eq
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi0 | hi1 | hi2
      · rw [hi0, blockSuffix_zero] at hCcard
        have := Finset.card_le_card hCf_sub; omega
      · have hmin_gt : t₁ < Cf.min' hCne := by simpa [hi1, t₁, B₀] using hprev (by omega)
        have hm : l₃ + 2 ≤ Cf.card := by
          have h1 : (blockSuffix T i.val).card = 1 + l₃ := by rw [hi1, hsuf1, hb1]
          omega
        have hbound : ((k : ℝ) - ((l₃ + 2 : ℕ) : ℝ)) * w₁ + ((l₃ + 2 : ℕ) : ℝ) * w₂ =
            -((l₃ : ℝ) ^ 3 + ((l₁ : ℝ) + 3) * (l₃ : ℝ) ^ 2 +
              ((l₁ : ℝ) + 2) * (l₃ : ℝ) + ((l₃ : ℝ) - 1) * (l₁ : ℝ) + 1) := by
          push_cast; rw [hkR]; dsimp only [w₁, w₂]; ring
        refine hcutoff hmin_gt hm hw_gt_t1 hw12.le ?_
        rw [hbound]
        have h1 : 0 ≤ ((l₃ : ℝ) - 1) * (l₁ : ℝ) := mul_nonneg (by linarith) (by positivity)
        have h2 : 0 < (l₃ : ℝ) ^ 3 + ((l₁ : ℝ) + 3) * (l₃ : ℝ) ^ 2 +
            ((l₁ : ℝ) + 2) * (l₃ : ℝ) + ((l₃ : ℝ) - 1) * (l₁ : ℝ) + 1 := by positivity
        linarith
      · have hmin_gt : t₂ < Cf.min' hCne := by simpa [hi2, t₂, B₁] using hprev (by omega)
        have hm : l₃ + 1 ≤ Cf.card := by
          have h1 : (blockSuffix T i.val).card = l₃ := by rw [hi2, hsuf2]
          omega
        have hbound : ((k : ℝ) - ((l₃ + 1 : ℕ) : ℝ)) * w₁ + ((l₃ + 1 : ℕ) : ℝ) * w₃ =
            -((l₃ : ℝ) ^ 2 + ((l₁ : ℝ) + 2) * (l₃ : ℝ) + 1) := by
          push_cast; rw [hkR]; dsimp only [w₁, w₃]; ring
        refine hcutoff hmin_gt hm hw_gt_t2 (hw23.le.trans hw12.le) ?_
        rw [hbound]
        linarith [show 0 < (l₃ : ℝ) ^ 2 + ((l₁ : ℝ) + 2) * (l₃ : ℝ) + 1 by positivity]

/-- **Three blocks with middle gap of size `1`** (`submission.tex` L720–727): if `0 ∉ T`, `T` has
`3` blocks, and `(gaps T)[1]` has size `1`, then `Matroid.lowerSchubertMatroid T` is threshold. -/
theorem cor_threeBlocks_midGap_one_isThreshold {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hlen : (blocks T).length = 3)
    (hg1 : ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card = 1) :
    (Matroid.lowerSchubertMatroid T).IsThreshold := by
  let M := Matroid.lowerSchubertMatroid T
  have _ : M.Finite := Matroid.finite_of_isShifted (Matroid.isShifted_lowerSchubertMatroid T)
  have hTne : T.Nonempty := length_blocks_pos_iff.mp (by omega)
  have hk : 0 < M.rank := by rw [Matroid.lowerSchubertMatroid_rank]; exact hTne.card_pos
  have hT_lt : T.card < n := by
    have hle := Finset.card_le_card (show T ⊆ Finset.univ.erase (0 : Fin n) from fun x hx ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ h0 (heq ▸ hx), Finset.mem_univ x⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hle
    have := NeZero.pos n; omega
  have hkd : 0 < M✶.rank := by
    have hsum := M.rank_add_dual_rank
    have hE : M.E.ncard = n := by simp [M, Matroid.lowerSchubertMatroid_ground]
    rw [Matroid.lowerSchubertMatroid_rank] at hsum; omega
  rw [← Matroid.isThreshold_dual_iff hk hkd]
  let T_rev := (Finset.univ \ T).image Fin.rev
  have hdual_iso : M✶.IsIso (Matroid.lowerSchubertMatroid T_rev) :=
    ⟨Matroid.lowerSchubertMatroidDualIso T⟩
  rw [hdual_iso.isThreshold_iff]
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  by_cases hn1 : last ∈ T
  · obtain ⟨_, hb_rev, _, hmid⟩ := three_blocks_dual_rev_of_last_mem h0 hn1 hlen
    exact prop_threeBlocks_midBlock_one_isThreshold hb_rev (hmid.trans hg1)
  · have hlen_gaps : (gaps T).length = 4 := by
      rw [length_gaps_of_zero_notMem h0 hTne, hlen, ite_eq_right_iff.mpr fun h ↦ (hn1 h).elim]
    have hmap_rev := map_card_blocks_compl_image_rev T
    have hlen_Trev : (blocks T_rev).length = 4 := by
      have := congrArg List.length hmap_rev
      simpa only [List.length_map, List.length_reverse, hlen_gaps, T_rev] using this
    have h0_Trev : (0 : Fin n) ∈ T_rev := by
      refine Finset.mem_image.mpr ⟨last, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn1⟩, ?_⟩
      ext; simp only [last, Fin.val_rev, Fin.val_zero]; have := NeZero.pos n; omega
    let N := Matroid.lowerSchubertMatroid T_rev
    let T' := FlaggedWeyl.reducedColoopShift T_rev
    have hN_col : (N ／ N.coloops).IsIso (Matroid.lowerSchubertMatroid T') := by
      simpa [N, T', Matroid.lowerSchubertMatroid_coloops_eq] using
        ⟨Matroid.lowerSchubertMatroidContractColoopsIso T_rev⟩
    have hlen_T' : (blocks T').length = 3 := by
      rw [length_blocks_reducedColoopShift_of_zero_mem h0_Trev, hlen_Trev]
    have hT'ne : T'.Nonempty := length_blocks_pos_iff.mp (by omega)
    have hrk_col : 0 < (N ／ N.coloops).rank := by
      obtain ⟨e⟩ := hN_col
      rw [e.rank_eq, Matroid.lowerSchubertMatroid_rank]; exact hT'ne.card_pos
    have _ : N.Finite := Matroid.finite_of_isShifted (Matroid.isShifted_lowerSchubertMatroid T_rev)
    rw [isThreshold_iff_contract_coloops hrk_col, hN_col.isThreshold_iff]
    have hmid_T' : ((blocks T')[1]'(by omega)).card = 1 := by
      rw [card_getElem_blocks_reducedColoopShift_of_zero_mem h0_Trev (r := 1) (by omega)]
      have h1 := getElem_of_eq_lists hmap_rev (i := 2)
        (by rw [List.length_map]; exact hlen_Trev ▸ by decide)
        (by rw [List.length_reverse, List.length_map, hlen_gaps]; decide)
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, hlen_gaps] at h1
      have hcard_eq : ((blocks T_rev)[2]'(by rw [hlen_Trev]; decide)).card =
          ((gaps T)[1]'(by omega)).card := by
        simpa only [Nat.reduceSub] using h1
      exact hcard_eq.trans hg1
    exact prop_threeBlocks_midBlock_one_isThreshold hlen_T' hmid_T'

/-- **Sufficiency for three blocks**: if `0 ∉ T`, `T` has `3` blocks,
and either the second block or second gap of `T` has size `1`, then `Matroid.lowerSchubertMatroid T`
is threshold. -/
theorem thrm_threeBlocks_midBlock_or_midGap_one_isThreshold {n : ℕ} [NeZero n]
    {T : Finset (Fin n)} (h0 : (0 : Fin n) ∉ T) (hlen : (blocks T).length = 3)
    (h1 : ((blocks T)[1]'(by omega)).card = 1 ∨
      ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card = 1) :
    (Matroid.lowerSchubertMatroid T).IsThreshold :=
  h1.elim (prop_threeBlocks_midBlock_one_isThreshold hlen)
    (cor_threeBlocks_midGap_one_isThreshold h0 hlen)

/-- **Exact three-block threshold characterization**: for `0 ∉ T` and `(blocks T).length = 3`,
`Matroid.lowerSchubertMatroid T` is threshold iff the second block or second gap has size `1`. -/
theorem thrm_threeBlocks_threshold_iff {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hlen : (blocks T).length = 3) :
    (Matroid.lowerSchubertMatroid T).IsThreshold ↔
      ((blocks T)[1]'(by omega)).card = 1 ∨
        ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card = 1 := by
  refine ⟨fun hM ↦ ?_, thrm_threeBlocks_midBlock_or_midGap_one_isThreshold h0 hlen⟩
  by_contra hnot; push Not at hnot
  have hb_pos : 1 ≤ ((blocks T)[1]'(by omega)).card :=
    Finset.card_pos.mpr (getElem_blocks_nonempty 1 (by omega))
  have hg_pos : 1 ≤ ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card :=
    Finset.card_pos.mpr (getElem_gaps_nonempty (lt_length_gaps_of_zero_notMem h0 (by omega)))
  exact prop_threeBlocks_not_isThreshold h0 hlen (by omega) (by omega) hM

/-! ### Main Characterization and `2`-Uniform Asummability Equivalence -/

/-- Full threshold characterization for coloopless lower Schubert matroids (`0 ∉ T`,
`T.Nonempty`). -/
theorem coloopless_lowerSchubertMatroid_isThreshold_iff {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (hT : T.Nonempty) (h0 : (0 : Fin n) ∉ T) :
    (Matroid.lowerSchubertMatroid T).IsThreshold ↔
      (blocks T).length ≤ 2 ∨
        ((blocks T).length = 3 ∧
          ∃ (hb : 1 < (blocks T).length) (hg : 1 < (gaps T).length),
            ((blocks T)[1]'hb).card = 1 ∨ ((gaps T)[1]'hg).card = 1) := by
  constructor
  · intro hM
    rcases le_or_gt (blocks T).length 2 with h2 | h3
    · exact Or.inl h2
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with h3eq | h4
      · have hiff := (thrm_threeBlocks_threshold_iff h0 h3eq.symm).mp hM
        exact Or.inr ⟨h3eq.symm, by omega, lt_length_gaps_of_zero_notMem h0 (by omega), hiff⟩
      · exact absurd hM (prop_fourBlocks_not_isThreshold h0 h4)
  · rintro (h2 | ⟨h3, _, _, h1⟩)
    · exact thrm_two_blocks_isThreshold hT h2
    · exact thrm_threeBlocks_midBlock_or_midGap_one_isThreshold h0 h3 h1

private lemma isThreshold_iff_lowerSchubert_of_contract_coloops {α : Type*} {M : Matroid α}
    [M.Finite] {n : ℕ} {T : Finset (Fin n)}
    (hTiso : (M ／ M.coloops).IsIso (Matroid.lowerSchubertMatroid T)) (hT : T.Nonempty) :
    M.IsThreshold ↔ (Matroid.lowerSchubertMatroid T).IsThreshold := by
  have hrk : 0 < (M ／ M.coloops).rank := by
    obtain ⟨e⟩ := hTiso
    rw [e.rank_eq, Matroid.lowerSchubertMatroid_rank]; exact hT.card_pos
  rw [isThreshold_iff_contract_coloops hrk, hTiso.isThreshold_iff]

/-- **Main characterization of threshold matroids**: for a positive-rank
shifted matroid `M` whose coloop contraction `M ／ M.coloops` is isomorphic to
`Matroid.lowerSchubertMatroid T`:
(i) if `4 ≤ (blocks T).length`, `M` is not threshold;
(ii) if `(blocks T).length ≤ 2`, `M` is threshold;
(iii.a) if `(blocks T).length = 3` and the second block or second gap of `T` has size `1`, `M` is
threshold;
(iii.b) otherwise, `M` is not threshold. -/
theorem main_characterization {α : Type*} (M : Matroid α) (hk : 0 < M.rank) (hM : M.IsShifted)
    {n : ℕ} {T : Finset (Fin n)}
    (hTiso : (M ／ M.coloops).IsIso (Matroid.lowerSchubertMatroid T)) :
    (4 ≤ (blocks T).length → ¬ M.IsThreshold) ∧
      ((blocks T).length ≤ 2 → M.IsThreshold) ∧
      (∀ hlen : (blocks T).length = 3,
        ((((blocks T)[1]'(by omega)).card = 1 ∨
            ∃ hg : 1 < (gaps T).length, ((gaps T)[1]'hg).card = 1) → M.IsThreshold) ∧
          (¬ (((blocks T)[1]'(by omega)).card = 1 ∨
            ∃ hg : 1 < (gaps T).length, ((gaps T)[1]'hg).card = 1) → ¬ M.IsThreshold)) := by
  have : M.Finite := Matroid.finite_of_isShifted hM
  refine ⟨fun h4 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hT : T.Nonempty := length_blocks_pos_iff.mp (by omega)
    have _ : NeZero n := neZero_of_finset_nonempty hT
    have h0 : (0 : Fin n) ∉ T := zero_notMem_of_iso_contract_coloops hTiso
    rw [isThreshold_iff_lowerSchubert_of_contract_coloops hTiso hT]
    exact prop_fourBlocks_not_isThreshold h0 h4
  · by_cases hT : T.Nonempty
    · rw [isThreshold_iff_lowerSchubert_of_contract_coloops hTiso hT]
      exact thrm_two_blocks_isThreshold hT h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      have hrk0 : (M ／ M.coloops).rank = 0 := by
        obtain ⟨e⟩ := hTiso
        rw [e.rank_eq, Matroid.lowerSchubertMatroid_rank, hT, Finset.card_empty]
      exact isThreshold_of_contract_coloops_rank_eq_zero hk hrk0
  · have hT : T.Nonempty := length_blocks_pos_iff.mp (by omega)
    have _ : NeZero n := neZero_of_finset_nonempty hT
    have h0 : (0 : Fin n) ∉ T := zero_notMem_of_iso_contract_coloops hTiso
    have hg : 1 < (gaps T).length := lt_length_gaps_of_zero_notMem h0 (by omega)
    have hiff := thrm_threeBlocks_threshold_iff h0 h3
    rw [← isThreshold_iff_lowerSchubert_of_contract_coloops hTiso hT] at hiff
    refine ⟨?_, fun hnot ↦ ?_⟩
    · rintro (hb | ⟨_, hgc⟩); exacts [hiff.mpr (Or.inl hb), hiff.mpr (Or.inr hgc)]
    · rw [hiff]; intro hor; exact hnot (hor.elim Or.inl fun hgc ↦ Or.inr ⟨hg, hgc⟩)

/-- Equivalent biconditional form of `main_characterization`. -/
theorem main_characterization_iff {α : Type*} (M : Matroid α) (hk : 0 < M.rank)
    (hM : M.IsShifted) {n : ℕ} {T : Finset (Fin n)}
    (hTiso : (M ／ M.coloops).IsIso (Matroid.lowerSchubertMatroid T)) :
    M.IsThreshold ↔
      (blocks T).length ≤ 2 ∨
        ((blocks T).length = 3 ∧
          ∃ hb : 1 < (blocks T).length,
            ((blocks T)[1]'hb).card = 1 ∨
              ∃ hg : 1 < (gaps T).length, ((gaps T)[1]'hg).card = 1) := by
  have ⟨h4, h2, h3⟩ := main_characterization M hk hM hTiso
  constructor
  · intro hMt
    rcases le_or_gt (blocks T).length 2 with hle2 | hgt2
    · exact Or.inl hle2
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with h3eq | hge4
      · refine Or.inr ⟨h3eq.symm, by omega, ?_⟩
        by_contra hnot; exact (h3 h3eq.symm).2 hnot hMt
      · exact absurd hMt (h4 hge4)
  · rintro (hle2 | ⟨h3eq, _, h1⟩); exacts [h2 hle2, (h3 h3eq).1 h1]

/-- **Thresholdness equals `2`-uniform asummability**: a positive-rank
finite matroid `M` is threshold iff it is `2`-uniform asummable. -/
theorem threshold_iff_twoUniformAsummable {α : Type*} (M : Matroid α) [M.Finite]
    (hk : 0 < M.rank) : M.IsThreshold ↔ M.IsUniformAsummable 2 := by
  refine ⟨fun hM ↦ hM.isUniformAsummable (by decide), fun h2 ↦ ?_⟩
  have hM : M.IsShifted := isShifted_of_isUniformAsummable_two h2
  have hcol2 : (M ／ M.coloops).IsUniformAsummable 2 :=
    (isUniformAsummable_iff_contract_coloops 2).mp h2
  obtain ⟨n, T, hTiso⟩ := (Matroid.isShifted_iff _).mp hM.contract_coloops
  have hT2 : (Matroid.lowerSchubertMatroid T).IsUniformAsummable 2 :=
    hTiso.isUniformAsummable_iff.mp hcol2
  have ⟨_, h2le, h3⟩ := main_characterization M hk hM hTiso
  by_cases hT : T.Nonempty
  · have _ : NeZero n := neZero_of_finset_nonempty hT
    have h0 : (0 : Fin n) ∉ T := zero_notMem_of_iso_contract_coloops hTiso
    rcases le_or_gt (blocks T).length 2 with hlen2 | hgt2
    · exact h2le hlen2
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with h3eq | hge4
      · by_cases h1 : ((blocks T)[1]'(by omega)).card = 1 ∨
            ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card = 1
        · exact (h3 h3eq.symm).1 (h1.elim Or.inl fun hgc ↦ Or.inr ⟨_, hgc⟩)
        · push Not at h1
          have hb_pos : 1 ≤ ((blocks T)[1]'(by omega)).card :=
            Finset.card_pos.mpr (getElem_blocks_nonempty 1 (by omega))
          have hg_pos : 1 ≤ ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card :=
            Finset.card_pos.mpr
              (getElem_gaps_nonempty (lt_length_gaps_of_zero_notMem h0 (by omega)))
          exact absurd hT2 (prop_threeBlocks_not_isUniformAsummable_two h0 h3eq.symm
            (by omega) (by omega))
      · exact absurd hT2 (prop_fourBlocks_not_isUniformAsummable_two h0 hge4)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hlen0 : (blocks T).length ≤ 2 := by rw [hT, blocks_empty]; simp
    exact h2le hlen0

/-- `DecidableEq`-free `Set` union/intersection form of `\label{thrm:2-trade}`. -/
theorem threshold_iff_set_two_trade {α : Type*} (M : Matroid α) [M.Finite] (hk : 0 < M.rank) :
    M.IsThreshold ↔ ∀ B₁ B₂ D₁ D₂ : Finset α, M.IsBase (B₁ : Set α) → M.IsBase (B₂ : Set α) →
      (D₁ : Set α) ⊆ M.E → D₁.card = M.rank → ¬ M.IsBase (D₁ : Set α) →
      (D₂ : Set α) ⊆ M.E → D₂.card = M.rank → ¬ M.IsBase (D₂ : Set α) →
      ((B₁ : Set α) ∪ B₂ ≠ (D₁ : Set α) ∪ D₂ ∨ (B₁ : Set α) ∩ B₂ ≠ (D₁ : Set α) ∩ D₂) := by
  rw [threshold_iff_twoUniformAsummable M hk, isUniformAsummable_two_iff_set_union_or_inter]

/-- Pairwise union/intersection `Finset` form of `\label{thrm:2-trade}`. -/
theorem threshold_iff_two_trade {α : Type*} [DecidableEq α] (M : Matroid α) [M.Finite]
    (hk : 0 < M.rank) :
    M.IsThreshold ↔ ∀ B₁ B₂ D₁ D₂ : Finset α, M.IsBase (B₁ : Set α) → M.IsBase (B₂ : Set α) →
      (D₁ : Set α) ⊆ M.E → D₁.card = M.rank → ¬ M.IsBase (D₁ : Set α) →
      (D₂ : Set α) ⊆ M.E → D₂.card = M.rank → ¬ M.IsBase (D₂ : Set α) →
      (B₁ ∪ B₂ ≠ D₁ ∪ D₂ ∨ B₁ ∩ B₂ ≠ D₁ ∩ D₂) := by
  rw [threshold_iff_twoUniformAsummable M hk, isUniformAsummable_two_iff_union_or_inter]

end Papers.arxiv_2408_07810
