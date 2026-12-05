module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v1), https://arxiv.org/abs/2407.15504v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15504.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Pruned Prompts, Binary Mask Tree Combinatorics, and Shannon Distortion-Rate

Formalization of token-pruning binary masks, binary mask search tree combinatorics, beam search
evaluation cost, restricted candidate set upper bounds on operational distortion-rate, and the
connection to classical Shannon distortion-rate theory with a fixed decoder, corresponding to
Sections 4.2.2–4.2.3 (Equation (9)) and Appendix B (Equation (10)) of Nagle, Girish, Bondaschi,
Gastpar, Makkuva, and Kim (*Fundamental Limits of Prompt Compression: A Rate-Distortion Framework
for Black-Box Language Models*, `arXiv:2407.15504v1`).

## Main declarations

* **Pruned prompts via binary masks**: `applyBinaryMask`, `applyBinaryMask_length_pos`,
  `applyNonemptyMask`, `applyNonemptyMask_len_le`, `applyNonemptyMask_len_eq_iff`,
  `applyNonemptyMask_all_true`, `applyNonemptyMaskBounded`, `prunedBoundedPrompts`,
  `self_mem_prunedBoundedPrompts`, `prunedBoundedPrompts_subset_activePrompts`,
  `card_prunedBoundedPrompts_le`, `card_prunedBoundedPrompts_eq_of_nodup`.
* **Binary mask search tree combinatorics and beam search cost**: `masksWithZeros`,
  `card_masksWithZeros`, `sum_card_masksWithZeros`, `card_masksWithZeros_le_middle`,
  `branchingFactor_eq_sub`, `beamSearchCost`, `beamSearchCost_eq`, `beamSearchCost_real_eq`,
  `effectiveMaskLength`, `effectiveMaskLength_nonneg`, `effectiveMaskLength_spec`.
* **Restricted candidate set upper bound**: `IsRestrictedCompressor`,
  `isCompressor_of_isRestrictedCompressor`, `restrictedDistortionRate`,
  `distortionRate_le_restrictedDistortionRate`, `distortionRate_le_prunedBoundedPrompts`.
* **Classical Shannon distortion-rate and fixed-decoder comparison**: `ShannonBlockCode`,
  `ShannonBlockCode.rate`, `shannonBlockDistortion`, `shannonBlockDistortion_nonneg`,
  `IsShannonAchievable`, `shannonDistortionRate`, `isShannonAchievable_mono`,
  `shannonDistortionRate_antitoneOn`, `shannonBlockDistortion_one_block`,
  `fixedDecoderOneBlockCode`, `isCompressor_deterministic_embed`,
  `fixedDecoder_1block_singleLetter`, `fixedDecoder_1block_eq_compressorDistortion`,
  `fixedDecoder_1block_eq_compressorDistortion_of_truth`.

## Source correspondence

* Section 4.2.2 (`sections/experiments.tex`): `applyBinaryMask`,
  `applyNonemptyMask`, `prunedBoundedPrompts`, `self_mem_prunedBoundedPrompts`,
  `prunedBoundedPrompts_subset_activePrompts`, `card_prunedBoundedPrompts_le`,
  `card_prunedBoundedPrompts_eq_of_nodup`, `distortionRate_le_restrictedDistortionRate`,
  `distortionRate_le_prunedBoundedPrompts`.
* Section 4.2.3 Eq. (9) (`sections/experiments.tex`): `masksWithZeros`, `card_masksWithZeros`,
  `sum_card_masksWithZeros`, `card_masksWithZeros_le_middle`, `branchingFactor_eq_sub`,
  `beamSearchCost`, `beamSearchCost_eq`, `beamSearchCost_real_eq`, `effectiveMaskLength`,
  `effectiveMaskLength_nonneg`, `effectiveMaskLength_spec`, `IsRestrictedCompressor`,
  `restrictedDistortionRate`, `distortionRate_le_restrictedDistortionRate`.
* Appendix B Eq. (10) (`sections/app-info-theory.tex`): `ShannonBlockCode`,
  `ShannonBlockCode.rate`, `shannonBlockDistortion`,
  `IsShannonAchievable`, `shannonDistortionRate`, `isShannonAchievable_mono`,
  `shannonDistortionRate_antitoneOn`, `fixedDecoder_1block_eq_compressorDistortion`,
  `fixedDecoder_1block_eq_compressorDistortion_of_truth`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2407_15504

/-! ### Pruned prompts and binary mask tree combinatorics -/

section PrunedPromptsAndBeamSearch

/-- List of tokens retained from `x` at positions where `mask` is `true`, preserving order. -/
@[expose]
def applyBinaryMask {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool) : List V :=
  ((List.finRange x.len).filter (fun i ↦ mask i)).map (fun i ↦ x.val[i.1]'i.2)

theorem applyBinaryMask_def {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool) :
    applyBinaryMask x mask =
      ((List.finRange x.len).filter (fun i ↦ mask i)).map (fun i ↦ x.val[i.1]'i.2) :=
  (rfl)

/-- Applying a binary mask with at least one `true` entry yields a nonempty token list. -/
theorem applyBinaryMask_length_pos {V : Type*} (x : TokenSeq V)
    (mask : Fin x.len → Bool) (h : ∃ i, mask i = true) :
    0 < (applyBinaryMask x mask).length := by
  obtain ⟨i, hi⟩ := h
  have hmem : x.val[i.1]'i.2 ∈ applyBinaryMask x mask := by
    rw [applyBinaryMask_def, List.mem_map]
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩, rfl⟩
  exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem)

/-- Token sequence obtained by applying a binary mask with at least one `true` entry. -/
@[expose]
def applyNonemptyMask {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool)
    (h : ∃ i, mask i = true) : TokenSeq V :=
  ⟨applyBinaryMask x mask, applyBinaryMask_length_pos x mask h⟩

theorem applyNonemptyMask_def {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool)
    (h : ∃ i, mask i = true) :
    applyNonemptyMask x mask h =
      ⟨applyBinaryMask x mask, applyBinaryMask_length_pos x mask h⟩ :=
  (rfl)

@[simp]
theorem applyNonemptyMask_val {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool)
    (h : ∃ i, mask i = true) :
    (applyNonemptyMask x mask h).val = applyBinaryMask x mask :=
  (rfl)

/-- Applying a nonempty binary mask never increases sequence length. -/
theorem applyNonemptyMask_len_le {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool)
    (h : ∃ i, mask i = true) :
    (applyNonemptyMask x mask h).len ≤ x.len := by
  rw [TokenSeq.len_def, applyNonemptyMask_val, applyBinaryMask_def, List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/-- Applying a nonempty binary mask preserves sequence length iff `mask` is all-`true`. -/
theorem applyNonemptyMask_len_eq_iff {V : Type*} (x : TokenSeq V) (mask : Fin x.len → Bool)
    (h : ∃ i, mask i = true) :
    (applyNonemptyMask x mask h).len = x.len ↔ mask = fun _ ↦ true := by
  rw [TokenSeq.len_def, applyNonemptyMask_val, applyBinaryMask_def, List.length_map]
  constructor
  · intro hlen
    have hsub : List.Sublist ((List.finRange x.len).filter (fun i ↦ mask i))
        (List.finRange x.len) :=
      List.filter_sublist
    have heq : (List.finRange x.len).filter (fun i ↦ mask i) = List.finRange x.len :=
      hsub.eq_of_length (hlen.trans List.length_finRange.symm)
    funext i
    have hmem : i ∈ (List.finRange x.len).filter (fun j ↦ mask j) :=
      heq.symm ▸ List.mem_finRange i
    exact (List.mem_filter.mp hmem).2
  · rintro rfl
    simp

/-- Applying the all-`true` binary mask recovers the original token sequence `x`. -/
theorem applyNonemptyMask_all_true {V : Type*} (x : TokenSeq V) :
    applyNonemptyMask x (fun _ ↦ true) ⟨⟨0, x.len_pos⟩, rfl⟩ = x := by
  refine TokenSeq.ext (List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_)
  · simp [applyBinaryMask_def, TokenSeq.len_def]
  · simp only [applyNonemptyMask_val, applyBinaryMask_def, List.filter_true, List.getElem_map,
      List.getElem_finRange]
    rfl

/-- Bounded token sequence obtained by applying a nonempty binary mask to `x`. -/
@[expose]
def applyNonemptyMaskBounded {V : Type*} {maxLen : ℕ} (x : BoundedTokenSeq V maxLen)
    (mask : Fin x.len → Bool) (h : ∃ i, mask i = true) : BoundedTokenSeq V maxLen :=
  let s := applyNonemptyMask x.toTokenSeq mask h
  ⟨s.val, s.nonempty, (applyNonemptyMask_len_le x.toTokenSeq mask h).trans x.len_le⟩

theorem applyNonemptyMaskBounded_def {V : Type*} {maxLen : ℕ} (x : BoundedTokenSeq V maxLen)
    (mask : Fin x.len → Bool) (h : ∃ i, mask i = true) :
    applyNonemptyMaskBounded x mask h =
      let s := applyNonemptyMask x.toTokenSeq mask h
      ⟨s.val, s.nonempty, (applyNonemptyMask_len_le x.toTokenSeq mask h).trans x.len_le⟩ :=
  (rfl)

@[simp]
theorem applyNonemptyMaskBounded_val {V : Type*} {maxLen : ℕ} (x : BoundedTokenSeq V maxLen)
    (mask : Fin x.len → Bool) (h : ∃ i, mask i = true) :
    (applyNonemptyMaskBounded x mask h).val = applyBinaryMask x.toTokenSeq mask :=
  (rfl)

@[simp]
theorem applyNonemptyMaskBounded_toTokenSeq {V : Type*} {maxLen : ℕ}
    (x : BoundedTokenSeq V maxLen) (mask : Fin x.len → Bool) (h : ∃ i, mask i = true) :
    (applyNonemptyMaskBounded x mask h).toTokenSeq = applyNonemptyMask x.toTokenSeq mask h :=
  (rfl)

/-- Finite set of pruned candidate prompts obtained from `x` via nonempty binary masks. -/
@[expose]
def prunedBoundedPrompts {V : Type*} [DecidableEq V] {maxLen : ℕ}
    (x : BoundedTokenSeq V maxLen) : Finset (BoundedTokenSeq V maxLen) :=
  (Finset.univ : Finset {mask : Fin x.len → Bool // ∃ i, mask i = true}).image
    (fun m ↦ applyNonemptyMaskBounded x m.1 m.2)

theorem prunedBoundedPrompts_def {V : Type*} [DecidableEq V] {maxLen : ℕ}
    (x : BoundedTokenSeq V maxLen) :
    prunedBoundedPrompts x =
      (Finset.univ : Finset {mask : Fin x.len → Bool // ∃ i, mask i = true}).image
        (fun m ↦ applyNonemptyMaskBounded x m.1 m.2) :=
  (rfl)

@[simp, grind =]
theorem mem_prunedBoundedPrompts {V : Type*} [DecidableEq V] {maxLen : ℕ}
    (x m : BoundedTokenSeq V maxLen) :
    m ∈ prunedBoundedPrompts x ↔
      ∃ (mask : Fin x.len → Bool) (h : ∃ i, mask i = true),
        applyNonemptyMaskBounded x mask h = m := by
  rw [prunedBoundedPrompts_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨mask, h⟩, _, rfl⟩
    exact ⟨mask, h, rfl⟩
  · rintro ⟨mask, h, rfl⟩
    exact ⟨⟨mask, h⟩, Finset.mem_univ _, rfl⟩

/-- Every bounded prompt `x` belongs to its own set of pruned candidate prompts. -/
theorem self_mem_prunedBoundedPrompts {V : Type*} [DecidableEq V] {maxLen : ℕ}
    (x : BoundedTokenSeq V maxLen) :
    x ∈ prunedBoundedPrompts x := by
  rw [mem_prunedBoundedPrompts]
  refine ⟨fun _ ↦ true, ⟨⟨0, x.len_pos⟩, rfl⟩, BoundedTokenSeq.ext ?_⟩
  exact congrArg TokenSeq.val (applyNonemptyMask_all_true x.toTokenSeq)

/-- Every pruned candidate prompt of `x` is an active candidate prompt for `x`. -/
theorem prunedBoundedPrompts_subset_activePrompts {V : Type*} [Fintype V] [DecidableEq V]
    {maxLen : ℕ} (x : BoundedTokenSeq V maxLen) :
    prunedBoundedPrompts x ⊆ activePrompts BoundedTokenSeq.len x := by
  intro m hm
  rw [mem_prunedBoundedPrompts] at hm
  obtain ⟨mask, hmask, rfl⟩ := hm
  rw [mem_activePrompts]
  rcases lt_or_eq_of_le (applyNonemptyMask_len_le x.toTokenSeq mask hmask) with hlt | heq
  · exact Or.inl hlt
  · right
    have hmask_true : mask = fun _ ↦ true :=
      (applyNonemptyMask_len_eq_iff x.toTokenSeq mask hmask).mp heq
    subst hmask_true
    exact BoundedTokenSeq.ext (congrArg TokenSeq.val (applyNonemptyMask_all_true x.toTokenSeq))

private lemma card_nonemptyMasks (N : ℕ) :
    Fintype.card {mask : Fin N → Bool // ∃ i, mask i = true} = 2 ^ N - 1 := by
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun mask : Fin N → Bool ↦ ∃ i, mask i = true) =
      Finset.univ.erase (fun _ ↦ false) := by
    ext mask
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩ hfalse
      have := congrFun hfalse i
      simp [hi] at this
    · intro hne
      by_contra hall
      apply hne
      funext i
      cases h : mask i
      · rfl
      · exact False.elim (hall ⟨i, h⟩)
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The number of distinct pruned candidate prompts of `x` obtained via nonempty binary masks is at
most `2 ^ x.len - 1`. -/
theorem card_prunedBoundedPrompts_le {V : Type*} [DecidableEq V] {maxLen : ℕ}
    (x : BoundedTokenSeq V maxLen) :
    (prunedBoundedPrompts x).card ≤ 2 ^ x.len - 1 := by
  rw [prunedBoundedPrompts_def]
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_nonemptyMasks])

/-- When the tokens of `x` are pairwise distinct (`x.val.Nodup`), distinct nonempty binary masks
yield distinct pruned prompts, so `(prunedBoundedPrompts x).card = 2 ^ x.len - 1`. -/
theorem card_prunedBoundedPrompts_eq_of_nodup {V : Type*} [DecidableEq V] {maxLen : ℕ}
    {x : BoundedTokenSeq V maxLen} (hnodup : x.val.Nodup) :
    (prunedBoundedPrompts x).card = 2 ^ x.len - 1 := by
  rw [prunedBoundedPrompts_def, Finset.card_image_of_injective]
  · rw [Finset.card_univ, card_nonemptyMasks]
  · rintro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ heq
    have hval : applyBinaryMask x.toTokenSeq m₁ = applyBinaryMask x.toTokenSeq m₂ :=
      congrArg BoundedTokenSeq.val heq
    refine Subtype.ext (funext fun i ↦ ?_)
    have hmem : ∀ m : Fin x.len → Bool,
        x.val[i.1]'i.2 ∈ applyBinaryMask x.toTokenSeq m ↔ m i = true := by
      intro m
      change x.val[i.1]'i.2 ∈
        ((List.finRange x.len).filter (fun j ↦ m j)).map (fun j ↦ x.val[j.1]'j.2) ↔ m i = true
      rw [List.mem_map]
      refine ⟨?_, fun hm ↦ ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hm⟩, rfl⟩⟩
      rintro ⟨j, hj, hget⟩
      have hij : j.1 = i.1 := hnodup.getElem_inj_iff.mp hget
      have hji : j = i := Fin.ext hij
      subst hji
      exact (List.mem_filter.mp hj).2
    have hiff : m₁ i = true ↔ m₂ i = true := by
      rw [← hmem m₁, ← hmem m₂, hval]
    cases hm₁ : m₁ i <;> cases hm₂ : m₂ i <;> simp_all

/-- Binary masks of length `N` having exactly `l` masked (`false`) positions (level `l` of the
binary mask search tree). -/
@[expose]
def masksWithZeros (N l : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun mask ↦ (Finset.univ.filter (fun i ↦ mask i = false)).card = l)

theorem masksWithZeros_def (N l : ℕ) :
    masksWithZeros N l =
      Finset.univ.filter (fun mask ↦ (Finset.univ.filter (fun i ↦ mask i = false)).card = l) :=
  (rfl)

@[simp, grind =]
theorem mem_masksWithZeros {N l : ℕ} {mask : Fin N → Bool} :
    mask ∈ masksWithZeros N l ↔ (Finset.univ.filter (fun i ↦ mask i = false)).card = l := by
  simp [masksWithZeros_def]

/-- Number of binary masks of length `N` with `l` zeros equals `\binom{N}{l}`. -/
theorem card_masksWithZeros (N l : ℕ) : (masksWithZeros N l).card = Nat.choose N l := by
  rw [masksWithZeros_def]
  have hcard :
      (Finset.univ.filter
        (fun mask : Fin N → Bool ↦
          (Finset.univ.filter (fun i ↦ mask i = false)).card = l)).card =
      (Finset.powersetCard l (Finset.univ : Finset (Fin N))).card := by
    refine Finset.card_bij
      (fun mask _ ↦ Finset.univ.filter (fun i ↦ mask i = false))
      (fun mask hm ↦ ?_)
      (fun mask₁ _ mask₂ _ h ↦ ?_)
      (fun s hs ↦ ?_)
    · rw [Finset.mem_filter] at hm
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hm.2⟩
    · funext i
      have hi : (i ∈ Finset.univ.filter (fun j ↦ mask₁ j = false)) ↔
          (i ∈ Finset.univ.filter (fun j ↦ mask₂ j = false)) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h₁ : mask₁ i <;> cases h₂ : mask₂ i <;> simp_all
    · rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∉ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : Finset.univ.filter (fun i ↦ decide (i ∉ s) = false) = s := by
          ext i
          simp
        rw [hfilt, hs.2]
      · ext i
        simp
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

/-- Total number of nodes across all levels `0, \dots, N` of the binary mask search tree equals
`2 ^ N`. -/
theorem sum_card_masksWithZeros (N : ℕ) :
    ∑ l ∈ Finset.range (N + 1), (masksWithZeros N l).card = 2 ^ N := by
  simp_rw [card_masksWithZeros]
  exact Nat.sum_range_choose N

/-- Every level `l` of the binary mask search tree has at most as many nodes as the middle level
`\lfloor N / 2 \rfloor`. -/
theorem card_masksWithZeros_le_middle (N l : ℕ) :
    (masksWithZeros N l).card ≤ (masksWithZeros N (N / 2)).card := by
  rw [card_masksWithZeros, card_masksWithZeros]
  exact Nat.choose_le_middle l N

/-- Every mask at level `l` (having `l` zeros) has `N - l` unmasked (`true`) positions, giving
the branching factor `F_l = N - l` in the binary mask search tree. -/
theorem branchingFactor_eq_sub {N l : ℕ} {mask : Fin N → Bool} (h : mask ∈ masksWithZeros N l) :
    (Finset.univ.filter (fun i ↦ mask i = true)).card = N - l := by
  rw [mem_masksWithZeros] at h
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun i ↦ mask i = true)
  have hneg : Finset.univ.filter (fun i : Fin N ↦ ¬ (mask i = true)) =
      Finset.univ.filter (fun i : Fin N ↦ mask i = false) := by
    ext i
    simp [Bool.not_eq_true]
  rw [hneg, h, Finset.card_fin] at hpart
  omega

/-- Number of LLM inference calls visited by beam search of width `B` over masks of length `N`. -/
@[expose]
def beamSearchCost (B N : ℕ) : ℕ :=
  B * ∑ l ∈ Finset.range (N + 1), (N - l)

theorem beamSearchCost_def (B N : ℕ) :
    beamSearchCost B N = B * ∑ l ∈ Finset.range (N + 1), (N - l) :=
  (rfl)

/-- Closed-form natural-number identity `B * \sum_{l=0}^N (N - l) = B * (N * (N + 1) / 2)`. -/
theorem beamSearchCost_eq (B N : ℕ) : beamSearchCost B N = B * (N * (N + 1) / 2) := by
  rw [beamSearchCost_def]
  congr 1
  have href : ∑ l ∈ Finset.range (N + 1), (N - l) = ∑ k ∈ Finset.range (N + 1), k := by
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k : ℕ ↦ k) (N + 1))
  rw [href, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- Real-valued beam search cost identity `C = B N (N + 1) / 2`. -/
theorem beamSearchCost_real_eq (B N : ℕ) :
    (beamSearchCost B N : ℝ) = (B : ℝ) * N * (N + 1) / 2 := by
  rw [beamSearchCost_eq, Nat.cast_mul,
    Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self N)) (by norm_num)]
  push_cast
  ring

/-- Effective binary mask length `N_{\mathrm{eff}}` for beam width `B` and inference budget `C`. -/
noncomputable def effectiveMaskLength (B C : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 8 * C / B)) / 2

theorem effectiveMaskLength_def (B C : ℝ) :
    effectiveMaskLength B C = (-1 + Real.sqrt (1 + 8 * C / B)) / 2 :=
  (rfl)

/-- Effective binary mask length is nonnegative whenever `0 < B` and `0 ≤ C`. -/
theorem effectiveMaskLength_nonneg {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    0 ≤ effectiveMaskLength B C := by
  rw [effectiveMaskLength_def]
  have h1 : (1 : ℝ) ≤ 1 + 8 * C / B := le_add_of_nonneg_right (by positivity)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + 8 * C / B) := by
    simpa using Real.sqrt_le_sqrt h1
  linarith

/-- Effective binary mask length satisfies `B * N_{\mathrm{eff}} * (N_{\mathrm{eff}} + 1) / 2 = C`
whenever `0 < B` and `0 ≤ C`. -/
theorem effectiveMaskLength_spec {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    B * effectiveMaskLength B C * (effectiveMaskLength B C + 1) / 2 = C := by
  rw [effectiveMaskLength_def]
  set s : ℝ := Real.sqrt (1 + 8 * C / B)
  have hs : s ^ 2 = 1 + 8 * C / B := Real.sq_sqrt (by positivity)
  have hB0 : B ≠ 0 := hB.ne'
  calc
    B * ((-1 + s) / 2) * ((-1 + s) / 2 + 1) / 2
        = B * (s ^ 2 - 1) / 8 := by ring
    _ = B * ((1 + 8 * C / B) - 1) / 8 := by rw [hs]
    _ = C := by field_simp; ring

end PrunedPromptsAndBeamSearch

/-! ### Restricted candidate set upper bound -/

section RestrictedCandidateSet

/-- A randomized map `comp : X → PMF X` is a restricted compressor for candidate sets `cand` if
its support at each `x` is contained in `cand x`. -/
def IsRestrictedCompressor {X : Type*} (cand : X → Finset X) (comp : X → PMF X) : Prop :=
  ∀ x m, comp x m ≠ 0 → m ∈ cand x

theorem isRestrictedCompressor_def {X : Type*} (cand : X → Finset X) (comp : X → PMF X) :
    IsRestrictedCompressor cand comp ↔ ∀ x m, comp x m ≠ 0 → m ∈ cand x :=
  Iff.rfl

@[simp, grind =]
theorem isRestrictedCompressor_iff {X : Type*} (cand : X → Finset X) (comp : X → PMF X) :
    IsRestrictedCompressor cand comp ↔ ∀ x m, comp x m ≠ 0 → m ∈ cand x :=
  Iff.rfl

/-- Every compressor supported on candidate sets `cand x ⊆ activePrompts len x` is a valid prompt
compressor. -/
theorem isCompressor_of_isRestrictedCompressor {X : Type*} [Fintype X] [DecidableEq X]
    {len : X → ℕ} {cand : X → Finset X} (hcand : ∀ x, cand x ⊆ activePrompts len x)
    {comp : X → PMF X} (hcomp : IsRestrictedCompressor cand comp) :
    IsCompressor len comp := by
  rw [isCompressor_iff_mem_activePrompts]
  exact fun x m hm ↦ hcand x ((isRestrictedCompressor_iff cand comp).mp hcomp x m hm)

/-- Operational distortion-rate function restricted to compressors supported on `cand x`. -/
noncomputable def restrictedDistortionRate {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (cand : X → Finset X) (R : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ comp, IsRestrictedCompressor cand comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}

theorem restrictedDistortionRate_def {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (cand : X → Finset X) (R : ℝ) :
    restrictedDistortionRate len P_XQY llm d cand R =
      sInf {D : ℝ | ∃ comp, IsRestrictedCompressor cand comp ∧
        compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D} :=
  (rfl)

private lemma compressorDistortion_nonneg {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (comp : X → PMF X) :
    0 ≤ compressorDistortion P_XQY llm d comp := by
  rw [compressorDistortion_def]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd z.2.2.2 (llm z.1 z.2.2.1))

/-- Restricting compressors to candidate subsets `cand x ⊆ activePrompts len x` yields an upper
bound on the operational distortion-rate function whenever `cand` is feasible at rate `R`. -/
theorem distortionRate_le_restrictedDistortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {cand : X → Finset X}
    (hcand : ∀ x, cand x ⊆ activePrompts len x) {R : ℝ}
    (hfeas : ∃ comp, IsRestrictedCompressor cand comp ∧ compressorRate len P_XQY comp ≤ R) :
    distortionRate len P_XQY llm d R ≤ restrictedDistortionRate len P_XQY llm d cand R := by
  rw [distortionRate_def, restrictedDistortionRate_def]
  set S : Set ℝ := {D : ℝ | ∃ comp, IsCompressor len comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}
  set S_cand : Set ℝ := {D : ℝ | ∃ comp, IsRestrictedCompressor cand comp ∧
    compressorRate len P_XQY comp ≤ R ∧ compressorDistortion P_XQY llm d comp = D}
  have hsub : S_cand ⊆ S := by
    rintro D ⟨comp, hcomp, hrate, rfl⟩
    exact ⟨comp, isCompressor_of_isRestrictedCompressor hcand hcomp, hrate, rfl⟩
  obtain ⟨comp₀, hcomp₀, hrate₀⟩ := hfeas
  have hne : S_cand.Nonempty :=
    ⟨compressorDistortion P_XQY llm d comp₀, comp₀, hcomp₀, hrate₀, rfl⟩
  have hbdd : BddBelow S :=
    ⟨0, by rintro D ⟨comp, _, _, rfl⟩; exact compressorDistortion_nonneg P_XQY llm hd comp⟩
  exact csInf_le_csInf hbdd hne hsub

/-- The identity compressor is supported on `prunedBoundedPrompts`. -/
theorem isRestrictedCompressor_identity_prunedBoundedPrompts {V : Type*} [DecidableEq V]
    {maxLen : ℕ} :
    IsRestrictedCompressor (prunedBoundedPrompts (V := V) (maxLen := maxLen))
      (identityCompressor (BoundedTokenSeq V maxLen)) := by
  rw [isRestrictedCompressor_def]
  intro x m hm
  rw [identityCompressor_apply, PMF.pure_apply] at hm
  split_ifs at hm with h
  · exact h ▸ self_mem_prunedBoundedPrompts x
  · exact False.elim (hm rfl)

private lemma length_filter_finRange_eq_zero {n : ℕ} (hn : 0 < n) :
    ((List.finRange n).filter (fun i : Fin n ↦ decide (i.1 = 0))).length = 1 := by
  let l := (List.finRange n).filter (fun i : Fin n ↦ decide (i.1 = 0))
  have hnodup : l.Nodup := (List.nodup_finRange n).filter _
  have hfin : l.toFinset = {⟨0, hn⟩} := by
    ext i
    simp [l, Fin.ext_iff]
  rw [← List.toFinset_card_of_nodup hnodup, hfin, Finset.card_singleton]

/-- Restricting compressors to pruned prompts via binary masks provides an upper bound on the
operational distortion-rate function across the entire feasible rate regime
`minAchievableRate BoundedTokenSeq.len P_XQY ≤ R`. -/
theorem distortionRate_le_prunedBoundedPrompts {V Q Y : Type*}
    [Fintype V] [DecidableEq V] {maxLen : ℕ} [Fintype Q] [Fintype Y]
    (P_XQY : PMF (BoundedTokenSeq V maxLen × Q × Y))
    (llm : BoundedTokenSeq V maxLen → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ}
    (hR : minAchievableRate BoundedTokenSeq.len P_XQY ≤ R) :
    distortionRate BoundedTokenSeq.len P_XQY llm d R ≤
      restrictedDistortionRate BoundedTokenSeq.len P_XQY llm d prunedBoundedPrompts R := by
  let firstToken : BoundedTokenSeq V maxLen → BoundedTokenSeq V maxLen := fun x ↦
    applyNonemptyMaskBounded x (fun i ↦ decide (i.1 = 0)) ⟨⟨0, x.len_pos⟩, by simp⟩
  have hfirst_mem : ∀ x, firstToken x ∈ prunedBoundedPrompts x := fun x ↦
    (mem_prunedBoundedPrompts x (firstToken x)).mpr
      ⟨fun i ↦ decide (i.1 = 0), ⟨⟨0, x.len_pos⟩, by simp⟩, rfl⟩
  have hfirst_len : ∀ x, (firstToken x).len = 1 := fun x ↦ by
    rw [BoundedTokenSeq.len_def, applyNonemptyMaskBounded_val]
    change (applyBinaryMask x.toTokenSeq
      (fun i : Fin x.toTokenSeq.len ↦ decide (i.1 = 0))).length = 1
    rw [applyBinaryMask_def, List.length_map]
    exact length_filter_finRange_eq_zero x.toTokenSeq.len_pos
  refine distortionRate_le_restrictedDistortionRate BoundedTokenSeq.len P_XQY llm hd
    prunedBoundedPrompts_subset_activePrompts ⟨fun x ↦ PMF.pure (firstToken x), ?_, ?_⟩
  · rw [isRestrictedCompressor_def]
    intro x m hm
    rw [PMF.pure_apply] at hm
    split_ifs at hm with h
    · exact h ▸ hfirst_mem x
    · exact False.elim (hm rfl)
  · have hrate_eq : compressorRate BoundedTokenSeq.len P_XQY (fun x ↦ PMF.pure (firstToken x)) =
        minAchievableRate BoundedTokenSeq.len P_XQY := by
      rw [compressorRate_eq_sum, minAchievableRate_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_div_assoc]
      congr 1
      have hmin1 :
          ((activePrompts BoundedTokenSeq.len x).image BoundedTokenSeq.len).min'
            ((activePrompts_nonempty BoundedTokenSeq.len x).image BoundedTokenSeq.len) = 1 := by
        refine le_antisymm ?_ (Finset.le_min' _ _ _ fun v hv ↦ ?_)
        · rw [← hfirst_len x]
          exact Finset.min'_le _ _
            (Finset.mem_image_of_mem _ (prunedBoundedPrompts_subset_activePrompts x (hfirst_mem x)))
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
          exact m.len_pos
      rw [hmin1]
      refine (Fintype.sum_eq_single (firstToken x) fun m hm ↦ by
        simp [PMF.pure_apply, hm]).trans ?_
      simp [hfirst_len x]
    exact hrate_eq.le.trans hR

end RestrictedCandidateSet

/-! ### Classical Shannon distortion-rate setup and fixed-decoder comparison -/

section ShannonDistortionRate

/-- Classical fixed-length block source code mapping `n`-symbol blocks over `X` to `k`-symbol
blocks over `V`, and decoding to `n`-symbol reconstructions over `Xhat`. -/
@[ext]
structure ShannonBlockCode (X V Xhat : Type*) (n k : ℕ) where
  /-- Block encoder mapping `n`-symbol source blocks to `k`-symbol compressed blocks. -/
  enc : (Fin n → X) → (Fin k → V)
  /-- Block decoder mapping `k`-symbol compressed blocks to `n`-symbol reconstructions. -/
  dec : (Fin k → V) → (Fin n → Xhat)

/-- Block coding rate `k / n` of an `(n, k)` Shannon block code. -/
noncomputable def ShannonBlockCode.rate {X V Xhat : Type*} {n k : ℕ}
    (_ : ShannonBlockCode X V Xhat n k) : ℝ :=
  (k : ℝ) / (n : ℝ)

theorem ShannonBlockCode.rate_def {X V Xhat : Type*} {n k : ℕ}
    (code : ShannonBlockCode X V Xhat n k) :
    code.rate = (k : ℝ) / (n : ℝ) :=
  (rfl)

/-- Expected per-symbol block distortion `\mathbb{E}[n^{-1} \sum_{i=1}^n d(X_i, \hat{X}_i)]`
for an i.i.d. source `P_X` and block code `code`. -/
noncomputable def shannonBlockDistortion {X V Xhat : Type*} [Fintype X]
    (P_X : PMF X) (d : X → Xhat → ℝ) {n k : ℕ} (code : ShannonBlockCode X V Xhat n k) : ℝ :=
  ∑ x : Fin n → X, (∏ i : Fin n, (P_X (x i)).toReal) *
    ((∑ i : Fin n, d (x i) (code.dec (code.enc x) i)) / (n : ℝ))

theorem shannonBlockDistortion_def {X V Xhat : Type*} [Fintype X]
    (P_X : PMF X) (d : X → Xhat → ℝ) {n k : ℕ} (code : ShannonBlockCode X V Xhat n k) :
    shannonBlockDistortion P_X d code =
      ∑ x : Fin n → X, (∏ i : Fin n, (P_X (x i)).toReal) *
        ((∑ i : Fin n, d (x i) (code.dec (code.enc x) i)) / (n : ℝ)) :=
  (rfl)

/-- Block distortion is nonnegative whenever the per-symbol distortion function is nonnegative. -/
theorem shannonBlockDistortion_nonneg {X V Xhat : Type*} [Fintype X]
    (P_X : PMF X) {d : X → Xhat → ℝ} (hd : ∀ x xhat, 0 ≤ d x xhat)
    {n k : ℕ} (code : ShannonBlockCode X V Xhat n k) :
    0 ≤ shannonBlockDistortion P_X d code := by
  rw [shannonBlockDistortion_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg)
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd _ _) (Nat.cast_nonneg n))

/-- Achievability of a rate-distortion pair `(R, D)` in the classical Shannon block-coding
sense over compressed alphabet `V`. -/
def IsShannonAchievable {X Xhat : Type*} [Fintype X]
    (P_X : PMF X) (V : Type*) (d : X → Xhat → ℝ) (R D : ℝ) : Prop :=
  ∃ (n k : ℕ) (_ : 0 < n) (code : ShannonBlockCode X V Xhat n k),
    code.rate ≤ R ∧ shannonBlockDistortion P_X d code ≤ D

theorem isShannonAchievable_def {X Xhat : Type*} [Fintype X]
    (P_X : PMF X) (V : Type*) (d : X → Xhat → ℝ) (R D : ℝ) :
    IsShannonAchievable P_X V d R D ↔
      ∃ (n k : ℕ) (_ : 0 < n) (code : ShannonBlockCode X V Xhat n k),
        code.rate ≤ R ∧ shannonBlockDistortion P_X d code ≤ D :=
  Iff.rfl

/-- Classical Shannon operational distortion-rate function `D^*(R)`. -/
noncomputable def shannonDistortionRate {X Xhat : Type*} [Fintype X]
    (P_X : PMF X) (V : Type*) (d : X → Xhat → ℝ) (R : ℝ) : ℝ :=
  sInf {D : ℝ | 0 ≤ D ∧ IsShannonAchievable P_X V d R D}

theorem shannonDistortionRate_def {X Xhat : Type*} [Fintype X]
    (P_X : PMF X) (V : Type*) (d : X → Xhat → ℝ) (R : ℝ) :
    shannonDistortionRate P_X V d R =
      sInf {D : ℝ | 0 ≤ D ∧ IsShannonAchievable P_X V d R D} :=
  (rfl)

/-- Classical Shannon achievability is upward-closed in both rate `R` and distortion `D`. -/
theorem isShannonAchievable_mono {X Xhat : Type*} [Fintype X]
    {P_X : PMF X} {V : Type*} {d : X → Xhat → ℝ} {R R' D D' : ℝ}
    (hR : R ≤ R') (hD : D ≤ D') (h : IsShannonAchievable P_X V d R D) :
    IsShannonAchievable P_X V d R' D' := by
  obtain ⟨n, k, hn, code, hrate, hdist⟩ := h
  exact ⟨n, k, hn, code, hrate.trans hR, hdist.trans hD⟩

/-- Classical Shannon operational distortion-rate function is antitone on the set of rates
admitting a nonnegative achievable distortion. -/
theorem shannonDistortionRate_antitoneOn {X Xhat : Type*} [Fintype X]
    (P_X : PMF X) (V : Type*) (d : X → Xhat → ℝ) :
    AntitoneOn (shannonDistortionRate P_X V d)
      {R : ℝ | ∃ D ≥ 0, IsShannonAchievable P_X V d R D} := by
  intro R₁ hR₁ R₂ _ hR
  rw [shannonDistortionRate_def, shannonDistortionRate_def]
  obtain ⟨D₀, hD₀, hach₀⟩ := hR₁
  have hne₁ : {D : ℝ | 0 ≤ D ∧ IsShannonAchievable P_X V d R₁ D}.Nonempty :=
    ⟨D₀, hD₀, hach₀⟩
  have hbdd₂ : BddBelow {D : ℝ | 0 ≤ D ∧ IsShannonAchievable P_X V d R₂ D} :=
    ⟨0, fun D hD ↦ hD.1⟩
  refine csInf_le_csInf hbdd₂ hne₁ ?_
  rintro D ⟨hD, hach⟩
  exact ⟨hD, isShannonAchievable_mono hR le_rfl hach⟩

/-- For block length `n = 1`, `shannonBlockDistortion` reduces to the single-letter expected
distortion under `P_X`. -/
theorem shannonBlockDistortion_one_block {X V Xhat : Type*} [Fintype X]
    (P_X : PMF X) (d : X → Xhat → ℝ) {k : ℕ} (code : ShannonBlockCode X V Xhat 1 k) :
    shannonBlockDistortion P_X d code =
      ∑ x : X, (P_X x).toReal * d x (code.dec (code.enc (fun _ ↦ x)) 0) := by
  rw [shannonBlockDistortion_def]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ fun x ↦ ?_
  have hx : x = fun _ : Fin 1 ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
  rw [Fin.prod_univ_one, Fin.sum_univ_one]
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Nat.cast_one, div_one]
  rw [← hx]

/-- One-symbol Shannon block code induced by an encoder `enc : X → V` and a fixed deterministic
decoder `llm_det : V → Y`. -/
@[expose]
def fixedDecoderOneBlockCode {X V Y : Type*} (enc : X → V) (llm_det : V → Y) :
    ShannonBlockCode X V Y 1 1 where
  enc x _ := enc (x 0)
  dec v _ := llm_det (v 0)

theorem fixedDecoderOneBlockCode_def {X V Y : Type*} (enc : X → V) (llm_det : V → Y) :
    fixedDecoderOneBlockCode enc llm_det =
      ⟨fun x _ ↦ enc (x 0), fun v _ ↦ llm_det (v 0)⟩ :=
  (rfl)

@[simp]
theorem fixedDecoderOneBlockCode_enc {X V Y : Type*} (enc : X → V) (llm_det : V → Y)
    (x : Fin 1 → X) (i : Fin 1) :
    (fixedDecoderOneBlockCode enc llm_det).enc x i = enc (x 0) :=
  (rfl)

@[simp]
theorem fixedDecoderOneBlockCode_dec {X V Y : Type*} (enc : X → V) (llm_det : V → Y)
    (v : Fin 1 → V) (i : Fin 1) :
    (fixedDecoderOneBlockCode enc llm_det).dec v i = llm_det (v 0) :=
  (rfl)

@[simp]
theorem fixedDecoderOneBlockCode_rate {X V Y : Type*} (enc : X → V) (llm_det : V → Y) :
    (fixedDecoderOneBlockCode enc llm_det).rate = 1 := by
  rw [ShannonBlockCode.rate_def]
  norm_num

/-- A deterministic encoder `enc : X → V` composed with an embedding `embed : V → X` induces a
valid prompt compressor whenever `embed (enc x) ∈ activePrompts len x` for all `x`. -/
theorem isCompressor_deterministic_embed {X V : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (enc : X → V) (embed : V → X)
    (hact : ∀ x, embed (enc x) ∈ activePrompts len x) :
    IsCompressor len (fun x ↦ PMF.pure (embed (enc x))) := by
  classical
  rw [isCompressor_iff_mem_activePrompts]
  intro x m hm
  rw [PMF.pure_apply] at hm
  split_ifs at hm with h
  · exact h ▸ hact x
  · exact False.elim (hm rfl)

/-- Single-letter expected distortion of a `1`-symbol fixed-decoder encoder `enc : X → V` and
fixed deterministic decoder `llm_det : V → Y` against a ground-truth answer function `truth`. -/
theorem fixedDecoder_1block_singleLetter {X V Y : Type*} [Fintype X]
    (P_X : PMF X) (enc : X → V) (llm_det : V → Y) (truth : X → Y) (d : Y → PMF Y → ℝ) :
    shannonBlockDistortion P_X (fun x y_hat ↦ d (truth x) (PMF.pure y_hat))
        (fixedDecoderOneBlockCode enc llm_det) =
      ∑ x : X, (P_X x).toReal * d (truth x) (PMF.pure (llm_det (enc x))) := by
  rw [shannonBlockDistortion_one_block]
  simp

/-- Equality between `1`-block fixed-decoder Shannon distortion over `(X × Q × Y)` and prompt
compression distortion for the deterministic compressor `comp x := PMF.pure (embed (enc x))`. -/
theorem fixedDecoder_1block_eq_compressorDistortion {X Q V Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (enc : X → V) (embed : V → X)
    (llm : X → Q → PMF Y) (llm_det : V → Y)
    (hllm : ∀ v q, llm (embed v) q = PMF.pure (llm_det v))
    (d : Y → PMF Y → ℝ) :
    shannonBlockDistortion P_XQY (fun z y_hat ↦ d z.2.2 (PMF.pure y_hat))
        (fixedDecoderOneBlockCode (fun z : X × Q × Y ↦ enc z.1) llm_det) =
      compressorDistortion P_XQY llm d (fun x ↦ PMF.pure (embed (enc x))) := by
  classical
  rw [shannonBlockDistortion_one_block, compressorDistortion_eq_sum]
  simp only [fixedDecoderOneBlockCode_dec, fixedDecoderOneBlockCode_enc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (embed (enc x))]
  · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hllm]
  · intro m _ hm
    simp [PMF.pure_apply, hm]
  · simp

/-- Equality between `1`-block fixed-decoder Shannon distortion over `X` and prompt compression
distortion when the ground-truth answer under `P_XQY` is a deterministic function `truth` of `X`.
-/
theorem fixedDecoder_1block_eq_compressorDistortion_of_truth {X Q V Y : Type*}
    [Fintype X] [Fintype Q] [Fintype Y]
    (P_XQY : PMF (X × Q × Y)) (enc : X → V) (embed : V → X)
    (llm : X → Q → PMF Y) (llm_det : V → Y)
    (hllm : ∀ v q, llm (embed v) q = PMF.pure (llm_det v))
    (truth : X → Y) (htruth : ∀ x q y, y ≠ truth x → P_XQY (x, q, y) = 0)
    (d : Y → PMF Y → ℝ) :
    shannonBlockDistortion (marginalX P_XQY) (fun x y_hat ↦ d (truth x) (PMF.pure y_hat))
        (fixedDecoderOneBlockCode enc llm_det) =
      compressorDistortion P_XQY llm d (fun x ↦ PMF.pure (embed (enc x))) := by
  rw [← fixedDecoder_1block_eq_compressorDistortion P_XQY enc embed llm llm_det hllm d]
  rw [shannonBlockDistortion_one_block, shannonBlockDistortion_one_block]
  simp only [fixedDecoderOneBlockCode_dec, fixedDecoderOneBlockCode_enc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmarg : (marginalX P_XQY x).toReal = ∑ q : Q, (P_XQY (x, q, truth x)).toReal := by
    rw [marginalX_apply, ENNReal.toReal_sum (fun q _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦
      P_XQY.apply_ne_top _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ENNReal.toReal_sum (fun y _ ↦ P_XQY.apply_ne_top _), Finset.sum_eq_single (truth x)]
    · intro y _ hy
      simp [htruth x q y hy]
    · simp
  rw [hmarg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single (truth x)]
  · intro y _ hy
    simp [htruth x q y hy]
  · simp

end ShannonDistortionRate

end Papers.arxiv_2407_15504
