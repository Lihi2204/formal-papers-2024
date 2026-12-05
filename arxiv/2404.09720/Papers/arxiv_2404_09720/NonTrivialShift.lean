module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import Papers.arxiv_2404_09720.Defs
public import Papers.arxiv_2404_09720.Shifting
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Non-Trivial Shifting Lemma (*arXiv:2404.09720*, Lemma 2.4)

This module proves the repaired Lemma 2.4 (`exists_non_trivial_shifted_of_ge`) of Mingyang
Guo and Hongliang Lu, *"A Stability Result for Almost Perfect Matchings"* (`arXiv:2404.09720`,
*J. Graph Theory* 2026) under interleaved shifts and vertex permutations (`IsShiftPermReachable`).
-/

public section

open Finset

namespace Papers.arxiv_2404_09720

private lemma choose_add_sum_Ico_eq {k a b : ℕ} (hk : 1 ≤ k) (hab : a ≤ b) :
    a.choose k + ∑ j ∈ Finset.Ico a b, j.choose (k - 1) = b.choose k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hch : (m + 1).choose k = m.choose k + m.choose (k - 1) := by
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
      calc (m + 1).choose k = (m + 1).choose ((k - 1) + 1) := by rw [hk_eq]
        _ = m.choose (k - 1) + m.choose ((k - 1) + 1) := Nat.choose_succ_succ m (k - 1)
        _ = m.choose k + m.choose (k - 1) := by rw [hk_eq, add_comm]
    rw [Finset.sum_Ico_succ_top hm, ← add_assoc, ih, hch]

/-! ### 1. Repaired non-trivial shifting via vertex permutations (Lemma 2.4) -/

section RepairedNonTrivialShift

private lemma exists_perm_antitone_linkOne {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∃ σ : Equiv.Perm (Fin n),
      Antitone (fun i : Fin n ↦ #(linkOne (ℱ.image (Finset.map σ.toEmbedding)) i)) := by
  let τ : Equiv.Perm (Fin n) := Tuple.sortDesc fun i : Fin n ↦ #(linkOne ℱ i)
  refine ⟨τ.symm, fun i j hij ↦ ?_⟩
  have h1 : #(linkOne (ℱ.image (Finset.map τ.symm.toEmbedding)) i) = #(linkOne ℱ (τ i)) := by
    have := card_linkOne_image_equiv τ.symm ℱ (τ i)
    simpa only [Equiv.symm_apply_apply] using this
  have h2 : #(linkOne (ℱ.image (Finset.map τ.symm.toEmbedding)) j) = #(linkOne ℱ (τ j)) := by
    have := card_linkOne_image_equiv τ.symm ℱ (τ j)
    simpa only [Equiv.symm_apply_apply] using this
  dsimp only
  rw [h1, h2]
  exact Tuple.antitone_sortDesc (fun i : Fin n ↦ #(linkOne ℱ i)) hij

private lemma card_filter_mem_powersetCard {n k : ℕ} (hk : 1 ≤ k) (v : Fin n) :
    #{A ∈ (univ : Finset (Fin n)).powersetCard k | v ∈ A} = (n - 1).choose (k - 1) := by
  let f : Finset (Fin n) → Finset (Fin n) := insert v
  have himg : {A ∈ (univ : Finset (Fin n)).powersetCard k | v ∈ A} =
      ((univ.erase v).powersetCard (k - 1)).image f := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, f]
    constructor
    · rintro ⟨hAk, hvA⟩
      refine ⟨A.erase v, ⟨fun w hw ↦ mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_univ w⟩,
        by rw [card_erase_of_mem hvA, hAk]⟩, insert_erase hvA⟩
    · rintro ⟨B, ⟨hBv, hBk⟩, rfl⟩
      have hvB : v ∉ B := fun h ↦ (mem_erase.mp (hBv h)).1 rfl
      exact ⟨by rw [card_insert_of_notMem hvB, hBk]; omega, mem_insert_self _ _⟩
  have hinj : Set.InjOn f (((univ.erase v).powersetCard (k - 1)) : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 : v ∉ B₁ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hB₁).1 h)).1 rfl
    have h2 : v ∉ B₂ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hB₂).1 h)).1 rfl
    have := congrArg (fun S ↦ S.erase v) heq
    rwa [erase_insert h1, erase_insert h2] at this
  rw [himg, card_image_of_injOn hinj, card_powersetCard, card_erase_of_mem (mem_univ v),
    card_univ, Fintype.card_fin]

private lemma card_filter_subset_powersetCard_le {n k : ℕ} {P : Finset (Fin n)}
    (hP : #P = 2) :
    #{A ∈ (univ : Finset (Fin n)).powersetCard k | P ⊆ A} ≤ (n - 2).choose (k - 2) := by
  let F : Finset (Finset (Fin n)) := ((univ : Finset (Fin n)).powersetCard k).filter (P ⊆ ·)
  have hinj : Set.InjOn (fun A : Finset (Fin n) ↦ A \ P) (F : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have h1 : P ∪ (A₁ \ P) = A₁ := union_sdiff_of_subset (mem_filter.mp hA₁).2
    have h2 : P ∪ (A₂ \ P) = A₂ := union_sdiff_of_subset (mem_filter.mp hA₂).2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  have himg : F.image (fun A ↦ A \ P) ⊆ (univ \ P).powersetCard (k - 2) := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨hApow, hPA⟩ := mem_filter.mp hA
    have hAk := (mem_powersetCard.mp hApow).2
    refine mem_powersetCard.mpr ⟨fun w hw ↦ mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hw).2⟩, ?_⟩
    rw [card_sdiff_of_subset hPA, hAk, hP]
  calc #F = #(F.image (fun A ↦ A \ P)) := (card_image_of_injOn hinj).symm
    _ ≤ #((univ \ P).powersetCard (k - 2)) := card_le_card himg
    _ = (n - 2).choose (k - 2) := by
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ P), card_univ,
          Fintype.card_fin, hP]

private lemma sum_missing_deg_le_missing_add_choose {n k : ℕ} (hk : 2 ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (W : Finset (Fin n)) :
    ∑ v ∈ W, ((n - 1).choose (k - 1) - #(linkOne ℱ v)) ≤
      (n.choose k - #ℱ) + (#W).choose 2 * (n - 2).choose (k - 2) := by
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  let ℳ : Finset (Finset (Fin n)) := U \ ℱ
  have hℱU : ℱ ⊆ U := fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩
  have hℳ_card : #ℳ = n.choose k - #ℱ := by
    rw [card_sdiff_of_subset hℱU, card_powersetCard, card_univ, Fintype.card_fin]
  have hdeg_missing : ∀ v : Fin n,
      #{A ∈ ℳ | v ∈ A} = (n - 1).choose (k - 1) - #(linkOne ℱ v) := fun v ↦ by
    have hsub : {A ∈ ℱ | v ∈ A} ⊆ {A ∈ U | v ∈ A} := fun A hA ↦
      mem_filter.mpr ⟨hℱU (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
    have hdiff : {A ∈ ℳ | v ∈ A} = {A ∈ U | v ∈ A} \ {A ∈ ℱ | v ∈ A} := by
      ext A; simp only [mem_filter, mem_sdiff, ℳ]; tauto
    rw [hdiff, card_sdiff_of_subset hsub, card_filter_mem_powersetCard (by omega : 1 ≤ k),
      card_linkOne_eq_card_filter]
  let MW : Finset (Finset (Fin n)) := W.biUnion fun v ↦ {A ∈ ℳ | v ∈ A}
  have hMW_sub : MW ⊆ ℳ := biUnion_subset.mpr fun v _ A hA ↦ (mem_filter.mp hA).1
  have hpt : ∀ A ∈ MW, #{v ∈ W | v ∈ A} ≤ 1 + (#{v ∈ W | v ∈ A}).choose 2 := fun A hA ↦ by
    obtain ⟨v₀, hv₀W, hv₀A⟩ := mem_biUnion.mp hA
    have hd_pos : 1 ≤ #{v ∈ W | v ∈ A} :=
      card_pos.mpr ⟨v₀, mem_filter.mpr ⟨hv₀W, (mem_filter.mp hv₀A).2⟩⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd_pos
    have hm2 : (m + 1) * (m + 1 - 1) = m * (m + 1) := by rw [Nat.add_sub_cancel, mul_comm]
    have hm_sq : m ≤ m * m := Nat.le_mul_self m
    have h1 : 2 * (m + 1) ≤ 2 + m * (m + 1) := by nlinarith only [hm_sq]
    have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    rw [hm, Nat.choose_two_right, hm2]
    omega
  have hlhs : ∑ A ∈ MW, #{v ∈ W | v ∈ A} =
      ∑ v ∈ W, ((n - 1).choose (k - 1) - #(linkOne ℱ v)) := by
    calc ∑ A ∈ MW, #{v ∈ W | v ∈ A}
        = ∑ A ∈ MW, ∑ v ∈ W, if v ∈ A then 1 else 0 := by
            refine sum_congr rfl fun A _ ↦ ?_; simp only [card_filter]
      _ = ∑ v ∈ W, ∑ A ∈ MW, if v ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ W, #{A ∈ MW | v ∈ A} := by
            refine sum_congr rfl fun v _ ↦ ?_; simp only [card_filter]
      _ = ∑ v ∈ W, #{A ∈ ℳ | v ∈ A} := by
            refine sum_congr rfl fun v hv ↦ congrArg card ?_
            ext A
            simp only [mem_filter, MW, mem_biUnion]
            exact ⟨fun ⟨⟨_, _, hA⟩, hvA⟩ ↦ ⟨hA.1, hvA⟩,
              fun ⟨hAℳ, hvA⟩ ↦ ⟨⟨v, hv, ⟨hAℳ, hvA⟩⟩, hvA⟩⟩
      _ = ∑ v ∈ W, ((n - 1).choose (k - 1) - #(linkOne ℱ v)) :=
            sum_congr rfl fun v _ ↦ hdeg_missing v
  have hrhs_pairs : ∑ A ∈ MW, (#{v ∈ W | v ∈ A}).choose 2 ≤
      (#W).choose 2 * (n - 2).choose (k - 2) := by
    have hpow_eq : ∀ A : Finset (Fin n),
        (#{v ∈ W | v ∈ A}).choose 2 = ∑ P ∈ W.powersetCard 2, if P ⊆ A then 1 else 0 := fun A ↦ by
      rw [← card_powersetCard]
      have hfeq : ({v ∈ W | v ∈ A}).powersetCard 2 = (W.powersetCard 2).filter (· ⊆ A) := by
        ext P
        simp only [mem_powersetCard, mem_filter, subset_iff]
        exact ⟨fun ⟨h, hc⟩ ↦ ⟨⟨fun x hx ↦ (h hx).1, hc⟩, fun x hx ↦ (h hx).2⟩,
          fun ⟨⟨h1, hc⟩, h2⟩ ↦ ⟨fun x hx ↦ ⟨h1 hx, h2 hx⟩, hc⟩⟩
      rw [hfeq, card_filter]
    calc ∑ A ∈ MW, (#{v ∈ W | v ∈ A}).choose 2
        = ∑ A ∈ MW, ∑ P ∈ W.powersetCard 2, if P ⊆ A then 1 else 0 :=
            sum_congr rfl fun A _ ↦ hpow_eq A
      _ = ∑ P ∈ W.powersetCard 2, ∑ A ∈ MW, if P ⊆ A then 1 else 0 := Finset.sum_comm
      _ = ∑ P ∈ W.powersetCard 2, #{A ∈ MW | P ⊆ A} := by
            refine sum_congr rfl fun P _ ↦ ?_; simp only [card_filter]
      _ ≤ ∑ P ∈ W.powersetCard 2, (n - 2).choose (k - 2) := by
            refine sum_le_sum fun P hP ↦ ?_
            have hsub : {A ∈ MW | P ⊆ A} ⊆ {A ∈ U | P ⊆ A} := fun A hA ↦
              mem_filter.mpr ⟨(mem_sdiff.mp (hMW_sub (mem_filter.mp hA).1)).1,
                (mem_filter.mp hA).2⟩
            exact (card_le_card hsub).trans
              (card_filter_subset_powersetCard_le (mem_powersetCard.mp hP).2)
      _ = (#W).choose 2 * (n - 2).choose (k - 2) := by
            rw [sum_const, card_powersetCard, smul_eq_mul]
  have hsum_pt : ∑ A ∈ MW, #{v ∈ W | v ∈ A} ≤
      #MW + ∑ A ∈ MW, (#{v ∈ W | v ∈ A}).choose 2 := by
    calc ∑ A ∈ MW, #{v ∈ W | v ∈ A}
        ≤ ∑ A ∈ MW, (1 + (#{v ∈ W | v ∈ A}).choose 2) := sum_le_sum hpt
      _ = #MW + ∑ A ∈ MW, (#{v ∈ W | v ∈ A}).choose 2 := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hMW_le : #MW ≤ n.choose k - #ℱ := (card_le_card hMW_sub).trans_eq hℳ_card
  omega

private lemma choose_pred_pred_mul_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n - 1 : ℕ) : ℝ) * (((n - 2).choose (k - 2) : ℕ) : ℝ) =
      ((k - 1 : ℕ) : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
  have hnat : (n - 1) * (n - 2).choose (k - 2) = (k - 1) * (n - 1).choose (k - 1) := by
    have hn2 : n - 1 = (n - 2) + 1 := by omega
    have hk2 : k - 1 = (k - 2) + 1 := by omega
    rw [hn2, hk2, Nat.add_one_mul_choose_eq, mul_comm]
  exact_mod_cast hnat

private lemma strict_choose_sub_choose_lt {n k s : ℕ} (hk : 3 ≤ k) (hn : k * s + k ≤ n) :
    n.choose k - (k * s + k - 2).choose k < (n - (k * s + k - 2)) * (n - 1).choose (k - 1) := by
  let a : ℕ := k * s + k - 2
  have ha_add : a + 2 ≤ n := by dsimp only [a]; omega
  have hsum := choose_add_sum_Ico_eq (by omega : 1 ≤ k) (by omega : a ≤ n)
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < n)] at hsum
  have hfirst_lt : a.choose (k - 1) < (n - 1).choose (k - 1) := by
    have hle1 : a.choose (k - 1) ≤ (n - 2).choose (k - 1) := Nat.choose_le_choose _ (by omega)
    have hpas : (n - 1).choose (k - 1) = (n - 2).choose (k - 1) + (n - 2).choose (k - 2) := by
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      rw [hn2, hk2, Nat.choose_succ_succ, add_comm]
    have hpos : 1 ≤ (n - 2).choose (k - 2) := Nat.choose_pos (by omega)
    omega
  have hrest_le : ∑ j ∈ Finset.Ico (a + 1) n, j.choose (k - 1) ≤
      (n - (a + 1)) * (n - 1).choose (k - 1) := by
    calc ∑ j ∈ Finset.Ico (a + 1) n, j.choose (k - 1)
        ≤ ∑ _j ∈ Finset.Ico (a + 1) n, (n - 1).choose (k - 1) := by
          refine sum_le_sum fun j hj ↦ Nat.choose_le_choose _ ?_
          have := (Finset.mem_Ico.mp hj).2; omega
      _ = (n - (a + 1)) * (n - 1).choose (k - 1) := by simp [Nat.card_Ico]
  have hmul_eq : (1 + (n - (a + 1))) * (n - 1).choose (k - 1) =
      (n - a) * (n - 1).choose (k - 1) := by
    rw [show 1 + (n - (a + 1)) = n - a by omega]
  rw [Nat.add_mul, one_mul] at hmul_eq
  have hle_c : a.choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
  have hsub : n.choose k - a.choose k =
      a.choose (k - 1) + ∑ j ∈ Finset.Ico (a + 1) n, j.choose (k - 1) := by omega
  change n.choose k - a.choose k < (n - a) * (n - 1).choose (k - 1)
  omega

private lemma hasNoIsolatedVertex_coordShift_of_antitone {n k s : ℕ} {β : ℝ} (hk : 3 ≤ k)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / (9 * (k : ℝ))) (hs : 2 * k < s) (hn : k * s + k ≤ n)
    (hup : (n : ℝ) ≤ (1 + β) * (k * s : ℝ) + k - 2) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hnon : HasNoIsolatedVertex ℱ)
    (hcard : (k * s + k - 2).choose k ≤ #ℱ)
    (hant : Antitone (fun i : Fin n ↦ #(linkOne ℱ i)))
    {x y : Fin n} (hxy : x < y)
    (hym : y.val < n - Nat.ceil (3 * β * ((k : ℝ) * (s : ℝ)))) :
    HasNoIsolatedVertex (coordShift x y ℱ) := by
  by_contra hiso
  let c : ℕ := Nat.ceil (3 * β * ((k : ℝ) * (s : ℝ)))
  let m : ℕ := n - c
  let W : Finset (Fin n) := univ \ finInitialSegment n m
  have hc_le_s : c ≤ s := by
    refine Nat.ceil_le.mpr ?_
    have hs_real : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h1 : 3 * β * ((k : ℝ) * (s : ℝ)) ≤ 3 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) := by
      gcongr
    have h2 : 3 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) = (s : ℝ) / 3 := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    linarith only [h1, h2, hs_real]
  have hc_le_n : c ≤ n := by nlinarith only [hk, hs, hn, hc_le_s]
  have hm_le_n : m ≤ n := Nat.sub_le n c
  have hW_card : #W = c := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_finInitialSegment_of_le hm_le_n]
    omega
  obtain ⟨_, _, hlink2, havoid⟩ := shift_stop_two hsz hnon hiso
  have hdeg_xy : #(linkOne ℱ x) + #(linkOne ℱ y) ≤ (n - 2).choose (k - 1) := by
    rw [card_linkOne_add_card_linkOne_eq ℱ hxy.ne, hlink2, card_empty, mul_zero, zero_add]
    exact havoid
  have hyx_deg : #(linkOne ℱ y) ≤ #(linkOne ℱ x) := hant hxy.le
  have hdeg_W : ∀ v ∈ W, 2 * #(linkOne ℱ v) ≤ (n - 2).choose (k - 1) := fun v hv ↦ by
    have hv_ge : m ≤ v.val := by
      have := (mem_sdiff.mp hv).2
      rwa [mem_finInitialSegment, not_lt] at this
    have hyv : y ≤ v := Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le hym hv_ge))
    have hvy : #(linkOne ℱ v) ≤ #(linkOne ℱ y) := hant hyv
    omega
  have hpas : (n - 1).choose (k - 1) = (n - 2).choose (k - 1) + (n - 2).choose (k - 2) := by
    have hn2 : n - 1 = (n - 2) + 1 := by omega
    have hk2 : k - 1 = (k - 2) + 1 := by omega
    rw [hn2, hk2, Nat.choose_succ_succ, add_comm]
  have halpha_v : ∀ v ∈ W,
      (n - 1).choose (k - 1) ≤ 2 * ((n - 1).choose (k - 1) - #(linkOne ℱ v)) := fun v hv ↦ by
    have := hdeg_W v hv
    have hle := card_linkOne_le hsz v
    rw [Fintype.card_fin] at hle
    omega
  have hsum_alpha_nat : c * (n - 1).choose (k - 1) ≤
      2 * ∑ v ∈ W, ((n - 1).choose (k - 1) - #(linkOne ℱ v)) := by
    calc c * (n - 1).choose (k - 1)
        = ∑ _v ∈ W, (n - 1).choose (k - 1) := by rw [sum_const, smul_eq_mul, hW_card]
      _ ≤ ∑ v ∈ W, 2 * ((n - 1).choose (k - 1) - #(linkOne ℱ v)) := sum_le_sum halpha_v
      _ = 2 * ∑ v ∈ W, ((n - 1).choose (k - 1) - #(linkOne ℱ v)) := (mul_sum _ _ _).symm
  have hbonf := sum_missing_deg_le_missing_add_choose (by omega : 2 ≤ k) hsz W
  rw [hW_card] at hbonf
  have hnat_lb : c * (n - 1).choose (k - 1) ≤
      2 * (n.choose k - #ℱ) + 2 * (c.choose 2 * (n - 2).choose (k - 2)) := by omega
  have hreal_lb : (c : ℝ) / 2 * ((n - 1).choose (k - 1) : ℝ) -
      (c.choose 2 : ℝ) * ((n - 2).choose (k - 2) : ℝ) ≤ ((n.choose k - #ℱ : ℕ) : ℝ) := by
    have h1 : (c : ℝ) * ((n - 1).choose (k - 1) : ℝ) ≤
        2 * ((n.choose k - #ℱ : ℕ) : ℝ) +
          2 * ((c.choose 2 : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by
      exact_mod_cast hnat_lb
    linarith only [h1]
  have hc2_le : (c.choose 2 : ℝ) ≤ (c : ℝ) ^ 2 / 2 := by
    have h1 : 2 * c.choose 2 = c * (c - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd
    have h2 : c * (c - 1) ≤ c * c := Nat.mul_le_mul_left c (Nat.sub_le c 1)
    have h3 : 2 * (c.choose 2 : ℝ) ≤ (c : ℝ) ^ 2 := by
      have : 2 * c.choose 2 ≤ c ^ 2 := by nlinarith only [h1, h2]
      exact_mod_cast this
    linarith only [h3]
  have hc_lt_ub : (c : ℝ) < (s : ℝ) / 3 + 1 := by
    have h1 : (c : ℝ) < 3 * β * ((k : ℝ) * (s : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hs_real : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h2 : 3 * β * ((k : ℝ) * (s : ℝ)) ≤ 3 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) := by
      gcongr
    have h3 : 3 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) = (s : ℝ) / 3 := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    linarith only [h1, h2, h3]
  have hc_le_ratio : (c : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (3 * ((k - 1 : ℕ) : ℝ)) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hnat_s : (s + 3) * (k - 1) ≤ n - 1 := by
      have hmul : (s + 3) * (k - 1) + (s - 2 * k + 2) = k * s + k - 1 := by
        zify [show 1 ≤ k by omega, show 2 * k ≤ s by omega,
          show 1 ≤ k * s + k by nlinarith only [hk, hs]]
        ring
      omega
    have hreal_s : ((s : ℝ) + 3) * ((k - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_s
    have hs3_le : (s : ℝ) / 3 + 1 ≤ ((n - 1 : ℕ) : ℝ) / (3 * ((k - 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hreal_s]
    linarith only [hc_lt_ub, hs3_le]
  have hkn : k ≤ n := by nlinarith only [hk, hs, hn]
  have hchoose_rel := choose_pred_pred_mul_eq (by omega : 2 ≤ k) hkn
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hratio_ge : (2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) - (c : ℝ) := by
    have h1 : ((n - 1 : ℕ) : ℝ) / (3 * ((k - 1 : ℕ) : ℝ)) =
        ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) -
          (2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      have hk0 : ((k - 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      field_simp; ring
    linarith only [hc_le_ratio, h1]
  have hcomb_lb : β * ((k : ℝ) * (s : ℝ)) * ((n - 1).choose (k - 1) : ℝ) ≤
      ((n.choose k - #ℱ : ℕ) : ℝ) := by
    have hsub_term : (c.choose 2 : ℝ) * ((n - 2).choose (k - 2) : ℝ) ≤
        ((c : ℝ) ^ 2 / 2) * ((n - 2).choose (k - 2) : ℝ) := by gcongr
    have hc_ge_3βks : 3 * β * ((k : ℝ) * (s : ℝ)) ≤ (c : ℝ) := Nat.le_ceil _
    have halg1 : (c : ℝ) / 2 * ((n - 1).choose (k - 1) : ℝ) -
        ((c : ℝ) ^ 2 / 2) * ((n - 2).choose (k - 2) : ℝ) =
        ((c : ℝ) / 2) * (((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) - (c : ℝ)) *
          ((n - 2).choose (k - 2) : ℝ) := by
      have hk0 : ((k - 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      calc (c : ℝ) / 2 * ((n - 1).choose (k - 1) : ℝ) -
            ((c : ℝ) ^ 2 / 2) * ((n - 2).choose (k - 2) : ℝ)
          = (c : ℝ) / 2 * ((((k - 1 : ℕ) : ℝ) * ((n - 1).choose (k - 1) : ℝ)) /
              ((k - 1 : ℕ) : ℝ) - (c : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by
              field_simp
        _ = (c : ℝ) / 2 * ((((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) /
              ((k - 1 : ℕ) : ℝ) - (c : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by
              rw [← hchoose_rel]
        _ = ((c : ℝ) / 2) * (((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) - (c : ℝ)) *
              ((n - 2).choose (k - 2) : ℝ) := by ring
    have halg2 : ((c : ℝ) / 2) * ((2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
        ((n - 2).choose (k - 2) : ℝ) = ((c : ℝ) / 3) * ((n - 1).choose (k - 1) : ℝ) := by
      have hk0 : ((k - 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      calc ((c : ℝ) / 2) * ((2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            ((n - 2).choose (k - 2) : ℝ)
          = ((c : ℝ) / 3) * ((((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) /
              ((k - 1 : ℕ) : ℝ)) := by ring
        _ = ((c : ℝ) / 3) * ((((k - 1 : ℕ) : ℝ) * ((n - 1).choose (k - 1) : ℝ)) /
              ((k - 1 : ℕ) : ℝ)) := by rw [hchoose_rel]
        _ = ((c : ℝ) / 3) * ((n - 1).choose (k - 1) : ℝ) := by field_simp
    have hmono : ((c : ℝ) / 2) * ((2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
        ((n - 2).choose (k - 2) : ℝ) ≤
        ((c : ℝ) / 2) * (((n - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) - (c : ℝ)) *
          ((n - 2).choose (k - 2) : ℝ) := by
      gcongr
    have hfinal : β * ((k : ℝ) * (s : ℝ)) * ((n - 1).choose (k - 1) : ℝ) ≤
        ((c : ℝ) / 3) * ((n - 1).choose (k - 1) : ℝ) := by
      gcongr; linarith only [hc_ge_3βks]
    linarith only [hreal_lb, hsub_term, halg1, halg2, hmono, hfinal]
  have hstrict_nat := strict_choose_sub_choose_lt hk hn
  have hα_lt_nat : n.choose k - #ℱ < (n - (k * s + k - 2)) * (n - 1).choose (k - 1) := by omega
  have hα_lt_real : ((n.choose k - #ℱ : ℕ) : ℝ) <
      ((n - (k * s + k - 2) : ℕ) : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast hα_lt_nat
  have hdiff_le : ((n - (k * s + k - 2) : ℕ) : ℝ) ≤ β * ((k : ℝ) * (s : ℝ)) := by
    have hks2 : 2 ≤ k * s + k := by nlinarith only [hk, hs]
    have hle : k * s + k - 2 ≤ n := by omega
    rw [Nat.cast_sub hle, Nat.cast_sub hks2]
    push_cast
    linarith only [hup]
  have hub_real : ((n.choose k - #ℱ : ℕ) : ℝ) <
      β * ((k : ℝ) * (s : ℝ)) * ((n - 1).choose (k - 1) : ℝ) := by
    have hnonneg : 0 ≤ ((n - 1).choose (k - 1) : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hdiff_le hnonneg
    linarith only [hα_lt_real, this]
  linarith only [hcomb_lb, hub_real]

/-- **Repaired Lemma 2.4 (`non-trivial-shift`)**: for `k ≥ 3`, `0 < β ≤ 1 / (9 * k)`, and
sufficiently large `s > s₀`, any non-trivial `k`-uniform family `ℱ` on `n` vertices
(`ks + k ≤ n ≤ (1 + β)ks + k - 2`) with `#ℱ ≥ (ks + k - 2).choose k` can be transformed via
left-shifts and vertex permutations (`IsShiftPermReachable`) into a non-trivial family `ℱ'`
shifted on `finInitialSegment n (n - Nat.ceil (3 * β * (k * s : ℝ)))`. -/
theorem exists_non_trivial_shifted_of_ge {k : ℕ} {β : ℝ} (hk : 3 ≤ k) (hβ_pos : 0 < β)
    (hβ_le : β ≤ 1 / (9 * (k : ℝ))) :
    ∃ s₀ : ℕ, ∀ (n s : ℕ), s₀ < s → k * s + k ≤ n →
      (n : ℝ) ≤ (1 + β) * (k * s : ℝ) + k - 2 →
      ∀ (ℱ : Finset (Finset (Fin n))), (ℱ : Set (Finset (Fin n))).Sized k →
        HasNoIsolatedVertex ℱ → (k * s + k - 2).choose k ≤ #ℱ →
        ∃ ℱ' : Finset (Finset (Fin n)),
          IsShiftPermReachable ℱ ℱ' ∧ HasNoIsolatedVertex ℱ' ∧
            IsShiftedOn (finInitialSegment n (n - Nat.ceil (3 * β * (k * s : ℝ)))) ℱ' := by
  refine ⟨2 * k, fun n s hs hn hup ℱ hsz hnon hcard ↦ ?_⟩
  let m : ℕ := n - Nat.ceil (3 * β * ((k : ℝ) * (s : ℝ)))
  let Y : Finset (Fin n) := finInitialSegment n m
  suffices hmain : ∀ (d : ℕ) (𝒜 : Finset (Finset (Fin n))),
      n * (#𝒜) ^ 2 - degreeSqSum 𝒜 = d →
      (𝒜 : Set (Finset (Fin n))).Sized k → HasNoIsolatedVertex 𝒜 →
      (k * s + k - 2).choose k ≤ #𝒜 →
      ∃ ℱ' : Finset (Finset (Fin n)),
        IsShiftPermReachable 𝒜 ℱ' ∧ HasNoIsolatedVertex ℱ' ∧ IsShiftedOn Y ℱ' from
    hmain _ ℱ rfl hsz hnon hcard
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro 𝒜 hd h𝒜sz h𝒜non h𝒜card
    obtain ⟨σ, hant⟩ := exists_perm_antitone_linkOne 𝒜
    let 𝒜₁ : Finset (Finset (Fin n)) := 𝒜.image (Finset.map σ.toEmbedding)
    have hreach₁ : IsShiftPermReachable 𝒜 𝒜₁ := isShiftPermReachable_equiv σ 𝒜
    have h𝒜₁card : #𝒜₁ = #𝒜 := hreach₁.card_eq
    have h𝒜₁sz : (𝒜₁ : Set (Finset (Fin n))).Sized k := hreach₁.sized h𝒜sz
    have h𝒜₁non : HasNoIsolatedVertex 𝒜₁ := (hasNoIsolatedVertex_image_equiv σ 𝒜).mpr h𝒜non
    have h𝒜₁degSq : degreeSqSum 𝒜₁ = degreeSqSum 𝒜 := degreeSqSum_image_equiv σ 𝒜
    by_cases hsh : IsShiftedOn Y 𝒜₁
    · exact ⟨𝒜₁, hreach₁, h𝒜₁non, hsh⟩
    · rw [isShiftedOn_iff] at hsh
      push Not at hsh
      obtain ⟨x, _, y, hyY, hxy, hne⟩ := hsh
      have hdeg_xy : #(linkOne 𝒜₁ y) ≤ #(linkOne 𝒜₁ x) := hant hxy.le
      have hmeaning : degreeSqSum 𝒜₁ < degreeSqSum (coordShift x y 𝒜₁) :=
        isMeaningfulShift_iff.mp (shift_stop_one hxy.ne hdeg_xy hne)
      let 𝒜₂ : Finset (Finset (Fin n)) := coordShift x y 𝒜₁
      have h𝒜₂non : HasNoIsolatedVertex 𝒜₂ :=
        hasNoIsolatedVertex_coordShift_of_antitone hk hβ_pos hβ_le hs hn hup h𝒜₁sz h𝒜₁non
          (h𝒜₁card ▸ h𝒜card) hant hxy (mem_finInitialSegment.mp hyY)
      have h𝒜₂card : #𝒜₂ = #𝒜 := (card_coordShift x y 𝒜₁).trans h𝒜₁card
      have h𝒜₂le : degreeSqSum 𝒜₂ ≤ n * (#𝒜) ^ 2 := by
        simpa only [h𝒜₂card] using degreeSqSum_le 𝒜₂
      have h𝒜₁lt : degreeSqSum 𝒜₁ < n * (#𝒜) ^ 2 := hmeaning.trans_le h𝒜₂le
      have hd_lt : n * (#𝒜₂) ^ 2 - degreeSqSum 𝒜₂ < d := by
        rw [← hd, h𝒜₂card, ← h𝒜₁degSq]
        exact Nat.sub_lt_sub_left h𝒜₁lt hmeaning
      obtain ⟨ℱ', hreach₂, hℱ'non, hℱ'sh⟩ :=
        ih _ hd_lt 𝒜₂ rfl h𝒜₁sz.coordShift h𝒜₂non (h𝒜₂card ▸ h𝒜card)
      exact ⟨ℱ', hreach₁.trans ((isShiftPermReachable_coordShift hxy 𝒜₁).trans hreach₂),
        hℱ'non, hℱ'sh⟩

end RepairedNonTrivialShift

end Papers.arxiv_2404_09720
