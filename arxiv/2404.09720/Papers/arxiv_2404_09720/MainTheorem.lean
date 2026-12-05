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

public import Papers.arxiv_2404_09720.ExtremalFamilies
public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.MultiCrossIntersecting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2404_09720.Defs
import Papers.arxiv_2404_09720.NonTrivialShift
import Papers.arxiv_2404_09720.Shifting
import PaperLib.Combinatorics.SetFamily.SaturatedCliqueBound
import PaperLib.Combinatorics.SetFamily.Shifting
import PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Bounds and Main Stability Theorem (*arXiv:2404.09720*)

This module formalizes Section 3 and the main stability result (Theorem 1.6) of Mingyang Guo and
Hongliang Lu, *"A Stability Result for Almost Perfect Matchings"* (`arXiv:2404.09720`,
*J. Graph Theory* 2026):

1. **Shi–Frankl–Qian cross-intersecting sum bound and extremal characterization (Theorem 3.1)**:
   `sfq_pairwiseCrossIntersecting_sum_le` and `sfq_pairwiseCrossIntersecting_eq_iff`.
2. **Guo–Lu–Peng / Łuczak–Mieczkowska saturated clique bound (Theorem 3.2)**:
   `saturated_clique_bound`.
3. **Main stability theorem (Theorem 1.6)**: `main_stability_thm`, proving that for every `k ≥ 3`,
   sufficiently small `β > 0`, and sufficiently large `s > s₀`, every non-trivial `k`-uniform
   hypergraph on `n` vertices (`k * s + k ≤ n ≤ (1 + β) * k * s + k - 2`) with matching number
   at most `s` has at most `max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s))` edges.
-/

public section

open Finset

namespace Papers.arxiv_2404_09720

/-! ### 1. Section 3 external bounds on `Fin` -/

section ExternalBounds

/-- **Theorem 3.1 (`t-crossintersecting`, inequality)**: if `1 ≤ k`, `2 * k ≤ m`, `2 ≤ t`, and
`𝒜 : Fin t → Finset (Finset (Fin m))` is a tuple of nonempty `k`-uniform pairwise
cross-intersecting families, then
`∑ i, #(𝒜 i) ≤ max (m.choose k - (m - k).choose k + t - 1) (t * (m - 1).choose (k - 1))`. -/
theorem sfq_pairwiseCrossIntersecting_sum_le {m k t : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m)
    (ht : 2 ≤ t) {𝒜 : Fin t → Finset (Finset (Fin m))} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset (Fin m))).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset (Fin m))))) :
    ∑ i : Fin t, #(𝒜 i) ≤
      max (m.choose k - (m - k).choose k + t - 1) (t * (m - 1).choose (k - 1)) := by
  simpa only [Fintype.card_fin] using
    sum_card_le_of_pairwiseCrossIntersecting_coe hk (α := Fin m) (by simpa using hm)
      (by simpa using ht) hne hsz (pairwiseCrossIntersecting_image_coe.mpr hcross)

/-- **Theorem 3.1 (`t-crossintersecting`, equality)**: under the hypotheses of
`sfq_pairwiseCrossIntersecting_sum_le`, equality holds if and only if
`IsCrossIntersectingSumExtremalTuple k 𝒜`. -/
theorem sfq_pairwiseCrossIntersecting_eq_iff {m k t : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m)
    (ht : 2 ≤ t) {𝒜 : Fin t → Finset (Finset (Fin m))} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset (Fin m))).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset (Fin m))))) :
    ∑ i : Fin t, #(𝒜 i) =
        max (m.choose k - (m - k).choose k + t - 1) (t * (m - 1).choose (k - 1)) ↔
      IsCrossIntersectingSumExtremalTuple k 𝒜 := by
  simpa only [Fintype.card_fin] using
    sum_card_eq_iff_isCrossIntersectingSumExtremalTuple hk (α := Fin m) (ι := Fin t)
      (by simpa using hm) (by simpa using ht) hne hsz hcross

/-- **Theorem 3.2 (`big-clique`)**: for every `k ≥ 3`, there exist `ε > 0` and `n₀ > 0` such that
every `s`-matching-saturated `k`-uniform hypergraph `ℱ` on `Fin n` with `n₀ < n`,
`n * (1 / k - 1 / (2 * k ^ 2)) - 1 < s ≤ (n - k + 1) / k`, and
`(1 - ε) * (k * s) ≤ setCliqueNum k ℱ ≤ k * s + k - 3` satisfies
`(#ℱ : ℝ) ≤ (k * s + k - 1).choose k - 3.98 * (Nat.floor ((1 - ε) * (k * s))).choose (k - 1) +
(2 + 8 * ε * k ^ 4) * n.choose (k - 1)`. -/
theorem saturated_clique_bound {k : ℕ} (hk : 3 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ ⦃n s : ℕ⦄, n₀ < n →
        ((n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) →
        (s : ℝ) ≤ ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ) →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          IsSetMatchingSaturated k s ℱ →
          (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) →
          setCliqueNum k ℱ ≤ k * s + k - 3 →
          (#ℱ : ℝ) ≤ ((k * s + k - 1).choose k : ℝ) -
            (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) +
            (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) := by
  obtain ⟨ε, hε, n₀, hn₀, hbound⟩ :=
    exists_eps_card_le_of_isSetMatchingSaturated_setCliqueNum_le k hk
  refine ⟨ε, hε, n₀, hn₀, fun n s hn hs1 hs2 ℱ hsat hcl1 hcl2 ↦ ?_⟩
  simpa only [Fintype.card_fin] using
    hbound (α := Fin n) (by simpa using hn) (by simpa using hs1) (by simpa using hs2)
      hsat hcl1 hcl2

end ExternalBounds

/-! ### 2. Auxiliary shifting, clique-matching, and binomial lemmas -/

section Helpers

private def finInitialSegmentOrderIso {n m : ℕ} (hmn : m ≤ n) :
    finInitialSegment n m ≃o Fin m where
  toFun y := ⟨y.1.val, mem_finInitialSegment.mp y.2⟩
  invFun i := ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, mem_finInitialSegment.mpr i.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := Iff.rfl

private lemma isShiftedOn_univ_image_finInitialSegmentOrderIso {n m : ℕ} (hmn : m ≤ n)
    {ℱ' : Finset (Finset (Fin n))} (hsh : IsShiftedOn (finInitialSegment n m) ℱ') :
    IsShiftedOn (univ : Finset (Fin m))
      ((induceSubtype (finInitialSegment n m) ℱ').image
        (Finset.map (finInitialSegmentOrderIso hmn).toEquiv.toEmbedding)) := by
  let Y := finInitialSegment n m
  let e := finInitialSegmentOrderIso hmn
  rw [isShiftedOn_univ_iff, isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij B hB hj hi
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  have hjA : e.symm j ∈ A := by
    obtain ⟨a, haA, haj⟩ := mem_map.mp hj
    exact (e.injective (haj.trans (e.apply_symm_apply j).symm)) ▸ haA
  have hiA : e.symm i ∉ A := fun h ↦ hi (mem_map.mpr ⟨e.symm i, h, e.apply_symm_apply i⟩)
  let emb : Y ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hxF : (e.symm i).1 ∉ A.map emb := fun h ↦ by
    obtain ⟨a, haA, hax⟩ := mem_map.mp h
    exact hiA ((Subtype.ext hax : a = e.symm i) ▸ haA)
  have hF' := hsh.insert_erase_mem (e.symm i).2 (e.symm j).2 (e.symm.lt_iff_lt.mpr hij)
    (mem_induceSubtype.mp hA) (mem_map_of_mem emb hjA) hxF
  let A' : Finset Y := insert (e.symm i) (A.erase (e.symm j))
  have hA'mem : A' ∈ induceSubtype Y ℱ' := by
    rw [mem_induceSubtype]
    change A'.map emb ∈ ℱ'
    rwa [show A'.map emb = insert (e.symm i).1 ((A.map emb).erase (e.symm j).1) by
      rw [map_insert, map_erase]; rfl]
  have hB' : A'.map e.toEquiv.toEmbedding = insert i ((A.map e.toEquiv.toEmbedding).erase j) := by
    rw [map_insert, map_erase]; simp [e.apply_symm_apply]
  exact hB' ▸ mem_image_of_mem _ hA'mem

private lemma setCliqueNum_induceSubtype_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (S : Finset α) (ℱ : Finset (Finset α)) :
    setCliqueNum k (induceSubtype S ℱ) ≤ setCliqueNum k ℱ := by
  obtain ⟨U, hUcl, hUcard⟩ := exists_isSetClique_card_eq_setCliqueNum hk (induceSubtype S ℱ)
  let emb : S ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hVcl : IsSetClique k ℱ (U.map emb) := isSetClique_iff.mpr fun A hAV hAk ↦ by
    have hAS : A ⊆ S := fun x hx ↦ by obtain ⟨y, _, rfl⟩ := mem_map.mp (hAV hx); exact y.2
    let B : Finset S := A.subtype (· ∈ S)
    have hBV : B.map emb = A := by
      ext x; simp only [B, emb, mem_map, Function.Embedding.coeFn_mk, mem_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨hAS hxA, hxA⟩⟩
    have hBU : B ⊆ U := fun y hyB ↦ by
      obtain ⟨z, hzU, hz⟩ := mem_map.mp (hAV (mem_subtype.mp hyB))
      exact (Subtype.ext hz : z = y) ▸ hzU
    exact hBV ▸ mem_induceSubtype.mp
      (isSetClique_iff.mp hUcl hBU (by rw [← card_map emb, hBV, hAk]))
  calc setCliqueNum k (induceSubtype S ℱ) = #U := hUcard.symm
    _ = #(U.map emb) := (card_map emb).symm
    _ ≤ setCliqueNum k ℱ := card_le_setCliqueNum_of_isSetClique hVcl

private lemma exists_pairwiseDisjoint_powersetCard_of_card_eq_mul
    {α : Type*} {k : ℕ} (hk : 1 ≤ k) :
    ∀ t : ℕ, ∀ S : Finset α, #S = k * t →
      ∃ M : Finset (Finset α),
        M ⊆ S.powersetCard k ∧ (M : Set (Finset α)).PairwiseDisjoint id ∧ #M = t := by
  classical
  intro t; induction t with
  | zero =>
    intro S _; exact ⟨∅, empty_subset _, coe_empty ▸ Set.pairwiseDisjoint_empty, card_empty⟩
  | succ t ih =>
    intro S hS
    have hmul : k * (t + 1) = k * t + k := by ring
    obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq (by omega : k ≤ #S)
    have hSA : #(S \ A) = k * t := by rw [card_sdiff_of_subset hAS, hS, hAk]; omega
    obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ := ih (S \ A) hSA
    have hAM₀ : A ∉ M₀ := fun hmem ↦ by
      obtain ⟨x, hxA⟩ := card_pos.mp (by omega : 0 < #A)
      exact Finset.disjoint_left.mp disjoint_sdiff_self_right hxA
        ((mem_powersetCard.mp (hM₀sub hmem)).1 hxA)
    refine ⟨insert A M₀, insert_subset (mem_powersetCard.mpr ⟨hAS, hAk⟩)
        (hM₀sub.trans (powersetCard_mono sdiff_subset)),
      (by rw [coe_insert]; exact hM₀disj.insert fun B hB _ ↦
        disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp (hM₀sub hB)).1),
      by rw [card_insert_of_notMem hAM₀, hM₀card]⟩

private lemma exists_isSetMatching_of_isSetClique_of_mul_le_card
    {α : Type*} {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)} {S : Finset α}
    (hS : IsSetClique k ℱ S) {t : ℕ} (hcard : k * t ≤ #S) :
    ∃ M : Finset (Finset α), IsSetMatching M ℱ ∧ #M = t ∧ ∀ ⦃A⦄, A ∈ M → A ⊆ S := by
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hcard
  obtain ⟨M, hMsub, hMdisj, hMcard⟩ :=
    exists_pairwiseDisjoint_powersetCard_of_card_eq_mul hk t T hTcard
  refine ⟨M, (isSetMatching_def M ℱ).mpr ⟨fun A hA ↦ isSetClique_iff.mp hS
      ((mem_powersetCard.mp (hMsub hA)).1.trans hTS) (mem_powersetCard.mp (hMsub hA)).2, hMdisj⟩,
    hMcard, fun A hA ↦ (mem_powersetCard.mp (hMsub hA)).1.trans hTS⟩

private lemma two_pow_ge_eight {k : ℕ} (hk : 3 ≤ k) : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
  exact_mod_cast (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) hk)

private lemma choose_real_le_pow_div_factorial (m r : ℕ) :
    (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) := by
  have hnat : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr (by exact_mod_cast hnat)

private lemma two_pow_pred_le_two_mul_factorial_pred {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k - 1) ≤ 2 * (k - 1).factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : m - 1 + 1 = m := by omega
    rw [Nat.add_sub_cancel]
    calc 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [← hm1, pow_succ']
      _ ≤ 2 * (2 * (m - 1).factorial) := Nat.mul_le_mul_left 2 ih
      _ ≤ m * (2 * (m - 1).factorial) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((m - 1 + 1) * (m - 1).factorial) := by rw [hm1]; ring
      _ = 2 * m.factorial := by rw [← Nat.factorial_succ, hm1]

private lemma real_choose_ratio_bound {n a r : ℕ} (ha : r ≤ a) (han : a ≤ n) (hn : 0 < n) :
    ((a - (r : ℝ)) / (n : ℝ)) ^ r * (n.choose r : ℝ) ≤ (a.choose r : ℝ) := by
  have hdesc : ∀ j : ℕ, j ≤ r →
      (a - (r : ℝ)) ^ j * (n.descFactorial j : ℝ) ≤ (n : ℝ) ^ j * (a.descFactorial j : ℝ) := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      have hjr : j ≤ r := Nat.le_of_succ_le hj
      have ha_sub : (0 : ℝ) ≤ a - (r : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr ha)
      have hfactor : (a - (r : ℝ)) * ((n - j : ℕ) : ℝ) ≤ (n : ℝ) * ((a - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hjr.trans (ha.trans han)), Nat.cast_sub (hjr.trans ha)]
        have : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hjr
        have : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr han
        nlinarith
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        pow_succ, pow_succ]
      calc (a - (r : ℝ)) ^ j * (a - (r : ℝ)) * (((n - j : ℕ) : ℝ) * (n.descFactorial j : ℝ))
          = ((a - (r : ℝ)) * ((n - j : ℕ) : ℝ)) *
              ((a - (r : ℝ)) ^ j * (n.descFactorial j : ℝ)) := by ring
        _ ≤ ((n : ℝ) * ((a - j : ℕ) : ℝ)) * ((n : ℝ) ^ j * (a.descFactorial j : ℝ)) :=
            mul_le_mul hfactor (ih hjr) (by positivity) (by positivity)
        _ = (n : ℝ) ^ j * (n : ℝ) * (((a - j : ℕ) : ℝ) * (a.descFactorial j : ℝ)) := by ring
  have hr := hdesc r le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul] at hr
  have hr' : (a - (r : ℝ)) ^ r * (n.choose r : ℝ) ≤ (n : ℝ) ^ r * (a.choose r : ℝ) :=
    le_of_mul_le_mul_left (by linarith only [hr]) (Nat.cast_pos.mpr (Nat.factorial_pos r))
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) r)]
  linarith only [hr']

private lemma main_stability_step2_clique {k : ℕ} (hk : 3 ≤ k) {ε β : ℝ}
    (hβ_pos : 0 < β) (hβ_le_nine : β ≤ 1 / (9 * (k : ℝ)))
    (h4β : 4 * β < ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ))) {s₁ : ℕ}
    (hLC : ∀ (η : ℝ), 0 < η → η < ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) →
      ∀ (n s : ℕ), s₁ < s → (1 - η) * (k * s : ℝ) ≤ n →
        (n : ℝ) ≤ (1 + η) * (k * s : ℝ) + k - 2 →
        ∀ (ℱ : Finset (Finset (Fin n))), (ℱ : Set (Finset (Fin n))).Sized k →
          ((k * s + k - 2).choose k : ℝ) - 3 * η * ((k * s : ℝ) ^ k) < #ℱ →
          IsShiftedOn (univ : Finset (Fin n)) ℱ → (1 - ε) * (k * s : ℝ) ≤ setCliqueNum k ℱ)
    {n s : ℕ} (hs₁ : s₁ < s) (hs2 : 2 ≤ s) (hβks : 1 ≤ β * (k : ℝ) * (s : ℝ))
    (hn_lo : k * s + k ≤ n) (hn_hi : (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2)
    {ℱ' : Finset (Finset (Fin n))} (hsz' : (ℱ' : Set (Finset (Fin n))).Sized k)
    (hcard' : (k * s + k - 2).choose k < #ℱ')
    (hshY : IsShiftedOn (finInitialSegment n (n - Nat.ceil (3 * β * (k * s : ℝ)))) ℱ') :
    (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ' : ℝ) := by
  let c : ℕ := Nat.ceil (3 * β * ((k : ℝ) * (s : ℝ)))
  let m : ℕ := n - c
  let Y : Finset (Fin n) := finInitialSegment n m
  let η : ℝ := 4 * β
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hks_pos : (0 : ℝ) < (k : ℝ) * (s : ℝ) := by positivity
  have hc_ge : 3 * β * ((k : ℝ) * (s : ℝ)) ≤ (c : ℝ) := Nat.le_ceil _
  have hc_lt : (c : ℝ) < 3 * β * ((k : ℝ) * (s : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc_le_4β : (c : ℝ) ≤ η * ((k : ℝ) * (s : ℝ)) := by
    change (c : ℝ) ≤ 4 * β * ((k : ℝ) * (s : ℝ)); linarith only [hc_lt, hβks]
  have hc_le_n : c ≤ n := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h1 : 4 * β * ((k : ℝ) * (s : ℝ)) ≤ 4 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) := by
      gcongr
    have h2 : 4 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) = (4 / 9 : ℝ) * (s : ℝ) := by
      field_simp
    have hsn : (s : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((by nlinarith only [hk, hs2] : s ≤ k * s + k).trans hn_lo)
    exact_mod_cast (by linarith only [hc_le_4β, h1, h2, hs_real, hsn] : (c : ℝ) ≤ n)
  have hm_le_n : m ≤ n := Nat.sub_le n c
  have hm_cast : (m : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc_le_n
  have hm_lo : (1 - η) * ((k : ℝ) * (s : ℝ)) ≤ (m : ℝ) := by
    nlinarith only [hm_cast, (by exact_mod_cast hn_lo : (k : ℝ) * (s : ℝ) + k ≤ n),
      hc_lt, hk_real]
  have hn_hi' : (n : ℝ) ≤ (1 + β) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2 := by
    simpa [Nat.cast_mul] using hn_hi
  have hm_hi : (m : ℝ) ≤ (1 + η) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2 := by
    nlinarith only [hm_cast, hn_hi', hc_ge, hβ_pos, hks_pos]
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) * (s : ℝ)) := by
    rw [Nat.cast_sub (by nlinarith only [hk, hs2, hn_lo] : 1 ≤ n), Nat.cast_one]
    have hβ27 : β ≤ 1 / 27 :=
      hβ_le_nine.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hk_real]))
    have hβks2 : β * ((k : ℝ) * (s : ℝ)) ≤ (1 / 27 : ℝ) * ((k : ℝ) * (s : ℝ)) := by gcongr
    linarith only [hn_hi', hβks2, hks_pos,
      (by nlinarith only [hk_real, hs_real] : (k : ℝ) ≤ (1 / 2 : ℝ) * ((k : ℝ) * (s : ℝ)))]
  have hchoose_ub : (((n - 1).choose (k - 1) : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (s : ℝ)) ^ (k - 1) := by
    have htwo : (2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ 2 :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
        (by exact_mod_cast two_pow_pred_le_two_mul_factorial_pred hk)
    have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc (((n - 1).choose (k - 1) : ℕ) : ℝ)
        ≤ ((n - 1 : ℕ) : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
          choose_real_le_pow_div_factorial (n - 1) (k - 1)
      _ ≤ (2 * ((k : ℝ) * (s : ℝ))) ^ (k - 1) / ((k - 1).factorial : ℝ) := by gcongr
      _ = ((2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((k : ℝ) * (s : ℝ)) ^ (k - 1) := by
          rw [mul_pow]; ring
      _ ≤ 2 * ((k : ℝ) * (s : ℝ)) ^ (k - 1) := by gcongr
  have hℱ'_le_nat : #ℱ' ≤ #(induceSubtype Y ℱ') + c * (n - 1).choose (k - 1) := by
    have hsub := card_sub_card_induceSubfamily_le hsz' Y
    have hcompl : #(univ \ Y) = c := by
      rw [card_sdiff_of_subset (subset_univ Y), card_univ, Fintype.card_fin,
        card_finInitialSegment_of_le hm_le_n]; omega
    rw [← card_induceSubtype, hcompl] at hsub; omega
  have hloss_real : (c : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) <
      3 * η * ((k : ℝ) * (s : ℝ)) ^ k := by
    have hks_pow : ((k : ℝ) * (s : ℝ)) * ((k : ℝ) * (s : ℝ)) ^ (k - 1) =
        ((k : ℝ) * (s : ℝ)) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hmul : (c : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) ≤
        2 * η * ((k : ℝ) * (s : ℝ)) ^ k :=
      calc (c : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ)
          ≤ (η * ((k : ℝ) * (s : ℝ))) * (2 * ((k : ℝ) * (s : ℝ)) ^ (k - 1)) :=
            mul_le_mul hc_le_4β hchoose_ub (by positivity) (by positivity)
        _ = 2 * η * ((k : ℝ) * (s : ℝ)) ^ k := by rw [← hks_pow]; ring
    linarith only [hmul, (by positivity : 0 < η * ((k : ℝ) * (s : ℝ)) ^ k)]
  let e := finInitialSegmentOrderIso hm_le_n
  let 𝒢 : Finset (Finset (Fin m)) :=
    (induceSubtype Y ℱ').image (Finset.map e.toEquiv.toEmbedding)
  have h𝒢_lb : ((k * s + k - 2).choose k : ℝ) - 3 * η * ((k * s : ℝ) ^ k) < (#𝒢 : ℝ) := by
    rw [card_image_map_toEmbedding e.toEquiv _]
    linarith only [(by exact_mod_cast hcard' : ((k * s + k - 2).choose k : ℝ) < (#ℱ' : ℝ)),
      (by exact_mod_cast hℱ'_le_nat : (#ℱ' : ℝ) ≤ (#(induceSubtype Y ℱ') : ℝ) +
        (c : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ)), hloss_real]
  have hcl_𝒢 := hLC η (by positivity) h4β m s hs₁ hm_lo hm_hi 𝒢
    (sized_image_map_toEmbedding_iff.mpr (sized_induceSubtype Y hsz')) h𝒢_lb
    (isShiftedOn_univ_image_finInitialSegmentOrderIso hm_le_n hshY)
  have hcl_le : (setCliqueNum k 𝒢 : ℝ) ≤ (setCliqueNum k ℱ' : ℝ) := Nat.cast_le.mpr (by
    rw [setCliqueNum_image_equiv e.toEquiv k (induceSubtype Y ℱ')]
    exact setCliqueNum_induceSubtype_le (by omega) Y ℱ')
  simpa [Nat.cast_mul] using hcl_𝒢.trans hcl_le

private lemma main_stability_case_clique_ge {n k s : ℕ} (hk : 3 ≤ k) (hn : k * s + k ≤ n)
    {ℱ'' : Finset (Finset (Fin n))} (hsz : (ℱ'' : Set (Finset (Fin n))).Sized k)
    (hnon : HasNoIsolatedVertex ℱ'') (hm : setMatchingNum ℱ'' ≤ s)
    (hcl : k * s + k - 1 ≤ setCliqueNum k ℱ'') : False := by
  obtain ⟨U, hUcl, hUcard⟩ := exists_isSetClique_card_eq_setCliqueNum (by omega : 1 ≤ k) ℱ''
  obtain ⟨U', hU'U, hU'card⟩ := exists_subset_card_eq (hcl.trans hUcard.symm.le)
  obtain ⟨x, hx_sdiff⟩ : (univ \ U').Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ U'), card_univ, Fintype.card_fin, hU'card]
    omega
  have hxU' : x ∉ U' := (mem_sdiff.mp hx_sdiff).2
  obtain ⟨F, hF, hxF⟩ := hasNoIsolatedVertex_iff.mp hnon x
  have hFU'_le : #(U' ∩ F) ≤ k - 1 := by
    have hsub : U' ∩ F ⊆ F.erase x := fun y hy ↦
      mem_erase.mpr ⟨fun hyx ↦ hxU' (hyx ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩
    calc #(U' ∩ F) ≤ #(F.erase x) := card_le_card hsub
      _ = k - 1 := by rw [card_erase_of_mem hxF, hsz hF]
  have hdiff_ge : k * s ≤ #(U' \ F) := by
    have h := card_sdiff_add_card_inter U' F; rw [hU'card] at h; omega
  obtain ⟨M₀, hM₀, hM₀card, hM₀sub⟩ :=
    exists_isSetMatching_of_isSetClique_of_mul_le_card (by omega : 1 ≤ k)
      ((hUcl.subset hU'U).subset sdiff_subset) hdiff_ge
  have hFM₀ : F ∉ M₀ := fun hmem ↦ by
    obtain ⟨y, hyF⟩ := card_pos.mp (by rw [hsz hF]; omega : 0 < #F)
    exact (mem_sdiff.mp (hM₀sub hmem hyF)).2 hyF
  have hM : IsSetMatching (insert F M₀) ℱ'' := by
    rw [isSetMatching_def, coe_insert]
    exact ⟨insert_subset hF hM₀.1,
      hM₀.2.insert fun A hA _ ↦ (disjoint_sdiff_self_left.mono_left (hM₀sub hA)).symm⟩
  have hle := le_setMatchingNum_of_isSetMatching hM
  rw [card_insert_of_notMem hFM₀, hM₀card] at hle; omega

private lemma main_stability_case_clique_le {n k s : ℕ} (hk : 3 ≤ k) (hs : 40 * k < s)
    (hn : k * s + k ≤ n) {ε δ β : ℝ} (hε_pos : 0 < ε) (hε_le_δ : ε ≤ δ)
    (hδ_eq : δ = 1 / (1000 * (2 : ℝ) ^ k * (k : ℝ) ^ 4))
    (hβ_le_nine : β ≤ 1 / (9 * (k : ℝ))) (hβ_le_δ : β ≤ δ)
    (hn_hi : (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2)
    {ℱ'' : Finset (Finset (Fin n))} (hsat : IsSetMatchingSaturated k s ℱ'')
    (hcl_lo : (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ'' : ℝ))
    (hcl_hi : setCliqueNum k ℱ'' ≤ k * s + k - 3)
    (hcard_gt : ((k * s + k - 2).choose k : ℝ) < (#ℱ'' : ℝ))
    (hSCB : ((Fintype.card (Fin n) : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) →
      (s : ℝ) ≤ ((Fintype.card (Fin n) : ℝ) - (k : ℝ) + 1) / (k : ℝ) →
      IsSetMatchingSaturated k s ℱ'' →
      (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ'' : ℝ) →
      setCliqueNum k ℱ'' ≤ k * s + k - 3 →
      (#ℱ'' : ℝ) ≤ ((k * s + k - 1).choose k : ℝ) -
        (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) +
        (2 + 8 * ε * (k : ℝ) ^ 4) * ((Fintype.card (Fin n)).choose (k - 1) : ℝ)) : False := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_real : (120 : ℝ) < (s : ℝ) := by exact_mod_cast (by nlinarith only [hk, hs] : 120 < s)
  have h40k : (40 : ℝ) * (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hn_pos : 0 < n := by nlinarith only [hk, hs, hn]
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2k_ge : (8 : ℝ) ≤ (2 : ℝ) ^ k := two_pow_ge_eight hk
  have hk4_ge : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    exact_mod_cast (by decide : 81 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hk 4)
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hε_lt_δ : ε ≤ 1 / 648000 := hε_le_δ.trans (hδ_eq ▸ one_div_le_one_div_of_le
    (by norm_num) (by nlinarith only [h2k_ge, hk4_ge]))
  have hn_hi' : (n : ℝ) ≤ (1 + β) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2 := by
    simpa [Nat.cast_mul] using hn_hi
  have hs_lb : ((Fintype.card (Fin n) : ℝ) *
      (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) := by
    rw [Fintype.card_fin]
    have hcoeff : 0 ≤ 1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hk_pos (by nlinarith only [hk_real]))
    have hsub : (n : ℝ) ≤ (1 + 1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2 := by
      have : β * ((k : ℝ) * (s : ℝ)) ≤ (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) := by gcongr
      linarith only [hn_hi', this]
    have halg : ((1 + 1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2) *
        (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 - (s : ℝ) =
        -((7 * (k : ℝ) + 1) * (s : ℝ) + 45 * (k : ℝ) - 18) / (18 * (k : ℝ) ^ 2) := by
      have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp; ring
    have hneg : -((7 * (k : ℝ) + 1) * (s : ℝ) + 45 * (k : ℝ) - 18) / (18 * (k : ℝ) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith only [hk_real, hs_real]) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hsub hcoeff, halg, hneg]
  have hs_ub : (s : ℝ) ≤ ((Fintype.card (Fin n) : ℝ) - (k : ℝ) + 1) / (k : ℝ) := by
    rw [Fintype.card_fin, le_div_iff₀ hk_pos]
    linarith only [(by exact_mod_cast hn : (k : ℝ) * (s : ℝ) + (k : ℝ) ≤ (n : ℝ))]
  have hscb := hSCB hs_lb hs_ub hsat hcl_lo hcl_hi
  rw [Fintype.card_fin] at hscb
  let a : ℕ := Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))
  have ha_gt : (1 - ε) * ((k : ℝ) * (s : ℝ)) - 1 < (a : ℝ) := by
    dsimp only [a]; simpa [Nat.cast_mul] using Nat.sub_one_lt_floor _
  have ha_le : (a : ℝ) ≤ (1 - ε) * ((k : ℝ) * (s : ℝ)) := by
    have hnn := mul_nonneg (by linarith only [hε_lt_δ] : 0 ≤ 1 - ε) (Nat.cast_nonneg (k * s))
    dsimp only [a]; simpa [Nat.cast_mul] using Nat.floor_le hnn
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hka : k - 1 ≤ a := by
    rw [← Nat.cast_le (α := ℝ)]
    have hmul1 : (0.99 : ℝ) * ((k : ℝ) * (s : ℝ)) ≤ (1 - ε) * ((k : ℝ) * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_lt_δ]) (by positivity)
    linarith only [hk_sub, hmul1,
      (by nlinarith only [hk_real, hs_real] : (k : ℝ) ≤ (0.99 : ℝ) * ((k : ℝ) * (s : ℝ))), ha_gt]
  have hks_le_n : (k : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k * s ≤ n)
  have han : a ≤ n := Nat.cast_le.mp (by
    have hnn : 0 ≤ (k : ℝ) * (s : ℝ) := by positivity
    nlinarith only [ha_le, hε_pos, hnn, hks_le_n] : (a : ℝ) ≤ (n : ℝ))
  have hratio := real_choose_ratio_bound hka han hn_pos
  let t : ℝ := ((n : ℝ) - (a : ℝ) + ((k - 1 : ℕ) : ℝ)) / (n : ℝ)
  have ht_eq : 1 - t = ((a : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := hn_real_pos.ne'; simp only [t]; field_simp; ring
  have ht_le1 : t ≤ 1 := by
    have : 0 ≤ 1 - t := ht_eq ▸ div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hka)) hn_real_pos.le
    linarith only [this]
  have ht_nonneg : 0 ≤ t :=
    div_nonneg (by have : (a : ℝ) ≤ n := Nat.cast_le.mpr han; positivity) hn_real_pos.le
  have ht_ub : t ≤ 2 * δ + 2 * (k : ℝ) / (n : ℝ) := by
    rw [div_le_iff₀ hn_real_pos]
    have h1 : β * ((k : ℝ) * (s : ℝ)) ≤ δ * ((k : ℝ) * (s : ℝ)) := by gcongr
    have h2 : ε * ((k : ℝ) * (s : ℝ)) ≤ δ * ((k : ℝ) * (s : ℝ)) := by gcongr
    have h3 : δ * ((k : ℝ) * (s : ℝ)) ≤ δ * (n : ℝ) := by gcongr
    have hn0 : (n : ℝ) ≠ 0 := hn_real_pos.ne'
    linarith only [hn_hi', ha_gt, h1, h2, h3, hk_sub,
      (by simp only [t, hk_sub]; field_simp; ring : t * (n : ℝ) = (n : ℝ) - a + k - 1),
      (by field_simp : (2 * δ + 2 * (k : ℝ) / n) * n = 2 * δ * n + 2 * k)]
  have hkt_le : ((k - 1 : ℕ) : ℝ) * t ≤ 0.06 := by
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hkn : 2 * (k : ℝ) / (n : ℝ) ≤ 2 / (s : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * k)
        (by positivity) hks_le_n
      linarith only [h1, (by field_simp : 2 * (k : ℝ) / ((k : ℝ) * s) = 2 / s)]
    have hkδ : 2 * (k : ℝ) * δ ≤ 0.01 := by
      have hk3 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by
        exact_mod_cast (by decide : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hk 3)
      linarith only [(by rw [hδ_eq]; field_simp :
        2 * (k : ℝ) * δ = 2 / (1000 * (2 : ℝ) ^ k * (k : ℝ) ^ 3)),
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
          (by nlinarith only [h2k_ge, hk3] : (216000 : ℝ) ≤ 1000 * (2 : ℝ) ^ k * k ^ 3)]
    have hks_inv : 2 * (k : ℝ) / (s : ℝ) ≤ 0.05 :=
      (div_le_iff₀ hs_pos).mpr (by linarith only [h40k])
    calc ((k - 1 : ℕ) : ℝ) * t ≤ (k : ℝ) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hk_sub]) ht_nonneg
      _ ≤ (k : ℝ) * (2 * δ + 2 * (k : ℝ) / (n : ℝ)) := by gcongr
      _ ≤ (k : ℝ) * (2 * δ + 2 / (s : ℝ)) := by gcongr
      _ = 2 * (k : ℝ) * δ + 2 * (k : ℝ) / (s : ℝ) := by ring
      _ ≤ 0.06 := by linarith only [hkδ, hks_inv]
  have hpow_ge : (0.94 : ℝ) ≤ (((a : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ)) ^ (k - 1) := by
    have hbern := one_add_mul_le_pow (a := -t) (by linarith only [ht_le1]) (k - 1)
    have hpow : (1 - t) ^ (k - 1) ≤ (((a : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ (by linarith only [ht_le1]) (by linarith only [ht_eq]) (k - 1)
    linarith only [hbern, hkt_le, hpow,
      (by ring : 1 + ((k - 1 : ℕ) : ℝ) * (-t) = 1 - ((k - 1 : ℕ) : ℝ) * t),
      (by ring : (1 + (-t)) ^ (k - 1) = (1 - t) ^ (k - 1))]
  have hnc_nn : (0 : ℝ) ≤ (n.choose (k - 1) : ℝ) := Nat.cast_nonneg _
  have ha_choose_lb : (0.94 : ℝ) * (n.choose (k - 1) : ℝ) ≤ (a.choose (k - 1) : ℝ) :=
    (mul_le_mul_of_nonneg_right hpow_ge hnc_nn).trans hratio
  have h8ε : 8 * ε * (k : ℝ) ^ 4 ≤ 0.001 := by
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have h1 : 8 * ε * (k : ℝ) ^ 4 ≤ 8 * δ * (k : ℝ) ^ 4 := by gcongr
    have h2 : 8 * δ * (k : ℝ) ^ 4 = 8 / (1000 * (2 : ℝ) ^ k) := by rw [hδ_eq]; field_simp
    linarith only [h1, h2, div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num)
      (by linarith only [h2k_ge] : (8000 : ℝ) ≤ 1000 * (2 : ℝ) ^ k)]
  have hpascal : ((k * s + k - 1).choose k : ℝ) =
      ((k * s + k - 2).choose k : ℝ) + ((k * s + k - 2).choose (k - 1) : ℝ) := by
    have hm1 : k * s + k - 1 = (k * s + k - 2) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    exact_mod_cast (by
      conv_lhs => rw [hm1, hk1, Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hk1, add_comm] :
      (k * s + k - 1).choose k = (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1))
  have hch_le : ((k * s + k - 2).choose (k - 1) : ℝ) ≤ (n.choose (k - 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose (k - 1) (by omega))
  change (#ℱ'' : ℝ) ≤ ((k * s + k - 1).choose k : ℝ) - (3.98 : ℝ) * (a.choose (k - 1) : ℝ) +
      (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) at hscb
  linarith only [hcard_gt, hscb, hpascal, hch_le, ha_choose_lb, hnc_nn,
    mul_le_mul_of_nonneg_right (by linarith only [h8ε] : 2 + 8 * ε * (k : ℝ) ^ 4 ≤ 2.001) hnc_nn]

private lemma main_stability_case_clique_eq {n k s : ℕ} (hk : 3 ≤ k) (hs : 1 ≤ s)
    (hn : k * s + k ≤ n) {ℱ'' : Finset (Finset (Fin n))}
    (hsz : (ℱ'' : Set (Finset (Fin n))).Sized k) (hnon : HasNoIsolatedVertex ℱ'')
    (hm : setMatchingNum ℱ'' ≤ s) (hcl : setCliqueNum k ℱ'' = k * s + k - 2) :
    #ℱ'' ≤ max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s)) := by
  obtain ⟨U, hUcl, hUcard⟩ := exists_isSetClique_card_eq_setCliqueNum (by omega : 1 ≤ k) ℱ''
  rw [hcl] at hUcard
  let R : Finset (Fin n) := univ \ U
  have hlink_sub : ∀ x ∈ R, linkOne ℱ'' x ⊆ U.powersetCard (k - 1) := fun x hxR A hA ↦ by
    have hxU : x ∉ U := (mem_sdiff.mp hxR).2
    obtain ⟨hxA, hFA⟩ := mem_linkOne.mp hA
    let F : Finset (Fin n) := insert x A
    refine mem_powersetCard.mpr ⟨fun y hyA ↦ ?_, sized_linkOne hsz x hA⟩
    by_contra hyU
    have hyx : y ≠ x := fun h ↦ hxA (h ▸ hyA)
    have hUF_sub : U ∩ F ⊆ (F.erase x).erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ hyU (h ▸ (mem_inter.mp hz).1),
        mem_erase.mpr ⟨fun h ↦ hxU (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩⟩
    have hUF_le : #(U ∩ F) ≤ k - 2 := by
      have hy_er : y ∈ F.erase x := mem_erase.mpr ⟨hyx, mem_insert_of_mem hyA⟩
      have hFcard : #(insert x A) = k := hsz hFA
      have := card_le_card hUF_sub
      rw [card_erase_of_mem hy_er, card_erase_of_mem (mem_insert_self x A)] at this; omega
    have hdiff_ge : k * s ≤ #(U \ F) := by
      have h := card_sdiff_add_card_inter U F; rw [hUcard] at h; omega
    obtain ⟨M₀, hM₀, hM₀card, hM₀sub⟩ :=
      exists_isSetMatching_of_isSetClique_of_mul_le_card (by omega : 1 ≤ k)
        (hUcl.subset sdiff_subset) hdiff_ge
    have hFM₀ : F ∉ M₀ := fun hmem ↦ by
      obtain ⟨z, hzF⟩ := card_pos.mp (by rw [hsz hFA]; omega : 0 < #F)
      exact (mem_sdiff.mp (hM₀sub hmem hzF)).2 hzF
    have hM : IsSetMatching (insert F M₀) ℱ'' := by
      rw [isSetMatching_def, coe_insert]
      exact ⟨insert_subset hFA hM₀.1,
        hM₀.2.insert fun C hC _ ↦ (disjoint_sdiff_self_left.mono_left (hM₀sub hC)).symm⟩
    have hle := le_setMatchingNum_of_isSetMatching hM
    rw [card_insert_of_notMem hFM₀, hM₀card] at hle; omega
  have hlink_cross : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Set.CrossIntersecting (linkOne ℱ'' x : Set (Finset (Fin n)))
        (linkOne ℱ'' y : Set (Finset (Fin n))) := by
    intro x hxR y hyR hxy A hA B hB; by_contra hdisj
    have hAU : A ⊆ U := (mem_powersetCard.mp (hlink_sub x hxR hA)).1
    have hBU : B ⊆ U := (mem_powersetCard.mp (hlink_sub y hyR hB)).1
    have hxU : x ∉ U := (mem_sdiff.mp hxR).2
    have hyU : y ∉ U := (mem_sdiff.mp hyR).2
    obtain ⟨_, hF₁⟩ := mem_linkOne.mp hA
    obtain ⟨_, hF₂⟩ := mem_linkOne.mp hB
    let F₁ : Finset (Fin n) := insert x A
    let F₂ : Finset (Fin n) := insert y B
    have hdisjF : Disjoint F₁ F₂ := by
      rw [disjoint_left]; intro z hz1 hz2
      rcases mem_insert.mp hz1 with rfl | hzA
      · exact (mem_insert.mp hz2).elim hxy fun hzB ↦ hxU (hBU hzB)
      · exact (mem_insert.mp hz2).elim (fun h ↦ hyU (h ▸ hAU hzA))
          (Finset.disjoint_left.mp hdisj hzA)
    have hUinter : U ∩ (F₁ ∪ F₂) ⊆ A ∪ B := fun z hz ↦ by
      obtain ⟨hzU, hzF⟩ := mem_inter.mp hz
      rcases mem_union.mp hzF with hz1 | hz2
      · exact mem_union_left B ((mem_insert.mp hz1).resolve_left fun h ↦ hxU (h ▸ hzU))
      · exact mem_union_right A ((mem_insert.mp hz2).resolve_left fun h ↦ hyU (h ▸ hzU))
    have hUinter_le : #(U ∩ (F₁ ∪ F₂)) ≤ 2 * k - 2 := by
      have h1 := (card_le_card hUinter).trans (card_union_le A B)
      rw [sized_linkOne hsz x hA, sized_linkOne hsz y hB] at h1; omega
    have hdiff_ge : k * (s - 1) ≤ #(U \ (F₁ ∪ F₂)) := by
      have h := card_sdiff_add_card_inter U (F₁ ∪ F₂); rw [hUcard] at h
      have : k * (s - 1) + k = k * s := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs]
      omega
    obtain ⟨M₀, hM₀, hM₀card, hM₀sub⟩ :=
      exists_isSetMatching_of_isSetClique_of_mul_le_card (by omega : 1 ≤ k)
        (hUcl.subset sdiff_subset) hdiff_ge
    have hF₁_ne_F₂ : F₁ ≠ F₂ := fun h ↦ by
      have h0 : Disjoint F₁ F₁ := h ▸ hdisjF
      rw [disjoint_self, Finset.bot_eq_empty] at h0
      have hc : #F₁ = k := hsz hF₁; rw [h0, card_empty] at hc; omega
    have hF₁M₀ : F₁ ∉ M₀ := fun hmem ↦ by
      obtain ⟨z, hz⟩ := card_pos.mp (by rw [hsz hF₁]; omega : 0 < #F₁)
      exact (mem_sdiff.mp (hM₀sub hmem hz)).2 (mem_union_left F₂ hz)
    have hF₂M₀ : F₂ ∉ M₀ := fun hmem ↦ by
      obtain ⟨z, hz⟩ := card_pos.mp (by rw [hsz hF₂]; omega : 0 < #F₂)
      exact (mem_sdiff.mp (hM₀sub hmem hz)).2 (mem_union_right F₁ hz)
    have hM : IsSetMatching (insert F₁ (insert F₂ M₀)) ℱ'' := by
      rw [isSetMatching_def, coe_insert, coe_insert]
      refine ⟨insert_subset hF₁ (insert_subset hF₂ hM₀.1),
        (hM₀.2.insert fun C hC _ ↦
          (disjoint_sdiff_self_left.mono (hM₀sub hC) subset_union_right).symm).insert
          fun C hC _ ↦ (Set.mem_insert_iff.mp hC).elim (fun h ↦ h ▸ hdisjF) fun hCM₀ ↦
            (disjoint_sdiff_self_left.mono (hM₀sub hCM₀) subset_union_left).symm⟩
    have hle := le_setMatchingNum_of_isSetMatching hM
    rw [card_insert_of_notMem (fun h ↦ (mem_insert.mp h).elim hF₁_ne_F₂ hF₁M₀),
      card_insert_of_notMem hF₂M₀, hM₀card] at hle; omega
  let ℰ : Fin n → Finset (Finset (Fin n)) := fun x ↦ (linkOne ℱ'' x).image (insert x)
  have hsplit : ℱ'' = U.powersetCard k ∪ R.biUnion ℰ := by
    ext F; simp only [mem_union, mem_biUnion, ℰ, mem_image, mem_linkOne, mem_powersetCard]
    constructor
    · intro hF
      by_cases hFU : F ⊆ U
      · exact Or.inl ⟨hFU, hsz hF⟩
      · obtain ⟨x, hxF, hxU⟩ := not_subset.mp hFU
        exact Or.inr ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxU⟩, F.erase x,
          ⟨notMem_erase x F, (insert_erase hxF).symm ▸ hF⟩, insert_erase hxF⟩
    · rintro (⟨hFU, hFk⟩ | ⟨x, _, A, ⟨_, hins⟩, rfl⟩) <;>
        [exact isSetClique_iff.mp hUcl hFU hFk; exact hins]
  have hdisj_UR : Disjoint (U.powersetCard k) (R.biUnion ℰ) := by
    rw [disjoint_left]; intro F hF1 hF2
    obtain ⟨x, hxR, hFx⟩ := mem_biUnion.mp hF2; obtain ⟨A, _, rfl⟩ := mem_image.mp hFx
    exact (mem_sdiff.mp hxR).2 ((mem_powersetCard.mp hF1).1 (mem_insert_self x A))
  have hdisj_ℰ : (R : Set (Fin n)).PairwiseDisjoint ℰ := fun x₁ hx₁ x₂ hx₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro F hF1 hF2
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hF1; obtain ⟨A₂, _, hFeq⟩ := mem_image.mp hF2
    have hx₂F : x₂ ∈ insert x₁ A₁ := by rw [← hFeq]; exact mem_insert_self x₂ A₂
    rcases mem_insert.mp hx₂F with h | hx₂A₁
    · exact hne h.symm
    · exact (mem_sdiff.mp hx₂).2 ((mem_powersetCard.mp (hlink_sub x₁ hx₁ hA₁)).1 hx₂A₁)
  have hcard_ℰ : ∀ x ∈ R, #(ℰ x) = #(linkOne ℱ'' x) := fun x _ ↦
    card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ by
      have := congrArg (fun C ↦ C.erase x) hEq
      rwa [erase_insert (mem_linkOne.mp hA₁).1, erase_insert (mem_linkOne.mp hA₂).1] at this
  have hcard_split : #ℱ'' = (k * s + k - 2).choose k + ∑ x ∈ R, #(linkOne ℱ'' x) := by
    conv_lhs => rw [hsplit]
    rw [card_union_of_disjoint hdisj_UR, card_powersetCard, hUcard, card_biUnion hdisj_ℰ,
      sum_congr rfl hcard_ℰ]
  let 𝒜 : ↥R → Finset (Finset ↥U) := fun x ↦ (linkOne ℱ'' x.1).image (fun A ↦ A.subtype (· ∈ U))
  have h𝒜_card : ∀ x : ↥R, #(𝒜 x) = #(linkOne ℱ'' x.1) := fun x ↦
    card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ by
      ext z; constructor <;> intro hz
      · have hzU := (mem_powersetCard.mp (hlink_sub x.1 x.2 hA₁)).1 hz
        exact mem_subtype.mp (hEq ▸ mem_subtype.mpr hz :
          (⟨z, hzU⟩ : ↥U) ∈ A₂.subtype (· ∈ U))
      · have hzU := (mem_powersetCard.mp (hlink_sub x.1 x.2 hA₂)).1 hz
        exact mem_subtype.mp (hEq.symm ▸ mem_subtype.mpr hz :
          (⟨z, hzU⟩ : ↥U) ∈ A₁.subtype (· ∈ U))
  have h𝒜_ne : ∀ x : ↥R, (𝒜 x).Nonempty := fun x ↦ by
    obtain ⟨A, hA⟩ := hasNoIsolatedVertex_iff_forall_linkOne_nonempty.mp hnon x.1
    exact ⟨A.subtype (· ∈ U), mem_image_of_mem _ hA⟩
  have h𝒜_sz : ∀ x : ↥R, (𝒜 x : Set (Finset ↥U)).Sized (k - 1) := fun x B hB ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hAU : A ⊆ U := (mem_powersetCard.mp (hlink_sub x.1 x.2 hA)).1
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun _ h ↦ hAU h, sized_linkOne hsz x.1 hA]
  have h𝒜_cross : Set.PairwiseCrossIntersecting
      (fun x : ↥R ↦ (((↑) : Finset ↥U → Set ↥U) '' (𝒜 x : Set (Finset ↥U)))) := by
    rw [pairwiseCrossIntersecting_image_coe, Set.pairwiseCrossIntersecting_iff]
    intro x y hxy B₁ hB₁ B₂ hB₂
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁; obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
    obtain ⟨u, huA₁, huA₂⟩ := not_disjoint_iff.mp
      (hlink_cross x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h)) hA₁ hA₂)
    exact not_disjoint_iff.mpr ⟨⟨u, (mem_powersetCard.mp (hlink_sub x.1 x.2 hA₁)).1 huA₁⟩,
      mem_subtype.mpr huA₁, mem_subtype.mpr huA₂⟩
  have hUf : Fintype.card ↥U = k * s + k - 2 := by rw [Fintype.card_coe, hUcard]
  have hRf : Fintype.card ↥R = n - (k * s + k - 2) := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ U), card_univ,
      Fintype.card_fin, hUcard]
  have hks : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  have hsfq := sum_card_le_of_pairwiseCrossIntersecting_coe (by omega : 1 ≤ k - 1)
    (by rw [hUf]; omega : 2 * (k - 1) ≤ Fintype.card ↥U)
    (by rw [hRf]; omega : 2 ≤ Fintype.card ↥R) h𝒜_ne h𝒜_sz h𝒜_cross
  rw [hUf, hRf, sum_congr rfl fun x _ ↦ h𝒜_card x,
    Finset.sum_coe_sort R (fun x ↦ #(linkOne ℱ'' x))] at hsfq
  have hE0 : #(extremalFamilyE0 n k s) = (k * s + k - 2).choose k +
      ((k * s + k - 2).choose (k - 1) - (k * s + k - 2 - (k - 1)).choose (k - 1) +
        (n - (k * s + k - 2)) - 1) := by
    rw [card_extremalFamilyE0 (by omega : 2 ≤ k) hs hn,
      show k * s + k - 2 - (k - 1) = k * s - 1 by omega]
    have := Nat.choose_le_choose (k - 1) (by omega : k * s - 1 ≤ k * s + k - 2); omega
  have hE1 : #(extremalFamilyE1 n k s) = (k * s + k - 2).choose k +
      (n - (k * s + k - 2)) * (k * s + k - 2 - 1).choose (k - 1 - 1) := by
    rw [card_extremalFamilyE1 (by omega : 2 ≤ k) hs hn,
      show k * s + k - 2 - 1 = k * s + k - 3 by omega, show k - 1 - 1 = k - 2 by omega]
  rw [hcard_split, hE0, hE1]
  exact (le_max_iff.mp hsfq).elim (fun h ↦ le_max_of_le_left (Nat.add_le_add_left h _))
    (fun h ↦ le_max_of_le_right (Nat.add_le_add_left h _))

end Helpers

/-! ### 3. Main stability theorem (Theorem 1.6) -/

section MainStability

/-- **Theorem 1.6 (`main-thm`)**: for every `k ≥ 3`, there exist `β > 0` and `s₀ > 0` such that
for all `n, s` with `s₀ < s` and `k * s + k ≤ n ≤ (1 + β) * k * s + k - 2`, every non-trivial
`k`-uniform hypergraph `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` satisfies
`#ℱ ≤ max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s))`. -/
theorem main_stability_thm {k : ℕ} (hk : 3 ≤ k) :
    ∃ β : ℝ, 0 < β ∧ ∃ s₀ : ℕ, 0 < s₀ ∧
      ∀ ⦃n s : ℕ⦄, s₀ < s → k * s + k ≤ n →
        (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          HasNoIsolatedVertex ℱ →
          setMatchingNum ℱ ≤ s →
          #ℱ ≤ max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s)) := by
  obtain ⟨ε₀, hε₀_pos, hbound₀⟩ := card_le_of_isSetMatchingSaturated_setCliqueNum_le.{0} k hk
  let δ : ℝ := 1 / (1000 * (2 : ℝ) ^ k * (k : ℝ) ^ 4)
  have hδ_pos : 0 < δ := by positivity
  let ε : ℝ := min (ε₀ / 2) δ
  have hε_pos : 0 < ε := lt_min (by linarith) hδ_pos
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε_le_δ : ε ≤ δ := min_le_right _ _
  have hε_lt_inv : ε < 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h2k : (8 : ℝ) ≤ (2 : ℝ) ^ k := two_pow_ge_eight hk
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
    have h1 : (8000 : ℝ) ≤ 1000 * (2 : ℝ) ^ k * (k : ℝ) ^ 3 := by nlinarith only [h2k, hk3]
    have hk4 : (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 := by ring
    exact hε_le_δ.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith only [hk1, h1, hk4] : (k : ℝ) < 1000 * (2 : ℝ) ^ k * (k : ℝ) ^ 4))
  obtain ⟨n₀, _, hSCB⟩ := hbound₀ ε hε_pos hε_lt_ε₀
  let β : ℝ :=
    min (1 / (9 * (k : ℝ))) (min δ (ε ^ k / (5 * (3 : ℝ) ^ (k + 2) * (k.factorial : ℝ))))
  have hβ_pos : 0 < β := lt_min (by positivity) (lt_min hδ_pos (by positivity))
  have hβ_le_nine : β ≤ 1 / (9 * (k : ℝ)) := min_le_left _ _
  have hβ_le_δ : β ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h4β : 4 * β < ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) := by
    have h1 : β ≤ ε ^ k / (5 * (3 : ℝ) ^ (k + 2) * (k.factorial : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h1, (by positivity : 0 < ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ))),
      (by ring : 4 * (ε ^ k / (5 * (3 : ℝ) ^ (k + 2) * (k.factorial : ℝ))) =
        (4 / 5 : ℝ) * (ε ^ k / ((3 : ℝ) ^ (k + 2) * (k.factorial : ℝ))))]
  obtain ⟨s₁, hs₁_fn⟩ := large_clique_of_isLeftCompressed hk hε_pos hε_lt_inv
  obtain ⟨s₂, hs₂_fn⟩ := exists_non_trivial_shifted_of_ge hk hβ_pos hβ_le_nine
  let s₀ : ℕ := max (max s₁ s₂) (max n₀ (max (Nat.ceil (1 / (β * (k : ℝ)))) (40 * k)))
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by omega : 0 < 40 * k)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨β, hβ_pos, s₀, hs₀_pos, fun n s hs hn_lo hn_hi ℱ hsz hnon hm ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hs' : max (max s₁ s₂) (max n₀ (max (Nat.ceil (1 / (β * (k : ℝ)))) (40 * k))) < s := hs
  simp only [max_lt_iff] at hs'
  obtain ⟨⟨hs₁, hs₂⟩, hn₀, hs_ceil, hs_40k⟩ := hs'
  obtain ⟨hs1, hs2⟩ : 1 ≤ s ∧ 2 ≤ s := by omega
  have hβks : 1 ≤ β * (k : ℝ) * (s : ℝ) := by
    have h2 : 1 / (β * (k : ℝ)) < (s : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hs_ceil)
    linarith only [(div_lt_iff₀ (by positivity : 0 < β * (k : ℝ))).mp h2]
  have hE0_lb : (k * s + k - 2).choose k ≤ #(extremalFamilyE0 n k s) := by
    rw [card_extremalFamilyE0 (by omega : 2 ≤ k) hs1 hn_lo]
    have := Nat.choose_le_choose (k - 1) (by omega : k * s - 1 ≤ k * s + k - 2); omega
  have hℱ_gt_ch : (k * s + k - 2).choose k < #ℱ :=
    lt_of_le_of_lt (hE0_lb.trans (le_max_left _ _)) hgt
  have hn_hi' : (n : ℝ) ≤ (1 + β) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2 := by
    simpa [Nat.cast_mul] using hn_hi
  obtain ⟨ℱ', hreach, hnon', hshY⟩ := hs₂_fn n s hs₂ hn_lo hn_hi' ℱ hsz hnon hℱ_gt_ch.le
  have hcl' := main_stability_step2_clique hk hβ_pos hβ_le_nine h4β hs₁_fn hs₁ hs2 hβks
    hn_lo hn_hi (hreach.sized hsz) (hreach.card_eq ▸ hℱ_gt_ch) hshY
  obtain ⟨ℱ'', hsub'', hsat''⟩ :=
    exists_isSetMatchingSaturated_superset (hreach.sized hsz) (hreach.setMatchingNum_le.trans hm)
  have hnon'' : HasNoIsolatedVertex ℱ'' := hnon'.mono hsub''
  have hℱ_le_ℱ'' : #ℱ ≤ #ℱ'' := hreach.card_eq ▸ card_le_card hsub''
  have hℱ''_gt_ch : ((k * s + k - 2).choose k : ℝ) < (#ℱ'' : ℝ) :=
    Nat.cast_lt.mpr (lt_of_lt_of_le hℱ_gt_ch hℱ_le_ℱ'')
  have hcl'' : (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ'' : ℝ) :=
    hcl'.trans (Nat.cast_le.mpr (setCliqueNum_mono hsub''))
  obtain ⟨hsz'', hm'', _⟩ := isSetMatchingSaturated_iff.mp hsat''
  rcases lt_trichotomy (setCliqueNum k ℱ'') (k * s + k - 2) with hlt | heq | hgt_cl
  · exact main_stability_case_clique_le hk hs_40k hn_lo hε_pos hε_le_δ rfl hβ_le_nine hβ_le_δ
      hn_hi hsat'' hcl'' (by omega) hℱ''_gt_ch
      (hSCB (α := Fin n) (by rw [Fintype.card_fin]; nlinarith only [hk, hs1, hn₀, hn_lo]))
  · have hℱ''_le := main_stability_case_clique_eq hk hs1 hn_lo hsz'' hnon'' hm'' heq
    omega
  · exact main_stability_case_clique_ge hk hn_lo hsz'' hnon'' hm'' (by omega)

end MainStability

end Papers.arxiv_2404_09720
