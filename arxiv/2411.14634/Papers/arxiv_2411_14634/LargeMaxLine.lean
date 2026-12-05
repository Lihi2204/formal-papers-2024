module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14634.LargeMaxLineAux

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Large Maximum Line Size Regime (Cases 4 and 5)

This module formalizes Cases 4 and 5 of Section 2 of Chakravarty and Mubayi, establishing the
strict inductive lower bound when every line has size at most `(n - 1)/(s - 1) - 1` and the
non-strict inductive lower bound when a maximum line has size `⌊(n - 1)/(s - 1)⌋`.

## Main declarations
* `Papers.arxiv_2411_14634.n₀Large`: explicit threshold `n₀(s)` for the large maximum line
  size regime in terms of `s`, `n₀(s - 1)`, and the small-line threshold.
* `Papers.arxiv_2411_14634.claim_strict_below_floor`: strict inequality
  `|L| > (n - 1)/(s - 1) + s - 1` whenever every line has size at most `(n - 1)/(s - 1) - 1`.
* `Papers.arxiv_2411_14634.case5_lower_bound`: lower bound `|L| ≥ (n - 1)/(s - 1) + s - 1`
  when a maximum line has size `⌊(n - 1)/(s - 1)⌋`.
* `Papers.arxiv_2411_14634.indStep_lower_bound`: combined inductive step from `s' ≤ s - 1` to `s`
  for `s ≥ 3` given the small maximum line bound.

## Source correspondence
* Case 4 and Claim 1 (`\label{a_1=(n-1)/(s-1)-1}`, `scover.tex`,
  lines 475–547): `claim_strict_below_floor`.
* Case 5, including Cases 5.1, 5.2.1, and the iterative matching procedure in Case 5.2.2
  (`scover.tex`, lines 549–656): `case5_lower_bound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

/-- Explicit threshold on `n` for Cases 4 and 5 at level `s`, given the inductive threshold `n₀`
for smaller levels and the small-line threshold `nSmall`. -/
def n₀Large (s n₀ nSmall : ℕ) : ℕ :=
  max nSmall (max (s * n₀ + s) (4 * s ^ 4 + 8))

section LargeMaxLine

variable {V : Type u} [DecidableEq V]

private lemma n0_le_of_mul_le {s n₀ n a q : ℕ} (hs : 3 ≤ s) (hn : s * n₀ + s ≤ n)
    (ha : a * (s - 1) ≤ n - 1) (hq : n - a - 1 ≤ q) : n₀ ≤ q := by
  have ha_le : a ≤ n - 1 := by
    have : a * 1 ≤ a * (s - 1) := Nat.mul_le_mul_left a (by omega)
    omega
  have h1 : (n - 1) * 1 ≤ (n - 1) * (s - 2) := Nat.mul_le_mul_left (n - 1) (by omega)
  have h2 : (n - 1) * (s - 1) = (n - 1) * (s - 2) + (n - 1) := by
    have : s - 1 = (s - 2) + 1 := by omega
    rw [this, Nat.mul_add, mul_one]
  have h3 : (n - 1) * (s - 1) = (n - a - 1) * (s - 1) + a * (s - 1) := by
    rw [← Nat.add_mul, show (n - a - 1) + a = n - 1 by omega]
  have h4 : (n - a - 1) * (s - 1) ≤ q * (s - 1) := Nat.mul_le_mul_right (s - 1) hq
  have h5 : n₀ * (s - 1) ≤ s * n₀ := by
    rw [Nat.mul_comm n₀]; exact Nat.mul_le_mul_right n₀ (by omega)
  exact Nat.le_of_mul_le_mul_right (by omega : n₀ * (s - 1) ≤ q * (s - 1)) (by omega)

private lemma s3_external_deg2_contra {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {A₁ Q : Finset V} (hA₁L : A₁ ∈ L) (hdisj : Disjoint A₁ Q)
    (hQ3 : 3 ≤ Q.card) (hcov : ∀ S ⊆ Q, S.card = 2 → ∃ A ∈ L, 2 ≤ (S ∩ A).card)
    (hmaxQ : ∀ A ∈ L, (A ∩ Q).card ≤ Q.card - 1)
    {x₁ : V} (hx₁_not_Q : x₁ ∉ Q) (hx₁_not_A₁ : x₁ ∉ A₁)
    (hx₁_deg : 2 ≤ lineDegree L x₁) (hL_le : L.card ≤ Q.card + 1) : False :=
  false_of_twoCover_eq_external_deg_two hlin hQ3 hcov
    (Finset.singleton_subset_iff.mpr hA₁L)
    (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hdisj)
    (by simpa using hL_le) hmaxQ hx₁_not_Q (by simpa using hx₁_not_A₁) hx₁_deg

/-- **Claim 1** (`\label{a_1=(n-1)/(s-1)-1}`, `scover.tex` lines 533–547) and Case 4 (lines
475–532): for `s ≥ 3` and `n ≥ n₀Large s n₀ nSmall`, if every line of an `s`-cover `L` on `n`
points has size at most `(n - 1)/(s - 1) - 1`, then `|L| > (n - 1)/(s - 1) + s - 1`. -/
theorem claim_strict_below_floor {s n₀ nSmall n : ℕ} (hs : 3 ≤ s)
    (hind : IndHyp.{u} (s - 1) n₀)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L)
    (hsmall : (∀ A ∈ L, (A.card : ℝ) ≤
      (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ)) →
      ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ))
    (hn_large : n₀Large s n₀ nSmall ≤ n)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  classical
  by_cases hle_small : ∀ A ∈ L, (A.card : ℝ) ≤
      (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ)
  · exact hsmall hle_small
  push Not at hle_small
  obtain ⟨A₀, hA₀L, hA₀_gt⟩ := hle_small
  obtain ⟨A₁, hA₁L, hA₁_max⟩ := Finset.exists_max_image L Finset.card ⟨A₀, hA₀L⟩
  have ha₁_gt : (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ) < (A₁.card : ℝ) :=
    lt_of_lt_of_le hA₀_gt (by exact_mod_cast hA₁_max A₀ hA₀L)
  have ha₁_le : (A₁.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1 := hmax A₁ hA₁L
  have hmax_weak : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) :=
    fun A hA ↦ le_trans (hmax A hA) (by linarith)
  have hs_real : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  have hn_ge_4s4 : 4 * s ^ 4 + 8 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_large)
  have hn_ge_sn0 : s * n₀ + s ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_large)
  have hn_large2 : max (2 * n₀) 3 ≤ n := by
    refine max_le ?_ (by omega)
    have : 2 * n₀ ≤ s * n₀ := Nat.mul_le_mul_right n₀ (by omega)
    omega
  have hn_real : (4 : ℝ) * (s : ℝ) ^ 4 + 8 ≤ (n : ℝ) := by exact_mod_cast hn_ge_4s4
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * (s : ℝ) ^ 4 + 8) hn_real
  have ha₁_gt_9 : 9 * (n : ℝ) / (10 * ((s : ℝ) - 1)) < (A₁.card : ℝ) := by
    have hs_sq : (s : ℝ) - 1 < (s : ℝ) ^ 2 := by nlinarith only [hs_real]
    have hcoeff : 9 / (10 * ((s : ℝ) - 1)) < 1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2) := by
      rw [div_sub_div _ _ (ne_of_gt hs1_pos) (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hs_real, hs_sq]
    calc 9 * (n : ℝ) / (10 * ((s : ℝ) - 1))
        = (9 / (10 * ((s : ℝ) - 1))) * (n : ℝ) := by ring
      _ < (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hcoeff hnpos
      _ < (A₁.card : ℝ) := ha₁_gt
  have ha₁_pos : 1 ≤ A₁.card := by
    have : (0 : ℝ) < (A₁.card : ℝ) := lt_trans (by positivity) ha₁_gt_9
    exact_mod_cast this
  have ha₁_mul : A₁.card * (s - 1) ≤ n - 1 := by
    have hcast : ((A₁.card * (s - 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)]
      exact (le_div_iff₀ hs1_pos).mp (hmax_weak A₁ hA₁L)
    exact_mod_cast hcast
  by_cases hd_eq1 : ∃ v ∈ A₁, lineDegree L v = 1
  · obtain ⟨v, hvA₁, hdv1⟩ := hd_eq1
    have hnbhd_v : lineNbhd L v = {A₁} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (mem_lineNbhd.mpr ⟨hA₁L, hvA₁⟩))
        (by rw [Finset.card_singleton, ← lineDegree_def, hdv1])).symm
    let Q := X \ (lineNbhd L v).biUnion id
    have hQ_eq : Q = X \ A₁ := by simp [Q, hnbhd_v]
    have hQ_card : Q.card = n - A₁.card := by
      rw [hQ_eq, Finset.card_sdiff_of_subset (hL.1 A₁ hA₁L), hn]
    have hQ_real : (Q.card : ℝ) = (n : ℝ) - (A₁.card : ℝ) := by
      rw [hQ_card, Nat.cast_sub (le_trans (Finset.card_le_card (hL.1 A₁ hA₁L)) (by omega))]
    have hQ_gt : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) < (Q.card : ℝ) := by
      rw [hQ_real, div_mul_eq_mul_div, div_lt_iff₀ hs1_pos]
      have h1 := (le_div_iff₀ hs1_pos).mp (by linarith :
        (A₁.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      nlinarith only [hs1_pos, h1]
    have hb2 := lemma_bounds_2 hs hind hn_large2 hn hL hmax_weak (hL.1 A₁ hA₁L hvA₁)
      (by omega) hQ_gt
    rw [hdv1, Nat.cast_one, hQ_real] at hb2
    have hnum : (n : ℝ) - 1 < ((n : ℝ) - (A₁.card : ℝ) - 1) * ((s : ℝ) - 1) / ((s : ℝ) - 2) := by
      rw [lt_div_iff₀ hs2_pos]
      have h1 := (le_div_iff₀ hs1_pos).mp (by linarith :
        (A₁.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      nlinarith only [hs1_pos, hs2_pos, h1]
    have hdiv_lt : ((n : ℝ) - 1) / ((s : ℝ) - 1) <
        ((n : ℝ) - (A₁.card : ℝ) - 1) / ((s : ℝ) - 2) := by
      rw [div_lt_iff₀ hs1_pos, div_mul_eq_mul_div]; exact hnum
    linarith
  have hd2 : ∀ w ∈ A₁, 2 ≤ lineDegree L w := by
    intro w hw
    have hpos : 1 ≤ lineDegree L w := Finset.card_pos.mpr ⟨A₁, mem_lineNbhd.mpr ⟨hA₁L, hw⟩⟩
    have hne1 : lineDegree L w ≠ 1 := fun h ↦ hd_eq1 ⟨w, hw, h⟩
    omega
  let H := A₁.filter fun w ↦ 3 ≤ lineDegree L w
  by_cases hH_gt : (1 / (10 * (s : ℝ) ^ 2) + 1 / (s : ℝ) ^ 3) * (n : ℝ) < (H.card : ℝ)
  · have hL_ge := (card_ge_of_min_deg_two hL.2.1 hA₁L (Finset.card_pos.mp ha₁_pos) hd2
      (Finset.empty_subset L) (by simp)).2
    have hL_real : (A₁.card : ℝ) + (H.card : ℝ) + 1 ≤ (L.card : ℝ) := by exact_mod_cast hL_ge
    have h2 : ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) <
        (1 / ((s : ℝ) - 1) + 1 / (s : ℝ) ^ 3) * (n : ℝ) := by
      rw [add_mul, one_div_mul_eq_div, one_div_mul_eq_div]
      have h3 : ((s : ℝ) - 1) < (n : ℝ) / (s : ℝ) ^ 3 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith only [hn_real, hs_real]
      have h4 : ((n : ℝ) - 1) / ((s : ℝ) - 1) < (n : ℝ) / ((s : ℝ) - 1) := by
        rw [div_lt_div_iff₀ hs1_pos hs1_pos]; nlinarith only [hs1_pos]
      linarith
    linarith
  push Not at hH_gt
  have hs_sub : (((s - 1 : ℕ) : ℝ) - 1) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
  by_cases hall_cov : ∀ S ⊆ X \ A₁, S.card = s - 1 → ∃ A ∈ L, 2 ≤ (S ∩ A).card
  · let Q₁ := X \ A₁
    have hQ₁_card : Q₁.card = n - A₁.card := by
      rw [Finset.card_sdiff_of_subset (hL.1 A₁ hA₁L), hn]
    have hQ₁_real : (Q₁.card : ℝ) = (n : ℝ) - (A₁.card : ℝ) := by
      rw [hQ₁_card, Nat.cast_sub (le_trans (Finset.card_le_card (hL.1 A₁ hA₁L)) (by omega))]
    have hQ₁_large : n₀ ≤ Q₁.card := n0_le_of_mul_le hs hn_ge_sn0 ha₁_mul (by omega)
    have hmax_Q₁ : ∀ B ∈ restrictCover L Q₁,
        (B.card : ℝ) ≤ ((Q₁.card : ℝ) - 1) / (((s - 1 : ℕ) : ℝ) - 1) := by
      intro B hB
      rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
      rw [hs_sub, hQ₁_real, le_div_iff₀ hs2_pos]
      have hleA : ((A ∩ Q₁).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have h1 := (le_div_iff₀ hs1_pos).mp (by linarith [hmax A hAL] :
        (A.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      have h2 := (le_div_iff₀ hs1_pos).mp (by linarith :
        (A₁.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      have hmul_bound : (A.card : ℝ) * ((s : ℝ) - 2) ≤ (n : ℝ) - (A₁.card : ℝ) - 1 := by
        have hmul_s1 : ((A.card : ℝ) * ((s : ℝ) - 2) + (A₁.card : ℝ) + 1) * ((s : ℝ) - 1) ≤
            ((n : ℝ) - 1) * ((s : ℝ) - 1) := by
          nlinarith only [hs1_pos, hs2_pos, h1, h2]
        have := le_of_mul_le_mul_right hmul_s1 hs1_pos
        linarith
      exact (mul_le_mul_of_nonneg_right hleA (le_of_lt hs2_pos)).trans hmul_bound
    have hind_Q₁ := hind.1 hQ₁_large rfl (isSCover_restrictCover hL.2.1 hall_cov) hmax_Q₁
    rw [hs_sub, hQ₁_real] at hind_Q₁
    have hcard_le : (restrictCover L Q₁).card + 1 ≤ L.card := by
      simpa using restrictCover_card_add_le hL.2.1 (Finset.singleton_subset_iff.mpr hA₁L)
        (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ disjoint_sdiff_self_right)
    have hcard_real : ((restrictCover L Q₁).card : ℝ) + 1 ≤ (L.card : ℝ) := by
      exact_mod_cast hcard_le
    have hgt : ((n : ℝ) - 1) / ((s : ℝ) - 1) <
        ((n : ℝ) - (A₁.card : ℝ) - 1) / ((s : ℝ) - 2) := by
      rw [div_lt_div_iff₀ hs1_pos hs2_pos]
      have h1 := (le_div_iff₀ hs1_pos).mp (by linarith :
        (A₁.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      nlinarith only [hs1_pos, hs2_pos, h1]
    linarith
  push Not at hall_cov
  obtain ⟨x₁, hx₁_diff, B', hB'_sub, hB'_bound, hx₁_deg_of, hdeg2_B', hconn_B'⟩ :=
    exists_x1_deg2_slice hs hL hA₁L hd2
      (hall_cov.imp fun S ⟨hS1, hS2, hS3⟩ ↦ ⟨hS1, hS2, fun A hAL ↦ not_le_of_gt (hS3 A hAL)⟩)
  have hx₁X : x₁ ∈ X := (Finset.mem_sdiff.mp hx₁_diff).1
  have hx₁_not_A₁ : x₁ ∉ A₁ := (Finset.mem_sdiff.mp hx₁_diff).2
  have hB'_gt : s - 1 < B'.card := by
    have hbound_real : (A₁.card : ℝ) ≤ ((B'.card : ℝ) + (H.card : ℝ)) * ((s : ℝ) - 1) := by
      have hcast : (A₁.card : ℝ) ≤ (((B'.card + H.card) * (s - 1) : ℕ) : ℝ) := by
        exact_mod_cast hB'_bound
      push_cast [Nat.cast_sub (by omega : 1 ≤ s)] at hcast
      exact hcast
    have hB'_real : (s : ℝ) < (B'.card : ℝ) := by
      have hcoeff_H : 1 / (10 * (s : ℝ) ^ 2) + 1 / (s : ℝ) ^ 3 ≤ 1 / (2 * (s : ℝ) ^ 2) := by
        have hmul : (1 / (10 * (s : ℝ) ^ 2) + 1 / (s : ℝ) ^ 3) * (10 * (s : ℝ) ^ 3) ≤
            (1 / (2 * (s : ℝ) ^ 2)) * (10 * (s : ℝ) ^ 3) := by
          field_simp [show (s : ℝ) ≠ 0 by linarith]; nlinarith only [hs_real]
        exact le_of_mul_le_mul_right hmul (by positivity)
      have hH_le2 : (H.card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ) ^ 2) := by
        calc (H.card : ℝ) ≤ (1 / (10 * (s : ℝ) ^ 2) + 1 / (s : ℝ) ^ 3) * (n : ℝ) := hH_gt
          _ ≤ (1 / (2 * (s : ℝ) ^ 2)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff_H (by positivity)
          _ = (n : ℝ) / (2 * (s : ℝ) ^ 2) := by ring
      have h9n : 9 * (n : ℝ) < (A₁.card : ℝ) * (10 * ((s : ℝ) - 1)) :=
        (div_lt_iff₀ (by positivity)).mp ha₁_gt_9
      have hA₁_div : 9 * (n : ℝ) / (10 * ((s : ℝ) - 1) ^ 2) < (B'.card : ℝ) + (H.card : ℝ) := by
        refine (div_lt_iff₀ (by positivity)).mpr ?_
        nlinarith only [h9n, hbound_real, hs1_pos]
      have hdiv_comp :
          9 * (n : ℝ) / (10 * (s : ℝ) ^ 2) < 9 * (n : ℝ) / (10 * ((s : ℝ) - 1) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hs_real, hnpos]
      have hgap : (s : ℝ) + (n : ℝ) / (2 * (s : ℝ) ^ 2) < 9 * (n : ℝ) / (10 * (s : ℝ) ^ 2) := by
        have hmul : ((s : ℝ) + (n : ℝ) / (2 * (s : ℝ) ^ 2)) * (10 * (s : ℝ) ^ 2) <
            (9 * (n : ℝ) / (10 * (s : ℝ) ^ 2)) * (10 * (s : ℝ) ^ 2) := by
          field_simp [show (s : ℝ) ≠ 0 by linarith]; nlinarith only [hn_real, hs_real]
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      linarith
    have hlt : s < B'.card + 1 := by
      exact_mod_cast (show (s : ℝ) < ((B'.card + 1 : ℕ) : ℝ) by push_cast; linarith)
    omega
  have hx₁_deg2 : 2 ≤ lineDegree L x₁ := hx₁_deg_of (by omega)
  let Q₂ := X \ (A₁ ∪ {x₁})
  have hQ₂_eq : Q₂ = (X \ {x₁}) \ (A₁ ∪ {x₁}) := by
    ext z; simp only [Q₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]; tauto
  have hcov_Q₂ : ∀ U ⊆ Q₂, U.card = s - 1 → ∃ A ∈ L, 2 ≤ (U ∩ A).card := by
    rw [hQ₂_eq]
    refine covered_sdiff_of_deg_two_matching hL.2.1 ?_ hA₁L ?_ hB'_sub hB'_gt
      (by simp) hdeg2_B' hconn_B'
    · intro S hS hScard
      have hScard' : S.card = s := by omega
      exact hL.2.2 S (hS.trans Finset.sdiff_subset) hScard'
    · intro z hz
      exact Finset.mem_sdiff.mpr
        ⟨hL.1 A₁ hA₁L hz, fun h ↦ hx₁_not_A₁ ((Finset.mem_singleton.mp h) ▸ hz)⟩
  have hQ₂_card : Q₂.card = n - A₁.card - 1 := by
    have hsub : A₁ ∪ {x₁} ⊆ X :=
      Finset.union_subset (hL.1 A₁ hA₁L) (Finset.singleton_subset_iff.mpr hx₁X)
    have hdisj : Disjoint A₁ {x₁} := Finset.disjoint_singleton_right.mpr hx₁_not_A₁
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
      Finset.card_singleton, hn]
    omega
  have hQ₂_real : (Q₂.card : ℝ) = (n : ℝ) - (A₁.card : ℝ) - 1 := by
    have hle_n : A₁.card + 1 ≤ n := by
      have hsub : insert x₁ A₁ ⊆ X := Finset.insert_subset hx₁X (hL.1 A₁ hA₁L)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx₁_not_A₁, hn] at this
      omega
    rw [hQ₂_card, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hdisj_A₁Q₂ : Disjoint A₁ Q₂ := by
    rw [Finset.disjoint_left]; intro z hzA hzQ
    exact (Finset.mem_sdiff.mp hzQ).2 (Finset.mem_union.mpr (Or.inl hzA))
  have hQ₂_large : n₀ ≤ Q₂.card := n0_le_of_mul_le hs hn_ge_sn0 ha₁_mul (by omega)
  have hcard_le : (restrictCover L Q₂).card + 1 ≤ L.card := by
    simpa using restrictCover_card_add_le hL.2.1 (Finset.singleton_subset_iff.mpr hA₁L)
      (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hdisj_A₁Q₂)
  have hcard_real : ((restrictCover L Q₂).card : ℝ) + 1 ≤ (L.card : ℝ) := by exact_mod_cast hcard_le
  by_cases ha₁_strict : (A₁.card : ℝ) < ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1
  · have hmax_Q₂ : ∀ B ∈ restrictCover L Q₂,
        (B.card : ℝ) ≤ ((Q₂.card : ℝ) - 1) / (((s - 1 : ℕ) : ℝ) - 1) := by
      intro B hB
      rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
      rw [hs_sub, hQ₂_real, le_div_iff₀ hs2_pos]
      have hleA : ((A ∩ Q₂).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have h1 := (le_div_iff₀ hs1_pos).mp (by linarith [hmax A hAL] :
        (A.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      have h2 := (le_div_iff₀ hs1_pos).mp (by linarith :
        (A₁.card : ℝ) + 1 ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
      have hmul_bound : (A.card : ℝ) * ((s : ℝ) - 2) ≤ (n : ℝ) - (A₁.card : ℝ) - 1 - 1 := by
        have hmul_s1 : ((A.card : ℝ) * ((s : ℝ) - 2) + (A₁.card : ℝ) + 2) * ((s : ℝ) - 1) ≤
            ((n : ℝ) - 1) * ((s : ℝ) - 1) := by
          nlinarith only [hs_real, hs1_pos, hs2_pos, h1, h2]
        have := le_of_mul_le_mul_right hmul_s1 hs1_pos
        linarith
      exact (mul_le_mul_of_nonneg_right hleA (le_of_lt hs2_pos)).trans hmul_bound
    have hind_Q₂ := hind.1 hQ₂_large rfl (isSCover_restrictCover hL.2.1 hcov_Q₂) hmax_Q₂
    rw [hs_sub, hQ₂_real] at hind_Q₂
    have hgt : ((n : ℝ) - 1) / ((s : ℝ) - 1) <
        ((n : ℝ) - (A₁.card : ℝ) - 1 - 1) / ((s : ℝ) - 2) := by
      rw [div_lt_div_iff₀ hs1_pos hs2_pos]
      have h1 := (lt_div_iff₀ hs1_pos).mp (by linarith :
        (A₁.card : ℝ) + 1 < ((n : ℝ) - 1) / ((s : ℝ) - 1))
      nlinarith only [hs1_pos, hs2_pos, h1]
    linarith
  have ha₁_eq : (A₁.card : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1 :=
    le_antisymm ha₁_le (by linarith)
  by_cases hs3 : s = 3
  · subst hs3
    have hn_eq : n = 2 * A₁.card + 3 := by
      have hcast : (n : ℝ) = 2 * (A₁.card : ℝ) + 3 := by linarith
      exact_mod_cast (show (n : ℝ) = ((2 * A₁.card + 3 : ℕ) : ℝ) by push_cast; exact hcast)
    by_contra hL_not_gt
    have hL_le : L.card ≤ Q₂.card + 1 := by
      have hcast : (L.card : ℝ) ≤ ((n : ℝ) - 1) / 2 + 2 := by linarith
      have hnat : L.card ≤ A₁.card + 3 := by
        have : (L.card : ℝ) ≤ ((A₁.card + 3 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    exact s3_external_deg2_contra hL.2.1 hA₁L hdisj_A₁Q₂ (by omega) hcov_Q₂
      (fun A hAL ↦ by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := Q₂))
        have := hA₁_max A hAL; omega)
      (fun h ↦ (Finset.mem_sdiff.mp h).2
        (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self x₁))))
      hx₁_not_A₁ hx₁_deg2 hL_le
  have hQ₂_quot : ((Q₂.card : ℝ) - 1) / ((s : ℝ) - 2) = ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
    rw [hQ₂_real, ha₁_eq]
    field_simp [ne_of_gt hs1_pos, ne_of_gt hs2_pos]; ring
  have hmax_Q₂ : ∀ B ∈ restrictCover L Q₂,
      (B.card : ℝ) ≤ ((Q₂.card : ℝ) - 1) / (((s - 1 : ℕ) : ℝ) - 1) - 1 := by
    intro B hB
    rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
    rw [hs_sub, hQ₂_quot]
    have hleA : ((A ∩ Q₂).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    exact hleA.trans (hmax A hAL)
  have hind_Q₂ := hind.2 (by omega) hQ₂_large rfl (isSCover_restrictCover hL.2.1 hcov_Q₂) hmax_Q₂
  rw [hs_sub, hQ₂_quot] at hind_Q₂
  linarith

/-- **Case 5** (`scover.tex` lines 549–656): for `s ≥ 3` and `n ≥ n₀Large s n₀ nSmall`, if `L` is
an `s`-cover on `n` points with every line of size at most `(n - 1)/(s - 1)` and some line
`A₁ ∈ L` attains the floor `⌊(n - 1)/(s - 1)⌋` (`(n - 1)/(s - 1) - 1 < A₁.card`), then
`|L| ≥ (n - 1)/(s - 1) + s - 1`. -/
theorem case5_lower_bound {s n₀ nSmall n : ℕ} (hs : 3 ≤ s)
    (hind : ∀ s', 2 ≤ s' → s' ≤ s - 1 → IndHyp.{u} s' n₀)
    (hn_large : n₀Large s n₀ nSmall ≤ n)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁L : A₁ ∈ L)
    (ha₁_gt : ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1 < (A₁.card : ℝ)) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (L.card : ℝ) := by
  classical
  have hs_real : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  have hn_ge_4s4 : 4 * s ^ 4 + 8 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_large)
  have hn_ge_sn0 : s * n₀ + s ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_large)
  let ℓ := (n - 1) / (s - 1)
  let r := (n - 1) % (s - 1)
  have hqr : n - 1 = (s - 1) * ℓ + r := (Nat.div_add_mod (n - 1) (s - 1)).symm
  have hr_lt : r < s - 1 := Nat.mod_lt (n - 1) (by omega)
  have ha₁_eq_ell : A₁.card = ℓ := by
    have hle1 : A₁.card * (s - 1) ≤ n - 1 := by
      have hcast : ((A₁.card * (s - 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)]
        exact (le_div_iff₀ hs1_pos).mp (hmax A₁ hA₁L)
      exact_mod_cast hcast
    have hgt1 : n - 1 < (A₁.card + 1) * (s - 1) := by
      have hcast : ((n - 1 : ℕ) : ℝ) < (((A₁.card + 1) * (s - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)]
        have := (div_lt_iff₀ hs1_pos).mp
          (by linarith : ((n : ℝ) - 1) / ((s : ℝ) - 1) < (A₁.card : ℝ) + 1)
        linarith
      exact_mod_cast hcast
    nlinarith
  have hs_le_s4 : s ≤ s ^ 4 := le_self_pow₀ (by omega) (by decide)
  have hℓ_ge3 : 3 ≤ ℓ := by
    by_contra hlt
    have h1 : (s - 1) * ℓ ≤ (s - 1) * 2 := Nat.mul_le_mul_left (s - 1) (by omega)
    omega
  have hline_le_ell : ∀ A ∈ L, A.card ≤ ℓ := by
    intro A hAL
    have hcast : ((A.card * (s - 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)]
      exact (le_div_iff₀ hs1_pos).mp (hmax A hAL)
    have : A.card * (s - 1) ≤ n - 1 := by exact_mod_cast hcast
    nlinarith only [this, hqr, hr_lt, hs]
  have hs_sub : (((s - 1 : ℕ) : ℝ) - 1) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
  by_cases hall_cov : ∀ S ⊆ X \ A₁, S.card = s - 1 → ∃ A ∈ L, 2 ≤ (S ∩ A).card
  · let Q₁ := X \ A₁
    have hQ₁_card : Q₁.card = n - ℓ := by
      rw [Finset.card_sdiff_of_subset (hL.1 A₁ hA₁L), hn, ha₁_eq_ell]
    have hℓ_le_n : ℓ ≤ n := by
      have : 1 * ℓ ≤ (s - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      omega
    have hQ₁_real : (Q₁.card : ℝ) = (n : ℝ) - (ℓ : ℝ) := by
      rw [hQ₁_card, Nat.cast_sub hℓ_le_n]
    have hQ₁_large : n₀ ≤ Q₁.card :=
      n0_le_of_mul_le (a := ℓ) hs hn_ge_sn0 (by rw [Nat.mul_comm]; omega) (by rw [hQ₁_card]; omega)
    have hdiv_ge : ((n : ℝ) - 1) / ((s : ℝ) - 1) ≤ ((Q₁.card : ℝ) - 1) / ((s : ℝ) - 2) := by
      rw [div_le_div_iff₀ hs1_pos hs2_pos, hQ₁_real]
      have hmul_r : ((s : ℝ) - 1) * (ℓ : ℝ) ≤ (n : ℝ) - 1 := by
        have hcast : (((s - 1) * ℓ : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (s - 1) * ℓ ≤ n - 1)
        push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        exact hcast
      nlinarith only [hs1_pos, hs2_pos, hmul_r]
    have hmax_Q₁ : ∀ B ∈ restrictCover L Q₁,
        (B.card : ℝ) ≤ ((Q₁.card : ℝ) - 1) / (((s - 1 : ℕ) : ℝ) - 1) := by
      intro B hB; rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
      rw [hs_sub]
      have hleA : ((A ∩ Q₁).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      exact hleA.trans ((hmax A hAL).trans hdiv_ge)
    have hind_Q₁ := (hind (s - 1) (by omega) le_rfl).1 hQ₁_large rfl
      (isSCover_restrictCover hL.2.1 hall_cov) hmax_Q₁
    rw [hs_sub] at hind_Q₁
    have hcard_le : (restrictCover L Q₁).card + 1 ≤ L.card := by
      simpa using restrictCover_card_add_le hL.2.1 (Finset.singleton_subset_iff.mpr hA₁L)
        (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ disjoint_sdiff_self_right)
    have hcard_real : ((restrictCover L Q₁).card : ℝ) + 1 ≤ (L.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  push Not at hall_cov
  have hd2_A₁ : ∀ w ∈ A₁, 2 ≤ lineDegree L w :=
    min_deg_two_of_uncov_sdiff (by omega) hL hA₁L (hL.1 A₁ hA₁L)
      (hall_cov.imp fun S ⟨hS1, hS2, hS3⟩ ↦ ⟨hS1, hS2, fun A hAL ↦ not_le_of_gt (hS3 A hAL)⟩)
  let H := A₁.filter fun w ↦ 3 ≤ lineDegree L w
  by_cases hH_gt : s ≤ H.card
  · have hL_ge := (card_ge_of_min_deg_two hL.2.1 hA₁L (Finset.card_pos.mp (by omega)) hd2_A₁
      (Finset.empty_subset L) (by simp)).2
    have hH_ge : s ≤ (A₁.filter fun w ↦ 3 ≤ lineDegree L w).card := hH_gt
    have hL_real : (ℓ : ℝ) + (s : ℝ) + 1 ≤ (L.card : ℝ) := by
      have hcast : ((ℓ + s + 1 : ℕ) : ℝ) ≤ (L.card : ℝ) := by
        exact_mod_cast (by omega : ℓ + s + 1 ≤ L.card)
      push_cast at hcast; exact hcast
    have hdiv_le : ((n : ℝ) - 1) / ((s : ℝ) - 1) ≤ (ℓ : ℝ) + 1 := by
      rw [div_le_iff₀ hs1_pos]
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (((s - 1) * (ℓ + 1) : ℕ) : ℝ) := by
        have hnat : n - 1 ≤ (s - 1) * (ℓ + 1) := by
          have : (s - 1) * (ℓ + 1) = (s - 1) * ℓ + (s - 1) := by ring
          omega
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      linarith
    linarith
  push Not at hH_gt
  obtain ⟨x₁, hx₁_diff, B'x₁, hB'x₁_sub, hB'x₁_bound, hx₁_deg_of, hdeg2_B'x₁, hconn_B'x₁⟩ :=
    exists_x1_deg2_slice hs hL hA₁L hd2_A₁
      (hall_cov.imp fun S ⟨hS1, hS2, hS3⟩ ↦ ⟨hS1, hS2, fun A hAL ↦ not_le_of_gt (hS3 A hAL)⟩)
  have hx₁X : x₁ ∈ X := (Finset.mem_sdiff.mp hx₁_diff).1
  have hx₁_not_A₁ : x₁ ∉ A₁ := (Finset.mem_sdiff.mp hx₁_diff).2
  have hB'x₁_gt : 2 * s ^ 2 < B'x₁.card := by
    have h1 : ℓ ≤ (B'x₁.card + (s - 1)) * (s - 1) := by
      change A₁.card ≤ (B'x₁.card + H.card) * (s - 1) at hB'x₁_bound
      have hH_le : H.card ≤ s - 1 := by omega
      have hmul_H := Nat.mul_le_mul_right (s - 1) hH_le
      rw [Nat.add_mul] at hB'x₁_bound ⊢
      omega
    have h2 : 3 * s ^ 4 + 8 ≤ ℓ * (s - 1) := by
      have : (s - 1) * ℓ = ℓ * (s - 1) := Nat.mul_comm _ _
      omega
    have h3 : ℓ * (s - 1) ≤ (B'x₁.card + (s - 1)) * (s - 1) ^ 2 := by
      calc ℓ * (s - 1) ≤ (B'x₁.card + (s - 1)) * (s - 1) * (s - 1) :=
            Nat.mul_le_mul_right (s - 1) h1
        _ = (B'x₁.card + (s - 1)) * (s - 1) ^ 2 := by ring
    have h4 : (2 * s ^ 2 + (s - 1)) * (s - 1) ^ 2 < 3 * s ^ 4 := by
      have hsq : (s - 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h41 : 2 * s ^ 2 * (s - 1) ^ 2 ≤ 2 * s ^ 2 * s ^ 2 := Nat.mul_le_mul_left _ hsq
      have h42 : (s - 1) * (s - 1) ^ 2 < s ^ 2 * s ^ 2 := by
        have hs2_ge : s ≤ s ^ 2 := le_self_pow₀ (by omega) (by decide)
        have hlt_s : s - 1 < s ^ 2 := by omega
        nlinarith only [hlt_s, hsq, hs]
      have h43 : (2 * s ^ 2 + (s - 1)) * (s - 1) ^ 2 =
          2 * s ^ 2 * (s - 1) ^ 2 + (s - 1) * (s - 1) ^ 2 := by ring
      have h44 : 2 * s ^ 2 * s ^ 2 + s ^ 2 * s ^ 2 = 3 * s ^ 4 := by ring
      omega
    have h5 := Nat.lt_of_mul_lt_mul_right (by omega : (2 * s ^ 2 + (s - 1)) * (s - 1) ^ 2 <
      (B'x₁.card + (s - 1)) * (s - 1) ^ 2)
    omega
  have hx₁_deg2 : 2 ≤ lineDegree L x₁ := hx₁_deg_of (by
    have : 2 ≤ 2 * s ^ 2 := by nlinarith only [hs]
    exact le_of_lt (lt_of_le_of_lt this hB'x₁_gt))
  let Q₂ := X \ (A₁ ∪ {x₁})
  have hQ₂_eq : Q₂ = (X \ {x₁}) \ (A₁ ∪ {x₁}) := by
    ext z; simp only [Q₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]; tauto
  have hcov_Q₂ : ∀ U ⊆ Q₂, U.card = s - 1 → ∃ A ∈ L, 2 ≤ (U ∩ A).card := by
    rw [hQ₂_eq]
    refine covered_sdiff_of_deg_two_matching hL.2.1 ?_ hA₁L ?_ hB'x₁_sub
      (by
        have : s ≤ 2 * s ^ 2 := by nlinarith only [hs]
        exact lt_of_le_of_lt (by omega) hB'x₁_gt)
      (by simp) hdeg2_B'x₁ hconn_B'x₁
    · intro S hS hScard
      have hScard' : S.card = s := by omega
      exact hL.2.2 S (hS.trans Finset.sdiff_subset) hScard'
    · intro z hz
      exact Finset.mem_sdiff.mpr
        ⟨hL.1 A₁ hA₁L hz, fun h ↦ hx₁_not_A₁ ((Finset.mem_singleton.mp h) ▸ hz)⟩
  have hQ₂_card : Q₂.card = (s - 2) * ℓ + r := by
    have hsub : A₁ ∪ {x₁} ⊆ X :=
      Finset.union_subset (hL.1 A₁ hA₁L) (Finset.singleton_subset_iff.mpr hx₁X)
    have hdisj : Disjoint A₁ {x₁} := Finset.disjoint_singleton_right.mpr hx₁_not_A₁
    have hc : Q₂.card = n - (ℓ + 1) := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, hn, ha₁_eq_ell]
    have hmul : (s - 1) * ℓ = (s - 2) * ℓ + ℓ := by
      have : s - 1 = (s - 2) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    omega
  have hdisj_A₁Q₂ : Disjoint A₁ Q₂ := by
    rw [Finset.disjoint_left]; intro z hzA hzQ
    exact (Finset.mem_sdiff.mp hzQ).2 (Finset.mem_union.mpr (Or.inl hzA))
  have hx₁_not_Q₂ : x₁ ∉ Q₂ :=
    fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self x₁)))
  by_cases hs3 : s = 3
  · subst hs3
    have hQ₂_card3 : Q₂.card = ℓ + r := by
      have : (3 - 2) * ℓ = ℓ := by omega
      rw [this] at hQ₂_card
      exact hQ₂_card
    have hr2 : r = 0 ∨ r = 1 := by omega
    rcases hr2 with hr0 | hr1
    · rw [hr0] at hQ₂_card3
      have htarget : ℓ + 2 ≤ L.card := by
        by_cases hQ₂L : Q₂ ∈ L
        · have hL_ge := (card_ge_of_min_deg_two hL.2.1 hA₁L (Finset.card_pos.mp (by omega))
            hd2_A₁ (Finset.singleton_subset_iff.mpr hQ₂L)
            (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hdisj_A₁Q₂.symm)).1
          rw [Finset.card_singleton, ha₁_eq_ell] at hL_ge
          omega
        · by_contra hL_lt
          exact s3_external_deg2_contra hL.2.1 hA₁L hdisj_A₁Q₂ (by omega) hcov_Q₂
            (fun A hAL ↦ by
              have hle_ell := hline_le_ell A hAL
              have hsub_le : (A ∩ Q₂).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              by_cases heq : (A ∩ Q₂).card = ℓ
              · have hAQ_eq_Q : A ∩ Q₂ = Q₂ :=
                  Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                have hA_eq_Q : A = Q₂ :=
                  (Finset.eq_of_subset_of_card_le
                    (fun z hz ↦ (Finset.mem_inter.mp (hAQ_eq_Q.symm ▸ hz)).1) (by omega)).symm
                exact absurd (hA_eq_Q ▸ hAL) hQ₂L
              · omega)
            hx₁_not_Q₂ hx₁_not_A₁ hx₁_deg2 (by omega)
      have hcast_t : ((ℓ + 2 : ℕ) : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast htarget
      push_cast at hcast_t
      have hcast : ((n - 1 : ℕ) : ℝ) = ((2 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 = 2 * ℓ)
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      norm_num at hcast ⊢
      linarith
    · rw [hr1] at hQ₂_card3
      have htarget : ℓ + 3 ≤ L.card := by
        by_contra hL_lt
        exact s3_external_deg2_contra hL.2.1 hA₁L hdisj_A₁Q₂ (by omega) hcov_Q₂
          (fun A hAL ↦ by
            have := hline_le_ell A hAL
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := Q₂))
            omega)
          hx₁_not_Q₂ hx₁_not_A₁ hx₁_deg2 (by omega)
      have hcast_t : ((ℓ + 3 : ℕ) : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast htarget
      push_cast at hcast_t
      have hcast : ((n - 1 : ℕ) : ℝ) = ((2 * ℓ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 = 2 * ℓ + 1)
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      norm_num at hcast ⊢
      linarith
  have hs4 : 4 ≤ s := by omega
  by_cases hr2 : 2 ≤ r
  · have hQ₂_large : n₀ ≤ Q₂.card := by
      have h2 : 2 ≤ s - 2 := by omega
      have hmul1 : (s - 1) * ℓ ≥ n - s + 1 := by omega
      have h2ell : 2 * ℓ ≤ (s - 2) * ℓ := Nat.mul_le_mul_right ℓ h2
      have hn_sub : (n - s) + s = n := Nat.sub_add_cancel (by omega)
      have hmul2 : (s - 1) * Q₂.card ≥ 2 * (n - s + 1) := by
        have hQ2_mul : (s - 1) * Q₂.card = (s - 1) * ((s - 2) * ℓ + r) :=
          congrArg ((s - 1) * ·) hQ₂_card
        have hassoc : (s - 1) * ((s - 2) * ℓ) = (s - 2) * ((s - 1) * ℓ) := by ring
        nlinarith only [hQ2_mul, hassoc, hmul1, h2ell, hr2, hs4]
      have h1 : (s - 1) * n₀ ≤ s * n₀ := Nat.mul_le_mul_right n₀ (by omega)
      have hmul3 : (s - 1) * n₀ ≤ (s - 1) * Q₂.card := by omega
      exact Nat.le_of_mul_le_mul_left hmul3 (by omega)
    have hQ₂_real : (Q₂.card : ℝ) = ((s : ℝ) - 2) * (ℓ : ℝ) + (r : ℝ) := by
      have hcast : (Q₂.card : ℝ) = (((s - 2) * ℓ + r : ℕ) : ℝ) := by exact_mod_cast hQ₂_card
      push_cast [Nat.cast_sub (by omega : 2 ≤ s)] at hcast; exact hcast
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hmax_Q₂ : ∀ B ∈ restrictCover L Q₂,
        (B.card : ℝ) ≤ ((Q₂.card : ℝ) - 1) / (((s - 1 : ℕ) : ℝ) - 1) := by
      intro B hB; rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
      rw [hs_sub, le_div_iff₀ hs2_pos, hQ₂_real]
      have hleA : ((A ∩ Q₂).card : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (hline_le_ell A hAL)
      nlinarith only [hleA, hs2_pos, hr_real]
    have hind_Q₂ := (hind (s - 1) (by omega) le_rfl).1 hQ₂_large rfl
      (isSCover_restrictCover hL.2.1 hcov_Q₂) hmax_Q₂
    rw [hs_sub] at hind_Q₂
    have hcard_le : (restrictCover L Q₂).card + 1 ≤ L.card := by
      simpa using restrictCover_card_add_le hL.2.1 (Finset.singleton_subset_iff.mpr hA₁L)
        (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hdisj_A₁Q₂)
    have hcard_real : ((restrictCover L Q₂).card : ℝ) + 1 ≤ (L.card : ℝ) := by
      exact_mod_cast hcard_le
    have hQ₂_gt_ell : (ℓ : ℝ) < ((Q₂.card : ℝ) - 1) / ((s : ℝ) - 2) := by
      rw [lt_div_iff₀ hs2_pos, hQ₂_real]
      nlinarith only [hs2_pos, hr_real]
    have hL_gt_nat : ((ℓ + s - 1 : ℕ) : ℝ) < (L.card : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ + s)]
      linarith
    have hL_ge_s : (ℓ : ℝ) + (s : ℝ) ≤ (L.card : ℝ) := by
      have hnat : ℓ + s - 1 < L.card := by exact_mod_cast hL_gt_nat
      exact_mod_cast (show ℓ + s ≤ L.card by omega)
    have hdiv_lt : ((n : ℝ) - 1) / ((s : ℝ) - 1) < (ℓ : ℝ) + 1 := by
      rw [div_lt_iff₀ hs1_pos]
      have hn1_real : (n : ℝ) - 1 = ((s : ℝ) - 1) * (ℓ : ℝ) + (r : ℝ) := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (((s - 1) * ℓ + r : ℕ) : ℝ) := by exact_mod_cast hqr
        push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ s)] at hcast
        exact hcast
      have hr_lt_real : (r : ℝ) < (s : ℝ) - 1 := by
        have hcast : (r : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt
        push_cast [Nat.cast_sub (by omega : 1 ≤ s)] at hcast; exact hcast
      rw [hn1_real]
      linarith
    linarith
  have hr01 : r = 0 ∨ r = 1 := by omega
  have hex_Xv : ∀ p : V, ∃ A : Finset V, p ∈ B'x₁ → A ∈ L ∧ A ≠ A₁ ∧ p ∈ A ∧ x₁ ∈ A := fun p ↦
    if hp : p ∈ B'x₁ then
      let ⟨A, hA⟩ := hconn_B'x₁ p hp
      ⟨A, fun _ ↦ hA⟩
    else
      ⟨∅, fun hp' ↦ absurd hp' hp⟩
  choose Xv hXv_spec using hex_Xv
  have hXv_inj : (B'x₁ : Set V).InjOn Xv := by
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    obtain ⟨hXv₁L, hXv₁_ne, hv₁X, _⟩ := hXv_spec v₁ hv₁
    obtain ⟨_, _, hv₂X, _⟩ := hXv_spec v₂ hv₂
    exact hXv₁_ne (eq_of_mem_of_mem_of_pairwise_inter_le_one hL.2.1 hXv₁L hA₁L hne hv₁X
      (heq ▸ hv₂X) (hB'x₁_sub hv₁) (hB'x₁_sub hv₂))
  have hind52 := case52_induction hs4 hind hn_ge_sn0 hn hL hmax hqr hr01 hℓ_ge3 hA₁L ha₁_eq_ell
    hd2_A₁ hx₁X hx₁_deg2 hB'x₁_gt Xv (fun v hv ↦ (hXv_spec v hv).1)
    (fun v hv ↦ (hXv_spec v hv).2.2.2) hXv_inj
    1 (by omega) (by omega) {A₁} (Finset.singleton_subset_iff.mpr hA₁L)
    (Finset.card_singleton A₁) (Finset.mem_singleton_self A₁)
    (by simp) (by simp [ha₁_eq_ell])
    (fun B hB ↦ (Finset.mem_singleton.mp hB) ▸ Finset.disjoint_singleton_right.mpr hx₁_not_A₁)
    (by simpa [Q₂] using hcov_Q₂)
  have hcast_t : ((ℓ + s - 1 + r : ℕ) : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hind52
  push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ + s)] at hcast_t
  have hdiv_le : ((n : ℝ) - 1) / ((s : ℝ) - 1) ≤ (ℓ : ℝ) + (r : ℝ) := by
    rw [div_le_iff₀ hs1_pos]
    have hn1_real : (n : ℝ) - 1 = ((s : ℝ) - 1) * (ℓ : ℝ) + (r : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (((s - 1) * ℓ + r : ℕ) : ℝ) := by exact_mod_cast hqr
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ s)] at hcast
      exact hcast
    rw [hn1_real]
    rcases hr01 with hr0 | hr1
    · have hr0' : (r : ℝ) = 0 := by exact_mod_cast hr0
      rw [hr0']; nlinarith only [hs1_pos]
    · have hr1' : (r : ℝ) = 1 := by exact_mod_cast hr1
      rw [hr1']; nlinarith only [hs_real]
  linarith

/-- **Combined inductive step** (`s ≥ 3`): assuming `IndHyp.{u} s' n₀` for all `2 ≤ s' ≤ s - 1`
and the Case 1–3 strict bound `hsmall`, every `s`-cover `L` on `n ≥ n₀Large s n₀ nSmall` points
with all lines of size at most `(n - 1)/(s - 1)` satisfies `|L| ≥ (n - 1)/(s - 1) + s - 1`. -/
theorem indStep_lower_bound {s n₀ nSmall n : ℕ} (hs : 3 ≤ s)
    (hind : ∀ s', 2 ≤ s' → s' ≤ s - 1 → IndHyp.{u} s' n₀)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L)
    (hsmall : (∀ A ∈ L, (A.card : ℝ) ≤
      (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ)) →
      ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ))
    (hn_large : n₀Large s n₀ nSmall ≤ n)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (L.card : ℝ) := by
  by_cases hstrict : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1
  · exact le_of_lt (claim_strict_below_floor hs (hind (s - 1) (by omega) le_rfl)
      hn hL hsmall hn_large hstrict)
  · push Not at hstrict
    obtain ⟨A₁, hA₁L, ha₁_gt⟩ := hstrict
    exact case5_lower_bound hs hind hn_large hn hL hmax hA₁L ha₁_gt

end LargeMaxLine

end Papers.arxiv_2411_14634
