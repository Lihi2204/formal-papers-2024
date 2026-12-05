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

public import Papers.arxiv_2411_14634.SmallMaxLineCase2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cases 1–3 of Theorem 1: Strict Lower Bound for Small and Intermediate Maximum Lines

This module completes the formalization of Cases 1, 2, and 3 of Section 2 of Chakravarty and
Mubayi (`scover.tex`, lines 164–171 and 270–474), proving Case 3
(`case3_lower_bound`) and combining Cases 1–3 into the unified theorem
`small_max_line_strict_lower_bound`.

## Main declarations
* `Papers.arxiv_2411_14634.case3_lower_bound`: Case 3
  (`10\sqrt{sn} \le a_1 \le (1/(s - 1) - \varepsilon) n`).
* `Papers.arxiv_2411_14634.small_max_line_strict_lower_bound`: unified strict lower bound
  covering Cases 1–3 (re-exporting `SmallMaxLineAux` and `SmallMaxLineCase2`).

## Source correspondence
* Case 3 (`scover.tex`, lines 434–474): `case3_lower_bound`.
* Cases 1–3 unified (`scover.tex`, lines 270–474): `small_max_line_strict_lower_bound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

section Case3

variable {V : Type u} [DecidableEq V]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have h2ab : 2 * (f a * ∑ i ∈ s, f i) ≤ (s.card : ℝ) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
      have hsum : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
          (s.card : ℝ) * f a ^ 2 - 2 * (f a * ∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      linarith only [hsum, hexp]
    nlinarith only [ih, h2ab, sq_nonneg (f a)]

/-- **Case 3** (`scover.tex`, lines 434–474): if
`10\sqrt{sn} \le a_1 \le (1/(s - 1) - \varepsilon) n`, then
`|\mathcal{L}| > (n - 1)/(s - 1) + s - 1`. -/
theorem case3_lower_bound {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    (hn_large : n₀Small s n₀ ≤ n) {X : Finset V} {L : Finset (Finset V)}
    (hn : X.card = n) (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_ge : 10 * Real.sqrt ((s : ℝ) * (n : ℝ)) ≤ (A₁.card : ℝ))
    (ha₁_le : (A₁.card : ℝ) ≤ (1 / ((s : ℝ) - 1) - εParam s) * (n : ℝ)) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  classical
  by_contra hL_le
  push Not at hL_le
  have hs1 := hs1_pos hs
  have hs2 := hs2_pos hs
  have hs3 := hs_real hs
  have hs4 := (s_sq_le_s4 hs).2
  have hn_pos := n_pos_of_large hs hn_large
  have hsq_pos : 0 < Real.sqrt n := by
    have : (0 : ℝ) < (1000 * (s : ℝ) ^ 4) ^ 20 := by
      have : (0 : ℝ) < (s : ℝ) := by linarith only [hs3]
      positivity
    exact lt_of_lt_of_le this (sqrt_n_large hn_large).1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n :=
    le_trans (one_le_pow₀ (by nlinarith only [hs3, hs4])) (sqrt_n_large hn_large).1
  have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
  have hδ0 := (δ_hierarchy hs).2.2.2.2.1
  have hδhalf := (δ_hierarchy hs).2.2.2.2.2.2.2.2.2.2.1
  have hsn_eq : Real.sqrt ((s : ℝ) * (n : ℝ)) = Real.sqrt s * Real.sqrt n :=
    Real.sqrt_mul (by positivity) n
  have hsqrt_s_ge1 : (1 : ℝ) ≤ Real.sqrt s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have ha₁_ge_sqrt : (1 - δParam s) * Real.sqrt n ≤ (A₁.card : ℝ) := by
    rw [hsn_eq] at ha₁_ge; nlinarith only [ha₁_ge, hsqrt_s_ge1, hδ0, hsq_pos]
  have ha₁_pos : (0 : ℝ) < (A₁.card : ℝ) := by
    have : (0 : ℝ) < (1 - δParam s) * Real.sqrt n :=
      mul_pos (by linarith only [hδhalf]) hsq_pos
    linarith only [ha₁_ge_sqrt, this]
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast ha₁_pos)
  obtain ⟨v, hvA₁, hd_min⟩ := Finset.exists_min_image A₁ (fun w ↦ lineDegree L w) hA₁_ne
  let d := lineDegree L v
  have hd_ge1 : 1 ≤ d := Finset.card_pos.mpr ⟨A₁, mem_lineNbhd.mpr ⟨hA₁, hvA₁⟩⟩
  have hinv := inv_sqrt_n_le_δ₂ hs hn_large
  have hmul_inv : (1000 * (s : ℝ) ^ 4) ^ 4 ≤ δ₂Param s * Real.sqrt n :=
    (div_le_iff₀ hsq_pos).mp hinv
  have hδ2_lt_ε : δ₂Param s < εParam s := by
    have h1 : δ₂Param s ≤ 1 / (1000 * (s : ℝ) ^ 4) ^ 16 := by
      rw [δ₂Param_def, ηParam_def]; ring_nf; exact le_rfl
    have h2 : 10 * (s : ℝ) ^ 2 < (1000 * (s : ℝ) ^ 4) ^ 16 := by
      have hlt : 10 * (s : ℝ) ^ 2 < 1000 * (s : ℝ) ^ 4 := by
        linarith [show (0 : ℝ) < (s : ℝ) ^ 2 by positivity]
      exact lt_of_lt_of_le hlt (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide))
    rw [εParam_def]
    exact lt_of_le_of_lt h1 ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  have hQ_contra : ∀ w ∈ X, 1 ≤ lineDegree L w →
      ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) <
        ((X \ (lineNbhd L w).biUnion id).card : ℝ) → False := by
    intro w hwX hw_deg hQw
    obtain ⟨hb5_1, _⟩ := hn_bounds_5_cond hs hn_large
    have hb2 := lemma_bounds_2 hs hind hb5_1 hn hL hmax hwX hw_deg hQw
    let Qw := X \ (lineNbhd L w).biUnion id
    have hmul_r : ((s : ℝ) - 2) * (n : ℝ) < (Qw.card : ℝ) * ((s : ℝ) - 1) :=
      (div_lt_iff₀ hs1).mp (by
        calc ((s : ℝ) - 2) * (n : ℝ) / ((s : ℝ) - 1)
            = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) := by ring
          _ < (Qw.card : ℝ) := hQw)
    have hmul_nat : (s - 2) * n < Qw.card * (s - 1) := by
      have hcast : (((s - 2) * n : ℕ) : ℝ) < ((Qw.card * (s - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_sub (by omega : 1 ≤ s)]
        exact hmul_r
      exact_mod_cast hcast
    have hQw_pos : 1 ≤ Qw.card := by
      by_contra h0; push Not at h0
      have hQw0 : Qw.card = 0 := by omega
      rw [hQw0, Nat.zero_mul] at hmul_nat
      omega
    have hn1_w : 1 ≤ n := by have : 3 ≤ n := le_trans (le_max_right _ _) hb5_1; omega
    have hnat_ineq : (n - 1) * (s - 2) ≤ (Qw.card - 1) * (s - 1) := by
      have hsucc : (s - 2) * n + 1 ≤ Qw.card * (s - 1) := Nat.succ_le_of_lt hmul_nat
      have h1 : (n - 1) * (s - 2) + (s - 2) = (s - 2) * n := by
        calc (n - 1) * (s - 2) + (s - 2) = ((n - 1) + 1) * (s - 2) := by ring
          _ = n * (s - 2) := by rw [Nat.sub_add_cancel hn1_w]
          _ = (s - 2) * n := Nat.mul_comm _ _
      have h2 : (Qw.card - 1) * (s - 1) + (s - 1) = Qw.card * (s - 1) := by
        calc (Qw.card - 1) * (s - 1) + (s - 1) = ((Qw.card - 1) + 1) * (s - 1) := by ring
          _ = Qw.card * (s - 1) := by rw [Nat.sub_add_cancel hQw_pos]
      omega
    by_cases hnat_lt : (n - 1) * (s - 2) < (Qw.card - 1) * (s - 1)
    · have hQ_sub : ((n : ℝ) - 1) / ((s : ℝ) - 1) <
          ((Qw.card : ℝ) - 1) / ((s : ℝ) - 2) := by
        rw [div_lt_div_iff₀ hs1 hs2]
        have hcast : (((n - 1) * (s - 2) : ℕ) : ℝ) < (((Qw.card - 1) * (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat_lt
        push_cast [Nat.cast_sub hn1_w, Nat.cast_sub hQw_pos,
          Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_sub (by omega : 1 ≤ s)] at hcast
        exact hcast
      have hw_deg_r : (1 : ℝ) ≤ (lineDegree L w : ℝ) := by exact_mod_cast hw_deg
      have hb2' : ((Qw.card : ℝ) - 1) / ((s : ℝ) - 2) + ((s : ℝ) - 2) + (lineDegree L w : ℝ) ≤
          (L.card : ℝ) := hb2
      dsimp only [Qw] at hb2' hQ_sub
      linarith [hb2', hQ_sub, hw_deg_r, hL_le]
    · have hnat_eq : (Qw.card - 1) * (s - 1) = (n - 1) * (s - 2) := by omega
      have hQ_sub_eq : ((Qw.card : ℝ) - 1) / ((s : ℝ) - 2) =
          ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
        rw [div_eq_div_iff hs2.ne' hs1.ne']
        have hcast : (((Qw.card - 1) * (s - 1) : ℕ) : ℝ) = (((n - 1) * (s - 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat_eq
        push_cast [Nat.cast_sub hn1_w, Nat.cast_sub hQw_pos,
          Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_sub (by omega : 1 ≤ s)] at hcast
        exact hcast
      have hw_deg_r : (1 : ℝ) ≤ (lineDegree L w : ℝ) := by exact_mod_cast hw_deg
      have hb2' : ((Qw.card : ℝ) - 1) / ((s : ℝ) - 2) + ((s : ℝ) - 2) + (lineDegree L w : ℝ) ≤
          (L.card : ℝ) := hb2
      dsimp only [Qw] at hb2' hQ_sub_eq
      have hw_deg_le1 : (lineDegree L w : ℝ) ≤ 1 := by linarith [hb2', hQ_sub_eq, hL_le]
      have hw_deg1 : lineDegree L w = 1 := by
        have : lineDegree L w ≤ 1 := by exact_mod_cast hw_deg_le1
        omega
      obtain ⟨Bw, hBw_mem⟩ := Finset.card_pos.mp hw_deg
      obtain ⟨hBwL, hwBw⟩ := mem_lineNbhd.mp hBw_mem
      have hnbhd_w : lineNbhd L w = {Bw} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hBw_mem, fun B hB ↦
          Finset.card_le_one.mp (by rw [← lineDegree_def]; exact le_of_eq hw_deg1) B hB Bw hBw_mem⟩
      have hQw_eq : Qw = X \ Bw := by simp [Qw, hnbhd_w]
      have hBw_le_n : Bw.card ≤ n := by rw [← hn]; exact Finset.card_le_card (hL.1 Bw hBwL)
      have hQw_card : Qw.card = n - Bw.card := by
        rw [hQw_eq, Finset.card_sdiff_of_subset (hL.1 Bw hBwL), hn]
      have hBw_mul : Bw.card * (s - 1) = n - 1 := by
        have hsub_eq : (n - 1 - Bw.card) * (s - 1) = (n - 1) * (s - 2) := by
          have : Qw.card - 1 = n - 1 - Bw.card := by omega
          rwa [this] at hnat_eq
        have hs_split : s - 1 = (s - 2) + 1 := by omega
        have h1 : (n - 1) * (s - 1) = (n - 1) * (s - 2) + (n - 1) := by
          rw [hs_split, Nat.mul_add, Nat.mul_one]
        have h2 : (n - 1) * (s - 1) = (n - 1 - Bw.card) * (s - 1) + Bw.card * (s - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hBw_real : ((n : ℝ) - 1) / ((s : ℝ) - 1) ≤ (A₁.card : ℝ) := by
        have h1 : ((n : ℝ) - 1) / ((s : ℝ) - 1) = (Bw.card : ℝ) := by
          rw [div_eq_iff hs1.ne']
          have hcast : ((Bw.card * (s - 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast hBw_mul
          push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub hn1_w] at hcast
          exact hcast.symm
        rw [h1]
        exact_mod_cast hA₁_max Bw hBwL
      have hε_pos : 0 < εParam s := by rw [εParam_def]; positivity
      have hsq_gt : 10 * (s : ℝ) ^ 2 < Real.sqrt n := by
        have h1 : 10 * (s : ℝ) ^ 2 < (1000 * (s : ℝ) ^ 4) ^ 20 := by
          have hlt : 10 * (s : ℝ) ^ 2 < 1000 * (s : ℝ) ^ 4 := by
            linarith only [hs3, hs4, show (0 : ℝ) < (s : ℝ) ^ 2 by positivity]
          exact lt_of_lt_of_le hlt (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide))
        linarith only [h1, (sqrt_n_large hn_large).1]
      have hn_gt : 10 * (s : ℝ) ^ 2 < (n : ℝ) := by
        rw [hn_eq]
        nlinarith only [hsq_gt, hsq1, show (0 : ℝ) < (s : ℝ) ^ 2 by positivity]
      have hεn : 1 < εParam s * (n : ℝ) := by
        rw [εParam_def, div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith only [hn_gt]
      have h1_le : 1 / ((s : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hs1]; linarith only [hs3]
      have h_expand : (1 / ((s : ℝ) - 1) - εParam s) * (n : ℝ) =
          (n : ℝ) / ((s : ℝ) - 1) - εParam s * (n : ℝ) := by ring
      have h_n_div : (n : ℝ) / ((s : ℝ) - 1) =
          ((n : ℝ) - 1) / ((s : ℝ) - 1) + 1 / ((s : ℝ) - 1) := by field_simp; ring
      linarith only [ha₁_le, hBw_real, hεn, h1_le, h_expand, h_n_div]
  -- Subcase `d = 1`: `P = A₁`, so `|Q| = n - a₁ ≥ ((s - 2)/(s - 1) + ε) n`.
  by_cases hd1 : d = 1
  · have hnbhd_eq : lineNbhd L v = {A₁} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_lineNbhd.mpr ⟨hA₁, hvA₁⟩, fun B hB ↦
        Finset.card_le_one.mp (by rw [← lineDegree_def]; exact le_of_eq hd1)
          B hB A₁ (mem_lineNbhd.mpr ⟨hA₁, hvA₁⟩)⟩
    have hP_eq : (lineNbhd L v).biUnion id = A₁ := by simp [hnbhd_eq]
    have hQ_card : (X \ (lineNbhd L v).biUnion id).card = n - A₁.card := by
      rw [hP_eq, Finset.card_sdiff_of_subset (hL.1 A₁ hA₁), hn]
    have hQ_r : ((X \ (lineNbhd L v).biUnion id).card : ℝ) = (n : ℝ) - (A₁.card : ℝ) := by
      rw [hQ_card, Nat.cast_sub (by rw [← hn]; exact Finset.card_le_card (hL.1 A₁ hA₁))]
    have hQ_gt : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) <
        ((X \ (lineNbhd L v).biUnion id).card : ℝ) := by
      have hε_pos : 0 < εParam s := by rw [εParam_def]; positivity
      have hn_split : (n : ℝ) = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) +
          1 / ((s : ℝ) - 1) * (n : ℝ) := by field_simp; ring
      nlinarith only [hQ_r, ha₁_le, hε_pos, hn_split, hn_pos]
    exact hQ_contra v (hL.1 A₁ hA₁ hvA₁) hd_ge1 hQ_gt
  have hd_ge2 : 2 ≤ d := by omega
  let P : Finset V := (lineNbhd L v).biUnion id
  let Q : Finset V := X \ P
  have hPQ : Q.card + P.card = n := by
    rw [← hn]
    exact Finset.card_sdiff_add_card_eq_card fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
      exact hL.1 A (mem_lineNbhd.mp hA).1 hxA
  have hQ_le : (Q.card : ℝ) ≤ ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) := by
    by_contra hgt; push Not at hgt
    exact hQ_contra v (hL.1 A₁ hA₁ hvA₁) hd_ge1 hgt
  have hP_ge : (n : ℝ) / ((s : ℝ) - 1) ≤ (P.card : ℝ) := by
    have hPQ_r : (Q.card : ℝ) + (P.card : ℝ) = (n : ℝ) := by exact_mod_cast hPQ
    have : (n : ℝ) = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) + (n : ℝ) / ((s : ℝ) - 1) := by
      field_simp; ring
    linarith only [hPQ_r, hQ_le, this]
  have ha₁_nat_pos : 0 < A₁.card := by exact_mod_cast ha₁_pos
  have hdiv_pos : 0 < (s - 1) * A₁.card := Nat.mul_pos (by omega) ha₁_nat_pos
  let q := ((n - 1) + (s - 1) * (s - 2)) / ((s - 1) * A₁.card)
  let r := ((n - 1) + (s - 1) * (s - 2)) % ((s - 1) * A₁.card)
  have hqr : (n - 1) + (s - 1) * (s - 2) = ((s - 1) * A₁.card) * q + r :=
    (Nat.div_add_mod _ _).symm
  have hr : r < (s - 1) * A₁.card := Nat.mod_lt _ hdiv_pos
  obtain ⟨hb5_1, hb5_2⟩ := hn_bounds_5_cond hs hn_large
  have hd_cases : d = q ∨ d = q + 1 := by
    by_contra hneither; push Not at hneither
    linarith [lemma_bounds_5 hs hind hδ0 hδhalf hb5_1 hb5_2 hn hL hmax hA₁ hA₁_max ha₁_ge_sqrt
      hvA₁ hd_min hqr hr hneither.1 hneither.2]
  have hn1 : 1 ≤ n := by have : 3 ≤ n := le_trans (le_max_right _ _) hb5_1; omega
  have hqr_real : ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) =
      ((s : ℝ) - 1) * (A₁.card : ℝ) * (q : ℝ) + (r : ℝ) := by
    have hcast : (((n - 1) + (s - 1) * (s - 2) : ℕ) : ℝ) =
        ((((s - 1) * A₁.card) * q + r : ℕ) : ℝ) := by exact_mod_cast hqr
    push_cast [Nat.cast_sub hn1, Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_sub (by omega : 2 ≤ s)] at hcast
    exact hcast
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hd_le_q1 : (d : ℝ) ≤ (q : ℝ) + 1 := by
    rcases hd_cases with h | h <;> rw [h] <;> simp
  have hda₁_up : (d : ℝ) * (A₁.card : ℝ) ≤
      ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 2) + (A₁.card : ℝ) := by
    have hq_mul : ((s : ℝ) - 1) * (A₁.card : ℝ) * (q : ℝ) ≤
        ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) := by linarith only [hqr_real, hr_nonneg]
    have hq_le : (q : ℝ) * (A₁.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 2) := by
      rw [div_add' _ _ _ (ne_of_gt hs1), le_div_iff₀ hs1]
      linarith only [hq_mul,
        show (q : ℝ) * (A₁.card : ℝ) * ((s : ℝ) - 1) =
          ((s : ℝ) - 1) * (A₁.card : ℝ) * (q : ℝ) by ring,
        show ((n : ℝ) - 1) + ((s : ℝ) - 2) * ((s : ℝ) - 1) =
          ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) by ring]
    nlinarith only [hd_le_q1, hq_le, ha₁_pos]
  by_cases hd_big : s + 2 ≤ d
  · -- Subcase `d ≥ s + 2`: at most 2 sets in `lineNbhd L v` have size `< a₁ / 2`.
    let small := (lineNbhd L v).filter fun A ↦ (A.card : ℝ) < (A₁.card : ℝ) / 2
    have hsmall_le2 : small.card ≤ 2 := by
      by_contra h3; push Not at h3
      have h3r : (3 : ℝ) ≤ (small.card : ℝ) := by exact_mod_cast h3
      have hP_le_sum : (P.card : ℝ) ≤ ∑ A ∈ lineNbhd L v, (A.card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : P.card ≤ ∑ A ∈ lineNbhd L v, A.card)
      rw [← Finset.sum_sdiff (Finset.filter_subset
        (fun A ↦ (A.card : ℝ) < (A₁.card : ℝ) / 2) _)] at hP_le_sum
      have hsum_small : ∑ A ∈ small, (A.card : ℝ) ≤ (small.card : ℝ) * ((A₁.card : ℝ) / 2) := by
        calc ∑ A ∈ small, (A.card : ℝ) ≤ ∑ _ ∈ small, ((A₁.card : ℝ) / 2) :=
              Finset.sum_le_sum fun A hA ↦ le_of_lt (Finset.mem_filter.mp hA).2
          _ = (small.card : ℝ) * ((A₁.card : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hrem_card : ((lineNbhd L v \ small).card : ℝ) = (d : ℝ) - (small.card : ℝ) := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
          (fun A ↦ (A.card : ℝ) < (A₁.card : ℝ) / 2) (lineNbhd L v))
        have hr : ((lineNbhd L v \ small).card : ℝ) + (small.card : ℝ) = (d : ℝ) := by
          exact_mod_cast h
        linarith only [hr]
      have hsum_big : ∑ A ∈ lineNbhd L v \ small, (A.card : ℝ) ≤
          ((d : ℝ) - (small.card : ℝ)) * (A₁.card : ℝ) := by
        calc ∑ A ∈ lineNbhd L v \ small, (A.card : ℝ)
            ≤ ∑ _ ∈ lineNbhd L v \ small, (A₁.card : ℝ) :=
              Finset.sum_le_sum fun A hA ↦ by
                exact_mod_cast hA₁_max A (mem_lineNbhd.mp (Finset.mem_sdiff.mp hA).1).1
          _ = ((lineNbhd L v \ small).card : ℝ) * (A₁.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d : ℝ) - (small.card : ℝ)) * (A₁.card : ℝ) := by rw [hrem_card]
      have ha₁_gt_2s : 2 * ((s : ℝ) - 2) < (A₁.card : ℝ) := by
        have hcoeff := poly_le_1000_s4 hs (show 2 * ((s : ℝ) - 2) ≤ 1000 * (s : ℝ) ^ 4 by
          nlinarith only [hs3, hs4])
        have hcoeff20 : 2 * ((s : ℝ) - 2) ≤ (1000 * (s : ℝ) ^ 4) ^ 20 :=
          le_trans hcoeff (pow_le_pow_right₀
            (show (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
            (by decide : 4 ≤ 20))
        have hsq := (sqrt_n_large hn_large).1
        rw [hsn_eq] at ha₁_ge
        have h10 : 10 * Real.sqrt n ≤ 10 * (Real.sqrt s * Real.sqrt n) := by
          nlinarith only [hsqrt_s_ge1, hsq_pos]
        linarith only [ha₁_ge, h10, hcoeff20, hsq, hsq_pos]
      have hdiv : ((n : ℝ) - 1) / ((s : ℝ) - 1) = (n : ℝ) / ((s : ℝ) - 1) - 1 / ((s : ℝ) - 1) := by
        ring
      have h1 : 0 < 1 / ((s : ℝ) - 1) := by positivity
      nlinarith only [hP_le_sum, hsum_small, hsum_big, hda₁_up, ha₁_gt_2s, h3r, hP_ge, hdiv, h1]
    let big := lineNbhd L v \ small
    have hbig_ge_s : s ≤ big.card := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun A ↦ (A.card : ℝ) < (A₁.card : ℝ) / 2) (lineNbhd L v))
      have : big.card + small.card = d := h
      omega
    obtain ⟨S_lines, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hbig_ge_s
    let equivS := S_lines.equivFinOfCardEq hS_card
    let ι : Fin s → Finset V := fun k ↦ (equivS.symm k).1
    have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ equivS.symm.injective (Subtype.ext h)
    have hι_mem : ∀ k, ι k ∈ L := fun k ↦
      (mem_lineNbhd.mp (Finset.mem_sdiff.mp (hS_sub (equivS.symm k).2)).1).1
    let m₀ : ℕ := Nat.floor (4 * Real.sqrt ((s : ℝ) * (n : ℝ)))
    have hm₀_le : ∀ k : Fin s, m₀ ≤ ((ι k).erase v).card := by
      intro k
      have hk_big := hS_sub (equivS.symm k).2
      have hk_nbhd := (Finset.mem_sdiff.mp hk_big).1
      have hk_ge : (A₁.card : ℝ) / 2 ≤ ((ι k).card : ℝ) := by
        have hnot := (Finset.mem_sdiff.mp hk_big).2
        simp only [small, Finset.mem_filter, not_and, not_lt] at hnot
        exact hnot hk_nbhd
      have hm₀_r : (m₀ : ℝ) ≤ 4 * Real.sqrt ((s : ℝ) * (n : ℝ)) := Nat.floor_le (by positivity)
      have h1 : 1 ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := by
        rw [hsn_eq]; nlinarith only [hsqrt_s_ge1, hsq1]
      have hcard_erase : ((ι k).erase v).card = (ι k).card - 1 :=
        Finset.card_erase_of_mem (mem_lineNbhd.mp hk_nbhd).2
      have h_le : (m₀ : ℝ) ≤ (((ι k).erase v).card : ℝ) := by
        have hpos1 : 1 ≤ (ι k).card := by
          have : (0 : ℝ) < ((ι k).card : ℝ) := by linarith only [hk_ge, ha₁_pos]
          exact_mod_cast this
        rw [hcard_erase, Nat.cast_sub hpos1, Nat.cast_one]
        linarith only [hm₀_r, hk_ge, ha₁_ge, h1]
      exact_mod_cast h_le
    have hex_A' : ∀ k : Fin s, ∃ B ⊆ (ι k).erase v, B.card = m₀ := fun k ↦
      Finset.exists_subset_card_eq (hm₀_le k)
    choose A' hA'_sub_erase hA'_card using hex_A'
    have hA'_sub : ∀ k, A' k ⊆ ι k := fun k ↦ (hA'_sub_erase k).trans (Finset.erase_subset _ _)
    have hA'_disj : ∀ k j, k ≠ j → Disjoint (A' k) (ι j) := by
      intro k j hkj
      rw [Finset.disjoint_left]
      intro x hxA hxιj
      have hxv : x ≠ v := (Finset.mem_erase.mp (hA'_sub_erase k hxA)).1
      have hxιk : x ∈ ι k := hA'_sub k hxA
      have hvιk : v ∈ ι k := (mem_lineNbhd.mp (Finset.mem_sdiff.mp (hS_sub (equivS.symm k).2)).1).2
      have hvιj : v ∈ ι j := (mem_lineNbhd.mp (Finset.mem_sdiff.mp (hS_sub (equivS.symm j).2)).1).2
      exact hkj (hι_inj (eq_of_mem_of_mem_of_pairwise_inter_le_one hL.2.1 (hι_mem k) (hι_mem j)
        hxv hxιk hvιk hxιj hvιj))
    have hb3 := lemma_bounds_3 hL ι hι_mem A' hA'_sub hA'_disj
    simp only [hA'_card] at hb3
    have hprod_eq : (∏ _ : Fin s, (m₀ : ℝ)) = (m₀ : ℝ) ^ 2 * (m₀ : ℝ) ^ (s - 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]
      congr 1; omega
    have hesymm_eq : ((Finset.univ.val.map fun _ : Fin s ↦ (m₀ : ℝ)).esymm (s - 2)) =
        (s.choose (s - 2) : ℝ) * (m₀ : ℝ) ^ (s - 2) := by
      rw [Finset.esymm_map_val]
      have hterm : ∑ U ∈ (Finset.univ : Finset (Fin s)).powersetCard (s - 2),
          ∏ _ ∈ U, (m₀ : ℝ) =
          ∑ _ ∈ (Finset.univ : Finset (Fin s)).powersetCard (s - 2), (m₀ : ℝ) ^ (s - 2) := by
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [Finset.prod_const, (Finset.mem_powersetCard.mp hU).2]
      rw [hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hprod_eq, hesymm_eq] at hb3
    have hm₀_gt : 3 * Real.sqrt ((s : ℝ) * (n : ℝ)) ≤ (m₀ : ℝ) := by
      have h1 : 4 * Real.sqrt ((s : ℝ) * (n : ℝ)) - 1 ≤ (m₀ : ℝ) :=
        le_of_lt (Nat.sub_one_lt_floor _)
      have h2 : 1 ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := by
        rw [hsn_eq]; nlinarith only [hsqrt_s_ge1, hsq1]
      linarith only [h1, h2]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by
      have : 0 < Real.sqrt ((s : ℝ) * (n : ℝ)) := by positivity
      linarith only [hm₀_gt, this]
    have hm₀_sq : (m₀ : ℝ) ^ 2 ≤ (L.card : ℝ) * (s.choose (s - 2) : ℝ) := by
      have hpow_pos : (0 : ℝ) < (m₀ : ℝ) ^ (s - 2) := pow_pos hm₀_pos _
      rw [← mul_assoc] at hb3
      exact le_of_mul_le_mul_right hb3 hpow_pos
    have hchoose_eq : 2 * (s.choose (s - 2) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
      have hsymm : s.choose (s - 2) = s.choose 2 := by
        rw [← Nat.choose_symm (by omega : 2 ≤ s)]
      rw [hsymm]
      have h2 : 2 * s.choose 2 = s * (s - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
      have h2r : (2 : ℝ) * (s.choose 2 : ℝ) = (s : ℝ) * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at h2r
      exact h2r
    have hm₀_sq_low : 9 * (s : ℝ) * (n : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
      calc 9 * (s : ℝ) * (n : ℝ) = (3 * Real.sqrt ((s : ℝ) * (n : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ (m₀ : ℝ) ^ 2 := by gcongr
    have hL_big : 18 * (n : ℝ) ≤ (L.card : ℝ) * ((s : ℝ) - 1) := by
      have h1 : 18 * (s : ℝ) * (n : ℝ) ≤ (L.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) := by
        calc 18 * (s : ℝ) * (n : ℝ) ≤ 2 * (m₀ : ℝ) ^ 2 := by linarith only [hm₀_sq_low]
          _ ≤ 2 * ((L.card : ℝ) * (s.choose (s - 2) : ℝ)) := by gcongr
          _ = (L.card : ℝ) * (2 * (s.choose (s - 2) : ℝ)) := by ring
          _ = (L.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) := by rw [hchoose_eq]
      have hswap : (L.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) =
          (s : ℝ) * ((L.card : ℝ) * ((s : ℝ) - 1)) := by ring
      exact le_of_mul_le_mul_left (by linarith only [h1, hswap])
        (by linarith only [hs3] : (0 : ℝ) < (s : ℝ))
    have hL_gt : ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
      rw [div_add', div_lt_iff₀ hs1]
      · have h2 := (sqrt_n_large hn_large).2
        have hpow := poly_le_1000_s4 hs (show ((s : ℝ) - 1) ^ 2 ≤ 1000 * (s : ℝ) ^ 4 by
          nlinarith only [hs3, hs4])
        have hpow40 : ((s : ℝ) - 1) ^ 2 ≤ (1000 * (s : ℝ) ^ 4) ^ 40 :=
          le_trans hpow (pow_le_pow_right₀
            (show (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
            (by decide : 4 ≤ 40))
        linarith only [hL_big, h2, hpow40,
          show ((s : ℝ) - 1) * ((s : ℝ) - 1) = ((s : ℝ) - 1) ^ 2 by ring]
      · exact ne_of_gt hs1
    linarith only [hL_gt, hL_le]
  -- Subcase `2 ≤ d ≤ s + 1`: double-count `T_i` over low-degree vertices in `A₁`.
  push Not at hd_big
  have hd_le_s1 : (d : ℝ) ≤ (s : ℝ) + 1 := by
    have : d ≤ s + 1 := by omega
    exact_mod_cast this
  have hP_le_da₁ : (P.card : ℝ) ≤ (d : ℝ) * (A₁.card : ℝ) := by
    have h1 : P.card ≤ ∑ A ∈ lineNbhd L v, A.card := Finset.card_biUnion_le
    have h2 : ∑ A ∈ lineNbhd L v, A.card ≤ d * A₁.card := by
      calc ∑ A ∈ lineNbhd L v, A.card ≤ ∑ _ ∈ lineNbhd L v, A₁.card :=
            Finset.sum_le_sum fun A hA ↦ hA₁_max A (mem_lineNbhd.mp hA).1
        _ = d * A₁.card := by rw [Finset.sum_const, smul_eq_mul]; rfl
    exact_mod_cast le_trans h1 h2
  have ha₁_low_s2 : (n : ℝ) ≤ ((s : ℝ) ^ 2 - 1) * (A₁.card : ℝ) := by
    have h1 : (n : ℝ) / ((s : ℝ) - 1) ≤ ((s : ℝ) + 1) * (A₁.card : ℝ) := by
      nlinarith only [hP_ge, hP_le_da₁, hd_le_s1, ha₁_pos]
    have h2 := (div_le_iff₀ hs1).mp h1
    nlinarith only [h2, show ((s : ℝ) + 1) * (A₁.card : ℝ) * ((s : ℝ) - 1) =
      ((s : ℝ) ^ 2 - 1) * (A₁.card : ℝ) by ring]
  let H := A₁.filter fun x ↦ s ^ 2 + 1 ≤ lineDegree L x
  let B := A₁ \ H
  have hH_lt : (H.card : ℝ) < 2 * (n : ℝ) / (s : ℝ) ^ 3 := by
    by_contra hH_ge; push Not at hH_ge
    have hdisj := pairwiseDisjoint_lineNbhd_erase hL.2.1 hA₁
    have hsub : (H.biUnion fun w ↦ (lineNbhd L w).erase A₁) ⊆ L := by
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨w, _, hw⟩
      exact (mem_lineNbhd.mp (Finset.mem_of_mem_erase hw)).1
    have hcard_ge : H.card * s ^ 2 ≤ L.card := by
      calc H.card * s ^ 2 = ∑ _ ∈ H, s ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ H, ((lineNbhd L w).erase A₁).card := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hwA₁ := (Finset.mem_filter.mp hw).1
            have hwdeg := (Finset.mem_filter.mp hw).2
            rw [Finset.card_erase_of_mem (mem_lineNbhd.mpr ⟨hA₁, hwA₁⟩)]
            change s ^ 2 ≤ lineDegree L w - 1
            omega
        _ = (H.biUnion fun w ↦ (lineNbhd L w).erase A₁).card :=
            (Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))).symm
        _ ≤ L.card := Finset.card_le_card hsub
    have hcard_r : (H.card : ℝ) * (s : ℝ) ^ 2 ≤ (L.card : ℝ) := by exact_mod_cast hcard_ge
    have hL_ge_2ns : 2 * (n : ℝ) / (s : ℝ) ≤ (L.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hH_ge (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 2)
      have hdiv : 2 * (n : ℝ) / (s : ℝ) ^ 3 * (s : ℝ) ^ 2 = 2 * (n : ℝ) / (s : ℝ) := by field_simp
      linarith only [hmul, hdiv, hcard_r]
    have hgt : ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < 2 * (n : ℝ) / (s : ℝ) := by
      rw [div_add', div_lt_div_iff₀ hs1 (by positivity)]
      · have h2 := (sqrt_n_large hn_large).2
        have hpow := poly_le_1000_s4 hs (show (s : ℝ) * ((s : ℝ) - 1) ^ 2 ≤ 1000 * (s : ℝ) ^ 4 by
          nlinarith only [hs3, hs4])
        have hpow40 : (s : ℝ) * ((s : ℝ) - 1) ^ 2 ≤ (1000 * (s : ℝ) ^ 4) ^ 40 :=
          le_trans hpow (pow_le_pow_right₀
            (show (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
            (by decide : 4 ≤ 40))
        have hns : (n : ℝ) ≤ (n : ℝ) * ((s : ℝ) - 2) :=
          le_mul_of_one_le_right (le_of_lt hn_pos) (by linarith only [hs3])
        linarith only [h2, hpow40, hns, hs3,
          show 2 * (n : ℝ) * ((s : ℝ) - 1) -
            ((n : ℝ) - 1 + ((s : ℝ) - 1) * ((s : ℝ) - 1)) * (s : ℝ) =
            (n : ℝ) * ((s : ℝ) - 2) - (s : ℝ) * ((s : ℝ) - 1) ^ 2 + (s : ℝ) by ring]
      · exact ne_of_gt hs1
    linarith only [hL_ge_2ns, hgt, hL_le]
  have hHB : (H.card : ℝ) + (B.card : ℝ) = (A₁.card : ℝ) := by
    have h : B.card + H.card = A₁.card :=
      Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun x ↦ s ^ 2 + 1 ≤ lineDegree L x) A₁)
    have h' : H.card + B.card = A₁.card := by omega
    exact_mod_cast h'
  have hB_ge : (n : ℝ) / (4 * (s : ℝ) ^ 2) ≤ (B.card : ℝ) := by
    have h1 : (n : ℝ) / ((s : ℝ) ^ 2 - 1) ≤ (A₁.card : ℝ) :=
      (div_le_iff₀ (by nlinarith only [hs3])).mpr
        (by linarith only [ha₁_low_s2,
          show ((s : ℝ) ^ 2 - 1) * (A₁.card : ℝ) = (A₁.card : ℝ) * ((s : ℝ) ^ 2 - 1) by ring])
    have h2 : (n : ℝ) / (4 * (s : ℝ) ^ 2) + 2 * (n : ℝ) / (s : ℝ) ^ 3 ≤
        (n : ℝ) / ((s : ℝ) ^ 2 - 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by nlinarith only [hs3])]
      have hs5 : 3 * (s : ℝ) ^ 4 ≤ (s : ℝ) ^ 5 := by
        have hs4_nn : (0 : ℝ) ≤ (s : ℝ) ^ 4 := by positivity
        nlinarith only [hs3, hs4_nn, show (s : ℝ) ^ 5 = (s : ℝ) * (s : ℝ) ^ 4 by ring]
      have hpoly_s : ((s : ℝ) ^ 3 + 8 * (s : ℝ) ^ 2) * ((s : ℝ) ^ 2 - 1) ≤
          4 * (s : ℝ) ^ 2 * (s : ℝ) ^ 3 := by
        have hs2_nn : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
        have hs3_nn : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
        nlinarith only [hs5, hs2_nn, hs3_nn,
          show ((s : ℝ) ^ 3 + 8 * (s : ℝ) ^ 2) * ((s : ℝ) ^ 2 - 1) =
            (s : ℝ) ^ 5 + 8 * (s : ℝ) ^ 4 - (s : ℝ) ^ 3 - 8 * (s : ℝ) ^ 2 by ring,
          show 4 * (s : ℝ) ^ 2 * (s : ℝ) ^ 3 = 4 * (s : ℝ) ^ 5 by ring]
      have hmul_n := mul_le_mul_of_nonneg_left hpoly_s (le_of_lt hn_pos)
      linarith only [hmul_n,
        show ((n : ℝ) * (s : ℝ) ^ 3 + 4 * (s : ℝ) ^ 2 * (2 * (n : ℝ))) * ((s : ℝ) ^ 2 - 1) =
          (n : ℝ) * (((s : ℝ) ^ 3 + 8 * (s : ℝ) ^ 2) * ((s : ℝ) ^ 2 - 1)) by ring,
        show (n : ℝ) * (4 * (s : ℝ) ^ 2 * (s : ℝ) ^ 3) =
          (n : ℝ) * (4 * (s : ℝ) ^ 2 * (s : ℝ) ^ 3) by ring]
    linarith only [hHB, hH_lt, h1, h2]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB_ge
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB_pos)
  let T : V → ℕ := fun x ↦ ∑ A ∈ (lineNbhd L x).erase A₁, (A.card - 1).choose 2
  have hsumT_le : ∑ x ∈ B, T x ≤ n ^ 2 := by
    let L_B := B.biUnion fun x ↦ (lineNbhd L x).erase A₁
    have hdisj_B := (pairwiseDisjoint_lineNbhd_erase hL.2.1 hA₁).subset
      (Finset.sdiff_subset : B ⊆ A₁)
    have hsum_eq : ∑ x ∈ B, T x = ∑ A ∈ L_B, (A.card - 1).choose 2 :=
      (Finset.sum_biUnion hdisj_B).symm
    have hL_B_sub : L_B ⊆ L := by
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨x, _, hx⟩
      exact (mem_lineNbhd.mp (Finset.mem_of_mem_erase hx)).1
    have hpart := card_choose_two_eq_sum_choose_two_add_edges hL.1 hL.2.1
    rw [hn] at hpart
    calc ∑ x ∈ B, T x = ∑ A ∈ L_B, (A.card - 1).choose 2 := hsum_eq
      _ ≤ ∑ A ∈ L_B, A.card.choose 2 :=
          Finset.sum_le_sum fun A _ ↦ Nat.choose_le_choose 2 (Nat.sub_le _ _)
      _ ≤ ∑ A ∈ L, A.card.choose 2 := Finset.sum_le_sum_of_subset hL_B_sub
      _ ≤ n.choose 2 := by omega
      _ ≤ n ^ 2 := by
          have : 2 * n.choose 2 = n * (n - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
          nlinarith [Nat.sub_le n 1]
  obtain ⟨x_ℓ, hx_ℓ_B, hx_ℓ_min⟩ := Finset.exists_min_image B T hB_ne
  have hTℓ_le : (T x_ℓ : ℝ) ≤ 4 * (s : ℝ) ^ 2 * (n : ℝ) := by
    have hmul_nat : B.card * T x_ℓ ≤ n ^ 2 := by
      calc B.card * T x_ℓ = ∑ _ ∈ B, T x_ℓ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ B, T x := Finset.sum_le_sum hx_ℓ_min
        _ ≤ n ^ 2 := hsumT_le
    have hmul_r : (B.card : ℝ) * (T x_ℓ : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hmul_nat
    have h1 : (n : ℝ) / (4 * (s : ℝ) ^ 2) * (T x_ℓ : ℝ) ≤ (n : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg _)) hmul_r
    have h2 : (n : ℝ) * (T x_ℓ : ℝ) ≤ (n : ℝ) * (4 * (s : ℝ) ^ 2 * (n : ℝ)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      linarith only [h1, show 4 * (s : ℝ) ^ 2 * (n : ℝ) ^ 2 =
        (n : ℝ) * (4 * (s : ℝ) ^ 2 * (n : ℝ)) by ring]
    exact le_of_mul_le_mul_left h2 hn_pos
  let N' := (lineNbhd L x_ℓ).erase A₁
  let S_sum : ℝ := ∑ A ∈ N', ((A.card - 1 : ℕ) : ℝ)
  have hN'_card : (N'.card : ℝ) ≤ (s : ℝ) ^ 2 := by
    have hx_notH := (Finset.mem_sdiff.mp hx_ℓ_B).2
    simp only [H, Finset.mem_filter, not_and, not_le] at hx_notH
    have hdeg_le : lineDegree L x_ℓ ≤ s ^ 2 := by
      have := hx_notH (Finset.mem_sdiff.mp hx_ℓ_B).1; omega
    exact_mod_cast le_trans Finset.card_erase_le hdeg_le
  have hS_le : S_sum ≤ 8 * (s : ℝ) ^ 2 * Real.sqrt n := by
    have h2T : 2 * (T x_ℓ : ℝ) = (∑ A ∈ N', ((A.card - 1 : ℕ) : ℝ) ^ 2) - S_sum := by
      have hcast : (2 * (T x_ℓ : ℝ)) = ∑ A ∈ N', (2 * (((A.card - 1).choose 2 : ℕ) : ℝ)) := by
        dsimp [T]; push_cast; rw [Finset.mul_sum]
      rw [hcast, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ two_mul_choose_two_real (A.card - 1)
    have hcs : S_sum ^ 2 ≤ (N'.card : ℝ) * ∑ A ∈ N', ((A.card - 1 : ℕ) : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq N' fun A ↦ ((A.card - 1 : ℕ) : ℝ)
    have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_sq_nn : 0 ≤ ∑ A ∈ N', ((A.card - 1 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hquad : S_sum ^ 2 ≤ 8 * (s : ℝ) ^ 4 * (n : ℝ) + (s : ℝ) ^ 2 * S_sum := by
      have h1 : (N'.card : ℝ) * ∑ A ∈ N', ((A.card - 1 : ℕ) : ℝ) ^ 2 ≤
          (s : ℝ) ^ 2 * (8 * (s : ℝ) ^ 2 * (n : ℝ) + S_sum) := by
        nlinarith only [hN'_card, h2T, hTℓ_le, hS_nn, hsum_sq_nn, hs3]
      linarith [show (s : ℝ) ^ 2 * (8 * (s : ℝ) ^ 2 * (n : ℝ) + S_sum) =
        8 * (s : ℝ) ^ 4 * (n : ℝ) + (s : ℝ) ^ 2 * S_sum by ring]
    by_contra hgt; push Not at hgt
    have hsq_gt : 64 * (s : ℝ) ^ 4 * (n : ℝ) < S_sum ^ 2 := by
      calc 64 * (s : ℝ) ^ 4 * (n : ℝ)
          = (8 * (s : ℝ) ^ 2 * Real.sqrt n) * (8 * (s : ℝ) ^ 2 * Real.sqrt n) := by
              calc 64 * (s : ℝ) ^ 4 * (n : ℝ)
                  = 64 * (s : ℝ) ^ 4 * (Real.sqrt n * Real.sqrt n) := by congr 1
                _ = (8 * (s : ℝ) ^ 2 * Real.sqrt n) * (8 * (s : ℝ) ^ 2 * Real.sqrt n) := by ring
        _ < S_sum * S_sum := mul_self_lt_mul_self (by positivity) hgt
        _ = S_sum ^ 2 := by ring
    have hS_ge_8s2 : 8 * (s : ℝ) ^ 2 ≤ S_sum := by
      have : 8 * (s : ℝ) ^ 2 ≤ 8 * (s : ℝ) ^ 2 * Real.sqrt n := by
        nlinarith only [hsq1, show (0 : ℝ) ≤ 8 * (s : ℝ) ^ 2 by positivity]
      linarith only [this, hgt]
    have hlin_le : 8 * ((s : ℝ) ^ 2 * S_sum) ≤ S_sum ^ 2 := by
      nlinarith only [hS_ge_8s2, hS_nn]
    linarith only [hquad, hsq_gt, hlin_le, sq_nonneg S_sum]
  let P₁ : Finset V := (lineNbhd L x_ℓ).biUnion id
  let Q₁ : Finset V := X \ P₁
  have hx_ℓ_A₁ : x_ℓ ∈ A₁ := (Finset.mem_sdiff.mp hx_ℓ_B).1
  have hP₁_card : P₁.card ≤ A₁.card + ∑ A ∈ N', (A.card - 1) := by
    have hdecomp : P₁ ⊆ A₁ ∪ N'.biUnion fun A ↦ A.erase x_ℓ := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      by_cases hAA₁ : A = A₁
      · exact Finset.mem_union.mpr (Or.inl (hAA₁ ▸ hzA))
      · by_cases hzx : z = x_ℓ
        · exact Finset.mem_union.mpr (Or.inl (hzx ▸ hx_ℓ_A₁))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨A, Finset.mem_erase.mpr ⟨hAA₁, hA⟩, Finset.mem_erase.mpr ⟨hzx, hzA⟩⟩))
    calc P₁.card ≤ (A₁ ∪ N'.biUnion fun A ↦ A.erase x_ℓ).card := Finset.card_le_card hdecomp
      _ ≤ A₁.card + (N'.biUnion fun A ↦ A.erase x_ℓ).card := Finset.card_union_le _ _
      _ ≤ A₁.card + ∑ A ∈ N', (A.erase x_ℓ).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = A₁.card + ∑ A ∈ N', (A.card - 1) := by
          congr 1; refine Finset.sum_congr rfl fun A hA ↦ ?_
          exact Finset.card_erase_of_mem (mem_lineNbhd.mp (Finset.mem_of_mem_erase hA)).2
  have hP₁_r : (P₁.card : ℝ) ≤ (A₁.card : ℝ) + S_sum := by
    have h : (P₁.card : ℝ) ≤ (A₁.card : ℝ) + ∑ A ∈ N', ((A.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hP₁_card
    exact h
  have hPQ₁ : Q₁.card + P₁.card = n := by
    rw [← hn]
    exact Finset.card_sdiff_add_card_eq_card fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
      exact hL.1 A (mem_lineNbhd.mp hA).1 hxA
  have h8s2 : 8 * (s : ℝ) ^ 2 * Real.sqrt n ≤ δ₂Param s * (n : ℝ) := by
    have hcoeff := poly_le_1000_s4 hs (show 8 * (s : ℝ) ^ 2 ≤ 1000 * (s : ℝ) ^ 4 by
      have hs4_ge : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs3]
        nlinarith only [this, show (s : ℝ) ^ 4 = (s : ℝ) ^ 2 * (s : ℝ) ^ 2 by ring]
      linarith [show (0 : ℝ) < (s : ℝ) ^ 2 by positivity])
    nlinarith only [hcoeff, hmul_inv, hn_eq, hsq1, hsq_pos]
  have hQ₁_gt : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) < (Q₁.card : ℝ) := by
    have hPQ₁_r : (Q₁.card : ℝ) + (P₁.card : ℝ) = (n : ℝ) := by exact_mod_cast hPQ₁
    have hn_split : (n : ℝ) = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) +
        1 / ((s : ℝ) - 1) * (n : ℝ) := by field_simp; ring
    nlinarith only [hPQ₁_r, hP₁_r, ha₁_le, hS_le, h8s2, hδ2_lt_ε, hn_split, hn_pos]
  exact hQ_contra x_ℓ (hL.1 A₁ hA₁ hx_ℓ_A₁)
    (Finset.card_pos.mpr ⟨A₁, mem_lineNbhd.mpr ⟨hA₁, hx_ℓ_A₁⟩⟩) hQ₁_gt

/-- **Unified Small/Intermediate Maximum Line Bound** (`scover.tex`, lines 270–474):
if `s \ge 3`, `n \ge n_0\text{Small}(s, n_0)`, `IndHyp (s - 1) n_0` holds, and every line in an
`s`-cover `\mathcal{L}` on `n` points has size at most `(1/(s - 1) - 1/(10 s^2)) n`, then
`|\mathcal{L}| > (n - 1)/(s - 1) + s - 1`. -/
theorem small_max_line_strict_lower_bound {s n₀ n : ℕ} (hs : 3 ≤ s)
    (hind : IndHyp.{u} (s - 1) n₀) (hn_large : n₀Small s n₀ ≤ n)
    {X : Finset V} {L : Finset (Finset V)} (hn : X.card = n) (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ)) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  have hs1 := hs1_pos hs
  have hs3 := hs_real hs
  have hs4 := (s_sq_le_s4 hs).2
  have hn_pos := n_pos_of_large hs hn_large
  have hmax_std : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
    intro A hA
    have h2 := (sqrt_n_large hn_large).2
    have hpow := poly_le_1000_s4 hs (show 10 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) ≤ 1000 * (s : ℝ) ^ 4 by
      nlinarith only [hs3, hs4])
    have hpow40 : 10 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) ≤ (1000 * (s : ℝ) ^ 4) ^ 40 :=
      le_trans hpow (pow_le_pow_right₀
        (show (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
        (by decide : 4 ≤ 40))
    have h1_le_s1sq : (1 : ℝ) ≤ ((s : ℝ) - 1) ^ 2 := by nlinarith only [hs3]
    have hns1sq : (n : ℝ) ≤ ((s : ℝ) - 1) ^ 2 * (n : ℝ) :=
      le_mul_of_one_le_left (le_of_lt hn_pos) h1_le_s1sq
    have hdiff : (1 / ((s : ℝ) - 1) - 1 / (10 * (s : ℝ) ^ 2)) * (n : ℝ) ≤
        ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
      rw [div_sub_div _ _ (ne_of_gt hs1) (by positivity), div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) hs1]
      linarith only [h2, hpow40, hns1sq,
        show (1 * (10 * (s : ℝ) ^ 2) - ((s : ℝ) - 1) * 1) * (n : ℝ) * ((s : ℝ) - 1) =
          10 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) * (n : ℝ) - ((s : ℝ) - 1) ^ 2 * (n : ℝ) by ring,
        show ((n : ℝ) - 1) * (((s : ℝ) - 1) * (10 * (s : ℝ) ^ 2)) =
          10 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) * (n : ℝ) -
            10 * (s : ℝ) ^ 2 * ((s : ℝ) - 1) by ring]
    exact le_trans (hmax A hA) hdiff
  obtain ⟨A₁, hA₁, hA₁_max, _⟩ := exists_max_line hs hn_large hn hL
  by_cases hc1 : (A₁.card : ℝ) < (1 - δParam s) * Real.sqrt n
  · exact case1_lower_bound hs hn_large hn hL hA₁_max hc1
  · push Not at hc1
    by_cases hc22 : (A₁.card : ℝ) < (1 + δ₁Param s) * Real.sqrt n
    · by_contra hL_le
      push Not at hL_le
      exact case2_2_contradiction hs hind hn_large hn hL hmax_std hA₁ hA₁_max hc1 hc22 hL_le
    · push Not at hc22
      by_cases hc21 : (A₁.card : ℝ) ≤ 10 * Real.sqrt ((s : ℝ) * (n : ℝ))
      · exact case2_1_lower_bound hs hind hn_large hn hL hmax_std hA₁ hA₁_max hc22 hc21
      · push Not at hc21
        exact case3_lower_bound hs hind hn_large hn hL hmax_std hA₁ hA₁_max (le_of_lt hc21)
          (hmax A₁ hA₁)

end Case3

end Papers.arxiv_2411_14634
