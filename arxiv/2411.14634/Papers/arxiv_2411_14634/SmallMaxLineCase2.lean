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

public import Papers.arxiv_2411_14634.SmallMaxLineAux

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Claim 1 and Case 2.2 of Theorem 1

This module formalizes Claim 1 (`\label{claimcover}`, `scover.tex`, lines 355–404) and Case 2.2
(`scover.tex`, lines 405–433) of Chakravarty and Mubayi, ruling out the critical near-`\sqrt{n}`
regime `(1 - \delta)\sqrt{n} \le a_1 < (1 + \delta_1)\sqrt{n}`.

## Main declarations
* `Papers.arxiv_2411_14634.claim_cover`: Claim 1 on line intersections
  with `P`.
* `Papers.arxiv_2411_14634.case2_2_contradiction`: Case 2.2
  (`(1 - \delta)\sqrt{n} \le a_1 < (1 + \delta_1)\sqrt{n}`).

## Source correspondence
* Claim 1 (`\label{claimcover}`, `scover.tex`, lines 355–404):
  `claim_cover`.
* Case 2.2 (`scover.tex`, lines 405–433): `case2_2_contradiction`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

section Case2_2

variable {V : Type u} [DecidableEq V]

private lemma claim_cover_coeff_bound {s : ℕ} (hs : 3 ≤ s) :
    (1 - δ₃Param s) * (1 + δ₂Param s) ^ 2 / (1 - δParam s) ^ 2 +
      δ₃Param s * (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 + δ₂Param s ≤ 1 - (ηParam s) ^ 3 := by
  have hs1 := hs1_pos hs
  have hs3 := hs_real hs
  have hη0 := η_pos hs
  have hη1 := η_lt_small hs
  obtain ⟨hδ2_pos, hδ2_le, _, _, hδ_pos, _, hδ4_pos, _, hδ3_pos, _, hδhalf, _, hδ4s⟩ :=
    δ_hierarchy hs
  have hδ2_le1 : δ₂Param s ≤ 1 := by
    rw [δ₂Param_def]; exact pow_le_one₀ (le_of_lt hη0) (by linarith)
  have hden_pos : 0 < (1 - δParam s) ^ 2 := sq_pos_of_pos (by linarith only [hδhalf])
  rw [div_add' _ _ _ (ne_of_gt hden_pos), div_add' _ _ _ (ne_of_gt hden_pos),
    div_le_iff₀ hden_pos]
  have hδ3_le1 : δ₃Param s ≤ 1 := by rw [δ₃Param_def]; linarith
  have hδ4s_nn : 0 ≤ δ₄Param s * ((s : ℝ) - 1) := by positivity
  have hδ4s_le1 : δ₄Param s * ((s : ℝ) - 1) ≤ 1 := by linarith only [hδ4s, hδ4_pos]
  have hsq1 : (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 ≤ 1 - 2 * δ₄Param s := by
    have h1 : (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 ≤ 1 - δ₄Param s * ((s : ℝ) - 1) := by
      nlinarith only [hδ4s_nn, hδ4s_le1]
    nlinarith only [h1, hδ4_pos, hs3]
  have hsq2 : (1 + δ₂Param s) ^ 2 ≤ 1 + 3 * δ₂Param s := by nlinarith only [hδ2_pos, hδ2_le1]
  have hη_bound : 2 * δParam s + 4 * δ₂Param s ≤ (ηParam s) ^ 3 := by
    have h1 : δParam s ≤ (ηParam s) ^ 3 / 80000 := by
      rw [δParam_def]; nlinarith only [hη0, hη1, pow_pos hη0 3]
    have h2 : δ₂Param s ≤ (ηParam s) ^ 3 / 80000 := by
      have : (ηParam s) ^ 13 ≤ 1 / 80000 := by
        have : (ηParam s) ^ 13 ≤ (1 / 80000 : ℝ) ^ 13 := by gcongr
        linarith
      have h34 : δ₃Param s * δ₄Param s = (ηParam s) ^ 3 := by
        rw [δ₃Param_def, δ₄Param_def]; ring
      have hmul34 : (ηParam s) ^ 13 * (δ₃Param s * δ₄Param s) ≤
          (ηParam s) ^ 13 * (ηParam s) ^ 3 := by rw [h34]
      nlinarith only [hδ2_le, hmul34, this, pow_pos hη0 3]
    linarith only [h1, h2, pow_pos hη0 3,
      show 80000 * ((ηParam s) ^ 3 / 80000) = (ηParam s) ^ 3 by ring]
  have hprod34 : δ₃Param s * δ₄Param s = (ηParam s) ^ 3 := by
    rw [δ₃Param_def, δ₄Param_def]; ring
  have hη3_le1 : (ηParam s) ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hη0) (by linarith)
  have h1d_exp : (1 - δParam s) ^ 2 = 1 - 2 * δParam s + (δParam s) ^ 2 := by ring
  have h1d_le1 : (1 - δParam s) ^ 2 ≤ 1 := by
    nlinarith only [h1d_exp, hδ_pos, hδhalf]
  have htermA : (1 - δ₃Param s) * (1 + δ₂Param s) ^ 2 ≤ 1 - δ₃Param s + 3 * δ₂Param s := by
    nlinarith only [hsq2, hδ3_pos, hδ3_le1, hδ2_pos]
  have htermB : δ₃Param s * (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 * (1 - δParam s) ^ 2 ≤
      δ₃Param s - 2 * (ηParam s) ^ 3 := by
    have hstepB1 : δ₃Param s * (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 ≤
        δ₃Param s * (1 - 2 * δ₄Param s) :=
      mul_le_mul_of_nonneg_left hsq1 (le_of_lt hδ3_pos)
    have hstepB2 : δ₃Param s * (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 * (1 - δParam s) ^ 2 ≤
        δ₃Param s * (1 - 2 * δ₄Param s) :=
      le_trans (mul_le_of_le_one_right (by positivity) h1d_le1) hstepB1
    linarith only [hstepB2, hprod34,
      show δ₃Param s * (1 - 2 * δ₄Param s) = δ₃Param s - 2 * (δ₃Param s * δ₄Param s) by ring]
  have htermC : δ₂Param s * (1 - δParam s) ^ 2 ≤ δ₂Param s :=
    mul_le_of_le_one_right (le_of_lt hδ2_pos) h1d_le1
  have hrhs_ge :
      1 - (ηParam s) ^ 3 - 2 * δParam s ≤ (1 - (ηParam s) ^ 3) * (1 - δParam s) ^ 2 := by
    have h1d_ge : 1 - 2 * δParam s ≤ (1 - δParam s) ^ 2 := by
      nlinarith only [h1d_exp, sq_nonneg (δParam s)]
    have h1_η3_nn : (0 : ℝ) ≤ 1 - (ηParam s) ^ 3 := by linarith only [hη3_le1]
    have hmul := mul_le_mul_of_nonneg_left h1d_ge h1_η3_nn
    have hpos_prod : 0 ≤ (ηParam s) ^ 3 * δParam s :=
      mul_nonneg (le_of_lt (pow_pos hη0 3)) (le_of_lt hδ_pos)
    linarith only [hmul, hpos_prod,
      show (1 - (ηParam s) ^ 3) * (1 - 2 * δParam s) =
        1 - (ηParam s) ^ 3 - 2 * δParam s + 2 * ((ηParam s) ^ 3 * δParam s) by ring]
  linarith only [htermA, htermB, htermC, hrhs_ge, hη_bound]

private lemma claim_cover_final_contra {s n₀ n p : ℕ} (hs : 3 ≤ s)
    (hn_large : n₀Small s n₀ ≤ n)
    (hP_ge : (n : ℝ) / ((s : ℝ) - 1) ≤ (p : ℝ))
    (hP_up : (p : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (p : ℝ) / 2 ≤
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) * (1 - (ηParam s) ^ 3)) : False := by
  have hs1 := hs1_pos hs
  have hs3 := hs_real hs
  have hs4 := (s_sq_le_s4 hs).2
  have hn_pos := n_pos_of_large hs hn_large
  have hP_sq : (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) - (n : ℝ) / (2 * ((s : ℝ) - 1)) ≤
      (p : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (p : ℝ) / 2 := by
    let m : ℝ := (n : ℝ) / ((s : ℝ) - 1)
    have hm_le : m ≤ (p : ℝ) := hP_ge
    have hm_ge_s1 : (s : ℝ) - 1 ≤ m := by
      dsimp [m]; rw [le_div_iff₀ hs1]
      have h2 := (sqrt_n_large hn_large).2
      have h1 : ((s : ℝ) - 1) ^ 2 ≤ (1000 * (s : ℝ) ^ 4) ^ 40 :=
        le_trans (by nlinarith only [hs3, hs4])
          (le_self_pow₀ (show (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
            (by decide : 40 ≠ 0))
      nlinarith only [h1, h2]
    have hm_val : (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) - (n : ℝ) / (2 * ((s : ℝ) - 1)) =
        m ^ 2 / (2 * ((s : ℝ) - 1)) - m / 2 := by
      dsimp [m]; field_simp
    have hdiff_eq :
        ((p : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (p : ℝ) / 2) -
          (m ^ 2 / (2 * ((s : ℝ) - 1)) - m / 2) =
        ((p : ℝ) - m) * ((p : ℝ) + m - ((s : ℝ) - 1)) / (2 * ((s : ℝ) - 1)) := by
      field_simp; ring
    have hdiff_nn : 0 ≤ ((p : ℝ) - m) * ((p : ℝ) + m - ((s : ℝ) - 1)) /
        (2 * ((s : ℝ) - 1)) := by
      have h1 : 0 ≤ (p : ℝ) - m := by linarith only [hm_le]
      have h2 : 0 ≤ (p : ℝ) + m - ((s : ℝ) - 1) := by linarith only [hm_le, hm_ge_s1]
      positivity
    linarith only [hm_val, hdiff_eq, hdiff_nn]
  have hfinal := le_trans hP_sq hP_up
  have hcontra : (n : ℝ) / (2 * ((s : ℝ) - 1)) <
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) * (ηParam s) ^ 3 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2 := (sqrt_n_large hn_large).2
    have hbig : ((s : ℝ) - 1) ^ 2 * (1000 * (s : ℝ) ^ 4) ^ 3 < (1000 * (s : ℝ) ^ 4) ^ 40 := by
      have h1 : ((s : ℝ) - 1) ^ 2 < 1000 * (s : ℝ) ^ 4 := by nlinarith only [hs3, hs4]
      calc ((s : ℝ) - 1) ^ 2 * (1000 * (s : ℝ) ^ 4) ^ 3
          < (1000 * (s : ℝ) ^ 4) * (1000 * (s : ℝ) ^ 4) ^ 3 := by gcongr
        _ = (1000 * (s : ℝ) ^ 4) ^ 4 := by ring
        _ ≤ (1000 * (s : ℝ) ^ 4) ^ 40 :=
            pow_le_pow_right₀ (show (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
              (by decide : 4 ≤ 40)
    have hη3_eq : (ηParam s) ^ 3 = 1 / (1000 * (s : ℝ) ^ 4) ^ 3 := by rw [ηParam_def]; ring
    rw [hη3_eq]
    have hmul_div : (n : ℝ) ^ 2 * (1 / (1000 * (s : ℝ) ^ 4) ^ 3) * (2 * ((s : ℝ) - 1)) =
        (2 * ((s : ℝ) - 1) * (n : ℝ) ^ 2) / (1000 * (s : ℝ) ^ 4) ^ 3 := by ring
    rw [hmul_div]
    have hden3_pos : 0 < (1000 * (s : ℝ) ^ 4) ^ 3 := by positivity
    refine (lt_div_iff₀ hden3_pos).2 ?_
    have hmul_n : ((s : ℝ) - 1) ^ 2 * (1000 * (s : ℝ) ^ 4) ^ 3 * (n : ℝ) < (n : ℝ) * (n : ℝ) :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le hbig h2) hn_pos
    have hmul_2s :
        2 * ((s : ℝ) - 1) * (((s : ℝ) - 1) ^ 2 * (1000 * (s : ℝ) ^ 4) ^ 3 * (n : ℝ)) <
        2 * ((s : ℝ) - 1) * ((n : ℝ) * (n : ℝ)) :=
      mul_lt_mul_of_pos_left hmul_n (by positivity)
    linarith only [hmul_2s,
      show (n : ℝ) * (2 * ((s : ℝ) - 1) ^ 3) * (1000 * (s : ℝ) ^ 4) ^ 3 =
        2 * ((s : ℝ) - 1) * (((s : ℝ) - 1) ^ 2 * (1000 * (s : ℝ) ^ 4) ^ 3 * (n : ℝ)) by ring,
      show 2 * ((s : ℝ) - 1) * (n : ℝ) ^ 2 = 2 * ((s : ℝ) - 1) * ((n : ℝ) * (n : ℝ)) by ring]
  have hrhs_eq : (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) * (1 - (ηParam s) ^ 3) =
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) -
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) * (ηParam s) ^ 3 := by ring
  linarith only [hfinal, hcontra, hrhs_eq]

/-- **Claim 1** (`\label{claimcover}`, `scover.tex`, lines 355–404): when
`(1 - \delta)\sqrt{n} \le a_1 < (1 + \delta_1)\sqrt{n}` and
`|\mathcal{L} \setminus N(v)| \le n / (s - 1)`, at least `(1 - \delta_3) n / (s - 1)` sets
`A \in \mathcal{L} \setminus N(v)` satisfy `|A \cap P| \ge (1/(s - 1) - \delta_4)\sqrt{n}`. -/
theorem claim_cover {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    (hn_large : n₀Small s n₀ ≤ n) {X : Finset V} {L : Finset (Finset V)}
    (hn : X.card = n) (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_ge : (1 - δParam s) * Real.sqrt n ≤ (A₁.card : ℝ))
    (ha₁_lt : (A₁.card : ℝ) < (1 + δ₁Param s) * Real.sqrt n)
    {v : V} (hvA₁ : v ∈ A₁) (hd_min : ∀ w ∈ A₁, lineDegree L v ≤ lineDegree L w)
    (hrem_le : ((L \ lineNbhd L v).card : ℝ) ≤ (n : ℝ) / ((s : ℝ) - 1))
    (hL_le : (L.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1)) :
    let P : Finset V := (lineNbhd L v).biUnion id
    (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) ≤
      (((L \ lineNbhd L v).filter fun A ↦
        (1 / ((s : ℝ) - 1) - δ₄Param s) * Real.sqrt n ≤ ((A ∩ P).card : ℝ)).card : ℝ) := by
  intro P
  have hs1 := hs1_pos hs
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
  have hη0 := η_pos hs
  have hη1 := η_lt_small hs
  obtain ⟨hδ2_pos, hδ2_le, hδ1_pos, hδ1_le, hδ_pos, hδ_eq, hδ4_pos, _, hδ3_pos, _, hδhalf,
    hδ3s, hδ4s⟩ := δ_hierarchy hs
  have ha₁_le10 : (A₁.card : ℝ) ≤ 10 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by
    have hsn : Real.sqrt ((s : ℝ) * (n : ℝ)) = Real.sqrt s * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have h1 : (1 : ℝ) ≤ Real.sqrt s := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hδ1_lt1 : δ₁Param s < 1 := by
      rw [δ₁Param_def]; exact pow_lt_one₀ (le_of_lt hη0) (by linarith) (by decide)
    rw [hsn]; nlinarith only [ha₁_lt, h1, hδ1_lt1, hsq_pos]
  obtain ⟨_, hd_low, _, hd_up2, hP_ge⟩ :=
    case2_setup hs hind hn_large hn hL hmax hA₁ hA₁_max ha₁_ge ha₁_le10 hvA₁ hd_min hL_le
  let d := lineDegree L v
  let rem := L \ lineNbhd L v
  let thresh : ℝ := (1 / ((s : ℝ) - 1) - δ₄Param s) * Real.sqrt n
  let good := rem.filter fun A ↦ thresh ≤ ((A ∩ P).card : ℝ)
  let bad := rem \ good
  by_contra hgood_lt
  push Not at hgood_lt
  have hrem_split : (good.card : ℝ) + (bad.card : ℝ) = (rem.card : ℝ) := by
    have h : bad.card + good.card = rem.card :=
      Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun A ↦ thresh ≤ ((A ∩ P).card : ℝ)) rem)
    have h' : good.card + bad.card = rem.card := by omega
    exact_mod_cast h'
  have hthresh_pos : 0 < thresh := by
    have h1 : 1 / ((s : ℝ) - 1) ≥ 1 / (s : ℝ) := one_div_le_one_div_of_le hs1 (by linarith)
    have h2 : δ₄Param s < 1 / (s : ℝ) := by rw [lt_div_iff₀ (by linarith)]; linarith
    exact mul_pos (by linarith) hsq_pos
  have ha₁_pos : (0 : ℝ) < (A₁.card : ℝ) := by
    have : (0 : ℝ) < (1 - δParam s) * Real.sqrt n :=
      mul_pos (by linarith only [hδhalf]) hsq_pos
    linarith only [ha₁_ge, this]
  have hinv := inv_sqrt_n_le_δ₂ hs hn_large
  have hmul_inv : (1000 * (s : ℝ) ^ 4) ^ 4 ≤ δ₂Param s * Real.sqrt n :=
    (div_le_iff₀ hsq_pos).mp hinv
  have hd_ge_thresh : thresh ≤ (d : ℝ) := by
    have h1 : (1 / ((s : ℝ) - 1) - δ₄Param s) * Real.sqrt n ≤
        ((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hs1 ha₁_pos)]
      have hδ1_small : δ₁Param s ≤ δ₄Param s / 2 := by
        have : (ηParam s) ^ 6 ≤ 1 / 2 := by
          have : (ηParam s) ^ 6 ≤ (1 / 80000 : ℝ) ^ 6 := by gcongr
          linarith
        nlinarith only [hδ1_le, this, hδ4_pos]
      have hδ2_small : δ₂Param s ≤ δ₄Param s / 4 := by
        have h13 : (ηParam s) ^ 13 ≤ 1 / 4 := by
          have : (ηParam s) ^ 13 ≤ (1 / 80000 : ℝ) ^ 13 := by gcongr
          linarith
        have h34 : δ₃Param s * δ₄Param s ≤ δ₄Param s := by
          have : δ₃Param s ≤ 1 := by rw [δ₃Param_def]; linarith
          nlinarith only [this, hδ3_pos, hδ4_pos]
        have hmul34 : (ηParam s) ^ 13 * (δ₃Param s * δ₄Param s) ≤
            (ηParam s) ^ 13 * δ₄Param s :=
          mul_le_mul_of_nonneg_left h34 (le_of_lt (pow_pos hη0 13))
        nlinarith only [hδ2_le, hmul34, h13, hδ4_pos]
      have hb2 : ((s : ℝ) - 1) * (1 + δ₁Param s) + 1 ≤ δ₄Param s / 2 * Real.sqrt n := by
        have hs1_ge : (1 : ℝ) ≤ (s : ℝ) := by linarith only [hs3]
        have hbase_ge1 : (1 : ℝ) ≤ 1000 * (s : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ hs1_ge
          linarith only [this]
        have hcoeff : 2 * (2 * ((s : ℝ) - 1) * 2 + 2) ≤ (1000 * (s : ℝ) ^ 4) ^ 4 :=
          poly_le_1000_s4 hs (show 2 * (2 * ((s : ℝ) - 1) * 2 + 2) ≤
            1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
        have hδ1_le1 : δ₁Param s ≤ 1 := by
          rw [δ₁Param_def]; exact pow_le_one₀ (le_of_lt hη0) (by linarith)
        have hδ4_ge : δ₄Param s * (1000 * (s : ℝ) ^ 4) ^ 6 = (1000 * (s : ℝ) ^ 4) ^ 4 := by
          have hne : (1000 * (s : ℝ) ^ 4) ^ 6 ≠ 0 := by positivity
          rw [δ₄Param_def, ηParam_def]; field_simp
        have hstep1 : 2 * (((s : ℝ) - 1) * (1 + δ₁Param s) + 1) ≤
            2 * (2 * ((s : ℝ) - 1) * 2 + 2) := by
          nlinarith only [hs1, hδ1_le1]
        have hstep2 : (1000 * (s : ℝ) ^ 4) ^ 4 ≤ δ₄Param s * Real.sqrt n := by
          rw [← hδ4_ge]
          exact mul_le_mul_of_nonneg_left
            (le_trans (pow_le_pow_right₀ hbase_ge1 (by decide : 6 ≤ 20))
              (sqrt_n_large hn_large).1)
            (le_of_lt hδ4_pos)
        linarith only [hstep1, hcoeff, hstep2,
          show δ₄Param s / 2 * Real.sqrt n = δ₄Param s * Real.sqrt n / 2 by ring]
      have hexpand_lhs : ((1 / ((s : ℝ) - 1) - δ₄Param s) * Real.sqrt n + 1) *
          (((s : ℝ) - 1) * (A₁.card : ℝ)) =
          (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * (A₁.card : ℝ) +
          ((s : ℝ) - 1) * (A₁.card : ℝ) := by field_simp
      rw [hexpand_lhs]
      have hpos_fac : 0 < 1 - δ₄Param s * ((s : ℝ) - 1) := by linarith only [hδ4s, hδ4_pos]
      have hterm_a : (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * (A₁.card : ℝ) ≤
          (1 - δ₄Param s * ((s : ℝ) - 1)) * (1 + δ₁Param s) * (n : ℝ) := by
        have hmul_a : (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * (A₁.card : ℝ) ≤
            (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * ((1 + δ₁Param s) * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (le_of_lt ha₁_lt) (by positivity)
        calc (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * (A₁.card : ℝ)
            ≤ (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * ((1 + δ₁Param s) * Real.sqrt n) :=
              hmul_a
          _ = (1 - δ₄Param s * ((s : ℝ) - 1)) * (1 + δ₁Param s) * (Real.sqrt n * Real.sqrt n) := by
              ring
          _ = (1 - δ₄Param s * ((s : ℝ) - 1)) * (1 + δ₁Param s) * (n : ℝ) := by rw [← hn_eq]
      have hcoeff_a : (1 - δ₄Param s * ((s : ℝ) - 1)) * (1 + δ₁Param s) ≤ 1 - δ₄Param s / 2 := by
        have h4s_ge : 2 * δ₄Param s ≤ δ₄Param s * ((s : ℝ) - 1) := by nlinarith only [hδ4_pos, hs3]
        have h4s1_nn : 0 ≤ δ₄Param s * ((s : ℝ) - 1) * δ₁Param s := by positivity
        calc (1 - δ₄Param s * ((s : ℝ) - 1)) * (1 + δ₁Param s)
            = 1 - δ₄Param s * ((s : ℝ) - 1) + δ₁Param s -
                δ₄Param s * ((s : ℝ) - 1) * δ₁Param s := by ring
          _ ≤ 1 - 2 * δ₄Param s + δ₄Param s / 2 - 0 := by linarith only [h4s_ge, hδ1_small, h4s1_nn]
          _ ≤ 1 - δ₄Param s / 2 := by linarith only [hδ4_pos]
      have hsub_eq : (1 - δ₄Param s / 2) * (n : ℝ) =
          (n : ℝ) - (δ₄Param s / 2 * Real.sqrt n) * Real.sqrt n := by
        calc (1 - δ₄Param s / 2) * (n : ℝ)
            = (n : ℝ) - δ₄Param s / 2 * (n : ℝ) := by ring
          _ = (n : ℝ) - δ₄Param s / 2 * (Real.sqrt n * Real.sqrt n) := by congr 2
          _ = (n : ℝ) - (δ₄Param s / 2 * Real.sqrt n) * Real.sqrt n := by ring
      have hterm_a2 : (1 - δ₄Param s * ((s : ℝ) - 1)) * Real.sqrt n * (A₁.card : ℝ) ≤
          (n : ℝ) - (δ₄Param s / 2 * Real.sqrt n) * Real.sqrt n :=
        le_trans hterm_a (le_trans (mul_le_mul_of_nonneg_right hcoeff_a (le_of_lt hn_pos))
          (le_of_eq hsub_eq))
      have hterm_b : ((s : ℝ) - 1) * (A₁.card : ℝ) + 1 ≤
          (δ₄Param s / 2 * Real.sqrt n) * Real.sqrt n := by
        have hb1 : ((s : ℝ) - 1) * (A₁.card : ℝ) ≤
            ((s : ℝ) - 1) * ((1 + δ₁Param s) * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (le_of_lt ha₁_lt) (le_of_lt hs1)
        calc ((s : ℝ) - 1) * (A₁.card : ℝ) + 1
            ≤ (((s : ℝ) - 1) * (1 + δ₁Param s) + 1) * Real.sqrt n := by nlinarith only [hb1, hsq1]
          _ ≤ (δ₄Param s / 2 * Real.sqrt n) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right hb2 (le_of_lt hsq_pos)
      linarith only [hterm_a2, hterm_b]
    exact le_trans h1 hd_low
  -- Sum over `rem = good ∪ bad`.
  have hrem_sum : ∑ A ∈ rem, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
      (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) * ((d : ℝ) ^ 2 / 2) +
      δ₃Param s * (n : ℝ) / ((s : ℝ) - 1) * (thresh ^ 2 / 2) := by
    have hpart : ∑ A ∈ rem, (((A ∩ P).card.choose 2 : ℕ) : ℝ) =
        (∑ A ∈ good, (((A ∩ P).card.choose 2 : ℕ) : ℝ)) +
        (∑ A ∈ bad, (((A ∩ P).card.choose 2 : ℕ) : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hgood_sum : ∑ A ∈ good, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
        (good.card : ℝ) * ((d : ℝ) ^ 2 / 2) := by
      calc ∑ A ∈ good, (((A ∩ P).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ good, ((d : ℝ) ^ 2 / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hA_mem := Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1
            have hAP_le : (A ∩ P).card ≤ d := by
              have hsub : A ∩ P ⊆ (lineNbhd L v).biUnion fun B ↦ A ∩ B := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxA, hxP⟩
                rcases Finset.mem_biUnion.mp hxP with ⟨B, hB, hxB⟩
                exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
              calc (A ∩ P).card ≤ ((lineNbhd L v).biUnion fun B ↦ A ∩ B).card :=
                    Finset.card_le_card hsub
                _ ≤ ∑ B ∈ lineNbhd L v, (A ∩ B).card := Finset.card_biUnion_le
                _ ≤ ∑ _ ∈ lineNbhd L v, 1 := by
                    refine Finset.sum_le_sum fun B hB ↦
                      hL.2.1 A hA_mem.1 B (mem_lineNbhd.mp hB).1 ?_
                    rintro rfl; exact hA_mem.2 hB
                _ = d := by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
            have hle_r : ((A ∩ P).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hAP_le
            have : ((A ∩ P).card : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
            linarith [choose_two_real_le_half_sq (A ∩ P).card]
        _ = (good.card : ℝ) * ((d : ℝ) ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbad_sum : ∑ A ∈ bad, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
        (bad.card : ℝ) * (thresh ^ 2 / 2) := by
      calc ∑ A ∈ bad, (((A ∩ P).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ bad, (thresh ^ 2 / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hnot : ¬ (thresh ≤ ((A ∩ P).card : ℝ)) := fun h ↦
              (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hA).1, h⟩)
            push Not at hnot
            have : ((A ∩ P).card : ℝ) ^ 2 ≤ thresh ^ 2 := by gcongr
            linarith [choose_two_real_le_half_sq (A ∩ P).card]
        _ = (bad.card : ℝ) * (thresh ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff_nn : 0 ≤ (d : ℝ) ^ 2 / 2 - thresh ^ 2 / 2 := by
      nlinarith only [hd_ge_thresh, hthresh_pos]
    have hbad_le : (bad.card : ℝ) ≤ (n : ℝ) / ((s : ℝ) - 1) - (good.card : ℝ) := by
      linarith only [hrem_split, hrem_le]
    have hM : (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) =
        (1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1)) := by ring
    have hB : δ₃Param s * (n : ℝ) / ((s : ℝ) - 1) =
        (n : ℝ) / ((s : ℝ) - 1) - (1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1)) := by ring
    change (good.card : ℝ) < (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) at hgood_lt
    have hprod_le : (good.card : ℝ) * ((d : ℝ) ^ 2 / 2 - thresh ^ 2 / 2) ≤
        ((1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) * ((d : ℝ) ^ 2 / 2 - thresh ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hgood_lt, hM]) hdiff_nn
    have hthresh_sq_nn : 0 ≤ thresh ^ 2 / 2 := by positivity
    rw [hpart, hM, hB]
    nlinarith only [hgood_sum, hbad_sum, hbad_le, hprod_le, hthresh_sq_nn]
  have hδ2_le1 : δ₂Param s ≤ 1 := by
    rw [δ₂Param_def]; exact pow_le_one₀ (le_of_lt hη0) (by linarith)
  have hd_le_prod :
      (d : ℝ) ≤ Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * (1 + δ₂Param s) := by
    have h1 : (δ₂Param s + 1) * ((1 - δParam s) * ((s : ℝ) - 1)) ≤ δ₂Param s * Real.sqrt n := by
      have hcoeff := poly_le_1000_s4 hs
        (show 2 * (s : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
      have hfac1 : (δ₂Param s + 1) * (1 - δParam s) ≤ 2 := by
        nlinarith only [hδ2_le1, hδ_pos, hδhalf]
      have hfac2 : (δ₂Param s + 1) * ((1 - δParam s) * ((s : ℝ) - 1)) ≤ 2 * (s : ℝ) := by
        nlinarith only [hfac1, hs1, hs3]
      linarith only [hfac2, hcoeff, hmul_inv]
    have h2 : δ₂Param s + 1 ≤ Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * δ₂Param s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (by linarith only [hδhalf]) hs1)]
      linarith [show Real.sqrt n * δ₂Param s = δ₂Param s * Real.sqrt n by ring]
    linarith [show Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * (1 + δ₂Param s) =
      Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) +
      Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * δ₂Param s by ring]
  have hterm1 : (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) * ((d : ℝ) ^ 2 / 2) ≤
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) *
        ((1 - δ₃Param s) * (1 + δ₂Param s) ^ 2 / (1 - δParam s) ^ 2) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hd_sq : (d : ℝ) ^ 2 ≤
        (n : ℝ) / ((1 - δParam s) ^ 2 * ((s : ℝ) - 1) ^ 2) * (1 + δ₂Param s) ^ 2 := by
      calc (d : ℝ) ^ 2
          ≤ (Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) * (1 + δ₂Param s)) ^ 2 := by gcongr
        _ = (Real.sqrt n) ^ 2 / (((1 - δParam s) * ((s : ℝ) - 1)) ^ 2) *
              (1 + δ₂Param s) ^ 2 := by rw [mul_pow, div_pow]
        _ = (n : ℝ) / ((1 - δParam s) ^ 2 * ((s : ℝ) - 1) ^ 2) * (1 + δ₂Param s) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hn_pos), mul_pow]
    have hfac_nn : 0 ≤ (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) := by
      have : δ₃Param s ≤ 1 := by rw [δ₃Param_def]; linarith
      positivity
    calc (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) * ((d : ℝ) ^ 2 / 2)
        ≤ (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) *
            ((n : ℝ) / ((1 - δParam s) ^ 2 * ((s : ℝ) - 1) ^ 2) * (1 + δ₂Param s) ^ 2 / 2) := by
              gcongr
      _ = (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) *
            ((1 - δ₃Param s) * (1 + δ₂Param s) ^ 2 / (1 - δParam s) ^ 2) := by
              field_simp
  have hterm2 : δ₃Param s * (n : ℝ) / ((s : ℝ) - 1) * (thresh ^ 2 / 2) =
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) *
        (δ₃Param s * (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2) := by
    have hthresh_sq :
        thresh ^ 2 = (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 / ((s : ℝ) - 1) ^ 2 * (n : ℝ) := by
      dsimp [thresh]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      field_simp
    rw [hthresh_sq]; field_simp
  have hterm3 : ∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) * δ₂Param s := by
    have hnbhd_sum : ∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
        (d : ℝ) * ((A₁.card : ℝ) ^ 2 / 2) := by
      calc ∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ lineNbhd L v, ((A₁.card : ℝ) ^ 2 / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hsub : A ⊆ P := Finset.subset_biUnion_of_mem id hA
            rw [Finset.inter_eq_left.mpr hsub]
            have hle : (A.card : ℝ) ≤ (A₁.card : ℝ) := by
              exact_mod_cast hA₁_max A (mem_lineNbhd.mp hA).1
            have : (A.card : ℝ) ^ 2 ≤ (A₁.card : ℝ) ^ 2 := by gcongr
            linarith [choose_two_real_le_half_sq A.card]
        _ = (d : ℝ) * ((A₁.card : ℝ) ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have hd_2 : (d : ℝ) ≤ 2 * Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) := by
      have h1 : δ₂Param s + 1 ≤ Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) := by
        rw [le_div_iff₀ (mul_pos (by linarith only [hδhalf]) hs1)]
        have hcoeff := poly_le_1000_s4 hs
          (show 2 * (s : ℝ) ≤ 1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
        have hfac1 : (δ₂Param s + 1) * (1 - δParam s) ≤ 2 := by
          nlinarith only [hδ2_le1, hδ_pos, hδhalf]
        have hfac2 : (δ₂Param s + 1) * ((1 - δParam s) * ((s : ℝ) - 1)) ≤ 2 * (s : ℝ) := by
          nlinarith only [hfac1, hs1, hs3]
        have hδ2_n : δ₂Param s * Real.sqrt n ≤ Real.sqrt n := by
          nlinarith only [hδ2_le1, hsq_pos]
        linarith only [hfac2, hcoeff, hmul_inv, hδ2_n]
      linarith only [hd_up2, h1,
        show 2 * Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) =
          Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) +
          Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1)) by ring]
    have ha₁_sq : (A₁.card : ℝ) ^ 2 ≤ (1 + δ₁Param s) ^ 2 * (n : ℝ) := by
      calc (A₁.card : ℝ) ^ 2 ≤ ((1 + δ₁Param s) * Real.sqrt n) ^ 2 := by gcongr
        _ = (1 + δ₁Param s) ^ 2 * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    have hδ1_le1 : δ₁Param s ≤ 1 := by
      rw [δ₁Param_def]; exact pow_le_one₀ (le_of_lt hη0) (by linarith)
    have hnum : 2 * ((s : ℝ) - 1) ^ 2 * (1 + δ₁Param s) ^ 2 ≤
        (1 - δParam s) * δ₂Param s * Real.sqrt n := by
      have hcoeff := poly_le_1000_s4 hs (show 2 * ((s : ℝ) - 1) ^ 2 * 4 * 2 ≤
        1000 * (s : ℝ) ^ 4 by nlinarith only [hs3, hs4])
      have hfac1 : (1 + δ₁Param s) ^ 2 ≤ 4 := by nlinarith only [hδ1_pos, hδ1_le1]
      have hfac2 : 2 * ((s : ℝ) - 1) ^ 2 * (1 + δ₁Param s) ^ 2 ≤
          2 * ((s : ℝ) - 1) ^ 2 * 4 := by nlinarith only [hfac1, hs1]
      have hfac3 : (1 / 2 : ℝ) * (1000 * (s : ℝ) ^ 4) ^ 4 ≤
          (1 - δParam s) * (δ₂Param s * Real.sqrt n) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hδhalf]) (by positivity))
          (mul_le_mul_of_nonneg_left hmul_inv (by linarith only [hδhalf]))
      linarith only [hcoeff, hfac2, hfac3,
        show (1 - δParam s) * (δ₂Param s * Real.sqrt n) =
          (1 - δParam s) * δ₂Param s * Real.sqrt n by ring]
    have hstep : (2 * Real.sqrt n / ((1 - δParam s) * ((s : ℝ) - 1))) *
        ((1 + δ₁Param s) ^ 2 * (n : ℝ) / 2) ≤
        (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) * δ₂Param s := by
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀
        (mul_pos (mul_pos (by linarith only [hδhalf]) hs1) (by norm_num)) (by positivity)]
      have hscale := mul_le_mul_of_nonneg_left hnum
        (by positivity : 0 ≤ 2 * Real.sqrt n * (n : ℝ) * ((s : ℝ) - 1))
      have hrhs_eq :
          2 * Real.sqrt n * (n : ℝ) * ((s : ℝ) - 1) * ((1 - δParam s) * δ₂Param s * Real.sqrt n) =
          (n : ℝ) ^ 2 * δ₂Param s * ((1 - δParam s) * ((s : ℝ) - 1) * 2) := by
        calc 2 * Real.sqrt n * (n : ℝ) * ((s : ℝ) - 1) *
              ((1 - δParam s) * δ₂Param s * Real.sqrt n)
            = (Real.sqrt n * Real.sqrt n) * (n : ℝ) * δ₂Param s *
                ((1 - δParam s) * ((s : ℝ) - 1) * 2) := by ring
          _ = (n : ℝ) ^ 2 * δ₂Param s * ((1 - δParam s) * ((s : ℝ) - 1) * 2) := by
                rw [← hn_eq]; ring
      linarith only [hscale, hrhs_eq,
        show 2 * Real.sqrt n * ((1 + δ₁Param s) ^ 2 * (n : ℝ)) * (2 * ((s : ℝ) - 1) ^ 3) =
          2 * Real.sqrt n * (n : ℝ) * ((s : ℝ) - 1) *
            (2 * ((s : ℝ) - 1) ^ 2 * (1 + δ₁Param s) ^ 2) by ring]
    have hnbhd_sum2 : ∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
        (d : ℝ) * ((1 + δ₁Param s) ^ 2 * (n : ℝ) / 2) :=
      le_trans hnbhd_sum (mul_le_mul_of_nonneg_left (by linarith only [ha₁_sq]) (Nat.cast_nonneg d))
    exact le_trans hnbhd_sum2 (le_trans (mul_le_mul_of_nonneg_right hd_2 (by positivity)) hstep)
  have hsum_all : ∑ A ∈ L, (((A ∩ P).card.choose 2 : ℕ) : ℝ) ≤
      (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1) ^ 3) *
        ((1 - δ₃Param s) * (1 + δ₂Param s) ^ 2 / (1 - δParam s) ^ 2 +
          δ₃Param s * (1 - δ₄Param s * ((s : ℝ) - 1)) ^ 2 + δ₂Param s) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun A ↦ v ∈ A) L)]
    change (∑ A ∈ rem, (((A ∩ P).card.choose 2 : ℕ) : ℝ)) +
      (∑ A ∈ lineNbhd L v, (((A ∩ P).card.choose 2 : ℕ) : ℝ)) ≤ _
    have h1 := le_trans hrem_sum (add_le_add hterm1 (le_of_eq hterm2))
    linarith only [h1, hterm3]
  have hP_low := sum_choose_two_nbhd_ge hs hL v
  exact claim_cover_final_contra hs hn_large hP_ge
    (le_trans hP_low (le_trans hsum_all
      (mul_le_mul_of_nonneg_left (claim_cover_coeff_bound hs) (by positivity))))

/-- **Case 2.2** (`scover.tex`, lines 405–433): the range
`(1 - \delta)\sqrt{n} \le a_1 < (1 + \delta_1)\sqrt{n}` is impossible when
`|\mathcal{L}| \le (n - 1)/(s - 1) + s - 1`. -/
theorem case2_2_contradiction {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    (hn_large : n₀Small s n₀ ≤ n) {X : Finset V} {L : Finset (Finset V)}
    (hn : X.card = n) (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_ge : (1 - δParam s) * Real.sqrt n ≤ (A₁.card : ℝ))
    (ha₁_lt : (A₁.card : ℝ) < (1 + δ₁Param s) * Real.sqrt n)
    (hL_le : (L.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1)) :
    False := by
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
  have hη0 := η_pos hs
  have hη1 := η_lt_small hs
  obtain ⟨_, _, hδ1_pos, _, hδ_pos, _, hδ4_pos, _, hδ3_pos, _, hδhalf, hδ3s, hδ4s⟩ :=
    δ_hierarchy hs
  have ha₁_le10 : (A₁.card : ℝ) ≤ 10 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by
    have hsn : Real.sqrt ((s : ℝ) * (n : ℝ)) = Real.sqrt s * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have h1 : (1 : ℝ) ≤ Real.sqrt s := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hδ1_lt1 : δ₁Param s < 1 := by
      rw [δ₁Param_def]; exact pow_lt_one₀ (le_of_lt hη0) (by linarith) (by decide)
    rw [hsn]; nlinarith only [ha₁_lt, h1, hδ1_lt1, hsq_pos]
  have hA₁_ne : A₁.Nonempty := by
    have : (0 : ℝ) < (A₁.card : ℝ) := by
      have : (0 : ℝ) < (1 - δParam s) * Real.sqrt n :=
        mul_pos (by linarith only [hδhalf]) hsq_pos
      linarith only [ha₁_ge, this]
    exact Finset.card_pos.mp (by exact_mod_cast this)
  obtain ⟨v, hvA₁, hd_min⟩ := Finset.exists_min_image A₁ (fun w ↦ lineDegree L w) hA₁_ne
  obtain ⟨hd_gt, _, hd_up1, _, _⟩ :=
    case2_setup hs hind hn_large hn hL hmax hA₁ hA₁_max ha₁_ge ha₁_le10 hvA₁ hd_min hL_le
  let d := lineDegree L v
  let P : Finset V := (lineNbhd L v).biUnion id
  let Q : Finset V := X \ P
  let rem := L \ lineNbhd L v
  have hrem_le : (rem.card : ℝ) ≤ (n : ℝ) / ((s : ℝ) - 1) := by
    have hsplit : (rem.card : ℝ) + (d : ℝ) = (L.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun A ↦ v ∈ A) L)
    have hd_r : (s : ℝ) + 2 < (d : ℝ) := by exact_mod_cast hd_gt
    have hdiv : ((n : ℝ) - 1) / ((s : ℝ) - 1) = (n : ℝ) / ((s : ℝ) - 1) - 1 / ((s : ℝ) - 1) := by
      ring
    have h1 : 0 ≤ 1 / ((s : ℝ) - 1) := by positivity
    linarith only [hsplit, hd_r, hdiv, h1, hL_le]
  have hclaim := claim_cover hs hind hn_large hn hL hmax hA₁ hA₁_max ha₁_ge ha₁_lt
    hvA₁ hd_min hrem_le hL_le
  dsimp only at hclaim
  let good := rem.filter fun A ↦ (1 / ((s : ℝ) - 1) - δ₄Param s) * Real.sqrt n ≤ ((A ∩ P).card : ℝ)
  let bad := rem \ good
  have hrem_split : (good.card : ℝ) + (bad.card : ℝ) = (rem.card : ℝ) := by
    have h : good.card + bad.card = rem.card :=
      (add_comm good.card bad.card).trans
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ rem))
    exact_mod_cast h
  let c₁ : ℝ := 1 + δ₁Param s + δ₄Param s - 1 / ((s : ℝ) - 1)
  let c₂ : ℝ := 1 + δ₁Param s
  have hc₁_pos : 0 < c₁ := by
    have h1 : 1 / ((s : ℝ) - 1) ≤ 1 / 2 := by rw [div_le_iff₀ hs1]; linarith
    dsimp [c₁]; linarith
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have h1 : δ₄Param s ≤ 1 / ((s : ℝ) - 1) := by rw [le_div_iff₀ hs1]; linarith
    dsimp [c₁, c₂]; linarith
  have hsumQ_le : ∑ A ∈ L, (((A ∩ Q).card.choose 2 : ℕ) : ℝ) ≤
      ((1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1)) * (c₁ ^ 2 * (n : ℝ) / 2) +
      (δ₃Param s * (n : ℝ) / ((s : ℝ) - 1)) * (c₂ ^ 2 * (n : ℝ) / 2) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun A ↦ v ∈ A) L)]
    have hnbhd_zero : ∑ A ∈ lineNbhd L v, (((A ∩ Q).card.choose 2 : ℕ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hAQ : A ∩ Q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxQ⟩
        exact (Finset.mem_sdiff.mp hxQ).2 (Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩)
      simp [hAQ]
    have hrem_eq : ∑ A ∈ rem, (((A ∩ Q).card.choose 2 : ℕ) : ℝ) =
        (∑ A ∈ good, (((A ∩ Q).card.choose 2 : ℕ) : ℝ)) +
        (∑ A ∈ bad, (((A ∩ Q).card.choose 2 : ℕ) : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hgood_sum : ∑ A ∈ good, (((A ∩ Q).card.choose 2 : ℕ) : ℝ) ≤
        (good.card : ℝ) * (c₁ ^ 2 * (n : ℝ) / 2) := by
      calc ∑ A ∈ good, (((A ∩ Q).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ good, (c₁ ^ 2 * (n : ℝ) / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hA_L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).1
            have hP_geA := (Finset.mem_filter.mp hA).2
            have hPQ_A : (A ∩ P).card + (A ∩ Q).card = A.card := by
              have hdisj : Disjoint (A ∩ P) (A ∩ Q) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2
                  (Finset.mem_inter.mp hx1).2
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext x
              simp only [Finset.mem_union, Finset.mem_inter, Q, Finset.mem_sdiff]
              exact ⟨by rintro (⟨h1, _⟩ | ⟨h1, _, _⟩) <;> exact h1,
                fun hxA ↦ by by_cases hxP : x ∈ P <;> simp [hxA, hxP, hL.1 A hA_L hxA]⟩
            have hPQ_r : ((A ∩ P).card : ℝ) + ((A ∩ Q).card : ℝ) = (A.card : ℝ) := by
              exact_mod_cast hPQ_A
            have hA_le : (A.card : ℝ) ≤ (1 + δ₁Param s) * Real.sqrt n :=
              le_trans (by exact_mod_cast hA₁_max A hA_L) (le_of_lt ha₁_lt)
            have hAQ_le : ((A ∩ Q).card : ℝ) ≤ c₁ * Real.sqrt n := by dsimp [c₁]; linarith
            have : ((A ∩ Q).card : ℝ) ^ 2 ≤ (c₁ * Real.sqrt n) ^ 2 := by gcongr
            rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at this
            linarith [choose_two_real_le_half_sq (A ∩ Q).card]
        _ = (good.card : ℝ) * (c₁ ^ 2 * (n : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbad_sum : ∑ A ∈ bad, (((A ∩ Q).card.choose 2 : ℕ) : ℝ) ≤
        (bad.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2) := by
      calc ∑ A ∈ bad, (((A ∩ Q).card.choose 2 : ℕ) : ℝ)
          ≤ ∑ _ ∈ bad, (c₂ ^ 2 * (n : ℝ) / 2) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hA_L := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hA).1).1
            have hAQ_le : ((A ∩ Q).card : ℝ) ≤ c₂ * Real.sqrt n := by
              have h1 : ((A ∩ Q).card : ℝ) ≤ (A.card : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.inter_subset_left
              have h2 : (A.card : ℝ) ≤ (1 + δ₁Param s) * Real.sqrt n :=
                le_trans (by exact_mod_cast hA₁_max A hA_L) (le_of_lt ha₁_lt)
              dsimp [c₂]; linarith
            have : ((A ∩ Q).card : ℝ) ^ 2 ≤ (c₂ * Real.sqrt n) ^ 2 := by gcongr
            rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at this
            linarith [choose_two_real_le_half_sq (A ∩ Q).card]
        _ = (bad.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff_nn : 0 ≤ c₂ ^ 2 * (n : ℝ) / 2 - c₁ ^ 2 * (n : ℝ) / 2 := by
      have hsq_le : c₁ ^ 2 ≤ c₂ ^ 2 := by nlinarith only [hc₁_pos, hc₁_le_c₂]
      nlinarith only [hsq_le, hn_pos]
    have hbad_le : (bad.card : ℝ) ≤ (n : ℝ) / ((s : ℝ) - 1) - (good.card : ℝ) := by
      linarith only [hrem_split, hrem_le]
    have hM : (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) =
        (1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1)) := by ring
    have hB : δ₃Param s * (n : ℝ) / ((s : ℝ) - 1) =
        (n : ℝ) / ((s : ℝ) - 1) - (1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1)) := by ring
    change (∑ A ∈ rem, (((A ∩ Q).card.choose 2 : ℕ) : ℝ)) +
      (∑ A ∈ lineNbhd L v, (((A ∩ Q).card.choose 2 : ℕ) : ℝ)) ≤ _
    change (1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1) ≤ (good.card : ℝ) at hclaim
    rw [hM] at hclaim
    rw [hnbhd_zero, add_zero, hrem_eq, hM, hB]
    have hstep1 : (bad.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2) ≤
        ((n : ℝ) / ((s : ℝ) - 1) - (good.card : ℝ)) * (c₂ ^ 2 * (n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hbad_le (by positivity)
    have hstep2 :
        ((1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) *
          (c₂ ^ 2 * (n : ℝ) / 2 - c₁ ^ 2 * (n : ℝ) / 2) ≤
        (good.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2 - c₁ ^ 2 * (n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hclaim hdiff_nn
    linarith only [hgood_sum, hbad_sum, hstep1, hstep2,
      show ((n : ℝ) / ((s : ℝ) - 1) - (good.card : ℝ)) * (c₂ ^ 2 * (n : ℝ) / 2) =
        (n : ℝ) / ((s : ℝ) - 1) * (c₂ ^ 2 * (n : ℝ) / 2) -
        (good.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2) by ring,
      show (good.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2 - c₁ ^ 2 * (n : ℝ) / 2) =
        (good.card : ℝ) * (c₂ ^ 2 * (n : ℝ) / 2) -
        (good.card : ℝ) * (c₁ ^ 2 * (n : ℝ) / 2) by ring,
      show ((1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) *
        (c₂ ^ 2 * (n : ℝ) / 2 - c₁ ^ 2 * (n : ℝ) / 2) =
        ((1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) * (c₂ ^ 2 * (n : ℝ) / 2) -
        ((1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) * (c₁ ^ 2 * (n : ℝ) / 2) by ring,
      show ((n : ℝ) / ((s : ℝ) - 1) - (1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) *
        (c₂ ^ 2 * (n : ℝ) / 2) =
        (n : ℝ) / ((s : ℝ) - 1) * (c₂ ^ 2 * (n : ℝ) / 2) -
        ((1 - δ₃Param s) * ((n : ℝ) / ((s : ℝ) - 1))) * (c₂ ^ 2 * (n : ℝ) / 2) by ring]
  -- Lower bound on `|Q|`: `|Q| ≥ ((s - 2)/(s - 1)) n - 2 √n`.
  have hQ_ge : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n ≤ (Q.card : ℝ) := by
    have hP_card : P.card ≤ 1 + d * (A₁.card - 1) := by
      have hdecomp : P ⊆ insert v ((lineNbhd L v).biUnion fun A ↦ A.erase v) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
        by_cases hxv : x = v
        · exact Finset.mem_insert.mpr (Or.inl hxv)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨A, hA, Finset.mem_erase.mpr ⟨hxv, hxA⟩⟩))
      calc P.card ≤ (insert v ((lineNbhd L v).biUnion fun A ↦ A.erase v)).card :=
            Finset.card_le_card hdecomp
        _ ≤ ((lineNbhd L v).biUnion fun A ↦ A.erase v).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ A ∈ lineNbhd L v, (A.erase v).card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _ ∈ lineNbhd L v, (A₁.card - 1)) + 1 := by
            refine Nat.add_le_add_right (Finset.sum_le_sum fun A hA ↦ ?_) 1
            rw [Finset.card_erase_of_mem (mem_lineNbhd.mp hA).2]
            exact Nat.sub_le_sub_right (hA₁_max A (mem_lineNbhd.mp hA).1) 1
        _ = 1 + d * (A₁.card - 1) := by rw [Finset.sum_const, smul_eq_mul, add_comm]; rfl
    have ha₁_pos : 1 ≤ A₁.card := by
      have : (0 : ℝ) < (A₁.card : ℝ) := by
        have : (0 : ℝ) < (1 - δParam s) * Real.sqrt n :=
          mul_pos (by linarith only [hδhalf]) hsq_pos
        linarith only [ha₁_ge, this]
      exact_mod_cast this
    have hd_pos_nat : 1 ≤ d := by omega
    have hP_le_da₁ : P.card ≤ d * A₁.card := by
      have hmul : d * (A₁.card - 1) + 1 ≤ d * A₁.card := by
        calc d * (A₁.card - 1) + 1 ≤ d * (A₁.card - 1) + d := by omega
          _ = d * ((A₁.card - 1) + 1) := by ring
          _ = d * A₁.card := by rw [Nat.sub_add_cancel ha₁_pos]
      exact le_trans hP_card (by omega)
    have hPQ : Q.card + P.card = n := by
      rw [← hn]
      exact Finset.card_sdiff_add_card_eq_card fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
        exact hL.1 A (mem_lineNbhd.mp hA).1 hxA
    have ha₁_r_pos : (0 : ℝ) < (A₁.card : ℝ) := by exact_mod_cast ha₁_pos
    have hda₁_le : (d : ℝ) * (A₁.card : ℝ) ≤
        ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 2) + (A₁.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hd_up1 (le_of_lt ha₁_r_pos)
      have hdiv :
          (((n : ℝ) - 1) / (((s : ℝ) - 1) * (A₁.card : ℝ)) + ((s : ℝ) - 2) / (A₁.card : ℝ) + 1) *
          (A₁.card : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 2) + (A₁.card : ℝ) := by
        field_simp
      linarith
    have hP_r : (P.card : ℝ) ≤ (d : ℝ) * (A₁.card : ℝ) := by exact_mod_cast hP_le_da₁
    have hPQ_r : (Q.card : ℝ) + (P.card : ℝ) = (n : ℝ) := by exact_mod_cast hPQ
    have hδ1_lt : δ₁Param s * Real.sqrt n + (s : ℝ) ≤ Real.sqrt n := by
      have hδ1_le : δ₁Param s ≤ 1 / 2 := by
        rw [δ₁Param_def]
        have : (ηParam s) ^ 8 ≤ (1 / 80000 : ℝ) ^ 8 := by gcongr
        linarith
      have hsq := (sqrt_n_large hn_large).1
      have hs_le : 2 * (s : ℝ) ≤ (1000 * (s : ℝ) ^ 4) ^ 20 :=
        le_trans (by nlinarith only [hs3, hs4])
          (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide))
      nlinarith only [hδ1_le, hsq, hs_le, hsq_pos]
    have hn_split :
        (n : ℝ) = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) + (n : ℝ) / ((s : ℝ) - 1) := by
      field_simp; ring
    have hdiv_n :
        ((n : ℝ) - 1) / ((s : ℝ) - 1) = (n : ℝ) / ((s : ℝ) - 1) - 1 / ((s : ℝ) - 1) := by ring
    have h1_s1 : 0 ≤ 1 / ((s : ℝ) - 1) := by positivity
    linarith only [hPQ_r, hP_r, hda₁_le, ha₁_lt, hδ1_lt, hn_split, hdiv_n, h1_s1]
  -- Quadratic coefficient gap `K₂ - K₁ ≥ 1 / (4 (s - 1)^3)`.
  let K₁ : ℝ := (1 - δ₃Param s) / ((s : ℝ) - 1) * (c₁ ^ 2 / 2) +
    δ₃Param s / ((s : ℝ) - 1) * (c₂ ^ 2 / 2)
  let K₂ : ℝ := 1 / (2 * ((s : ℝ) - 2)) * (1 - 1 / ((s : ℝ) - 1)) ^ 2
  have hK_gap : 1 / (4 * ((s : ℝ) - 1) ^ 3) ≤ K₂ - K₁ := by
    have hb_le1 : 1 - 1 / ((s : ℝ) - 1) ≤ 1 := by
      have : 0 ≤ 1 / ((s : ℝ) - 1) := by positivity
      linarith
    have hδ1_le4 : δ₁Param s ≤ 1 / 4 := by
      rw [δ₁Param_def]
      have : (ηParam s) ^ 8 ≤ (1 / 80000 : ℝ) ^ 8 := by gcongr
      linarith
    have hδ4_le4 : δ₄Param s ≤ 1 / 4 := by
      rw [δ₄Param_def]
      have : (ηParam s) ^ 2 ≤ (1 / 80000 : ℝ) ^ 2 := by gcongr
      linarith
    have hc₁_sq : c₁ ^ 2 ≤ (1 - 1 / ((s : ℝ) - 1)) ^ 2 + 3 * (δ₁Param s + δ₄Param s) := by
      have hc₁_eq : c₁ = (1 - 1 / ((s : ℝ) - 1)) + (δ₁Param s + δ₄Param s) := by dsimp [c₁]; ring
      rw [hc₁_eq]
      nlinarith only [hb_le1, hδ1_pos, hδ4_pos, hδ1_le4, hδ4_le4]
    have hc₂_sq : c₂ ^ 2 ≤ 2 := by dsimp [c₂]; nlinarith only [hδ1_pos, hδ1_le4]
    have hδ3_le1 : δ₃Param s ≤ 1 := by rw [δ₃Param_def]; linarith
    have hK₁_le : K₁ ≤ 1 / (2 * ((s : ℝ) - 1)) * (1 - 1 / ((s : ℝ) - 1)) ^ 2 +
        (2 * δ₃Param s) / ((s : ℝ) - 1) := by
      have h1 : (1 - δ₃Param s) / ((s : ℝ) - 1) * (c₁ ^ 2 / 2) ≤
          1 / ((s : ℝ) - 1) *
            (((1 - 1 / ((s : ℝ) - 1)) ^ 2 + 3 * (δ₁Param s + δ₄Param s)) / 2) := by
        have hnn : 0 ≤ ((1 - 1 / ((s : ℝ) - 1)) ^ 2 + 3 * (δ₁Param s + δ₄Param s)) / 2 := by
          positivity
        have hfac : (1 - δ₃Param s) / ((s : ℝ) - 1) ≤ 1 / ((s : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith only [hδ3_pos]) (le_of_lt hs1)
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hc₁_sq]) (by positivity))
          (mul_le_mul_of_nonneg_right hfac hnn)
      have h2 : δ₃Param s / ((s : ℝ) - 1) * (c₂ ^ 2 / 2) ≤ δ₃Param s / ((s : ℝ) - 1) :=
        mul_le_of_le_one_right (by positivity) (by linarith only [hc₂_sq])
      have h3 : 3 * (δ₁Param s + δ₄Param s) / 2 ≤ δ₃Param s := by
        have h13 : δ₁Param s ≤ δ₃Param s / 4 := by
          rw [δ₁Param_def, δ₃Param_def]
          have : (ηParam s) ^ 7 ≤ 1 / 4 := by
            have : (ηParam s) ^ 7 ≤ (1 / 80000 : ℝ) ^ 7 := by gcongr
            linarith
          nlinarith only [this, hη0]
        have h43 : δ₄Param s ≤ δ₃Param s / 4 := by
          rw [δ₄Param_def, δ₃Param_def]; nlinarith only [hη0, hη1]
        linarith only [h13, h43, hδ3_pos,
          show 4 * (3 * (δ₁Param s + δ₄Param s) / 2) = 6 * (δ₁Param s + δ₄Param s) by ring,
          show 4 * (δ₃Param s / 4) = δ₃Param s by ring]
      have h4 :
          1 / ((s : ℝ) - 1) * (3 * (δ₁Param s + δ₄Param s) / 2) ≤ δ₃Param s / ((s : ℝ) - 1) := by
        have h4_raw := div_le_div_of_nonneg_right h3 (le_of_lt hs1)
        rw [div_div, mul_comm 2 ((s : ℝ) - 1)] at h4_raw
        rw [div_mul_div_comm, one_mul]
        exact h4_raw
      have hsplit : 1 / ((s : ℝ) - 1) * (((1 - 1 / ((s : ℝ) - 1)) ^ 2 +
          3 * (δ₁Param s + δ₄Param s)) / 2) =
          1 / (2 * ((s : ℝ) - 1)) * (1 - 1 / ((s : ℝ) - 1)) ^ 2 +
          1 / ((s : ℝ) - 1) * (3 * (δ₁Param s + δ₄Param s) / 2) := by field_simp
      have h2d : (2 * δ₃Param s) / ((s : ℝ) - 1) =
          δ₃Param s / ((s : ℝ) - 1) + δ₃Param s / ((s : ℝ) - 1) := by ring
      have hK₁_eq : K₁ = (1 - δ₃Param s) / ((s : ℝ) - 1) * (c₁ ^ 2 / 2) +
          δ₃Param s / ((s : ℝ) - 1) * (c₂ ^ 2 / 2) := rfl
      linarith only [hK₁_eq, h1, h2, h4, hsplit, h2d]
    have hK₂_diff : K₂ - 1 / (2 * ((s : ℝ) - 1)) * (1 - 1 / ((s : ℝ) - 1)) ^ 2 =
        ((s : ℝ) - 2) / (2 * ((s : ℝ) - 1) ^ 3) := by dsimp [K₂]; field_simp; ring
    have hδ3_small : (2 * δ₃Param s) / ((s : ℝ) - 1) ≤ 1 / (4 * ((s : ℝ) - 1) ^ 3) := by
      rw [div_le_div_iff₀ hs1 (by positivity)]
      have hpoly : 8 * ((s : ℝ) - 1) ^ 2 ≤ 1000 * (s : ℝ) ^ 4 := by nlinarith only [hs3, hs4]
      rw [δ₃Param_def, ηParam_def]
      have hrew : 2 * (1 / (1000 * (s : ℝ) ^ 4)) * (4 * ((s : ℝ) - 1) ^ 3) =
          (8 * ((s : ℝ) - 1) ^ 2) * ((s : ℝ) - 1) / (1000 * (s : ℝ) ^ 4) := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      nlinarith only [hpoly, hs3]
    have hs2_ge1 : 1 / (2 * ((s : ℝ) - 1) ^ 3) ≤ ((s : ℝ) - 2) / (2 * ((s : ℝ) - 1) ^ 3) :=
      div_le_div_of_nonneg_right (by linarith only [hs3]) (by positivity)
    have hhalf_sub : 1 / (2 * ((s : ℝ) - 1) ^ 3) - 1 / (4 * ((s : ℝ) - 1) ^ 3) =
        1 / (4 * ((s : ℝ) - 1) ^ 3) := by field_simp; ring
    linarith only [hK₁_le, hK₂_diff, hδ3_small, hs2_ge1, hhalf_sub]
  have hQ_low := sum_choose_two_outside_nbhd_ge hs hL (hL.1 A₁ hA₁ hvA₁)
    (by omega : 1 ≤ lineDegree L v)
  have hbase_lt : 0 < ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n := by
    have hsq := (sqrt_n_large hn_large).1
    have hdom : 4 * ((s : ℝ) - 1) < Real.sqrt n := by
      have h1 : 4 * ((s : ℝ) - 1) < 1000 * (s : ℝ) ^ 4 := by nlinarith only [hs3, hs4]
      exact lt_of_lt_of_le h1
        (le_trans (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide)) hsq)
    have : 2 * Real.sqrt n < ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hs1]
      nlinarith only [hn_eq, hdom, hs3, hsq_pos]
    linarith only [this]
  have hbase : 0 ≤ ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n := le_of_lt hbase_lt
  have hQ_pos : 0 < (Q.card : ℝ) := lt_of_lt_of_le hbase_lt hQ_ge
  have hQ_sq_low : K₂ * (n : ℝ) ^ 2 - 4 * (n : ℝ) * Real.sqrt n - (n : ℝ) / 2 ≤
      (Q.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 2)) - (Q.card : ℝ) / 2 := by
    have hQ_le_n : (Q.card : ℝ) ≤ (n : ℝ) := by
      rw [← hn]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hQ2 : (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n) ^ 2 ≤
        (Q.card : ℝ) ^ 2 := by gcongr
    have hK₂_eq : K₂ * (n : ℝ) ^ 2 =
        (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ)) ^ 2 / (2 * ((s : ℝ) - 2)) := by
      dsimp [K₂]; field_simp; ring
    have hsub_le : K₂ * (n : ℝ) ^ 2 - 4 * (n : ℝ) * Real.sqrt n ≤
        (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n) ^ 2 / (2 * ((s : ℝ) - 2)) := by
      have hmul : (K₂ * (n : ℝ) ^ 2) * (2 * ((s : ℝ) - 2)) =
          (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ)) ^ 2 := by rw [hK₂_eq]; field_simp
      have hexp : (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n) ^ 2 =
          (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ)) ^ 2 -
          4 * (((s : ℝ) - 2) / ((s : ℝ) - 1)) * (n : ℝ) * Real.sqrt n +
          (2 * Real.sqrt n) ^ 2 := by ring
      have hterm_sub : 4 * (((s : ℝ) - 2) / ((s : ℝ) - 1)) * (n : ℝ) * Real.sqrt n ≤
          8 * ((s : ℝ) - 2) * (n : ℝ) * Real.sqrt n := by
        have h1 : ((s : ℝ) - 2) / ((s : ℝ) - 1) ≤ 2 * ((s : ℝ) - 2) := by
          rw [div_le_iff₀ hs1]; nlinarith only [hs2, hs3]
        have hnn : 0 ≤ 4 * (n : ℝ) * Real.sqrt n := by positivity
        calc 4 * (((s : ℝ) - 2) / ((s : ℝ) - 1)) * (n : ℝ) * Real.sqrt n
            = (((s : ℝ) - 2) / ((s : ℝ) - 1)) * (4 * (n : ℝ) * Real.sqrt n) := by ring
          _ ≤ (2 * ((s : ℝ) - 2)) * (4 * (n : ℝ) * Real.sqrt n) :=
              mul_le_mul_of_nonneg_right h1 hnn
          _ = 8 * ((s : ℝ) - 2) * (n : ℝ) * Real.sqrt n := by ring
      have hlin_sub : (K₂ * (n : ℝ) ^ 2 - 4 * (n : ℝ) * Real.sqrt n) * (2 * ((s : ℝ) - 2)) =
          (K₂ * (n : ℝ) ^ 2) * (2 * ((s : ℝ) - 2)) -
          8 * ((s : ℝ) - 2) * (n : ℝ) * Real.sqrt n := by ring
      have hnum : (K₂ * (n : ℝ) ^ 2 - 4 * (n : ℝ) * Real.sqrt n) * (2 * ((s : ℝ) - 2)) ≤
          (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n) ^ 2 := by
        linarith only [hmul, hexp, hterm_sub, hlin_sub, sq_nonneg (2 * Real.sqrt n)]
      exact (le_div_iff₀ (by positivity)).2 hnum
    have hdiv_Q : (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) - 2 * Real.sqrt n) ^ 2 /
        (2 * ((s : ℝ) - 2)) ≤ (Q.card : ℝ) ^ 2 / (2 * ((s : ℝ) - 2)) :=
      div_le_div_of_nonneg_right hQ2 (by positivity)
    linarith only [hsub_le, hdiv_Q, hQ_le_n]
  have hsumQ_eq : ((1 - δ₃Param s) * (n : ℝ) / ((s : ℝ) - 1)) * (c₁ ^ 2 * (n : ℝ) / 2) +
      (δ₃Param s * (n : ℝ) / ((s : ℝ) - 1)) * (c₂ ^ 2 * (n : ℝ) / 2) = K₁ * (n : ℝ) ^ 2 := by
    dsimp [K₁]; ring
  have hcontra : 4 * (n : ℝ) * Real.sqrt n + (n : ℝ) / 2 < (K₂ - K₁) * (n : ℝ) ^ 2 := by
    have h1 : 1 / (4 * ((s : ℝ) - 1) ^ 3) * (n : ℝ) ^ 2 ≤ (K₂ - K₁) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hK_gap (by positivity)
    have h2 : 4 * (n : ℝ) * Real.sqrt n + (n : ℝ) / 2 <
        1 / (4 * ((s : ℝ) - 1) ^ 3) * (n : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      have hsq := (sqrt_n_large hn_large).1
      have hdom : 20 * ((s : ℝ) - 1) ^ 3 < Real.sqrt n := by
        have h3 : 20 * ((s : ℝ) - 1) ^ 3 < 1000 * (s : ℝ) ^ 4 := by nlinarith only [hs3, hs4]
        exact lt_of_lt_of_le h3
          (le_trans (le_self_pow₀ (by nlinarith only [hs3, hs4]) (by decide)) hsq)
      have hmul_n : 20 * ((s : ℝ) - 1) ^ 3 * (Real.sqrt n * (n : ℝ)) <
          Real.sqrt n * (Real.sqrt n * (n : ℝ)) :=
        mul_lt_mul_of_pos_right hdom (mul_pos hsq_pos hn_pos)
      have hsq_n_le : Real.sqrt n * (Real.sqrt n * (n : ℝ)) = (n : ℝ) * (n : ℝ) := by
        rw [← mul_assoc, ← hn_eq]
      have h20 : (4 * (n : ℝ) * Real.sqrt n + (n : ℝ) / 2) * (4 * ((s : ℝ) - 1) ^ 3) ≤
          20 * ((s : ℝ) - 1) ^ 3 * (Real.sqrt n * (n : ℝ)) := by
        have hle5 : 4 * (n : ℝ) * Real.sqrt n + (n : ℝ) / 2 ≤ 5 * (Real.sqrt n * (n : ℝ)) := by
          nlinarith only [hsq1, hn_pos]
        have h4s3 : 0 ≤ 4 * ((s : ℝ) - 1) ^ 3 := by positivity
        calc (4 * (n : ℝ) * Real.sqrt n + (n : ℝ) / 2) * (4 * ((s : ℝ) - 1) ^ 3)
            ≤ (5 * (Real.sqrt n * (n : ℝ))) * (4 * ((s : ℝ) - 1) ^ 3) :=
              mul_le_mul_of_nonneg_right hle5 h4s3
          _ = 20 * ((s : ℝ) - 1) ^ 3 * (Real.sqrt n * (n : ℝ)) := by ring
      linarith [show 1 * (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
    linarith only [h1, h2]
  linarith only [hQ_sq_low, hQ_low, hsumQ_le, hsumQ_eq, hcontra]

end Case2_2

end Papers.arxiv_2411_14634
