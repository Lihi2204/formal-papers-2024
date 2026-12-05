module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03472.CliqueFamilies

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Randomized Non-Adaptive Lower Bound for MIS Graph Reconstruction

This module formalizes the randomized non-adaptive query-complexity lower bound from Section 4 of
Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction with maximal independent set
queries* (`arXiv:2404.03472v1`, `main.tex`), proved under standard
Lean axioms:

1. **Per-query branching and expectation bounds (`choose_ratio_le_exp`, `nonAdD`, `nonAdDProd`,
   `card_filter_eval_cliqueUniversalFamily_le`, `query_expectation_le`,
   `card_bad_nonAdDProd_le`)**: over uniformly chosen disjoint subsets `(U, W)` of sizes
   `((Δ + 2) / 3, Δ / 3)` (`disjointPairFinset`), any fixed query `Q` has expected log-branching
   at most `3`, so Markov's inequality bounds the fraction of pairs `(U, W)` where the total
   product `nonAdDProd S U W` exceeds `exp (16 * t)` by `1 / 4`.
2. **Randomized non-adaptive lower bound (`randNonAdaptive_lower_bound`)**: every randomized
   non-adaptive algorithm using at most `t` queries on its support that reconstructs all graphs of
   maximum degree at most `Δ` with probability at least `1 / 2` satisfies
   `c * (Δ ^ 2 * log(n / Δ)) ≤ t`.
   Note on domain hypotheses: no upper bound `Δ ≤ Fintype.card V` is needed because when
   `Fintype.card V < Δ`, `Real.log (Fintype.card V / Δ) ≤ 0` makes the lower bound nonpositive.
   By contrast, `3 ≤ Fintype.card V` and `1 ≤ Δ` are genuinely sharp: at `Fintype.card V = 2` a
   `0`-query coin flip over `{⊥, ⊤}` achieves reconstruction probability `1 / 2`
   (`exists_zero_query_nonAdaptive_prob_half_fin_two`), and `1 ≤ Δ` excludes division by `0` as
   well as `Δ = 0` where `{⊥}` requires `0` queries.
3. **Concrete non-vacuity and sharpness checks (`randNonAdaptive_lower_bound_fin_six`,
   `exists_zero_query_nonAdaptive_prob_half_fin_two`)**: explicit `Fin 6` witness with `Δ = 2` and
   sharpness at `Fin 2` with `t = 0`.

## Main declarations

- `randNonAdaptive_lower_bound`
- `randNonAdaptive_lower_bound_fin_six`
- `exists_zero_query_nonAdaptive_prob_half_fin_two`

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 1 & Section 4 (`\label{thm:randnonadlowerbound}`, L203–208, L451–496):
  `randNonAdaptive_lower_bound`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Randomized Non-Adaptive Lower Bound -/

section NonAdaptiveLower

private lemma choose_ratio_le_exp {n q b : ℕ} (hb : b ≤ n - q) (hq : q ≤ n) :
    ((n - q).choose b : ℝ) / (n.choose b : ℝ) ≤
      Real.exp (-((b : ℝ) * (q : ℝ) / (n : ℝ))) := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
  have hn_pos : 0 < n := by omega
  have hnum_desc : ((n - q).choose b : ℝ) * (Nat.factorial b : ℝ) =
      ∏ i ∈ Finset.range b, ((n - q - i : ℕ) : ℝ) := by
    have h1 : (n - q).choose b * Nat.factorial b = (n - q).descFactorial b := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast h1.trans (Nat.descFactorial_eq_prod_range (n - q) b)
  have hden_desc : (n.choose b : ℝ) * (Nat.factorial b : ℝ) =
      ∏ i ∈ Finset.range b, ((n - i : ℕ) : ℝ) := by
    have h1 : n.choose b * Nat.factorial b = n.descFactorial b := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast h1.trans (Nat.descFactorial_eq_prod_range n b)
  have hden_pos : (0 : ℝ) < n.choose b := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdiv_eq : ((n - q).choose b : ℝ) / (n.choose b : ℝ) =
      ∏ i ∈ Finset.range b, (((n - q - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, ← hnum_desc, ← hden_desc]; field_simp
  rw [hdiv_eq]
  have hprod_le : (∏ i ∈ Finset.range b, (((n - q - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ))) ≤
      ∏ _i ∈ Finset.range b, Real.exp (-(q : ℝ) / (n : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i hi ↦ ?_)
    have hi' : i < b := Finset.mem_range.mp hi
    have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hni_le : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
    have hsub : ((n - q - i : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) - q := by
      rw [Nat.sub_right_comm n q i, Nat.cast_sub (by omega)]
    have hle1 : ((n - q - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) ≤ 1 - (q : ℝ) / (n : ℝ) := by
      rw [hsub, sub_div, div_self hni_pos.ne']
      linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg q) hni_pos hni_le]
    have hexp := Real.add_one_le_exp (-(q : ℝ) / (n : ℝ))
    rw [show -(q : ℝ) / (n : ℝ) + 1 = 1 - (q : ℝ) / (n : ℝ) by ring] at hexp
    exact hle1.trans hexp
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
  congr 1; ring

private noncomputable def nonAdD {V : Type*} (U W Q : Finset V) : ℕ := by
  classical
  exact if Disjoint Q W then (Q ∩ U).card + 1 else 1

private noncomputable def nonAdDProd {V : Type*} (S : MisNonAdaptiveStrategy V)
    (U W : Finset V) : ℕ :=
  ∏ Q ∈ S.queries, nonAdD U W Q

private lemma one_le_nonAdD {V : Type*} (U W Q : Finset V) : 1 ≤ nonAdD U W Q := by
  classical
  dsimp only [nonAdD]
  split_ifs <;> omega

private lemma one_le_nonAdDProd {V : Type*} (S : MisNonAdaptiveStrategy V) (U W : Finset V) :
    1 ≤ nonAdDProd S U W :=
  Finset.prod_pos fun Q _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_nonAdD U W Q)

private lemma card_filter_eval_cliqueUniversalFamily_le {V : Type*} [Finite V]
    (S : MisNonAdaptiveStrategy V) {U W : Finset V} (hdisj : Disjoint U W) (Δ : ℕ)
    [DecidablePred fun G : SimpleGraph V ↦ S.eval (cliqueMisOracle U G) = G] :
    ((cliqueUniversalFamily U W Δ).filter
      (fun G ↦ S.eval (cliqueMisOracle U G) = G)).card ≤ nonAdDProd S U W := by
  classical
  let 𝒢' : Finset (SimpleGraph V) :=
    (cliqueUniversalFamily U W Δ).filter (fun G ↦ S.eval (cliqueMisOracle U G) = G)
  have h𝒢'_eq : 𝒢'.card = (𝒢'.image fun G ↦ S.eval (cliqueMisOracle U G)).card := by
    have hid : 𝒢'.image (fun G ↦ S.eval (cliqueMisOracle U G)) = 𝒢' := by
      ext H
      simp only [Finset.mem_image, 𝒢', Finset.mem_filter]
      constructor
      · rintro ⟨G, ⟨hG, heq⟩, hGH⟩; rw [← hGH, heq]; exact ⟨hG, heq⟩
      · rintro ⟨hG, heq⟩; exact ⟨H, ⟨hG, heq⟩, heq⟩
    rw [hid]
  let options : Finset V → Finset (Finset V) := fun Q ↦
    if Disjoint Q W then insert (Q \ U) ((Q ∩ U).image fun u ↦ insert u (Q \ U)) else {Q \ U}
  have hopt : ∀ G ∈ 𝒢', ∀ Q ∈ S.queries, cliqueMisOracle U G Q ∈ options Q := by
    intro G hG Q _
    have hGUW := (mem_cliqueUniversalFamily_iff.mp (Finset.mem_filter.mp hG).1).2
    dsimp only [options]
    by_cases hQW : Disjoint Q W
    · simp only [hQW, ↓reduceIte]
      rcases cliqueMisOracle_mem_range' U G Q with h | ⟨u, hu, h⟩
      · exact h ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, h.symm⟩)
    · simp only [hQW, ↓reduceIte]
      have hne : (Q ∩ W).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hQW
      rw [cliqueMisOracle_eq_sdiff_of_forall_adj hdisj hGUW hne]
      exact Finset.mem_singleton_self _
  have hcard_opt : ∀ Q : Finset V, (options Q).card ≤ nonAdD U W Q := by
    intro Q
    dsimp only [options, nonAdD]
    by_cases hQW : Disjoint Q W
    · simp only [hQW, ↓reduceIte]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    · simp only [hQW, ↓reduceIte, Finset.card_singleton, le_rfl]
  have hle := S.card_image_eval_le hopt
  rw [← h𝒢'_eq] at hle
  exact hle.trans (Finset.prod_le_prod fun Q _ ↦ hcard_opt Q)

private lemma query_expectation_le {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (h3Δ : 3 * Δ ≤ Fintype.card V) (Q : Finset V) :
    let a := (Δ + 2) / 3
    let b := Δ / 3
    let P := disjointPairFinset V a b
    ∑ p ∈ P, Real.log (nonAdD p.1 p.2 Q : ℝ) ≤ 3 * (P.card : ℝ) := by
  classical
  intro a b P
  let n : ℕ := Fintype.card V
  have ha1 : 1 ≤ a := by omega
  have ha_le : a ≤ n - b := by omega
  have hb_le : b ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hnb_pos : 0 < n - b := by omega
  have hPpos : (0 : ℝ) < P.card := by
    rw [card_disjointPairFinset]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hb_le) (Nat.choose_pos ha_le)
  have hlog_le : ∑ p ∈ P, Real.log (nonAdD p.1 p.2 Q : ℝ) ≤
      ∑ p ∈ P, ((nonAdD p.1 p.2 Q : ℝ) - 1) :=
    Finset.sum_le_sum fun p _ ↦
      Real.log_le_sub_one_of_pos (by exact_mod_cast one_le_nonAdD p.1 p.2 Q)
  have hsub_eq : ∀ p ∈ P, ((nonAdD p.1 p.2 Q : ℝ) - 1) =
      ∑ v ∈ Q, if v ∈ p.1 ∧ Disjoint Q p.2 then (1 : ℝ) else 0 := by
    intro p _
    dsimp only [nonAdD]
    by_cases hQW : Disjoint Q p.2
    · simp only [hQW, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, and_true]
      have hinter : Q ∩ p.1 = Q.filter (· ∈ p.1) := by ext v; simp
      rw [hinter, Finset.card_filter]
      push_cast; rfl
    · simp [hQW]
  have hsum_swap : ∑ p ∈ P, ((nonAdD p.1 p.2 Q : ℝ) - 1) =
      ∑ v ∈ Q, ((P.filter (fun p ↦ v ∈ p.1 ∧ Disjoint Q p.2)).card : ℝ) := by
    rw [Finset.sum_congr rfl hsub_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]; push_cast; rfl
  have hterm_eq : ∀ v ∈ Q, ((P.filter (fun p ↦ v ∈ p.1 ∧ Disjoint Q p.2)).card : ℝ) =
      ((n - Q.card).choose b : ℝ) * ((n - b - 1).choose (a - 1) : ℝ) := fun v hv ↦ by
    exact_mod_cast card_disjointPairFinset_filter a b Q hv ha1
  have hsum_Q : ∑ v ∈ Q, ((P.filter (fun p ↦ v ∈ p.1 ∧ Disjoint Q p.2)).card : ℝ) =
      (Q.card : ℝ) * (((n - Q.card).choose b : ℝ) * ((n - b - 1).choose (a - 1) : ℝ)) := by
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
  have hchoose_a : ((n - b - 1).choose (a - 1) : ℝ) / ((n - b).choose a : ℝ) =
      (a : ℝ) / ((n - b : ℕ) : ℝ) := by
    have hnat : (n - b).choose a * a = (n - b) * (n - b - 1).choose (a - 1) := by
      simpa [Nat.choose_one_right] using Nat.choose_mul (n := n - b) (k := a) (s := 1) ha1
    rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos ha_le)).ne'
      (Nat.cast_pos.mpr hnb_pos).ne']
    have hnat_r : (((n - b).choose a : ℝ) * (a : ℝ)) =
        ((n - b : ℕ) : ℝ) * ((n - b - 1).choose (a - 1) : ℝ) := by exact_mod_cast hnat
    linarith
  have hPcard_r : (P.card : ℝ) = (n.choose b : ℝ) * ((n - b).choose a : ℝ) := by
    exact_mod_cast card_disjointPairFinset V a b
  have hratio_le :
      (Q.card : ℝ) * (((n - Q.card).choose b : ℝ) * ((n - b - 1).choose (a - 1) : ℝ)) /
        (P.card : ℝ) ≤ 3 := by
    rw [hPcard_r]
    have hchb_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hb_le)
    have hcha_pos : (0 : ℝ) < ((n - b).choose a : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos ha_le)
    have hrewrite :
        (Q.card : ℝ) * (((n - Q.card).choose b : ℝ) * ((n - b - 1).choose (a - 1) : ℝ)) /
          ((n.choose b : ℝ) * ((n - b).choose a : ℝ)) =
          (Q.card : ℝ) * (((n - Q.card).choose b : ℝ) / (n.choose b : ℝ)) *
            (((n - b - 1).choose (a - 1) : ℝ) / ((n - b).choose a : ℝ)) := by field_simp
    rw [hrewrite, hchoose_a]
    by_cases hQb : b ≤ n - Q.card
    · by_cases hb0 : b = 0
      · have hΔ2 : Δ ≤ 2 := by omega
        have ha_eq : a = 1 := by omega
        have hQn : (Q.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_univ Q
        rw [hb0, ha_eq]
        simp only [Nat.choose_zero_right, Nat.cast_one, div_self one_ne_zero, mul_one,
          Nat.sub_zero, mul_one_div]
        linarith [(div_le_one (by exact_mod_cast hn_pos)).mpr hQn]
      · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
        have hexp := choose_ratio_le_exp hQb (Finset.card_le_univ Q)
        let x : ℝ := (b : ℝ) * (Q.card : ℝ) / (n : ℝ)
        have hx_exp : x * Real.exp (-x) ≤ 1 := by
          have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
          calc
            x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hab_le2 : (a : ℝ) / (b : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hb1)]
          exact_mod_cast (by omega : a ≤ 2 * b)
        have hnb_le : (n : ℝ) / ((n - b : ℕ) : ℝ) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hnb_pos) two_pos]
          have h2n : n * 2 ≤ 3 * (n - b) := by omega
          exact_mod_cast h2n
        have hprod_fact :
            (Q.card : ℝ) * Real.exp (-x) * ((a : ℝ) / ((n - b : ℕ) : ℝ)) =
              ((a : ℝ) / (b : ℝ)) * ((n : ℝ) / ((n - b : ℕ) : ℝ)) * (x * Real.exp (-x)) := by
          have hb_r : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
          have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have hnb_r : ((n - b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnb_pos.ne'
          dsimp only [x]; field_simp
        calc
          (Q.card : ℝ) * (((n - Q.card).choose b : ℝ) / (n.choose b : ℝ)) *
              ((a : ℝ) / ((n - b : ℕ) : ℝ)) ≤
            (Q.card : ℝ) * Real.exp (-x) * ((a : ℝ) / ((n - b : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) (by positivity)
          _ = ((a : ℝ) / (b : ℝ)) * ((n : ℝ) / ((n - b : ℕ) : ℝ)) * (x * Real.exp (-x)) :=
            hprod_fact
          _ ≤ 2 * (3 / 2) * 1 :=
              mul_le_mul (mul_le_mul hab_le2 hnb_le (by positivity) (by positivity))
                hx_exp (by positivity) (by positivity)
          _ = 3 := by norm_num
    · have hzero : (n - Q.card).choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzero]
  exact hlog_le.trans (hsum_swap.symm ▸ hsum_Q.symm ▸ (div_le_iff₀ hPpos).mp hratio_le)

private lemma card_bad_nonAdDProd_le {V : Type*} [Fintype V] {Δ t : ℕ}
    (S : MisNonAdaptiveStrategy V) (ht : 1 ≤ t) (hSt : S.queries.card ≤ t)
    (hΔ : 1 ≤ Δ) (h3Δ : 3 * Δ ≤ Fintype.card V) :
    let a := (Δ + 2) / 3
    let b := Δ / 3
    let P := disjointPairFinset V a b
    ((P.filter (fun p ↦ Real.exp (16 * (t : ℝ)) < (nonAdDProd S p.1 p.2 : ℝ))).card : ℝ) /
      (P.card : ℝ) ≤ 1 / 4 := by
  classical
  intro a b P
  let n : ℕ := Fintype.card V
  have hPpos : (0 : ℝ) < P.card := by
    rw [card_disjointPairFinset]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega : b ≤ n))
      (Nat.choose_pos (by omega : a ≤ n - b))
  have hsum_log :
      ∑ p ∈ P, Real.log (nonAdDProd S p.1 p.2 : ℝ) ≤ 4 * (t : ℝ) * (P.card : ℝ) := by
    have hlog_prod : ∀ p ∈ P, Real.log (nonAdDProd S p.1 p.2 : ℝ) =
        ∑ Q ∈ S.queries, Real.log (nonAdD p.1 p.2 Q : ℝ) := by
      intro p _
      dsimp only [nonAdDProd]; push_cast
      exact Real.log_prod fun Q _ ↦
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_nonAdD p.1 p.2 Q))
    rw [Finset.sum_congr rfl hlog_prod, Finset.sum_comm]
    calc
      ∑ Q ∈ S.queries, ∑ p ∈ P, Real.log (nonAdD p.1 p.2 Q : ℝ) ≤
          ∑ _Q ∈ S.queries, 3 * (P.card : ℝ) :=
        Finset.sum_le_sum fun Q _ ↦ query_expectation_le hΔ h3Δ Q
      _ = (S.queries.card : ℝ) * (3 * (P.card : ℝ)) := by simp
      _ ≤ (t : ℝ) * (3 * (P.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSt) (by positivity)
      _ ≤ 4 * (t : ℝ) * (P.card : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t,
          show (0 : ℝ) ≤ (P.card : ℝ) from Nat.cast_nonneg _]
  let Pbad := P.filter (fun p ↦ Real.exp (16 * (t : ℝ)) < (nonAdDProd S p.1 p.2 : ℝ))
  have hbad_sum : (Pbad.card : ℝ) * (16 * (t : ℝ)) ≤
      ∑ p ∈ P, Real.log (nonAdDProd S p.1 p.2 : ℝ) := by
    have h1 : (Pbad.card : ℝ) * (16 * (t : ℝ)) ≤
        ∑ p ∈ Pbad, Real.log (nonAdDProd S p.1 p.2 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpos : (0 : ℝ) < (nonAdDProd S p.1 p.2 : ℝ) := by
        exact_mod_cast one_le_nonAdDProd S p.1 p.2
      exact ((Real.lt_log_iff_exp_lt hpos).mpr (Finset.mem_filter.mp hp).2).le
    have h2 : ∑ p ∈ Pbad, Real.log (nonAdDProd S p.1 p.2 : ℝ) ≤
        ∑ p ∈ P, Real.log (nonAdDProd S p.1 p.2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
        Real.log_nonneg (show (1 : ℝ) ≤ (nonAdDProd S p.1 p.2 : ℝ) by
          exact_mod_cast one_le_nonAdDProd S p.1 p.2)
    exact h1.trans h2
  have hmul_le := hbad_sum.trans hsum_log
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [div_le_iff₀ hPpos]
  nlinarith

private lemma randNonAdaptive_lower_bound_of_three_mul (V : Type*) [Fintype V] {Δ t : ℕ}
    (𝒜 : PMF (MisNonAdaptiveStrategy V)) (h𝒜t : ∀ S ∈ 𝒜.support, S.queries.card ≤ t)
    (hn : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ) (h3Δ : 3 * Δ ≤ Fintype.card V)
    (h𝒜 : ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 / 2)) :
    (1 / 324 : ℝ) * ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / (Δ : ℝ))) ≤ (t : ℝ) := by
  classical
  rw [reconstructsWithProb_def] at h𝒜
  have ht1 : 1 ≤ t := by
    by_contra ht
    have ht0 : t = 0 := by omega
    subst ht0
    obtain ⟨𝒢, h𝒢3, h𝒢deg⟩ := exists_three_bounded_graphs V hn hΔ
    have h𝒢ne : 𝒢.Nonempty := Finset.card_pos.mp (by omega)
    let μ : PMF (SimpleGraph V) := uniformFinsetPMF 𝒢 h𝒢ne
    have hfor : ∀ S ∈ 𝒜.support,
        (μ.toOuterMeasure {G : SimpleGraph V | S.eval (canonicalMisOracle G) = G}).toReal ≤
          (1 / 3 : ℝ) := by
      intro S hS
      have hSq : S.queries = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (h𝒜t S hS))
      let G₀ : SimpleGraph V := S.eval fun _ ↦ ∅
      rw [toReal_toOuterMeasure_uniformFinsetPMF 𝒢 h𝒢ne, h𝒢3]
      have hsub : 𝒢.filter (fun G ↦ S.eval (canonicalMisOracle G) = G) ⊆ {G₀} := by
        intro G hG
        have heq := (Finset.mem_filter.mp hG).2
        have hconst : S.eval (canonicalMisOracle G) = G₀ :=
          MisNonAdaptiveStrategy.eval_congr fun Q hQ ↦ by simp [hSq] at hQ
        exact Finset.mem_singleton.mpr (heq.symm.trans hconst)
      have hcard1 :
          ((𝒢.filter (fun G ↦ S.eval (canonicalMisOracle G) = G)).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton G₀)
      linarith
    obtain ⟨G, hG, hle⟩ :=
      exists_reconstructProb_le_of_forall_pair MisNonAdaptiveStrategy.eval μ id
        canonicalMisOracle 𝒜 hfor
    have hGmem := (mem_support_uniformFinsetPMF_iff 𝒢 h𝒢ne G).mp hG
    have hge := h𝒜 (fun v ↦ h𝒢deg G hGmem v) (canonicalMisOracle G)
      (isMisOracle_canonicalMisOracle G)
    dsimp only [id] at hle
    linarith
  let n : ℕ := Fintype.card V
  let a : ℕ := (Δ + 2) / 3
  let b : ℕ := Δ / 3
  let P : Finset (Finset V × Finset V) := disjointPairFinset V a b
  have hPpos_nat : 0 < P.card := by
    rw [card_disjointPairFinset]
    exact Nat.mul_pos (Nat.choose_pos (by omega : b ≤ n))
      (Nat.choose_pos (by omega : a ≤ n - b))
  have hPne : P.Nonempty := Finset.card_pos.mp hPpos_nat
  let N₀ : ℝ := ((n - Δ : ℝ) / (Δ : ℝ)) ^ ((Δ : ℝ) ^ 2 / 9)
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hbase_ge : (2 : ℝ) ≤ (n - Δ : ℝ) / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔpos]
    have hn' : (3 * Δ : ℝ) ≤ n := by exact_mod_cast h3Δ
    linarith
  have hN₀_ge_one : 1 ≤ N₀ := Real.one_le_rpow (by linarith) (by positivity)
  have hN₀_pos : 0 < N₀ := by linarith
  have hGUW_ge : ∀ uw ∈ P, N₀ ≤ ((cliqueUniversalFamily uw.1 uw.2 Δ).card : ℝ) := by
    intro uw huw
    obtain ⟨hdisj, ha, hb⟩ := mem_disjointPairFinset_iff.mp huw
    exact card_cliqueUniversalFamily_ge hdisj ha hb hΔ h3Δ
  have hGUW_ne : ∀ uw ∈ P, (cliqueUniversalFamily uw.1 uw.2 Δ).Nonempty := fun uw huw ↦ by
    have hpos_r : (0 : ℝ) < ((cliqueUniversalFamily uw.1 uw.2 Δ).card : ℝ) := by
      linarith [hGUW_ge uw huw, hN₀_pos]
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos_r)
  let ι := (Finset V × Finset V) × SimpleGraph V
  let μ : PMF ι :=
    (uniformFinsetPMF P hPne).bind fun uw ↦
      if huw : uw ∈ P then
        (uniformFinsetPMF (cliqueUniversalFamily uw.1 uw.2 Δ) (hGUW_ne uw huw)).map (uw, ·)
      else pure (uw, ⊥)
  let graph : ι → SimpleGraph V := fun i ↦ i.2
  let oracle : ι → Finset V → Finset V := fun i ↦ cliqueMisOracle i.1.1 i.2
  have hsupp : ∀ i ∈ μ.support, i.1 ∈ P ∧ i.2 ∈ cliqueUniversalFamily i.1.1 i.1.2 Δ := by
    intro i hi
    rw [PMF.mem_support_bind_iff] at hi
    obtain ⟨uw, huw, hi'⟩ := hi
    have huwP : uw ∈ P := (mem_support_uniformFinsetPMF_iff P hPne uw).mp huw
    simp only [huwP, ↓reduceDIte, PMF.support_map, Set.mem_image] at hi'
    obtain ⟨G, hG, rfl⟩ := hi'
    exact ⟨huwP, (mem_support_uniformFinsetPMF_iff _ _ G).mp hG⟩
  have hbound_S : ∀ S ∈ 𝒜.support,
      (μ.toOuterMeasure {i : ι | S.eval (oracle i) = graph i}).toReal ≤
        1 / 4 + Real.exp (16 * (t : ℝ)) / N₀ := by
    intro S hS
    let E : Set ι := {i : ι | S.eval (oracle i) = graph i}
    have hmeas_eq : μ.toOuterMeasure E =
        ∑ uw ∈ P, (if huw : uw ∈ P then
          (P.card : ℝ≥0∞)⁻¹ *
            (uniformFinsetPMF (cliqueUniversalFamily uw.1 uw.2 Δ) (hGUW_ne uw huw)).toOuterMeasure
              {G | S.eval (cliqueMisOracle uw.1 G) = G}
          else 0) := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_sum (s := P) fun uw huw ↦ by
        rw [uniformFinsetPMF_apply_of_notMem hPne huw, zero_mul]]
      refine Finset.sum_congr rfl fun uw huw ↦ ?_
      rw [uniformFinsetPMF_apply_of_mem hPne huw]
      simp only [huw, ↓reduceDIte, PMF.toOuterMeasure_map_apply]
      rfl
    have hterm_ne_top : ∀ uw ∈ P,
        (if huw : uw ∈ P then
          (P.card : ℝ≥0∞)⁻¹ *
            (uniformFinsetPMF (cliqueUniversalFamily uw.1 uw.2 Δ) (hGUW_ne uw huw)).toOuterMeasure
              {G | S.eval (cliqueMisOracle uw.1 G) = G}
          else 0) ≠ ⊤ := by
      intro uw huw
      simp only [huw, ↓reduceDIte]
      refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hPpos_nat.ne')) ?_
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        ((PMF.toOuterMeasure _).mono (Set.subset_univ _) |>.trans_eq
          ((PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).mpr (Set.subset_univ _)))
    have hreal_eq : (μ.toOuterMeasure E).toReal =
        (P.card : ℝ)⁻¹ * ∑ uw ∈ P,
          if huw : uw ∈ P then
            ((uniformFinsetPMF (cliqueUniversalFamily uw.1 uw.2 Δ)
              (hGUW_ne uw huw)).toOuterMeasure {G | S.eval (cliqueMisOracle uw.1 G) = G}).toReal
          else 0 := by
      rw [hmeas_eq, ENNReal.toReal_sum hterm_ne_top, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uw huw ↦ ?_
      simp only [huw, ↓reduceDIte, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    let Pbad := P.filter (fun p ↦ Real.exp (16 * (t : ℝ)) < (nonAdDProd S p.1 p.2 : ℝ))
    have hbad_frac := card_bad_nonAdDProd_le S ht1 (h𝒜t S hS) hΔ h3Δ
    let f : Finset V × Finset V → ℝ := fun uw ↦
      if huw : uw ∈ P then
        ((uniformFinsetPMF (cliqueUniversalFamily uw.1 uw.2 Δ) (hGUW_ne uw huw)).toOuterMeasure
          {G | S.eval (cliqueMisOracle uw.1 G) = G}).toReal
      else 0
    have hf_le_one : ∀ uw ∈ P, f uw ≤ 1 := fun uw huw ↦ by
      dsimp only [f]; simp only [huw, ↓reduceDIte]
      rw [toReal_toOuterMeasure_uniformFinsetPMF]
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
    have hf_le_good : ∀ uw ∈ P \ Pbad, f uw ≤ Real.exp (16 * (t : ℝ)) / N₀ := by
      intro uw huw
      obtain ⟨huwP, huw_notbad⟩ := Finset.mem_sdiff.mp huw
      have hDle : (nonAdDProd S uw.1 uw.2 : ℝ) ≤ Real.exp (16 * (t : ℝ)) := by
        by_contra hlt; push Not at hlt; exact huw_notbad (Finset.mem_filter.mpr ⟨huwP, hlt⟩)
      dsimp only [f]; simp only [huwP, ↓reduceDIte]
      rw [toReal_toOuterMeasure_uniformFinsetPMF]
      have hcard_f :
          (((cliqueUniversalFamily uw.1 uw.2 Δ).filter
            (fun G ↦ S.eval (cliqueMisOracle uw.1 G) = G)).card : ℝ) ≤
              (nonAdDProd S uw.1 uw.2 : ℝ) := by
        exact_mod_cast card_filter_eval_cliqueUniversalFamily_le S
          (mem_disjointPairFinset_iff.mp huwP).1 Δ
      calc
        (((cliqueUniversalFamily uw.1 uw.2 Δ).filter
            (fun G ↦ S.eval (cliqueMisOracle uw.1 G) = G)).card : ℝ) /
              ((cliqueUniversalFamily uw.1 uw.2 Δ).card : ℝ) ≤
            (nonAdDProd S uw.1 uw.2 : ℝ) / ((cliqueUniversalFamily uw.1 uw.2 Δ).card : ℝ) :=
          div_le_div_of_nonneg_right hcard_f (Nat.cast_nonneg _)
        _ ≤ Real.exp (16 * (t : ℝ)) / N₀ :=
          div_le_div₀ (Real.exp_pos _).le hDle hN₀_pos (hGUW_ge uw huwP)
    have hsum_le : ∑ uw ∈ P, f uw ≤
        (Pbad.card : ℝ) + (P.card : ℝ) * (Real.exp (16 * (t : ℝ)) / N₀) := by
      have hPbad_sub : Pbad ⊆ P := Finset.filter_subset _ P
      rw [(Finset.sum_sdiff hPbad_sub).symm.trans (add_comm _ _)]
      have h1 : ∑ uw ∈ Pbad, f uw ≤ (Pbad.card : ℝ) :=
        (Finset.sum_le_sum fun uw huw ↦ hf_le_one uw (Finset.filter_subset _ P huw)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
      have h2 : ∑ uw ∈ P \ Pbad, f uw ≤ (P.card : ℝ) * (Real.exp (16 * (t : ℝ)) / N₀) :=
        (Finset.sum_le_sum hf_le_good).trans (by
          simpa using mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by positivity))
      exact add_le_add h1 h2
    calc
      (μ.toOuterMeasure E).toReal = (P.card : ℝ)⁻¹ * ∑ uw ∈ P, f uw := hreal_eq
      _ ≤ (P.card : ℝ)⁻¹ *
          ((Pbad.card : ℝ) + (P.card : ℝ) * (Real.exp (16 * (t : ℝ)) / N₀)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / (P.card : ℝ) + Real.exp (16 * (t : ℝ)) / N₀ := by
        have : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos_nat.ne'
        field_simp
      _ ≤ 1 / 4 + Real.exp (16 * (t : ℝ)) / N₀ := add_le_add_left hbad_frac _
  obtain ⟨i, hi, hle⟩ :=
    exists_reconstructProb_le_of_forall_pair MisNonAdaptiveStrategy.eval μ graph oracle 𝒜
      hbound_S
  obtain ⟨_, hi_mem⟩ := hsupp i hi
  have hi_indep := mem_cliqueIndepFamily_iff.mp (mem_cliqueUniversalFamily_iff.mp hi_mem).1
  have hge := h𝒜 hi_indep.2.2 (oracle i)
    (isMisOracle_cliqueMisOracle hi_indep.1 hi_indep.2.1)
  have h14 : 1 / 4 ≤ Real.exp (16 * (t : ℝ)) / N₀ := by linarith
  have hN₀_le : N₀ ≤ 4 * Real.exp (16 * (t : ℝ)) := by
    have hmul := (le_div_iff₀ hN₀_pos).mp h14
    linarith
  have hlog : ((Δ : ℝ) ^ 2 / 9) * Real.log ((n - Δ : ℝ) / (Δ : ℝ)) ≤
      Real.log 4 + 16 * (t : ℝ) := by
    have h := Real.log_le_log hN₀_pos hN₀_le
    rw [Real.log_rpow (by linarith), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp] at h
    exact h
  have hsub_log : (1 / 2 : ℝ) * Real.log ((n : ℝ) / (Δ : ℝ)) ≤
      Real.log ((n - Δ : ℝ) / (Δ : ℝ)) := by
    have hx3 : (3 : ℝ) ≤ (n : ℝ) / (Δ : ℝ) :=
      (le_div_iff₀ hΔpos).mpr (by exact_mod_cast h3Δ)
    have hsub_eq : (n : ℝ) / (Δ : ℝ) - 1 = (n - Δ : ℝ) / (Δ : ℝ) := by field_simp
    simpa [hsub_eq] using half_log_le_log_sub_one hx3
  have hlog_lhs : ((Δ : ℝ) ^ 2 / 18) * Real.log ((n : ℝ) / (Δ : ℝ)) ≤
      ((Δ : ℝ) ^ 2 / 9) * Real.log ((n - Δ : ℝ) / (Δ : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hsub_log (by positivity : 0 ≤ (Δ : ℝ) ^ 2 / 9)]
  have hlog4 : Real.log 4 ≤ 2 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have ht_real : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hlog_rhs : Real.log 4 + 16 * (t : ℝ) ≤ 18 * (t : ℝ) := by linarith
  have hfinal := hlog_lhs.trans (hlog.trans hlog_rhs)
  linarith

/-- Randomized non-adaptive graph reconstruction lower bound: there exists a universal constant
`c > 0` such that any randomized non-adaptive algorithm using at most `t` queries on its support
that reconstructs all graphs on `V` (`3 ≤ Fintype.card V`) of maximum degree at most `Δ` (`1 ≤ Δ`)
against every MIS oracle with probability at least `1 / 2` satisfies
`c * (Δ ^ 2 * Real.log (Fintype.card V / Δ)) ≤ t`. -/
theorem randNonAdaptive_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ t : ℕ) (𝒜 : PMF (MisNonAdaptiveStrategy V)),
      (∀ S ∈ 𝒜.support, S.queries.card ≤ t) →
      3 ≤ Fintype.card V → 1 ≤ Δ →
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 / 2) →
      c * ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / Δ)) ≤ t := by
  refine ⟨1 / 8100, by norm_num, fun V _ Δ t 𝒜 h𝒜t hn hΔ h𝒜 ↦ ?_⟩
  let n : ℕ := Fintype.card V
  by_cases hΔn : Δ ≤ n
  · let Δ₀ : ℕ := min Δ (n / 3)
    obtain ⟨hΔ₀_pos, hΔ₀_le, h3Δ₀, hnum_le⟩ := num_log_ratio_le_of_min_div_three hΔ hΔn hn
    have hbase := randNonAdaptive_lower_bound_of_three_mul V 𝒜 h𝒜t hn hΔ₀_pos h3Δ₀
      (h𝒜.mono hΔ₀_le)
    linarith
  · have hnΔ : n < Δ := Nat.lt_of_not_ge hΔn
    have hlog_nonpos : Real.log ((n : ℝ) / (Δ : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast hnΔ.le))
    have hlhs_nonpos :
        (1 / 8100 : ℝ) * ((Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlog_nonpos)
    exact hlhs_nonpos.trans (Nat.cast_nonneg t)

end NonAdaptiveLower

/-! ### 2. Concrete Non-Vacuity and Sharpness Checks -/

section ConcreteChecks

private lemma eq_bot_or_eq_top_nonAd_fin_two (G : SimpleGraph (Fin 2)) : G = ⊥ ∨ G = ⊤ := by
  by_cases h01 : G.Adj 0 1
  · right
    ext u v
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with rfl | rfl
    · simp
    · simpa using h01
    · simpa [adj_comm] using h01
    · simp
  · left
    ext u v
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with rfl | rfl
    · simp
    · simpa using h01
    · simpa [adj_comm] using h01
    · simp

/-- Joint non-vacuity check for `randNonAdaptive_lower_bound` on `Fin 6` with `Δ = 2`. -/
theorem randNonAdaptive_lower_bound_fin_six :
    ∃ c : ℝ, 0 < c ∧ ∃ (t : ℕ) (𝒜 : PMF (MisNonAdaptiveStrategy (Fin 6))),
      (∀ S ∈ 𝒜.support, S.queries.card ≤ t) ∧
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 2 (1 / 2) ∧
      c * ((2 : ℝ) ^ 2 * Real.log (6 / 2)) ≤ t := by
  obtain ⟨S₀, hcard, hS₀⟩ :=
    (exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme (V := Fin 6) 2 15).mpr
      ⟨Finset.univ.powersetCard 2, by rw [Finset.card_powersetCard]; decide,
        exists_isMisQueryScheme_powersetCard_two 2⟩
  have hsupp : ∀ S ∈ (PMF.pure S₀).support, S.queries.card ≤ 15 := by
    intro S hS; rw [PMF.support_pure] at hS; rw [Set.mem_singleton_iff.mp hS]; exact hcard
  have hrec : ReconstructsWithProb MisNonAdaptiveStrategy.eval (PMF.pure S₀) 2 (1 / 2) := by
    rw [reconstructsWithProb_def]
    intro G hG oracle horacle
    have heval : S₀.eval oracle = G :=
      (MisNonAdaptiveStrategy.reconstructsWithin_def S₀ 2).mp hS₀ hG oracle horacle
    rw [reconstructProb_pure_of_eq heval]
    norm_num
  obtain ⟨c, hc, hbound⟩ := randNonAdaptive_lower_bound
  have hle := hbound (Fin 6) 2 15 (PMF.pure S₀) hsupp (by decide) (by decide) hrec
  exact ⟨c, hc, 15, PMF.pure S₀, hsupp, hrec, by simpa using hle⟩

/-- Sharpness of `3 ≤ Fintype.card V` at `Fintype.card (Fin 2) = 2`: a uniform coin flip over
two `0`-query non-adaptive strategies returning `⊥` and `⊤` reconstructs every graph on `Fin 2`
of maximum degree at most `Δ` with probability at least `1 / 2` using `0` queries. -/
theorem exists_zero_query_nonAdaptive_prob_half_fin_two (Δ : ℕ) :
    ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin 2)),
      (∀ S ∈ 𝒜.support, S.queries.card ≤ 0) ∧
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 / 2) := by
  classical
  let S₀ : MisNonAdaptiveStrategy (Fin 2) := ⟨∅, fun _ ↦ ⊥⟩
  let S₁ : MisNonAdaptiveStrategy (Fin 2) := ⟨∅, fun _ ↦ ⊤⟩
  have hne : S₀ ≠ S₁ := fun h ↦ by
    have heval : S₀.reconstruct (fun _ ↦ ∅) = S₁.reconstruct (fun _ ↦ ∅) :=
      congr_arg (fun S ↦ S.reconstruct fun _ ↦ ∅) h
    dsimp only [S₀, S₁] at heval
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [← heval] at hadj
    simp at hadj
  let s : Finset (MisNonAdaptiveStrategy (Fin 2)) := {S₀, S₁}
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hscard : s.card = 2 := Finset.card_pair hne
  refine ⟨uniformFinsetPMF s hs, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_insert.mp ((mem_support_uniformFinsetPMF_iff s hs S).mp hS) with rfl | hS'
    · simp [S₀]
    · rw [Finset.mem_singleton.mp hS']
      simp [S₁]
  · rw [reconstructsWithProb_def]
    intro G _ oracle _
    rw [reconstructProb_def, toReal_toOuterMeasure_uniformFinsetPMF s hs, hscard]
    let SG : MisNonAdaptiveStrategy (Fin 2) := ⟨∅, fun _ ↦ G⟩
    have hmem : SG ∈ s.filter (fun S ↦ S.eval oracle = G) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rcases eq_bot_or_eq_top_nonAd_fin_two G with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [MisNonAdaptiveStrategy.eval_eq]
    have hcard_ge : (1 : ℝ) ≤ ((s.filter (fun S ↦ S.eval oracle = G)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩
    linarith

end ConcreteChecks

end Papers.arxiv_2404_03472
