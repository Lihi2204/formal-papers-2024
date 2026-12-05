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

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Randomized Adaptive Lower Bound for MIS Graph Reconstruction

This module formalizes the randomized adaptive query-complexity lower bound from Section 4 of
Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction with maximal independent set
queries* (`arXiv:2404.03472v1`, `main.tex`), proved under standard
Lean axioms:

1. **Zero-query obstruction (`one_le_of_reconstructsWithProb_adaptive`)**: for `3 ≤ Fintype.card V`
   and `1 ≤ Δ`, no randomized algorithm of adaptive depth `0` can reconstruct all graphs of maximum
   degree at most `Δ` with probability at least `1 / 2`.
2. **Randomized adaptive lower bounds (`randAdaptive_lower_bound`,
   `randAdaptive_lower_bound_of_two_le`, `randAdaptive_lower_bound_support`)**: every randomized
   adaptive algorithm of depth at most `t` reconstructing all graphs of maximum degree at most `Δ`
   with probability at least `1 / 2` satisfies
   `c * (Δ ^ 2 * log(n / Δ) / log(max Δ 2)) ≤ t` (and `c * (Δ ^ 2 * log(n / Δ) / log Δ) ≤ t` when
   `2 ≤ Δ`), for both fixed-depth strategy distributions `PMF (MisAdaptiveStrategy V t)` and
   support-bounded distributions `PMF (Σ d : ℕ, MisAdaptiveStrategy V d)`.
   Note on domain hypotheses: no upper bound `Δ ≤ Fintype.card V` is needed because when
   `Fintype.card V < Δ`, `Real.log (Fintype.card V / Δ) ≤ 0` makes the lower bound nonpositive.
   By contrast, `3 ≤ Fintype.card V` and `1 ≤ Δ` are genuinely sharp: at `Fintype.card V = 2` a
   `0`-query coin flip over `{⊥, ⊤}` achieves reconstruction probability `1 / 2`
   (`exists_zero_query_prob_half_fin_two`), and `1 ≤ Δ` excludes division by `0` as well as `Δ = 0`
   where `{⊥}` requires `0` queries.
3. **Concrete non-vacuity and sharpness checks (`randAdaptive_lower_bound_fin_four`,
   `exists_zero_query_prob_half_fin_two`)**: explicit `Fin 4` witness with `Δ = 1` and sharpness
   at `Fin 2` with `t = 0`.

## Main declarations

- `randAdaptive_lower_bound`
- `randAdaptive_lower_bound_of_two_le`
- `randAdaptive_lower_bound_support`
- `randAdaptive_lower_bound_fin_four`
- `exists_zero_query_prob_half_fin_two`

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 1 & Section 4 (`\label{thm:randadlowerbound}`, L194–199, L425–447):
  `randAdaptive_lower_bound`, `randAdaptive_lower_bound_of_two_le`,
  `randAdaptive_lower_bound_support`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Randomized Adaptive Lower Bound -/

section AdaptiveLower

private lemma one_le_of_reconstructsWithProb_adaptive (V : Type*) [Fintype V] {Δ t : ℕ}
    {𝒜 : PMF (MisAdaptiveStrategy V t)} (hn : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ)
    (h𝒜 : ReconstructsWithProb MisAdaptiveStrategy.eval 𝒜 Δ (1 / 2)) :
    1 ≤ t := by
  by_contra ht
  have ht0 : t = 0 := by omega
  subst ht0
  have : Nonempty (MisAdaptiveStrategy V 0) := ⟨.done ⊥⟩
  obtain ⟨𝒢, h𝒢3, h𝒢deg⟩ := exists_three_bounded_graphs V hn hΔ
  have h𝒢ne : 𝒢.Nonempty := Finset.card_pos.mp (by omega)
  let μ : PMF (SimpleGraph V) := uniformFinsetPMF 𝒢 h𝒢ne
  have hle := h𝒜.le_iSup_pair μ id canonicalMisOracle
    (fun G hG v ↦ h𝒢deg G ((mem_support_uniformFinsetPMF_iff 𝒢 h𝒢ne G).mp hG) v)
    (fun G _ ↦ isMisOracle_canonicalMisOracle G)
  have hsup : ⨆ S : MisAdaptiveStrategy V 0,
      (μ.toOuterMeasure {G : SimpleGraph V | S.eval (canonicalMisOracle G) = G}).toReal ≤
        (1 / 3 : ℝ) := by
    classical
    refine ciSup_le fun S ↦ ?_
    cases S with
    | done G₀ =>
      rw [toReal_toOuterMeasure_uniformFinsetPMF 𝒢 h𝒢ne, h𝒢3]
      have hsub : 𝒢.filter (fun G ↦
          (MisAdaptiveStrategy.done (t := 0) G₀).eval (canonicalMisOracle G) = G) ⊆ {G₀} := by
        intro G hG
        have heq := (Finset.mem_filter.mp hG).2
        simp only [MisAdaptiveStrategy.eval_done] at heq
        exact Finset.mem_singleton.mpr heq.symm
      have hcard1 : ((𝒢.filter (fun G ↦
          (MisAdaptiveStrategy.done (t := 0) G₀).eval (canonicalMisOracle G) = G)).card : ℝ) ≤
            1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton G₀)
      linarith
  dsimp only [id] at hle
  linarith

private lemma randAdaptive_lower_bound_of_three_mul (V : Type*) [Fintype V] {Δ t : ℕ}
    (𝒜 : PMF (MisAdaptiveStrategy V t)) (hn : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ)
    (h3Δ : 3 * Δ ≤ Fintype.card V)
    (h𝒜 : ReconstructsWithProb MisAdaptiveStrategy.eval 𝒜 Δ (1 / 2)) :
    (1 / 24 : ℝ) *
        ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / (Δ : ℝ)) / Real.log (max (Δ : ℝ) 2)) ≤
      (t : ℝ) := by
  classical
  have : Nonempty (MisAdaptiveStrategy V t) := ⟨.done ⊥⟩
  have ht1 : 1 ≤ t := one_le_of_reconstructsWithProb_adaptive V hn hΔ h𝒜
  let n : ℕ := Fintype.card V
  obtain ⟨U, _, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa [n] using (by omega : (Δ + 1) / 2 ≤ n))
  let 𝒢 : Finset (SimpleGraph V) := cliqueIndepFamily U Δ
  have h𝒢card_ge : ((n - Δ : ℝ) / (Δ : ℝ)) ^ ((Δ : ℝ) ^ 2 / 4) ≤ (𝒢.card : ℝ) :=
    card_cliqueIndepFamily_ge hU hΔ h3Δ
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hbase_ge : (2 : ℝ) ≤ (n - Δ : ℝ) / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔpos]
    have hn' : (3 * Δ : ℝ) ≤ n := by exact_mod_cast h3Δ
    linarith
  have h𝒢_ge_one : (1 : ℝ) ≤ (𝒢.card : ℝ) :=
    (Real.one_le_rpow (by linarith) (by positivity)).trans h𝒢card_ge
  have h𝒢ne : 𝒢.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < 𝒢.card))
  let μ : PMF (SimpleGraph V) := uniformFinsetPMF 𝒢 h𝒢ne
  have hle := h𝒜.le_iSup_pair μ id (cliqueMisOracle U)
    (fun G hG v ↦ (mem_cliqueIndepFamily_iff.mp
      ((mem_support_uniformFinsetPMF_iff 𝒢 h𝒢ne G).mp hG)).2.2 v)
    (fun G hG ↦ by
      have hspec := mem_cliqueIndepFamily_iff.mp
        ((mem_support_uniformFinsetPMF_iff 𝒢 h𝒢ne G).mp hG)
      exact isMisOracle_cliqueMisOracle hspec.1 hspec.2.1)
  have hsup : ⨆ S : MisAdaptiveStrategy V t,
      (μ.toOuterMeasure {G : SimpleGraph V | S.eval (cliqueMisOracle U G) = G}).toReal ≤
        ((Δ + 1 : ℝ) ^ t) / (𝒢.card : ℝ) := by
    refine ciSup_le fun S ↦ ?_
    rw [toReal_toOuterMeasure_uniformFinsetPMF 𝒢 h𝒢ne]
    let 𝒢' : Finset (SimpleGraph V) := 𝒢.filter fun G ↦ S.eval (cliqueMisOracle U G) = G
    have h𝒢'_eq : 𝒢'.card = (𝒢'.image fun G ↦ S.eval (cliqueMisOracle U G)).card := by
      have hid : 𝒢'.image (fun G ↦ S.eval (cliqueMisOracle U G)) = 𝒢' := by
        ext H
        simp only [Finset.mem_image, 𝒢', Finset.mem_filter]
        constructor
        · rintro ⟨G, ⟨hG, heq⟩, hGH⟩; rw [← hGH, heq]; exact ⟨hG, heq⟩
        · rintro ⟨hG, heq⟩; exact ⟨H, ⟨hG, heq⟩, heq⟩
      rw [hid]
    have hopt : ∀ Q : Finset V, ∃ opts : Finset (Finset V),
        opts.card ≤ Δ + 1 ∧ ∀ G ∈ 𝒢', cliqueMisOracle U G Q ∈ opts := by
      intro Q
      refine ⟨insert (Q \ U) ((Q ∩ U).image fun u ↦ insert u (Q \ U)), ?_, fun G _ ↦ ?_⟩
      · calc
          (insert (Q \ U) ((Q ∩ U).image fun u ↦ insert u (Q \ U))).card ≤
              ((Q ∩ U).image fun u ↦ insert u (Q \ U)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Q ∩ U).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ U.card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) 1
          _ ≤ Δ + 1 := by omega
      · rcases cliqueMisOracle_mem_range' U G Q with h | ⟨u, hu, h⟩
        · exact h ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, h.symm⟩)
    have hcard_bound : (𝒢'.card : ℝ) ≤ ((Δ + 1 : ℝ) ^ t) := by
      exact_mod_cast h𝒢'_eq ▸ S.card_image_eval_le (Nat.succ_pos Δ) hopt
    exact div_le_div_of_nonneg_right hcard_bound (by positivity)
  dsimp only [id] at hle
  have hprob_le : (1 / 2 : ℝ) ≤ ((Δ + 1 : ℝ) ^ t) / (𝒢.card : ℝ) := hle.trans hsup
  have h𝒢_le : (𝒢.card : ℝ) ≤ 2 * (Δ + 1 : ℝ) ^ t := by
    rw [le_div_iff₀ (by linarith)] at hprob_le; linarith
  have hlog_le : ((Δ : ℝ) ^ 2 / 4) * Real.log ((n - Δ : ℝ) / (Δ : ℝ)) ≤
      Real.log 2 + (t : ℝ) * Real.log (Δ + 1 : ℝ) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) (h𝒢card_ge.trans h𝒢_le)
    rw [Real.log_rpow (by linarith), Real.log_mul two_ne_zero (by positivity),
      Real.log_pow] at hlog
    exact hlog
  have hsub_log : (1 / 2 : ℝ) * Real.log ((n : ℝ) / (Δ : ℝ)) ≤
      Real.log ((n - Δ : ℝ) / (Δ : ℝ)) := by
    have hx3 : (3 : ℝ) ≤ (n : ℝ) / (Δ : ℝ) :=
      (le_div_iff₀ hΔpos).mpr (by exact_mod_cast h3Δ)
    have hsub_eq : (n : ℝ) / (Δ : ℝ) - 1 = (n - Δ : ℝ) / (Δ : ℝ) := by field_simp
    simpa [hsub_eq] using half_log_le_log_sub_one hx3
  have hlog_lhs : ((Δ : ℝ) ^ 2 / 8) * Real.log ((n : ℝ) / (Δ : ℝ)) ≤
      ((Δ : ℝ) ^ 2 / 4) * Real.log ((n - Δ : ℝ) / (Δ : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hsub_log (by positivity : 0 ≤ (Δ : ℝ) ^ 2 / 4)]
  have hlog_max_pos : 0 < Real.log (max (Δ : ℝ) 2) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))
  have hlog2_le : Real.log 2 ≤ (t : ℝ) * Real.log (max (Δ : ℝ) 2) :=
    (Real.log_le_log zero_lt_two (le_max_right _ _)).trans
      (le_mul_of_one_le_left hlog_max_pos.le (by exact_mod_cast ht1))
  have hlogΔ_le : Real.log (Δ + 1 : ℝ) ≤ 2 * Real.log (max (Δ : ℝ) 2) := by
    have hle_sq : (Δ + 1 : ℝ) ≤ (max (Δ : ℝ) 2) ^ 2 := by
      rcases le_or_gt (Δ : ℝ) 2 with hΔ2 | h2Δ
      · rw [max_eq_right hΔ2]; linarith
      · rw [max_eq_left h2Δ.le]; nlinarith
    have hlog := Real.log_le_log (by positivity) hle_sq
    rw [Real.log_pow] at hlog; push_cast at hlog; exact hlog
  have hlog_rhs : Real.log 2 + (t : ℝ) * Real.log (Δ + 1 : ℝ) ≤
      3 * (t : ℝ) * Real.log (max (Δ : ℝ) 2) := by
    linarith [mul_le_mul_of_nonneg_left hlogΔ_le (Nat.cast_nonneg t)]
  have hfinal := hlog_lhs.trans (hlog_le.trans hlog_rhs)
  rw [mul_div_assoc', div_le_iff₀ hlog_max_pos]
  linarith

/-- Randomized adaptive graph reconstruction lower bound: there exists a universal constant
`c > 0` such that any randomized adaptive algorithm of depth at most `t` reconstructing all
graphs on `V` (`3 ≤ Fintype.card V`) of maximum degree at most `Δ` (`1 ≤ Δ`) against every MIS
oracle with probability at least `1 / 2` satisfies
`c * (Δ ^ 2 * Real.log (Fintype.card V / Δ) / Real.log (max Δ 2)) ≤ t`. -/
theorem randAdaptive_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ t : ℕ) (𝒜 : PMF (MisAdaptiveStrategy V t)),
      3 ≤ Fintype.card V → 1 ≤ Δ →
      ReconstructsWithProb MisAdaptiveStrategy.eval 𝒜 Δ (1 / 2) →
      c * ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / Δ) / Real.log (max (Δ : ℝ) 2)) ≤ t := by
  refine ⟨1 / 600, by norm_num, fun V _ Δ t 𝒜 hn hΔ h𝒜 ↦ ?_⟩
  let n : ℕ := Fintype.card V
  by_cases hΔn : Δ ≤ n
  · let Δ₀ : ℕ := min Δ (n / 3)
    obtain ⟨hΔ₀_pos, hΔ₀_le, h3Δ₀, hnum_le⟩ := num_log_ratio_le_of_min_div_three hΔ hΔn hn
    have hbase := randAdaptive_lower_bound_of_three_mul V 𝒜 hn hΔ₀_pos h3Δ₀ (h𝒜.mono hΔ₀_le)
    have hlog_den_pos : 0 < Real.log (max (Δ₀ : ℝ) 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))
    have hlog_den_le : Real.log (max (Δ₀ : ℝ) 2) ≤ Real.log (max (Δ : ℝ) 2) :=
      Real.log_le_log (by positivity) (max_le_max_right 2 (by exact_mod_cast hΔ₀_le))
    have hinv_den : (Real.log (max (Δ : ℝ) 2))⁻¹ ≤ (Real.log (max (Δ₀ : ℝ) 2))⁻¹ :=
      inv_anti₀ hlog_den_pos hlog_den_le
    have hdiv₀_ge1 : (1 : ℝ) ≤ (n : ℝ) / (Δ₀ : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hΔ₀_pos)).mpr (by exact_mod_cast hΔ₀_le.trans hΔn)
    have hlog₀_nonneg : 0 ≤ Real.log ((n : ℝ) / (Δ₀ : ℝ)) := Real.log_nonneg hdiv₀_ge1
    have hfrac_le :
        (Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ : ℝ)) / Real.log (max (Δ : ℝ) 2) ≤
          25 * ((Δ₀ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ₀ : ℝ)) / Real.log (max (Δ₀ : ℝ) 2)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc
        ((Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ : ℝ))) * (Real.log (max (Δ : ℝ) 2))⁻¹ ≤
            (25 * ((Δ₀ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ₀ : ℝ)))) *
              (Real.log (max (Δ₀ : ℝ) 2))⁻¹ :=
          mul_le_mul hnum_le hinv_den (inv_nonneg.mpr (hlog_den_pos.le.trans hlog_den_le))
            (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hlog₀_nonneg))
        _ = 25 * ((Δ₀ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ₀ : ℝ)) *
              (Real.log (max (Δ₀ : ℝ) 2))⁻¹) := by ring
    linarith
  · have hnΔ : n < Δ := Nat.lt_of_not_ge hΔn
    have hlog_nonpos : Real.log ((n : ℝ) / (Δ : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast hnΔ.le))
    have hlog_den_pos : 0 < Real.log (max (Δ : ℝ) 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))
    have hlhs_nonpos :
        (1 / 600 : ℝ) *
          ((Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ : ℝ)) / Real.log (max (Δ : ℝ) 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlog_nonpos) hlog_den_pos.le)
    exact hlhs_nonpos.trans (Nat.cast_nonneg t)

/-- Specialization of `randAdaptive_lower_bound` for `2 ≤ Δ` with `Real.log Δ` in the
denominator. -/
theorem randAdaptive_lower_bound_of_two_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ t : ℕ) (𝒜 : PMF (MisAdaptiveStrategy V t)),
      3 ≤ Fintype.card V → 2 ≤ Δ →
      ReconstructsWithProb MisAdaptiveStrategy.eval 𝒜 Δ (1 / 2) →
      c * ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / Δ) / Real.log Δ) ≤ t := by
  obtain ⟨c, hc, hbound⟩ := randAdaptive_lower_bound
  refine ⟨c, hc, fun V _ Δ t 𝒜 hn hΔ h𝒜 ↦ ?_⟩
  have hmax : max (Δ : ℝ) 2 = Δ := max_eq_left (by exact_mod_cast hΔ)
  simpa [hmax] using hbound V Δ t 𝒜 hn (Nat.one_le_of_lt hΔ) h𝒜

private def liftAdaptive {V : Type*} :
    ∀ {d t : ℕ}, MisAdaptiveStrategy V d → d ≤ t → MisAdaptiveStrategy V t
  | _, _, .done G, _ => .done G
  | _ + 1, 0, .query _ _, hdt => (Nat.not_succ_le_zero _ hdt).elim
  | _ + 1, _ + 1, .query Q next, hdt =>
    .query Q fun ans ↦ liftAdaptive (next ans) (Nat.le_of_succ_le_succ hdt)

private lemma eval_liftAdaptive {V : Type*} (oracle : Finset V → Finset V) :
    ∀ {d t : ℕ} (S : MisAdaptiveStrategy V d) (hdt : d ≤ t),
      (liftAdaptive S hdt).eval oracle = S.eval oracle
  | _, _, .done _, _ => by simp [liftAdaptive]
  | _ + 1, 0, .query _ _, hdt => (Nat.not_succ_le_zero _ hdt).elim
  | _ + 1, _ + 1, .query Q next, hdt => by
    simp [liftAdaptive, eval_liftAdaptive oracle (next (oracle Q)) (Nat.le_of_succ_le_succ hdt)]

/-- Support-bounded formulation of `randAdaptive_lower_bound`: for any randomized adaptive
algorithm `𝒜` over arbitrary finite-depth adaptive strategies `Σ d : ℕ, MisAdaptiveStrategy V d`
whose support uses depth at most `t`, reconstructing all graphs of maximum degree at most `Δ`
(`1 ≤ Δ`, `3 ≤ Fintype.card V`) with probability at least `1 / 2` requires
`c * (Δ ^ 2 * Real.log (Fintype.card V / Δ) / Real.log (max Δ 2)) ≤ t`. -/
theorem randAdaptive_lower_bound_support :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type*) [Fintype V] (Δ t : ℕ) (𝒜 : PMF (Σ d : ℕ, MisAdaptiveStrategy V d)),
        (∀ S ∈ 𝒜.support, S.1 ≤ t) →
        3 ≤ Fintype.card V → 1 ≤ Δ →
        ReconstructsWithProb (fun S o ↦ S.2.eval o) 𝒜 Δ (1 / 2) →
        c * ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / Δ) /
          Real.log (max (Δ : ℝ) 2)) ≤ t := by
  obtain ⟨c, hc, hbound⟩ := randAdaptive_lower_bound
  refine ⟨c, hc, fun V _ Δ t 𝒜 h𝒜t hn hΔ h𝒜 ↦ ?_⟩
  let f : (Σ d : ℕ, MisAdaptiveStrategy V d) → MisAdaptiveStrategy V t :=
    fun S ↦ if h : S.1 ≤ t then liftAdaptive S.2 h else .done ⊥
  have hrec : ReconstructsWithProb MisAdaptiveStrategy.eval (𝒜.map f) Δ (1 / 2) := by
    rw [reconstructsWithProb_def] at h𝒜 ⊢
    intro G hG oracle horacle
    refine (h𝒜 hG oracle horacle).trans_eq ?_
    rw [reconstructProb_def, reconstructProb_def, PMF.toOuterMeasure_map_apply]
    congr 1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun S ↦ ?_
    by_cases hS : S ∈ 𝒜.support
    · have hfS : (f S).eval oracle = S.2.eval oracle := by
        dsimp only [f]
        split_ifs with h
        · exact eval_liftAdaptive oracle S.2 h
        · exact absurd (h𝒜t S hS) h
      by_cases heq : S.2.eval oracle = G <;> simp [hfS, heq]
    · classical
      have h0 : 𝒜 S = 0 := (𝒜.apply_eq_zero_iff S).mpr hS
      rw [Set.indicator_apply, Set.indicator_apply, h0, ite_self, ite_self]
  exact hbound V Δ t (𝒜.map f) hn hΔ hrec

end AdaptiveLower

/-! ### 2. Concrete Non-Vacuity and Sharpness Checks -/

section ConcreteChecks

private def listToAdaptive {V : Type*} [DecidableEq V] (ans : Finset V → Finset V)
    (rec : (Finset V → Finset V) → SimpleGraph V) :
    ∀ (qs : List (Finset V)), MisAdaptiveStrategy V qs.length
  | [] => .done (rec ans)
  | q :: qs => .query q fun a ↦ listToAdaptive (fun x ↦ if x = q then a else ans x) rec qs

private lemma eval_listToAdaptive {V : Type*} [DecidableEq V]
    (oracle : Finset V → Finset V) (rec : (Finset V → Finset V) → SimpleGraph V) :
    ∀ (qs : List (Finset V)) (ans : Finset V → Finset V),
      (listToAdaptive ans rec qs).eval oracle =
        rec (fun Q ↦ if Q ∈ qs then oracle Q else ans Q)
  | [], _ => by simp [listToAdaptive]
  | q :: qs, ans => by
    rw [listToAdaptive, MisAdaptiveStrategy.eval_query, eval_listToAdaptive oracle rec qs]
    congr 1; ext Q
    by_cases hQ : Q ∈ qs <;> by_cases hq : Q = q <;> simp [hQ, hq]

private lemma eq_bot_or_eq_top_of_fin_two (G : SimpleGraph (Fin 2)) : G = ⊥ ∨ G = ⊤ := by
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

/-- Joint non-vacuity check for `randAdaptive_lower_bound` on `Fin 4` with `Δ = 1`. -/
theorem randAdaptive_lower_bound_fin_four :
    ∃ c : ℝ, 0 < c ∧ ∃ (t : ℕ) (𝒜 : PMF (MisAdaptiveStrategy (Fin 4) t)),
      ReconstructsWithProb MisAdaptiveStrategy.eval 𝒜 1 (1 / 2) ∧
      c * ((1 : ℝ) ^ 2 * Real.log (4 / 1) / Real.log (max 1 2)) ≤ t := by
  classical
  obtain ⟨S₀, _, hS₀⟩ :=
    (exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme (V := Fin 4) 1 6).mpr
      ⟨Finset.univ.powersetCard 2, by rw [Finset.card_powersetCard]; decide,
        exists_isMisQueryScheme_powersetCard_two 1⟩
  let qs : List (Finset (Fin 4)) := S₀.queries.toList
  let Sad : MisAdaptiveStrategy (Fin 4) qs.length :=
    listToAdaptive (fun _ ↦ ∅) S₀.reconstruct qs
  have hrec : ReconstructsWithProb MisAdaptiveStrategy.eval (PMF.pure Sad) 1 (1 / 2) := by
    rw [reconstructsWithProb_def]
    intro G hG oracle horacle
    have heval : Sad.eval oracle = G := by
      dsimp only [Sad]
      rw [eval_listToAdaptive]
      have hcongr : S₀.reconstruct (fun Q ↦ if Q ∈ qs then oracle Q else ∅) = S₀.eval oracle := by
        rw [MisNonAdaptiveStrategy.eval_eq]
        congr 1; ext Q
        by_cases hQ : Q ∈ S₀.queries
        · simp [hQ, show Q ∈ qs from Finset.mem_toList.mpr hQ]
        · simp [hQ, show Q ∉ qs from fun h ↦ hQ (Finset.mem_toList.mp h)]
      exact hcongr.trans
        ((MisNonAdaptiveStrategy.reconstructsWithin_def S₀ 1).mp hS₀ hG oracle horacle)
    rw [reconstructProb_pure_of_eq heval]
    norm_num
  obtain ⟨c, hc, hbound⟩ := randAdaptive_lower_bound
  have hle := hbound (Fin 4) 1 qs.length (PMF.pure Sad) (by decide) (by decide) hrec
  exact ⟨c, hc, qs.length, PMF.pure Sad, hrec, by simpa using hle⟩

/-- Sharpness of `3 ≤ Fintype.card V` at `Fintype.card (Fin 2) = 2`: a uniform coin flip over
`{.done ⊥, .done ⊤}` reconstructs every graph on `Fin 2` of maximum degree at most `Δ` with
probability at least `1 / 2` at adaptive depth `t = 0`. -/
theorem exists_zero_query_prob_half_fin_two (Δ : ℕ) :
    ∃ 𝒜 : PMF (MisAdaptiveStrategy (Fin 2) 0),
      ReconstructsWithProb MisAdaptiveStrategy.eval 𝒜 Δ (1 / 2) := by
  classical
  let S₀ : MisAdaptiveStrategy (Fin 2) 0 := .done ⊥
  let S₁ : MisAdaptiveStrategy (Fin 2) 0 := .done ⊤
  have hne : S₀ ≠ S₁ := fun h ↦ by
    have heval : S₀.eval (fun _ ↦ ∅) = S₁.eval (fun _ ↦ ∅) := congr_arg (·.eval fun _ ↦ ∅) h
    simp only [S₀, S₁, MisAdaptiveStrategy.eval_done] at heval
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [← heval] at hadj
    simp at hadj
  let s : Finset (MisAdaptiveStrategy (Fin 2) 0) := {S₀, S₁}
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hscard : s.card = 2 := Finset.card_pair hne
  refine ⟨uniformFinsetPMF s hs, ?_⟩
  rw [reconstructsWithProb_def]
  intro G _ oracle _
  rw [reconstructProb_def, toReal_toOuterMeasure_uniformFinsetPMF s hs, hscard]
  have hmem : MisAdaptiveStrategy.done (t := 0) G ∈ s.filter (fun S ↦ S.eval oracle = G) := by
    refine Finset.mem_filter.mpr ⟨?_, MisAdaptiveStrategy.eval_done G oracle⟩
    rcases eq_bot_or_eq_top_of_fin_two G with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard_ge : (1 : ℝ) ≤ ((s.filter (fun S ↦ S.eval oracle = G)).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩
  linarith

end ConcreteChecks

end Papers.arxiv_2404_03472
