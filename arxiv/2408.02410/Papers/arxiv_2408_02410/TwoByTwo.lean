module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_02410.ClassicalAndZero

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Proposer-Two-Responder ($2 \times 2$) Subgame Equilibria, ESS, SPNE $(1/2, 1/2)$, and Paradox

Complete formalization of Section "2 Proposers and 2 Responders" (`arXiv:2408.02410v1`, `main.tex`
lines 110–249) and Supplementary Information Section "2 Proposers and 2 Responders — Evolutionarily
Stable Strategy" (`supplementary.tex` lines 25–84):
- responder expected payoffs $\Pi_{R,1}(p, q)$ and $\Pi_{R,2}(p, q)$,
  marginal slope, and critical mixing probability
  $q_{\mathrm{crit}} = (2 s_1 - s_2)/(s_1 + s_2)$;
- complete classification of non-rejecting responder Nash equilibria across Scenarios 0, A, B, C,
  and D and weak dominance in Scenario C ($s_2 = 2 s_1$);
- $3 \times 3$ strategy table payoffs and Supplementary Information
  Theorem 1 proving that $p_A = (2 s_1 - s_2)/(s_1 + s_2)$ is the unique
  constrained pairwise evolutionarily stable strategy on `simplexSet 2` for $0 < s_1 \le s_2 \le
  2 s_1$;
- proposers' best-response function $f(s_2) = (s_2^2 + 4 s_2)/(5 s_2 + 2)$ under ESS responder
  play, quartic root factorization
  $s(2s - 1)(s^2 + 6s + 2) = 0$ with roots $\{0, 1/2, -3 \pm \sqrt{7}\}$, unique non-degenerate
  subgame-perfect Nash equilibrium $(s_1^*, s_2^*) = (1/2, 1/2)$ with equal payoffs $3/8$, and
  the responder coordination paradox yielding $(0, 0)$ with
  payoff $0 < 3/8$.

## Main declarations

- `Papers.arxiv_2408_02410.twoByTwoResponderPayoff`,
  `Papers.arxiv_2408_02410.twoByTwoResponderSlope`,
  `Papers.arxiv_2408_02410.twoByTwoCritProb`,
  `Papers.arxiv_2408_02410.twoByTwo_bestResponse_iff`,
  `Papers.arxiv_2408_02410.twoByTwo_subgameNash_classification`,
  `Papers.arxiv_2408_02410.twoByTwo_scenarioC_weaklyDominant`: responder best-response
  characterization and Scenarios 0/A/B/C/D classification.
- `Papers.arxiv_2408_02410.twoByTwoSubgamePayoff`,
  `Papers.arxiv_2408_02410.twoByTwo_payoffTable_entries`,
  `Papers.arxiv_2408_02410.isEvolutionarilyStableOn_twoByTwo_iff`,
  `Papers.arxiv_2408_02410.existsUnique_isEvolutionarilyStableOn_twoByTwo`: Table 1 payoffs
  and SI Theorem 1 unique pairwise ESS.
- `Papers.arxiv_2408_02410.twoByTwoProposerPayoff1`,
  `Papers.arxiv_2408_02410.twoByTwoProposerPayoff2`,
  `Papers.arxiv_2408_02410.twoByTwoBestResponse`,
  `Papers.arxiv_2408_02410.twoByTwoBestResponse_maximizes`,
  `Papers.arxiv_2408_02410.twoByTwoBestResponse_iter_eq_self_iff`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_two_two_half`,
  `Papers.arxiv_2408_02410.twoByTwo_coordination_paradox`: proposer best response, quartic
  fixed-point roots, unique non-degenerate SPNE $(1/2, 1/2)$, and coordination paradox.

## Source correspondence

Anchored to `main.tex` and `supplementary.tex`
(`arXiv:2408.02410v1`):
- `\label{eq:payoffs_R1R2}`, `\label{eq:scenarios}`:
  `twoByTwoResponderPayoff`, `twoByTwoResponderSlope`, `twoByTwoCritProb`,
  `twoByTwo_bestResponse_iff`, `twoByTwo_subgameNash_classification`,
  `twoByTwo_scenarioC_weaklyDominant`.
- `\label{table:payoffs_AB}` and SI Theorem 1: `twoByTwoSubgamePayoff`,
  `twoByTwo_payoffTable_entries`, `isEvolutionarilyStableOn_twoByTwo_iff`,
  `existsUnique_isEvolutionarilyStableOn_twoByTwo`.
- `\label{opt_prop_payoffA}`, and `\label{sec:2P2R}`:
  `twoByTwoProposerPayoff1`, `twoByTwoProposerPayoff2`, `twoByTwoBestResponse`,
  `twoByTwoBestResponse_maximizes`, `twoByTwoBestResponse_iter_eq_self_iff`,
  `isSubgamePerfectEquilibrium_two_two_half`, `twoByTwo_coordination_paradox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. Responders' Payoffs, Best Responses, and Scenarios 0, A, B, C, D -/

section TwoByTwoResponders

/-- Expected payoff $\Pi_{R,1}(p, q)$ of responder $1$ choosing proposer $1$ with probability $p$
and proposer $2$ with probability $1 - p$ against responder $2$ choosing $(q, 1 - q)$ under offers
$(s_1, s_2)$. -/
noncomputable def twoByTwoResponderPayoff (s₁ s₂ p q : ℝ) : ℝ :=
  s₁ * p * (1 - q + q / 2) + s₂ * (1 - p) * (q + (1 - q) / 2)

/-- Definitional equality for `twoByTwoResponderPayoff`. -/
theorem twoByTwoResponderPayoff_def (s₁ s₂ p q : ℝ) :
    twoByTwoResponderPayoff s₁ s₂ p q =
      s₁ * p * (1 - q + q / 2) + s₂ * (1 - p) * (q + (1 - q) / 2) := rfl

/-- Marginal slope $\partial \Pi_{R,1} / \partial p = s_1 - (s_2 + q s_1 + q s_2)/2$ in
`p`. -/
noncomputable def twoByTwoResponderSlope (s₁ s₂ q : ℝ) : ℝ :=
  s₁ - (s₂ + q * s₁ + q * s₂) / 2

/-- Definitional equality for `twoByTwoResponderSlope`. -/
theorem twoByTwoResponderSlope_def (s₁ s₂ q : ℝ) :
    twoByTwoResponderSlope s₁ s₂ q = s₁ - (s₂ + q * s₁ + q * s₂) / 2 := rfl

/-- Linear decomposition of `twoByTwoResponderPayoff` in `p`. -/
theorem twoByTwoResponderPayoff_eq_add_mul_slope (s₁ s₂ p q : ℝ) :
    twoByTwoResponderPayoff s₁ s₂ p q =
      s₂ * (q + (1 - q) / 2) + p * twoByTwoResponderSlope s₁ s₂ q := by
  rw [twoByTwoResponderPayoff_def, twoByTwoResponderSlope_def]; ring

/-- Critical responder mixing probability $q_{\mathrm{crit}} = (2 s_1 - s_2) / (s_1 + s_2)$. -/
noncomputable def twoByTwoCritProb (s₁ s₂ : ℝ) : ℝ :=
  (2 * s₁ - s₂) / (s₁ + s₂)

/-- Definitional equality for `twoByTwoCritProb`. -/
theorem twoByTwoCritProb_def (s₁ s₂ : ℝ) :
    twoByTwoCritProb s₁ s₂ = (2 * s₁ - s₂) / (s₁ + s₂) := rfl

/-- Factorization of `twoByTwoResponderSlope` around `twoByTwoCritProb s₁ s₂`. -/
theorem twoByTwoResponderSlope_eq_mul_sub {s₁ s₂ : ℝ} (hsum : s₁ + s₂ ≠ 0) (q : ℝ) :
    twoByTwoResponderSlope s₁ s₂ q = ((s₁ + s₂) / 2) * (twoByTwoCritProb s₁ s₂ - q) := by
  rw [twoByTwoResponderSlope_def, twoByTwoCritProb_def]
  field_simp [hsum]
  ring

/-- When $0 \le s_1 \le s_2 \le 2 s_1$ and $0 < s_1 + s_2$, `twoByTwoCritProb s₁ s₂ ∈ [0, 1]`. -/
theorem twoByTwoCritProb_mem_Icc {s₁ s₂ : ℝ} (_hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (h2 : s₂ ≤ 2 * s₁)
    (hsum : 0 < s₁ + s₂) : twoByTwoCritProb s₁ s₂ ∈ Set.Icc 0 1 := by
  rw [twoByTwoCritProb_def, Set.mem_Icc]
  exact ⟨div_nonneg (by linarith) hsum.le, (div_le_one hsum).mpr (by linarith)⟩

/-- When $0 < s_1$ and $s_2 < 2 s_1$, `twoByTwoCritProb s₁ s₂ ∈ (0, 1)`. -/
theorem twoByTwoCritProb_mem_Ioo {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (h2 : s₂ < 2 * s₁) :
    twoByTwoCritProb s₁ s₂ ∈ Set.Ioo 0 1 := by
  have hsum : 0 < s₁ + s₂ := by linarith
  rw [twoByTwoCritProb_def, Set.mem_Ioo]
  exact ⟨div_pos (by linarith) hsum, (div_lt_one hsum).mpr (by linarith)⟩

/-- Bridge between general `responderPayoff` on `Fin 2` and `twoByTwoResponderPayoff`. -/
theorem responderPayoff_two_two_zero (s₁ s₂ : ℝ) (x y : Fin 2 → ℝ) (hx : x ∈ simplexSet 2)
    (hy : y ∈ simplexSet 2) :
    responderPayoff ![s₁, s₂] ![x, y] 0 = twoByTwoResponderPayoff s₁ s₂ (x 0) (y 0) := by
  have hx1 : x 1 = 1 - x 0 := by
    have h := hx.2; rw [Fin.sum_univ_two] at h; linarith
  have hy1 : y 1 = 1 - y 0 := by
    have h := hy.2; rw [Fin.sum_univ_two] at h; linarith
  rw [responderPayoff_apply, Fin.sum_univ_two]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
    ext k; fin_cases k <;> simp
  have hpow : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
  have hw0 : responderWeight (![x, y] : Fin 2 → Fin 2 → ℝ) 0 0 = 1 - y 0 + y 0 / 2 := by
    rw [responderWeight_def, herase, hpow,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {1})]
    simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty, Finset.sdiff_empty,
      Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.card_singleton,
      Nat.cast_one, Finset.sdiff_self]
    ring
  have hw1 : responderWeight (![x, y] : Fin 2 → Fin 2 → ℝ) 0 1 = y 0 + (1 - y 0) / 2 := by
    rw [responderWeight_def, herase, hpow,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {1})]
    simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty, Finset.sdiff_empty,
      Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.card_singleton,
      Nat.cast_one, Finset.sdiff_self, hy1]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1, hx1, twoByTwoResponderPayoff_def]
  ring

/-- Symmetry of responder payoffs in the $2 \times 2$ game: $\Pi_{R,2}(p, q) = \Pi_{R,1}(q, p)$. -/
theorem responderPayoff_two_two_one (s₁ s₂ : ℝ) (x y : Fin 2 → ℝ) (hx : x ∈ simplexSet 2)
    (hy : y ∈ simplexSet 2) :
    responderPayoff ![s₁, s₂] ![x, y] 1 = twoByTwoResponderPayoff s₁ s₂ (y 0) (x 0) := by
  have hx1 : x 1 = 1 - x 0 := by
    have h := hx.2; rw [Fin.sum_univ_two] at h; linarith
  have hy1 : y 1 = 1 - y 0 := by
    have h := hy.2; rw [Fin.sum_univ_two] at h; linarith
  rw [responderPayoff_apply, Fin.sum_univ_two]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by
    ext k; fin_cases k <;> simp
  have hpow : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  have hw0 : responderWeight (![x, y] : Fin 2 → Fin 2 → ℝ) 1 0 = 1 - x 0 + x 0 / 2 := by
    rw [responderWeight_def, herase, hpow,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
    simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty, Finset.sdiff_empty,
      Finset.prod_singleton, Matrix.cons_val_zero, Finset.card_singleton,
      Nat.cast_one, Finset.sdiff_self]
    ring
  have hw1 : responderWeight (![x, y] : Fin 2 → Fin 2 → ℝ) 1 1 = x 0 + (1 - x 0) / 2 := by
    rw [responderWeight_def, herase, hpow,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
    simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty, Finset.sdiff_empty,
      Finset.prod_singleton, Matrix.cons_val_zero, Finset.card_singleton,
      Nat.cast_one, Finset.sdiff_self, hx1]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1, hy1, twoByTwoResponderPayoff_def]
  ring

/-- **Best-response characterization in the $2 \times 2$ responder subgame**: for $0 < s_1 + s_2$
and $p \in [0, 1]$, $p$ maximizes `twoByTwoResponderPayoff s₁ s₂ · q` on $[0, 1]$ iff:
- $q = q_{\mathrm{crit}}$ (every $p \in [0, 1]$ is optimal), or
- $q < q_{\mathrm{crit}}$ and $p = 1$, or
- $q_{\mathrm{crit}} < q$ and $p = 0$. -/
theorem twoByTwo_bestResponse_iff {s₁ s₂ p q : ℝ} (hsum : 0 < s₁ + s₂)
    (hp : p ∈ Set.Icc 0 1) :
    (∀ p' ∈ Set.Icc 0 1, twoByTwoResponderPayoff s₁ s₂ p' q ≤ twoByTwoResponderPayoff s₁ s₂ p q) ↔
      q = twoByTwoCritProb s₁ s₂ ∨
        (q < twoByTwoCritProb s₁ s₂ ∧ p = 1) ∨
        (twoByTwoCritProb s₁ s₂ < q ∧ p = 0) := by
  have hslope : ∀ r, twoByTwoResponderPayoff s₁ s₂ r q =
      s₂ * (q + (1 - q) / 2) + r * (((s₁ + s₂) / 2) * (twoByTwoCritProb s₁ s₂ - q)) := fun r ↦ by
    rw [twoByTwoResponderPayoff_eq_add_mul_slope, twoByTwoResponderSlope_eq_mul_sub hsum.ne']
  have hhalf : 0 < (s₁ + s₂) / 2 := by linarith
  rcases lt_trichotomy q (twoByTwoCritProb s₁ s₂) with hlt | heq | hgt
  · have hpos : 0 < ((s₁ + s₂) / 2) * (twoByTwoCritProb s₁ s₂ - q) :=
      mul_pos hhalf (sub_pos.mpr hlt)
    constructor
    · intro hopt
      have h1 := hopt 1 ⟨zero_le_one, le_rfl⟩
      rw [hslope 1, hslope p] at h1
      have hp1 : p = 1 := le_antisymm hp.2 (by nlinarith)
      exact Or.inr (Or.inl ⟨hlt, hp1⟩)
    · rintro (rfl | ⟨_, rfl⟩ | ⟨habs, _⟩)
      · exact (lt_irrefl _ hlt).elim
      · intro p' hp'
        rw [hslope p', hslope 1]
        nlinarith [hp'.2]
      · exact absurd habs (lt_asymm hlt)
  · constructor
    · intro _; exact Or.inl heq
    · intro _ p' _
      rw [hslope p', hslope p, heq]
      exact le_of_eq (by ring)
  · have hneg : ((s₁ + s₂) / 2) * (twoByTwoCritProb s₁ s₂ - q) < 0 :=
      mul_neg_of_pos_of_neg hhalf (sub_neg.mpr hgt)
    constructor
    · intro hopt
      have h0 := hopt 0 ⟨le_rfl, zero_le_one⟩
      rw [hslope 0, hslope p] at h0
      have hp0 : p = 0 := le_antisymm (by nlinarith) hp.1
      exact Or.inr (Or.inr ⟨hgt, hp0⟩)
    · rintro (rfl | ⟨habs, _⟩ | ⟨_, rfl⟩)
      · exact (lt_irrefl _ hgt).elim
      · exact absurd habs (lt_asymm hgt)
      · intro p' hp'
        rw [hslope p', hslope 0]
        nlinarith [hp'.1]

/-- **Complete classification of $2 \times 2$ non-rejecting responder Nash equilibria**
(`main.tex` eq. (4), Scenarios 0, A, B, C, D) for $0 \le s_1 \le s_2$:
- Scenario 0 ($s_1 = s_2 = 0$): all $(p, q) \in [0, 1]^2$;
- Scenarios A & B ($0 < s_1$ and $s_2 < 2 s_1$): $(p, q) = (q_{\mathrm{crit}}, q_{\mathrm{crit}})$,
  $(0, 1)$, or $(1, 0)$;
- Scenario C ($0 < s_1$ and $s_2 = 2 s_1$): $p = 0$ with $q \in [0, 1]$, or $q = 0$ with
  $p \in [0, 1]$;
- Scenario D ($2 s_1 < s_2$): unique Nash equilibrium $(p, q) = (0, 0)$. -/
theorem twoByTwo_subgameNash_classification {s₁ s₂ p q : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ((∀ p' ∈ Set.Icc 0 1, twoByTwoResponderPayoff s₁ s₂ p' q ≤ twoByTwoResponderPayoff s₁ s₂ p q) ∧
     (∀ q' ∈ Set.Icc 0 1, twoByTwoResponderPayoff s₁ s₂ q' p ≤ twoByTwoResponderPayoff s₁ s₂ q p)) ↔
      (s₁ = 0 ∧ s₂ = 0) ∨
      (0 < s₁ ∧ s₂ < 2 * s₁ ∧
        ((p = twoByTwoCritProb s₁ s₂ ∧ q = twoByTwoCritProb s₁ s₂) ∨
         (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) ∨
      (0 < s₁ ∧ s₂ = 2 * s₁ ∧ (p = 0 ∨ q = 0)) ∨
      (2 * s₁ < s₂ ∧ p = 0 ∧ q = 0) := by
  by_cases hs2_zero : s₂ = 0
  · have hs1_zero : s₁ = 0 := le_antisymm (hs2_zero ▸ hle) hs₁
    rw [hs1_zero, hs2_zero]
    simp only [twoByTwoResponderPayoff_def, zero_mul, zero_add, le_refl, implies_true, and_self,
      lt_irrefl, false_and, true_or]
  · have hs2_pos : 0 < s₂ := lt_of_le_of_ne (hs₁.trans hle) (Ne.symm hs2_zero)
    have hsum : 0 < s₁ + s₂ := by linarith
    rw [twoByTwo_bestResponse_iff hsum hp, twoByTwo_bestResponse_iff hsum hq]
    set qc := twoByTwoCritProb s₁ s₂
    rcases lt_trichotomy s₂ (2 * s₁) with hlt2 | heq2 | hgt2
    · have hs1_pos : 0 < s₁ := by linarith
      obtain ⟨hqc0, hqc1⟩ := twoByTwoCritProb_mem_Ioo hs1_pos hle hlt2
      constructor
      · rintro ⟨h1, h2⟩
        refine Or.inr (Or.inl ⟨hs1_pos, hlt2, ?_⟩)
        rcases h1 with rfl | ⟨hq_lt, rfl⟩ | ⟨hq_gt, rfl⟩
        · rcases h2 with hp_eq | ⟨hp_lt, _⟩ | ⟨hp_gt, _⟩
          · exact Or.inl ⟨hp_eq, rfl⟩
          · linarith
          · linarith
        · rcases h2 with hp_eq | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · linarith [hqc1, hp_eq]
          · exact absurd hq_lt (lt_asymm hqc1)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rcases h2 with hp_eq | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · linarith [hqc0, hp_eq]
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact absurd hq_gt (lt_asymm hqc0)
      · rintro (⟨_, h0⟩ | ⟨_, _, hcases⟩ | ⟨_, h0, _⟩ | ⟨hgt, _⟩)
        · exact absurd h0 hs2_pos.ne'
        · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr ⟨hqc1, rfl⟩), Or.inr (Or.inl ⟨hqc0, rfl⟩)⟩
          · exact ⟨Or.inr (Or.inl ⟨hqc0, rfl⟩), Or.inr (Or.inr ⟨hqc1, rfl⟩)⟩
        · linarith
        · linarith
    · have hs1_pos : 0 < s₁ := by linarith
      have hqc0 : qc = 0 := by simp [qc, twoByTwoCritProb_def, heq2]
      constructor
      · rintro ⟨h1, h2⟩
        refine Or.inr (Or.inr (Or.inl ⟨hs1_pos, heq2, ?_⟩))
        rw [hqc0] at h1 h2
        rcases h1 with rfl | ⟨hq_lt, _⟩ | ⟨_, rfl⟩
        · exact Or.inr rfl
        · linarith [hq.1]
        · exact Or.inl rfl
      · rintro (⟨_, h0⟩ | ⟨_, hlt, _⟩ | ⟨_, _, hpq⟩ | ⟨hgt, _⟩)
        · exact absurd h0 hs2_pos.ne'
        · linarith
        · rw [hqc0]
          rcases hpq with rfl | rfl
          · refine ⟨?_, Or.inl rfl⟩
            rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hq_pos, rfl⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hp_pos, rfl⟩)
        · linarith
    · have hqc_neg : qc < 0 := by
        rw [show qc = (2 * s₁ - s₂) / (s₁ + s₂) from rfl]
        exact div_neg_of_neg_of_pos (by linarith) hsum
      have hp_gt : qc < p := hqc_neg.trans_le hp.1
      have hq_gt : qc < q := hqc_neg.trans_le hq.1
      constructor
      · rintro ⟨h1, h2⟩
        refine Or.inr (Or.inr (Or.inr ⟨hgt2, ?_, ?_⟩))
        · rcases h1 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · linarith
          · linarith [hp.2]
          · rfl
        · rcases h2 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · linarith
          · linarith [hq.2]
          · rfl
      · rintro (⟨_, h0⟩ | ⟨_, hlt, _⟩ | ⟨_, heq, _⟩ | ⟨_, rfl, rfl⟩)
        · exact absurd h0 hs2_pos.ne'
        · linarith
        · linarith
        · exact ⟨Or.inr (Or.inr ⟨hq_gt, rfl⟩), Or.inr (Or.inr ⟨hp_gt, rfl⟩)⟩

/-- **Weak dominance in Scenario C ($s_2 = 2 s_1 > 0$)**: choosing the higher offer ($p_C = 0$)
gives payoff $\Pi_{R,1}(p, q) = s_1 (1 + q - \frac{3}{2} p q) \le s_1 (1 + q) = \Pi_{R,1}(0, q)$,
with strict inequality whenever $p > 0$ and $q > 0$. -/
theorem twoByTwo_scenarioC_weaklyDominant {s₁ : ℝ} (hs₁ : 0 < s₁) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    twoByTwoResponderPayoff s₁ (2 * s₁) p q = s₁ * (1 + q - (3 / 2) * p * q) ∧
      twoByTwoResponderPayoff s₁ (2 * s₁) p q ≤ twoByTwoResponderPayoff s₁ (2 * s₁) 0 q ∧
      (0 < p → 0 < q →
        twoByTwoResponderPayoff s₁ (2 * s₁) p q < twoByTwoResponderPayoff s₁ (2 * s₁) 0 q) := by
  have heq : twoByTwoResponderPayoff s₁ (2 * s₁) p q = s₁ * (1 + q - (3 / 2) * p * q) := by
    rw [twoByTwoResponderPayoff_def]; ring
  have heq0 : twoByTwoResponderPayoff s₁ (2 * s₁) 0 q = s₁ * (1 + q) := by
    rw [twoByTwoResponderPayoff_def]; ring
  refine ⟨heq, ?_, fun hp_pos hq_pos ↦ ?_⟩
  · rw [heq, heq0]
    have hnn : 0 ≤ (3 / 2 : ℝ) * p * q := by positivity
    nlinarith
  · rw [heq, heq0]
    have hpos : 0 < (3 / 2 : ℝ) * p * q := by positivity
    nlinarith

end TwoByTwoResponders

/-! ### 2. Table 1 Payoff Matrix and SI Theorem 1 (Unique Pairwise ESS) -/

section TwoByTwoESS

/-- Focal-opponent payoff $\Pi(x, y)$ on `Fin 2 → ℝ` for the symmetric $2 \times 2$ responder
subgame with offers $(s_1, s_2)$. -/
noncomputable def twoByTwoSubgamePayoff (s₁ s₂ : ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  responderPayoff ![s₁, s₂] ![x, y] 0

/-- Definitional equality for `twoByTwoSubgamePayoff`. -/
theorem twoByTwoSubgamePayoff_def (s₁ s₂ : ℝ) (x y : Fin 2 → ℝ) :
    twoByTwoSubgamePayoff s₁ s₂ x y = responderPayoff ![s₁, s₂] ![x, y] 0 := rfl

/-- On `simplexSet 2`, `twoByTwoSubgamePayoff s₁ s₂ x y` reduces to
`twoByTwoResponderPayoff s₁ s₂ (x 0) (y 0)`. -/
theorem twoByTwoSubgamePayoff_eq_of_mem_simplexSet {s₁ s₂ : ℝ} {x y : Fin 2 → ℝ}
    (hx : x ∈ simplexSet 2) (hy : y ∈ simplexSet 2) :
    twoByTwoSubgamePayoff s₁ s₂ x y = twoByTwoResponderPayoff s₁ s₂ (x 0) (y 0) :=
  responderPayoff_two_two_zero s₁ s₂ x y hx hy

/-- **Table 1 payoff matrix (`main.tex` Table 1)** for $s_1 = s$, $s_2 = s + \delta$
($2 s + \delta \ne 0$) across strategies $p_A = (s - \delta)/(2s + \delta)$, $p_B = 0$, and
$p_B = 1$. -/
theorem twoByTwo_payoffTable_entries {s δ : ℝ} (hden : 2 * s + δ ≠ 0) :
    let pA := (s - δ) / (2 * s + δ)
    twoByTwoResponderPayoff s (s + δ) pA pA = 3 * s * (s + δ) / (2 * (2 * s + δ)) ∧
    twoByTwoResponderPayoff s (s + δ) pA 0 =
      (3 * s * (s + δ) + 2 * δ * (δ - s)) / (2 * (2 * s + δ)) ∧
    twoByTwoResponderPayoff s (s + δ) pA 1 =
      (3 * s * (s + δ) + 2 * δ * (2 * δ + s)) / (2 * (2 * s + δ)) ∧
    twoByTwoResponderPayoff s (s + δ) 0 pA = 3 * s * (s + δ) / (2 * (2 * s + δ)) ∧
    twoByTwoResponderPayoff s (s + δ) 0 0 = (1 / 2) * (s + δ) ∧
    twoByTwoResponderPayoff s (s + δ) 0 1 = s + δ ∧
    twoByTwoResponderPayoff s (s + δ) 1 pA = 3 * s * (s + δ) / (2 * (2 * s + δ)) ∧
    twoByTwoResponderPayoff s (s + δ) 1 0 = s ∧
    twoByTwoResponderPayoff s (s + δ) 1 1 = (1 / 2) * s := by
  have hden' : s * 2 + δ ≠ 0 := by intro h; apply hden; linarith
  dsimp only [twoByTwoResponderPayoff_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> { field_simp [hden, hden']; ring }

/-- **Supplementary Information Theorem 1 exact invasion identity**: for
$s_1 = s$, $s_2 = s + \delta$ ($2s + \delta \ne 0$), and $p_A = (s - \delta)/(2s + \delta)$,
$\Pi(A, Y) - \Pi(Y, Y) = (\delta - s + \delta p + 2 p s)^2 / (2 (2s + \delta))$. -/
theorem twoByTwo_ess_invader_gap {s δ p : ℝ} (hden : 2 * s + δ ≠ 0) :
    twoByTwoResponderPayoff s (s + δ) ((s - δ) / (2 * s + δ)) p -
      twoByTwoResponderPayoff s (s + δ) p p =
      (δ - s + δ * p + 2 * p * s) ^ 2 / (2 * (2 * s + δ)) := by
  have hden' : s * 2 + δ ≠ 0 := by intro h; apply hden; linarith
  rw [twoByTwoResponderPayoff_def, twoByTwoResponderPayoff_def]
  field_simp [hden, hden']
  ring

/-- **Supplementary Information Theorem 1**: for $0 < s_1 \le s_2 \le 2 s_1$,
the symmetric mixed strategy $x_A = (p_A, 1 - p_A)$ with $p_A = (2 s_1 - s_2)/(s_1 + s_2)$ is the
**unique** constrained pairwise evolutionarily stable strategy on `simplexSet 2` for the
$2 \times 2$ responder subgame. -/
theorem isEvolutionarilyStableOn_twoByTwo_iff {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂)
    (h2 : s₂ ≤ 2 * s₁) (z : Fin 2 → ℝ) :
    GameTheory.IsEvolutionarilyStableOn (simplexSet 2) (twoByTwoSubgamePayoff s₁ s₂) z ↔
      z = ![twoByTwoCritProb s₁ s₂, 1 - twoByTwoCritProb s₁ s₂] := by
  have hsum : 0 < s₁ + s₂ := by linarith
  set pA := twoByTwoCritProb s₁ s₂
  set xA : Fin 2 → ℝ := ![pA, 1 - pA]
  have hpA_Icc := twoByTwoCritProb_mem_Icc hs₁.le hle h2 hsum
  have hxA_mem : xA ∈ simplexSet 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact hpA_Icc.1
      · dsimp only [xA]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hpA_Icc.2]
    · rw [Fin.sum_univ_two]; simp only [xA, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hxA0 : xA 0 = pA := rfl
  have hindiff : ∀ y ∈ simplexSet 2,
      twoByTwoSubgamePayoff s₁ s₂ y xA = twoByTwoSubgamePayoff s₁ s₂ xA xA := by
    intro y hy
    rw [twoByTwoSubgamePayoff_eq_of_mem_simplexSet hy hxA_mem,
      twoByTwoSubgamePayoff_eq_of_mem_simplexSet hxA_mem hxA_mem, hxA0,
      twoByTwoResponderPayoff_eq_add_mul_slope, twoByTwoResponderPayoff_eq_add_mul_slope,
      twoByTwoResponderSlope_eq_mul_sub hsum.ne', sub_self, mul_zero, mul_zero]
    ring
  have hdiag : ∀ y ∈ simplexSet 2, y ≠ xA →
      twoByTwoSubgamePayoff s₁ s₂ y y < twoByTwoSubgamePayoff s₁ s₂ xA y := by
    intro y hy hne
    rw [twoByTwoSubgamePayoff_eq_of_mem_simplexSet hy hy,
      twoByTwoSubgamePayoff_eq_of_mem_simplexSet hxA_mem hy, hxA0, ← sub_pos]
    set δ := s₂ - s₁
    have hs₂_eq : s₂ = s₁ + δ := by simp [δ]
    have h2sδ : 2 * s₁ + δ = s₁ + s₂ := by simp [δ]; ring
    have hpA_eq : pA = (s₁ - δ) / (2 * s₁ + δ) := by
      rw [h2sδ]; simp [pA, twoByTwoCritProb_def, δ]; ring
    rw [hs₂_eq, hpA_eq, twoByTwo_ess_invader_gap (by linarith)]
    have hy0_ne : y 0 ≠ pA := by
      intro hy0
      apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact hy0
      · have hy1 := hy.2; rw [Fin.sum_univ_two] at hy1
        dsimp only [xA]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    have hlin_ne : δ - s₁ + δ * y 0 + 2 * y 0 * s₁ ≠ 0 := by
      intro h0
      apply hy0_ne
      rw [hpA_eq, eq_div_iff (by linarith)]
      linarith
    exact div_pos (sq_pos_of_ne_zero hlin_ne) (by linarith)
  exact GameTheory.isEvolutionarilyStableOn_iff_eq_of_indifferent hxA_mem hindiff hdiag

/-- Existence and uniqueness of the constrained pairwise ESS on `simplexSet 2` in the
$2 \times 2$ responder subgame for $0 < s_1 \le s_2 \le 2 s_1$ (SI Theorem 1). -/
theorem existsUnique_isEvolutionarilyStableOn_twoByTwo {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hle : s₁ ≤ s₂) (h2 : s₂ ≤ 2 * s₁) :
    ∃! z : Fin 2 → ℝ, GameTheory.IsEvolutionarilyStableOn (simplexSet 2)
      (twoByTwoSubgamePayoff s₁ s₂) z :=
  ⟨![twoByTwoCritProb s₁ s₂, 1 - twoByTwoCritProb s₁ s₂],
    (isEvolutionarilyStableOn_twoByTwo_iff hs₁ hle h2 _).mpr rfl,
    fun z hz ↦ (isEvolutionarilyStableOn_twoByTwo_iff hs₁ hle h2 z).mp hz⟩

end TwoByTwoESS

/-! ### 3. Proposers' 2x2 Best Response, Quartic Roots, Unique SPNE (1/2, 1/2), and Paradox -/

section TwoByTwoProposers

/-- Expected payoff $\Pi_{P,1}(s_1, s_2) = \frac{3 s_2 (2 s_1 - s_2)(1 - s_1)}{(s_1 + s_2)^2}$
of proposer $1$ in the $2 \times 2$ game when responders play the unique ESS $p_A$. -/
noncomputable def twoByTwoProposerPayoff1 (s₁ s₂ : ℝ) : ℝ :=
  3 * s₂ * (2 * s₁ - s₂) * (1 - s₁) / (s₁ + s₂) ^ 2

/-- Definitional equality for `twoByTwoProposerPayoff1`. -/
theorem twoByTwoProposerPayoff1_def (s₁ s₂ : ℝ) :
    twoByTwoProposerPayoff1 s₁ s₂ = 3 * s₂ * (2 * s₁ - s₂) * (1 - s₁) / (s₁ + s₂) ^ 2 := rfl

/-- Expected payoff $\Pi_{P,2}(s_1, s_2) = \frac{3 s_1 (2 s_2 - s_1)(1 - s_2)}{(s_1 + s_2)^2}$
of proposer $2$ in the $2 \times 2$ game when responders play the unique ESS $p_A$. -/
noncomputable def twoByTwoProposerPayoff2 (s₁ s₂ : ℝ) : ℝ :=
  3 * s₁ * (2 * s₂ - s₁) * (1 - s₂) / (s₁ + s₂) ^ 2

/-- Definitional equality for `twoByTwoProposerPayoff2`. -/
theorem twoByTwoProposerPayoff2_def (s₁ s₂ : ℝ) :
    twoByTwoProposerPayoff2 s₁ s₂ = 3 * s₁ * (2 * s₂ - s₁) * (1 - s₂) / (s₁ + s₂) ^ 2 := rfl

/-- Bridge between general `proposerPayoff` at the ESS strategy `p_A` and
`twoByTwoProposerPayoff1` / `twoByTwoProposerPayoff2`. -/
theorem proposerPayoff_two_two_ess {s₁ s₂ : ℝ} (hsum : s₁ + s₂ ≠ 0) :
    let pA := twoByTwoCritProb s₁ s₂
    let p : Fin 2 → Fin 2 → ℝ := ![![pA, 1 - pA], ![pA, 1 - pA]]
    proposerPayoff ![s₁, s₂] p 0 = twoByTwoProposerPayoff1 s₁ s₂ ∧
      proposerPayoff ![s₁, s₂] p 1 = twoByTwoProposerPayoff2 s₁ s₂ := by
  dsimp only
  rw [proposerPayoff_apply, proposerPayoff_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoByTwoCritProb_def,
    twoByTwoProposerPayoff1_def, twoByTwoProposerPayoff2_def]
  constructor <;> { field_simp [hsum]; ring }

/-- Proposer best-response map $f(s_2) = (s_2^2 + 4 s_2)/(5 s_2 + 2)$ under Scenario A responder
play (`main.tex`, Section "Proposers' Nash Equilibrium Strategy"). -/
noncomputable def twoByTwoBestResponse (s₂ : ℝ) : ℝ :=
  (s₂ ^ 2 + 4 * s₂) / (5 * s₂ + 2)

/-- Definitional equality for `twoByTwoBestResponse`. -/
theorem twoByTwoBestResponse_def (s₂ : ℝ) :
    twoByTwoBestResponse s₂ = (s₂ ^ 2 + 4 * s₂) / (5 * s₂ + 2) := rfl

/-- For $s_2 \in (0, 1]$, the best response $f(s_2)$ lies strictly in $(s_2 / 2, 1)$ (hence in
the Scenario A interior $s_2 / 2 < f(s_2) < 2 s_2$). -/
theorem twoByTwoBestResponse_bounds {s₂ : ℝ} (hs₂0 : 0 < s₂) (hs₂1 : s₂ ≤ 1) :
    s₂ / 2 < twoByTwoBestResponse s₂ ∧ twoByTwoBestResponse s₂ < 1 ∧
      twoByTwoBestResponse s₂ < 2 * s₂ := by
  rw [twoByTwoBestResponse_def]
  have hden : 0 < 5 * s₂ + 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hden]; nlinarith
  · rw [div_lt_one hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

/-- **Exact global optimality of $f(s_2)$**: for $s_2 \in (0, 1]$ and any $s_1 \in [s_2 / 2, 1]$,
`twoByTwoProposerPayoff1 s₁ s₂ ≤ twoByTwoProposerPayoff1 (twoByTwoBestResponse s₂) s₂`, with
equality if and only if $s_1 = \mathrm{twoByTwoBestResponse}\,s_2$. -/
theorem twoByTwoBestResponse_maximizes {s₁ s₂ : ℝ} (hs₂0 : 0 < s₂) (_hs₂1 : s₂ ≤ 1)
    (hs₁_lo : s₂ / 2 ≤ s₁) :
    twoByTwoProposerPayoff1 s₁ s₂ ≤ twoByTwoProposerPayoff1 (twoByTwoBestResponse s₂) s₂ ∧
      (twoByTwoProposerPayoff1 s₁ s₂ = twoByTwoProposerPayoff1 (twoByTwoBestResponse s₂) s₂ ↔
        s₁ = twoByTwoBestResponse s₂) := by
  have hden5 : 5 * s₂ + 2 ≠ 0 := by linarith
  have hs₁s₂ : s₁ + s₂ ≠ 0 := by linarith
  have hbest_sum : twoByTwoBestResponse s₂ + s₂ ≠ 0 := by
    rw [twoByTwoBestResponse_def]; field_simp [hden5]; positivity
  have hgap :
      twoByTwoProposerPayoff1 (twoByTwoBestResponse s₂) s₂ - twoByTwoProposerPayoff1 s₁ s₂ =
        ((5 * s₂ + 2) * s₁ - (s₂ ^ 2 + 4 * s₂)) ^ 2 / (4 * (s₂ + 1) * (s₁ + s₂) ^ 2) := by
    rw [twoByTwoProposerPayoff1_def, twoByTwoProposerPayoff1_def, twoByTwoBestResponse_def]
    have hnum_ne : 6 * s₂ * (s₂ + 1) ≠ 0 := by positivity
    field_simp [hden5, hs₁s₂, hnum_ne]
    ring
  have hpos_den : 0 < 4 * (s₂ + 1) * (s₁ + s₂) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero hs₁s₂)
  refine ⟨?_, ?_⟩
  · rw [← sub_nonneg, hgap]
    exact div_nonneg (sq_nonneg _) hpos_den.le
  · rw [eq_comm, ← sub_eq_zero, hgap, div_eq_zero_iff, sq_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
    · rcases h with hlin | hden0
      · rw [twoByTwoBestResponse_def, eq_div_iff hden5]; linarith
      · exact absurd hden0 hpos_den.ne'
    · rw [h, twoByTwoBestResponse_def]; field_simp [hden5]; ring

/-- **Quartic fixed-point classification (`main.tex` line 229)**: for $s \ge 0$,
$f(f(s)) = s \iff s (2 s - 1)(s^2 + 6 s + 2) = 0$, whose real root set is
$\{0, 1/2, -3 + \sqrt{7}, -3 - \sqrt{7}\}$ with unique positive root $s = 1 / 2$. -/
theorem twoByTwoBestResponse_iter_eq_self_iff {s : ℝ} (hs : 0 ≤ s) :
    (twoByTwoBestResponse (twoByTwoBestResponse s) = s ↔
      s = 0 ∨ s = 1 / 2 ∨ s = -3 + Real.sqrt 7 ∨ s = -3 - Real.sqrt 7) ∧
    (0 < s → (twoByTwoBestResponse (twoByTwoBestResponse s) = s ↔ s = 1 / 2)) := by
  have hd1 : 5 * s + 2 ≠ 0 := by linarith
  have hd2 : 5 * s ^ 2 + 30 * s + 4 ≠ 0 := by nlinarith
  have hdiff :
      twoByTwoBestResponse (twoByTwoBestResponse s) - s =
        -12 * s * (2 * s - 1) * (s ^ 2 + 6 * s + 2) /
          ((5 * s + 2) * (5 * s ^ 2 + 30 * s + 4)) := by
    rw [twoByTwoBestResponse_def, twoByTwoBestResponse_def]
    field_simp [hd1, hd2]
    ring
  have hsqrt7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hquad : s ^ 2 + 6 * s + 2 = (s - (-3 + Real.sqrt 7)) * (s - (-3 - Real.sqrt 7)) := by
    linear_combination hsqrt7_sq
  have hroots :
      twoByTwoBestResponse (twoByTwoBestResponse s) = s ↔
        s = 0 ∨ s = 1 / 2 ∨ s = -3 + Real.sqrt 7 ∨ s = -3 - Real.sqrt 7 := by
    rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
    · rcases h with hnum | hden0
      · rw [hquad] at hnum
        have hfac : s = 0 ∨ 2 * s - 1 = 0 ∨
            s - (-3 + Real.sqrt 7) = 0 ∨ s - (-3 - Real.sqrt 7) = 0 := by
          rcases mul_eq_zero.mp hnum with h123 | h4
          · rcases mul_eq_zero.mp h123 with h12 | h3
            · rcases mul_eq_zero.mp h12 with hm12 | hs0
              · exact Or.inl (by linarith)
              · exact Or.inl hs0
            · exact Or.inr (Or.inl h3)
          · rcases mul_eq_zero.mp h4 with h4a | h4b
            · exact Or.inr (Or.inr (Or.inl h4a))
            · exact Or.inr (Or.inr (Or.inr h4b))
        rcases hfac with rfl | h2 | h3 | h4
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
        · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))
      · exfalso
        exact mul_ne_zero hd1 hd2 hden0
    · rw [hquad]
      rcases h with rfl | rfl | rfl | rfl <;> ring
  refine ⟨hroots, fun hs_pos ↦ ?_⟩
  rw [hroots]
  have hsqrt7_lt : Real.sqrt 7 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact absurd hs_pos (lt_irrefl 0)
    · rfl
    · linarith [Real.sqrt_nonneg 7]
    · linarith [Real.sqrt_nonneg 7]
  · rintro rfl; exact Or.inr (Or.inl rfl)

/-- Contingent responder strategy selecting the unique ESS $p_A$ whenever $s_{\min} < s_{\max}
< 2 s_{\min}$, choosing the higher offer with probability $1$ whenever $2 s_{\min} \le s_{\max}$
($s_{\max} > 0$), and matching distinct proposers at $(0, 0)$. -/
noncomputable def twoByTwoESSContingentStrategy (s : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  if s 0 = 0 ∧ s 1 = 0 then ![![1, 0], ![0, 1]]
  else if s 0 ≤ s 1 then
    if s 1 < 2 * s 0 then
      let pA := twoByTwoCritProb (s 0) (s 1)
      ![![pA, 1 - pA], ![pA, 1 - pA]]
    else ![![0, 1], ![0, 1]]
  else
    if s 0 < 2 * s 1 then
      let pA := twoByTwoCritProb (s 1) (s 0)
      ![![1 - pA, pA], ![1 - pA, pA]]
    else ![![1, 0], ![1, 0]]

private lemma twoByTwoESSContingentStrategy_subgameNash {s : Fin 2 → ℝ} (hs : s ∈ offerSet 2) :
    IsResponderSubgameNashWithReject s (twoByTwoESSContingentStrategy s) := by
  have hs0 := mem_offerSet_iff.mp hs 0
  have hs1 := mem_offerSet_iff.mp hs 1
  have h10_mem : (![1, 0] : Fin 2 → ℝ) ∈ simplexSet 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  have h01_mem : (![0, 1] : Fin 2 → ℝ) ∈ simplexSet 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  dsimp only [twoByTwoESSContingentStrategy]
  split_ifs with h00 hle hlt2 hgt2
  · rw [show s = 0 by ext i; fin_cases i <;> simp [h00.1, h00.2],
      isResponderSubgameNashWithReject_zero_iff, mem_responderSubStrategySet_iff]
    intro l; fin_cases l
    · exact simplexSet_subset_subSimplex 2 h10_mem
    · exact simplexSet_subset_subSimplex 2 h01_mem
  · have hs0_pos : 0 < s 0 := by linarith
    have hs1_pos : 0 < s 1 := lt_of_lt_of_le hs0_pos hle
    rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨0, hs0_pos⟩]
    set pA := twoByTwoCritProb (s 0) (s 1)
    have hpA := twoByTwoCritProb_mem_Icc hs0.1 hle hlt2.le (by linarith)
    have hp_mem : (![pA, 1 - pA] : Fin 2 → ℝ) ∈ simplexSet 2 := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hpA.1
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hpA.2]
      · rw [Fin.sum_univ_two]; simp
    have hs_eq : (![s 0, s 1] : Fin 2 → ℝ) = s := by ext i; fin_cases i <;> rfl
    rw [← hs_eq, isResponderSubgameNash_iff]
    refine ⟨fun l ↦ by fin_cases l <;> exact hp_mem, fun l q hq ↦ ?_⟩
    have hclass := (twoByTwo_subgameNash_classification hs0.1 hle hpA hpA).mpr
      (Or.inr (Or.inl ⟨hs0_pos, hlt2, Or.inl ⟨rfl, rfl⟩⟩))
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Function.update ![![pA, 1 - pA], ![pA, 1 - pA]] 0 q = ![q, ![pA, 1 - pA]] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        responderPayoff_two_two_zero _ _ q _ hq hp_mem,
        responderPayoff_two_two_zero _ _ _ _ hp_mem hp_mem]
      exact hclass.1 (q 0)
        ⟨hq.1 0, apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex 2 hq) 0⟩
    · rw [show Function.update ![![pA, 1 - pA], ![pA, 1 - pA]] 1 q = ![![pA, 1 - pA], q] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        responderPayoff_two_two_one _ _ _ q hp_mem hq,
        responderPayoff_two_two_one _ _ _ _ hp_mem hp_mem]
      exact hclass.2 (q 0)
        ⟨hq.1 0, apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex 2 hq) 0⟩
  · have hs1_pos : 0 < s 1 := by
      by_contra h10
      have hs1_eq : s 1 = 0 := le_antisymm (not_lt.mp h10) hs1.1
      have hs0_eq : s 0 = 0 := le_antisymm (hs1_eq ▸ hle) hs0.1
      exact h00 ⟨hs0_eq, hs1_eq⟩
    rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨1, hs1_pos⟩]
    have hs_eq : (![s 0, s 1] : Fin 2 → ℝ) = s := by ext i; fin_cases i <;> rfl
    rw [← hs_eq, isResponderSubgameNash_iff]
    refine ⟨fun l ↦ by fin_cases l <;> exact h01_mem, fun l q hq ↦ ?_⟩
    have h0Icc : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hclass : (∀ p' ∈ Set.Icc 0 1,
        twoByTwoResponderPayoff (s 0) (s 1) p' 0 ≤ twoByTwoResponderPayoff (s 0) (s 1) 0 0) ∧
        (∀ q' ∈ Set.Icc 0 1,
        twoByTwoResponderPayoff (s 0) (s 1) q' 0 ≤ twoByTwoResponderPayoff (s 0) (s 1) 0 0) := by
      rcases eq_or_lt_of_le (not_lt.mp hlt2) with heq2 | hstrict2
      · exact (twoByTwo_subgameNash_classification hs0.1 hle h0Icc h0Icc).mpr
          (Or.inr (Or.inr (Or.inl ⟨by linarith, heq2.symm, Or.inl rfl⟩)))
      · exact (twoByTwo_subgameNash_classification hs0.1 hle h0Icc h0Icc).mpr
          (Or.inr (Or.inr (Or.inr ⟨hstrict2, rfl, rfl⟩)))
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Function.update ![![0, 1], ![0, 1]] 0 q = ![q, ![0, 1]] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        responderPayoff_two_two_zero _ _ q _ hq h01_mem,
        responderPayoff_two_two_zero _ _ _ _ h01_mem h01_mem]
      exact hclass.1 (q 0)
        ⟨hq.1 0, apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex 2 hq) 0⟩
    · rw [show Function.update ![![0, 1], ![0, 1]] 1 q = ![![0, 1], q] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        responderPayoff_two_two_one _ _ _ q h01_mem hq,
        responderPayoff_two_two_one _ _ _ _ h01_mem h01_mem]
      exact hclass.2 (q 0)
        ⟨hq.1 0, apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex 2 hq) 0⟩
  · have hlt : s 1 < s 0 := not_le.mp hle
    have hs1_pos : 0 < s 1 := by linarith
    have hs0_pos : 0 < s 0 := hs1_pos.trans hlt
    rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨0, hs0_pos⟩]
    set pA := twoByTwoCritProb (s 1) (s 0)
    have hpA := twoByTwoCritProb_mem_Icc hs1.1 hlt.le hgt2.le (by linarith)
    have hp_mem : (![1 - pA, pA] : Fin 2 → ℝ) ∈ simplexSet 2 := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · simp only [Matrix.cons_val_zero]; linarith [hpA.2]
        · exact hpA.1
      · rw [Fin.sum_univ_two]; simp
    have hs_eq : (![s 0, s 1] : Fin 2 → ℝ) = s := by ext i; fin_cases i <;> rfl
    have hswap_pay (a b : Fin 2 → ℝ) (ha : a ∈ simplexSet 2) (hb : b ∈ simplexSet 2) :
        responderPayoff ![s 0, s 1] ![a, b] 0 =
          twoByTwoResponderPayoff (s 1) (s 0) (1 - a 0) (1 - b 0) := by
      rw [responderPayoff_two_two_zero _ _ a b ha hb, twoByTwoResponderPayoff_def,
        twoByTwoResponderPayoff_def]
      ring
    have hswap_pay1 (a b : Fin 2 → ℝ) (ha : a ∈ simplexSet 2) (hb : b ∈ simplexSet 2) :
        responderPayoff ![s 0, s 1] ![a, b] 1 =
          twoByTwoResponderPayoff (s 1) (s 0) (1 - b 0) (1 - a 0) := by
      rw [responderPayoff_two_two_one _ _ a b ha hb, twoByTwoResponderPayoff_def,
        twoByTwoResponderPayoff_def]
      ring
    rw [← hs_eq, isResponderSubgameNash_iff]
    refine ⟨fun l ↦ by fin_cases l <;> exact hp_mem, fun l q hq ↦ ?_⟩
    have hclass := (twoByTwo_subgameNash_classification hs1.1 hlt.le hpA hpA).mpr
      (Or.inr (Or.inl ⟨hs1_pos, hgt2, Or.inl ⟨rfl, rfl⟩⟩))
    have hq_comp : 1 - q 0 ∈ Set.Icc 0 1 :=
      ⟨sub_nonneg.mpr (apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex 2 hq) 0),
       by linarith [hq.1 0]⟩
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Function.update ![![1 - pA, pA], ![1 - pA, pA]] 0 q = ![q, ![1 - pA, pA]] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        hswap_pay q _ hq hp_mem, hswap_pay _ _ hp_mem hp_mem]
      have h10 : 1 - (![1 - pA, pA] : Fin 2 → ℝ) 0 = pA := by simp
      rw [h10]
      exact hclass.1 (1 - q 0) hq_comp
    · rw [show Function.update ![![1 - pA, pA], ![1 - pA, pA]] 1 q = ![![1 - pA, pA], q] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        hswap_pay1 _ q hp_mem hq, hswap_pay1 _ _ hp_mem hp_mem]
      have h10 : 1 - (![1 - pA, pA] : Fin 2 → ℝ) 0 = pA := by simp
      rw [h10]
      exact hclass.2 (1 - q 0) hq_comp
  · have hlt : s 1 < s 0 := not_le.mp hle
    have hs0_pos : 0 < s 0 := by linarith
    rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨0, hs0_pos⟩]
    have hs_eq : (![s 0, s 1] : Fin 2 → ℝ) = s := by ext i; fin_cases i <;> rfl
    have hswap_pay (a b : Fin 2 → ℝ) (ha : a ∈ simplexSet 2) (hb : b ∈ simplexSet 2) :
        responderPayoff ![s 0, s 1] ![a, b] 0 =
          twoByTwoResponderPayoff (s 1) (s 0) (1 - a 0) (1 - b 0) := by
      rw [responderPayoff_two_two_zero _ _ a b ha hb, twoByTwoResponderPayoff_def,
        twoByTwoResponderPayoff_def]
      ring
    have hswap_pay1 (a b : Fin 2 → ℝ) (ha : a ∈ simplexSet 2) (hb : b ∈ simplexSet 2) :
        responderPayoff ![s 0, s 1] ![a, b] 1 =
          twoByTwoResponderPayoff (s 1) (s 0) (1 - b 0) (1 - a 0) := by
      rw [responderPayoff_two_two_one _ _ a b ha hb, twoByTwoResponderPayoff_def,
        twoByTwoResponderPayoff_def]
      ring
    rw [← hs_eq, isResponderSubgameNash_iff]
    refine ⟨fun l ↦ by fin_cases l <;> exact h10_mem, fun l q hq ↦ ?_⟩
    have h0Icc : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hclass : (∀ p' ∈ Set.Icc 0 1,
        twoByTwoResponderPayoff (s 1) (s 0) p' 0 ≤ twoByTwoResponderPayoff (s 1) (s 0) 0 0) ∧
        (∀ q' ∈ Set.Icc 0 1,
        twoByTwoResponderPayoff (s 1) (s 0) q' 0 ≤ twoByTwoResponderPayoff (s 1) (s 0) 0 0) := by
      rcases eq_or_lt_of_le (not_lt.mp hgt2) with heq2 | hstrict2
      · exact (twoByTwo_subgameNash_classification hs1.1 hlt.le h0Icc h0Icc).mpr
          (Or.inr (Or.inr (Or.inl ⟨by linarith, heq2.symm, Or.inl rfl⟩)))
      · exact (twoByTwo_subgameNash_classification hs1.1 hlt.le h0Icc h0Icc).mpr
          (Or.inr (Or.inr (Or.inr ⟨hstrict2, rfl, rfl⟩)))
    have hq_comp : 1 - q 0 ∈ Set.Icc 0 1 :=
      ⟨sub_nonneg.mpr (apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex 2 hq) 0),
       by linarith [hq.1 0]⟩
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Function.update ![![1, 0], ![1, 0]] 0 q = ![q, ![1, 0]] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        hswap_pay q _ hq h10_mem, hswap_pay _ _ h10_mem h10_mem]
      have h10 : 1 - (![1, 0] : Fin 2 → ℝ) 0 = 0 := by simp
      rw [h10]
      exact hclass.1 (1 - q 0) hq_comp
    · rw [show Function.update ![![1, 0], ![1, 0]] 1 q = ![![1, 0], q] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
        hswap_pay1 _ q h10_mem hq, hswap_pay1 _ _ h10_mem h10_mem]
      have h10 : 1 - (![1, 0] : Fin 2 → ℝ) 0 = 0 := by simp
      rw [h10]
      exact hclass.2 (1 - q 0) hq_comp

/-- **Unique non-degenerate SPNE $(1/2, 1/2)$ in the $2 \times 2$ MPMR UG**: under the ESS
contingent responder strategy `twoByTwoESSContingentStrategy`, `![1/2, 1/2]` is a subgame-perfect
Nash equilibrium yielding equal expected payoffs $3 / 8$ to all four players. -/
theorem isSubgamePerfectEquilibrium_two_two_half :
    IsSubgamePerfectEquilibrium ![(1 / 2 : ℝ), 1 / 2] twoByTwoESSContingentStrategy ∧
      (∀ i : Fin 2, proposerPayoff ![(1 / 2 : ℝ), 1 / 2]
        (twoByTwoESSContingentStrategy ![(1 / 2 : ℝ), 1 / 2]) i = 3 / 8) ∧
      (∀ l : Fin 2, responderPayoff ![(1 / 2 : ℝ), 1 / 2]
        (twoByTwoESSContingentStrategy ![(1 / 2 : ℝ), 1 / 2]) l = 3 / 8) := by
  have hs_half : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ offerSet 2 := by
    rw [mem_offerSet_iff]; intro i; fin_cases i <;> norm_num
  have hhalf_strat :
      twoByTwoESSContingentStrategy ![(1 / 2 : ℝ), 1 / 2] =
        ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    simp only [twoByTwoESSContingentStrategy, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoByTwoCritProb_def]
    split_ifs <;> try linarith
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hpay_p : ∀ i : Fin 2, proposerPayoff ![(1 / 2 : ℝ), 1 / 2]
      (twoByTwoESSContingentStrategy ![(1 / 2 : ℝ), 1 / 2]) i = 3 / 8 := by
    intro i; rw [hhalf_strat, proposerPayoff_apply, Fin.prod_univ_two]
    fin_cases i <;> norm_num
  have hpay_r : ∀ l : Fin 2, responderPayoff ![(1 / 2 : ℝ), 1 / 2]
      (twoByTwoESSContingentStrategy ![(1 / 2 : ℝ), 1 / 2]) l = 3 / 8 := by
    intro l
    have hm : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ simplexSet 2 := by
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      rw [Fin.sum_univ_two]; norm_num
    rw [hhalf_strat]
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [responderPayoff_two_two_zero _ _ _ _ hm hm, twoByTwoResponderPayoff_def]; norm_num
    · rw [responderPayoff_two_two_one _ _ _ _ hm hm, twoByTwoResponderPayoff_def]; norm_num
  refine ⟨isSubgamePerfectEquilibrium_iff.mpr
    ⟨fun s' hs' ↦ twoByTwoESSContingentStrategy_subgameNash hs', hs_half, fun i x hx ↦ ?_⟩,
    hpay_p, hpay_r⟩
  rw [hpay_p i]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hupd : Function.update ![(1 / 2 : ℝ), 1 / 2] 0 x = ![x, 1 / 2] := by
      ext j; fin_cases j <;> rfl
    rw [hupd]
    dsimp only [twoByTwoESSContingentStrategy]
    split_ifs with h00 hle hlt2 hgt2
    · simp at h00
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle hlt2 ⊢
      have hpe := (proposerPayoff_two_two_ess (s₁ := x) (s₂ := 1 / 2) (by linarith)).1
      rw [hpe]
      exact (twoByTwoBestResponse_maximizes (s₁ := x) (s₂ := 1 / 2) (by norm_num) (by norm_num)
        (by linarith [hlt2])).1.trans_eq (by
          rw [twoByTwoBestResponse_def, twoByTwoProposerPayoff1_def]; norm_num)
    · rw [proposerPayoff_apply, Fin.prod_univ_two]; norm_num
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle hgt2 ⊢
      have hpe := (proposerPayoff_two_two_ess (s₁ := 1 / 2) (s₂ := x) (by linarith)).2
      have hswap : proposerPayoff ![x, 1 / 2]
          ![![1 - twoByTwoCritProb (1 / 2) x, twoByTwoCritProb (1 / 2) x],
            ![1 - twoByTwoCritProb (1 / 2) x, twoByTwoCritProb (1 / 2) x]] 0 =
          proposerPayoff ![1 / 2, x]
          ![![twoByTwoCritProb (1 / 2) x, 1 - twoByTwoCritProb (1 / 2) x],
            ![twoByTwoCritProb (1 / 2) x, 1 - twoByTwoCritProb (1 / 2) x]] 1 := by
        rw [proposerPayoff_apply, proposerPayoff_apply, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hswap, hpe]
      have heq12 : twoByTwoProposerPayoff2 (1 / 2) x = twoByTwoProposerPayoff1 x (1 / 2) := by
        rw [twoByTwoProposerPayoff2_def, twoByTwoProposerPayoff1_def]; ring
      rw [heq12]
      exact (twoByTwoBestResponse_maximizes (s₁ := x) (s₂ := 1 / 2) (by norm_num) (by norm_num)
        (by linarith)).1.trans_eq (by
          rw [twoByTwoBestResponse_def, twoByTwoProposerPayoff1_def]; norm_num)
    · rw [proposerPayoff_apply, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgt2 ⊢
      nlinarith [hx.1]
  · have hupd : Function.update ![(1 / 2 : ℝ), 1 / 2] 1 x = ![1 / 2, x] := by
      ext j; fin_cases j <;> rfl
    rw [hupd]
    dsimp only [twoByTwoESSContingentStrategy]
    split_ifs with h00 hle hlt2 hgt2
    · simp at h00
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle hlt2 ⊢
      have hpe := (proposerPayoff_two_two_ess (s₁ := 1 / 2) (s₂ := x) (by linarith)).2
      have heq12 : twoByTwoProposerPayoff2 (1 / 2) x = twoByTwoProposerPayoff1 x (1 / 2) := by
        rw [twoByTwoProposerPayoff2_def, twoByTwoProposerPayoff1_def]; ring
      rw [hpe, heq12]
      exact (twoByTwoBestResponse_maximizes (s₁ := x) (s₂ := 1 / 2) (by norm_num) (by norm_num)
        (by linarith)).1.trans_eq (by
          rw [twoByTwoBestResponse_def, twoByTwoProposerPayoff1_def]; norm_num)
    · rw [proposerPayoff_apply, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt2 ⊢
      nlinarith [hx.1]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle hgt2 ⊢
      have hpe := (proposerPayoff_two_two_ess (s₁ := x) (s₂ := 1 / 2) (by linarith)).1
      have hswap : proposerPayoff ![1 / 2, x]
          ![![1 - twoByTwoCritProb x (1 / 2), twoByTwoCritProb x (1 / 2)],
            ![1 - twoByTwoCritProb x (1 / 2), twoByTwoCritProb x (1 / 2)]] 1 =
          proposerPayoff ![x, 1 / 2]
          ![![twoByTwoCritProb x (1 / 2), 1 - twoByTwoCritProb x (1 / 2)],
            ![twoByTwoCritProb x (1 / 2), 1 - twoByTwoCritProb x (1 / 2)]] 0 := by
        rw [proposerPayoff_apply, proposerPayoff_apply, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hswap, hpe]
      exact (twoByTwoBestResponse_maximizes (s₁ := x) (s₂ := 1 / 2) (by norm_num) (by norm_num)
        (by linarith [hgt2])).1.trans_eq (by
          rw [twoByTwoBestResponse_def, twoByTwoProposerPayoff1_def]; norm_num)
    · rw [proposerPayoff_apply, Fin.prod_univ_two]; norm_num

/-- **Responder coordination paradox (`main.tex` eq. (8))**: if responders coordinate to assign
distinct proposers (`![![1, 0], ![0, 1]]`), proposer payoffs become $1 - s_1$ and $1 - s_2$, so
the unique proposer Nash equilibrium is $(0, 0)$ with responder payoff $0 < 3 / 8$. -/
theorem twoByTwo_coordination_paradox {s : Fin 2 → ℝ} (hs : s ∈ offerSet 2) :
    let σ_coord : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun _ ↦ ![![1, 0], ![0, 1]]
    (∀ s', proposerPayoff s' (σ_coord s') 0 = 1 - s' 0 ∧
      proposerPayoff s' (σ_coord s') 1 = 1 - s' 1) ∧
    (GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
      (fun i s' ↦ proposerPayoff s' (σ_coord s') i) s ↔ s = 0) ∧
    (s = 0 → ∀ l : Fin 2, responderPayoff s (σ_coord s) l = 0) := by
  intro σ_coord
  have hpay : ∀ s', proposerPayoff s' (σ_coord s') 0 = 1 - s' 0 ∧
      proposerPayoff s' (σ_coord s') 1 = 1 - s' 1 := fun s' ↦ by
    rw [proposerPayoff_apply, proposerPayoff_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [σ_coord, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  refine ⟨hpay, ?_, fun h0 l ↦ by subst h0; exact responderPayoff_zero _ l⟩
  rw [GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨_, hopt⟩
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]
    · have h0 := hopt 0 0 ⟨le_rfl, zero_le_one⟩
      rw [(hpay _).1, (hpay s).1, Function.update_self] at h0
      have hs0 := (mem_offerSet_iff.mp hs 0).1
      linarith
    · have h1 := hopt 1 0 ⟨le_rfl, zero_le_one⟩
      rw [(hpay _).2, (hpay s).2, Function.update_self] at h1
      have hs1 := (mem_offerSet_iff.mp hs 1).1
      linarith
  · rintro rfl
    refine ⟨fun i ↦ by simp, fun i x hx ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [(hpay _).1, (hpay 0).1, Function.update_self]
      simp only [Pi.zero_apply, sub_zero, tsub_le_iff_right, le_add_iff_nonneg_right]
      exact hx.1
    · rw [(hpay _).2, (hpay 0).2, Function.update_self]
      simp only [Pi.zero_apply, sub_zero, tsub_le_iff_right, le_add_iff_nonneg_right]
      exact hx.1

end TwoByTwoProposers

end Papers.arxiv_2408_02410
