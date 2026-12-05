module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.CommonAuxGraph
public import Papers.arxiv_2410_00214.EmbedAuxGraph
public import Papers.arxiv_2410_00214.PhaseII

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2410.00214v2`

Explicit genuine-carrier counterexamples under the standing and local assumptions of
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214v2`, `isomphasetr_arxivV2.tex`), proved under
standard Lean axioms:

1. Converse direction of the auxiliary component-class equivalence (`\label{classlem}`,
   L981–984): distinct embeddings `classlemEmbedF ≠ classlemEmbedG : Fin 3 ↪ Fin 4` with
   `embedCompClass classlemEmbedF classlemEmbedG 2 2 = ∅`, and empty `(1, 2)` / `(2, 3)`
   zigzag classes despite `k = j + 1` and `1 ≤ j ≤ \binom{|U|}{2}`.
2. Floor lower bound in the embedding Phase I proof (`\label{S1part}`, L1585–1586 & L1608):
   for `erratumLogLogSeq n = \log \log n`, neither `2 \log_2 n < embedLowerSeq` nor
   `2 \log_2 n ≤ embedLowerSeq` holds eventually as `n → ∞` (witnessed along `2 ^ k` and
   `2 ^ k + 1`).
3. Overlap right-hand sides in the common-subgraph component sum identities
   (`\label{sigmaident}`, Eqs. `\label{left}`–`\label{right1}`, L2021–2043): on `U = V = Fin 4`,
   `m = 3`, the identity and `3`-cycle partial injections on `{0, 1, 2}` simultaneously falsify
   all four literal right-hand sides written in terms of `|Z(f, g)|` and `|\mathcal{Z}(f, g)|`.
4. Uniform `(d, r)`-independent prefactor equality (`\label{CARD3lem}`, L2260–2272 &
   L2571–2577): for `m(n) = \lfloor \log n \rfloor`, no single sequence `χ : ℕ → ℝ` satisfies the
   exact normalized pair-count identity simultaneously for all `0 ≤ d, r ≤ m(n)` for all large `n`.
5. Second-derivative prose expression in Appendix A (`\label{suppinfo}`, L3353): for every
   `(p, q) ∈ admissibleRegion` and `x > 0`, the expression with `\log(\pi^2)` in place of
   `\log(2\pi)` is not the derivative of `lamWDeriv p q` at `x`.

## Main declarations

- `classlemEmbedF`, `classlemEmbedG`, `erratum_classlem_converse_false_distinct`,
  `erratum_classlem_converse_false_succ`.
- `erratumLogLogSeq`, `tendsto_erratumLogLogSeq_atTop`, `tendsto_erratumLogLogSeq_div_log`,
  `erratum_embedLowerSeq_not_eventually_gt_two_logb`,
  `erratum_embedLowerSeq_not_eventually_ge_two_logb`.
- `sigmaidentIdInj`, `sigmaidentCycleInj`, `erratum_sigmaident_literal_rhs_false`.
- `erratumFloorLogSeq`, `tendsto_erratumFloorLogSeq_atTop`, `isBigO_erratumFloorLogSeq_log`,
  `erratum_card3lem_no_uniform_equality_seq`.
- `erratum_lamWDeriv2_pi_sq_not_hasDerivAt`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{classlem}` (L981–984):
  `erratum_classlem_converse_false_distinct`, `erratum_classlem_converse_false_succ`.
- `isomphasetr_arxivV2.tex` `\label{S1part}` proof (L1585–1586, L1608):
  `erratum_embedLowerSeq_not_eventually_gt_two_logb`,
  `erratum_embedLowerSeq_not_eventually_ge_two_logb`.
- `isomphasetr_arxivV2.tex` `\label{sigmaident}`, `\label{left}`–`\label{right1}` (L2021–2043):
  `erratum_sigmaident_literal_rhs_false`.
- `isomphasetr_arxivV2.tex` `\label{CARD3lem}` (L2260–2272, L2571–2577):
  `erratum_card3lem_no_uniform_equality_seq`.
- `isomphasetr_arxivV2.tex` `\label{suppinfo}` (L3353):
  `erratum_lamWDeriv2_pi_sq_not_hasDerivAt`.

## Formalization Notes

This module provides compiling genuine-carrier counterexamples accompanying the repaired
statements formalized in `EmbedAuxGraph`, `PhaseII`, `CommonAuxGraph`, `FactorialAsymptotics`,
and `LambertW`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Asymptotics
open scoped Finset Nat Topology

/-! ### 1. Converse of the embedding component-class classification -/

section ClassLemCounterexample

/-- Canonical order-preserving embedding `Fin 3 ↪ Fin 4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2`). -/
def classlemEmbedF : Fin 3 ↪ Fin 4 :=
  Fin.castLEEmb (by decide : 3 ≤ 4)

/-- Unfolding identity for `classlemEmbedF`. -/
theorem classlemEmbedF_def : classlemEmbedF = Fin.castLEEmb (by decide : 3 ≤ 4) := by
  unfold classlemEmbedF; rfl

/-- Evaluation of `classlemEmbedF`. -/
@[simp]
theorem classlemEmbedF_apply (u : Fin 3) :
    classlemEmbedF u = Fin.castLE (by decide : 3 ≤ 4) u := by
  unfold classlemEmbedF; rfl

/-- Embedding `Fin 3 ↪ Fin 4` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 3`. -/
def classlemEmbedG : Fin 3 ↪ Fin 4 :=
  ⟨![0, 1, 3], by decide⟩

/-- Unfolding identity for `classlemEmbedG`. -/
theorem classlemEmbedG_def : classlemEmbedG = ⟨![0, 1, 3], by decide⟩ := by
  unfold classlemEmbedG; rfl

/-- Evaluation of `classlemEmbedG`. -/
@[simp]
theorem classlemEmbedG_apply (u : Fin 3) : classlemEmbedG u = ![0, 1, 3] u := by
  unfold classlemEmbedG; rfl

private lemma classlemEmbed_zero_cards :
    (embedCompClass classlemEmbedF classlemEmbedG 2 2).card = 0 ∧
      (embedCompClass classlemEmbedF classlemEmbedG 2 3).card = 0 := by
  have hr : (Finset.univ.image classlemEmbedF ∩ Finset.univ.image classlemEmbedG).card = 2 := by
    decide
  have hl :
      (Finset.univ.filter fun u : Fin 3 ↦ classlemEmbedF u = classlemEmbedG u).card = 2 := by
    decide
  have h11 := card_embedCompClass_one_one_bounds classlemEmbedF classlemEmbedG hr hl
  have hsucc := sum_embedCompClass_succ_eq classlemEmbedF classlemEmbedG hr
  have hleft := sum_left_embedCompClass_eq classlemEmbedF classlemEmbedG
  have hicc : Finset.Icc 1 ((Fintype.card (Fin 3)).choose 2) = ({1, 2, 3} : Finset ℕ) := by
    decide
  have hchoose : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
  have h2choose : (2 : ℕ).choose 2 = 1 := by decide
  rw [hicc, hchoose, h2choose] at hsucc
  rw [hicc, hchoose] at hleft
  rw [h2choose] at h11
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton] at hsucc hleft
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl] at hsucc hleft
  omega

/-- Distinct embeddings `Fin 3 ↪ Fin 4` (`2 ≤ m = 3 < n = 4`) for which `1 ≤ j = k = 2 ≤ 3`
holds while `embedCompClass classlemEmbedF classlemEmbedG 2 2 = ∅`. -/
theorem erratum_classlem_converse_false_distinct :
    classlemEmbedF ≠ classlemEmbedG ∧
      1 ≤ 2 ∧ 2 ≤ (Fintype.card (Fin 3)).choose 2 ∧
      embedCompClass classlemEmbedF classlemEmbedG 2 2 = ∅ := by
  refine ⟨?_, by decide, by decide, Finset.card_eq_zero.mp classlemEmbed_zero_cards.1⟩
  intro h
  have h2 := DFunLike.congr_fun h 2
  revert h2
  decide

/-- Counterexamples to the `k = j + 1` converse direction of the embedding component-class
equivalence, both for `f = g = Fin.castLEEmb (by decide : 3 ≤ 4)` at `(j, k) = (1, 2)` and for
distinct `classlemEmbedF ≠ classlemEmbedG` at `(j, k) = (2, 3)`. -/
theorem erratum_classlem_converse_false_succ :
    1 ≤ 1 ∧ 2 = 1 + 1 ∧ 2 ≤ (Fintype.card (Fin 3)).choose 2 ∧
      embedCompClass (Fin.castLEEmb (by decide : 3 ≤ 4))
        (Fin.castLEEmb (by decide : 3 ≤ 4)) 1 2 = ∅ ∧
      embedCompClass classlemEmbedF classlemEmbedG 2 3 = ∅ := by
  refine ⟨by decide, rfl, by decide, ?_, Finset.card_eq_zero.mp classlemEmbed_zero_cards.2⟩
  rw [← classlemEmbedF_def]
  have hr : (Finset.univ.image classlemEmbedF ∩ Finset.univ.image classlemEmbedF).card = 3 := by
    decide
  have hsucc := sum_embedCompClass_succ_eq classlemEmbedF classlemEmbedF hr
  have hicc : Finset.Icc 1 ((Fintype.card (Fin 3)).choose 2) = ({1, 2, 3} : Finset ℕ) := by
    decide
  have hchoose : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
  have h3choose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hicc, hchoose, h3choose] at hsucc
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton] at hsucc
  rw [show (1 : ℕ) + 1 = 2 from rfl] at hsucc
  exact Finset.card_eq_zero.mp (by omega)

end ClassLemCounterexample

/-! ### 2. Floor lower bound on `embedLowerSeq` along `2 ^ k` and `2 ^ k + 1` -/

section EmbedLowerSeqCounterexample

/-- Slowly diverging threshold offset sequence `n ↦ \log(\log n)`. -/
noncomputable def erratumLogLogSeq (n : ℕ) : ℝ :=
  Real.log (Real.log n)

/-- Unfolding identity for `erratumLogLogSeq`. -/
theorem erratumLogLogSeq_def :
    erratumLogLogSeq = fun n : ℕ ↦ Real.log (Real.log n) := by
  unfold erratumLogLogSeq; rfl

/-- Evaluation of `erratumLogLogSeq`. -/
@[simp]
theorem erratumLogLogSeq_apply (n : ℕ) :
    erratumLogLogSeq n = Real.log (Real.log n) := by
  unfold erratumLogLogSeq; rfl

/-- `erratumLogLogSeq n = \log(\log n)` diverges to `+\infty` as `n → \infty`. -/
theorem tendsto_erratumLogLogSeq_atTop :
    Tendsto erratumLogLogSeq atTop atTop := by
  rw [erratumLogLogSeq_def]
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `erratumLogLogSeq n / \log n → 0` as `n → \infty`. -/
theorem tendsto_erratumLogLogSeq_div_log :
    Tendsto (fun n : ℕ ↦ erratumLogLogSeq n / Real.log n) atTop (𝓝 0) := by
  simp_rw [erratumLogLogSeq_apply]
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma logb_two_two_pow (k : ℕ) :
    Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  push_cast
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- The strict lower bound `2 \log_2 n < embedLowerSeq erratumLogLogSeq n` fails to hold
eventually as `n → \infty` (refuted along `n = 2 ^ k`). -/
theorem erratum_embedLowerSeq_not_eventually_gt_two_logb :
    ¬ (∀ᶠ n : ℕ in atTop,
        2 * Real.logb 2 (n : ℝ) < (embedLowerSeq erratumLogLogSeq n : ℝ)) := by
  intro hev
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hCpos : ∀ᶠ n : ℕ in atTop, 0 < erratumLogLogSeq n :=
    tendsto_erratumLogLogSeq_atTop.eventually_gt_atTop 0
  have hcomb := (hev.and (eventually_embedLowerSeq_le tendsto_erratumLogLogSeq_div_log)).and
    (hCpos.and hlog)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcomb
  let k : ℕ := N + 1
  have hkN : N ≤ 2 ^ k := le_trans (Nat.le_succ N) (Nat.le_of_lt k.lt_two_pow_self)
  obtain ⟨⟨hgt, hle⟩, hC, hL⟩ := hN (2 ^ k) hkN
  rw [logb_two_two_pow] at hgt hle
  have hnat_lt : 2 * k < embedLowerSeq erratumLogLogSeq (2 ^ k) := by
    exact_mod_cast hgt
  have hnat_le : ((2 * k + 1 : ℕ) : ℝ) ≤ (embedLowerSeq erratumLogLogSeq (2 ^ k) : ℝ) := by
    exact_mod_cast (show 2 * k + 1 ≤ embedLowerSeq erratumLogLogSeq (2 ^ k) by omega)
  have hdiv_pos : 0 < erratumLogLogSeq (2 ^ k) / Real.log ((2 ^ k : ℕ) : ℝ) :=
    div_pos hC hL
  push_cast at hnat_le
  linarith

private lemma two_mul_add_one_lt_two_pow {k : ℕ} (hk : 4 ≤ k) :
    2 * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- The non-strict lower bound `2 \log_2 n ≤ embedLowerSeq erratumLogLogSeq n` also fails to hold
eventually as `n → \infty` (refuted along `n = 2 ^ k + 1`). -/
theorem erratum_embedLowerSeq_not_eventually_ge_two_logb :
    ¬ (∀ᶠ n : ℕ in atTop,
        2 * Real.logb 2 (n : ℝ) ≤ (embedLowerSeq erratumLogLogSeq n : ℝ)) := by
  intro hev
  have htend : Tendsto (fun k : ℕ ↦ 2 ^ k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_trans (Nat.le_of_lt k.lt_two_pow_self) (Nat.le_succ _))
      tendsto_id
  have hge_k := htend.eventually hev
  have hle_k :=
    htend.eventually (eventually_embedLowerSeq_le tendsto_erratumLogLogSeq_div_log)
  have hC1_k :=
    htend.eventually (tendsto_erratumLogLogSeq_atTop.eventually_ge_atTop 1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hge_k.and hle_k).and hC1_k)
  let k : ℕ := max K 4
  have hkK : K ≤ k := le_max_left K 4
  have hk4 : 4 ≤ k := le_max_right K 4
  obtain ⟨⟨hge, hle⟩, hC1⟩ := hK k hkK
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlogb_gt : (k : ℝ) < Real.logb 2 ((2 ^ k + 1 : ℕ) : ℝ) := by
    rw [← logb_two_two_pow k]
    refine Real.logb_lt_logb one_lt_two (by positivity) ?_
    exact_mod_cast Nat.lt_succ_self (2 ^ k)
  have hnat_lt : 2 * k < embedLowerSeq erratumLogLogSeq (2 ^ k + 1) := by
    have hlt : ((2 * k : ℕ) : ℝ) < (embedLowerSeq erratumLogLogSeq (2 ^ k + 1) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hlt
  have hnat_le : ((2 * k + 1 : ℕ) : ℝ) ≤ (embedLowerSeq erratumLogLogSeq (2 ^ k + 1) : ℝ) := by
    exact_mod_cast (show 2 * k + 1 ≤ embedLowerSeq erratumLogLogSeq (2 ^ k + 1) by omega)
  have hsplit : ((2 ^ k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ k * (1 + (1 / 2 : ℝ) ^ k) := by
    push_cast
    rw [mul_add, mul_one, ← mul_pow]
    norm_num
  have h1p_pos : 0 < 1 + (1 / 2 : ℝ) ^ k := by positivity
  have hlog_diff :
      Real.log ((2 ^ k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) ^ k := by
    rw [hsplit, Real.log_mul hpow_pos.ne' h1p_pos.ne', Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos h1p_pos]
  have hlogb_diff :
      2 * Real.logb 2 ((2 ^ k + 1 : ℕ) : ℝ) - 2 * (k : ℝ) ≤
        2 / ((2 : ℝ) ^ k * Real.log 2) := by
    have hsub :
        2 * Real.logb 2 ((2 ^ k + 1 : ℕ) : ℝ) - 2 * (k : ℝ) =
          2 * (Real.log ((2 ^ k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log 2) / Real.log 2 := by
      rw [Real.logb]
      field_simp [hlog2_pos.ne']
    have hrhs : 2 * (1 / 2 : ℝ) ^ k / Real.log 2 = 2 / ((2 : ℝ) ^ k * Real.log 2) := by
      rw [one_div, inv_pow]
      field_simp [hlog2_pos.ne', hpow_pos.ne']
    rw [hsub, ← hrhs]
    exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
  have hlog_pos : 0 < Real.log ((2 ^ k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le (Nat.one_le_two_pow (n := k)))
  have hlog_upper : Real.log ((2 ^ k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hle_pow : ((2 ^ k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have hnat : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
        have := Nat.one_le_two_pow (n := k)
        rw [pow_succ]
        omega
      exact_mod_cast hnat
    calc
      Real.log ((2 ^ k + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log (by positivity) hle_pow
      _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1)
  have hC_div_ge :
      1 / (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤
        erratumLogLogSeq (2 ^ k + 1) / Real.log ((2 ^ k + 1 : ℕ) : ℝ) :=
    calc
      1 / (((k + 1 : ℕ) : ℝ) * Real.log 2)
          ≤ 1 / Real.log ((2 ^ k + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hlog_pos hlog_upper
      _ ≤ erratumLogLogSeq (2 ^ k + 1) / Real.log ((2 ^ k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hC1 hlog_pos.le
  have hexp_lt :
      2 / ((2 : ℝ) ^ k * Real.log 2) < 1 / (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ (mul_pos hpow_pos hlog2_pos) (mul_pos hk_pos hlog2_pos)]
    have hgrow : 2 * ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ k := by
      exact_mod_cast two_mul_add_one_lt_two_pow hk4
    nlinarith
  push_cast at hnat_le
  linarith

end EmbedLowerSeqCounterexample

/-! ### 3. Overlap right-hand sides in the common-subgraph component sum identities -/

section SigmaIdentCounterexample

/-- Partial injection on `Fin 4` of domain size `3` acting as the identity on `{0, 1, 2}`. -/
def sigmaidentIdInj : PartialInj (Fin 4) (Fin 4) 3 where
  toFun := ![some 0, some 1, some 2, none]
  injOn := by
    intro u₁ u₂ v h₁ h₂
    revert u₁ u₂ v h₁ h₂
    decide
  card_dom_eq := by decide

/-- Unfolding identity for `sigmaidentIdInj.toFun`. -/
theorem sigmaidentIdInj_def :
    sigmaidentIdInj.toFun = ![some 0, some 1, some 2, none] := by
  unfold sigmaidentIdInj; rfl

/-- Evaluation of `sigmaidentIdInj.toFun`. -/
@[simp]
theorem sigmaidentIdInj_toFun (u : Fin 4) :
    sigmaidentIdInj.toFun u = ![some 0, some 1, some 2, none] u := by
  unfold sigmaidentIdInj; rfl

/-- Partial injection on `Fin 4` of domain size `3` acting as the `3`-cycle `0 ↦ 1 ↦ 2 ↦ 0`
on `{0, 1, 2}`. -/
def sigmaidentCycleInj : PartialInj (Fin 4) (Fin 4) 3 where
  toFun := ![some 1, some 2, some 0, none]
  injOn := by
    intro u₁ u₂ v h₁ h₂
    revert u₁ u₂ v h₁ h₂
    decide
  card_dom_eq := by decide

/-- Unfolding identity for `sigmaidentCycleInj.toFun`. -/
theorem sigmaidentCycleInj_def :
    sigmaidentCycleInj.toFun = ![some 1, some 2, some 0, none] := by
  unfold sigmaidentCycleInj; rfl

/-- Evaluation of `sigmaidentCycleInj.toFun`. -/
@[simp]
theorem sigmaidentCycleInj_toFun (u : Fin 4) :
    sigmaidentCycleInj.toFun u = ![some 1, some 2, some 0, none] u := by
  unfold sigmaidentCycleInj; rfl

private lemma sigmaident_dom_and_ran :
    sigmaidentIdInj.dom = ({0, 1, 2} : Finset (Fin 4)) ∧
      sigmaidentCycleInj.dom = ({0, 1, 2} : Finset (Fin 4)) ∧
      sigmaidentIdInj.ran = ({0, 1, 2} : Finset (Fin 4)) ∧
      sigmaidentCycleInj.ran = ({0, 1, 2} : Finset (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u; rw [PartialInj.mem_dom_iff]; fin_cases u <;> decide
  · ext u; rw [PartialInj.mem_dom_iff]; fin_cases u <;> decide
  · ext v
    rw [PartialInj.mem_ran_iff]
    fin_cases v <;> simp [Fin.exists_fin_succ]
  · ext v
    rw [PartialInj.mem_ran_iff]
    fin_cases v <;> simp [Fin.exists_fin_succ]

private lemma mapEdge?_ne_of_eval {f g : PartialInj (Fin 4) (Fin 4) 3}
    {u v x₁ y₁ x₂ y₂ : Fin 4} (huv : u ≠ v)
    (hfu : f.toFun u = some x₁) (hfv : f.toFun v = some y₁)
    (hgu : g.toFun u = some x₂) (hgv : g.toFun v = some y₂)
    (hne : (s(x₁, y₁) : Sym2 (Fin 4)) ≠ s(x₂, y₂)) :
    f.mapEdge? (mkEdgePair huv) ≠ g.mapEdge? (mkEdgePair huv) := by
  rw [f.mapEdge?_mk huv hfu hfv, g.mapEdge?_mk huv hgu hgv]
  intro h
  exact hne (congrArg Subtype.val (Option.some.inj h))

private lemma sigmaident_agree_empty :
    agreeDomSet sigmaidentIdInj sigmaidentCycleInj = ∅ ∧
      agreeEdgeSet sigmaidentIdInj sigmaidentCycleInj = ∅ := by
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_,
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
  · obtain ⟨hud, _, hfg⟩ := mem_agreeDomSet_iff.mp hu
    rw [sigmaident_dom_and_ran.1] at hud
    fin_cases u
    · simp at hfg
    · simp at hfg
    · simp at hfg
    · exact absurd hud (by decide)
  · obtain ⟨hef, _, hfg⟩ := mem_agreeEdgeSet_iff.mp he
    rw [sigmaident_dom_and_ran.1] at hef
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa using hs
    have heq : (⟨s(u, v), hs⟩ : EdgePair (Fin 4)) = mkEdgePair huv := rfl
    rw [heq, mkEdgePair_mem_pairFinset huv] at hef
    rw [heq] at hfg
    fin_cases u <;> fin_cases v
    · exact huv rfl
    · exact mapEdge?_ne_of_eval huv rfl rfl rfl rfl (by decide) hfg
    · exact mapEdge?_ne_of_eval huv rfl rfl rfl rfl (by decide) hfg
    · exact absurd hef.2 (by decide)
    · exact mapEdge?_ne_of_eval huv rfl rfl rfl rfl (by decide) hfg
    · exact huv rfl
    · exact mapEdge?_ne_of_eval huv rfl rfl rfl rfl (by decide) hfg
    · exact absurd hef.2 (by decide)
    · exact mapEdge?_ne_of_eval huv rfl rfl rfl rfl (by decide) hfg
    · exact mapEdge?_ne_of_eval huv rfl rfl rfl rfl (by decide) hfg
    · exact huv rfl
    · exact absurd hef.2 (by decide)
    · exact absurd hef.1 (by decide)
    · exact absurd hef.1 (by decide)
    · exact absurd hef.1 (by decide)
    · exact huv rfl

/-- On `U = V = Fin 4` and `m = 3` (`2 ≤ m < n`), the distinct partial injections
`sigmaidentIdInj` and `sigmaidentCycleInj` simultaneously falsify all four literal right-hand
sides written in terms of `agreeDomSet` and `agreeEdgeSet` cardinalities. -/
theorem erratum_sigmaident_literal_rhs_false :
    sigmaidentIdInj ≠ sigmaidentCycleInj ∧
      Fintype.card (CommonLeftVerts sigmaidentIdInj sigmaidentCycleInj) ≠
        2 * (3 : ℕ).choose 2 -
          (agreeDomSet sigmaidentIdInj sigmaidentCycleInj).card.choose 2 ∧
      Fintype.card (CommonRightVerts sigmaidentIdInj sigmaidentCycleInj) ≠
        2 * (3 : ℕ).choose 2 -
          (agreeEdgeSet sigmaidentIdInj sigmaidentCycleInj).card.choose 2 ∧
      (commonLeftDegOneSet sigmaidentIdInj sigmaidentCycleInj).card ≠
        (agreeEdgeSet sigmaidentIdInj sigmaidentCycleInj).card + 2 * (3 : ℕ).choose 2 -
          2 * (agreeDomSet sigmaidentIdInj sigmaidentCycleInj).card.choose 2 ∧
      (commonRightDegOneSet sigmaidentIdInj sigmaidentCycleInj).card ≠
        (agreeEdgeSet sigmaidentIdInj sigmaidentCycleInj).card + 2 * (3 : ℕ).choose 2 -
          2 * (agreeEdgeSet sigmaidentIdInj sigmaidentCycleInj).card.choose 2 := by
  obtain ⟨hd1, hd2, hr1, hr2⟩ := sigmaident_dom_and_ran
  obtain ⟨hZ, hZZ⟩ := sigmaident_agree_empty
  have hne : sigmaidentIdInj ≠ sigmaidentCycleInj := by
    intro h
    have h0 := congrFun (congrArg PartialInj.toFun h) 0
    simp at h0
  rw [(card_commonLeftVerts_eq sigmaidentIdInj sigmaidentCycleInj).1,
    (card_commonRightVerts_eq sigmaidentIdInj sigmaidentCycleInj).1,
    (card_commonLeftDegOne_eq sigmaidentIdInj sigmaidentCycleInj).1,
    (card_commonRightDegOne_eq sigmaidentIdInj sigmaidentCycleInj).1,
    hd1, hd2, hr1, hr2, hZ, hZZ]
  exact ⟨hne, by decide, by decide, by decide, by decide⟩

end SigmaIdentCounterexample

/-! ### 4. Sequence-level refutation of a `(d, r)`-independent `χ(n)` equality factor -/

section Card3LemCounterexample

/-- Logarithmic subgraph-size sequence `m(n) = \lfloor \log n \rfloor`. -/
noncomputable def erratumFloorLogSeq (n : ℕ) : ℕ :=
  Nat.floor (Real.log n)

/-- Unfolding identity for `erratumFloorLogSeq`. -/
theorem erratumFloorLogSeq_def :
    erratumFloorLogSeq = fun n : ℕ ↦ Nat.floor (Real.log n) := by
  unfold erratumFloorLogSeq; rfl

/-- Evaluation of `erratumFloorLogSeq`. -/
@[simp]
theorem erratumFloorLogSeq_apply (n : ℕ) :
    erratumFloorLogSeq n = Nat.floor (Real.log n) := by
  unfold erratumFloorLogSeq; rfl

/-- `erratumFloorLogSeq n = \lfloor \log n \rfloor` tends to `+\infty` as `n → \infty`. -/
theorem tendsto_erratumFloorLogSeq_atTop :
    Tendsto erratumFloorLogSeq atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (b : ℝ)] with n hn
  exact Nat.le_floor hn

/-- `erratumFloorLogSeq n = O(\log n)` as `n → \infty`. -/
theorem isBigO_erratumFloorLogSeq_log :
    (fun n : ℕ ↦ (erratumFloorLogSeq n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog, one_mul,
    erratumFloorLogSeq_apply]
  exact Nat.floor_le hlog

/-- For `m(n) = \lfloor \log n \rfloor` (satisfying `m(n) → \infty` and `m(n) = O(\log n)`),
no single sequence `χ : ℕ → ℝ` satisfies the exact normalized partial-injection pair-count
identity simultaneously for all `0 ≤ d, r ≤ m(n)` for all sufficiently large `n`. -/
theorem erratum_card3lem_no_uniform_equality_seq :
    ¬ ∃ χ : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, ∀ d r : ℕ,
        d ≤ erratumFloorLogSeq n → r ≤ erratumFloorLogSeq n →
          ((partialIsoPairSet (Fin n) (Fin n) (erratumFloorLogSeq n) d r).card : ℝ) /
              (Fintype.card (PartialInj (Fin n) (Fin n) (erratumFloorLogSeq n)) : ℝ) ^ 2 =
            χ n * ((erratumFloorLogSeq n).choose d : ℝ) *
              ((erratumFloorLogSeq n).choose r : ℝ) *
              (((erratumFloorLogSeq n).descFactorial d : ℝ) *
                ((erratumFloorLogSeq n).descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) := by
  rintro ⟨χ, hχ⟩
  have hm1_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ erratumFloorLogSeq n :=
    tendsto_erratumFloorLogSeq_atTop.eventually_ge_atTop 1
  have h2m_ev : ∀ᶠ n : ℕ in atTop, 2 * erratumFloorLogSeq n < n := by
    have hdiv : Tendsto (fun n : ℕ ↦ (erratumFloorLogSeq n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
        Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
      exact (isBigO_erratumFloorLogSeq_log.trans_isLittleO hlog).tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop 1,
      hdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hlt
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_lt_iff₀ hn0] at hlt
    have hcast : ((2 * erratumFloorLogSeq n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hcast
  obtain ⟨n, ⟨hχn, hm1⟩, h2m⟩ := ((hχ.and hm1_ev).and h2m_ev).exists
  set m := erratumFloorLogSeq n
  have h00 := hχn 0 0 (Nat.zero_le m) (Nat.zero_le m)
  have h10 := hχn 1 0 hm1 (Nat.zero_le m)
  rw [card_partialIsoPairSet_div_sq (Fin n) (Fin n) (Fintype.card_fin n) (Fintype.card_fin n)
    (Nat.zero_le m) (Nat.zero_le m) h2m.le] at h00
  rw [card_partialIsoPairSet_div_sq (Fin n) (Fin n) (Fintype.card_fin n) (Fintype.card_fin n)
    hm1 (Nat.zero_le m) h2m.le] at h10
  simp only [Nat.choose_zero_right, Nat.descFactorial_zero, Nat.choose_one_right,
    Nat.descFactorial_one, Nat.cast_one, mul_one, add_zero, pow_zero, pow_one,
    div_one] at h00 h10
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoef_ne : (m : ℝ) * ((m : ℝ) / (n : ℝ)) ≠ 0 := by positivity
  have h10' : chiDR n m 1 0 * ((m : ℝ) * ((m : ℝ) / (n : ℝ))) =
      χ n * ((m : ℝ) * ((m : ℝ) / (n : ℝ))) := by
    linarith
  have hdr_eq : chiDR n m 1 0 = chiDR n m 0 0 :=
    (mul_right_cancel₀ hcoef_ne h10').trans h00.symm
  rw [chiDR_def, chiDR_def] at hdr_eq
  have hcf0_pos : 0 < chiFactor n m 0 := by
    rw [chiFactor_def]
    have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnmf : (0 : ℝ) < ((n - m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hn2mf : (0 : ℝ) < ((n + 0 - 2 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hcf_eq : chiFactor n m 1 = chiFactor n m 0 :=
    mul_right_cancel₀ hcf0_pos.ne' hdr_eq
  rw [chiFactor_def, chiFactor_def, pow_one, pow_zero, mul_one] at hcf_eq
  have hsub_succ : n + 1 - 2 * m = (n - 2 * m) + 1 := by omega
  have hsub_zero : n + 0 - 2 * m = n - 2 * m := by omega
  rw [hsub_succ, hsub_zero, Nat.factorial_succ] at hcf_eq
  have hnf_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnmf_ne : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn2mf_ne : ((n - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsucc_ne : ((n - 2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hcf_eq
  field_simp [hnf_ne, hnmf_ne, hn2mf_ne] at hcf_eq
  have hreal_eq : (n : ℝ) = ((n - 2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith [pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n - m)) : (0 : ℝ) < ((n - m)! : ℝ)) 2]
  have hnat_eq : n = n - 2 * m + 1 := Nat.cast_inj.mp hreal_eq
  omega

end Card3LemCounterexample

/-! ### 5. Second-derivative prose expression with `\log(\pi^2)` in Appendix A -/

section LamWDeriv2Counterexample

/-- For every `(p, q) ∈ admissibleRegion` and every `x > 0`, the Appendix A prose formula
writing `\log(\pi^2)` in place of `\log(2\pi)` is not the derivative of `lamWDeriv p q` at `x`. -/
theorem erratum_lamWDeriv2_pi_sq_not_hasDerivAt {p q x : ℝ}
    (hpq : (p, q) ∈ admissibleRegion) (hx : 0 < x) :
    ¬ HasDerivAt (lamWDeriv p q)
        ((2 * lam p q / x ^ 3) * (Real.log x - x + Real.log (Real.pi ^ 2) - 3 / 2)) x := by
  intro hbad
  have heq := (hasDerivAt_lamWDeriv hx).unique hbad
  rw [lamWDeriv2_def] at heq
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam p q := lam_pos hp hq
  have hpref : 2 * lam p q / x ^ 3 ≠ 0 := by positivity
  have hlin := mul_left_cancel₀ hpref heq
  have hlog_eq : Real.log (2 * Real.pi) = Real.log (Real.pi ^ 2) := by linarith
  have hlt : 2 * Real.pi < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlog_lt : Real.log (2 * Real.pi) < Real.log (Real.pi ^ 2) :=
    Real.log_lt_log (mul_pos two_pos Real.pi_pos) hlt
  linarith

end LamWDeriv2Counterexample

end Papers.arxiv_2410_00214
