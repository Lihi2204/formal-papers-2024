module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19249.BinomialBounds
public import Papers.arxiv_2412_19249.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Lower Bound for N-Static Filters

This module formalizes Section 3 (`sec:N-static filter lower bound`, `main.tex:322-492`) of
Agarwala and Even (`arXiv:2412.19249`):

- **Theorem `thm:static filter`** (`main.tex:335-345`): exact counting inequality relating
  `2 ^ F.space`, partial binomial sums up to `⌊α * n * epsNeg⌋`, and
  `(1 - 1 / α - pFail) * C(u, n)`.
- **Corollary `coro:pfp=0`, Part 1** (`eq:log u choose n`, `main.tex:457-465`): explicit lower
  bound `F.space ≥ (1 - epsNeg - 1 / n) * log₂ C(u, n) - 4 * n` for `u ≥ 2 * n`,
  `epsNeg ≤ 1 - 1 / n`, and `pFail ≤ 1 / (1 + n * epsNeg) - 2 ^ (-n)` (covering `epsNeg = 0`
  as well as `epsNeg > 0`).
- **Corollary `coro:pfp=0`, Part 2** (`eq:space N-filter`, `main.tex:466-471`):
  - A concrete compiling counterexample (`coro_asymptotic_counterexample`) showing that under
    only `u ≥ 2 * n` and `epsNeg = 0` (at `u = 2 * n`, `pFail = 1 - 2 ^ (-n)`), there exists an
    N-static filter with `F.space = n + 1`, asymptotically `(1 / 2) * log₂ C(2 * n, n)` rather
    than `(1 - o(1)) * log₂ C(u, n)`.
  - The sharp repair (`nStaticFilter_space_asymptotic`): adding the regime `u / n → ∞`
    yields `F.space ≥ (1 - δ) * log₂ C(u, n)` eventually for every `δ > 0`.

## Main results

* `Papers.arxiv_2412_19249.nStaticFilter_space_ineq`: Theorem `thm:static filter`.
* `Papers.arxiv_2412_19249.nStaticFilter_space_lower_bound`: Corollary `coro:pfp=0` (Part 1).
* `Papers.arxiv_2412_19249.coro_asymptotic_counterexample`: counterexample to the literal
  asymptotic clause of Corollary `coro:pfp=0` at `u = 2 * n`.
* `Papers.arxiv_2412_19249.nStaticFilter_space_asymptotic`: sharp repaired asymptotic clause
  of Corollary `coro:pfp=0` when `u / n → ∞`.
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib

/-- The set of false negatives of static filter `F` on dataset `S` under randomness `r`
(`main.tex:351`). -/
def StaticFilter.falseNegatives {u : ℕ} (F : StaticFilter u)
    (r : BitString F.randLen) (S : Finset (Fin u)) : Finset (Fin u) :=
  S.filter fun x ↦ F.query r (F.init r S) x = false

/-- Cardinality of subsets of `Fin u` of size at most `K` equals the partial binomial sum. -/
private theorem card_powerset_card_le (u K : ℕ) :
    ((Finset.univ : Finset (Fin u)).powerset.filter (fun T ↦ T.card ≤ K)).card =
      ∑ k ∈ Finset.range (K + 1), u.choose k := by
  have heq :
      (Finset.univ : Finset (Fin u)).powerset.filter (fun T ↦ T.card ≤ K) =
        (Finset.range (K + 1)).biUnion
          (fun k ↦ (Finset.univ : Finset (Fin u)).powersetCard k) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    constructor
    · intro hT
      exact ⟨T.card, hT, rfl⟩
    · rintro ⟨k, hk, hTk⟩
      omega
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hTi hTj
    rw [Finset.mem_powersetCard] at hTi hTj
    exact hij (hTi.2.symm.trans hTj.2)

/-- Theorem `thm:static filter` (`main.tex:335-345`): for every N-static filter
`F ∈ F_static(u, n, pFail, epsNeg)` and every `α > 1`,
`(1 - 1 / α - pFail) * C(u, n) ≤ 2 ^ F.space * ∑_{0 ≤ k ≤ α n epsNeg} C(u, k)`. -/
theorem nStaticFilter_space_ineq {u n : ℕ} {pFail epsNeg α : ℝ} {F : StaticFilter u}
    (hF : F.IsNStatic n pFail epsNeg) (hα : 1 < α) :
    (1 - 1 / α - pFail) * (u.choose n : ℝ) ≤
      (2 : ℝ) ^ F.space *
        ∑ k ∈ Finset.range (⌊α * (n : ℝ) * epsNeg⌋₊ + 1), (u.choose k : ℝ) := by
  classical
  have hα_pos : 0 < α := by linarith
  by_cases hnu : n ≤ u
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h1 : (1 - 1 / α - pFail) ≤ 1 := by
        have hinv : 0 < 1 / α := div_pos zero_lt_one hα_pos
        linarith [hF.pFail_nonneg]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ F.space := one_le_pow₀ (by norm_num)
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_mul,
        Nat.floor_zero, zero_add, Finset.sum_range_one]
      linarith
    · set Sets : Finset (Finset (Fin u)) := (Finset.univ : Finset (Fin u)).powersetCard n
      set good : BitString F.randLen → Finset (Fin u) → Prop :=
        fun r S ↦ F.init r S ≠ none ∧ ((F.falseNegatives r S).card : ℝ) ≤ α * (n : ℝ) * epsNeg
      -- Step 1: For every S ∈ Sets, Pr_r[good r S] ≥ 1 - 1/α - pFail
      have hgood_prob : ∀ S ∈ Sets, 1 - 1 / α - pFail ≤ unifProb (fun r ↦ good r S) := by
        intro S hS_mem
        have hS_card : S.card = n := (Finset.mem_powersetCard.mp hS_mem).2
        have hS_le : S.card ≤ n := hS_card.le
        set NonFail : Finset (BitString F.randLen) :=
          Finset.univ.filter (fun r ↦ F.init r S ≠ none)
        set Bad : Finset (BitString F.randLen) :=
          NonFail.filter (fun r ↦ α * (n : ℝ) * epsNeg < ((F.falseNegatives r S).card : ℝ))
        set GoodR : Finset (BitString F.randLen) :=
          NonFail.filter (fun r ↦ ((F.falseNegatives r S).card : ℝ) ≤ α * (n : ℝ) * epsNeg)
        have hpowL_pos : (0 : ℝ) < (2 : ℝ) ^ F.randLen := by positivity
        -- Linearity of expectation over non-fail executions
        have hexp :
            ∑ r ∈ NonFail, ((F.falseNegatives r S).card : ℝ) ≤
              (n : ℝ) * epsNeg * (NonFail.card : ℝ) := by
          have hswap :
              ∑ r ∈ NonFail, ((F.falseNegatives r S).card : ℝ) =
                ∑ x ∈ S,
                  ((NonFail.filter (fun r ↦ F.query r (F.init r S) x = false)).card : ℝ) := by
            have h1 : ∀ r ∈ NonFail, ((F.falseNegatives r S).card : ℝ) =
                ∑ x ∈ S, if F.query r (F.init r S) x = false then (1 : ℝ) else 0 := by
              intro r _
              rw [StaticFilter.falseNegatives, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              split_ifs <;> simp
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs <;> simp
          rw [hswap]
          have hterm : ∀ x ∈ S,
              ((NonFail.filter (fun r ↦ F.query r (F.init r S) x = false)).card : ℝ) ≤
                epsNeg * (NonFail.card : ℝ) := by
            intro x hx
            have hsnd := hF.soundness_mul hS_le hx
            rw [unifProb_eq_card_div, unifProb_eq_card_div] at hsnd
            have hfilt :
                NonFail.filter (fun r ↦ F.query r (F.init r S) x = false) =
                  Finset.univ.filter
                    (fun r ↦ F.query r (F.init r S) x = false ∧ F.init r S ≠ none) := by
              ext r
              simp only [NonFail, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
            rw [hfilt]
            have hmul := mul_le_mul_of_nonneg_right hsnd hpowL_pos.le
            have hL :
                ((Finset.univ.filter
                    (fun r ↦ F.query r (F.init r S) x = false ∧ F.init r S ≠ none)).card : ℝ) /
                  (2 : ℝ) ^ F.randLen * (2 : ℝ) ^ F.randLen =
                  ((Finset.univ.filter
                    (fun r ↦ F.query r (F.init r S) x = false ∧ F.init r S ≠ none)).card : ℝ) := by
              field_simp
            have hR :
                epsNeg * ((NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen) * (2 : ℝ) ^ F.randLen =
                  epsNeg * (NonFail.card : ℝ) := by
              field_simp
            dsimp only [NonFail] at hR
            linarith
          calc ∑ x ∈ S,
                ((NonFail.filter (fun r ↦ F.query r (F.init r S) x = false)).card : ℝ)
              ≤ ∑ _x ∈ S, (epsNeg * (NonFail.card : ℝ)) := Finset.sum_le_sum hterm
            _ = (n : ℝ) * epsNeg * (NonFail.card : ℝ) := by
                rw [Finset.sum_const, hS_card, nsmul_eq_mul]; ring
        -- Markov's inequality on Bad ⊆ NonFail
        have hmarkov : (Bad.card : ℝ) ≤ (1 / α) * (NonFail.card : ℝ) := by
          rcases eq_or_lt_of_le hF.epsNeg_nonneg with heps0 | heps_pos
          · have hBad_empty : Bad = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr
              have hrNF : r ∈ NonFail := (Finset.mem_filter.mp hr).1
              have hlt : (0 : ℝ) < ((F.falseNegatives r S).card : ℝ) := by
                have := (Finset.mem_filter.mp hr).2
                rw [← heps0] at this
                simpa using this
              have hle0 : ((F.falseNegatives r S).card : ℝ) ≤ 0 := by
                have hsingle := Finset.single_le_sum
                  (f := fun r ↦ ((F.falseNegatives r S).card : ℝ))
                  (fun _ _ ↦ Nat.cast_nonneg _) hrNF
                rw [← heps0] at hexp
                linarith
              linarith
            rw [hBad_empty, Finset.card_empty, Nat.cast_zero]
            positivity
          · have hneps_pos : 0 < (n : ℝ) * epsNeg := by
              have : (0 : ℝ) < n := by exact_mod_cast hn_pos
              positivity
            have hbad_sum :
                α * (n : ℝ) * epsNeg * (Bad.card : ℝ) ≤
                  ∑ r ∈ NonFail, ((F.falseNegatives r S).card : ℝ) := by
              calc α * (n : ℝ) * epsNeg * (Bad.card : ℝ)
                  = ∑ _r ∈ Bad, (α * (n : ℝ) * epsNeg) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                _ ≤ ∑ r ∈ Bad, ((F.falseNegatives r S).card : ℝ) := by
                      refine Finset.sum_le_sum fun r hr ↦ le_of_lt (Finset.mem_filter.mp hr).2
                _ ≤ ∑ r ∈ NonFail, ((F.falseNegatives r S).card : ℝ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                        (fun _ _ _ ↦ Nat.cast_nonneg _)
            have hcomb : α * ((n : ℝ) * epsNeg) * (Bad.card : ℝ) ≤
                ((n : ℝ) * epsNeg) * (NonFail.card : ℝ) := by linarith
            have hdiv : α * (Bad.card : ℝ) ≤ (NonFail.card : ℝ) := by
              have : (α * (Bad.card : ℝ)) * ((n : ℝ) * epsNeg) ≤
                  (NonFail.card : ℝ) * ((n : ℝ) * epsNeg) := by linarith
              exact le_of_mul_le_mul_right this hneps_pos
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
            linarith
        -- Combine GoodR + Bad = NonFail with Pr[init = none] ≤ pFail
        have hpart : GoodR.card + Bad.card = NonFail.card := by
          have hEq : Bad = NonFail.filter
              (fun r ↦ ¬(((F.falseNegatives r S).card : ℝ) ≤ α * (n : ℝ) * epsNeg)) := by
            ext r; simp only [Bad, Finset.mem_filter, not_le]
          rw [hEq]
          exact Finset.card_filter_add_card_filter_not _
        have hGoodR_eq : GoodR = Finset.univ.filter (fun r ↦ good r S) := by
          ext r
          simp only [GoodR, NonFail, good, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnf_prob : 1 - pFail ≤ unifProb (fun r ↦ F.init r S ≠ none) := by
          have hcompl := unifProb_add_compl (fun r ↦ F.init r S = none)
          have hfail := hF.init_fail_le S hS_le
          linarith
        have hnf_card : (NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen =
            unifProb (fun r ↦ F.init r S ≠ none) :=
          (unifProb_eq_card_div (fun r ↦ F.init r S ≠ none)).symm
        have hgood_eq : unifProb (fun r ↦ good r S) =
            (NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen - (Bad.card : ℝ) / (2 : ℝ) ^ F.randLen := by
          rw [unifProb_eq_card_div, ← hGoodR_eq]
          have hpartR : (GoodR.card : ℝ) + (Bad.card : ℝ) = (NonFail.card : ℝ) := by
            exact_mod_cast hpart
          rw [← sub_div, show (NonFail.card : ℝ) - (Bad.card : ℝ) = (GoodR.card : ℝ) by linarith]
        have hbad_div : (Bad.card : ℝ) / (2 : ℝ) ^ F.randLen ≤
            (1 / α) * ((NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hmarkov hpowL_pos.le
        have h1α_nn : 0 ≤ 1 - 1 / α := by
          have : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα.le
          linarith
        have hnf_le1 : unifProb (fun r ↦ F.init r S ≠ none) ≤ 1 := unifProb_le_one _
        have h1α_pos : 0 < 1 / α := div_pos zero_lt_one hα_pos
        have hp_nn : 0 ≤ pFail := hF.pFail_nonneg
        nlinarith
      -- Step 2: Averaging / Yao's Minimax Principle
      have hsum_ge : (1 - 1 / α - pFail) * (u.choose n : ℝ) ≤
          ∑ S ∈ Sets, unifProb (fun r ↦ good r S) := by
        have hcardSets : Sets.card = u.choose n := by
          simp only [Sets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        calc (1 - 1 / α - pFail) * (u.choose n : ℝ)
            = ∑ _S ∈ Sets, (1 - 1 / α - pFail) := by
                rw [Finset.sum_const, hcardSets, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ S ∈ Sets, unifProb (fun r ↦ good r S) := Finset.sum_le_sum hgood_prob
      obtain ⟨rStar, hrStar⟩ := exists_card_filter_ge_of_sum_unifProb Sets good hsum_ge
      -- Step 3: Injective encoding π : GoodSets → BitString F.space × SmallSets
      set K : ℕ := ⌊α * (n : ℝ) * epsNeg⌋₊
      set GoodSets : Finset (Finset (Fin u)) := Sets.filter (good rStar)
      set SmallSets : Finset (Finset (Fin u)) :=
        (Finset.univ : Finset (Fin u)).powerset.filter (fun T ↦ T.card ≤ K)
      let enc : {S // S ∈ GoodSets} → BitString F.space × {T // T ∈ SmallSets} := fun S ↦
        let hgood := (Finset.mem_filter.mp S.2).2
        let m : BitString F.space :=
          Option.get (F.init rStar S.1) (Option.isSome_iff_ne_none.mpr hgood.1)
        let hT : F.falseNegatives rStar S.1 ∈ SmallSets := by
          simp only [SmallSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
            true_and]
          exact Nat.le_floor hgood.2
        (m, ⟨F.falseNegatives rStar S.1, hT⟩)
      have henc_inj : Function.Injective enc := by
        intro S₁ S₂ hEq
        have hgood₁ := (Finset.mem_filter.mp S₁.2).2
        have hgood₂ := (Finset.mem_filter.mp S₂.2).2
        have hcard₁ : S₁.1.card ≤ n :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S₁.2).1).2.le
        have hcard₂ : S₂.1.card ≤ n :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S₂.2).1).2.le
        have hm_eq : F.init rStar S₁.1 = F.init rStar S₂.1 := by
          have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr hgood₁.1)
          have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr hgood₂.1)
          have hfst : (enc S₁).1 = (enc S₂).1 := congrArg Prod.fst hEq
          rw [← h1, ← h2]
          exact congrArg some hfst
        have hfn_eq : F.falseNegatives rStar S₁.1 = F.falseNegatives rStar S₂.1 := by
          have hsnd := congrArg (fun p ↦ p.2.1) hEq
          exact hsnd
        apply Subtype.ext
        ext x
        constructor
        · intro hx₁
          cases hq : F.query rStar (F.init rStar S₁.1) x with
          | false =>
            have hx_fn : x ∈ F.falseNegatives rStar S₁.1 := by
              simp [StaticFilter.falseNegatives, hx₁, hq]
            rw [hfn_eq] at hx_fn
            exact (Finset.mem_filter.mp hx_fn).1
          | true =>
            by_contra hx₂
            have hfalse := hF.completeness S₂.1 hcard₂ rStar x (Or.inl hx₂)
            rw [← hm_eq, hq] at hfalse
            exact Bool.noConfusion hfalse
        · intro hx₂
          cases hq : F.query rStar (F.init rStar S₂.1) x with
          | false =>
            have hx_fn : x ∈ F.falseNegatives rStar S₂.1 := by
              simp [StaticFilter.falseNegatives, hx₂, hq]
            rw [← hfn_eq] at hx_fn
            exact (Finset.mem_filter.mp hx_fn).1
          | true =>
            by_contra hx₁
            have hfalse := hF.completeness S₁.1 hcard₁ rStar x (Or.inl hx₁)
            rw [hm_eq, hq] at hfalse
            exact Bool.noConfusion hfalse
      have hcard_le : GoodSets.card ≤ 2 ^ F.space * SmallSets.card := by
        have h := Fintype.card_le_of_injective enc henc_inj
        simpa only [Fintype.card_coe, Fintype.card_prod, BitString.card] using h
      have hcard_real :
          (GoodSets.card : ℝ) ≤
            (2 : ℝ) ^ F.space * ∑ k ∈ Finset.range (K + 1), (u.choose k : ℝ) := by
        rw [card_powerset_card_le] at hcard_le
        exact_mod_cast hcard_le
      exact hrStar.trans hcard_real
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    positivity

/-- Corollary `coro:pfp=0`, Part 1 (`eq:log u choose n`, `main.tex:457-465`):
for every N-static filter `F ∈ F_static(u, n, pFail, epsNeg)` with `u ≥ 2 * n`,
`epsNeg ≤ 1 - 1 / n`, and `pFail ≤ 1 / (1 + n * epsNeg) - 2 ^ (-n)`,
`F.space ≥ (1 - epsNeg - 1 / n) * log₂ C(u, n) - 4 * n`.
(This generalizes the source's strict `<` on `epsNeg` to `≤` and also handles `epsNeg = 0`.) -/
theorem nStaticFilter_space_lower_bound {u n : ℕ} {pFail epsNeg : ℝ} {F : StaticFilter u}
    (hF : F.IsNStatic n pFail epsNeg) (heps : epsNeg ≤ 1 - 1 / (n : ℝ))
    (hu : 2 * n ≤ u)
    (hpFail : pFail ≤ 1 / (1 + (n : ℝ) * epsNeg) - (2 : ℝ) ^ (-(n : ℤ))) :
    (1 - epsNeg - 1 / (n : ℝ)) * Real.logb 2 (u.choose n) - 4 * (n : ℝ) ≤ (F.space : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hnu : n ≤ u := by omega
    have hcn_pos : (0 : ℝ) < u.choose n := by exact_mod_cast Nat.choose_pos hnu
    have hlog_nn : 0 ≤ Real.logb 2 (u.choose n) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.choose_pos hnu)
    rcases eq_or_lt_of_le hF.epsNeg_nonneg with heps0 | heps_pos
    · -- Case epsNeg = 0: choose α = 2^(n + 1)
      have hp0 : pFail ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [← heps0] at hpFail
        simpa using hpFail
      set α : ℝ := (2 : ℝ) ^ (n + 1)
      have hα_gt : 1 < α := by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hmain := nStaticFilter_space_ineq hF hα_gt
      have hfloor0 : ⌊α * (n : ℝ) * epsNeg⌋₊ = 0 := by rw [← heps0]; simp
      rw [hfloor0, zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
        mul_one] at hmain
      have hcoef : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ 1 - 1 / α - pFail := by
        have h1 : 1 / α = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          simp only [α, one_div, zpow_neg, zpow_natCast]
        have h2 : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
          field_simp
        linarith
      have hpow_le : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * (u.choose n : ℝ) ≤ (2 : ℝ) ^ F.space := by
        calc (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * (u.choose n : ℝ)
            ≤ (1 - 1 / α - pFail) * (u.choose n : ℝ) := by gcongr
          _ ≤ (2 : ℝ) ^ F.space := hmain
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
      rw [Real.logb_mul (by positivity) hcn_pos.ne', zpow_neg, zpow_natCast, Real.logb_inv,
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
      push_cast at hlog
      have hcoeff_le : 1 - epsNeg - 1 / (n : ℝ) ≤ 1 := by
        rw [← heps0]
        have : 0 < 1 / (n : ℝ) := by positivity
        linarith
      have hn1_le : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
        linarith
      nlinarith
    · -- Case epsNeg > 0: choose α = 1 + 1 / (n * epsNeg)
      have hneps_pos : 0 < (n : ℝ) * epsNeg := mul_pos hn_real heps_pos
      set α : ℝ := 1 + 1 / ((n : ℝ) * epsNeg)
      have hα_gt : 1 < α := by
        have : 0 < 1 / ((n : ℝ) * epsNeg) := div_pos zero_lt_one hneps_pos
        linarith
      have hαneps : α * (n : ℝ) * epsNeg = 1 + (n : ℝ) * epsNeg := by
        simp only [α]
        field_simp
        ring
      have h1α : 1 - 1 / α = 1 / (1 + (n : ℝ) * epsNeg) := by
        simp only [α]
        have hden : 0 < 1 + (n : ℝ) * epsNeg := by positivity
        field_simp
        ring
      have hcoef : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 - 1 / α - pFail := by linarith
      set K : ℕ := ⌊1 + (n : ℝ) * epsNeg⌋₊
      have hKn : K ≤ n := by
        have h1neps : 1 + (n : ℝ) * epsNeg ≤ (n : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left heps hn_real.le
          have : (n : ℝ) * (1 - 1 / (n : ℝ)) = (n : ℝ) - 1 := by field_simp
          linarith
        have hK_le : (K : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans h1neps
        exact_mod_cast hK_le
      have h2K : 2 * K ≤ u := by omega
      have hsum_le :
          ∑ k ∈ Finset.range (K + 1), (u.choose k : ℝ) ≤
            ((K + 1 : ℕ) : ℝ) * (u.choose K : ℝ) := by
        calc ∑ k ∈ Finset.range (K + 1), (u.choose k : ℝ)
            ≤ ∑ _k ∈ Finset.range (K + 1), (u.choose K : ℝ) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                exact_mod_cast choose_le_choose_of_le_half hkK h2K
          _ = ((K + 1 : ℕ) : ℝ) * (u.choose K : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmain := nStaticFilter_space_ineq hF hα_gt
      rw [hαneps] at hmain
      have hcomb :
          (2 : ℝ) ^ (-(n : ℤ)) * (u.choose n : ℝ) ≤
            (2 : ℝ) ^ F.space * (((K + 1 : ℕ) : ℝ) * (u.choose K : ℝ)) := by
        calc (2 : ℝ) ^ (-(n : ℤ)) * (u.choose n : ℝ)
            ≤ (1 - 1 / α - pFail) * (u.choose n : ℝ) := by gcongr
          _ ≤ (2 : ℝ) ^ F.space * ∑ k ∈ Finset.range (K + 1), (u.choose k : ℝ) := hmain
          _ ≤ (2 : ℝ) ^ F.space * (((K + 1 : ℕ) : ℝ) * (u.choose K : ℝ)) := by gcongr
      have hcK_pos : (0 : ℝ) < u.choose K := by
        exact_mod_cast Nat.choose_pos (hKn.trans hnu)
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcomb
      rw [Real.logb_mul (by positivity) hcn_pos.ne',
        Real.logb_mul (by positivity) (mul_pos hK1_pos hcK_pos).ne',
        Real.logb_mul hK1_pos.ne' hcK_pos.ne', zpow_neg, zpow_natCast, Real.logb_inv,
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, mul_one] at hlog
      have hK1_pow : K + 1 ≤ 2 ^ n := by
        have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
        omega
      have hlogK1 : Real.logb 2 ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hreal : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hK1_pow
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hK1_pos hreal
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
        exact h
      have hrephrase := logb_choose_div_choose_ge hn_pos hnu hF.epsNeg_nonneg heps
      rw [Real.logb_div hcn_pos.ne' hcK_pos.ne'] at hrephrase
      push_cast at hlog hlogK1
      linarith

/-- Helper: `2 ^ (n + 1) ≤ (2 * n).choose n` for all `n ≥ 4`. -/
private theorem two_pow_succ_le_centralBinom {n : ℕ} (hn : 4 ≤ n) :
    2 ^ (n + 1) ≤ (2 * n).choose n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hrec : (k + 1) * (2 * (k + 1)).choose (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      simpa only [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k
    have hmul : (k + 1) * 2 ^ (k + 2) ≤ (k + 1) * (2 * (k + 1)).choose (k + 1) := by
      rw [hrec, pow_succ]
      have h2k1 : k + 1 ≤ 2 * k + 1 := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Case-1 counterexample to the literal asymptotic clause `eq:space N-filter` of Corollary
`coro:pfp=0` (`main.tex:466-471`): for every `n ≥ 4`, at `u = 2 * n`, `epsNeg = 0`, and
`pFail = 1 - 2 ^ (-n)` (satisfying all hypotheses of Corollary `coro:pfp=0`), there exists an
N-static filter `F ∈ F_static(2 * n, n, 1 - 2 ^ (-n), 0)` using only `n + 1` bits of space.
For `n ≥ 16`, this satisfies `F.space ≤ (3 / 4) * log₂ C(2 * n, n)` (asymptotically `1 / 2`),
showing that `u = ω(n)` is required for the `(1 - o(1)) * log₂ C(u, n)` bound. -/
theorem coro_asymptotic_counterexample {n : ℕ} (hn : 4 ≤ n) :
    ∃ F : StaticFilter (2 * n),
      F.IsNStatic n (1 - (2 : ℝ) ^ (-(n : ℤ))) 0 ∧
      F.space = n + 1 ∧
      (16 ≤ n → (F.space : ℝ) ≤ (3 / 4 : ℝ) * Real.logb 2 ((2 * n).choose n)) := by
  classical
  set AllSmall : Finset (Finset (Fin (2 * n))) :=
    (Finset.univ : Finset (Fin (2 * n))).powerset.filter (fun S ↦ S.card ≤ n)
  set N : ℕ := AllSmall.card
  have hcb_le_N : (2 * n).choose n ≤ N := by
    have hsub : (Finset.univ : Finset (Fin (2 * n))).powersetCard n ⊆ AllSmall := by
      intro S hS
      simp only [AllSmall, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact (Finset.mem_powersetCard.mp hS).2.le
    calc (2 * n).choose n
        = ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).card := by
            simp [Finset.card_powersetCard]
      _ ≤ N := Finset.card_le_card hsub
  have hpow_le_N : 2 ^ (n + 1) ≤ N := (two_pow_succ_le_centralBinom hn).trans hcb_le_N
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hpow_le_N
  have hN_le : N ≤ 2 ^ (2 * n) := by
    calc N ≤ ((Finset.univ : Finset (Fin (2 * n))).powerset).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ (2 * n) := by simp
  let enum : Fin N ≃ {S // S ∈ AllSmall} :=
    (Fintype.equivFinOfCardEq (by simp [N])).symm
  let F : StaticFilter (2 * n) :=
    { randLen := 4 * n
      space := n + 1
      init := fun r S ↦
        if hS : S ∈ AllSmall then
          let k : ℕ := (enum.symm ⟨S, hS⟩ : ℕ)
          let j : ℕ := (BitString.equivFin (4 * n) r : ℕ) % N
          let d : ℕ := (k + N - j) % N
          if hd : d < 2 ^ (n + 1) then
            some ((BitString.equivFin (n + 1)).symm ⟨d, hd⟩)
          else
            none
        else
          none
      query := fun r M x ↦
        match M with
        | none => false
        | some m =>
          let d : ℕ := (BitString.equivFin (n + 1) m : ℕ)
          let j : ℕ := (BitString.equivFin (4 * n) r : ℕ) % N
          let idx : Fin N := ⟨(j + d) % N, Nat.mod_lt _ hN_pos⟩
          decide (x ∈ (enum idx).1) }
  refine ⟨F, ?_, rfl, ?_⟩
  · -- Verify F.IsNStatic n (1 - 2 ^ (-n)) 0
    have hdecode : ∀ (r : BitString (4 * n)) (S : Finset (Fin (2 * n))) (m : BitString (n + 1)),
        F.init r S = some m → ∀ x : Fin (2 * n), F.query r (some m) x = decide (x ∈ S) := by
      intro r S m hinit x
      dsimp only [F] at hinit ⊢
      split_ifs at hinit with hS hd
      injection hinit with hm
      subst hm
      simp only [Equiv.apply_symm_apply]
      set k : ℕ := (enum.symm ⟨S, hS⟩ : ℕ)
      set j : ℕ := (BitString.equivFin (4 * n) r : ℕ) % N
      have hk_lt : k < N := (enum.symm ⟨S, hS⟩).2
      have hj_lt : j < N := Nat.mod_lt _ hN_pos
      have hmod : (j + (k + N - j) % N) % N = k := by
        have hcancel : j + (k + N - j) = k + N := by omega
        calc (j + (k + N - j) % N) % N
            = (j % N + (k + N - j) % N % N) % N := Nat.add_mod _ _ _
          _ = (j % N + (k + N - j) % N) % N := by rw [Nat.mod_mod (k + N - j) N]
          _ = (j + (k + N - j)) % N := (Nat.add_mod _ _ _).symm
          _ = (k + N) % N := by rw [hcancel]
          _ = k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
      have hidx : (⟨(j + (k + N - j) % N) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) =
          enum.symm ⟨S, hS⟩ := Fin.ext hmod
      rw [hidx, Equiv.apply_symm_apply]
    refine ⟨?_, le_rfl, ?_, ?_, ?_⟩
    · -- 0 ≤ 1 - 2 ^ (-n)
      have : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    · -- init_fail_le: Pr[init = none] ≤ 1 - 2 ^ (-n)
      intro S hS_card
      have hS_mem : S ∈ AllSmall := by
        simp only [AllSmall, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          hS_card]
      set k : ℕ := (enum.symm ⟨S, hS_mem⟩ : ℕ)
      have hk_lt : k < N := (enum.symm ⟨S, hS_mem⟩).2
      set q : ℕ := 2 ^ (4 * n) / N
      let inj : Fin q × Fin (2 ^ (n + 1)) → BitString (4 * n) := fun ⟨a, d⟩ ↦
        let j := (k + N - d.1) % N
        have hv : a.1 * N + j < 2 ^ (4 * n) := by
          have hj : j < N := Nat.mod_lt _ hN_pos
          have ha : (a.1 + 1) * N ≤ q * N := Nat.mul_le_mul_right N a.2
          have hqN : q * N ≤ 2 ^ (4 * n) := Nat.div_mul_le_self _ _
          nlinarith
        (BitString.equivFin (4 * n)).symm ⟨a.1 * N + j, hv⟩
      have hinj_ok : ∀ p : Fin q × Fin (2 ^ (n + 1)), F.init (inj p) S ≠ none := by
        rintro ⟨a, d⟩
        dsimp only [F, inj]
        simp only [hS_mem, ↓reduceDIte, Equiv.apply_symm_apply]
        set j := (k + N - d.1) % N
        have hj_lt : j < N := Nat.mod_lt _ hN_pos
        have hmod1 : (a.1 * N + j) % N = j := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj_lt]
        have hd_lt_N : d.1 < N := lt_of_lt_of_le d.2 hpow_le_N
        have hmod2 : (k + N - j) % N = d.1 := by
          by_cases hdk : d.1 ≤ k
          · have hj_eq : j = k - d.1 := by
              have : k + N - d.1 = (k - d.1) + N := by omega
              rw [show j = (k + N - d.1) % N from rfl, this, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hj_eq]
            have : k + N - (k - d.1) = d.1 + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd_lt_N]
          · have hj_eq : j = k + N - d.1 := by
              exact Nat.mod_eq_of_lt (by omega)
            rw [hj_eq]
            have : k + N - (k + N - d.1) = d.1 := by omega
            rw [this, Nat.mod_eq_of_lt hd_lt_N]
        have hlt_pow : (k + N - (a.1 * N + j) % N) % N < 2 ^ (n + 1) := by
          rw [hmod1, hmod2]
          exact d.2
        change (if h : (k + N - (a.1 * N + j) % N) % N < 2 ^ (n + 1) then _ else none) ≠ none
        simp only [hlt_pow, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
      have hinj_inj : Function.Injective inj := by
        rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ hEq
        have hval := congrArg (fun r ↦ (BitString.equivFin (4 * n) r : ℕ)) hEq
        simp only [inj, Equiv.apply_symm_apply] at hval
        set j₁ := (k + N - d₁.1) % N
        set j₂ := (k + N - d₂.1) % N
        have hj₁ : j₁ < N := Nat.mod_lt _ hN_pos
        have hj₂ : j₂ < N := Nat.mod_lt _ hN_pos
        have ha : a₁.1 = a₂.1 := by
          have h1 : (a₁.1 * N + j₁) / N = a₁.1 := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hj₁, add_zero]
          have h2 : (a₂.1 * N + j₂) / N = a₂.1 := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hj₂, add_zero]
          rw [← h1, ← h2, hval]
        have hj_eq : j₁ = j₂ := by
          have h1 : (a₁.1 * N + j₁) % N = j₁ := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj₁]
          have h2 : (a₂.1 * N + j₂) % N = j₂ := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj₂]
          rw [← h1, ← h2, hval]
        have hd_eq : d₁.1 = d₂.1 := by
          have hrec : ∀ d : Fin (2 ^ (n + 1)), (k + N - (k + N - d.1) % N) % N = d.1 := by
            intro d
            have hdN : d.1 < N := lt_of_lt_of_le d.2 hpow_le_N
            by_cases hdk : d.1 ≤ k
            · have : (k + N - d.1) % N = k - d.1 := by
                have h1 : k + N - d.1 = (k - d.1) + N := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [this, show k + N - (k - d.1) = d.1 + N by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hdN]
            · have : (k + N - d.1) % N = k + N - d.1 := Nat.mod_eq_of_lt (by omega)
              rw [this, show k + N - (k + N - d.1) = d.1 by omega, Nat.mod_eq_of_lt hdN]
          rw [← hrec d₁, ← hrec d₂]
          exact congrArg (fun j ↦ (k + N - j) % N) hj_eq
        exact Prod.ext (Fin.ext ha) (Fin.ext hd_eq)
      have hcard_ok : q * 2 ^ (n + 1) ≤
          (Finset.univ.filter (fun r : BitString (4 * n) ↦ F.init r S ≠ none)).card := by
        let f : Fin q × Fin (2 ^ (n + 1)) →
            {r : BitString (4 * n) // r ∈ Finset.univ.filter (fun r ↦ F.init r S ≠ none)} :=
          fun p ↦ ⟨inj p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj_ok p⟩⟩
        have hf : Function.Injective f := fun p₁ p₂ h ↦ hinj_inj (congrArg Subtype.val h)
        have hc := Fintype.card_le_of_injective f hf
        simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hc
      have hq_bound : 2 ^ (3 * n) ≤ q * 2 ^ (n + 1) := by
        have hlt : 2 ^ (4 * n) < q * N + N := by
          have hdiv : q * N + 2 ^ (4 * n) % N = 2 ^ (4 * n) := by
            rw [Nat.mul_comm]
            exact Nat.div_add_mod (2 ^ (4 * n)) N
          have hmod := Nat.mod_lt (2 ^ (4 * n)) hN_pos
          linarith
        have h2pow : 2 * 2 ^ (2 * n) ≤ 2 ^ (4 * n) := by
          calc 2 * 2 ^ (2 * n) = 2 ^ (2 * n + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2qN : 2 ^ (4 * n) ≤ 2 * q * N := by nlinarith
        have hmulN : 2 ^ (3 * n) * N ≤ q * 2 ^ (n + 1) * N := by
          calc 2 ^ (3 * n) * N ≤ 2 ^ (3 * n) * 2 ^ (2 * n) := Nat.mul_le_mul_left _ hN_le
            _ = 2 ^ (4 * n) * 2 ^ n := by rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ (2 * q * N) * 2 ^ n := Nat.mul_le_mul_right _ h2qN
            _ = q * (2 * 2 ^ n) * N := by ring
            _ = q * 2 ^ (n + 1) * N := by rw [pow_succ']
        exact Nat.le_of_mul_le_mul_right hmulN hN_pos
      have hnf_ge : (2 : ℝ) ^ (-(n : ℤ)) ≤ unifProb (fun r ↦ F.init r S ≠ none) := by
        rw [unifProb_eq_card_div]
        have hnat : 2 ^ (3 * n) ≤
            (Finset.univ.filter (fun r : BitString (4 * n) ↦ F.init r S ≠ none)).card :=
          hq_bound.trans hcard_ok
        have hreal : ((2 : ℝ) ^ (3 * n)) ≤
            ((Finset.univ.filter (fun r : BitString (4 * n) ↦ F.init r S ≠ none)).card : ℝ) := by
          exact_mod_cast hnat
        calc (2 : ℝ) ^ (-(n : ℤ))
            = (2 : ℝ) ^ (3 * n) / (2 : ℝ) ^ (4 * n) := by
                rw [zpow_neg, zpow_natCast,
                  show (4 * n : ℕ) = 3 * n + n by omega, pow_add]
                field_simp
          _ ≤ ((Finset.univ.filter (fun r : BitString (4 * n) ↦ F.init r S ≠ none)).card : ℝ) /
                (2 : ℝ) ^ (4 * n) := by gcongr
      have hcompl := unifProb_add_compl (fun r ↦ F.init r S = none)
      linarith
    · -- soundness: zero false negatives!
      intro S _ x hx
      refine (condProb_le_iff _ _ _).mpr ?_
      have hzero : unifProb (fun r ↦ F.query r (F.init r S) x = false ∧ F.init r S ≠ none) = 0 := by
        rw [unifProb_eq_zero_iff]
        intro r ⟨hq, hne⟩
        cases hinit : F.init r S with
        | none => exact hne hinit
        | some m =>
          rw [hinit, hdecode r S m hinit x] at hq
          simp [hx] at hq
      rw [hzero, zero_mul]
    · -- completeness: zero false positives, and none returns false
      intro S _ r x hcond
      cases hinit : F.init r S with
      | none => rfl
      | some m =>
        rcases hcond with hx | hnone
        · rw [hdecode r S m hinit x]
          simp [hx]
        · rw [hinit] at hnone
          exact nomatch hnone
  · -- For n ≥ 16, n + 1 ≤ (3 / 4) * log₂ C(2 * n, n)
    intro hn16
    have hcb := logb_choose_two_mul_ge n
    have hlog_le : Real.logb 2 (2 * (n : ℝ) + 1) ≤ (n : ℝ) / 2 := by
      have hle : (2 * n + 1 : ℕ) ^ 2 ≤ 2 ^ n := by
        clear hcb F enum hN_le hN_pos hpow_le_N hcb_le_N N AllSmall hn
        induction n, hn16 using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have h1 : (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith
          calc (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := h1
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := by rw [pow_succ']
      have hreal : (2 * (n : ℝ) + 1) ^ (2 : ℕ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_ofNat] at hlog
      linarith
    have hn16_real : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    dsimp only [F]
    push_cast
    linarith

/-- Sharp repair of Corollary `coro:pfp=0`, Part 2 (`eq:space N-filter`, `main.tex:466-471`):
assuming `n k → ∞`, `u k / n k → ∞` (i.e. `u = ω(n)`), and `epsNeg k → 0`, any family of
N-static filters `F k ∈ F_static(u k, n k, pFail k, epsNeg k)` satisfying the hypotheses of
Corollary `coro:pfp=0` eventually satisfies `space(F k) ≥ (1 - δ) * log₂ C(u k, n k)`
for every `δ > 0`. -/
theorem nStaticFilter_space_asymptotic
    {u n : ℕ → ℕ} {pFail epsNeg : ℕ → ℝ} {F : ∀ k, StaticFilter (u k)}
    (hF : ∀ k, (F k).IsNStatic (n k) (pFail k) (epsNeg k))
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hun_top : Filter.Tendsto (fun k ↦ (u k : ℝ) / (n k : ℝ)) Filter.atTop Filter.atTop)
    (heps_zero : Filter.Tendsto epsNeg Filter.atTop (nhds 0))
    (heps : ∀ k, epsNeg k ≤ 1 - 1 / (n k : ℝ))
    (hu : ∀ k, 2 * n k ≤ u k)
    (hpFail : ∀ k, pFail k ≤ 1 / (1 + (n k : ℝ) * epsNeg k) - (2 : ℝ) ^ (-(n k : ℤ))) :
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in Filter.atTop,
        (1 - δ) * Real.logb 2 ((u k).choose (n k)) ≤ ((F k).space : ℝ) := by
  intro δ hδ
  have h1 : ∀ᶠ k in Filter.atTop, epsNeg k ≤ δ / 3 := by
    have hmem : Set.Iic (δ / 3) ∈ nhds (0 : ℝ) := Iic_mem_nhds (by linarith)
    exact heps_zero.eventually hmem
  have h2 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ 3 / δ ≤ (n k : ℝ) := by
    have hN := hn_top.eventually (Filter.eventually_ge_atTop (max 1 ⌈3 / δ⌉₊))
    refine hN.mono fun k hk ↦ ⟨(le_max_left _ _).trans hk, ?_⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  have h3 : ∀ᶠ k in Filter.atTop, (2 : ℝ) ^ (12 / δ) ≤ (u k : ℝ) / (n k : ℝ) :=
    hun_top.eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ (12 / δ)))
  filter_upwards [h1, h2, h3] with k hk1 ⟨hn1, hk2⟩ hk3
  have hlb := nStaticFilter_space_lower_bound (hF k) (heps k) (hu k) (hpFail k)
  have hn_pos : (0 : ℝ) < n k := by exact_mod_cast hn1
  have hnu : n k ≤ u k := by have := hu k; omega
  have hinv_le : 1 / (n k : ℝ) ≤ δ / 3 := by
    rw [div_le_iff₀ hn_pos]
    have hmul := (div_le_iff₀ hδ).mp hk2
    linarith
  have hlog_ge : (n k : ℝ) * (12 / δ) ≤ Real.logb 2 ((u k).choose (n k)) := by
    have hchoose := Cslib.mul_logb_div_le_logb_choose hn1 hnu
    have hlog_un : 12 / δ ≤ Real.logb 2 ((u k : ℝ) / (n k : ℝ)) := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (12 / δ) := Real.rpow_pos_of_pos (by norm_num) _
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpow_pos hk3
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    calc (n k : ℝ) * (12 / δ)
        ≤ (n k : ℝ) * Real.logb 2 ((u k : ℝ) / (n k : ℝ)) := by gcongr
      _ ≤ Real.logb 2 ((u k).choose (n k)) := hchoose
  have h4n_le : 4 * (n k : ℝ) ≤ (δ / 3) * Real.logb 2 ((u k).choose (n k)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ δ / 3)
    have hsimpl : δ / 3 * ((n k : ℝ) * (12 / δ)) = 4 * (n k : ℝ) := by field_simp; ring
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 ((u k).choose (n k)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.choose_pos hnu)
  have hcoeff : 1 - δ + δ / 3 ≤ 1 - epsNeg k - 1 / (n k : ℝ) := by linarith
  have hmul_coeff :
      (1 - δ + δ / 3) * Real.logb 2 ((u k).choose (n k)) ≤
        (1 - epsNeg k - 1 / (n k : ℝ)) * Real.logb 2 ((u k).choose (n k)) :=
    mul_le_mul_of_nonneg_right hcoeff hlog_nn
  linarith

end Papers.arxiv_2412_19249
