module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Gavin Speek, Marc Uetz,
   "Stochastic Minimum Spanning Trees with a Single Sample", arXiv:2409.16119,
   https://arxiv.org/abs/2409.16119. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16119.ExponentialSampling
public import Papers.arxiv_2409_16119.GraphCombinatorics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# Main Theorems: Single-Sample Stochastic MSTs and Matroids

This module formalizes the main approximation and tightness theorems of *Stochastic Minimum
Spanning Trees with a Single Sample* (Hoeksma, Speek, and Uetz, `arXiv:2409.16119`):
- Section 4 illustrative gap examples (`main.tex:391-396`),
- Section 5 (`sec:main_results`, `main.tex:400-552`): Theorem 1 (`main_thm_graphs`),
  Lemma 5 (`lemma_conditional_sam`), Lemma 6 (`lemma_contract_opt`), Lemma 7
  (`upper_bound_thm`), Lemma 8 (`lower_bound_thm`),
- Appendix A (`sec:missingproofs`, `main.tex:585-612`): proof of inequality `(4)` (`eq:proof4`),
- Section 6 (`sec:main_matroids`, `main.tex:559-572`): Theorem 2 (`thm:matroids`) together with
  its matching asymptotic lower bound for all finite loopless matroids,
- Intended-domain joint non-vacuity witnesses on a nontrivial 3-vertex, 4-edge multigraph and
  on the non-graphic uniform matroid `U_{2,4}`.

## Main results

* `Papers.arxiv_2409_16119.matroid_sum_firstChosen_bound`: Appendix A inequality `(4)`
  (`eq:proof4`, `main.tex:509-511, 588-612`).
* `Papers.arxiv_2409_16119.matroid_sam_expectedCost_le` and
  `Papers.arxiv_2409_16119.matroid_sup_samRatio_le`: Theorem 2 (`thm:matroids`,
  `main.tex:569-571`).
* `Papers.arxiv_2409_16119.matroid_sam_expectedCost_tight` and
  `Papers.arxiv_2409_16119.matroid_sup_samRatio_eq`: asymptotic tightness for all finite
  loopless matroids.
* `Papers.arxiv_2409_16119.graph_conditional_sam_sub_inv_eq`: Lemma 5 (`lemma_conditional_sam`,
  `main.tex:432-438`).
* `Papers.arxiv_2409_16119.graph_contract_opt_sub_inv_eq`: Lemma 6 (`lemma_contract_opt`,
  `main.tex:445-451`).
* `Papers.arxiv_2409_16119.graph_sup_samRatio_le`: Lemma 7 (`upper_bound_thm`,
  `main.tex:474-480`).
* `Papers.arxiv_2409_16119.graph_sup_samRatio_ge`: Lemma 8 (`lower_bound_thm`,
  `main.tex:518-524`).
* `Papers.arxiv_2409_16119.graph_sam_approximation_and_tightness`: Theorem 1
  (`main_thm_graphs`, `main.tex:403-410`).
-/

public section

open Set Graph Matroid MeasureTheory ProbabilityTheory
open scoped Graph Matroid ProbabilityTheory

namespace Papers.arxiv_2409_16119

section MatroidMainTheorems

variable {α : Type*}

/-- **Appendix A inequality `(4)` (`eq:proof4`, `main.tex:509-511, 588-612`).**
For any nonempty finite loopless matroid `M`, positive rates `lam`, optimal expected-weight base
`B`, and exchange-element assignment `eStar`,
`∑_{e ∈ M.E} (λ_e / ∑_f λ_f) · (1 / (λ_e · c*(M)) - 1 / λ_{e*(e)}) ≤ 0`. -/
theorem matroid_sum_firstChosen_bound (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) {lam : α → ℝ} (hlam : ∀ e ∈ M.E, 0 < lam e)
    {B : Set α} (hB : IsMinWeightBase M (fun e ↦ (lam e)⁻¹) B)
    (eStar : α → α)
    (heStar : ∀ e ∈ M.E, eStar e ∈ M.E ∧ IsExchangeElem M (fun x ↦ (lam x)⁻¹) B e (eStar e)) :
    ∑ᶠ e ∈ M.E, (lam e / setWeight lam M.E) *
      ((lam e * (maxCocircuitCard M : ℝ))⁻¹ - (lam (eStar e))⁻¹) ≤ 0 := by
  classical
  have _ : M.Nonempty := ⟨hE⟩
  have hSpos : 0 < setWeight lam M.E := setWeight_pos M.ground_finite hE hlam
  have hcpos : (0 : ℝ) < (maxCocircuitCard M : ℝ) := by
    exact_mod_cast maxCocircuitCard_pos M
  rw [finsum_mem_eq_finite_toFinset_sum _ M.ground_finite]
  let Efin : Finset α := M.ground_finite.toFinset
  have hterm : ∀ e ∈ Efin,
      (lam e / setWeight lam M.E) *
        ((lam e * (maxCocircuitCard M : ℝ))⁻¹ - (lam (eStar e))⁻¹) =
      (setWeight lam M.E)⁻¹ * ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e)) := by
    intro e he
    have heE : e ∈ M.E := M.ground_finite.mem_toFinset.mp he
    have hle : lam e ≠ 0 := (hlam e heE).ne'
    have hce : (maxCocircuitCard M : ℝ) ≠ 0 := hcpos.ne'
    have hse : setWeight lam M.E ≠ 0 := hSpos.ne'
    have hleStar : lam (eStar e) ≠ 0 := (hlam (eStar e) (heStar e heE).1).ne'
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hSpos.le) ?_
  have hBfin : B.Finite := M.set_finite B hB.isBase.subset_ground
  let Bfin : Finset α := hBfin.toFinset
  have hBsub : Bfin ⊆ Efin := fun e he ↦
    M.ground_finite.mem_toFinset.mpr (hB.isBase.subset_ground (hBfin.mem_toFinset.mp he))
  have hsplit : ∑ e ∈ Efin, ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e)) =
      ∑ e ∈ Bfin, ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e)) +
      ∑ e ∈ Efin \ Bfin, ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e)) :=
    (Finset.sum_sdiff hBsub).symm.trans (add_comm _ _)
  rw [hsplit]
  have hBsum : ∑ e ∈ Bfin, ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e)) =
      (Bfin.card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ - (Bfin.card : ℝ) := by
    have htermB : ∀ e ∈ Bfin,
        (maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e) = (maxCocircuitCard M : ℝ)⁻¹ - 1 := by
      intro e he
      have heB : e ∈ B := hBfin.mem_toFinset.mp he
      have heE : e ∈ M.E := hB.isBase.subset_ground heB
      have heq : eStar e = e := by
        rcases (isExchangeElem_iff M (fun x ↦ (lam x)⁻¹) B e (eStar e)).mp (heStar e heE).2 with
          ⟨_, h⟩ | ⟨hnot, _, _⟩
        · exact h
        · exact absurd heB hnot
      rw [heq, div_self (hlam e heE).ne']
    rw [Finset.sum_congr rfl htermB, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hRest : ∑ e ∈ Efin \ Bfin, ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e)) ≤
      ((Efin \ Bfin).card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ := by
    calc
      ∑ e ∈ Efin \ Bfin, ((maxCocircuitCard M : ℝ)⁻¹ - lam e / lam (eStar e))
          ≤ ∑ _e ∈ Efin \ Bfin, (maxCocircuitCard M : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have heE : e ∈ M.E := M.ground_finite.mem_toFinset.mp (Finset.mem_sdiff.mp he).1
        have hratio_pos : 0 ≤ lam e / lam (eStar e) :=
          div_nonneg (hlam e heE).le (hlam (eStar e) (heStar e heE).1).le
        linarith
      _ = ((Efin \ Bfin).card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hedge : (Efin.card : ℝ) ≤ (Bfin.card : ℝ) * (maxCocircuitCard M : ℝ) := by
    have hnat := ncard_ground_le_rank_mul_maxCocircuitCard M
    rw [Set.ncard_eq_toFinset_card M.E M.ground_finite, ← hB.isBase.ncard_eq_rank,
      Set.ncard_eq_toFinset_card B hBfin] at hnat
    exact_mod_cast hnat
  have hcard_add : (Bfin.card : ℝ) + ((Efin \ Bfin).card : ℝ) = (Efin.card : ℝ) := by
    have hnat : Bfin.card + (Efin \ Bfin).card = Efin.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hBsub]
    exact_mod_cast hnat
  have hdiv_le : (Efin.card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ ≤ (Bfin.card : ℝ) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hcpos]
    exact hedge
  have hsum_card : (Bfin.card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ +
      ((Efin \ Bfin).card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ =
      (Efin.card : ℝ) * (maxCocircuitCard M : ℝ)⁻¹ := by
    rw [← add_mul, hcard_add]
  linarith

/-- **Theorem 2 (`thm:matroids`, `main.tex:569-571`).** For every finite loopless matroid `M` with
exponentially distributed element weights of positive rates `lam`, the expected cost of the
single-sample greedy algorithm `SAM` satisfies `𝔼[SAM(M, λ)] ≤ c*(M) · 𝔼[OPT(M, λ)]`. -/
theorem matroid_sam_expectedCost_le (M : Matroid α) [M.Finite] [M.Loopless]
    {lam : α → ℝ} (hlam : ∀ e ∈ M.E, 0 < lam e) :
    samExpectedCost M lam ≤ (maxCocircuitCard M : ℝ) * optExpectedCost M lam := by
  classical
  suffices ∀ n : ℕ, ∀ (N : Matroid α) [N.Finite] [N.Loopless], N.E.ncard ≤ n →
      ∀ (μ : α → ℝ), (∀ e ∈ N.E, 0 < μ e) →
        samExpectedCost N μ ≤ (maxCocircuitCard N : ℝ) * optExpectedCost N μ from
    this M.E.ncard M le_rfl lam hlam
  intro n
  induction n with
  | zero =>
    intro N _ _ hcard μ _
    have hE : N.E = ∅ := (Set.ncard_eq_zero N.ground_finite).mp (Nat.le_zero.mp hcard)
    rw [samExpectedCost_of_ground_empty N μ hE]
    have hopt0 : optExpectedCost N μ = 0 := by
      have hlam0 : ∀ e ∈ N.E, 0 < μ e := fun e he ↦ absurd (hE ▸ he) (notMem_empty e)
      rw [optExpectedCost_eq_optBaseWeight N hlam0]
      have hB : IsMinWeightBase N (fun e ↦ (μ e)⁻¹) ∅ := by
        rw [isMinWeightBase_iff]
        have hempty_base : N.IsBase ∅ := by
          obtain ⟨B, hB⟩ := N.exists_isBase
          have hBe : B = ∅ := Set.subset_empty_iff.mp (hE ▸ hB.subset_ground)
          exact hBe ▸ hB
        refine ⟨hempty_base, fun B' hB' ↦ ?_⟩
        have hBe' : B' = ∅ := Set.subset_empty_iff.mp (hE ▸ hB'.subset_ground)
        rw [hBe']
      rw [← hB.setWeight_eq_optBaseWeight, setWeight_empty]
    rw [hopt0, mul_zero]
  | succ k ih =>
    intro N _ _ hcard μ hμ
    by_cases hE : N.E.Nonempty
    · have _ : N.Nonempty := ⟨hE⟩
      have hSpos : 0 < setWeight μ N.E := setWeight_pos N.ground_finite hE hμ
      have hcpos : (0 : ℝ) < (maxCocircuitCard N : ℝ) := by
        exact_mod_cast maxCocircuitCard_pos N
      obtain ⟨B, hB⟩ := exists_isMinWeightBase N (fun e ↦ (μ e)⁻¹)
      have hex_star : ∀ e : α, ∃ f : α,
          e ∈ N.E → f ∈ N.E ∧ IsExchangeElem N (fun x ↦ (μ x)⁻¹) B e f := by
        intro e
        by_cases he : e ∈ N.E
        · obtain ⟨f, hfE, hf⟩ := exists_isExchangeElem N (fun x ↦ (μ x)⁻¹) hB.isBase he
          exact ⟨f, fun _ ↦ ⟨hfE, hf⟩⟩
        · exact ⟨e, fun h ↦ absurd h he⟩
      choose eStar heStar using hex_star
      rw [samExpectedCost_eq_sum_firstChosen N hE hμ,
        finsum_mem_eq_finite_toFinset_sum _ N.ground_finite]
      let Efin : Finset α := N.ground_finite.toFinset
      have hstep1 : ∑ e ∈ Efin, (μ e / setWeight μ N.E) *
            (samExpectedCost (contractRemoveLoops N e) μ + (μ e)⁻¹) ≤
          ∑ e ∈ Efin, (μ e / setWeight μ N.E) *
            ((maxCocircuitCard N : ℝ) * optExpectedCost (contractRemoveLoops N e) μ + (μ e)⁻¹) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have heE : e ∈ N.E := N.ground_finite.mem_toFinset.mp he
        have hlt : (contractRemoveLoops N e).E.ncard ≤ k := by
          have := contractRemoveLoops_ncard_lt N heE
          omega
        have hμ' : ∀ x ∈ (contractRemoveLoops N e).E, 0 < μ x :=
          fun x hx ↦ hμ x (contractRemoveLoops_ground_subset N e hx).1
        have hih := ih (contractRemoveLoops N e) hlt μ hμ'
        have hc_le : (maxCocircuitCard (contractRemoveLoops N e) : ℝ) ≤
            (maxCocircuitCard N : ℝ) := by
          exact_mod_cast maxCocircuitCard_contractRemoveLoops_le N e
        have hopt_nn : 0 ≤ optExpectedCost (contractRemoveLoops N e) μ :=
          optExpectedCost_nonneg (contractRemoveLoops N e) hμ'
        have hprob_nn : 0 ≤ μ e / setWeight μ N.E := div_nonneg (hμ e heE).le hSpos.le
        have hbound : samExpectedCost (contractRemoveLoops N e) μ ≤
            (maxCocircuitCard N : ℝ) * optExpectedCost (contractRemoveLoops N e) μ :=
          hih.trans (mul_le_mul_of_nonneg_right hc_le hopt_nn)
        exact mul_le_mul_of_nonneg_left (by gcongr) hprob_nn
      have hstep2 : ∑ e ∈ Efin, (μ e / setWeight μ N.E) *
            ((maxCocircuitCard N : ℝ) * optExpectedCost (contractRemoveLoops N e) μ + (μ e)⁻¹) =
          (maxCocircuitCard N : ℝ) * optExpectedCost N μ +
          (maxCocircuitCard N : ℝ) *
            ∑ e ∈ Efin, (μ e / setWeight μ N.E) *
              ((μ e * (maxCocircuitCard N : ℝ))⁻¹ - (μ (eStar e))⁻¹) := by
        have hterm : ∀ e ∈ Efin,
            (μ e / setWeight μ N.E) *
              ((maxCocircuitCard N : ℝ) * optExpectedCost (contractRemoveLoops N e) μ + (μ e)⁻¹) =
            (μ e / setWeight μ N.E) * ((maxCocircuitCard N : ℝ) * optExpectedCost N μ) +
            (maxCocircuitCard N : ℝ) *
              ((μ e / setWeight μ N.E) *
                ((μ e * (maxCocircuitCard N : ℝ))⁻¹ - (μ (eStar e))⁻¹)) := by
          intro e he
          have heE : e ∈ N.E := N.ground_finite.mem_toFinset.mp he
          have hopt := matroid_contract_opt_sub_inv_eq N hμ hB heE (heStar e heE).2
          rw [← hopt]
          have hμe : μ e ≠ 0 := (hμ e heE).ne'
          have hce : (maxCocircuitCard N : ℝ) ≠ 0 := hcpos.ne'
          have hse : setWeight μ N.E ≠ 0 := hSpos.ne'
          have hμs : μ (eStar e) ≠ 0 := (hμ (eStar e) (heStar e heE).1).ne'
          field_simp
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        have hprob_sum : ∑ e ∈ Efin, μ e / setWeight μ N.E = 1 := by
          rw [← Finset.sum_div, ← setWeight_eq_sum μ N.ground_finite, div_self hSpos.ne']
        rw [hprob_sum, one_mul]
      have hstep3 : ∑ e ∈ Efin, (μ e / setWeight μ N.E) *
            ((μ e * (maxCocircuitCard N : ℝ))⁻¹ - (μ (eStar e))⁻¹) ≤ 0 := by
        rw [← finsum_mem_eq_finite_toFinset_sum _ N.ground_finite]
        exact matroid_sum_firstChosen_bound N hE hμ hB eStar heStar
      have hmul_nonpos : (maxCocircuitCard N : ℝ) *
          ∑ e ∈ Efin, (μ e / setWeight μ N.E) *
            ((μ e * (maxCocircuitCard N : ℝ))⁻¹ - (μ (eStar e))⁻¹) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcpos.le hstep3
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      have h0 : N.E.ncard ≤ k := by rw [hE, Set.ncard_empty]; exact Nat.zero_le k
      exact ih N h0 μ hμ

/-- Ratio form of Theorem 2 (`thm:matroids`): for every nonempty finite loopless matroid `M` and
positive rates `lam`, `α(M, λ) ≤ c*(M)`. -/
theorem matroid_samRatio_le (M : Matroid α) [M.Finite] [M.Loopless] (hE : M.E.Nonempty)
    {lam : α → ℝ} (hlam : ∀ e ∈ M.E, 0 < lam e) :
    samRatio M lam ≤ (maxCocircuitCard M : ℝ) := by
  have _ : M.Nonempty := ⟨hE⟩
  have hopt_pos : 0 < optExpectedCost M lam := optExpectedCost_pos M hlam
  exact (samRatio_le_iff M hopt_pos).mpr (matroid_sam_expectedCost_le M hlam)

/-- Supremum upper-bound form of Theorem 2 (`thm:matroids`, `main.tex:569-571`). -/
theorem matroid_sup_samRatio_le (M : Matroid α) [M.Finite] [M.Loopless] :
    sSup {r : ℝ | ∃ lam : α → ℝ, (∀ e ∈ M.E, 0 < lam e) ∧ samRatio M lam = r} ≤
      (maxCocircuitCard M : ℝ) := by
  by_cases hE : M.E.Nonempty
  · refine Real.sSup_le ?_ (Nat.cast_nonneg _)
    rintro r ⟨lam, hlam, rfl⟩
    exact matroid_samRatio_le M hE hlam
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    refine Real.sSup_le ?_ (Nat.cast_nonneg _)
    rintro r ⟨lam, _, rfl⟩
    rw [samRatio_of_ground_empty M lam hE]
    exact Nat.cast_nonneg _

/-- **Asymptotic tightness for all finite loopless matroids** (generalizing Lemma 8 /
`lower_bound_thm` and the tightness part of Theorem 1 / `main_thm_graphs`).
For every finite loopless matroid `M` and every `ε > 0`, there exist positive exponential rates
`lam` on `M.E` such that `𝔼[SAM(M, λ)] ≥ (c*(M) - ε) · 𝔼[OPT(M, λ)]`. -/
theorem matroid_sam_expectedCost_tight (M : Matroid α) [M.Finite] [M.Loopless]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : α → ℝ, (∀ e ∈ M.E, 0 < lam e) ∧
      ((maxCocircuitCard M : ℝ) - ε) * optExpectedCost M lam ≤ samExpectedCost M lam := by
  classical
  suffices ∀ r : ℕ, ∀ (N : Matroid α) [N.Finite] [N.Loopless], N.rank = r →
      ∀ δ : ℝ, 0 < δ →
        ∃ lam : α → ℝ, (∀ e ∈ N.E, 0 < lam e) ∧
          ((maxCocircuitCard N : ℝ) - δ) * optExpectedCost N lam ≤ samExpectedCost N lam from
    this M.rank M rfl ε hε
  intro r
  induction r with
  | zero =>
    intro N _ _ hr δ _
    have hE : N.E = ∅ := by
      by_contra hne
      have _ : N.Nonempty := ⟨Set.nonempty_iff_ne_empty.mpr hne⟩
      obtain ⟨B, hB⟩ := N.exists_isBase
      have hpos : 0 < B.ncard := (Set.ncard_pos (N.set_finite B hB.subset_ground)).mpr hB.nonempty
      rw [hB.ncard_eq_rank, hr] at hpos
      omega
    refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, ?_⟩
    rw [samExpectedCost_of_ground_empty N _ hE]
    have hopt0 : optExpectedCost N (fun _ ↦ 1) = 0 := by
      rw [optExpectedCost_eq_optBaseWeight N fun _ _ ↦ zero_lt_one]
      have hB : IsMinWeightBase N (fun _ ↦ (1 : ℝ)⁻¹) ∅ := by
        rw [isMinWeightBase_iff]
        obtain ⟨B₀, hB₀⟩ := N.exists_isBase
        have hB₀e : B₀ = ∅ := Set.subset_empty_iff.mp (hE ▸ hB₀.subset_ground)
        refine ⟨hB₀e ▸ hB₀, fun B' hB' ↦ ?_⟩
        have hBe' : B' = ∅ := Set.subset_empty_iff.mp (hE ▸ hB'.subset_ground)
        rw [hBe']
      rw [← hB.setWeight_eq_optBaseWeight, setWeight_empty]
    rw [hopt0, mul_zero]
  | succ k ih =>
    intro N _ _ hr δ hδ
    have hE_ne : N.E.Nonempty := by
      obtain ⟨B, hB⟩ := N.exists_isBase
      have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank, hr]; omega)
      obtain ⟨x, hx⟩ := hBne
      exact ⟨x, hB.subset_ground hx⟩
    have _ : N.Nonempty := ⟨hE_ne⟩
    cases k with
    | zero =>
      -- Base case `N.rank = 1`: all elements are parallel, `c*(N) = |N.E|`.
      have hc_eq : maxCocircuitCard N = N.E.ncard :=
        maxCocircuitCard_eq_ncard_of_rank_one N hr
      obtain ⟨e₀, he₀⟩ := hE_ne
      let m : ℕ := N.E.ncard
      have hm_pos : 1 ≤ m := by
        have := (Set.ncard_pos N.ground_finite).mpr ⟨e₀, he₀⟩
        omega
      let L : ℝ := max 1 ((m : ℝ) * (m : ℝ) / δ)
      have hL_ge_one : 1 ≤ L := le_max_left _ _
      have hL_pos : 0 < L := by linarith
      let lam : α → ℝ := Function.update (fun _ ↦ (1 : ℝ)) e₀ L
      have hlam : ∀ e ∈ N.E, 0 < lam e := by
        intro e _
        dsimp only [lam]
        by_cases he : e = e₀
        · subst he; rw [Function.update_self]; exact hL_pos
        · rw [Function.update_of_ne he]; exact zero_lt_one
      refine ⟨lam, hlam, ?_⟩
      -- Show `optExpectedCost N lam ≤ L⁻¹` using the singleton base `{e₀}`.
      have hB₀ : N.IsBase {e₀} := by
        have hind : N.Indep {e₀} := N.subsingleton_indep subsingleton_singleton
          (singleton_subset_iff.mpr he₀)
        obtain ⟨B, hB, heB⟩ := hind.exists_isBase_superset
        have hcard : B.ncard = 1 := by rw [hB.ncard_eq_rank, hr]
        have heq : {e₀} = B := Set.eq_of_subset_of_ncard_le heB (by simp [hcard])
          (N.set_finite B hB.subset_ground)
        rwa [heq]
      have hopt_le : optExpectedCost N lam ≤ L⁻¹ := by
        rw [optExpectedCost_eq_optBaseWeight N hlam]
        have hle := optBaseWeight_le_of_isBase N (fun e ↦ (lam e)⁻¹) hB₀
        rw [setWeight_singleton] at hle
        have hlam0 : lam e₀ = L := by dsimp only [lam]; rw [Function.update_self]
        rwa [hlam0] at hle
      -- Compute `samExpectedCost N lam` explicitly: each `contractRemoveLoops N e` has rank 0.
      have hsam_eq : samExpectedCost N lam = (m : ℝ) / setWeight lam N.E := by
        rw [samExpectedCost_eq_sum_firstChosen N ⟨e₀, he₀⟩ hlam,
          finsum_mem_eq_finite_toFinset_sum _ N.ground_finite]
        have hterm : ∀ e ∈ N.ground_finite.toFinset,
            (lam e / setWeight lam N.E) *
              (samExpectedCost (contractRemoveLoops N e) lam + (lam e)⁻¹) =
            (setWeight lam N.E)⁻¹ := by
          intro e he
          have heE : e ∈ N.E := N.ground_finite.mem_toFinset.mp he
          have hr' : (contractRemoveLoops N e).rank = 0 := by
            have := contractRemoveLoops_rank_add_one N (N.isNonloop_of_loopless heE)
            omega
          have hE' : (contractRemoveLoops N e).E = ∅ := by
            by_contra hne
            have _ : (contractRemoveLoops N e).Nonempty := ⟨Set.nonempty_iff_ne_empty.mpr hne⟩
            obtain ⟨B', hB'⟩ := (contractRemoveLoops N e).exists_isBase
            have hpos := (Set.ncard_pos ((contractRemoveLoops N e).set_finite B'
              hB'.subset_ground)).mpr hB'.nonempty
            rw [hB'.ncard_eq_rank, hr'] at hpos
            omega
          rw [samExpectedCost_of_ground_empty _ lam hE', zero_add]
          have hle : lam e ≠ 0 := (hlam e heE).ne'
          field_simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card N.E N.ground_finite, div_eq_mul_inv]
      have hS_eq : setWeight lam N.E = L + ((m : ℝ) - 1) := by
        have h1 := setWeight_sdiff_singleton lam N.ground_finite he₀
        have hlam0 : lam e₀ = L := by dsimp only [lam]; rw [Function.update_self]
        have hrest : setWeight lam (N.E \ {e₀}) = ((m : ℝ) - 1) := by
          rw [setWeight_congr (S := N.E \ {e₀}) (w₂ := fun _ ↦ (1 : ℝ)) fun e he ↦
              Function.update_of_ne he.2 _ _,
            setWeight_eq_sum _ N.ground_finite.sdiff, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Set.ncard_eq_toFinset_card _ N.ground_finite.sdiff]
          have hadd := Set.ncard_sdiff_singleton_add_one he₀ N.ground_finite
          have hcast : ((N.E \ {e₀}).ncard : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hadd
          linarith
        linarith
      have hS_pos : 0 < setWeight lam N.E := setWeight_pos N.ground_finite ⟨e₀, he₀⟩ hlam
      rw [hc_eq, hsam_eq]
      by_cases hneg : (m : ℝ) - δ ≤ 0
      · have hopt_nn : 0 ≤ optExpectedCost N lam := optExpectedCost_nonneg N hlam
        have hsam_nn : 0 ≤ (m : ℝ) / setWeight lam N.E := div_nonneg (Nat.cast_nonneg m) hS_pos.le
        have hprod : ((m : ℝ) - δ) * optExpectedCost N lam ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hopt_nn
        linarith
      · push Not at hneg
        have hbound : ((m : ℝ) - δ) * L⁻¹ ≤ (m : ℝ) / setWeight lam N.E := by
          rw [hS_eq, ← div_eq_mul_inv, div_le_div_iff₀ hL_pos (by linarith : 0 < L + ((m : ℝ) - 1))]
          have hL_ge : (m : ℝ) * (m : ℝ) / δ ≤ L := le_max_right _ _
          have hmL : (m : ℝ) * (m : ℝ) ≤ L * δ := (div_le_iff₀ hδ).mp hL_ge
          have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          nlinarith
        exact (mul_le_mul_of_nonneg_left hopt_le hneg.le).trans hbound
    | succ j =>
      -- Inductive step `N.rank = j + 2 ≥ 2`: contract an element `eBar ∉ K` preserving `c*(N)`.
      have hr2 : 2 ≤ N.rank := by omega
      obtain ⟨K, hK, hKcard⟩ := exists_isCocircuit_ncard_eq_maxCocircuitCard N
      obtain ⟨eBar, heBarE, _, _, hc_eq⟩ :=
        exists_contractRemoveLoops_isCocircuit_and_maxCocircuitCard_eq N hr2 hK hKcard
      let N' := contractRemoveLoops N eBar
      have hsub' : N'.E ⊆ N.E \ {eBar} := contractRemoveLoops_ground_subset N eBar
      have hr' : N'.rank = j + 1 := by
        have := contractRemoveLoops_rank_add_one N (N.isNonloop_of_loopless heBarE)
        dsimp only [N']
        omega
      have hδ2 : 0 < δ / 2 := half_pos hδ
      obtain ⟨lam', hlam', htight'⟩ := ih N' hr' (δ / 2) hδ2
      have hN'ne : N'.E.Nonempty := by
        obtain ⟨B', hB'⟩ := N'.exists_isBase
        have hB'ne : B'.Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by rw [hB'.ncard_eq_rank, hr']; omega)
        obtain ⟨x, hx⟩ := hB'ne
        exact ⟨x, hB'.subset_ground hx⟩
      have _ : N'.Nonempty := ⟨hN'ne⟩
      let O' : ℝ := optExpectedCost N' lam'
      have hO'_pos : 0 < O' := optExpectedCost_pos N' hlam'
      let baseRate : α → ℝ := fun e ↦ if e ∈ N'.E then lam' e else 1
      have hbase_pos : ∀ e ∈ N.E \ {eBar}, 0 < baseRate e := by
        intro e _
        dsimp only [baseRate]
        split_ifs with h
        · exact hlam' e h
        · exact zero_lt_one
      let S₀ : ℝ := setWeight baseRate (N.E \ {eBar})
      have hS₀_nn : 0 ≤ S₀ :=
        setWeight_nonneg N.ground_finite.sdiff fun e he ↦ (hbase_pos e he).le
      let c : ℝ := (maxCocircuitCard N : ℝ)
      have hc_pos : 0 < c := by dsimp only [c]; exact_mod_cast maxCocircuitCard_pos N
      let L : ℝ := max 1 (max (4 * S₀ * c / δ) (4 * c / (δ * O')))
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let lam : α → ℝ := Function.update baseRate eBar L
      have hlam : ∀ e ∈ N.E, 0 < lam e := by
        intro e he
        dsimp only [lam]
        by_cases h : e = eBar
        · subst h; rw [Function.update_self]; exact hL_pos
        · rw [Function.update_of_ne h]; exact hbase_pos e ⟨he, h⟩
      refine ⟨lam, hlam, ?_⟩
      -- Rates of `lam` agree with `lam'` on `N'.E`.
      have hagree : ∀ e ∈ N'.E, lam e = lam' e := by
        intro e he
        have hne : e ≠ eBar := (hsub' he).2
        dsimp only [lam, baseRate]
        rw [Function.update_of_ne hne, ite_eq_left he]
      have hsam'_eq : samExpectedCost N' lam = samExpectedCost N' lam' :=
        samExpectedCost_congr N' (fun e he ↦ hagree e he ▸ hlam' e he) hagree
      -- Total rate sum `setWeight lam N.E = L + S₀`.
      have hS_eq : setWeight lam N.E = L + S₀ := by
        have h1 := setWeight_sdiff_singleton lam N.ground_finite heBarE
        have hlam0 : lam eBar = L := by dsimp only [lam]; rw [Function.update_self]
        have hrest : setWeight lam (N.E \ {eBar}) = S₀ :=
          setWeight_congr fun e he ↦ Function.update_of_ne he.2 _ _
        linarith
      have hS_pos : 0 < setWeight lam N.E := setWeight_pos N.ground_finite hE_ne hlam
      -- Lower bound `samExpectedCost N lam` by keeping only the `e = eBar` term.
      have hsam_ge : (L / (L + S₀)) * samExpectedCost N' lam' ≤ samExpectedCost N lam := by
        rw [samExpectedCost_eq_sum_firstChosen N hE_ne hlam,
          finsum_mem_eq_finite_toFinset_sum _ N.ground_finite]
        have hnonneg : ∀ e ∈ N.ground_finite.toFinset,
            0 ≤ (lam e / setWeight lam N.E) *
              (samExpectedCost (contractRemoveLoops N e) lam + (lam e)⁻¹) := by
          intro e he
          have heE : e ∈ N.E := N.ground_finite.mem_toFinset.mp he
          have hlam_e : ∀ x ∈ (contractRemoveLoops N e).E, 0 < lam x :=
            fun x hx ↦ hlam x (contractRemoveLoops_ground_subset N e hx).1
          exact mul_nonneg (div_nonneg (hlam e heE).le hS_pos.le)
            (add_nonneg (samExpectedCost_nonneg _ hlam_e) (inv_nonneg.mpr (hlam e heE).le))
        have hsingle := Finset.single_le_sum hnonneg (N.ground_finite.mem_toFinset.mpr heBarE)
        have hlam0 : lam eBar = L := by dsimp only [lam]; rw [Function.update_self]
        have hstep : (L / (L + S₀)) * samExpectedCost N' lam' ≤
            (lam eBar / setWeight lam N.E) * (samExpectedCost N' lam + (lam eBar)⁻¹) := by
          rw [hlam0, hS_eq, hsam'_eq]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr hL_pos.le))
            (div_nonneg hL_pos.le (by linarith))
        exact hstep.trans hsingle
      -- Upper bound `optExpectedCost N lam ≤ O' + L⁻¹` by adding `eBar` to an optimal base of `N'`.
      have hopt_le : optExpectedCost N lam ≤ O' + L⁻¹ := by
        obtain ⟨B', hB'⟩ := exists_isMinWeightBase N' (fun e ↦ (lam' e)⁻¹)
        have hB'N : N.IsBase (insert eBar B') :=
          ((contractRemoveLoops_isBase_iff (N.isNonloop_of_loopless heBarE)).mp hB'.isBase).2
        have heBar_not : eBar ∉ B' :=
          ((contractRemoveLoops_isBase_iff (N.isNonloop_of_loopless heBarE)).mp hB'.isBase).1
        rw [optExpectedCost_eq_optBaseWeight N hlam]
        have hle := optBaseWeight_le_of_isBase N (fun e ↦ (lam e)⁻¹) hB'N
        have hB'fin : B'.Finite := N'.set_finite B' hB'.isBase.subset_ground
        rw [setWeight_insert _ hB'fin heBar_not] at hle
        have hlam0 : lam eBar = L := by dsimp only [lam]; rw [Function.update_self]
        have hcongr : setWeight (fun e ↦ (lam e)⁻¹) B' = setWeight (fun e ↦ (lam' e)⁻¹) B' :=
          setWeight_congr fun e he ↦ by rw [hagree e (hB'.isBase.subset_ground he)]
        rw [hlam0, hcongr, hB'.setWeight_eq_optBaseWeight,
          ← optExpectedCost_eq_optBaseWeight N' hlam'] at hle
        linarith
      -- Combine the two bounds algebraically.
      by_cases hneg : c - δ ≤ 0
      · have hopt_nn : 0 ≤ optExpectedCost N lam := optExpectedCost_nonneg N hlam
        have hsam_nn : 0 ≤ samExpectedCost N lam := samExpectedCost_nonneg N hlam
        exact (mul_nonpos_of_nonpos_of_nonneg hneg hopt_nn).trans hsam_nn
      · push Not at hneg
        have htight'' : (c - δ / 2) * O' ≤ samExpectedCost N' lam' := by
          dsimp only [c, O', N'] at *
          rw [hc_eq] at htight'
          exact htight'
        have hL1 : 4 * S₀ * c ≤ L * δ := by
          have := (le_max_left (4 * S₀ * c / δ) (4 * c / (δ * O'))).trans (le_max_right 1 _)
          exact (div_le_iff₀ hδ).mp this
        have hL2 : 4 * c ≤ L * (δ * O') := by
          have := (le_max_right (4 * S₀ * c / δ) (4 * c / (δ * O'))).trans (le_max_right 1 _)
          exact (div_le_iff₀ (mul_pos hδ hO'_pos)).mp this
        have hpart1 : (c - 3 * δ / 4) * O' ≤ (L / (L + S₀)) * ((c - δ / 2) * O') := by
          have hden : 0 < L + S₀ := by linarith
          rw [mul_comm (L / (L + S₀)), ← mul_div_assoc, le_div_iff₀ hden]
          have hmul1 : (4 * S₀ * c) * O' ≤ (L * δ) * O' :=
            mul_le_mul_of_nonneg_right hL1 hO'_pos.le
          have hmul2 : 0 ≤ S₀ * (δ * O') := mul_nonneg hS₀_nn (mul_pos hδ hO'_pos).le
          nlinarith
        have hpart2 : (c - δ) * (O' + L⁻¹) ≤ (c - 3 * δ / 4) * O' := by
          have hinv : (c - δ) * L⁻¹ ≤ (δ / 4) * O' := by
            rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
            nlinarith
          linarith
        have hchain1 : (c - δ) * optExpectedCost N lam ≤ (c - δ) * (O' + L⁻¹) :=
          mul_le_mul_of_nonneg_left hopt_le hneg.le
        have hchain2 : (L / (L + S₀)) * ((c - δ / 2) * O') ≤
            (L / (L + S₀)) * samExpectedCost N' lam' :=
          mul_le_mul_of_nonneg_left htight'' (div_nonneg hL_pos.le (by linarith))
        exact hchain1.trans (hpart2.trans (hpart1.trans (hchain2.trans hsam_ge)))

/-- Supremum lower bound for all finite loopless matroids. -/
theorem matroid_sup_samRatio_ge (M : Matroid α) [M.Finite] [M.Loopless] :
    (maxCocircuitCard M : ℝ) ≤
      sSup {r : ℝ | ∃ lam : α → ℝ, (∀ e ∈ M.E, 0 < lam e) ∧ samRatio M lam = r} := by
  by_cases hE : M.E.Nonempty
  · have _ : M.Nonempty := ⟨hE⟩
    have hbdd : BddAbove {r : ℝ | ∃ lam : α → ℝ, (∀ e ∈ M.E, 0 < lam e) ∧ samRatio M lam = r} := by
      refine ⟨(maxCocircuitCard M : ℝ), ?_⟩
      rintro r ⟨lam, hlam, rfl⟩
      exact matroid_samRatio_le M hE hlam
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨lam, hlam, htight⟩ := matroid_sam_expectedCost_tight M hε
    have hopt_pos : 0 < optExpectedCost M lam := optExpectedCost_pos M hlam
    have hratio : (maxCocircuitCard M : ℝ) - ε ≤ samRatio M lam :=
      (le_samRatio_iff M hopt_pos).mpr htight
    have hle_sup : samRatio M lam ≤
        sSup {r : ℝ | ∃ lam : α → ℝ, (∀ e ∈ M.E, 0 < lam e) ∧ samRatio M lam = r} :=
      le_csSup hbdd ⟨lam, hlam, rfl⟩
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    have hnot : ¬ M.RankPos := fun hpos ↦ by
      have : M.Nonempty := inferInstance
      exact hE ▸ this.ground_nonempty |>.ne_empty rfl
    rw [maxCocircuitCard_eq_zero_of_not_rankPos hnot, Nat.cast_zero]
    refine Real.sSup_nonneg ?_
    rintro r ⟨lam, _, rfl⟩
    rw [samRatio_of_ground_empty M lam hE]

/-- Exact tight performance ratio for every finite loopless matroid:
`sup_{λ > 0} α(M, λ) = c*(M)`. -/
theorem matroid_sup_samRatio_eq (M : Matroid α) [M.Finite] [M.Loopless] :
    sSup {r : ℝ | ∃ lam : α → ℝ, (∀ e ∈ M.E, 0 < lam e) ∧ samRatio M lam = r} =
      (maxCocircuitCard M : ℝ) :=
  le_antisymm (matroid_sup_samRatio_le M) (matroid_sup_samRatio_ge M)

end MatroidMainTheorems

section GraphMainTheorems

variable {α β : Type*}

/-- Expected cost `𝔼[SAM(G, λ)]` of the single-sample Kruskal algorithm on a finite-edge
multigraph `G` with exponential edge-weight rates `lam` (`main.tex:418`). -/
noncomputable def graphSamExpectedCost (G : Graph α β) [Finite E(G)] (lam : β → ℝ) : ℝ :=
  samExpectedCost G.cycleMatroid lam

/-- Non-adaptive optimal expected cost `𝔼[OPT(G, λ)]` on a finite-edge multigraph `G` with
exponential edge-weight rates `lam` (`main.tex:376, 418`). -/
noncomputable def graphOptExpectedCost (G : Graph α β) [Finite E(G)] (lam : β → ℝ) : ℝ :=
  optExpectedCost G.cycleMatroid lam

/-- Relative performance `α(G, λ) := 𝔼[SAM(G, λ)] / 𝔼[OPT(G, λ)]` on a finite-edge multigraph `G`
(`main.tex:422`). -/
noncomputable def graphSamRatio (G : Graph α β) [Finite E(G)] (lam : β → ℝ) : ℝ :=
  samRatio G.cycleMatroid lam

/-- Direct spanning-tree double-expectation characterization of `graphSamExpectedCost`: any
algorithm `T_alg : (E(G) → ℝ) → Graph α β` outputting a minimum spanning tree for the sampled edge
weights `w̃` has double expectation `𝔼_{w̃} 𝔼_w [w(T_alg(w̃))] = graphSamExpectedCost G lam`. -/
theorem graphSamExpectedCost_eq_spanningTree_double_integral (G : Graph α β) [Finite E(G)]
    (hG : G.Connected) {lam : β → ℝ} (hlam : ∀ e ∈ E(G), 0 < lam e)
    (T_alg : (E(G) → ℝ) → Graph α β)
    (hT_alg : ∀ w : E(G) → ℝ, IsMinSpanningTree G (extendWeight w) (T_alg w)) :
    ∫ wSample,
        (∫ wReal, setWeight (extendWeight wReal) E(T_alg wSample)
          ∂(expWeightMeasure E(G) (Set.toFinite E(G)) lam))
      ∂(expWeightMeasure E(G) (Set.toFinite E(G)) lam) = graphSamExpectedCost G lam := by
  have eG : G.cycleMatroid.E = E(G) := Graph.cycleMatroid_ground G
  have hEfin : E(G).Finite := Set.toFinite E(G)
  let alg : (G.cycleMatroid.E → ℝ) → Set β :=
    fun w ↦ E(T_alg (fun e ↦ w ⟨e.1, eG.symm ▸ e.2⟩))
  have halg : ∀ w : G.cycleMatroid.E → ℝ,
      IsMinWeightBase G.cycleMatroid (extendWeight w) (alg w) := by
    intro w
    let w' : E(G) → ℝ := fun e ↦ w ⟨e.1, eG.symm ▸ e.2⟩
    have hcongr : ∀ x : β, extendWeight w x = extendWeight w' x := by
      intro x
      by_cases hx : x ∈ E(G)
      · have hxM : x ∈ G.cycleMatroid.E := eG.symm ▸ hx
        rw [extendWeight_of_mem w hxM, extendWeight_of_mem w' hx]
      · have hxM : x ∉ G.cycleMatroid.E := by rwa [eG]
        rw [extendWeight_of_notMem w hxM, extendWeight_of_notMem w' hx]
    have hT := hT_alg w'
    have hBase :=
      (isMinSpanningTree_iff_isMinWeightBase hG (extendWeight w') hT.isSpanningTree).mp hT
    rw [isMinWeightBase_iff] at hBase ⊢
    refine ⟨hBase.1, fun B' hB' ↦ ?_⟩
    rw [setWeight_congr fun x _ ↦ hcongr x, setWeight_congr fun x _ ↦ hcongr x]
    exact hBase.2 B' hB'
  have hlamM : ∀ e ∈ G.cycleMatroid.E, 0 < lam e := fun e he ↦ hlam e (eG ▸ he)
  have hmain := samExpectedCost_eq_of_isMinWeightBase G.cycleMatroid hlamM halg
  unfold graphSamExpectedCost
  rw [← hmain]
  have hcast : ∀ wSample : E(G) → ℝ,
      ∫ wReal, setWeight (extendWeight wReal) E(T_alg wSample)
          ∂(expWeightMeasure E(G) hEfin lam) =
        setWeight (fun e ↦ (lam e)⁻¹) E(T_alg wSample) := fun wSample ↦
    integral_setWeight_expWeightMeasure E(G) hEfin hlam
      (hT_alg wSample).isSpanningTree.le.edgeSet_mono
  have hcastM : ∀ wSample : G.cycleMatroid.E → ℝ,
      ∫ wReal, setWeight (extendWeight wReal) (alg wSample)
          ∂(expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam) =
        setWeight (fun e ↦ (lam e)⁻¹) (alg wSample) := fun wSample ↦
    integral_setWeight_expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite hlamM
      (halg wSample).isBase.subset_ground
  simp_rw [hcast, hcastM]
  have hmap :
      (expWeightMeasure E(G) hEfin lam).map (restrictWeight eG.subset) =
        expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam :=
    expWeightMeasure_map_restrict G.cycleMatroid.ground_finite hEfin eG.subset hlam
  have h_ae : AEStronglyMeasurable (fun wSample ↦ setWeight (fun e ↦ (lam e)⁻¹) (alg wSample))
      ((expWeightMeasure E(G) hEfin lam).map (restrictWeight eG.subset)) := by
    rw [hmap]
    exact aestronglyMeasurable_setWeight_of_isMinWeightBase G.cycleMatroid hlamM
      (fun e ↦ (lam e)⁻¹) halg
  rw [← hmap, integral_map (measurable_restrictWeight eG.subset).aemeasurable h_ae]
  congr 1
  ext wSample
  dsimp only [alg]
  have hw : (fun e : E(G) ↦ restrictWeight eG.subset wSample ⟨e.1, eG.symm ▸ e.2⟩) = wSample := by
    ext e
    rw [restrictWeight_apply]
  rw [hw]

/-- Direct spanning-tree characterization of `graphOptExpectedCost` (Eq. `(1)`,
`main.tex:375-377`): `graphOptExpectedCost G lam = min_{T spanning tree} 𝔼_{w ~ W}[w(T)]`. -/
theorem graphOptExpectedCost_eq_sInf_spanningTree (G : Graph α β) [Finite E(G)]
    (hG : G.Connected) {lam : β → ℝ} (hlam : ∀ e ∈ E(G), 0 < lam e) :
    graphOptExpectedCost G lam =
      sInf {x : ℝ | ∃ T : Graph α β, T.IsSpanningTree G ∧
        (∫ wReal, setWeight (extendWeight wReal) E(T)
          ∂(expWeightMeasure E(G) (Set.toFinite E(G)) lam)) = x} := by
  have eG : G.cycleMatroid.E = E(G) := Graph.cycleMatroid_ground G
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hlamM : ∀ e ∈ G.cycleMatroid.E, 0 < lam e := fun e he ↦ hlam e (eG ▸ he)
  rw [graphOptExpectedCost, optExpectedCost_eq_optBaseWeight G.cycleMatroid hlamM,
    optBaseWeight_eq_sInf]
  congr 1
  ext x
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hBE, hST⟩ := (hG.cycleMatroid_isBase_iff).mp hB
    refine ⟨G.restrict B, hST, ?_⟩
    have hEeq : E(G.restrict B) = B := by rw [Graph.edgeSet_restrict, inter_eq_right.mpr hBE]
    rw [hEeq, integral_setWeight_expWeightMeasure E(G) hEfin hlam hBE]
  · rintro ⟨T, hT, rfl⟩
    have hBase : G.cycleMatroid.IsBase E(T) :=
      (hG.cycleMatroid_isBase_iff).mpr
        ⟨hT.le.edgeSet_mono,
          (restrict_edgeSet_eq_of_isSpanningSubgraph hT.isSpanningSubgraph).symm ▸ hT⟩
    refine ⟨E(T), hBase, ?_⟩
    exact (integral_setWeight_expWeightMeasure E(G) hEfin hlam hT.le.edgeSet_mono).symm

/-- **Lemma 5 (`lemma_conditional_sam`, `main.tex:432-438`).** For every finite-edge loopless
multigraph `G` with positive exponential edge-weight rates `lam` and every edge `e ∈ E(G)`,
`𝔼[SAM(G, λ) | Ch(G, e, 1)] - 1 / λ_e = 𝔼[SAM(G / e, λ_{G/e})]`. -/
theorem graph_conditional_sam_sub_inv_eq (G : Graph α β) [Finite E(G)] (hloop : G.Loopless)
    {lam : β → ℝ} (hlam : ∀ f ∈ E(G), 0 < lam f) (e : G.cycleMatroid.E) :
    (∫ wSample,
        (∫ wReal, setWeight (extendWeight wReal) (samBase G.cycleMatroid wSample)
          ∂(expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam))
      ∂((expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam)[|
          firstChosenEvent G.cycleMatroid.E e])) - (lam e.1)⁻¹ =
      graphSamExpectedCost (contractEdgeLoopless G e.1) lam := by
  have _ : G.cycleMatroid.Loopless := cycleMatroid_loopless_of_graph_loopless hloop
  have hlamM : ∀ f ∈ G.cycleMatroid.E, 0 < lam f :=
    fun f hf ↦ hlam f (Graph.cycleMatroid_ground G ▸ hf)
  have h := matroid_conditional_sam_sub_inv_eq G.cycleMatroid hlamM e
  rw [graphSamExpectedCost, h]
  exact (samExpectedCost_eq_of_matroid_eq (cycleMatroid_contractEdgeLoopless G e.1) lam).symm

/-- Pure spanning-tree version of Lemma 5 (`lemma_conditional_sam`, `main.tex:432-438`): for any
connected loopless finite-edge multigraph `G`, any edge `e ∈ E(G)`, and any MST algorithm `T_alg`
outputting a minimum spanning tree for each weight sample `w̃ : E(G) → ℝ`,
`𝔼[w(T_alg(w̃)) | Ch(G, e, 1)] - 1 / λ_e = 𝔼[SAM(G / e, λ_{G/e})]`. -/
theorem graph_conditional_sam_sub_inv_eq_of_isMinSpanningTree (G : Graph α β) [Finite E(G)]
    (hG : G.Connected) (hloop : G.Loopless) {lam : β → ℝ} (hlam : ∀ f ∈ E(G), 0 < lam f)
    (e : E(G)) (T_alg : (E(G) → ℝ) → Graph α β)
    (hT_alg : ∀ w : E(G) → ℝ, IsMinSpanningTree G (extendWeight w) (T_alg w)) :
    (∫ wSample,
        (∫ wReal, setWeight (extendWeight wReal) E(T_alg wSample)
          ∂(expWeightMeasure E(G) (Set.toFinite E(G)) lam))
      ∂((expWeightMeasure E(G) (Set.toFinite E(G)) lam)[|firstChosenEvent E(G) e])) - (lam e.1)⁻¹ =
      graphSamExpectedCost (contractEdgeLoopless G e.1) lam := by
  have eG : G.cycleMatroid.E = E(G) := Graph.cycleMatroid_ground G
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hlamM : ∀ f ∈ G.cycleMatroid.E, 0 < lam f := fun f hf ↦ hlam f (eG ▸ hf)
  let eM : G.cycleMatroid.E := ⟨e.1, eG.symm ▸ e.2⟩
  let alg : (G.cycleMatroid.E → ℝ) → Set β :=
    fun w ↦ E(T_alg (fun x ↦ w ⟨x.1, eG.symm ▸ x.2⟩))
  have halg : ∀ w : G.cycleMatroid.E → ℝ,
      IsMinWeightBase G.cycleMatroid (extendWeight w) (alg w) := by
    intro w
    let w' : E(G) → ℝ := fun x ↦ w ⟨x.1, eG.symm ▸ x.2⟩
    have hcongr : ∀ x : β, extendWeight w x = extendWeight w' x := by
      intro x
      by_cases hx : x ∈ E(G)
      · have hxM : x ∈ G.cycleMatroid.E := eG.symm ▸ hx
        rw [extendWeight_of_mem w hxM, extendWeight_of_mem w' hx]
      · have hxM : x ∉ G.cycleMatroid.E := by rwa [eG]
        rw [extendWeight_of_notMem w hxM, extendWeight_of_notMem w' hx]
    have hT := hT_alg w'
    have hBase :=
      (isMinSpanningTree_iff_isMinWeightBase hG (extendWeight w') hT.isSpanningTree).mp hT
    rw [isMinWeightBase_iff] at hBase ⊢
    refine ⟨hBase.1, fun B' hB' ↦ ?_⟩
    rw [setWeight_congr fun x _ ↦ hcongr x, setWeight_congr fun x _ ↦ hcongr x]
    exact hBase.2 B' hB'
  have hcast : ∀ wSample : E(G) → ℝ,
      ∫ wReal, setWeight (extendWeight wReal) E(T_alg wSample)
          ∂(expWeightMeasure E(G) hEfin lam) =
        setWeight (fun x ↦ (lam x)⁻¹) E(T_alg wSample) := fun wSample ↦
    integral_setWeight_expWeightMeasure E(G) hEfin hlam
      (hT_alg wSample).isSpanningTree.le.edgeSet_mono
  have hcastSam : ∀ wSample : G.cycleMatroid.E → ℝ,
      ∫ wReal, setWeight (extendWeight wReal) (samBase G.cycleMatroid wSample)
          ∂(expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam) =
        setWeight (fun x ↦ (lam x)⁻¹) (samBase G.cycleMatroid wSample) := fun wSample ↦
    integral_setWeight_expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite hlamM
      (samBase_isMinWeightBase G.cycleMatroid wSample).isBase.subset_ground
  have hmap : (expWeightMeasure E(G) hEfin lam).map (restrictWeight eG.subset) =
      expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam :=
    expWeightMeasure_map_restrict G.cycleMatroid.ground_finite hEfin eG.subset hlam
  have hpre : restrictWeight eG.subset ⁻¹' firstChosenEvent G.cycleMatroid.E eM =
      firstChosenEvent E(G) e := by
    ext w
    simp only [Set.mem_preimage, mem_firstChosenEvent_iff, restrictWeight_apply]
    constructor
    · intro h f hfe
      have hne : (⟨f.1, eG.symm ▸ f.2⟩ : G.cycleMatroid.E) ≠ eM :=
        fun heq ↦ hfe (Subtype.ext (congrArg (Subtype.val : G.cycleMatroid.E → β) heq))
      exact h ⟨f.1, eG.symm ▸ f.2⟩ hne
    · intro h f hfe
      have hne : (⟨f.1, eG.subset f.2⟩ : E(G)) ≠ e :=
        fun heq ↦ hfe (Subtype.ext (congrArg (Subtype.val : E(G) → β) heq))
      exact h ⟨f.1, eG.subset f.2⟩ hne
  have hmeas_fc : MeasurableSet (firstChosenEvent G.cycleMatroid.E eM) :=
    measurableSet_firstChosenEvent G.cycleMatroid.E G.cycleMatroid.ground_finite eM
  have hmap_cond :
      ((expWeightMeasure E(G) hEfin lam)[|firstChosenEvent E(G) e]).map (restrictWeight eG.subset) =
        (expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam)[|
          firstChosenEvent G.cycleMatroid.E eM] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
      ← hpre, ← Measure.map_apply (measurable_restrictWeight eG.subset) hmeas_fc,
      ← Measure.restrict_map (measurable_restrictWeight eG.subset) hmeas_fc, hmap]
    exact (measurable_restrictWeight eG.subset).aemeasurable
  have h_ae_meas : AEStronglyMeasurable
      (fun wSample ↦ setWeight (fun x ↦ (lam x)⁻¹) (alg wSample))
      ((expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam)[|
        firstChosenEvent G.cycleMatroid.E eM]) := by
    have h1 := aestronglyMeasurable_setWeight_of_isMinWeightBase G.cycleMatroid hlamM
      (fun x ↦ (lam x)⁻¹) halg
    exact h1.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have h_ae_eq :
      (fun wSample ↦ setWeight (fun x ↦ (lam x)⁻¹) (alg wSample)) =ᵐ[
        (expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam)[|
          firstChosenEvent G.cycleMatroid.E eM]]
      (fun wSample ↦ setWeight (fun x ↦ (lam x)⁻¹) (samBase G.cycleMatroid wSample)) := by
    have hinj :=
      (ProbabilityTheory.cond_absolutelyContinuous
        (s := firstChosenEvent G.cycleMatroid.E eM)).ae_le
        (ae_injective_expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite hlamM)
    filter_upwards [hinj] with wSample hw
    rw [samBase_eq_of_injective G.cycleMatroid hw (halg wSample)]
  have hint_eq :
      (∫ wSample, setWeight (fun x ↦ (lam x)⁻¹) E(T_alg wSample)
          ∂((expWeightMeasure E(G) hEfin lam)[|firstChosenEvent E(G) e])) =
        ∫ wSample, setWeight (fun x ↦ (lam x)⁻¹) (samBase G.cycleMatroid wSample)
          ∂((expWeightMeasure G.cycleMatroid.E G.cycleMatroid.ground_finite lam)[|
            firstChosenEvent G.cycleMatroid.E eM]) := by
    rw [← integral_congr_ae h_ae_eq, ← hmap_cond,
      integral_map (measurable_restrictWeight eG.subset).aemeasurable (hmap_cond.symm ▸ h_ae_meas)]
    congr 1
    ext wSample
    dsimp only [alg]
    have hw : (fun x : E(G) ↦ restrictWeight eG.subset wSample ⟨x.1, eG.symm ▸ x.2⟩) = wSample := by
      ext x
      rw [restrictWeight_apply]
    rw [hw]
  have hgraph := graph_conditional_sam_sub_inv_eq G hloop hlam eM
  simp_rw [hcastSam] at hgraph
  simp_rw [hcast]
  rw [hint_eq]
  exact hgraph

/-- **Lemma 6 (`lemma_contract_opt`, `main.tex:445-451`).** For every connected loopless finite-edge
multigraph `G` with positive exponential rates `lam`, any expected-weight MST `T` of `G`, any edge
`e ∈ E(G)`, and any exchange edge `f` for `(T, e)` (`f = e` if `e ∈ E(T)`, or a maximum
expected-weight edge on `T`'s fundamental path for `e` otherwise),
`𝔼[OPT(G, λ)] - 1 / λ_f = 𝔼[OPT(G / e, λ_{G/e})]`. -/
theorem graph_contract_opt_sub_inv_eq (G : Graph α β) [Finite E(G)] (hG : G.Connected)
    (hloop : G.Loopless) {lam : β → ℝ} (hlam : ∀ x ∈ E(G), 0 < lam x) {T : Graph α β}
    (hT : IsMinSpanningTree G (fun x ↦ (lam x)⁻¹) T) {e f : β} (heE : e ∈ E(G))
    (hf : IsExchangeElem G.cycleMatroid (fun x ↦ (lam x)⁻¹) E(T) e f) :
    graphOptExpectedCost G lam - (lam f)⁻¹ =
      graphOptExpectedCost (contractEdgeLoopless G e) lam := by
  have _ : G.cycleMatroid.Loopless := cycleMatroid_loopless_of_graph_loopless hloop
  have hlamM : ∀ x ∈ G.cycleMatroid.E, 0 < lam x :=
    fun x hx ↦ hlam x (Graph.cycleMatroid_ground G ▸ hx)
  have hB : IsMinWeightBase G.cycleMatroid (fun x ↦ (lam x)⁻¹) E(T) :=
    (isMinSpanningTree_iff_isMinWeightBase hG (fun x ↦ (lam x)⁻¹) hT.isSpanningTree).mp hT
  have h := matroid_contract_opt_sub_inv_eq G.cycleMatroid hlamM hB
    (Graph.cycleMatroid_ground G ▸ heE) hf
  rw [graphOptExpectedCost, graphOptExpectedCost, h]
  exact (optExpectedCost_eq_of_matroid_eq (cycleMatroid_contractEdgeLoopless G e) lam).symm

/-- Pure graph-path version of Lemma 6 (`lemma_contract_opt`, `main.tex:445-451`) for an edge
`e ∉ E(T)` linking `u` and `v`: if `p` is the `{u, v}`-path in an expected-weight MST `T` and
`f ∈ p.edges` attains the maximum expected weight `(lam g)⁻¹` along `p`, then
`𝔼[OPT(G, λ)] - 1 / λ_f = 𝔼[OPT(G / e, λ_{G/e})]`. -/
theorem graph_contract_opt_sub_inv_eq_of_path (G : Graph α β) [Finite E(G)] (hG : G.Connected)
    (hloop : G.Loopless) {lam : β → ℝ} (hlam : ∀ x ∈ E(G), 0 < lam x) {T : Graph α β}
    (hT : IsMinSpanningTree G (fun x ↦ (lam x)⁻¹) T) {e : β} {u v : α} (he : G.IsLink e u v)
    (heT : e ∉ E(T)) {p : T.Walk u v} (hp : p.IsPath) {f : β} (hf : f ∈ p.edges)
    (hmax : ∀ g ∈ p.edges, (lam g)⁻¹ ≤ (lam f)⁻¹) :
    graphOptExpectedCost G lam - (lam f)⁻¹ =
      graphOptExpectedCost (contractEdgeLoopless G e) lam := by
  have hfc := path_edges_eq_fundCircuit_sdiff hT.isSpanningTree he heT hp
  have hex : IsExchangeElem G.cycleMatroid (fun x ↦ (lam x)⁻¹) E(T) e f := by
    rw [isExchangeElem_iff]
    refine Or.inr ⟨heT, hfc ▸ hf, fun g hg ↦ hmax g ?_⟩
    have : g ∈ {x : β | x ∈ p.edges} := hfc.symm ▸ hg
    exact this
  exact graph_contract_opt_sub_inv_eq G hG hloop hlam hT he.edge_mem hex

/-- **Lemma 7 (`upper_bound_thm`, `main.tex:474-480`).** For every connected loopless finite-edge
multigraph `G`, the worst-case performance ratio of `SAM` over all positive exponential rates is
at most `|B(G)|`: `sup_{λ > 0} α(G, λ) ≤ |B(G)|`. -/
theorem graph_sup_samRatio_le (G : Graph α β) [Finite E(G)] (hloop : G.Loopless) :
    sSup {r : ℝ | ∃ lam : β → ℝ, (∀ e ∈ E(G), 0 < lam e) ∧ graphSamRatio G lam = r} ≤
      (maxBondCard G : ℝ) := by
  have _ : G.cycleMatroid.Loopless := cycleMatroid_loopless_of_graph_loopless hloop
  rw [maxBondCard_eq_maxCocircuitCard]
  have hset : {r : ℝ | ∃ lam : β → ℝ, (∀ e ∈ E(G), 0 < lam e) ∧ graphSamRatio G lam = r} =
      {r : ℝ | ∃ lam : β → ℝ, (∀ e ∈ G.cycleMatroid.E, 0 < lam e) ∧
        samRatio G.cycleMatroid lam = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Graph.cycleMatroid_ground, graphSamRatio]
  rw [hset]
  exact matroid_sup_samRatio_le G.cycleMatroid

/-- **Lemma 8 (`lower_bound_thm`, `main.tex:518-524`).** For every connected loopless finite-edge
multigraph `G`, the worst-case performance ratio of `SAM` over all positive exponential rates is
at least `|B(G)|`: `sup_{λ > 0} α(G, λ) ≥ |B(G)|`. -/
theorem graph_sup_samRatio_ge (G : Graph α β) [Finite E(G)] (hloop : G.Loopless) :
    (maxBondCard G : ℝ) ≤
      sSup {r : ℝ | ∃ lam : β → ℝ, (∀ e ∈ E(G), 0 < lam e) ∧ graphSamRatio G lam = r} := by
  have _ : G.cycleMatroid.Loopless := cycleMatroid_loopless_of_graph_loopless hloop
  rw [maxBondCard_eq_maxCocircuitCard]
  have hset : {r : ℝ | ∃ lam : β → ℝ, (∀ e ∈ E(G), 0 < lam e) ∧ graphSamRatio G lam = r} =
      {r : ℝ | ∃ lam : β → ℝ, (∀ e ∈ G.cycleMatroid.E, 0 < lam e) ∧
        samRatio G.cycleMatroid lam = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Graph.cycleMatroid_ground, graphSamRatio]
  rw [hset]
  exact matroid_sup_samRatio_ge G.cycleMatroid

/-- **Theorem 1 (`main_thm_graphs`, `main.tex:403-410`).** For every connected loopless finite-edge
multigraph `G` with `b = |B(G)|`:
1. For all positive exponential edge-weight rates `lam`, `𝔼[SAM(G, λ)] ≤ b · 𝔼[OPT(G, λ)]`.
2. For all `ε > 0`, there exist positive exponential edge-weight rates `lam` such that
   `𝔼[SAM(G, λ)] ≥ (b - ε) · 𝔼[OPT(G, λ)]`. -/
theorem graph_sam_approximation_and_tightness (G : Graph α β) [Finite E(G)] (hloop : G.Loopless) :
    (∀ lam : β → ℝ, (∀ e ∈ E(G), 0 < lam e) →
      graphSamExpectedCost G lam ≤ (maxBondCard G : ℝ) * graphOptExpectedCost G lam) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ lam : β → ℝ, (∀ e ∈ E(G), 0 < lam e) ∧
        ((maxBondCard G : ℝ) - ε) * graphOptExpectedCost G lam ≤ graphSamExpectedCost G lam) := by
  have _ : G.cycleMatroid.Loopless := cycleMatroid_loopless_of_graph_loopless hloop
  rw [maxBondCard_eq_maxCocircuitCard]
  refine ⟨fun lam hlam ↦ ?_, fun ε hε ↦ ?_⟩
  · exact matroid_sam_expectedCost_le G.cycleMatroid
      fun e he ↦ hlam e (Graph.cycleMatroid_ground G ▸ he)
  · obtain ⟨lam, hlam, htight⟩ := matroid_sam_expectedCost_tight G.cycleMatroid hε
    exact ⟨lam, fun e he ↦ hlam e (Graph.cycleMatroid_ground G ▸ he), htight⟩

end GraphMainTheorems

section Section4Examples

/-- **Section 4 first illustrative example (`main.tex:391-394`).** On the 2-vertex, 2-parallel-edge
multigraph with deterministic edge `1` and stochastic edge taking weight `0` with probability
`1 - 1/M` and `M^2` with probability `1/M` (`M ≥ 2`):
- the adaptive optimum is `1 / M`,
- the non-adaptive optimum is `min(1, M) = 1`,
- the single-sample algorithm `SAM` picks the stochastic edge with probability `1 - 1/M` and
  incurs expected cost `(1 - 1/M) * M + (1/M) * 1 = M - 1 + 1/M`. -/
theorem adaptive_vs_nonadaptive_gap_example {M : ℝ} (hM : 2 ≤ M) :
    (1 - 1 / M) * min 1 0 + (1 / M) * min 1 (M ^ 2) = 1 / M ∧
    min 1 ((1 - 1 / M) * 0 + (1 / M) * (M ^ 2)) = 1 ∧
    (1 - 1 / M) * ((1 - 1 / M) * 0 + (1 / M) * (M ^ 2)) + (1 / M) * 1 = M - 1 + 1 / M := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have h1leM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
  have h1leM : (1 : ℝ) ≤ M := by linarith
  have hexp2 : (1 - 1 / M) * 0 + 1 / M * M ^ 2 = M := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_eq_left h1leM2]
    ring
  · rw [hexp2, min_eq_left h1leM]
  · rw [hexp2]
    field_simp

/-- **Section 4 symmetric-distribution example (`main.tex:396`).** On the 2-vertex, 2-parallel-edge
multigraph with deterministic edge `1` and symmetric stochastic edge taking `0` or `M > 2` each
with probability `1/2`: the non-adaptive optimum is `1`, while the expected cost of `SAM` is
`(1/2) * (M/2) + (1/2) * 1 = M / 4 + 1 / 2`, which grows unboundedly with `M`. -/
theorem symmetric_distribution_gap_example {M : ℝ} (hM : 2 < M) :
    min 1 ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * M) = 1 ∧
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * M) + (1 / 2 : ℝ) * 1 = M / 4 + 1 / 2 := by
  have hexp2 : (1 / 2 : ℝ) * 0 + 1 / 2 * M = M / 2 := by ring
  refine ⟨?_, ?_⟩
  · rw [hexp2, min_eq_left (by linarith)]
  · rw [hexp2]; ring

end Section4Examples

section NonVacuityWitnesses

/-- Concrete 3-vertex, 4-edge connected loopless multigraph: a triangle on `Fin 3` with a doubled
edge between vertices `0` and `1` (edges `0, 1` link `0` and `1`; edge `2` links `1` and `2`;
edge `3` links `0` and `2`). -/
private def doubledTriangleGraph : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  IsLink e u v :=
    match e with
    | ⟨0, _⟩ => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    | ⟨1, _⟩ => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    | ⟨2, _⟩ => (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    | ⟨3, _⟩ => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  isLink_symm e _ := ⟨fun u v h ↦ by
    fin_cases e <;> simp only at h ⊢ <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e a b c d hab hcd := by
    fin_cases e <;> simp only at hab hcd <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink _ _ _ _ := trivial

/-- **Intended-domain joint non-vacuity witness for multigraphs.** The 3-vertex, 4-edge loopless
connected multigraph `doubledTriangleGraph` jointly satisfies all hypotheses of Theorem 1 and
Lemmas 1–8, with `|V| = 3 > 2`, `|E| = 4`, maximum bond size `|B(G)| = 3`, and positive optimal
expected cost under unit exponential rates. -/
theorem exists_nontrivial_multigraph_witness :
    ∃ G : Graph (Fin 3) (Fin 4),
      G.Connected ∧ G.Loopless ∧ 2 < V(G).ncard ∧ E(G).ncard = 4 ∧
      maxBondCard G = 3 ∧
      0 < graphOptExpectedCost G (fun _ ↦ 1) ∧
      graphSamExpectedCost G (fun _ ↦ 1) ≤ 3 * graphOptExpectedCost G (fun _ ↦ 1) := by
  let G := doubledTriangleGraph
  have h0 : G.IsLink 0 0 1 := Or.inl ⟨rfl, rfl⟩
  have h1 : G.IsLink 1 0 1 := Or.inl ⟨rfl, rfl⟩
  have h2 : G.IsLink 2 1 2 := Or.inl ⟨rfl, rfl⟩
  have h3 : G.IsLink 3 0 2 := Or.inl ⟨rfl, rfl⟩
  have hVeq : V(G) = Set.univ := rfl
  have hEeq : E(G) = Set.univ := by
    ext e
    simp only [Set.mem_univ, iff_true]
    fin_cases e
    · exact h0.edge_mem
    · exact h1.edge_mem
    · exact h2.edge_mem
    · exact h3.edge_mem
  have hconn : G.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
    have hr01 : G.Reachable 0 1 := h0.reachable
    have hr12 : G.Reachable 1 2 := h2.reachable
    have hr02 : G.Reachable 0 2 := h3.reachable
    fin_cases x <;> fin_cases y
    · exact Graph.Reachable.refl trivial
    · exact hr01
    · exact hr02
    · exact hr01.symm
    · exact Graph.Reachable.refl trivial
    · exact hr12
    · exact hr02.symm
    · exact hr12.symm
    · exact Graph.Reachable.refl trivial
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    fin_cases e <;> simp only [G, doubledTriangleGraph, Graph.IsLoopAt] at hx <;>
      rcases hx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega⟩
  have hVcard : V(G).ncard = 3 := by rw [hVeq, Set.ncard_univ, Nat.card_fin]
  have hEcard : E(G).ncard = 4 := by rw [hEeq, Set.ncard_univ, Nat.card_fin]
  -- Compute `maxBondCard G = 3`.
  have hcut0 : G.edgeCut ({0} : Set (Fin 3)) = ({0, 1, 3} : Set (Fin 4)) := by
    ext e
    simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases e
    · constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨0, 1, h0, rfl, by decide⟩
    · constructor
      · intro _; exact Or.inr (Or.inl rfl)
      · intro _; exact ⟨0, 1, h1, rfl, by decide⟩
    · constructor
      · rintro ⟨a, b, hab, rfl, hb⟩
        simp only [G, doubledTriangleGraph] at hab
        rcases hab with ⟨h1', _⟩ | ⟨h1', _⟩ <;> omega
      · intro h; simp at h
    · constructor
      · intro _; exact Or.inr (Or.inr rfl)
      · intro _; exact ⟨0, 2, h3, rfl, by decide⟩
  have hbond0 : G.IsBond ({0, 1, 3} : Set (Fin 4)) := by
    rw [← hcut0, hconn.isBond_edgeCut_iff (subset_univ _)]
    refine ⟨Graph.connected_of_vertexSet_eq_singleton (x := (0 : Fin 3)) (by simp), ?_⟩
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨1, by simp [hVeq]⟩, fun x y hx hy ↦ ?_⟩
    simp only [Graph.vertexSet_induce, hVeq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hx hy
    have hlink2 : (G.induce (Set.univ \ {0})).IsLink 2 1 2 := by
      rw [Graph.induce_isLink]
      exact ⟨h2, by simp, by simp⟩
    fin_cases x <;> fin_cases y <;> try contradiction
    · exact Graph.Reachable.refl (by simp [hVeq])
    · exact hlink2.reachable
    · exact hlink2.reachable.symm
    · exact Graph.Reachable.refl (by simp [hVeq])
  have hbond_card : ({0, 1, 3} : Set (Fin 4)).ncard = 3 := by
    have : ({0, 1, 3} : Set (Fin 4)) = (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext x; simp
    rw [this, Set.ncard_coe_finset]
    decide
  have hmax_ge : 3 ≤ maxBondCard G :=
    (le_of_eq hbond_card.symm).trans (ncard_le_maxBondCard G hbond0)
  have hmax_le : maxBondCard G ≤ 3 := by
    have hVnt : V(G).Nontrivial := ⟨0, trivial, 1, trivial, by decide⟩
    obtain ⟨B, hB, hBcard⟩ := exists_isBond_ncard_eq_maxBondCard G hconn hVnt
    rw [← hBcard]
    by_contra hgt
    push Not at hgt
    have hB4 : B.ncard = 4 := by
      have hBsub : B ⊆ E(G) :=
        Graph.cycleMatroid_ground G ▸ (Graph.cycleMatroid_isCocircuit_iff.mpr hB).subset_ground
      have hle := Set.ncard_le_ncard hBsub (Set.toFinite E(G))
      rw [hEcard] at hle
      omega
    have hBeq : B = Set.univ := Set.eq_of_subset_of_ncard_le (subset_univ B)
      (by rw [Set.ncard_univ, Nat.card_fin, hB4]) Set.finite_univ
    have hsub : ({0, 1, 3} : Set (Fin 4)) ⊆ B := by rw [hBeq]; exact subset_univ _
    have hB_eq_cut : B = ({0, 1, 3} : Set (Fin 4)) := by
      have hB_cc := Graph.cycleMatroid_isCocircuit_iff.mpr hB
      have h0_cc := Graph.cycleMatroid_isCocircuit_iff.mpr hbond0
      exact hB_cc.eq_of_superset_isCircuit h0_cc hsub
    rw [hB_eq_cut, hbond_card] at hB4
    omega
  have hmax_eq : maxBondCard G = 3 := le_antisymm hmax_le hmax_ge
  have hVnt : V(G).Nontrivial := ⟨0, trivial, 1, trivial, by decide⟩
  have _ : G.cycleMatroid.RankPos := cycleMatroid_rankPos_of_connected hconn hVnt
  have hopt_pos : 0 < graphOptExpectedCost G (fun _ ↦ 1) :=
    optExpectedCost_pos G.cycleMatroid fun _ _ ↦ zero_lt_one
  have hmain := (graph_sam_approximation_and_tightness G hloop).1 (fun _ ↦ 1)
    fun _ _ ↦ zero_lt_one
  rw [hmax_eq] at hmain
  exact ⟨G, hconn, hloop, by omega, hEcard, hmax_eq, hopt_pos, by norm_num at hmain ⊢; exact hmain⟩

/-- **Intended-domain joint non-vacuity witness for non-graphic matroids.** The uniform matroid
`U_{2, 4}` (`Matroid.unif 2 4`) is finite and loopless of rank `2`, ground size `4`, and maximum
cocircuit size `c*(U_{2, 4}) = 3`, jointly satisfying Theorem 2 and all matroid lemmas. -/
theorem exists_nontrivial_uniform_matroid_witness :
    (Matroid.unif 2 4).Finite ∧ (Matroid.unif 2 4).Loopless ∧
      (Matroid.unif 2 4).rank = 2 ∧ (Matroid.unif 2 4).E.ncard = 4 ∧
      maxCocircuitCard (Matroid.unif 2 4) = 3 ∧
      0 < optExpectedCost (Matroid.unif 2 4) (fun _ ↦ 1) ∧
      samExpectedCost (Matroid.unif 2 4) (fun _ ↦ 1) ≤
        3 * optExpectedCost (Matroid.unif 2 4) (fun _ ↦ 1) := by
  let M : Matroid (Fin 4) := Matroid.unif 2 4
  have hfin : M.Finite := inferInstance
  have hloop : M.Loopless := by
    rw [Matroid.loopless_iff_forall_isCircuit]
    intro C hC
    rw [Matroid.unif_isCircuit_iff] at hC
    have hfinC : C.Finite := Set.toFinite C
    have hnc : C.ncard = 3 := by
      have h3 : ((C.ncard : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := by
        rw [hfinC.cast_ncard_eq, hC]
        norm_num
      exact ENat.natCast_inj.mp h3
    exact (Set.one_lt_ncard hfinC).mp (by omega)
  have hrank : M.rank = 2 := by simp [M, Matroid.unif_rank_eq]
  have hEcard : M.E.ncard = 4 := by
    simp [M, Matroid.unif_ground, Set.ncard_univ]
  have hcoc_eq : ∀ K : Set (Fin 4), M.IsCocircuit K ↔ K.ncard = 3 := by
    intro K
    rw [Matroid.isCocircuit_def, show M✶ = Matroid.unif 2 4 from Matroid.unif_dual_eq (by omega),
      Matroid.unif_isCircuit_iff]
    have hfinK : K.Finite := Set.toFinite K
    rw [hfinK.encard_eq_coe]
    norm_cast
  have hK0 : M.IsCocircuit ({0, 1, 2} : Set (Fin 4)) := by
    rw [hcoc_eq]
    have : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext x; simp
    rw [this, Set.ncard_coe_finset]
    decide
  have hK0card : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := (hcoc_eq _).mp hK0
  have _ : M.RankPos := Matroid.rankPos_iff_exists_isCocircuit.mpr ⟨_, hK0⟩
  have hmax : maxCocircuitCard M = 3 := by
    refine le_antisymm ?_ (hK0card ▸ ncard_le_maxCocircuitCard M hK0)
    obtain ⟨K, hK, hcard⟩ := exists_isCocircuit_ncard_eq_maxCocircuitCard M
    rw [← hcard, (hcoc_eq K).mp hK]
  have hopt_pos : 0 < optExpectedCost M (fun _ ↦ 1) :=
    optExpectedCost_pos M fun _ _ ↦ zero_lt_one
  have hmain := matroid_sam_expectedCost_le M (lam := fun _ ↦ 1) fun _ _ ↦ zero_lt_one
  rw [hmax] at hmain
  exact ⟨hfin, hloop, hrank, hEcard, hmax, hopt_pos, by norm_num at hmain ⊢; exact hmain⟩

end NonVacuityWitnesses

end Papers.arxiv_2409_16119
