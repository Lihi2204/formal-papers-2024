module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ApproxMMS
public import Papers.arxiv_2409_01963.Charity
public import Papers.arxiv_2409_01963.ComplexityMain
public import Papers.arxiv_2409_01963.MMSAndEF1
public import Papers.arxiv_2409_01963.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Domain Witnesses

This module constructs a concrete, heterogeneous, non-degenerate 3-agent 6-item additive fair
division instance (`witnessRaw` / `witnessValuation`) in which every agent has strictly positive
maximin share (`mmsValue ≥ 10`), and verifies that the paper's main existential and complexity
theorems jointly instantiate on this intended-domain object without vacuity.

## Main definitions

* `Papers.arxiv_2409_01963.witnessRaw`: 3-agent 6-item heterogeneous integer valuation matrix.
* `Papers.arxiv_2409_01963.witnessValuation`: induced `AdditiveValuation 3 6 ℝ`.

## Main results

* `Papers.arxiv_2409_01963.witnessValuation_mmsValue_ge_ten`: every agent has `mmsValue ≥ 10`.
* `Papers.arxiv_2409_01963.witness_existential_theorems`: joint non-vacuous instantiation of
  Theorems `thm:2-3-mms`, `thm:efx+MMS-1`, `thm:efx+MMS-2`, and `thm:ef1+MMS`.
* `Papers.arxiv_2409_01963.witness_complexity_theorems`: joint non-vacuous instantiation of
  Theorems `thm:pseudo-poly`, `thm:poly`, and `thm:polyEF1` with strictly positive agent values.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

/-- Concrete 3-agent 6-item heterogeneous integer valuation matrix with `MMS = 10` per agent. -/
@[expose] def witnessRaw : RawInstance :=
  [[6, 4, 5, 5, 3, 7],
   [8, 2, 4, 6, 9, 1],
   [3, 7, 6, 4, 5, 5]]

/-- `witnessRaw` is a valid `3 × 6` integer valuation matrix. -/
theorem witnessRaw_valid : IsValidInstance 3 6 witnessRaw := by
  refine ⟨rfl, fun row hrow => ?_⟩
  simp only [witnessRaw, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> rfl

/-- Real-valued `AdditiveValuation` induced by `witnessRaw`. -/
def witnessValuation : AdditiveValuation 3 6 ℝ :=
  toAdditiveValuation witnessRaw witnessRaw_valid

/-- The three agents in `witnessValuation` have pairwise distinct valuation profiles. -/
theorem witnessValuation_heterogeneous :
    witnessValuation.weight 0 0 ≠ witnessValuation.weight 1 0 ∧
    witnessValuation.weight 1 0 ≠ witnessValuation.weight 2 0 ∧
    witnessValuation.weight 0 0 ≠ witnessValuation.weight 2 0 := by
  have h0 : witnessValuation.weight 0 0 = 6 := by
    dsimp only [witnessValuation]; rw [toAdditiveValuation_weight]; norm_num [witnessRaw]
  have h1 : witnessValuation.weight 1 0 = 8 := by
    dsimp only [witnessValuation]; rw [toAdditiveValuation_weight]; norm_num [witnessRaw]
  have h2 : witnessValuation.weight 2 0 = 3 := by
    dsimp only [witnessValuation]; rw [toAdditiveValuation_weight]; norm_num [witnessRaw]
  rw [h0, h1, h2]
  norm_num

/-- Every agent in `witnessValuation` has maximin share at least `10` (witnessed by the pairing
partition `{0, 1}, {2, 3}, {4, 5}`). -/
theorem witnessValuation_mmsValue_ge_ten (i : Fin 3) :
    10 ≤ mmsValue witnessValuation (by decide : 0 < 3) i := by
  let assign : Fin 6 → Fin 3 := fun g => ⟨g.val / 2, by omega⟩
  refine le_mmsValue_of_partition witnessValuation (by decide : 0 < 3) i
    (BundleAllocation.isComplete_ofAssignment assign) fun j => ?_
  have hweight : ∀ (a : Fin 3) (g : Fin 6),
      witnessValuation.weight a g = (((witnessRaw.getD a.val []).getD g.val 0 : ℕ) : ℝ) :=
    toAdditiveValuation_weight witnessRaw witnessRaw_valid
  unfold AdditiveValuation.bundleVal
  have hsum_eq : ∑ g ∈ (BundleAllocation.ofAssignment assign).bundle j,
      witnessValuation.weight i g =
      ∑ g : Fin 6, if g.val / 2 = j.val then witnessValuation.weight i g else 0 := by
    rw [← Finset.sum_filter]
    congr 1
  rw [hsum_eq, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp only [hweight] <;> norm_num [witnessRaw]

/-- Joint non-vacuous instantiation of Theorems `thm:2-3-mms`, `thm:efx+MMS-1`, `thm:efx+MMS-2`,
and `thm:ef1+MMS` on `witnessValuation`, confirming strictly positive bundle values (`≥ 20/3`)
for every agent. -/
theorem witness_existential_theorems :
    let hn : 0 < 3 := by decide
    (∀ i : Fin 3, (20 : ℝ) / 3 ≤
      witnessValuation.bundleVal i ((approxMMS witnessValuation hn).bundle i)) ∧
    (IsEFX witnessValuation (approxMMSandEFX witnessValuation hn) ∧
      ∀ i : Fin 3, (20 : ℝ) / 3 ≤
        witnessValuation.bundleVal i ((approxMMSandEFX witnessValuation hn).bundle i)) ∧
    (∃ X : BundleAllocation 3 6,
      IsEFX witnessValuation X ∧
      IsApproxMMS witnessValuation hn
        (max (2 / 3) (1 / (2 - ((pool X).card : ℝ) / 3))) X ∧
      (∀ i : Fin 3, witnessValuation.bundleVal i (pool X) ≤
        witnessValuation.bundleVal i (X.bundle i)) ∧
      (pool X).card < (envySources witnessValuation X).card) ∧
    ((approxMMSandEF1 witnessValuation hn).IsComplete ∧
      IsEF1 witnessValuation (approxMMSandEF1 witnessValuation hn) ∧
      ∀ i : Fin 3, (20 : ℝ) / 3 ≤
        witnessValuation.bundleVal i ((approxMMSandEF1 witnessValuation hn).bundle i)) := by
  intro hn
  have h1 := approxMMS_spec witnessValuation hn
  have h2 := approxMMSandEFX_spec witnessValuation hn
  have h3 := exists_efx_max_two_thirds_charity_mms witnessValuation hn
  have h4 := approxMMSandEF1_spec witnessValuation hn
  refine ⟨fun i => ?_, ⟨h2.1, fun i => ?_⟩, h3, ⟨h4.1, h4.2.1, fun i => ?_⟩⟩
  · have hm := (isApproxMMS_iff ..).1 h1.2 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    linarith
  · have hm := (isApproxMMS_iff ..).1 h2.2 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    linarith
  · have hm := (isApproxMMS_iff ..).1 h4.2.2 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    linarith

/-- Joint non-vacuous instantiation of the four main complexity theorems (`thm:pseudo-poly`,
`thm:poly`, and both halves of `thm:polyEF1`) on `witnessRaw` at `ε = 1/6, δ = 1/10`, witnessing
strictly positive agent bundle values (`≥ 5`). -/
theorem witness_complexity_theorems :
    (∃ pa : List (Option ℕ), ∃ hpa : IsValidPartialAlloc 3 6 pa,
      IsEFX witnessValuation (toBundleAllocation pa hpa) ∧
      ∀ i : Fin 3, 5 ≤ witnessValuation.bundleVal i ((toBundleAllocation pa hpa).bundle i)) ∧
    (∃ pa : List (Option ℕ), ∃ hpa : IsValidPartialAlloc 3 6 pa,
      IsApproxEFX witnessValuation (9 / 10) (toBundleAllocation pa hpa) ∧
      ∀ i : Fin 3, 5 ≤ witnessValuation.bundleVal i ((toBundleAllocation pa hpa).bundle i)) ∧
    (∃ pa : List (Option ℕ), ∃ hpa : IsValidPartialAlloc 3 6 pa,
      (toBundleAllocation pa hpa).IsComplete ∧
      IsEF1 witnessValuation (toBundleAllocation pa hpa) ∧
      ∀ i : Fin 3, 5 ≤ witnessValuation.bundleVal i ((toBundleAllocation pa hpa).bundle i)) ∧
    (∃ pa : List (Option ℕ), ∃ hpa : IsValidPartialAlloc 3 6 pa,
      (toBundleAllocation pa hpa).IsComplete ∧
      IsApproxEF1 witnessValuation (9 / 10) (toBundleAllocation pa hpa) ∧
      ∀ i : Fin 3, 5 ≤ witnessValuation.bundleVal i ((toBundleAllocation pa hpa).bundle i)) := by
  have hε : (0 : ℝ) < 1 / 6 := by norm_num
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  have hn : 0 < 3 := by decide
  obtain ⟨f1, _, hf1⟩ := exists_pseudoPoly_efx_approxMMS hε
  obtain ⟨hpa1, hefx1, hmms1⟩ := hf1 hn witnessRaw witnessRaw_valid
  obtain ⟨f2, _, hf2⟩ := exists_poly_approxEFX_approxMMS hε hδ
  obtain ⟨hpa2, hefx2, hmms2⟩ := hf2 hn witnessRaw witnessRaw_valid
  obtain ⟨f3, _, hf3⟩ := exists_pseudoPoly_ef1_approxMMS hε
  obtain ⟨hpa3, hcomp3, hef13, hmms3⟩ := hf3 hn witnessRaw witnessRaw_valid
  obtain ⟨f4, _, hf4⟩ := exists_poly_approxEF1_approxMMS hε hδ
  obtain ⟨hpa4, hcomp4, hef14, hmms4⟩ := hf4 hn witnessRaw witnessRaw_valid
  refine ⟨⟨f1 witnessRaw, hpa1, hefx1, fun i => ?_⟩,
    ⟨f2 witnessRaw, hpa2, by norm_num at hefx2; exact hefx2, fun i => ?_⟩,
    ⟨f3 witnessRaw, hpa3, hcomp3, hef13, fun i => ?_⟩,
    ⟨f4 witnessRaw, hpa4, hcomp4, by norm_num at hef14; exact hef14, fun i => ?_⟩⟩
  · have hm := (isApproxMMS_iff ..).1 hmms1 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    dsimp only [witnessValuation] at h10 ⊢; linarith
  · have hm := (isApproxMMS_iff ..).1 hmms2 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    dsimp only [witnessValuation] at h10 ⊢; linarith
  · have hm := (isApproxMMS_iff ..).1 hmms3 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    dsimp only [witnessValuation] at h10 ⊢; linarith
  · have hm := (isApproxMMS_iff ..).1 hmms4 i
    have h10 := witnessValuation_mmsValue_ge_ten i
    dsimp only [witnessValuation] at h10 ⊢; linarith

end Papers.arxiv_2409_01963
