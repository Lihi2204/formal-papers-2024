module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, "Enhanced Deterministic
   Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint
   with Linear Query Complexity", arXiv:2405.12252, https://arxiv.org/abs/2405.12252. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12252.Analysis
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source-Discrepancy Counterexamples and Non-Monotone Joint Non-Vacuity Witnesses

This module provides two complementary verification components for the formalization of
`arXiv:2405.12252`:

1. **Public counterexamples to literal Algorithm 1 (`main.tex:251`)**:
   Algorithm 1 (`\EDL`, `main.tex:214-256`) returns `S = argmax_{T ∈ {X, Y}} f(T)` without
   comparing against the best singleton `{e*}`, whereas the proofs of Lemma 1 (`main.tex:363,405`)
   and Theorem 1 (`main.tex:539`) implicitly rely on `f {r} ≤ f S`. We exhibit an explicit
   3-element `SMKInstance` (with non-negative, normalized, monotone, submodular `f`, positive
   costs `≤ B = 1`, and unique optimal solution `O = {2}` satisfying `c 2 < (1 - \epsilon') B`)
   such that for **every** `\epsilon ∈ (0, 1)`, **every** valid `19`-approximation preprocessing
   value `M ∈ [f O / 19, f O]`, and **every** ground-set ordering `xs` covering `Fin 3`, literal
   Algorithm 1 produces `(5 + \epsilon) * f S < f O` (in fact `f O / f S = 28 / (3 \epsilon)`).
   This proves that both Lemma 1 (`lem:r-small`) and Theorem 1 (`theo:dla`) are false for literal
   Algorithm 1 as stated, motivating the sharp singleton-inclusion repair (`edl` / `edlQuery`)
   proved in `SmallCostAnalysis.lean` and `Analysis.lean`.

2. **Joint non-vacuity witnesses on non-monotone `SMK` instances**:
   We construct explicit non-degenerate **non-monotone** weighted graph-cut `SMKInstance`s on
   `Fin 4` (`¬ Monotone f`, optimal solutions of cardinality `2`) inhabiting both the
   `c r < (1 - \epsilon') B` regime (Lemma 1 & Theorem 1) and the `c r ≥ (1 - \epsilon') B`
   regime with `O \ {r} ≠ ∅` (Lemma 2 & Theorem 1).

## Main results

* `Papers.arxiv_2405_12252.counterexample_literal_edl_phase2`: refutation of literal Algorithm 1
  for every `\epsilon ∈ (0, 1)`, every `M ∈ [1/19, 1]`, and every ordering of `Fin 3`.
* `Papers.arxiv_2405_12252.counterexample_literal_edl`: end-to-end refutation of `edlLiteral`
  for every `\epsilon ∈ (0, 1)`.
* `Papers.arxiv_2405_12252.nonvacuity_nonmonotone_r_small`: non-monotone weighted-cut witness
  inhabiting `lemma_r_small` and `theorem_edl`.
* `Papers.arxiv_2405_12252.nonvacuity_nonmonotone_r_large`: non-monotone weighted-cut witness
  inhabiting `lemma_r_large` and `theorem_edl`.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2405_12252

/-! ## Case-1 counterexample to literal Algorithm 1 (`main.tex:251`) -/

section Counterexample

/-- Cost function on `Fin 3` for the counterexample to literal Algorithm 1:
`c 0 = c 1 = (6/5) \epsilon'`, `c 2 = 1 - (11/10) \epsilon'`. -/
noncomputable def ceCost (ε : ℝ) : Fin 3 → ℝ
  | 0 => 6 / 5 * epsPrime ε
  | 1 => 6 / 5 * epsPrime ε
  | 2 => 1 - 11 / 10 * epsPrime ε

/-- Objective function on `Fin 3` for the counterexample to literal Algorithm 1:
`f({0}) = f({1}) = (3/2) \epsilon'`, `f({0, 1}) = (29/10) \epsilon'`, and element `2` contributes
`+1` additively. -/
noncomputable def ceObj (ε : ℝ) (S : Finset (Fin 3)) : ℝ :=
  (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 29 / 10 * epsPrime ε
   else if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then 3 / 2 * epsPrime ε
   else 0) +
  (if (2 : Fin 3) ∈ S then 1 else 0)

private theorem ceObj_submodular {ε : ℝ} (hε0 : 0 < ε) : IsSubmodular (ceObj ε) := by
  have hep : 0 < epsPrime ε := epsPrime_pos hε0
  intro A B
  unfold ceObj
  by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
    by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;>
    by_cases h2A : (2 : Fin 3) ∈ A <;> by_cases h2B : (2 : Fin 3) ∈ B <;>
    simp [h0A, h1A, h0B, h1B, h2A, h2B] <;> linarith

private theorem ceObj_nonneg {ε : ℝ} (hε0 : 0 < ε) (S : Finset (Fin 3)) : 0 ≤ ceObj ε S := by
  have hep : 0 < epsPrime ε := epsPrime_pos hε0
  unfold ceObj
  split_ifs <;> linarith

private theorem ceObj_empty (ε : ℝ) : ceObj ε ∅ = 0 := by
  simp [ceObj]

private theorem ceObj_monotone {ε : ℝ} (hε0 : 0 < ε) : Monotone (ceObj ε) := by
  have hep : 0 < epsPrime ε := epsPrime_pos hε0
  intro A B hAB
  unfold ceObj
  have h0 : (0 : Fin 3) ∈ A → (0 : Fin 3) ∈ B := fun h => hAB h
  have h1 : (1 : Fin 3) ∈ A → (1 : Fin 3) ∈ B := fun h => hAB h
  have h2 : (2 : Fin 3) ∈ A → (2 : Fin 3) ∈ B := fun h => hAB h
  by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
    by_cases h2A : (2 : Fin 3) ∈ A <;>
    by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases h1B : (1 : Fin 3) ∈ B <;>
    by_cases h2B : (2 : Fin 3) ∈ B <;>
    simp only [h0A, h1A, h2A, h0B, h1B, h2B, ↓reduceIte, and_self, and_true, and_false,
      or_self, or_true, or_false, add_zero, zero_add] <;>
    first | linarith | exact absurd (h0 h0A) h0B | exact absurd (h1 h1A) h1B |
      exact absurd (h2 h2A) h2B

private theorem ceCost_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (e : Fin 3) :
    0 < ceCost ε e := by
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  fin_cases e <;> simp [ceCost] <;> linarith

private theorem ceCost_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (e : Fin 3) :
    ceCost ε e ≤ 1 := by
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  fin_cases e <;> simp [ceCost] <;> linarith

/-- Concrete `SMKInstance` on `Fin 3` refuting literal Algorithm 1 for any `ε ∈ (0, 1)`. -/
noncomputable def ceInstance {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : SMKInstance (Fin 3) where
  V := Finset.univ
  f := ceObj ε
  c := ceCost ε
  B := 1
  submodular := ceObj_submodular hε0
  nonneg := ceObj_nonneg hε0
  normalized := ceObj_empty ε
  budget_pos := zero_lt_one
  cost_pos := fun e _ => ceCost_pos hε0 hε1 e
  cost_le_budget := fun e _ => ceCost_le_one hε0 hε1 e

private theorem ce_optimal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsOptimal (Finset.univ : Finset (Fin 3)) (ceObj ε) (ceCost ε) 1 {2} := by
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  refine IsOptimal.mk (isFeasible_singleton (Finset.mem_univ 2) (ceCost_le_one hε0 hε1 2)) ?_
  intro S hS
  have hf2 : ceObj ε {2} = 1 := by simp [ceObj]
  rw [hf2]
  by_cases h2 : (2 : Fin 3) ∈ S
  · have h0_not : (0 : Fin 3) ∉ S := by
      intro h0
      have hpair : ({0, 2} : Finset (Fin 3)) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0
        · exact Finset.mem_singleton.mp hx' ▸ h2
      have hcost := (modularSum_le_of_subset hpair
        fun x _ => (ceCost_pos hε0 hε1 x).le).trans hS.cost_le
      have hsum : modularSum (ceCost ε) ({0, 2} : Finset (Fin 3)) = ceCost ε 0 + ceCost ε 2 := by
        rw [modularSum, Finset.sum_pair (by decide)]
      simp only [hsum, ceCost] at hcost
      linarith
    have h1_not : (1 : Fin 3) ∉ S := by
      intro h1
      have hpair : ({1, 2} : Finset (Fin 3)) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · exact Finset.mem_singleton.mp hx' ▸ h2
      have hcost := (modularSum_le_of_subset hpair
        fun x _ => (ceCost_pos hε0 hε1 x).le).trans hS.cost_le
      have hsum : modularSum (ceCost ε) ({1, 2} : Finset (Fin 3)) = ceCost ε 1 + ceCost ε 2 := by
        rw [modularSum, Finset.sum_pair (by decide)]
      simp only [hsum, ceCost] at hcost
      linarith
    simp [ceObj, h0_not, h1_not, h2]
  · unfold ceObj
    simp only [h2, ↓reduceIte, add_zero]
    split_ifs <;> linarith

private theorem insert_empty_eq {α : Type*} [DecidableEq α] (a : α) :
    insert a (∅ : Finset α) = {a} := by
  ext x; simp

/-- Helper: when `θ > 5/4`, an inner pass starting from `(∅, ∅)` keeps `setX = ∅` and `setY = ∅`. -/
private theorem ce_pass_empty_of_high_thresh
    {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 5 / 4 < θ)
    (i : ℕ) (es : List (Fin 3)) (st : EDLState (Fin 3))
    (hX : st.setX = ∅) (hY : st.setY = ∅) (hvX : st.valX = 0) (hvY : st.valY = 0) :
    let st' := edlIterPass (ceObj ε) (ceCost ε) 1 i θ es st
    st'.setX = ∅ ∧ st'.setY = ∅ ∧ st'.valX = 0 ∧ st'.valY = 0 := by
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  induction es generalizing st with
  | nil =>
    dsimp only
    rw [edlIterPass_nil]
    exact ⟨hX, hY, hvX, hvY⟩
  | cons e es ih =>
    dsimp only
    rw [edlIterPass_cons]
    have hdens : ceObj ε {e} / ceCost ε e < θ := by
      have hce : 0 < ceCost ε e := ceCost_pos hε0 hε1 e
      rw [div_lt_iff₀ hce]
      fin_cases e <;> simp only [ceObj, ceCost, Finset.mem_singleton] <;> norm_num <;> nlinarith
    have hstep : edlElemStep (ceObj ε) (ceCost ε) 1 i θ e st = st := by
      refine edlElemStep_of_reject ?_ ?_
      · rintro ⟨_, hd⟩
        simp only [hX, hvX, insert_empty_eq, sub_zero] at hd
        linarith
      · rintro ⟨_, hd⟩
        simp only [hY, hvY, insert_empty_eq, sub_zero] at hd
        linarith
    rw [hstep]
    exact ih st hX hY hvX hvY

/-- Helper: when `140 / 129 < θ ≤ 5 / 4`, scanning a list containing `0, 1` starting from `(∅, ∅)`
puts one of `{0, 1}` in `X`, the other in `Y`, and leaves `2` out. -/
private theorem ce_pass_at_crossing
    {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hθ_lo : 140 / 129 < θ) (hθ_hi : θ ≤ 5 / 4)
    (i : ℕ) (es : List (Fin 3)) (st : EDLState (Fin 3))
    (hvalid : (st.setX = ∅ ∧ st.setY = ∅ ∧ st.valX = 0 ∧ st.valY = 0) ∨
      (st.setX = {0} ∧ st.setY = ∅ ∧ st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 0) ∨
      (st.setX = {1} ∧ st.setY = ∅ ∧ st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 0) ∨
      (st.setX = {0} ∧ st.setY = {1} ∧
        st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 3 / 2 * epsPrime ε) ∨
      (st.setX = {1} ∧ st.setY = {0} ∧
        st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 3 / 2 * epsPrime ε)) :
    let st' := edlIterPass (ceObj ε) (ceCost ε) 1 i θ es st
    (st'.setX = ∅ ∧ st'.setY = ∅ ∧ st'.valX = 0 ∧ st'.valY = 0 ∨
      st'.setX = {0} ∧ st'.setY = ∅ ∧ st'.valX = 3 / 2 * epsPrime ε ∧ st'.valY = 0 ∨
      st'.setX = {1} ∧ st'.setY = ∅ ∧ st'.valX = 3 / 2 * epsPrime ε ∧ st'.valY = 0 ∨
      st'.setX = {0} ∧ st'.setY = {1} ∧
        st'.valX = 3 / 2 * epsPrime ε ∧ st'.valY = 3 / 2 * epsPrime ε ∨
      st'.setX = {1} ∧ st'.setY = {0} ∧
        st'.valX = 3 / 2 * epsPrime ε ∧ st'.valY = 3 / 2 * epsPrime ε) ∧
    (0 ∈ es → (0 : Fin 3) ∈ st'.setX ∪ st'.setY) ∧
    (1 ∈ es → (1 : Fin 3) ∈ st'.setX ∪ st'.setY) ∧
    ((0 : Fin 3) ∈ st.setX ∪ st.setY → (0 : Fin 3) ∈ st'.setX ∪ st'.setY) ∧
    ((1 : Fin 3) ∈ st.setX ∪ st.setY → (1 : Fin 3) ∈ st'.setX ∪ st'.setY) := by
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  have hd01_eq : (3 / 2 * epsPrime ε - 0) / (6 / 5 * epsPrime ε) = 5 / 4 := by
    field_simp [hep0.ne']; ring
  have hd01_pair : (29 / 10 * epsPrime ε - 3 / 2 * epsPrime ε) / (6 / 5 * epsPrime ε) = 7 / 6 := by
    field_simp [hep0.ne']; ring
  have hd2_lt : 1 / (1 - 11 / 10 * epsPrime ε) < θ := by
    have hden : 0 < 1 - 11 / 10 * epsPrime ε := by linarith
    rw [div_lt_iff₀ hden]
    have h129 : 129 / 140 < 1 - 11 / 10 * epsPrime ε := by linarith
    nlinarith
  have hv0 : ceObj ε ({0} : Finset (Fin 3)) = 3 / 2 * epsPrime ε := by simp [ceObj]
  have hv1 : ceObj ε ({1} : Finset (Fin 3)) = 3 / 2 * epsPrime ε := by simp [ceObj]
  have hv2 : ceObj ε ({(⟨2, by decide⟩ : Fin 3)} : Finset (Fin 3)) = 1 := by simp [ceObj]
  have hv01 : ceObj ε ({0, 1} : Finset (Fin 3)) = 29 / 10 * epsPrime ε := by simp [ceObj]
  have hv10 : ceObj ε ({1, 0} : Finset (Fin 3)) = 29 / 10 * epsPrime ε := by simp [ceObj]
  induction es generalizing st with
  | nil =>
    dsimp only
    rw [edlIterPass_nil]
    exact ⟨hvalid, by simp, by simp, id, id⟩
  | cons e es ih =>
    dsimp only
    rw [edlIterPass_cons]
    set st1 := edlElemStep (ceObj ε) (ceCost ε) 1 i θ e st
    have hstep_props :
        ((st1.setX = ∅ ∧ st1.setY = ∅ ∧ st1.valX = 0 ∧ st1.valY = 0) ∨
          (st1.setX = {0} ∧ st1.setY = ∅ ∧ st1.valX = 3 / 2 * epsPrime ε ∧ st1.valY = 0) ∨
          (st1.setX = {1} ∧ st1.setY = ∅ ∧ st1.valX = 3 / 2 * epsPrime ε ∧ st1.valY = 0) ∨
          (st1.setX = {0} ∧ st1.setY = {1} ∧
            st1.valX = 3 / 2 * epsPrime ε ∧ st1.valY = 3 / 2 * epsPrime ε) ∨
          (st1.setX = {1} ∧ st1.setY = {0} ∧
            st1.valX = 3 / 2 * epsPrime ε ∧ st1.valY = 3 / 2 * epsPrime ε)) ∧
        (e = 0 → (0 : Fin 3) ∈ st1.setX ∪ st1.setY) ∧
        (e = 1 → (1 : Fin 3) ∈ st1.setX ∪ st1.setY) ∧
        ((0 : Fin 3) ∈ st.setX ∪ st.setY → (0 : Fin 3) ∈ st1.setX ∪ st1.setY) ∧
        ((1 : Fin 3) ∈ st.setX ∪ st.setY → (1 : Fin 3) ∈ st1.setX ∪ st1.setY) := by
      have hfit0 : 6 / 5 * epsPrime ε ≤ 1 := by linarith
      have hnotfit2 : ¬ (6 / 5 * epsPrime ε + (1 - 11 / 10 * epsPrime ε) ≤ 1) := by linarith
      rcases hvalid with ⟨hX, hY, hvX, hvY⟩ | ⟨hX, hY, hvX, hvY⟩ | ⟨hX, hY, hvX, hvY⟩ |
        ⟨hX, hY, hvX, hvY⟩ | ⟨hX, hY, hvX, hvY⟩
      · -- State (∅, ∅)
        fin_cases e
        · have heq : st1 = EDLState.mk {0} (3 / 2 * epsPrime ε) ∅ 0
              (st.events ++ [⟨0, i, .left, st.setX, st.setY⟩]) := by
            have h := edlElemStep_left (f := ceObj ε) (c := ceCost ε) (B := 1) (i := i)
              (θ := θ) (e := (0 : Fin 3)) (st := st)
              (by simp [hX, hY])
              (by simp [hX, modularSum, ceCost, hfit0])
              (by simp only [hX, hvX, insert_empty_eq, hv0, ceCost, hd01_eq]; exact hθ_hi)
              (Or.inr (by simp [hX, hY, hvX, hvY]))
            simpa [st1, hX, hY, hvY, insert_empty_eq, hv0] using h
          exact ⟨Or.inr (Or.inl (by simp [heq])), fun _ => by simp [heq],
            fun h => absurd h (by decide), by simp [hX, hY], by simp [hX, hY]⟩
        · have heq : st1 = EDLState.mk {1} (3 / 2 * epsPrime ε) ∅ 0
              (st.events ++ [⟨1, i, .left, st.setX, st.setY⟩]) := by
            have h := edlElemStep_left (f := ceObj ε) (c := ceCost ε) (B := 1) (i := i)
              (θ := θ) (e := (1 : Fin 3)) (st := st)
              (by simp [hX, hY])
              (by simp [hX, modularSum, ceCost, hfit0])
              (by simp only [hX, hvX, insert_empty_eq, hv1, ceCost, hd01_eq]; exact hθ_hi)
              (Or.inr (by simp [hX, hY, hvX, hvY]))
            simpa [st1, hX, hY, hvY, insert_empty_eq, hv1] using h
          exact ⟨Or.inr (Or.inr (Or.inl (by simp [heq]))), fun h => absurd h (by decide),
            fun _ => by simp [heq], by simp [hX, hY], by simp [hX, hY]⟩
        · have hst1 : st1 = st := edlElemStep_of_reject
            (by
              rintro ⟨_, hd⟩
              simp only [hX, hvX, insert_empty_eq, hv2, ceCost, sub_zero] at hd
              linarith)
            (by
              rintro ⟨_, hd⟩
              simp only [hY, hvY, insert_empty_eq, hv2, ceCost, sub_zero] at hd
              linarith)
          rw [hst1]
          exact ⟨Or.inl ⟨hX, hY, hvX, hvY⟩, fun h => absurd h (by decide),
            fun h => absurd h (by decide), id, id⟩
      · -- State ({0}, ∅)
        fin_cases e
        · have hst1 : st1 = st := edlElemStep_of_mem (Or.inl (by simp [hX]))
          rw [hst1]
          exact ⟨Or.inr (Or.inl ⟨hX, hY, hvX, hvY⟩), fun _ => by simp [hX],
            fun h => absurd h (by decide), id, id⟩
        · have heq : st1 = EDLState.mk {0} (3 / 2 * epsPrime ε) {1} (3 / 2 * epsPrime ε)
              (st.events ++ [⟨1, i, .right, st.setX, st.setY⟩]) := by
            have h := edlElemStep_right (f := ceObj ε) (c := ceCost ε) (B := 1) (i := i)
              (θ := θ) (e := (1 : Fin 3)) (st := st)
              (by simp [hX, hY])
              (by simp [hY, modularSum, ceCost, hfit0])
              (by simp only [hY, hvY, insert_empty_eq, hv1, ceCost, hd01_eq]; exact hθ_hi)
              (Or.inr (by
                simp only [hX, hY, hvX, hvY, insert_empty_eq, hv1, hv10, ceCost,
                  hd01_pair, hd01_eq]
                norm_num))
            simpa [st1, hX, hY, hvX, insert_empty_eq, hv1] using h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by simp [heq])))),
            fun h => absurd h (by decide), fun _ => by simp [heq], fun _ => by simp [heq],
            by simp [hX, hY]⟩
        · have hst1 : st1 = st := edlElemStep_of_reject
            (by
              rintro ⟨hf, _⟩
              simp only [hX, modularSum, Finset.sum_singleton, ceCost] at hf
              exact hnotfit2 hf)
            (by
              rintro ⟨_, hd⟩
              simp only [hY, hvY, insert_empty_eq, hv2, ceCost, sub_zero] at hd
              linarith)
          rw [hst1]
          exact ⟨Or.inr (Or.inl ⟨hX, hY, hvX, hvY⟩), fun h => absurd h (by decide),
            fun h => absurd h (by decide), id, id⟩
      · -- State ({1}, ∅)
        fin_cases e
        · have heq : st1 = EDLState.mk {1} (3 / 2 * epsPrime ε) {0} (3 / 2 * epsPrime ε)
              (st.events ++ [⟨0, i, .right, st.setX, st.setY⟩]) := by
            have h := edlElemStep_right (f := ceObj ε) (c := ceCost ε) (B := 1) (i := i)
              (θ := θ) (e := (0 : Fin 3)) (st := st)
              (by simp [hX, hY])
              (by simp [hY, modularSum, ceCost, hfit0])
              (by simp only [hY, hvY, insert_empty_eq, hv0, ceCost, hd01_eq]; exact hθ_hi)
              (Or.inr (by
                simp only [hX, hY, hvX, hvY, insert_empty_eq, hv0, hv01, ceCost,
                  hd01_pair, hd01_eq]
                norm_num))
            simpa [st1, hX, hY, hvX, insert_empty_eq, hv0] using h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (by simp [heq])))), fun _ => by simp [heq],
            fun h => absurd h (by decide), by simp [hX, hY], fun _ => by simp [heq]⟩
        · have hst1 : st1 = st := edlElemStep_of_mem (Or.inl (by simp [hX]))
          rw [hst1]
          exact ⟨Or.inr (Or.inr (Or.inl ⟨hX, hY, hvX, hvY⟩)), fun h => absurd h (by decide),
            fun _ => by simp [hX], id, id⟩
        · have hst1 : st1 = st := edlElemStep_of_reject
            (by
              rintro ⟨hf, _⟩
              simp only [hX, modularSum, Finset.sum_singleton, ceCost] at hf
              exact hnotfit2 hf)
            (by
              rintro ⟨_, hd⟩
              simp only [hY, hvY, insert_empty_eq, hv2, ceCost, sub_zero] at hd
              linarith)
          rw [hst1]
          exact ⟨Or.inr (Or.inr (Or.inl ⟨hX, hY, hvX, hvY⟩)), fun h => absurd h (by decide),
            fun h => absurd h (by decide), id, id⟩
      · -- State ({0}, {1})
        have hst1 : st1 = st := by
          fin_cases e
          · exact edlElemStep_of_mem (Or.inl (by simp [hX]))
          · exact edlElemStep_of_mem (Or.inr (by simp [hY]))
          · exact edlElemStep_of_reject
              (by
                rintro ⟨hf, _⟩
                simp only [hX, modularSum, Finset.sum_singleton, ceCost] at hf
                exact hnotfit2 hf)
              (by
                rintro ⟨hf, _⟩
                simp only [hY, modularSum, Finset.sum_singleton, ceCost] at hf
                exact hnotfit2 hf)
        rw [hst1]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨hX, hY, hvX, hvY⟩))),
          fun _ => by simp [hX], fun _ => by simp [hY], id, id⟩
      · -- State ({1}, {0})
        have hst1 : st1 = st := by
          fin_cases e
          · exact edlElemStep_of_mem (Or.inr (by simp [hY]))
          · exact edlElemStep_of_mem (Or.inl (by simp [hX]))
          · exact edlElemStep_of_reject
              (by
                rintro ⟨hf, _⟩
                simp only [hX, modularSum, Finset.sum_singleton, ceCost] at hf
                exact hnotfit2 hf)
              (by
                rintro ⟨hf, _⟩
                simp only [hY, modularSum, Finset.sum_singleton, ceCost] at hf
                exact hnotfit2 hf)
        rw [hst1]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hX, hY, hvX, hvY⟩))),
          fun _ => by simp [hY], fun _ => by simp [hX], id, id⟩
    obtain ⟨hv', he0, he1, hk0, hk1⟩ := hstep_props
    obtain ⟨hv_end, hes0, hes1, hk0', hk1'⟩ := ih st1 hv'
    refine ⟨hv_end, ?_, ?_, fun h => hk0' (hk0 h), fun h => hk1' (hk1 h)⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hk0' (he0 h.symm)
      · exact hes0 h
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hk1' (he1 h.symm)
      · exact hes1 h

/-- Helper: once `(X, Y) = ({0}, {1})` or `({1}, {0})`, no later iteration modifies `(X, Y)`. -/
private theorem ce_pass_frozen
    {ε θ : ℝ} (hε0 : 0 < ε) (i : ℕ) (es : List (Fin 3)) (st : EDLState (Fin 3))
    (hfrozen : (st.setX = {0} ∧ st.setY = {1} ∧
        st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 3 / 2 * epsPrime ε) ∨
      (st.setX = {1} ∧ st.setY = {0} ∧
        st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 3 / 2 * epsPrime ε)) :
    edlIterPass (ceObj ε) (ceCost ε) 1 i θ es st = st := by
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hnotfit2 : ¬ (6 / 5 * epsPrime ε + (1 - 11 / 10 * epsPrime ε) ≤ 1) := by linarith
  induction es with
  | nil => exact edlIterPass_nil _ _ _ _ _ _
  | cons e es ih =>
    rw [edlIterPass_cons]
    have hstep : edlElemStep (ceObj ε) (ceCost ε) 1 i θ e st = st := by
      rcases hfrozen with ⟨hX, hY, _, _⟩ | ⟨hX, hY, _, _⟩ <;> fin_cases e
      · exact edlElemStep_of_mem (Or.inl (by simp [hX]))
      · exact edlElemStep_of_mem (Or.inr (by simp [hY]))
      · exact edlElemStep_of_reject
          (by
            rintro ⟨hf, _⟩
            simp only [hX, modularSum, Finset.sum_singleton, ceCost] at hf
            exact hnotfit2 hf)
          (by
            rintro ⟨hf, _⟩
            simp only [hY, modularSum, Finset.sum_singleton, ceCost] at hf
            exact hnotfit2 hf)
      · exact edlElemStep_of_mem (Or.inr (by simp [hY]))
      · exact edlElemStep_of_mem (Or.inl (by simp [hX]))
      · exact edlElemStep_of_reject
          (by
            rintro ⟨hf, _⟩
            simp only [hX, modularSum, Finset.sum_singleton, ceCost] at hf
            exact hnotfit2 hf)
          (by
            rintro ⟨hf, _⟩
            simp only [hY, modularSum, Finset.sum_singleton, ceCost] at hf
            exact hnotfit2 hf)
    rw [hstep]
    exact ih

/-- **Case-1 Counterexample to literal Algorithm 1 (`main.tex:251`, `lem:r-small`, `theo:dla`)**:
for every `\epsilon ∈ (0, 1)`, there exists an `SMKInstance` on `Fin 3` (with non-negative,
normalized, monotone, submodular `f`, positive costs `≤ B = 1`, optimal solution `O = {2}`, and
`c 2 < (1 - \epsilon') B`) such that for **every** valid `19`-approximation Step-1 estimate
`M ∈ [f O / 19, f O]` and **every** ground-set ordering `xs : List (Fin 3)` covering `Fin 3`,
literal Algorithm 1 (`edlLiteralPhase2`, returning `argmax_{T ∈ {X, Y}} f(T)` without singletons)
violates the `(5 + \epsilon)` approximation guarantee of both Lemma 1 and Theorem 1. -/
theorem counterexample_literal_edl_phase2
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let I := ceInstance hε0 hε1
    Monotone I.f ∧
    IsOptimal I.V I.f I.c I.B {2} ∧
    IsMaxCostElem I.c {2} 2 ∧
    I.c 2 < (1 - epsPrime ε) * I.B ∧
    ∀ (M : ℝ), I.f {2} ≤ 19 * M → M ≤ I.f {2} →
    ∀ (xs : List (Fin 3)), xs.toFinset = I.V →
      (5 + ε) * I.f (edlLiteralPhase2 I.f I.c M I.B ε xs) < I.f {2} := by
  classical
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep1 : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  have h1m0 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
  refine ⟨ceObj_monotone hε0, ce_optimal hε0 hε1,
    IsMaxCostElem.mk (Finset.mem_singleton_self 2) (fun o ho => by rw [Finset.mem_singleton.mp ho]),
    by simp [ceInstance, ceCost]; linarith, ?_⟩
  intro M hM_lo hM_hi xs hxs
  have hf2 : (ceInstance hε0 hε1).f {2} = 1 := by simp [ceInstance, ceObj]
  rw [hf2] at hM_lo hM_hi ⊢
  have hM0 : 0 ≤ M := by linarith
  -- Existence of the first iteration `iStar` with `θ_{iStar} ≤ 5/4`
  have hth_last : edlThreshold M 1 ε (edlLastIter ε) ≤ 5 / 4 := by
    have h1 := edlThreshold_last_le hM0 zero_lt_one hε0 hε1
    have hprod : epsPrime ε * (1 - epsPrime ε) ≤ 1 := by nlinarith
    have h2 : epsPrime ε * (1 - epsPrime ε) * M / 5 ≤ 5 / 4 := by nlinarith
    linarith
  have hex : ∃ i, edlThreshold M 1 ε i ≤ 5 / 4 := ⟨edlLastIter ε, hth_last⟩
  let iStar := Nat.find hex
  have hiStar_le_L : iStar ≤ edlLastIter ε := Nat.find_min' hex hth_last
  have hiStar_hi : edlThreshold M 1 ε iStar ≤ 5 / 4 := Nat.find_spec hex
  have hth0_gt : 5 / 4 < edlThreshold M 1 ε 0 := by
    rw [edlThreshold_zero]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * epsPrime ε * 1)]
    linarith
  have hiStar_ne0 : iStar ≠ 0 := by
    intro h0; rw [h0] at hiStar_hi; linarith
  obtain ⟨ip, hip⟩ := Nat.exists_eq_succ_of_ne_zero hiStar_ne0
  have hip_gt : 5 / 4 < edlThreshold M 1 ε ip :=
    lt_of_not_ge (Nat.find_min hex (by omega))
  have hiStar_lo : 140 / 129 < edlThreshold M 1 ε iStar := by
    rw [hip, edlThreshold_succ]
    have h13 : (13 / 14 : ℝ) < 1 - epsPrime ε := by linarith
    nlinarith
  set u := xs.eraseDups
  have hu_fin : u.toFinset = Finset.univ := by rw [List.toFinset_eraseDups, hxs]; rfl
  have h0u : (0 : Fin 3) ∈ u := List.mem_toFinset.mp (hu_fin ▸ Finset.mem_univ 0)
  have h1u : (1 : Fin 3) ∈ u := List.mem_toFinset.mp (hu_fin ▸ Finset.mem_univ 1)
  -- Before `iStar`: `(X, Y) = (∅, ∅)`
  have hbefore : ∀ k ≤ iStar,
      let st := edlLoop (ceObj ε) (ceCost ε) M 1 ε u k
      st.setX = ∅ ∧ st.setY = ∅ ∧ st.valX = 0 ∧ st.valY = 0 := by
    intro k hk
    induction k with
    | zero => simp [edlLoop_zero]
    | succ k ih =>
      obtain ⟨hX, hY, hvX, hvY⟩ := ih (by omega)
      have hk_gt : 5 / 4 < edlThreshold M 1 ε k := lt_of_not_ge (Nat.find_min hex (by omega))
      simpa [edlLoop_succ] using
        ce_pass_empty_of_high_thresh hε0 hε1 hk_gt k u _ hX hY hvX hvY
  -- At `iStar + 1`: `(X, Y) = ({0}, {1})` or `({1}, {0})`
  have hat : let st := edlLoop (ceObj ε) (ceCost ε) M 1 ε u (iStar + 1)
      (st.setX = {0} ∧ st.setY = {1} ∧
        st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 3 / 2 * epsPrime ε) ∨
      (st.setX = {1} ∧ st.setY = {0} ∧
        st.valX = 3 / 2 * epsPrime ε ∧ st.valY = 3 / 2 * epsPrime ε) := by
    obtain ⟨hX, hY, hvX, hvY⟩ := hbefore iStar le_rfl
    obtain ⟨hv, hhas0, hhas1, _, _⟩ := ce_pass_at_crossing hε0 hε1 hiStar_lo hiStar_hi
      iStar u (edlLoop (ceObj ε) (ceCost ε) M 1 ε u iStar) (Or.inl ⟨hX, hY, hvX, hvY⟩)
    rw [edlLoop_succ]
    have h0in := hhas0 h0u
    have h1in := hhas1 h1u
    rcases hv with h | h | h | h | h
    · simp [h.1, h.2.1] at h0in
    · simp [h.1, h.2.1] at h1in
    · simp [h.1, h.2.1] at h0in
    · exact Or.inl h
    · exact Or.inr h
  -- After `iStar + 1`: frozen forever
  have hafter : ∀ m : ℕ,
      edlLoop (ceObj ε) (ceCost ε) M 1 ε u (iStar + 1 + m) =
        edlLoop (ceObj ε) (ceCost ε) M 1 ε u (iStar + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show iStar + 1 + (m + 1) = (iStar + 1 + m) + 1 by omega, edlLoop_succ, ih]
      exact ce_pass_frozen hε0 _ u _ hat
  have hfinal_eq : edlPhase2 (ceObj ε) (ceCost ε) M 1 ε xs =
      edlLoop (ceObj ε) (ceCost ε) M 1 ε u (iStar + 1) := by
    rw [edlPhase2_eq_edlLoop]
    have hsplit : edlLastIter ε + 1 = iStar + 1 + (edlLastIter ε - iStar) := by omega
    rw [hsplit]
    exact hafter (edlLastIter ε - iStar)
  have hfS : ceObj ε (edlLiteralPhase2 (ceObj ε) (ceCost ε) M 1 ε xs) = 3 / 2 * epsPrime ε := by
    rw [edlLiteralPhase2_eq_select, hfinal_eq]
    rcases hat with ⟨hX, _, hvX, hvY⟩ | ⟨hX, _, hvX, hvY⟩
    · rw [edlLiteralSelect_of_val_eq (by rw [hvX, hvY]), hX]; simp [ceObj]
    · rw [edlLiteralSelect_of_val_eq (by rw [hvX, hvY]), hX]; simp [ceObj]
  change (5 + ε) * ceObj ε (edlLiteralPhase2 (ceObj ε) (ceCost ε) M 1 ε xs) < 1
  rw [hfS]
  have hε_eq := epsPrime_mul_14 ε
  nlinarith

/-- End-to-end refutation of literal Algorithm 1 (`edlLiteral`, `main.tex:251`) for every
`\epsilon ∈ (0, 1)`. -/
theorem counterexample_literal_edl
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let I := ceInstance hε0 hε1
    let xs : List (Fin 3) := [0, 1, 2]
    xs.toFinset = I.V ∧
    IsOptimal I.V I.f I.c I.B {2} ∧
    IsMaxCostElem I.c {2} 2 ∧
    I.c 2 < (1 - epsPrime ε) * I.B ∧
    (5 + ε) * I.f (edlLiteral I.f I.c I.B ε xs) < I.f {2} := by
  have hce := counterexample_literal_edl_phase2 hε0 hε1
  set I := ceInstance hε0 hε1
  let xs : List (Fin 3) := [0, 1, 2]
  have hxs : xs.toFinset = I.V := by
    ext e; fin_cases e <;> simp [xs, I, ceInstance]
  have hout := la17WithBest_spec I.submodular I.nonneg I.normalized I.budget_pos xs
    (fun e he => I.cost_pos e (hxs ▸ he)) (fun e he => I.cost_le_budget e (hxs ▸ he))
  have hM_hi : (la17WithBest I.f I.c I.B xs).solVal ≤ I.f {2} :=
    hout.2.1 ▸ hce.2.1.le_of_feasible (by simpa [hxs] using hout.1)
  have hM_lo : I.f {2} ≤ 19 * (la17WithBest I.f I.c I.B xs).solVal := by
    have h17 := hout.2.2.2.2.2.2 {2} (by simpa [hxs] using hce.2.1.feasible)
    have hnn : 0 ≤ (la17WithBest I.f I.c I.B xs).solVal := hout.2.1 ▸ I.nonneg _
    linarith
  refine ⟨hxs, hce.2.1, hce.2.2.1, hce.2.2.2.1, ?_⟩
  rw [edlLiteral_eq_phase2]
  exact hce.2.2.2.2 _ hM_lo hM_hi xs hxs

end Counterexample

/-! ## Non-monotone weighted graph-cut witnesses (joint non-vacuity) -/

section NonVacuity

/-- Single undirected edge cut function of weight `w` between vertices `u` and `v`. -/
def edgeCut {α : Type*} [DecidableEq α] (u v : α) (w : ℝ) (S : Finset α) : ℝ :=
  if (u ∈ S) ≠ (v ∈ S) then w else 0

private theorem edgeCut_submodular {α : Type*} [DecidableEq α] (u v : α) {w : ℝ} (hw : 0 ≤ w) :
    IsSubmodular (edgeCut u v w) := by
  intro A B
  unfold edgeCut
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
    simp [huA, hvA, huB, hvB] <;> linarith

private theorem edgeCut_nonneg {α : Type*} [DecidableEq α] (u v : α) (w : ℝ) (hw : 0 ≤ w)
    (S : Finset α) : 0 ≤ edgeCut u v w S := by
  unfold edgeCut; split_ifs <;> linarith

private theorem edgeCut_empty {α : Type*} [DecidableEq α] (u v : α) (w : ℝ) :
    edgeCut u v w ∅ = 0 := by
  simp [edgeCut]

private theorem edgeCut_le {α : Type*} [DecidableEq α] (u v : α) (w : ℝ) (hw : 0 ≤ w)
    (S : Finset α) : edgeCut u v w S ≤ w := by
  unfold edgeCut; split_ifs <;> linarith

/-- Non-monotone weighted-cut objective on `Fin 4` for the `r`-small witness:
edges `(0, 1)` weight `3`, `(2, 3)` weight `2`, `(0, 3)` weight `1`. -/
def cutObjSmall (S : Finset (Fin 4)) : ℝ :=
  edgeCut (0 : Fin 4) 1 3 S + edgeCut (2 : Fin 4) 3 2 S + edgeCut (0 : Fin 4) 3 1 S

/-- Non-monotone weighted-cut objective on `Fin 4` for the `r`-large witness:
edges `(0, 1)` weight `10`, `(2, 3)` weight `1`. -/
def cutObjLarge (S : Finset (Fin 4)) : ℝ :=
  edgeCut (0 : Fin 4) 1 10 S + edgeCut (2 : Fin 4) 3 1 S

/-- Cost function on `Fin 4` for the `r`-large non-monotone witness (`ε = 1/2`, `ε' = 1/28`). -/
noncomputable def cutCostLarge : Fin 4 → ℝ
  | 0 => 27 / 28
  | 1 => 1 / 2
  | 2 => 1 / 28
  | 3 => 1 / 2

/-- **Joint non-vacuity witness for Lemma 1 (`lemma_r_small`) and Theorem 1 (`theorem_edl`) on a
strictly non-monotone weighted-cut `SMKInstance` on `Fin 4`** with `ε = 1/2`, `|O| = 2`,
`f O = 6`, and `c r < (1 - ε') B`. -/
theorem nonvacuity_nonmonotone_r_small :
    ∃ (xs : List (Fin 4)) (f : Finset (Fin 4) → ℝ) (c : Fin 4 → ℝ)
      (B ε : ℝ) (O : Finset (Fin 4)) (r : Fin 4),
      IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ f ∅ = 0 ∧ ¬ Monotone f ∧
      0 < B ∧ 0 < ε ∧ ε < 1 ∧
      (∀ e ∈ xs.toFinset, 0 < c e) ∧ (∀ e ∈ xs.toFinset, c e ≤ B) ∧
      IsOptimal xs.toFinset f c B O ∧ O.card = 2 ∧
      IsMaxCostElem c O r ∧ c r < (1 - epsPrime ε) * B ∧
      f O ≤ (5 + ε) * f (edl f c B ε xs) := by
  let xs : List (Fin 4) := [0, 1, 2, 3]
  let c : Fin 4 → ℝ := fun _ => 2 / 5
  have hxs : xs.toFinset = Finset.univ := by ext e; fin_cases e <;> simp [xs]
  have hsub : IsSubmodular cutObjSmall :=
    ((edgeCut_submodular (0 : Fin 4) 1 (by norm_num)).add
      (edgeCut_submodular (2 : Fin 4) 3 (by norm_num))).add
      (edgeCut_submodular (0 : Fin 4) 3 (by norm_num))
  have hnn : ∀ S, 0 ≤ cutObjSmall S := fun S => by
    unfold cutObjSmall
    linarith [edgeCut_nonneg (0 : Fin 4) 1 3 (by norm_num) S,
      edgeCut_nonneg (2 : Fin 4) 3 2 (by norm_num) S,
      edgeCut_nonneg (0 : Fin 4) 3 1 (by norm_num) S]
  have h0 : cutObjSmall ∅ = 0 := by simp [cutObjSmall, edgeCut_empty]
  have hnonmono : ¬ Monotone cutObjSmall := by
    intro hm
    have hle := hm (Finset.subset_univ ({0, 2} : Finset (Fin 4)))
    have hv1 : cutObjSmall ({0, 2} : Finset (Fin 4)) = 6 := by
      simp [cutObjSmall, edgeCut]; norm_num
    have hv2 : cutObjSmall Finset.univ = 0 := by
      simp [cutObjSmall, edgeCut]
    linarith
  have hopt : IsOptimal xs.toFinset cutObjSmall c 1 {0, 2} := by
    refine IsOptimal.mk (IsFeasible.mk (by rw [hxs]; exact Finset.subset_univ _) ?_) ?_
    · rw [modularSum, Finset.sum_pair (by decide)]
      simp only [c]; norm_num
    · intro S _
      have hv1 : cutObjSmall ({0, 2} : Finset (Fin 4)) = 6 := by
        simp [cutObjSmall, edgeCut]; norm_num
      rw [hv1]
      unfold cutObjSmall
      linarith [edgeCut_le (0 : Fin 4) 1 3 (by norm_num) S,
        edgeCut_le (2 : Fin 4) 3 2 (by norm_num) S,
        edgeCut_le (0 : Fin 4) 3 1 (by norm_num) S]
  have hrmax : IsMaxCostElem c {0, 2} 0 :=
    IsMaxCostElem.mk (by simp) (fun o _ => by simp [c])
  have hrsmall : c 0 < (1 - epsPrime (1 / 2)) * 1 := by
    have := epsPrime_mul_14 (1 / 2)
    simp only [c]
    linarith
  have hlem1 := lemma_r_small hsub hnn h0 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) xs
    (fun _ _ => by simp only [c]; norm_num) (fun _ _ => by simp only [c]; norm_num)
    hopt hrmax hrsmall
  exact ⟨xs, cutObjSmall, c, 1, 1 / 2, {0, 2}, 0, hsub, hnn, h0, hnonmono,
    zero_lt_one, by norm_num, by norm_num,
    fun _ _ => by simp only [c]; norm_num, fun _ _ => by simp only [c]; norm_num,
    hopt, by decide, hrmax, hrsmall, hlem1⟩

/-- **Joint non-vacuity witness for Lemma 2 (`lemma_r_large`) and Theorem 1 (`theorem_edl`) on a
strictly non-monotone weighted-cut `SMKInstance` on `Fin 4`** with `ε = 1/2`, `|O| = 2`,
`O \ {r} ≠ ∅`, `c r ≥ (1 - ε') B`, and `f O = 11`. -/
theorem nonvacuity_nonmonotone_r_large :
    ∃ (xs : List (Fin 4)) (f : Finset (Fin 4) → ℝ) (c : Fin 4 → ℝ)
      (B ε : ℝ) (O : Finset (Fin 4)) (r : Fin 4),
      IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ f ∅ = 0 ∧ ¬ Monotone f ∧
      0 < B ∧ 0 < ε ∧ ε < 1 ∧
      (∀ e ∈ xs.toFinset, 0 < c e) ∧ (∀ e ∈ xs.toFinset, c e ≤ B) ∧
      IsOptimal xs.toFinset f c B O ∧ O.card = 2 ∧ (O.erase r).Nonempty ∧
      IsMaxCostElem c O r ∧ (1 - epsPrime ε) * B ≤ c r ∧
      f O ≤ (5 + ε) * f (edl f c B ε xs) := by
  let xs : List (Fin 4) := [0, 1, 2, 3]
  have hxs : xs.toFinset = Finset.univ := by ext e; fin_cases e <;> simp [xs]
  have hsub : IsSubmodular cutObjLarge :=
    (edgeCut_submodular (0 : Fin 4) 1 (by norm_num)).add
      (edgeCut_submodular (2 : Fin 4) 3 (by norm_num))
  have hnn : ∀ S, 0 ≤ cutObjLarge S := fun S => by
    unfold cutObjLarge
    linarith [edgeCut_nonneg (0 : Fin 4) 1 10 (by norm_num) S,
      edgeCut_nonneg (2 : Fin 4) 3 1 (by norm_num) S]
  have h0 : cutObjLarge ∅ = 0 := by simp [cutObjLarge, edgeCut_empty]
  have hnonmono : ¬ Monotone cutObjLarge := by
    intro hm
    have hle := hm (Finset.subset_univ ({0, 2} : Finset (Fin 4)))
    have hv1 : cutObjLarge ({0, 2} : Finset (Fin 4)) = 11 := by
      simp [cutObjLarge, edgeCut]; norm_num
    have hv2 : cutObjLarge Finset.univ = 0 := by
      simp [cutObjLarge, edgeCut]
    linarith
  have hc_pos : ∀ e ∈ xs.toFinset, 0 < cutCostLarge e := by
    intro e _; fin_cases e <;> simp [cutCostLarge]
  have hc_le : ∀ e ∈ xs.toFinset, cutCostLarge e ≤ 1 := by
    intro e _; fin_cases e <;> simp [cutCostLarge] <;> norm_num
  have hopt : IsOptimal xs.toFinset cutObjLarge cutCostLarge 1 {0, 2} := by
    refine IsOptimal.mk (IsFeasible.mk (by rw [hxs]; exact Finset.subset_univ _) ?_) ?_
    · rw [modularSum, Finset.sum_pair (by decide)]
      simp only [cutCostLarge]; norm_num
    · intro S _
      have hv1 : cutObjLarge ({0, 2} : Finset (Fin 4)) = 11 := by
        simp [cutObjLarge, edgeCut]; norm_num
      rw [hv1]
      unfold cutObjLarge
      linarith [edgeCut_le (0 : Fin 4) 1 10 (by norm_num) S,
        edgeCut_le (2 : Fin 4) 3 1 (by norm_num) S]
  have hrmax : IsMaxCostElem cutCostLarge {0, 2} 0 := by
    refine IsMaxCostElem.mk (by simp) fun o ho => ?_
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact le_rfl
    · rw [Finset.mem_singleton.mp ho']; simp [cutCostLarge]; norm_num
  have hrlarge : (1 - epsPrime (1 / 2)) * 1 ≤ cutCostLarge 0 := by
    have := epsPrime_mul_14 (1 / 2)
    simp only [cutCostLarge]
    linarith
  have happrox := edl_approx hsub hnn h0 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) xs hc_pos hc_le hopt
  exact ⟨xs, cutObjLarge, cutCostLarge, 1, 1 / 2, {0, 2}, 0, hsub, hnn, h0, hnonmono,
    zero_lt_one, by norm_num, by norm_num, hc_pos, hc_le, hopt, by decide,
    ⟨2, by decide⟩, hrmax, hrlarge, happrox⟩

end NonVacuity

end Papers.arxiv_2405_12252
