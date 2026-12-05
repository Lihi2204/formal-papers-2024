module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagato Sanyal, "Randomized query
   composition and product distributions", arXiv:2401.15352, https://arxiv.org/abs/2401.15352.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15352.Defs
public import Papers.arxiv_2401_15352.Poincare
public import Papers.arxiv_2401_15352.Sabotage
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sabotage Complexity and Product Distributions (Section 3 & Appendix A)

This module formalizes Claim `clm:rprod>=dprod`, Lemma `lem:main1`, Theorem `thm:th2`,
Theorem `thm:th1`, and Theorem `thm:th3` of `arXiv:2401.15352`:

* Claim `clm:rprod>=dprod` (`prodDistributionalComplexity_le_prodRandomizedComplexity`):
  `D^prod_ε(g) ≤ R^prod_ε(g)` for all Boolean functions `g` and error parameters `ε ≥ 0`.
* Lemma `lem:main1` Part 1 (`prodRandomizedComplexity_le_sabotageComplexity_mul_log_sensitivity`):
  `R^prod(g) = O((1 / ε) · RS_{1 - ε}(g) · log s(g))`.
* Lemma `lem:main1` Part 2 (`sabotageComplexity_le_prodRandomizedComplexity`):
  `RS_{1 - 2ε}(g) ≤ R^prod_{1/2 - ε}(g)`.
* Theorem `thm:th2` (`sabotageComplexity_le_three_mul_prodRandomizedComplexity`,
  `prodRandomizedComplexity_le_sabotageComplexity_mul_log`):
  `RS(g) = O(R^prod(g))` and `RS(g) = Ω(R^prod(g) / log R^prod(g))`.
* Theorem `thm:th1` (`prodDistributionalComplexity_div_log_le_sabotageComplexity`):
  `RS(g) = Ω̃(D^prod(g))`.
* Theorem `thm:th3` (`prodRandomizedComplexity_error_reduction`):
  `R^prod(g) = Õ((1 / ε) · R^prod_{1/2 - ε}(g))`.
-/

public section

open scoped NNReal BigOperators
open Cslib Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Appendix A / Claim `clm:rprod>=dprod`: `D^prod_ε(g) ≤ R^prod_ε(g)` -/

/-- Relabel every leaf of `t` by the majority bit of `g` under the product distribution `p`
conditioned on that leaf's subcube. -/
@[expose] noncomputable def optimalRelabelAux {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    DecisionTree ι β → Cslib.BitString.PartialAssignment ι → DecisionTree ι Bool
  | .leaf _, ρ =>
      .leaf (decide (p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = false) ≤
        p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = true)))
  | .node i t₀ t₁, ρ =>
      match ρ i with
      | some false => optimalRelabelAux p g t₀ ρ
      | some true => optimalRelabelAux p g t₁ ρ
      | none =>
          .node i (optimalRelabelAux p g t₀ (Function.update ρ i (some false)))
                  (optimalRelabelAux p g t₁ (Function.update ρ i (some true)))

private theorem depth_optimalRelabelAux_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι β)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    (optimalRelabelAux p g t ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf b => simp [optimalRelabelAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [optimalRelabelAux, DecisionTree.depth_node]
    cases ρ i with
    | none =>
      dsimp only [DecisionTree.depth_node]
      have h0 := ih₀ (Function.update ρ i (some false))
      have h1 := ih₁ (Function.update ρ i (some true))
      omega
    | some b =>
      cases b with
      | false => exact (ih₀ ρ).trans (by omega)
      | true => exact (ih₁ ρ).trans (by omega)

private theorem sum_error_optimalRelabelAux {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι β)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    (∑ x : ι → Bool, if ρ.Agrees x then
        p.weight x * (if (optimalRelabelAux p g t ρ).eval x = g x then 0 else 1)
      else 0) = leafBiasErrorAux p g t ρ := by
  induction t generalizing ρ with
  | leaf b =>
    have hev (x : ι → Bool) :
        (optimalRelabelAux p g (DecisionTree.leaf b) ρ).eval x =
          decide (p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = false) ≤
            p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = true)) := rfl
    simp_rw [hev]
    rw [leafBiasErrorAux_leaf]
    set w0 := p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = false)
    set w1 := p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = true)
    by_cases hle : w0 ≤ w1
    · rw [min_eq_left hle]
      have hdec : decide (w0 ≤ w1) = true := decide_eq_true hle
      simp_rw [hdec]
      dsimp only [w0]
      rw [ProductDist.probEvent_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases ha : ρ.Agrees x
      · cases g x <;> simp [ha]
      · simp [ha]
    · rw [min_eq_right (le_of_not_ge hle)]
      have hdec : decide (w0 ≤ w1) = false := decide_eq_false hle
      simp_rw [hdec]
      dsimp only [w1]
      rw [ProductDist.probEvent_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases ha : ρ.Agrees x
      · cases g x <;> simp [ha]
      · simp [ha]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        have htree : optimalRelabelAux p g (DecisionTree.node i t₀ t₁) ρ =
            optimalRelabelAux p g t₀ ρ := by simp [optimalRelabelAux, hρ]
        have hbias : leafBiasErrorAux p g (DecisionTree.node i t₀ t₁) ρ =
            leafBiasErrorAux p g t₀ ρ := leafBiasErrorAux_node_some_false p g t₀ t₁ hρ
        simp_rw [htree, hbias]
        exact ih₀ ρ
      | true =>
        have htree : optimalRelabelAux p g (DecisionTree.node i t₀ t₁) ρ =
            optimalRelabelAux p g t₁ ρ := by simp [optimalRelabelAux, hρ]
        have hbias : leafBiasErrorAux p g (DecisionTree.node i t₀ t₁) ρ =
            leafBiasErrorAux p g t₁ ρ := leafBiasErrorAux_node_some_true p g t₀ t₁ hρ
        simp_rw [htree, hbias]
        exact ih₁ ρ
    | none =>
      have htree : optimalRelabelAux p g (DecisionTree.node i t₀ t₁) ρ =
          .node i (optimalRelabelAux p g t₀ (Function.update ρ i (some false)))
                  (optimalRelabelAux p g t₁ (Function.update ρ i (some true))) := by
        simp [optimalRelabelAux, hρ]
      have hbias : leafBiasErrorAux p g (DecisionTree.node i t₀ t₁) ρ =
          leafBiasErrorAux p g t₀ (Function.update ρ i (some false)) +
            leafBiasErrorAux p g t₁ (Function.update ρ i (some true)) :=
        leafBiasErrorAux_node_none p g t₀ t₁ hρ
      simp_rw [htree, hbias]
      rw [← ih₀ (Function.update ρ i (some false)), ← ih₁ (Function.update ρ i (some true)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hF := Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hρ false x
      have hT := Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hρ true x
      by_cases ha : ρ.Agrees x
      · cases hxi : x i <;> simp [ha, hxi, hF, hT]
      · simp [ha, hF, hT]

/-- Claim `clm:rprod>=dprod`: For every Boolean function `g` and error parameter `ε ≥ 0`,
`D^prod_ε(g) ≤ R^prod_ε(g)`. -/
theorem prodDistributionalComplexity_le_prodRandomizedComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    prodDistributionalComplexity ε g ≤ prodRandomizedComplexity ε g := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesProd_depth_eq ε g
  rw [prodDistributionalComplexity_le_iff]
  intro p
  obtain ⟨t, ht, htle⟩ :=
    StdSimplex.exists_mem_support_le_sum_mul μ (fun t : DecisionTree ι Unit ↦ leafBiasError p g t)
  set t' := optimalRelabelAux p g t Cslib.BitString.PartialAssignment.empty
  have herr : t'.distributionalError p.toStdSimplex g ≤ (ε : ℝ) := by
    rw [DecisionTree.distributionalError_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    have hsum := sum_error_optimalRelabelAux p g t Cslib.BitString.PartialAssignment.empty
    have heq : (∑ x, p.toStdSimplex.weights x * if t'.eval x = g x then (0 : ℝ) else 1) =
        leafBiasError p g t := by
      rw [leafBiasError_eq_aux]
      simpa [Cslib.BitString.PartialAssignment.agrees_empty] using hsum
    rw [heq]
    exact htle.trans (hμ p)
  exact (Cslib.QueryComplexity.distributionalComplexity_le_depth herr).trans
    ((depth_optimalRelabelAux_le p g t _).trans
      ((RandomizedDecisionTree.depth_le_depth ht).trans hd.le))

/-! ### Lemma `lem:main1` Part 1: `R^prod(g) = O((1 / ε) · RS_{1 - ε}(g) · log s(g))` -/

/-- Auxiliary indicator `Q(t, ρ, x) ∈ {0, 1}` equal to `1` iff some sensitive coordinate of `x` is
neither fixed by `ρ` nor queried by `t` on `x`. -/
private def missSensitiveAux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (t : DecisionTree ι Unit)
    (ρ : Cslib.BitString.PartialAssignment ι) (x : ι → Bool) : ℝ :=
  if ∀ i ∈ sensitiveCoords g x, ρ i ≠ none ∨ i ∈ t.queries x then 0 else 1

/-- Indicator `Q(t, x)` from Section 3: `1` iff `t` fails to query all sensitive coordinates of
`x` when run on `x`. -/
@[expose] def missSensitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (t : DecisionTree ι Unit) (x : ι → Bool) : ℝ :=
  if sensitiveCoords g x ⊆ t.queries x then 0 else 1

private theorem missSensitiveAux_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (t : DecisionTree ι Unit) (x : ι → Bool) :
    missSensitiveAux g t Cslib.BitString.PartialAssignment.empty x = missSensitive g t x := by
  simp [missSensitiveAux, missSensitive, Finset.subset_iff]

/-- Induction relating `leafBiasErrorAux` to `missSensitiveAux` via Poincaré's inequality
(Equations `eq:mainlemeq2`–`eq:mainlemeq5`). -/
private theorem leafBiasErrorAux_le_half_sensitivity_mul_sum_miss {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι Unit)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    leafBiasErrorAux p g t ρ ≤
      (1 / 2 : ℝ) * (sensitivity g : ℝ) *
        ∑ x : ι → Bool, if ρ.Agrees x then p.weight x * missSensitiveAux g t ρ x else 0 := by
  induction t generalizing ρ with
  | leaf b =>
    rw [leafBiasErrorAux_leaf_eq_cond]
    by_cases hp0 : p.probEvent ρ.Agrees = 0
    · rw [ite_eq_left hp0]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
      split_ifs
      · refine mul_nonneg (p.weight_nonneg x) ?_
        unfold missSensitiveAux
        split_ifs <;> norm_num
      · exact le_rfl
    · rw [ite_eq_right hp0]
      have hpoinc := (p.restrict ρ).four_mul_boolVariance_le_totalInfluence g
      have hmin := (p.restrict ρ).min_probEvent_le_two_mul_boolVariance g
      have hinf := p.totalInfluence_restrict_le ρ g
      have hpt (x : ι → Bool) :
          (((sensitiveCoords g x).filter fun i ↦ ρ i = none).card : ℝ) ≤
            missSensitiveAux g (DecisionTree.leaf b) ρ x * (sensitivity g : ℝ) := by
        unfold missSensitiveAux
        by_cases hall : ∀ i ∈ sensitiveCoords g x, ρ i ≠ none ∨ i ∈ (DecisionTree.leaf b).queries x
        · rw [ite_eq_left hall, zero_mul]
          have hempty : (sensitiveCoords g x).filter (fun i ↦ ρ i = none) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hi hnone
            rcases hall i hi with hne | hq
            · exact hne hnone
            · simp at hq
          simp [hempty]
        · rw [ite_eq_right hall, one_mul]
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
            (sensitivityAt_le_sensitivity g x)
      have hexp_le :
          (p.restrict ρ).expect (fun x ↦
              (((sensitiveCoords g x).filter fun i ↦ ρ i = none).card : ℝ)) ≤
            (sensitivity g : ℝ) *
              (p.restrict ρ).expect (missSensitiveAux g (DecisionTree.leaf b) ρ) := by
        rw [← (p.restrict ρ).expect_const_mul]
        refine (p.restrict ρ).expect_mono fun x ↦ ?_
        simpa [mul_comm] using hpt x
      have hstep :
          min ((p.restrict ρ).probEvent fun x ↦ g x = false)
              ((p.restrict ρ).probEvent fun x ↦ g x = true) ≤
            (1 / 2 : ℝ) * (sensitivity g : ℝ) *
              (p.restrict ρ).expect (missSensitiveAux g (DecisionTree.leaf b) ρ) := by
        linarith
      calc p.probEvent ρ.Agrees *
            min ((p.restrict ρ).probEvent fun x ↦ g x = false)
                ((p.restrict ρ).probEvent fun x ↦ g x = true)
          ≤ p.probEvent ρ.Agrees *
              ((1 / 2 : ℝ) * (sensitivity g : ℝ) *
                (p.restrict ρ).expect (missSensitiveAux g (DecisionTree.leaf b) ρ)) :=
            mul_le_mul_of_nonneg_left hstep (p.probEvent_nonneg _)
        _ = (1 / 2 : ℝ) * (sensitivity g : ℝ) *
              (p.probEvent ρ.Agrees *
                (p.restrict ρ).expect (missSensitiveAux g (DecisionTree.leaf b) ρ)) := by ring
        _ = _ := by rw [p.probEvent_agrees_mul_expect_restrict]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        rw [leafBiasErrorAux_node_some_false p g t₀ t₁ hρ]
        refine (ih₀ ρ).trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases ha : ρ.Agrees x
        · have hxi : x i = false := ha i false hρ
          simp only [ite_eq_left ha]
          congr 1
          unfold missSensitiveAux
          refine if_congr (forall₂_congr fun j _ ↦ ?_) rfl rfl
          simp only [DecisionTree.queries_node, hxi, Bool.cond_false, Finset.mem_insert]
          constructor
          · rintro (hj | hj)
            · exact Or.inl hj
            · exact Or.inr (Or.inr hj)
          · rintro (hj | rfl | hj)
            · exact Or.inl hj
            · exact Or.inl (by simp [hρ])
            · exact Or.inr hj
        · simp [ha]
      | true =>
        rw [leafBiasErrorAux_node_some_true p g t₀ t₁ hρ]
        refine (ih₁ ρ).trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases ha : ρ.Agrees x
        · have hxi : x i = true := ha i true hρ
          simp only [ite_eq_left ha]
          congr 1
          unfold missSensitiveAux
          refine if_congr (forall₂_congr fun j _ ↦ ?_) rfl rfl
          simp only [DecisionTree.queries_node, hxi, Bool.cond_true, Finset.mem_insert]
          constructor
          · rintro (hj | hj)
            · exact Or.inl hj
            · exact Or.inr (Or.inr hj)
          · rintro (hj | rfl | hj)
            · exact Or.inl hj
            · exact Or.inl (by simp [hρ])
            · exact Or.inr hj
        · simp [ha]
    | none =>
      rw [leafBiasErrorAux_node_none p g t₀ t₁ hρ]
      refine (add_le_add (ih₀ (Function.update ρ i (some false)))
        (ih₁ (Function.update ρ i (some true)))).trans_eq ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hF := Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hρ false x
      have hT := Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hρ true x
      by_cases ha : ρ.Agrees x
      · cases hxi : x i with
        | false =>
          simp only [ha, hxi, hF, hT, and_self, Bool.false_eq_true, and_false, ↓reduceIte,
            add_zero]
          congr 1
          unfold missSensitiveAux
          refine if_congr (forall₂_congr fun j _ ↦ ?_) rfl rfl
          simp only [DecisionTree.queries_node, hxi, Bool.cond_false, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        | true =>
          simp only [ha, hxi, hF, hT, and_self, Bool.true_eq_false, and_false, ↓reduceIte,
            zero_add]
          congr 1
          unfold missSensitiveAux
          refine if_congr (forall₂_congr fun j _ ↦ ?_) rfl rfl
          simp only [DecisionTree.queries_node, hxi, Bool.cond_true, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
      · simp [ha, hF, hT]

/-- For every product distribution `p` and deterministic decision tree `t`, the leaf bias error is
bounded by `(1 / 2) · s(g) · E_{x ~ p}[Q(t, x)]`. -/
theorem leafBiasError_le_half_sensitivity_mul_expect_miss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι Unit) :
    leafBiasError p g t ≤ (1 / 2 : ℝ) * (sensitivity g : ℝ) * p.expect (missSensitive g t) := by
  have h := leafBiasErrorAux_le_half_sensitivity_mul_sum_miss p g t
    Cslib.BitString.PartialAssignment.empty
  rw [leafBiasError_eq_aux, ProductDist.expect_eq_sum]
  simpa [Cslib.BitString.PartialAssignment.agrees_empty, missSensitiveAux_empty] using h

/-- Lemma `lem:main1` Part 1 (exact constant form): for every total Boolean function `g` and
`ε ∈ (0, 1 / 2)`,
`R^prod(g) ≤ (3 / ε) · RS_{1 - ε}(g) · log(2 · s(g) + 1)`. -/
theorem prodRandomizedComplexity_le_sabotageComplexity_mul_log_sensitivity {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεhalf : (ε : ℝ) < 1 / 2)
    (g : (ι → Bool) → Bool) :
    (prodRandomizedComplexityDefault g : ℝ) ≤
      (3 / (ε : ℝ)) * (sabotageComplexity (1 - ε) g : ℝ) *
        Real.log (2 * (sensitivity g : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos (sensitivity g) with hs0 | hs_pos
  · have hconst := (sensitivity_eq_zero_iff g).mp hs0
    rw [prodRandomizedComplexityDefault_eq, prodRandomizedComplexity_eq_zero_of_isConst _ hconst,
      hs0]
    simp
  · have hs_ge_one : (1 : ℝ) ≤ (sensitivity g : ℝ) := by exact_mod_cast hs_pos
    have hlog_ge : Real.log 2 ≤ Real.log (2 * (sensitivity g : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at h2
        linarith
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    have hlog_pos : 0 < Real.log (2 * (sensitivity g : ℝ)) := by linarith
    set k : ℕ := Nat.ceil ((2 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)))
    have hk_ge : (2 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ (3 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) := by
      have hlt : (k : ℝ) < (2 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) + 1 :=
        Nat.ceil_lt_add_one
          (show 0 ≤ (2 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) by positivity)
      have hone_lt : 1 < (1 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) := by
        have hinv : (2 : ℝ) < 1 / (ε : ℝ) := by
          rw [lt_div_iff₀ hε0]; linarith
        nlinarith
      have hadd : (2 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) +
          (1 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) =
          (3 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ)) := by ring
      linarith
    obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq (1 - ε) g
    have hsens := (sabotageComputes_iff_forall_sensitive_miss_le μ _ g).mp hμ
    have h1sub : ((1 - ε : ℝ≥0) : ℝ) = 1 - (ε : ℝ) :=
      NNReal.coe_sub (show ε ≤ 1 by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    set μ' := repeatSeq μ k
    -- Each sensitive bit is missed by `μ'` with probability at most `1 / (4 s(g)^2)`.
    have hmiss_coord (x : ι → Bool) (i : ι) (hi : IsSensitive g x i) :
        StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ' ≤
          1 / (4 * (sensitivity g : ℝ) ^ 2) := by
      rw [missQueryProb_repeatSeq]
      have hbase : StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ ≤
          1 - (ε : ℝ) := h1sub ▸ hsens x i hi
      have h1ε_nn : 0 ≤ 1 - (ε : ℝ) := by linarith
      have hexp1 : 1 - (ε : ℝ) ≤ Real.exp (-(ε : ℝ)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ε : ℝ))
      calc StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ ^ k
          ≤ (1 - (ε : ℝ)) ^ k := pow_le_pow_left₀ StdSimplex.errorProb_nonneg hbase k
        _ ≤ Real.exp (-(ε : ℝ)) ^ k := pow_le_pow_left₀ h1ε_nn hexp1 k
        _ = Real.exp (-((k : ℝ) * (ε : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * Real.log (2 * (sensitivity g : ℝ)))) := by
            refine Real.exp_le_exp.mpr ?_
            have hkε : 2 * Real.log (2 * (sensitivity g : ℝ)) ≤ (k : ℝ) * (ε : ℝ) := by
              have := (div_le_iff₀ hε0).mp (show (2 * Real.log (2 * (sensitivity g : ℝ))) / (ε : ℝ)
                  ≤ (k : ℝ) by simpa [div_mul_eq_mul_div] using hk_ge)
              linarith
            linarith
        _ = 1 / (4 * (sensitivity g : ℝ) ^ 2) := by
            rw [Real.exp_neg, show 2 * Real.log (2 * (sensitivity g : ℝ)) =
                Real.log ((2 * (sensitivity g : ℝ)) ^ 2) by
              rw [Real.log_pow]; norm_num,
              Real.exp_log (by positivity), one_div]
            congr 1; ring
    -- Union bound over all sensitive coordinates of `x`: `Pr[Q(T, x) = 1] ≤ 1 / (4 s(g))`.
    have hmiss_all (x : ι → Bool) :
        (μ'.weights.sum fun t w ↦ w * missSensitive g t x) ≤ 1 / (4 * (sensitivity g : ℝ)) := by
      have hpt (t : DecisionTree ι Unit) :
          missSensitive g t x ≤
            ∑ i ∈ sensitiveCoords g x, if i ∈ t.queries x then (0 : ℝ) else 1 := by
        unfold missSensitive
        by_cases hsub : sensitiveCoords g x ⊆ t.queries x
        · rw [ite_eq_left hsub]
          exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
        · rw [ite_eq_right hsub]
          rw [Finset.subset_iff] at hsub
          push Not at hsub
          obtain ⟨i, hi, hnot⟩ := hsub
          calc (1 : ℝ) = if i ∈ t.queries x then (0 : ℝ) else 1 := (ite_eq_right hnot).symm
            _ ≤ ∑ j ∈ sensitiveCoords g x, if j ∈ t.queries x then (0 : ℝ) else 1 :=
                Finset.single_le_sum (f := fun j ↦ if j ∈ t.queries x then (0 : ℝ) else 1)
                  (fun j _ ↦ by split_ifs <;> norm_num) hi
      calc (μ'.weights.sum fun t w ↦ w * missSensitive g t x)
          ≤ μ'.weights.sum fun t w ↦
              w * ∑ i ∈ sensitiveCoords g x, if i ∈ t.queries x then (0 : ℝ) else 1 :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hpt t) (μ'.weights_nonneg t)
        _ = ∑ i ∈ sensitiveCoords g x,
              StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ' := by
            simp only [Finsupp.sum, Finset.mul_sum, StdSimplex.errorProb_eq_sum]
            exact Finset.sum_comm
        _ ≤ ∑ _i ∈ sensitiveCoords g x, (1 / (4 * (sensitivity g : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun i hi ↦ hmiss_coord x i (mem_sensitiveCoords.mp hi)
        _ = (sensitivityAt g x : ℝ) / (4 * (sensitivity g : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, sensitivityAt_eq_card, mul_one_div]
        _ ≤ (sensitivity g : ℝ) / (4 * (sensitivity g : ℝ) ^ 2) := by
            gcongr
            exact_mod_cast sensitivityAt_le_sensitivity g x
        _ = 1 / (4 * (sensitivity g : ℝ)) := by
            have hsne : (sensitivity g : ℝ) ≠ 0 := by positivity
            field_simp [hsne]
    -- Show `μ'` computes `g` for product distributions with error at most `1 / 8 ≤ 1 / 3`.
    have hcomp : ComputesProd μ' ((1 / 3 : ℝ≥0) : ℝ) g := by
      intro p
      calc prodError μ' p g
          ≤ μ'.weights.sum fun t w ↦
              w * ((1 / 2 : ℝ) * (sensitivity g : ℝ) * p.expect (missSensitive g t)) :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (leafBiasError_le_half_sensitivity_mul_expect_miss p g t)
                (μ'.weights_nonneg t)
        _ = (1 / 2 : ℝ) * (sensitivity g : ℝ) *
              p.expect (fun x ↦ μ'.weights.sum fun t w ↦ w * missSensitive g t x) := by
            simp only [ProductDist.expect_eq_sum, Finsupp.sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
        _ ≤ (1 / 2 : ℝ) * (sensitivity g : ℝ) *
              p.expect (fun _ ↦ 1 / (4 * (sensitivity g : ℝ))) :=
            mul_le_mul_of_nonneg_left (p.expect_mono hmiss_all) (by positivity)
        _ = 1 / 8 := by
            rw [p.expect_const]
            have hsne : (sensitivity g : ℝ) ≠ 0 := by positivity
            field_simp [hsne]
            ring
        _ ≤ ((1 / 3 : ℝ≥0) : ℝ) := by norm_num
    have hd' : prodRandomizedComplexityDefault g ≤ k * sabotageComplexity (1 - ε) g :=
      (prodRandomizedComplexity_le_depth hcomp).trans
        ((depth_repeatSeq_le μ k).trans (by rw [hd]))
    calc (prodRandomizedComplexityDefault g : ℝ)
        ≤ (k : ℝ) * (sabotageComplexity (1 - ε) g : ℝ) := by exact_mod_cast hd'
      _ ≤ ((3 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ))) *
            (sabotageComplexity (1 - ε) g : ℝ) :=
          mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
      _ ≤ ((3 / (ε : ℝ)) * Real.log (2 * (sensitivity g : ℝ) + 1)) *
            (sabotageComplexity (1 - ε) g : ℝ) := by
          gcongr
          linarith
      _ = (3 / (ε : ℝ)) * (sabotageComplexity (1 - ε) g : ℝ) *
            Real.log (2 * (sensitivity g : ℝ) + 1) := by ring

/-! ### Lemma `lem:main1` Part 2: `RS_{1 - 2ε}(g) ≤ R^prod_{1/2 - ε}(g)` -/

/-- If `i` is sensitive at `x` and `t` never queries `i` along the path of `x`, then `t`'s leaf
bias error under `ProductDist.pointFlip x i` is `1 / 2`. -/
private theorem leafBiasErrorAux_pointFlip_of_not_mem_queries {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : (ι → Bool) → Bool} {x : ι → Bool} {i : ι} (hi : IsSensitive g x i)
    (t : DecisionTree ι Unit) (ρ : Cslib.BitString.PartialAssignment ι)
    (hρx : ρ.Agrees x) (hρi : ρ i = none) (hnot : i ∉ t.queries x) :
    leafBiasErrorAux (ProductDist.pointFlip x i) g t ρ = 1 / 2 := by
  set y := Function.update x i (!x i)
  have hxy : y ≠ x := by
    intro h
    have := congrFun h i
    dsimp only [y] at this
    rw [Function.update_self] at this
    cases hxi : x i <;> simp [hxi] at this
  have hρy : ρ.Agrees y := by
    intro j b hjb
    have hji : j ≠ i := fun h ↦ by rw [h, hρi] at hjb; cases hjb
    dsimp only [y]
    rw [Function.update_of_ne hji]
    exact hρx j b hjb
  induction t generalizing ρ with
  | leaf b =>
    rw [leafBiasErrorAux_leaf]
    have hmass (val : Bool) :
        (ProductDist.pointFlip x i).probEvent (fun z ↦ ρ.Agrees z ∧ g z = val) =
          (if g x = val then (1 / 2 : ℝ) else 0) + (if g y = val then (1 / 2 : ℝ) else 0) := by
      rw [ProductDist.probEvent_eq_sum]
      have hterm (z : ι → Bool) :
          (if ρ.Agrees z ∧ g z = val then (ProductDist.pointFlip x i).weight z else 0) =
            (if z = x then (if g x = val then (1 / 2 : ℝ) else 0) else 0) +
              (if z = y then (if g y = val then (1 / 2 : ℝ) else 0) else 0) := by
        rw [ProductDist.weight_pointFlip]
        by_cases hzx : z = x
        · have hzy : z ≠ y := hzx ▸ hxy.symm
          rw [hzx]
          simp [hρx, hxy.symm]
        · by_cases hzy : z = y
          · rw [hzy]
            simp [hρy, hxy, y]
          · simp [hzx, hzy, y]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib]
    rw [hmass false, hmass true]
    have hne : g y ≠ g x := hi
    cases hgx : g x <;> cases hgy : g y <;> simp_all
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.queries_node, Finset.mem_insert, not_or] at hnot
    obtain ⟨hij, hnot_sub⟩ := hnot
    have hji : j ≠ i := Ne.symm hij
    cases hρj : ρ j with
    | some b =>
      have hxj : x j = b := hρx j b hρj
      cases b with
      | false =>
        rw [leafBiasErrorAux_node_some_false _ _ _ _ hρj]
        simp only [hxj, Bool.cond_false] at hnot_sub
        exact ih₀ ρ hρx hρi hnot_sub hρy
      | true =>
        rw [leafBiasErrorAux_node_some_true _ _ _ _ hρj]
        simp only [hxj, Bool.cond_true] at hnot_sub
        exact ih₁ ρ hρx hρi hnot_sub hρy
    | none =>
      rw [leafBiasErrorAux_node_none _ _ _ _ hρj]
      have hzero_other (b : Bool) (hb : x j ≠ b) (s : DecisionTree ι Unit) :
          leafBiasErrorAux (ProductDist.pointFlip x i) g s (Function.update ρ j (some b)) = 0 := by
        have hzero_sub : ∀ (u : DecisionTree ι Unit) (σ : Cslib.BitString.PartialAssignment ι),
            (¬ σ.Agrees x) → (¬ σ.Agrees y) →
            leafBiasErrorAux (ProductDist.pointFlip x i) g u σ = 0 := by
          intro u
          induction u with
          | leaf _ =>
            intro σ hσx hσy
            rw [leafBiasErrorAux_leaf]
            have h0 (val : Bool) :
                (ProductDist.pointFlip x i).probEvent (fun z ↦ σ.Agrees z ∧ g z = val) = 0 := by
              rw [ProductDist.probEvent_eq_sum]
              refine Finset.sum_eq_zero fun z _ ↦ ?_
              rw [ProductDist.weight_pointFlip]
              by_cases hz : z = x ∨ z = y
              · rcases hz with rfl | rfl <;> simp [hσx, hσy]
              · push Not at hz
                simp [hz.1, hz.2, y]
            rw [h0 false, h0 true, min_self]
          | node k u₀ u₁ ihu₀ ihu₁ =>
            intro σ hσx hσy
            cases hσk : σ k with
            | some c =>
              cases c with
              | false =>
                rw [leafBiasErrorAux_node_some_false _ _ _ _ hσk]
                exact ihu₀ σ hσx hσy
              | true =>
                rw [leafBiasErrorAux_node_some_true _ _ _ _ hσk]
                exact ihu₁ σ hσx hσy
            | none =>
              rw [leafBiasErrorAux_node_none _ _ _ _ hσk]
              have hF_x : ¬ Cslib.BitString.PartialAssignment.Agrees
                  (Function.update σ k (some false)) x := fun h ↦
                hσx ((Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hσk false x).mp
                  h).1
              have hF_y : ¬ Cslib.BitString.PartialAssignment.Agrees
                  (Function.update σ k (some false)) y := fun h ↦
                hσy ((Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hσk false y).mp
                  h).1
              have hT_x : ¬ Cslib.BitString.PartialAssignment.Agrees
                  (Function.update σ k (some true)) x := fun h ↦
                hσx ((Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hσk true x).mp
                  h).1
              have hT_y : ¬ Cslib.BitString.PartialAssignment.Agrees
                  (Function.update σ k (some true)) y := fun h ↦
                hσy ((Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hσk true y).mp
                  h).1
              rw [ihu₀ _ hF_x hF_y, ihu₁ _ hT_x hT_y, add_zero]
        refine hzero_sub s _ ?_ ?_
        · intro h; exact hb (h j b (Function.update_self ..))
        · intro h
          have hyj : y j = x j := Function.update_of_ne hji _ _
          exact hb (hyj ▸ h j b (Function.update_self ..))
      cases hxj : x j with
      | false =>
        simp only [hxj, Bool.cond_false] at hnot_sub
        rw [hzero_other true (by simp [hxj]) t₁, add_zero]
        refine ih₀ (Function.update ρ j (some false))
          (hρx.update hxj) (by rw [Function.update_of_ne hij]; exact hρi) hnot_sub
          (hρy.update (by dsimp only [y]; rw [Function.update_of_ne hji, hxj]))
      | true =>
        simp only [hxj, Bool.cond_true] at hnot_sub
        rw [hzero_other false (by simp [hxj]) t₀, zero_add]
        refine ih₁ (Function.update ρ j (some true))
          (hρx.update hxj) (by rw [Function.update_of_ne hij]; exact hρi) hnot_sub
          (hρy.update (by dsimp only [y]; rw [Function.update_of_ne hji, hxj]))

/-- Lemma `lem:main1` Part 2: For every total Boolean function `g` and `ε ∈ [0, 1 / 2]`,
`RS_{1 - 2ε}(g) ≤ R^prod_{1/2 - ε}(g)`. -/
theorem sabotageComplexity_le_prodRandomizedComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ≥0} (hε : (ε : ℝ) ≤ 1 / 2) (g : (ι → Bool) → Bool) :
    sabotageComplexity (1 - 2 * ε) g ≤ prodRandomizedComplexity (1 / 2 - ε) g := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesProd_depth_eq (1 / 2 - ε) g
  have h12ε : ((1 / 2 - ε : ℝ≥0) : ℝ) = 1 / 2 - (ε : ℝ) :=
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; simpa using hε)
  have h1_2ε : ((1 - 2 * ε : ℝ≥0) : ℝ) = 1 - 2 * (ε : ℝ) :=
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
  rw [← hd]
  refine (sabotageComplexity_le_iff_exists_sensitive_hit (1 - 2 * ε) g μ.depth).mpr
    ⟨μ, le_rfl, fun x i hi ↦ ?_⟩
  have hprod := hμ (ProductDist.pointFlip x i)
  rw [h12ε] at hprod
  have hlower :
      (1 / 2 : ℝ) * StdSimplex.errorProb (fun t : DecisionTree ι Unit ↦ i ∈ t.queries x) μ ≤
        prodError μ (ProductDist.pointFlip x i) g := by
    rw [StdSimplex.errorProb_eq_sum, prodError_eq_sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hw := μ.weights_nonneg t
    by_cases hmem : i ∈ t.queries x
    · rw [ite_eq_left hmem, mul_zero, mul_zero]
      exact mul_nonneg hw (leafBiasError_nonneg _ g t)
    · rw [ite_eq_right hmem, mul_one]
      have hhalf := leafBiasErrorAux_pointFlip_of_not_mem_queries hi t
        Cslib.BitString.PartialAssignment.empty
        (Cslib.BitString.PartialAssignment.agrees_empty x) rfl hmem
      rw [show leafBiasError (ProductDist.pointFlip x i) g t = 1 / 2 from hhalf]
      linarith
  rw [h1_2ε]
  linarith

/-! ### Theorems `thm:th2`, `thm:th1`, and `thm:th3` -/

/-- Theorem `thm:th2` Part 1: `RS(g) = O(R^prod(g))`, explicitly `RS(g) ≤ 3 · R^prod(g)`. -/
theorem sabotageComplexity_le_three_mul_prodRandomizedComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    sabotageComplexityDefault g ≤ 3 * prodRandomizedComplexityDefault g := by
  have hpart2 := sabotageComplexity_le_prodRandomizedComplexity (ε := (1 / 6 : ℝ≥0))
    (by norm_num) g
  have h1 : (1 - 2 * (1 / 6 : ℝ≥0)) = (2 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  have h2 : ((1 / 2 : ℝ≥0) - (1 / 6 : ℝ≥0)) = (1 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  rw [h1, h2] at hpart2
  exact (sabotageComplexity_one_third_le_three_mul_two_thirds g).trans
    (Nat.mul_le_mul_left 3 hpart2)

/-- Equation `eq:rprods`: `R^prod(g) = Ω(s(g))`, explicitly `2 · s(g) ≤ 9 · R^prod(g)`. -/
theorem two_mul_sensitivity_le_nine_mul_prodRandomizedComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    2 * sensitivity g ≤ 9 * prodRandomizedComplexityDefault g := by
  have h1 := two_mul_sensitivity_le_three_mul_sabotageComplexity g
  have h2 := sabotageComplexity_le_three_mul_prodRandomizedComplexity g
  omega

/-- Elementary log-unrolling lemma: if `0 ≤ x`, `0 ≤ A`, and `x ≤ A · log(9 x + 1)`, then
`x ≤ 7 · A · log(A + 2)`. -/
private theorem log_unroll {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : x ≤ A * Real.log (9 * x + 1)) :
    x ≤ 7 * A * Real.log (A + 2) := by
  have hlog_sqrt : Real.log (9 * x + 1) ≤ 6 * √x := by
    have hsq : 9 * x + 1 = (√(9 * x + 1)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hpos : 0 < √(9 * x + 1) := Real.sqrt_pos.mpr (by linarith)
    have hle1 : Real.log (√(9 * x + 1)) ≤ √(9 * x + 1) - 1 := Real.log_le_sub_one_of_pos hpos
    have hle2 : √(9 * x + 1) ≤ 3 * √x + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsx : (√x) ^ 2 = x := Real.sq_sqrt hx
      have hnn : 0 ≤ √x := Real.sqrt_nonneg x
      nlinarith
    calc Real.log (9 * x + 1)
        = Real.log ((√(9 * x + 1)) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (√(9 * x + 1)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (√(9 * x + 1) - 1) := by linarith
      _ ≤ 6 * √x := by linarith
  have hx_le_sq : x ≤ 36 * A ^ 2 := by
    have h1 : x ≤ 6 * A * √x := by
      calc x ≤ A * Real.log (9 * x + 1) := h
        _ ≤ A * (6 * √x) := mul_le_mul_of_nonneg_left hlog_sqrt hA
        _ = 6 * A * √x := by ring
    have hsx_sq : (√x) ^ 2 = x := Real.sq_sqrt hx
    have hsx_nn : 0 ≤ √x := Real.sqrt_nonneg x
    nlinarith [sq_nonneg (√x - 6 * A)]
  have hpoly : 9 * x + 1 ≤ (A + 2) ^ 7 := by
    have h1 : 9 * x + 1 ≤ 324 * A ^ 2 + 1 := by linarith
    have h2 : 324 * A ^ 2 + 1 ≤ (A + 2) ^ 7 := by
      have hexp : (A + 2) ^ 7 =
          A ^ 7 + 14 * A ^ 6 + 84 * A ^ 5 + 280 * A ^ 4 + 560 * A ^ 3 +
            672 * A ^ 2 + 448 * A + 128 := by ring
      rw [hexp]
      have : 0 ≤ A ^ 7 + 14 * A ^ 6 + 84 * A ^ 5 + 280 * A ^ 4 + 560 * A ^ 3 +
          348 * A ^ 2 + 448 * A + 127 := by positivity
      linarith
    linarith
  have hlog_le : Real.log (9 * x + 1) ≤ 7 * Real.log (A + 2) := by
    calc Real.log (9 * x + 1)
        ≤ Real.log ((A + 2) ^ 7) := Real.log_le_log (by linarith) hpoly
      _ = 7 * Real.log (A + 2) := by rw [Real.log_pow]; norm_num
  calc x ≤ A * Real.log (9 * x + 1) := h
    _ ≤ A * (7 * Real.log (A + 2)) := mul_le_mul_of_nonneg_left hlog_le hA
    _ = 7 * A * Real.log (A + 2) := by ring

/-- Theorem `thm:th2` Part 2 (direct form):
`R^prod(g) ≤ 9 · RS(g) · log(9 · R^prod(g) + 1)`. -/
theorem prodRandomizedComplexity_le_nine_mul_sabotageComplexity_mul_log {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    (prodRandomizedComplexityDefault g : ℝ) ≤
      9 * (sabotageComplexityDefault g : ℝ) *
        Real.log (9 * (prodRandomizedComplexityDefault g : ℝ) + 1) := by
  have hmain := prodRandomizedComplexity_le_sabotageComplexity_mul_log_sensitivity
    (ε := (1 / 3 : ℝ≥0)) (by norm_num) (by norm_num) g
  have h1sub : (1 - (1 / 3 : ℝ≥0)) = (2 / 3 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  rw [h1sub] at hmain
  have hmono : sabotageComplexity (2 / 3) g ≤ sabotageComplexityDefault g :=
    sabotageComplexity_antitone (by rw [← NNReal.coe_le_coe]; norm_num) g
  have hsens : (2 * (sensitivity g : ℝ) + 1) ≤ 9 * (prodRandomizedComplexityDefault g : ℝ) + 1 := by
    have := two_mul_sensitivity_le_nine_mul_prodRandomizedComplexity g
    have hcast : (2 * sensitivity g : ℝ) ≤ 9 * (prodRandomizedComplexityDefault g : ℝ) := by
      exact_mod_cast this
    linarith
  have h3div : (3 / ((1 / 3 : ℝ≥0) : ℝ)) = 9 := by norm_num
  rw [h3div] at hmain
  calc (prodRandomizedComplexityDefault g : ℝ)
      ≤ 9 * (sabotageComplexity (2 / 3) g : ℝ) * Real.log (2 * (sensitivity g : ℝ) + 1) := hmain
    _ ≤ 9 * (sabotageComplexityDefault g : ℝ) *
          Real.log (9 * (prodRandomizedComplexityDefault g : ℝ) + 1) := by
        gcongr
        exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (sensitivity g)])

/-- Theorem `thm:th2` Part 2 (asymptotic ratio form):
`RS(g) = Ω(R^prod(g) / log R^prod(g))`, explicitly
`R^prod(g) / log(R^prod(g) + 2) ≤ 45 · RS(g)`. -/
theorem prodRandomizedComplexity_div_log_le_sabotageComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    (prodRandomizedComplexityDefault g : ℝ) /
        Real.log ((prodRandomizedComplexityDefault g : ℝ) + 2) ≤
      45 * (sabotageComplexityDefault g : ℝ) := by
  set r : ℝ := (prodRandomizedComplexityDefault g : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hlog_pos : 0 < Real.log (r + 2) := Real.log_pos (by linarith)
  have hpoly : 9 * r + 1 ≤ (r + 2) ^ 5 := by
    have hexp : (r + 2) ^ 5 = r ^ 5 + 10 * r ^ 4 + 40 * r ^ 3 + 80 * r ^ 2 + 80 * r + 32 := by
      ring
    rw [hexp]
    have : 0 ≤ r ^ 5 + 10 * r ^ 4 + 40 * r ^ 3 + 80 * r ^ 2 + 71 * r + 31 := by positivity
    linarith
  have hlog_le : Real.log (9 * r + 1) ≤ 5 * Real.log (r + 2) := by
    calc Real.log (9 * r + 1)
        ≤ Real.log ((r + 2) ^ 5) := Real.log_le_log (by linarith) hpoly
      _ = 5 * Real.log (r + 2) := by rw [Real.log_pow]; norm_num
  have h1 := prodRandomizedComplexity_le_nine_mul_sabotageComplexity_mul_log g
  refine (div_le_iff₀ hlog_pos).mpr ?_
  calc r ≤ 9 * (sabotageComplexityDefault g : ℝ) * Real.log (9 * r + 1) := h1
    _ ≤ 9 * (sabotageComplexityDefault g : ℝ) * (5 * Real.log (r + 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 45 * (sabotageComplexityDefault g : ℝ) * Real.log (r + 2) := by ring

/-- Theorem `thm:th1` (multiplicative polylog form):
`D^prod(g) ≤ 63 · RS(g) · log(9 · RS(g) + 2)`. -/
theorem prodDistributionalComplexity_le_sabotageComplexity_mul_log {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    (prodDistributionalComplexityDefault g : ℝ) ≤
      63 * (sabotageComplexityDefault g : ℝ) *
        Real.log (9 * (sabotageComplexityDefault g : ℝ) + 2) := by
  have hd_le_r : (prodDistributionalComplexityDefault g : ℝ) ≤
      (prodRandomizedComplexityDefault g : ℝ) := by
    exact_mod_cast prodDistributionalComplexity_le_prodRandomizedComplexity (1 / 3 : ℝ≥0) g
  have h1 := prodRandomizedComplexity_le_nine_mul_sabotageComplexity_mul_log g
  have hunroll := log_unroll (Nat.cast_nonneg _) (by positivity) h1
  calc (prodDistributionalComplexityDefault g : ℝ)
      ≤ (prodRandomizedComplexityDefault g : ℝ) := hd_le_r
    _ ≤ 7 * (9 * (sabotageComplexityDefault g : ℝ)) *
          Real.log (9 * (sabotageComplexityDefault g : ℝ) + 2) := hunroll
    _ = 63 * (sabotageComplexityDefault g : ℝ) *
          Real.log (9 * (sabotageComplexityDefault g : ℝ) + 2) := by ring

/-- Theorem `thm:th1` (ratio form): `RS(g) = Ω̃(D^prod(g))`, explicitly
`D^prod(g) / log(D^prod(g) + 2) ≤ 45 · RS(g)`. -/
theorem prodDistributionalComplexity_div_log_le_sabotageComplexity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → Bool) :
    (prodDistributionalComplexityDefault g : ℝ) /
        Real.log ((prodDistributionalComplexityDefault g : ℝ) + 2) ≤
      45 * (sabotageComplexityDefault g : ℝ) := by
  set d : ℝ := (prodDistributionalComplexityDefault g : ℝ)
  set r : ℝ := (prodRandomizedComplexityDefault g : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hd_le_r : d ≤ r := by
    dsimp only [d, r]
    rw [prodDistributionalComplexityDefault_eq, prodRandomizedComplexityDefault_eq]
    exact_mod_cast prodDistributionalComplexity_le_prodRandomizedComplexity (1 / 3 : ℝ≥0) g
  have hlogd_pos : 0 < Real.log (d + 2) := Real.log_pos (by linarith)
  by_cases hd0 : prodDistributionalComplexityDefault g = 0
  · simp only [d, hd0, Nat.cast_zero, zero_div]
    positivity
  · have hd_ge_one : 1 ≤ d := by
      have : 1 ≤ prodDistributionalComplexityDefault g := Nat.pos_of_ne_zero hd0
      dsimp only [d]
      exact_mod_cast this
    have hlog3 : 1 < Real.log (d + 2) := by
      have he : Real.exp 1 < 3 := by
        have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
        have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
          have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at hmul
          linarith
        have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        calc (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
              pow_le_pow_left₀ hpos.le h2 6
          _ < 3 := by norm_num
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
        _ ≤ Real.log (d + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hlogr_pos : 0 < Real.log (r + 2) := Real.log_pos (by linarith)
    have hmono_div : d / Real.log (d + 2) ≤ r / Real.log (r + 2) := by
      rw [div_le_div_iff₀ hlogd_pos hlogr_pos]
      have hdiff : Real.log (r + 2) - Real.log (d + 2) ≤ (r - d) / (d + 2) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        calc Real.log ((r + 2) / (d + 2))
            ≤ (r + 2) / (d + 2) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = (r - d) / (d + 2) := by field_simp; ring
      have h1 : d * (Real.log (r + 2) - Real.log (d + 2)) ≤ d * ((r - d) / (d + 2)) :=
        mul_le_mul_of_nonneg_left hdiff hd_nn
      have h2 : d * ((r - d) / (d + 2)) ≤ r - d := by
        have hfrac : d / (d + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        calc d * ((r - d) / (d + 2)) = (d / (d + 2)) * (r - d) := by ring
          _ ≤ 1 * (r - d) := mul_le_mul_of_nonneg_right hfrac (by linarith)
          _ = r - d := one_mul _
      nlinarith
    exact hmono_div.trans (prodRandomizedComplexity_div_log_le_sabotageComplexity g)

/-- Theorem `thm:th3` (intermediate form from line 386): for every total Boolean function `g` and
`ε ∈ (0, 1 / 2)`,
`R^prod(g) ≤ (3 / ε) · R^prod_{1/2 - ε}(g) · log(9 · R^prod(g) + 1)`. -/
theorem prodRandomizedComplexity_le_error_reduction_raw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεhalf : (ε : ℝ) < 1 / 2) (g : (ι → Bool) → Bool) :
    (prodRandomizedComplexityDefault g : ℝ) ≤
      (3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) *
        Real.log (9 * (prodRandomizedComplexityDefault g : ℝ) + 1) := by
  have h1 := prodRandomizedComplexity_le_sabotageComplexity_mul_log_sensitivity hε0 hεhalf g
  have h2 : sabotageComplexity (1 - ε) g ≤ sabotageComplexity (1 - 2 * ε) g := by
    refine sabotageComplexity_antitone ?_ g
    rw [← NNReal.coe_le_coe]
    rw [NNReal.coe_sub (show 2 * ε ≤ 1 by rw [← NNReal.coe_le_coe]; push_cast; linarith),
      NNReal.coe_sub (show ε ≤ 1 by rw [← NNReal.coe_le_coe]; push_cast; linarith)]
    push_cast
    linarith
  have h3 := sabotageComplexity_le_prodRandomizedComplexity hεhalf.le g
  have h4 : (2 * (sensitivity g : ℝ) + 1) ≤ 9 * (prodRandomizedComplexityDefault g : ℝ) + 1 := by
    have := two_mul_sensitivity_le_nine_mul_prodRandomizedComplexity g
    have hcast : (2 * sensitivity g : ℝ) ≤ 9 * (prodRandomizedComplexityDefault g : ℝ) := by
      exact_mod_cast this
    linarith
  have hrs : (sabotageComplexity (1 - ε) g : ℝ) ≤
      (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) := by
    exact_mod_cast h2.trans h3
  calc (prodRandomizedComplexityDefault g : ℝ)
      ≤ (3 / (ε : ℝ)) * (sabotageComplexity (1 - ε) g : ℝ) *
          Real.log (2 * (sensitivity g : ℝ) + 1) := h1
    _ ≤ (3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) *
          Real.log (9 * (prodRandomizedComplexityDefault g : ℝ) + 1) := by
        gcongr
        exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (sensitivity g)])

/-- Theorem `thm:th3` (solved `Õ` error-reduction form): for every total Boolean function `g` and
`ε ∈ (0, 1 / 2)`,
`R^prod(g) ≤ (21 / ε) · R^prod_{1/2 - ε}(g) · log((3 / ε) · R^prod_{1/2 - ε}(g) + 2)`. -/
theorem prodRandomizedComplexity_error_reduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεhalf : (ε : ℝ) < 1 / 2) (g : (ι → Bool) → Bool) :
    (prodRandomizedComplexityDefault g : ℝ) ≤
      (21 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) *
        Real.log ((3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) + 2) := by
  have hraw := prodRandomizedComplexity_le_error_reduction_raw hε0 hεhalf g
  have hunroll := log_unroll (Nat.cast_nonneg _)
    (show 0 ≤ (3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) by positivity) hraw
  calc (prodRandomizedComplexityDefault g : ℝ)
      ≤ 7 * ((3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ)) *
          Real.log ((3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) + 2) := hunroll
    _ = (21 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) *
          Real.log ((3 / (ε : ℝ)) * (prodRandomizedComplexity (1 / 2 - ε) g : ℝ) + 2) := by ring

end Papers.arxiv_2401_15352
