module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces",
   arXiv:2410.03687 (v1), https://arxiv.org/abs/2410.03687. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_03687/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_03687.HoffmanSensitivity

/-!
# Planar Hoffman Sensitivity Benchmarks and Theorem 4.1 Counterexamples

Planar examples (Examples 4.1 and 4.2) and counterexamples clarifying the hypotheses of
Theorem 4.1 (`arXiv:2410.03687v1`, Section 4), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2410_03687.counterexample_thm_4_1_forward`: refutation on `ℝ` (`T = [0, 1]`) of
  the forward implication `\label{3.32} → \label{4-7a}` without `\label{3.20}` on unbounded `S`.
* `Papers.arxiv_2410_03687.counterexample_thm_4_1_reverse_empty_frontier`: refutation on `ℝ`
  (`T = [0, 1]`, `a* = 0`, `b = 0`) of `\label{4-7a} → \label{3.32}` when `bdry(S_{a*, b}) = ∅`.
* `Papers.arxiv_2410_03687.counterexample_eq_4_8a_infeasible`: boundary sanity check confirming
  that `\label{4-8a}` requires feasibility `(semiInfSolSet aStar b).Nonempty`.
* `Papers.arxiv_2410_03687.ex41Dual`, `Papers.arxiv_2410_03687.ex41Rhs`,
  `Papers.arxiv_2410_03687.isCompact_semiInfSolSet_ex41`,
  `Papers.arxiv_2410_03687.activeZeroFamily_ex41`,
  `Papers.arxiv_2410_03687.iInf_activeMinimax_ex41`,
  `Papers.arxiv_2410_03687.ex41_hoffmanConst_uniform_bound`,
  `Papers.arxiv_2410_03687.ex41_hasGlobalErrorBound`,
  `Papers.arxiv_2410_03687.nonvacuity_hoffman_sensitivity`: Example 4.1 on `EuclideanSpace ℝ
  (Fin 2)`, computing the six active index sets, minimax infimum `√2 / 2`, global error bound,
  uniform Hoffman stability, and joint non-vacuity witness.
* `Papers.arxiv_2410_03687.ex42Dual`, `Papers.arxiv_2410_03687.ex42Rhs`,
  `Papers.arxiv_2410_03687.semiInfSolSet_ex42`,
  `Papers.arxiv_2410_03687.semiInfActiveSet_ex42_zero`,
  `Papers.arxiv_2410_03687.activeMinimaxEReal_ex42_zero`,
  `Papers.arxiv_2410_03687.ex42_not_minimax_condition`,
  `Papers.arxiv_2410_03687.semiInfFun_ex42_perturbed`,
  `Papers.arxiv_2410_03687.semiInfSolSet_ex42_perturbed`,
  `Papers.arxiv_2410_03687.ex42_perturbed_ratio_of_le_one`,
  `Papers.arxiv_2410_03687.ex42_not_hoffmanConst_uniform_bound`,
  `Papers.arxiv_2410_03687.counterexample_ex42_large_eps`: Example 4.2 on `EuclideanSpace ℝ
  (Fin 2)`, violating `\label{3.32}` at `0` and refuting uniform Hoffman bounds, while noting that
  the exact perturbed distance `d(u_ε, S(a_ε*, b_ε)) = √2 ε` holds for `0 < ε ≤ 1` and fails at
  `ε = 4`.

## Source correspondence

Read against `Perturbation_Version1-1.tex` (`arXiv:2410.03687v1`,
Section 4, lines 1160–1240): Theorem 4.1 and Examples 4.1–4.2.

## Formalization Notes

* `counterexample_thm_4_1_forward` refutes the unguarded forward direction `\label{3.32} →
  \label{4-7a}` on unbounded feasible sets when `\label{3.20}` is omitted.
* In Example 4.2 (line 1236), `f_{a_ε*, b_ε}(u_ε) / d(u_ε, S(a_ε*, b_ε)) = ε / √2` holds for
  `0 < ε ≤ 1` (`ex42_perturbed_ratio_of_le_one`) and fails at `ε = 4`
  (`counterexample_ex42_large_eps`), while failure of uniform Hoffman constant bounds
  (`ex42_not_hoffmanConst_uniform_bound`) holds unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03687

open Filter Set Topology Metric VariationalAnalysis
open scoped ENNReal NNReal

private lemma ereal_abs_ge_of_le_neg_ex {a : EReal} {τ : ℝ} (hτ : 0 ≤ τ)
    (hle : a ≤ ((-τ : ℝ) : EReal)) : ENNReal.ofReal τ ≤ a.abs := by
  cases a with
  | bot => exact le_top
  | top => exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hle; rw [EReal.abs_def, abs_of_nonpos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Counterexamples for `\label{th3.5}` forward direction and infeasible `\label{4-8a}` -/

section Theorem41Counterexamples

/-- Counterexample to the forward direction of Theorem 4.1 (`\label{th3.5}`, lines 1160–1169)
without `\label{3.20}`: on `X = ℝ` over `T = [0, 1]` with `a*(t) = t • id` and `b(t) = 1 - t`
(`f_{a*, b}(x) = max(-1, x)`), `S_{a*, b} = (-∞, 0]`, `\label{3.31}` holds, and `\label{3.32}`
holds with `τ = 1`, yet Hoffman's constant is not uniformly bounded below under `\label{4-7a}`. -/
theorem counterexample_thm_4_1_forward :
    let aStar : Set.Icc (0 : ℝ) 1 → StrongDual ℝ ℝ := fun t ↦ t.1 • ContinuousLinearMap.id ℝ ℝ
    let b : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ 1 - t.1
    Continuous aStar ∧ Continuous b ∧ semiInfSolSet aStar b = Iic (0 : ℝ) ∧
      frontier (semiInfSolSet aStar b) = {(0 : ℝ)} ∧
      {x : ℝ | semiInfFun aStar b x = 0} = {(0 : ℝ)} ∧
      ENNReal.ofReal 1 ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs ∧
      ¬ ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
        ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ ℝ, ‖uStar‖ ≤ 1 →
          ENNReal.ofReal c ≤
            hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde) := by
  intro aStar b
  have ha : Continuous aStar := continuous_subtype_val.smul continuous_const
  have hb : Continuous b := continuous_const.sub continuous_subtype_val
  have hf_eq : ∀ x : ℝ, semiInfFun aStar b x = max (-1) x := fun x ↦ le_antisymm
    ((semiInfFun_le_iff ha hb).mpr fun ⟨t, ht0, ht1⟩ ↦ by
      simp only [aStar, b, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [show t * x - (1 - t) = (1 - t) * (-1) + t * x by ring]
      nlinarith [le_max_left (-1 : ℝ) x, le_max_right (-1 : ℝ) x])
    (max_le (by simpa [aStar, b] using le_semiInfFun ha hb x ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      (by simpa [aStar, b] using le_semiInfFun ha hb x ⟨1, right_mem_Icc.mpr zero_le_one⟩))
  have hsol : semiInfSolSet aStar b = Iic (0 : ℝ) := by
    ext x; simp [mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb, hf_eq]
  have hfront : frontier (semiInfSolSet aStar b) = {(0 : ℝ)} := by rw [hsol, frontier_Iic]
  have hzero : {x : ℝ | semiInfFun aStar b x = 0} = {(0 : ℝ)} := by
    ext x; simp only [mem_ofPred_eq, hf_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by
      rcases le_or_gt x (-1) with hle | hgt <;>
        [rw [max_eq_left hle] at h; rw [max_eq_right hgt.le] at h] <;> linarith,
      by rintro rfl; norm_num⟩
  have hact0 : semiInfActiveSet aStar b 0 = {⟨1, right_mem_Icc.mpr zero_le_one⟩} := by
    ext ⟨t, _, _⟩; simp only [mem_semiInfActiveSet_iff, hf_eq 0, aStar, b, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_zero, zero_sub, mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext (by linarith [show max (-1 : ℝ) 0 = 0 by norm_num]),
      fun h ↦ by rw [Subtype.mk.inj h]; norm_num⟩
  have hmin1 :
      ENNReal.ofReal 1 ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs := by
    refine le_iInf₂ fun J hJ ↦ ?_; obtain ⟨x, hx_z, rfl⟩ := mem_activeZeroFamily_iff.mp hJ
    obtain rfl : x = 0 := mem_singleton_iff.mp (hzero ▸ hx_z); rw [hact0]
    have hval :
        activeMinimaxEReal aStar {⟨1, right_mem_Icc.mpr zero_le_one⟩} = ((-1 : ℝ) : EReal) := by
      rw [activeMinimaxEReal_def]
      exact le_antisymm ((iInf_le _ ⟨(-1 : ℝ), by simp⟩).trans (iSup_le fun ⟨t, ht⟩ ↦ by
        rw [mem_singleton_iff] at ht; simp [ht, aStar])) (le_iInf fun ⟨h, hh⟩ ↦
        le_trans (EReal.coe_le_coe_iff.mpr (by
          have hh1 : |h| = 1 := by simpa [Real.norm_eq_abs] using hh
          simp only [aStar, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul]
          linarith [(abs_le.mp hh1.le).1]))
          (le_iSup (fun t : ({⟨1, right_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) ↦
            (aStar t.1 h : EReal)) ⟨⟨1, _⟩, mem_singleton _⟩))
    rw [hval, EReal.abs_def, abs_neg, abs_one]
  refine ⟨ha, hb, hsol, hfront, hzero, hmin1, ?_⟩; rintro ⟨c, ε, hc_pos, hε_pos, hstab⟩
  set δ : ℝ := min 1 ((min (1 / 2) (c / 2)) / ε)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (lt_min one_half_pos (half_pos hc_pos)) hε_pos)
  set r : ℝ := ε * δ; have hr_pos : 0 < r := mul_pos hε_pos hδ_pos
  have hr_le : r ≤ min (1 / 2) (c / 2) := by
    change ε * δ ≤ min (1 / 2) (c / 2); rw [mul_comm, ← le_div_iff₀ hε_pos]; exact min_le_right _ _
  have hr_lt1 : r < 1 := (hr_le.trans (min_le_left _ _)).trans_lt one_half_lt_one
  have hr_lt_c : r < c := (hr_le.trans (min_le_right _ _)).trans_lt (half_lt_self hc_pos)
  set uStar : StrongDual ℝ ℝ := (-δ) • ContinuousLinearMap.id ℝ ℝ
  have hu_norm : ‖uStar‖ ≤ 1 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos hδ_pos]
    exact min_le_left _ _
  have hge := hstab 0 (hfront ▸ mem_singleton 0) uStar hu_norm
  have haP := continuous_perturbedDual ha ε uStar; have hbP := continuous_perturbedRhs hb ε uStar 0
  have hfP_eq : ∀ x : ℝ, semiInfFun (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar 0) x =
      max (-1) x - r * x := fun x ↦ by
    rw [semiInfFun_perturbed ha hb, hf_eq]
    simp only [uStar, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, r]; ring
  have hSP : semiInfSolSet (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar 0) =
      Icc (-(1 / r)) 0 := by
    ext x; rw [mem_semiInfSolSet_iff_semiInfFun_le_zero haP hbP, hfP_eq, sub_nonpos, max_le_iff,
      mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp ((le_div_iff₀ hr_pos).mpr (by linarith)), by
      by_contra! hx_pos; have := mul_lt_mul_of_pos_right hr_lt1 hx_pos; linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by have := (le_div_iff₀ hr_pos).mp (neg_le.mp h1); linarith,
        by nlinarith [hr_pos, hr_lt1]⟩⟩
  set x₀ : ℝ := -(2 / r)
  have hx₀_not : x₀ ∉ semiInfSolSet (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar 0) := by
    rw [hSP, mem_Icc, not_and_or]; left; have := div_lt_div_of_pos_right one_lt_two hr_pos
    dsimp only [x₀]; linarith
  have hfP_x₀ : semiInfFun (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar 0) x₀ = 1 := by
    rw [hfP_eq, max_eq_left (show x₀ ≤ -1 by
      dsimp only [x₀]; rw [neg_le_neg_iff, one_le_div hr_pos]
      exact hr_le.trans ((min_le_left _ _).trans (by norm_num)))]
    dsimp only [x₀]; field_simp [hr_pos.ne']; ring
  have hdist_ge : ENNReal.ofReal (1 / r) ≤ Metric.infEDist x₀
      (semiInfSolSet (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar 0)) := by
    rw [hSP]; refine le_iInf₂ fun y hy ↦ ?_; rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : y - x₀ = y + 2 / r := by dsimp only [x₀]; ring
    have h1 : 1 / r ≤ y + 2 / r := by linarith [hy.1, show 2 / r = 1 / r + 1 / r by ring]
    exact (h1.trans_eq h2.symm).trans ((le_abs_self (y - x₀)).trans_eq (abs_sub_comm y x₀))
  have hmod_le :
      hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar 0) ≤ ENNReal.ofReal r := by
    rw [hoffmanConst_eq_biInf haP hbP]; refine (iInf₂_le x₀ hx₀_not).trans ?_
    rw [hfP_x₀]; refine (ENNReal.div_le_div_left hdist_ge _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (div_pos zero_lt_one hr_pos), one_div_one_div]
  have hc_le_r := (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp (hge.trans hmod_le); linarith

/-- Boundary check confirming the feasibility assumption in `\label{4-8a}` (line 1172): on `X = ℝ`
over `T = [0, 1]` with `a*(t) = (2t - 1) • id` and `b(t) = -1`, `S_{a*, b} = ∅` and
`activeZeroFamily = ∅` (empty infimum `⊤`), while `hoffmanConst aStar b = 0`. -/
theorem counterexample_eq_4_8a_infeasible :
    let aStar : Set.Icc (0 : ℝ) 1 → StrongDual ℝ ℝ :=
      fun t ↦ (2 * t.1 - 1) • ContinuousLinearMap.id ℝ ℝ
    let b : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ -1
    Continuous aStar ∧ Continuous b ∧ semiInfSolSet aStar b = ∅ ∧ activeZeroFamily aStar b = ∅ ∧
      hoffmanConst aStar b = 0 ∧
      hoffmanConst aStar b < ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs := by
  intro aStar b
  have ha : Continuous aStar :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const
  have hb : Continuous b := continuous_const
  have hf_ge1 : ∀ x : ℝ, 1 ≤ semiInfFun aStar b x := fun x ↦ by
    have h0 := le_semiInfFun ha hb x ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have h1 := le_semiInfFun ha hb x ⟨1, right_mem_Icc.mpr zero_le_one⟩
    simp only [aStar, b, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h0 h1; linarith
  have hS_empty : semiInfSolSet aStar b = ∅ := by
    ext x; simp only [mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb, mem_empty_iff_false,
      iff_false, not_le]; linarith [hf_ge1 x]
  have hJ_empty : activeZeroFamily aStar b = ∅ := by
    ext J; simp only [mem_activeZeroFamily_iff, mem_empty_iff_false, iff_false, not_exists,
      not_and]; intro x _; linarith [hf_ge1 x]
  have hhoff0 : hoffmanConst aStar b = 0 := by
    rw [hoffmanConst_eq_globalErrorModulus ha hb]
    exact globalErrorModulus_eq_zero_of_sublevelZero_eq_empty
      ((semiInfSolSet_eq_sublevelZero ha hb).symm.trans hS_empty)
      ⟨0, by rw [semiInfEReal_apply]; exact EReal.coe_ne_top _⟩
  exact ⟨ha, hb, hS_empty, hJ_empty, hhoff0, by rw [hhoff0, hJ_empty]; simp⟩

/-- Counterexample confirming necessity of `(frontier (semiInfSolSet aStar b)).Nonempty` in the
reverse direction of Theorem 4.1 (`hoffmanConst_uniform_bound_iff`): on `X = ℝ` over `T = [0, 1]`
with `a*(t) = 0` and `b(t) = 0`, `S_{a*, b} = ℝ` (`bdry(S_{a*, b}) = ∅`), so `(4-7a)` holds
vacuously, while `activeZeroFamily aStar b = {Set.univ}` has minimax value `0`, violating
`\label{3.32}`. -/
theorem counterexample_thm_4_1_reverse_empty_frontier :
    let aStar : Set.Icc (0 : ℝ) 1 → StrongDual ℝ ℝ := fun _ ↦ 0
    let b : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 0
    Continuous aStar ∧ Continuous b ∧
      semiInfSolSet aStar b = Set.univ ∧ (semiInfSolSet aStar b).Nonempty ∧
      frontier (semiInfSolSet aStar b) = ∅ ∧
      (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
        ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ ℝ, ‖uStar‖ ≤ 1 →
          ENNReal.ofReal c ≤
            hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde)) ∧
      (⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs) = 0 ∧
      ¬ (∃ τ : ℝ, 0 < τ ∧
          ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs) := by
  intro aStar b
  have ha : Continuous aStar := continuous_const
  have hb : Continuous b := continuous_const
  have hsol : semiInfSolSet aStar b = Set.univ := by
    ext x
    simp [aStar, b, mem_semiInfSolSet_iff]
  have hfront : frontier (semiInfSolSet aStar b) = ∅ := by
    rw [hsol, frontier_univ]
  have hf0 : semiInfFun aStar b 0 = 0 := by
    refine le_antisymm ((semiInfFun_le_iff ha hb).mpr fun t ↦ by simp [aStar, b]) ?_
    simpa [aStar, b] using le_semiInfFun ha hb 0 ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hact0 : semiInfActiveSet aStar b 0 = Set.univ := by
    ext t
    simp [mem_semiInfActiveSet_iff, hf0, aStar, b]
  have hmin0 : activeMinimaxEReal aStar Set.univ = 0 := by
    rw [activeMinimaxEReal_def]
    have hconst : ∀ h : Metric.sphere (0 : ℝ) 1,
        (⨆ t : (Set.univ : Set (Set.Icc (0 : ℝ) 1)), (aStar t.1 h.1 : EReal)) = 0 := by
      intro h
      have : Nonempty (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
        ⟨⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial⟩⟩
      have hzero : ∀ t : (Set.univ : Set (Set.Icc (0 : ℝ) 1)), (aStar t.1 h.1 : EReal) = 0 := by
        intro _
        dsimp [aStar]
        simp
      simp_rw [hzero]
      exact iSup_const
    have : Nonempty (Metric.sphere (0 : ℝ) 1) := ⟨⟨1, by simp⟩⟩
    simp_rw [hconst]
    exact iInf_const
  have hiInf0 : (⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs) = 0 := by
    refine le_antisymm ?_ bot_le
    refine (iInf₂_le Set.univ (mem_activeZeroFamily_iff.mpr ⟨0, hf0, hact0⟩)).trans ?_
    rw [hmin0, EReal.abs_zero]
  have hvac : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ ℝ, ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde) := by
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun xTilde hx _ _ ↦ ?_⟩
    rw [hfront] at hx
    exact False.elim hx
  refine ⟨ha, hb, hsol, ⟨0, by rw [hsol]; trivial⟩, hfront, hvac, hiInf0, ?_⟩
  rintro ⟨τ, hτ, hle⟩
  rw [hiInf0] at hle
  exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hτ)

end Theorem41Counterexamples

/-! ### Planar benchmark Example 4.1 (`lines 1193–1213`) and Example 4.2 (`lines 1217–1240`) -/

section PlanarExamples

private lemma innerSL_fin2_apply (a c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ !₂[a, c] x = a * x 0 + c * x 1 := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]
private lemma norm_fin2_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_fin2_eq_one_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = 1 ↔ (x 0) ^ 2 + (x 1) ^ 2 = 1 :=
  ⟨fun h ↦ by rw [← norm_fin2_sq, h, one_pow],
   fun h ↦ by
     have hsq : ‖x‖ ^ 2 = 1 := by rw [norm_fin2_sq, h]
     nlinarith [norm_nonneg x]⟩

/-- Dual functional family `a*(0) = (1, 1)`, `a*(1) = (-2, 1)`, `a*(2) = (1, -2)` of Example 4.1
(`Perturbation_Version1-1.tex` line 1196). -/
def ex41Dual : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => innerSL ℝ !₂[(1 : ℝ), 1] | 1 => innerSL ℝ !₂[(-2 : ℝ), 1] | 2 => innerSL ℝ !₂[(1 : ℝ), -2]

/-- Right-hand side `b = (1, 2, 2)` of Example 4.1 (`Perturbation_Version1-1.tex` line 1196). -/
def ex41Rhs : Fin 3 → ℝ := ![1, 2, 2]

private lemma ex41Dual_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex41Dual 0 x = x 0 + x 1 ∧ ex41Dual 1 x = -2 * x 0 + x 1 ∧ ex41Dual 2 x = x 0 - 2 * x 1 :=
  ⟨by simpa [ex41Dual] using innerSL_fin2_apply 1 1 x,
   by simpa [ex41Dual] using innerSL_fin2_apply (-2) 1 x,
   by simpa [ex41Dual, sub_eq_add_neg, neg_mul] using innerSL_fin2_apply 1 (-2) x⟩

private lemma semiInfFun_ex41 (x : EuclideanSpace ℝ (Fin 2)) :
    semiInfFun ex41Dual ex41Rhs x =
      max (x 0 + x 1 - 1) (max (-2 * x 0 + x 1 - 2) (x 0 - 2 * x 1 - 2)) := by
  have ha : Continuous ex41Dual := continuous_of_discreteTopology
  have hb : Continuous ex41Rhs := continuous_of_discreteTopology
  have h := ex41Dual_apply x
  refine le_antisymm ((semiInfFun_le_iff ha hb).mpr fun t ↦ ?_) (max_le ?_ (max_le ?_ ?_))
  · fin_cases t
    · change ex41Dual 0 x - ex41Rhs 0 ≤ _; rw [h.1]; exact le_max_left _ _
    · change ex41Dual 1 x - ex41Rhs 1 ≤ _
      rw [h.2.1]; exact (le_max_left _ _).trans (le_max_right _ _)
    · change ex41Dual 2 x - ex41Rhs 2 ≤ _
      rw [h.2.2]; exact (le_max_right _ _).trans (le_max_right _ _)
  · simpa [h.1, ex41Rhs] using le_semiInfFun ha hb x 0
  · simpa [h.2.1, ex41Rhs] using le_semiInfFun ha hb x 1
  · simpa [h.2.2, ex41Rhs] using le_semiInfFun ha hb x 2

/-- Compactness and nonemptiness of the feasible triangle in Example 4.1. -/
theorem isCompact_semiInfSolSet_ex41 :
    IsCompact (semiInfSolSet ex41Dual ex41Rhs) ∧ (semiInfSolSet ex41Dual ex41Rhs).Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ semiInfSolSet ex41Dual ex41Rhs :=
    mem_semiInfSolSet_iff.mpr fun t ↦ by
      have h := ex41Dual_apply 0; fin_cases t <;> simp [h, ex41Rhs]
  have hsub : semiInfSolSet ex41Dual ex41Rhs ⊆ Metric.closedBall 0 3 := fun x hx ↦ by
    have h := ex41Dual_apply x
    rw [mem_semiInfSolSet_iff] at hx
    have h0' := hx 0; have h1' := hx 1; have h2' := hx 2
    simp only [h.1, h.2.1, h.2.2, ex41Rhs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0' h1' h2'
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by rw [norm_fin2_sq]; nlinarith
    nlinarith [norm_nonneg x]
  exact ⟨(ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
    (isClosed_semiInfSolSet ex41Dual ex41Rhs) hsub, ⟨0, h0⟩⟩

/-- Exact family of zero-level active sets `J = {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}}` in
Example 4.1 (`Perturbation_Version1-1.tex` line 1200). -/
theorem activeZeroFamily_ex41 :
    activeZeroFamily ex41Dual ex41Rhs = {{(0 : Fin 3)}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}} := by
  have ha : Continuous ex41Dual := continuous_of_discreteTopology
  have hb : Continuous ex41Rhs := continuous_of_discreteTopology
  have hwit : ∀ (J : Set (Fin 3)) (x₁ x₂ : ℝ), semiInfFun ex41Dual ex41Rhs !₂[x₁, x₂] = 0 →
      (∀ t : Fin 3, ex41Dual t !₂[x₁, x₂] - ex41Rhs t = 0 ↔ t ∈ J) →
      ∃ x, semiInfFun ex41Dual ex41Rhs x = 0 ∧ semiInfActiveSet ex41Dual ex41Rhs x = J :=
    fun J x₁ x₂ hf hact ↦
      ⟨!₂[x₁, x₂], hf, Set.ext fun t ↦ by rw [mem_semiInfActiveSet_iff, hf, hact]⟩
  ext J; simp only [mem_activeZeroFamily_iff, mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨x, hx_z, rfl⟩; have hne := nonempty_semiInfActiveSet ha hb x
    have hnot : ¬ ((0 : Fin 3) ∈ semiInfActiveSet ex41Dual ex41Rhs x ∧
        (1 : Fin 3) ∈ semiInfActiveSet ex41Dual ex41Rhs x ∧
        (2 : Fin 3) ∈ semiInfActiveSet ex41Dual ex41Rhs x) := by
      rintro ⟨h0, h1, h2⟩; have h := ex41Dual_apply x
      rw [mem_semiInfActiveSet_iff, hx_z, h.1] at h0
      rw [mem_semiInfActiveSet_iff, hx_z, h.2.1] at h1
      rw [mem_semiInfActiveSet_iff, hx_z, h.2.2] at h2; simp [ex41Rhs] at h0 h1 h2; linarith
    by_cases h0 : (0 : Fin 3) ∈ semiInfActiveSet ex41Dual ex41Rhs x <;>
    by_cases h1 : (1 : Fin 3) ∈ semiInfActiveSet ex41Dual ex41Rhs x <;>
    by_cases h2 : (2 : Fin 3) ∈ semiInfActiveSet ex41Dual ex41Rhs x
    · exact absurd ⟨h0, h1, h2⟩ hnot
    · refine .inr (.inr (.inr (.inl ?_)))
      ext t
      fin_cases t <;> simp [h0, h1, h2]
    · refine .inr (.inr (.inr (.inr (.inr ?_))))
      ext t
      fin_cases t <;> simp [h0, h1, h2]
    · refine .inl ?_
      ext t
      fin_cases t <;> simp [h0, h1, h2]
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      ext t
      fin_cases t <;> simp [h0, h1, h2]
    · refine .inr (.inl ?_)
      ext t
      fin_cases t <;> simp [h0, h1, h2]
    · refine .inr (.inr (.inl ?_))
      ext t
      fin_cases t <;> simp [h0, h1, h2]
    · obtain ⟨t, ht⟩ := hne
      fin_cases t <;> contradiction
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine hwit _ (1 / 2) (1 / 2) (by rw [semiInfFun_ex41]; norm_num) fun t ↦ ?_
      fin_cases t <;> simp [ex41Dual, ex41Rhs, innerSL_fin2_apply] <;> norm_num
    · refine hwit _ (-1) 0 (by rw [semiInfFun_ex41]; norm_num) fun t ↦ ?_
      fin_cases t <;> simp [ex41Dual, ex41Rhs, innerSL_fin2_apply] <;> norm_num
    · refine hwit _ 0 (-1) (by rw [semiInfFun_ex41]; norm_num) fun t ↦ ?_
      fin_cases t <;> simp [ex41Dual, ex41Rhs, innerSL_fin2_apply] <;> norm_num
    · refine hwit _ (-1 / 3) (4 / 3) (by rw [semiInfFun_ex41]; norm_num) fun t ↦ ?_
      fin_cases t <;> simp [ex41Dual, ex41Rhs, innerSL_fin2_apply] <;> norm_num
    · refine hwit _ (-2) (-2) (by rw [semiInfFun_ex41]; norm_num) fun t ↦ ?_
      fin_cases t <;> simp [ex41Dual, ex41Rhs, innerSL_fin2_apply] <;> norm_num
    · refine hwit _ (4 / 3) (-1 / 3) (by rw [semiInfFun_ex41]; norm_num) fun t ↦ ?_
      fin_cases t <;> simp [ex41Dual, ex41Rhs, innerSL_fin2_apply] <;> norm_num

private lemma ex41_minimax_le_of_witness {J : Set (Fin 3)} (h₁ h₂ : ℝ)
    (hsph : h₁ ^ 2 + h₂ ^ 2 = 1) {τ : ℝ} (hle : ∀ t ∈ J, ex41Dual t !₂[h₁, h₂] ≤ -τ) :
    activeMinimaxEReal ex41Dual J ≤ ((-τ : ℝ) : EReal) := by
  rw [activeMinimaxEReal_def]
  exact (iInf_le _ ⟨!₂[h₁, h₂], by
    rw [Metric.mem_sphere, dist_zero_right, norm_fin2_eq_one_iff]; simpa using hsph⟩).trans
    (iSup_le fun ⟨t, ht⟩ ↦ EReal.coe_le_coe_iff.mpr (hle t ht))

/-- Exact minimax infimum `√2 / 2` over the six active index sets in Example 4.1
(`Perturbation_Version1-1.tex` line 1209). -/
theorem iInf_activeMinimax_ex41 :
    (⨅ J ∈ activeZeroFamily ex41Dual ex41Rhs, (activeMinimaxEReal ex41Dual J).abs) =
      ENNReal.ofReal (Real.sqrt 2 / 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith
  have h12_eq : activeMinimaxEReal ex41Dual ({(1 : Fin 3), 2} : Set (Fin 3)) =
      ((-(Real.sqrt 2 / 2) : ℝ) : EReal) := by
    refine le_antisymm (ex41_minimax_le_of_witness (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
      (by linarith) fun t ht ↦ ?_) (by
      rw [activeMinimaxEReal_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_
      have hh_sq : (h 0) ^ 2 + (h 1) ^ 2 = 1 := (norm_fin2_eq_one_iff h).mp (by simpa using hh)
      have hsum_le : h 0 + h 1 ≤ Real.sqrt 2 := by nlinarith [sq_nonneg (h 0 - h 1)]
      have ha := ex41Dual_apply h
      have hmax_ge : -(Real.sqrt 2 / 2) ≤ max (ex41Dual 1 h) (ex41Dual 2 h) := by
        rw [ha.2.1, ha.2.2]; rcases le_or_gt (-2 * h 0 + h 1) (h 0 - 2 * h 1) with hle | hgt
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hgt.le]; linarith
      rcases le_max_iff.mp hmax_ge with h1 | h2
      · exact (EReal.coe_le_coe_iff.mpr h1).trans (le_iSup
          (fun t : ({(1 : Fin 3), 2} : Set (Fin 3)) ↦ (ex41Dual t.1 h : EReal)) ⟨1, mem_insert 1 _⟩)
      · exact (EReal.coe_le_coe_iff.mpr h2).trans (le_iSup
          (fun t : ({(1 : Fin 3), 2} : Set (Fin 3)) ↦ (ex41Dual t.1 h : EReal))
          ⟨2, mem_insert_of_mem 1 (mem_singleton 2)⟩))
    have ha := ex41Dual_apply !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    rcases ht with rfl | rfl
    · rw [ha.2.1]
      simp
      linarith
    · rw [ha.2.2]
      simp
      linarith
  refine le_antisymm ((iInf₂_le _ (activeZeroFamily_ex41 ▸ by simp :
        ({(1 : Fin 3), 2} : Set (Fin 3)) ∈ activeZeroFamily ex41Dual ex41Rhs)).trans
      (by rw [h12_eq, EReal.abs_def, abs_neg, abs_of_pos (half_pos hs2_pos)]))
    (le_iInf₂ fun J hJ ↦ ?_)
  rw [activeZeroFamily_ex41] at hJ; refine ereal_abs_ge_of_le_neg_ex (half_pos hs2_pos).le ?_
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ex41_minimax_le_of_witness (-1) 0 (by norm_num) fun t ht ↦ ?_
    rcases mem_singleton_iff.mp ht with rfl; rw [(ex41Dual_apply !₂[(-1 : ℝ), 0]).1]; simp; linarith
  · refine ex41_minimax_le_of_witness 1 0 (by norm_num) fun t ht ↦ ?_
    rcases mem_singleton_iff.mp ht with rfl
    rw [(ex41Dual_apply !₂[(1 : ℝ), 0]).2.1]; simp; linarith
  · refine ex41_minimax_le_of_witness 0 1 (by norm_num) fun t ht ↦ ?_
    rcases mem_singleton_iff.mp ht with rfl
    rw [(ex41Dual_apply !₂[(0 : ℝ), 1]).2.2]; simp; linarith
  · refine ex41_minimax_le_of_witness 0 (-1) (by norm_num) fun t ht ↦ ?_
    have ha := ex41Dual_apply !₂[(0 : ℝ), -1]
    rcases ht with rfl | rfl
    · rw [ha.1]
      simp
      linarith
    · rw [ha.2.1]
      simp
      linarith
  · exact le_of_eq h12_eq
  · refine ex41_minimax_le_of_witness (-1) 0 (by norm_num) fun t ht ↦ ?_
    have ha := ex41Dual_apply !₂[(-1 : ℝ), 0]
    rcases ht with rfl | rfl
    · rw [ha.1]
      simp
      linarith
    · rw [ha.2.2]
      simp
      linarith

/-- Global error bound property for the unperturbed planar system of Example 4.1. -/
theorem ex41_hasGlobalErrorBound : HasGlobalErrorBound (semiInfEReal ex41Dual ex41Rhs) := by
  have ha : Continuous ex41Dual := continuous_of_discreteTopology
  have hb : Continuous ex41Rhs := continuous_of_discreteTopology
  rw [hasGlobalErrorBound_semiInfEReal_iff_pos_hoffmanConst ha hb]
  have hge := hoffmanConst_ge_iInf_activeMinimax ha hb isCompact_semiInfSolSet_ex41.2
  rw [iInf_activeMinimax_ex41] at hge
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos (Real.sqrt_pos.mpr two_pos))) hge

/-- Uniform Hoffman constant stability for Example 4.1 (`Perturbation_Version1-1.tex` line 1211). -/
theorem ex41_hoffmanConst_uniform_bound :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet ex41Dual ex41Rhs),
        ∀ uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual ex41Dual ε uStar) (perturbedRhs ex41Rhs ε uStar xTilde) := by
  have ⟨hcomp, hne⟩ := isCompact_semiInfSolSet_ex41
  exact (hoffmanConst_uniform_bound_of_isCompact_solSet continuous_of_discreteTopology
    continuous_of_discreteTopology hcomp hne).mp
    ⟨Real.sqrt 2 / 2, half_pos (Real.sqrt_pos.mpr two_pos), le_of_eq iInf_activeMinimax_ex41.symm⟩

/-- Concrete joint-hypothesis non-vacuity witness for Section 4
(`hoffmanConst_ge_iInf_activeMinimax`, `hoffmanConst_uniform_bound_iff`, and
`hoffmanConst_uniform_bound_of_isCompact_solSet`) instantiated on Example 4.1. -/
theorem nonvacuity_hoffman_sensitivity :
    Continuous ex41Dual ∧ Continuous ex41Rhs ∧
      IsCompact (semiInfSolSet ex41Dual ex41Rhs) ∧
      (semiInfSolSet ex41Dual ex41Rhs).Nonempty ∧
      (frontier (semiInfSolSet ex41Dual ex41Rhs)).Nonempty ∧
      HasGlobalErrorBound (semiInfEReal ex41Dual ex41Rhs) ∧
      ENNReal.ofReal (Real.sqrt 2 / 2) ≤ hoffmanConst ex41Dual ex41Rhs ∧
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
        ∀ xTilde ∈ frontier (semiInfSolSet ex41Dual ex41Rhs),
          ∀ uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ‖uStar‖ ≤ 1 →
          ENNReal.ofReal c ≤
            hoffmanConst (perturbedDual ex41Dual ε uStar)
              (perturbedRhs ex41Rhs ε uStar xTilde) := by
  have ha : Continuous ex41Dual := continuous_of_discreteTopology
  have hb : Continuous ex41Rhs := continuous_of_discreteTopology
  obtain ⟨hcomp, hne⟩ := isCompact_semiInfSolSet_ex41
  have hmin : ENNReal.ofReal (Real.sqrt 2 / 2) ≤
      ⨅ J ∈ activeZeroFamily ex41Dual ex41Rhs, (activeMinimaxEReal ex41Dual J).abs :=
    le_of_eq iInf_activeMinimax_ex41.symm
  have hfr_eq := frontier_semiInfSolSet_eq_zeroSet_of_minimax_pos ha hb
    (half_pos (Real.sqrt_pos.mpr two_pos)) hmin
  have hfr_ne : (frontier (semiInfSolSet ex41Dual ex41Rhs)).Nonempty := by
    rw [hfr_eq]
    refine ⟨!₂[(1 / 2 : ℝ), 1 / 2], ?_⟩
    change semiInfFun ex41Dual ex41Rhs !₂[(1 / 2 : ℝ), 1 / 2] = 0
    rw [semiInfFun_ex41]
    norm_num
  have hhoff := hmin.trans (hoffmanConst_ge_iInf_activeMinimax ha hb hne)
  exact ⟨ha, hb, hcomp, hne, hfr_ne, ex41_hasGlobalErrorBound, hhoff,
    ex41_hoffmanConst_uniform_bound⟩

/-- Dual functional family `a*(0) = (1, 1)`, `a*(1) = (-1, -1)` of Example 4.2
(`Perturbation_Version1-1.tex` line 1220). -/
def ex42Dual : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => innerSL ℝ !₂[(1 : ℝ), 1] | 1 => innerSL ℝ !₂[(-1 : ℝ), -1]

/-- Right-hand side `b = (0, 0)` of Example 4.2 (`Perturbation_Version1-1.tex` line 1220). -/
def ex42Rhs : Fin 2 → ℝ := fun _ ↦ 0

private lemma ex42Dual_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Dual 0 x = x 0 + x 1 ∧ ex42Dual 1 x = -(x 0 + x 1) :=
  ⟨by simpa [ex42Dual] using innerSL_fin2_apply 1 1 x,
   by simpa [ex42Dual] using (innerSL_fin2_apply (-1) (-1) x).trans (by ring)⟩

private lemma semiInfFun_ex42 (x : EuclideanSpace ℝ (Fin 2)) :
    semiInfFun ex42Dual ex42Rhs x = |x 0 + x 1| := by
  have ha : Continuous ex42Dual := continuous_of_discreteTopology
  have hb : Continuous ex42Rhs := continuous_of_discreteTopology
  have h := ex42Dual_apply x; rw [abs_eq_max_neg]
  refine le_antisymm ((semiInfFun_le_iff ha hb).mpr fun t ↦ ?_) (max_le ?_ ?_)
  · fin_cases t
    · change ex42Dual 0 x - ex42Rhs 0 ≤ _; rw [h.1]; simp [ex42Rhs]
    · change ex42Dual 1 x - ex42Rhs 1 ≤ _; rw [h.2]; simp [ex42Rhs]
  · simpa [h.1, ex42Rhs] using le_semiInfFun ha hb x 0
  · simpa [h.2, ex42Rhs] using le_semiInfFun ha hb x 1

/-- Solution line `S_{a*, b} = {(x₁, x₂) | x₁ + x₂ = 0}` in Example 4.2 (line 1222). -/
theorem semiInfSolSet_ex42 :
    semiInfSolSet ex42Dual ex42Rhs = {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
  ext x; rw [mem_semiInfSolSet_iff_semiInfFun_le_zero continuous_of_discreteTopology
    continuous_of_discreteTopology, semiInfFun_ex42]; simp [abs_nonpos_iff]

/-- Full active index set `J_{a*, b}(0) = T` at the origin in Example 4.2 (line 1224). -/
theorem semiInfActiveSet_ex42_zero : semiInfActiveSet ex42Dual ex42Rhs 0 = Set.univ := by
  have h := ex42Dual_apply 0
  ext t; fin_cases t <;> simp [mem_semiInfActiveSet_iff, semiInfFun_ex42, h, ex42Rhs]

/-- Vanishing minimax value `min_{‖h‖ = 1} max_{t ∈ T} ⟨a*(t), h⟩ = 0` violating `\label{3.32}`
in Example 4.2 (lines 1224–1226). -/
theorem activeMinimaxEReal_ex42_zero :
    activeMinimaxEReal ex42Dual (semiInfActiveSet ex42Dual ex42Rhs 0) = 0 := by
  rw [semiInfActiveSet_ex42_zero, activeMinimaxEReal_def]
  have hunit : !₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_fin2_eq_one_iff]
    simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_antisymm ((iInf_le _ ⟨!₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)], hunit⟩).trans
      (iSup_le fun ⟨t, _⟩ ↦ ?_)) (le_iInf fun ⟨h, _⟩ ↦ ?_)
  · have ha := ex42Dual_apply !₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)]
    fin_cases t
    · change (ex42Dual 0 !₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)] : EReal) ≤ 0; rw [ha.1]; simp
    · change (ex42Dual 1 !₂[Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)] : EReal) ≤ 0; rw [ha.2]; simp
  · have ha := ex42Dual_apply h
    let g : ↥(Set.univ : Set (Fin 2)) → EReal := fun t ↦ (ex42Dual t.1 h : EReal)
    rcases le_total 0 (h 0 + h 1) with hnn | hnp
    · exact (EReal.coe_nonneg.mpr hnn).trans (by rw [← ha.1]; exact le_iSup g ⟨0, trivial⟩)
    · exact (EReal.coe_nonneg.mpr (neg_nonneg.mpr hnp)).trans
        (by rw [← ha.2]; exact le_iSup g ⟨1, trivial⟩)

/-- Explicit violation of condition `\label{3.32}` in Example 4.2 (`Perturbation_Version1-1.tex`
line 1226). -/
theorem ex42_not_minimax_condition :
    ¬ ∃ τ : ℝ, 0 < τ ∧
        ENNReal.ofReal τ ≤
          ⨅ J ∈ activeZeroFamily ex42Dual ex42Rhs, (activeMinimaxEReal ex42Dual J).abs := by
  rintro ⟨τ, hτ, hle⟩
  have h0_z : semiInfFun ex42Dual ex42Rhs 0 = 0 := by
    rw [semiInfFun_ex42]
    simp
  have hmem : semiInfActiveSet ex42Dual ex42Rhs 0 ∈ activeZeroFamily ex42Dual ex42Rhs :=
    mem_activeZeroFamily_iff.mpr ⟨0, h0_z, rfl⟩
  have h0_le := hle.trans (iInf₂_le _ hmem)
  rw [activeMinimaxEReal_ex42_zero, EReal.abs_zero] at h0_le
  exact not_lt_of_ge h0_le (ENNReal.ofReal_pos.mpr hτ)

/-- Explicit perturbed residual formula `f_{a_ε*, b_ε}(x) = max(x₁ + x₂ + ε x₂, -x₁ - x₂ + ε x₂)`
in Example 4.2 (`Perturbation_Version1-1.tex` line 1230). -/
theorem semiInfFun_ex42_perturbed (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ !₂[(0 : ℝ), 1]
    semiInfFun (perturbedDual ex42Dual ε uStar) (perturbedRhs ex42Rhs ε uStar 0) x =
      max (x 0 + x 1 + ε * x 1) (-x 0 - x 1 + ε * x 1) := by
  intro uStar
  have ha : Continuous ex42Dual := continuous_of_discreteTopology
  have hb : Continuous ex42Rhs := continuous_of_discreteTopology
  have hu : uStar x = x 1 := by
    simpa [uStar] using innerSL_fin2_apply 0 1 x
  rw [semiInfFun_perturbed ha hb, semiInfFun_ex42, sub_zero, hu, abs_eq_max_neg]
  have hneg : -(x 0 + x 1) = -x 0 - x 1 := by ring
  rw [hneg, max_add_add_right]

/-- Exact perturbed solution cone `S(a_ε*, b_ε) = {(x₁, x₂) | x₁ + (1 + ε) x₂ ≤ 0 ∧
x₁ + (1 - ε) x₂ ≥ 0}` in Example 4.2 (line 1232). -/
theorem semiInfSolSet_ex42_perturbed (ε : ℝ) :
    let uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ !₂[(0 : ℝ), 1]
    semiInfSolSet (perturbedDual ex42Dual ε uStar) (perturbedRhs ex42Rhs ε uStar 0) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + (1 + ε) * x 1 ≤ 0 ∧ 0 ≤ x 0 + (1 - ε) * x 1} := by
  intro uStar
  have hu : ∀ x : EuclideanSpace ℝ (Fin 2), uStar x = x 1 := fun x ↦ by
    simpa [uStar] using innerSL_fin2_apply 0 1 x
  have hu0 : uStar 0 = 0 := map_zero uStar
  ext x; simp only [mem_semiInfSolSet_iff, perturbedDual_apply, perturbedRhs_apply, add_apply,
    smul_apply, smul_eq_mul, hu0, mul_zero, add_zero, hu, ex42Rhs, mem_ofPred_eq]
  have h := ex42Dual_apply x
  refine ⟨fun ht ↦ ?_, fun ⟨h0, h1⟩ t ↦ ?_⟩
  · have ht0 := ht 0; have ht1 := ht 1; rw [h.1] at ht0; rw [h.2] at ht1
    exact ⟨by linarith, by linarith⟩
  · fin_cases t
    · dsimp
      rw [h.1]
      linarith
    · dsimp
      rw [h.2]
      linarith

/-- Exact perturbed ratio `f_{a_ε*, b_ε}(u_ε) / d(u_ε, S(a_ε*, b_ε)) = ε / √2 < ε` for
`u_ε = (-ε, ε)` and `0 < ε ≤ 1` in Example 4.2 (lines 1230–1239). -/
theorem ex42_perturbed_ratio_of_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ !₂[(0 : ℝ), 1]
    let aP := perturbedDual ex42Dual ε uStar
    let bP := perturbedRhs ex42Rhs ε uStar 0
    let uε : EuclideanSpace ℝ (Fin 2) := !₂[-ε, ε]
    ‖uStar‖ = 1 ∧ semiInfFun aP bP uε = ε ^ 2 ∧
      Metric.infEDist uε (semiInfSolSet aP bP) = ENNReal.ofReal (Real.sqrt 2 * ε) ∧
      ENNReal.ofReal (semiInfFun aP bP uε) / Metric.infEDist uε (semiInfSolSet aP bP) =
        ENNReal.ofReal (ε / Real.sqrt 2) ∧
      hoffmanConst aP bP ≤ ENNReal.ofReal (ε / Real.sqrt 2) ∧
      hoffmanConst aP bP < ENNReal.ofReal ε := by
  intro uStar aP bP uε
  have ha : Continuous ex42Dual := continuous_of_discreteTopology
  have hb : Continuous ex42Rhs := continuous_of_discreteTopology
  have haP := continuous_perturbedDual ha ε uStar; have hbP := continuous_perturbedRhs hb ε uStar 0
  have hu_norm : ‖uStar‖ = 1 := by rw [innerSL_apply_norm, norm_fin2_eq_one_iff]; norm_num
  have huStar_apply : ∀ x : EuclideanSpace ℝ (Fin 2), uStar x = x 1 := fun x ↦ by
    simpa [uStar] using innerSL_fin2_apply 0 1 x
  have hfP_eq : ∀ x : EuclideanSpace ℝ (Fin 2), semiInfFun aP bP x = |x 0 + x 1| + ε * x 1 :=
    fun x ↦ by rw [semiInfFun_perturbed ha hb, semiInfFun_ex42, sub_zero, huStar_apply]
  have hfP_uε : semiInfFun aP bP uε = ε ^ 2 := by rw [hfP_eq]; simp [uε]; ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ semiInfSolSet aP bP := by
    rw [mem_semiInfSolSet_iff_semiInfFun_le_zero haP hbP, hfP_eq]; simp
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdist_uε_0 : dist uε 0 = Real.sqrt 2 * ε := by
    rw [dist_zero_right]
    have hsq : ‖uε‖ ^ 2 = (Real.sqrt 2 * ε) ^ 2 := by rw [norm_fin2_sq]; simp [uε]; nlinarith
    nlinarith [norm_nonneg uε, mul_pos hs2_pos hε0]
  have hdist_eq : Metric.infEDist uε (semiInfSolSet aP bP) = ENNReal.ofReal (Real.sqrt 2 * ε) := by
    refine le_antisymm ((Metric.infEDist_le_edist_of_mem h0_mem).trans_eq
      (by rw [edist_dist, hdist_uε_0])) (le_iInf₂ fun x hx ↦ ?_)
    rw [mem_semiInfSolSet_iff_semiInfFun_le_zero haP hbP, hfP_eq] at hx
    have hx1_np : x 1 ≤ 0 := by nlinarith [abs_nonneg (x 0 + x 1)]
    have hx0_nn : 0 ≤ x 0 := by
      have h1 : -(x 0 + x 1) ≤ -(ε * x 1) := (neg_le_abs (x 0 + x 1)).trans (by linarith)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - ε) hx1_np]
    rw [edist_dist, dist_eq_norm]; refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (Real.sqrt 2 * ε) ^ 2 ≤ ‖uε - x‖ ^ 2 := by
      rw [norm_fin2_sq]; simp only [PiLp.sub_apply, uε, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - ε) hx1_np]
    nlinarith [norm_nonneg (uε - x), mul_pos hs2_pos hε0]
  have hratio : ENNReal.ofReal (semiInfFun aP bP uε) / Metric.infEDist uε (semiInfSolSet aP bP) =
      ENNReal.ofReal (ε / Real.sqrt 2) := by
    rw [hfP_uε, hdist_eq, ← ENNReal.ofReal_div_of_pos (mul_pos hs2_pos hε0)]
    congr 1; field_simp [hε0.ne', hs2_pos.ne']
  have huε_not : uε ∉ semiInfSolSet aP bP := by
    rw [mem_semiInfSolSet_iff_semiInfFun_le_zero haP hbP, hfP_uε, not_le]; positivity
  have hhoff_le : hoffmanConst aP bP ≤ ENNReal.ofReal (ε / Real.sqrt 2) := by
    rw [hoffmanConst_eq_biInf haP hbP]; exact (iInf₂_le uε huε_not).trans_eq hratio
  exact ⟨hu_norm, hfP_uε, hdist_eq, hratio, hhoff_le, hhoff_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr ((div_lt_iff₀ hs2_pos).mpr (by nlinarith)))⟩

/-- Failure of uniform Hoffman constant bounds in Example 4.2 (`Perturbation_Version1-1.tex`
line 1228). -/
theorem ex42_not_hoffmanConst_uniform_bound :
    ¬ ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet ex42Dual ex42Rhs),
        ∀ uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual ex42Dual ε uStar) (perturbedRhs ex42Rhs ε uStar xTilde) := by
  rintro ⟨c, ε, hc_pos, hε_pos, hstab⟩
  set δ : ℝ := min 1 (min ε (c / 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hε_pos (half_pos hc_pos))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lt_c : δ < c :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hc_pos)
  set e₂Star : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ !₂[(0 : ℝ), 1]
  have he₂_norm : ‖e₂Star‖ = 1 := by rw [innerSL_apply_norm, norm_fin2_eq_one_iff]; norm_num
  set uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (δ / ε) • e₂Star
  have hu_norm : ‖uStar‖ ≤ 1 := by
    rw [norm_smul, he₂_norm, mul_one, Real.norm_of_nonneg (div_nonneg hδ_pos.le hε_pos.le)]
    exact (div_le_one hε_pos).mpr hδ_le_ε
  have h0_front : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (semiInfSolSet ex42Dual ex42Rhs) := by
    rw [(isClosed_semiInfSolSet ex42Dual ex42Rhs).frontier_eq, semiInfSolSet_ex42]
    refine ⟨by simp, fun h0_int ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    have hsq : ‖!₂[r / 2, (0 : ℝ)]‖ ^ 2 = (r / 2) ^ 2 := by rw [norm_fin2_sq]; simp
    have hsum := hr_ball (show !₂[r / 2, (0 : ℝ)] ∈ Metric.ball 0 r by
      rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg !₂[r / 2, (0 : ℝ)]])
    simp at hsum; linarith
  have hdual_eq : perturbedDual ex42Dual ε uStar = perturbedDual ex42Dual δ e₂Star := by
    ext t x; simp only [perturbedDual_apply, uStar, add_apply, smul_apply, smul_eq_mul]
    rw [show ε * (δ / ε * e₂Star x) = δ * e₂Star x by field_simp [hε_pos.ne']]
  have hrhs_eq : perturbedRhs ex42Rhs ε uStar 0 = perturbedRhs ex42Rhs δ e₂Star 0 := by
    ext t; simp [perturbedRhs_apply]
  have hge := hstab 0 h0_front uStar hu_norm; rw [hdual_eq, hrhs_eq] at hge
  have hlt := (ex42_perturbed_ratio_of_le_one hδ_pos hδ_le1).2.2.2.2.2
  have hc_lt_δ := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp (hge.trans_lt hlt); linarith

/-- Discrepancy counterexample for Example 4.2 (line 1236): for `ε = 4 > 1`, `(-4, -4/3)` lies in
`S(a_4*, b_4)` at Euclidean distance `16/3 < 4√2` from `u_4 = (-4, 4)`, refuting both
`d(u_ε, S(a_ε*, b_ε)) = √2 ε` and `f_{a_ε*, b_ε}(u_ε) / d(u_ε, S(a_ε*, b_ε)) = ε / √2` at
`ε = 4`. -/
theorem counterexample_ex42_large_eps :
    let uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ !₂[(0 : ℝ), 1]
    let aP := perturbedDual ex42Dual 4 uStar
    let bP := perturbedRhs ex42Rhs 4 uStar 0
    let u4 : EuclideanSpace ℝ (Fin 2) := !₂[(-4 : ℝ), 4]
    !₂[(-4 : ℝ), -(4 / 3)] ∈ semiInfSolSet aP bP ∧
      Metric.infDist u4 (semiInfSolSet aP bP) ≤ 16 / 3 ∧
      (16 : ℝ) / 3 < 4 * Real.sqrt 2 ∧
      Metric.infEDist u4 (semiInfSolSet aP bP) ≠ ENNReal.ofReal (Real.sqrt 2 * 4) ∧
      ENNReal.ofReal (semiInfFun aP bP u4) / Metric.infEDist u4 (semiInfSolSet aP bP) ≠
        ENNReal.ofReal (4 / Real.sqrt 2) := by
  intro uStar aP bP u4
  have ha : Continuous ex42Dual := continuous_of_discreteTopology
  have hb : Continuous ex42Rhs := continuous_of_discreteTopology
  have hpt : !₂[(-4 : ℝ), -(4 / 3)] ∈ semiInfSolSet aP bP := by
    rw [mem_semiInfSolSet_iff_semiInfFun_le_zero (continuous_perturbedDual ha 4 uStar)
      (continuous_perturbedRhs hb 4 uStar 0), semiInfFun_perturbed ha hb, semiInfFun_ex42, sub_zero]
    rw [show uStar !₂[(-4 : ℝ), -(4 / 3)] = -(4 / 3) by
      simpa [uStar] using innerSL_fin2_apply 0 1 !₂[(-4 : ℝ), -(4 / 3)]]; norm_num
  have hnorm_pt : ‖u4 - !₂[(-4 : ℝ), -(4 / 3)]‖ = 16 / 3 := by
    have hsq : ‖u4 - !₂[(-4 : ℝ), -(4 / 3)]‖ ^ 2 = (16 / 3) ^ 2 := by
      rw [norm_fin2_sq]
      simp [u4]
      norm_num
    nlinarith [norm_nonneg (u4 - !₂[(-4 : ℝ), -(4 / 3)])]
  have hdist_le : Metric.infDist u4 (semiInfSolSet aP bP) ≤ 16 / 3 := by
    refine (Metric.infDist_le_dist_of_mem hpt).trans ?_
    rw [dist_eq_norm, hnorm_pt]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlt_sqrt : (16 : ℝ) / 3 < 4 * Real.sqrt 2 := by
    nlinarith
  have hed_le : Metric.infEDist u4 (semiInfSolSet aP bP) ≤ ENNReal.ofReal (16 / 3) := by
    refine (Metric.infEDist_le_edist_of_mem hpt).trans_eq ?_
    rw [edist_dist, dist_eq_norm, hnorm_pt]
  have hed_lt : Metric.infEDist u4 (semiInfSolSet aP bP) < ENNReal.ofReal (Real.sqrt 2 * 4) := by
    refine hed_le.trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hs2_pos (by norm_num))]
    linarith
  have hf_u4 : semiInfFun aP bP u4 = 16 := by
    rw [semiInfFun_perturbed ha hb, semiInfFun_ex42, sub_zero]
    rw [show uStar u4 = 4 by simpa [uStar, u4] using innerSL_fin2_apply 0 1 u4]
    simp [u4]
    norm_num
  have hratio_gt : ENNReal.ofReal (4 / Real.sqrt 2) <
      ENNReal.ofReal (semiInfFun aP bP u4) / Metric.infEDist u4 (semiInfSolSet aP bP) := by
    rw [hf_u4]
    have hlt3 : ENNReal.ofReal (4 / Real.sqrt 2) < ENNReal.ofReal 3 := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      rw [div_lt_iff₀ hs2_pos]
      nlinarith
    refine hlt3.trans_le ?_
    have h3 : ENNReal.ofReal 3 = ENNReal.ofReal 16 / ENNReal.ofReal (16 / 3) := by
      rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [h3]
    exact ENNReal.div_le_div_left hed_le _
  exact ⟨hpt, hdist_le, hlt_sqrt, hed_lt.ne, hratio_gt.ne'⟩

end PlanarExamples

end Papers.arxiv_2410_03687
