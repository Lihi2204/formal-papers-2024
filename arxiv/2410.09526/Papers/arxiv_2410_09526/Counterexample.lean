module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v1), https://arxiv.org/abs/2410.09526v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2410_09526.Foundations

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Parametric Selection Counterexample and Weak-Cone Perturbation Counterexample (`arXiv:2410.09526`)

Two sharpness counterexamples accompanying Hristina Topalova and Nadia Zlateva,
*Generic continuity of the perturbed minima of certain parametric optimization problems*
(`arXiv:2410.09526v1`):

1. **Failure of everywhere continuous `ε`-argmin selection on `[0, 1]`**:
   `Papers.arxiv_2410_09526.vimeFun` on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1` is
   proper, bounded below, lower semicontinuous, and uniformly epi-continuous, yet for every
   `ε ∈ (0, 1 / 2)` its `ε`-argmin sets satisfy `Ω_{f_0}(ε) ⊆ [0, 1/3]`, `Ω_{f_1}(ε) ⊆ [2/3, 1]`,
   and `Ω_{f_p}(ε) ∩ (1/3, 2/3) = ∅` for all `p ∈ [0, 1]`, precluding any continuous selection on
   the whole parameter interval `[0, 1]`.
2. **Failure of the variational principle under origin-only cone control
   (`IsWeakPerturbationSpace`)**:
   On the separable complete parameter space `PUnit` and complete state space `ℤ`, the proper,
   bounded-below, lower semicontinuous, uniformly epi-continuous objective
   `Papers.arxiv_2410_09526.counterexampleObj` (`0` on nonnegative integers, `⊤` on
   negative integers) and the complete translation-invariant convex cone
   `Papers.arxiv_2410_09526.NonnegBoundedPair` of nonnegative bounded sequence pairs
   satisfy every condition of `IsWeakPerturbationSpace` (including faithful evaluation
   `NonnegBoundedPair.eval_injective` and origin-only supremum control), yet admit no dense `G_δ`
   set of perturbations attaining a strong minimum on `ℤ`.

## Main declarations

- `Papers.arxiv_2410_09526.vimeFun`,
  `Papers.arxiv_2410_09526.vimeFun_def`,
  `Papers.arxiv_2410_09526.vimeFun_eq_of_le_one_third`,
  `Papers.arxiv_2410_09526.vimeFun_eq_zero_of_mem_Icc`,
  `Papers.arxiv_2410_09526.vimeFun_eq_of_two_thirds_le`,
  `Papers.arxiv_2410_09526.isProperBddBelow_vimeFun`,
  `Papers.arxiv_2410_09526.lowerSemicontinuous_vimeFun`,
  `Papers.arxiv_2410_09526.isUniformlyEpiContinuous_vimeFun`,
  `Papers.arxiv_2410_09526.epsArgmin_vimeFun_nonempty`,
  `Papers.arxiv_2410_09526.vime_epsArgmin_zero_subset`,
  `Papers.arxiv_2410_09526.vime_epsArgmin_one_subset`,
  `Papers.arxiv_2410_09526.vime_epsArgmin_disjoint_middle`,
  `Papers.arxiv_2410_09526.vime_no_continuous_selection`
- `Papers.arxiv_2410_09526.counterexampleObj`,
  `Papers.arxiv_2410_09526.counterexampleObj_def`,
  `Papers.arxiv_2410_09526.counterexampleObj_ofNat`,
  `Papers.arxiv_2410_09526.counterexampleObj_natCast`,
  `Papers.arxiv_2410_09526.counterexampleObj_negSucc`,
  `Papers.arxiv_2410_09526.isProperBddBelow_counterexampleObj`,
  `Papers.arxiv_2410_09526.lowerSemicontinuous_counterexampleObj`,
  `Papers.arxiv_2410_09526.isUniformlyEpiContinuous_counterexampleObj`
- `Papers.arxiv_2410_09526.NonnegBoundedPair`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.eval`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.eval_def`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.eval_ofNat`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.eval_natCast`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.eval_negSucc`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.eval_injective`,
  `Papers.arxiv_2410_09526.NonnegBoundedPair.dist_eq`,
  `Papers.arxiv_2410_09526.isWeakPerturbationSpace_nonnegBoundedPair`,
  `Papers.arxiv_2410_09526.not_isPerturbationSpace_nonnegBoundedPair`,
  `Papers.arxiv_2410_09526.not_exists_dense_isGδ_strongMin_nonnegBoundedPair`

## Source correspondence

- `intro-a.tex`: `\label{ex:vime}` (lines 132–134) and
  `\label{pert_sp}` (lines 55–79).
- `var.tex`: `\label{thm:VP1}` (lines 8–15 and 64–70).

## Formalization Notes

- In `arXiv:2410.09526v1`, `intro-a.tex` formulates condition (iii) on a convex
  cone `G` only at `0` (`‖g_p‖_∞ ≤ c(p) ρ(g, 0)`), whereas `var.tex` (line 68) applies (iii) to the
  difference `g'_p - g_p`, which need not belong to `G` when `G` is a proper cone rather than a
  subgroup. `isWeakPerturbationSpace_nonnegBoundedPair` and
  `not_exists_dense_isGδ_strongMin_nonnegBoundedPair` exhibit a genuine complete
  translation-invariant function cone satisfying literal condition (iii) for which the conclusion of
  `\label{thm:VP1}` and `\label{thm:main}` fails; see `README.md#formalization-notes`.
-/

public section
noncomputable section

open Filter Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### 1. Piecewise Parametric Objective on `[0, 1]` With No Continuous `ε`-Argmin Selection -/

section VimeExample

private def vimeReal (p x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if (x : ℝ) ≤ 1 / 3 then (1 - (p : ℝ)) * (3 * (x : ℝ) - 1)
  else if (x : ℝ) ≤ 2 / 3 then 0
  else (p : ℝ) * (2 - 3 * (x : ℝ))

private lemma vimeReal_eq_min_sum (p x : Set.Icc (0 : ℝ) 1) :
    vimeReal p x =
      (1 - (p : ℝ)) * min 0 (3 * (x : ℝ) - 1) + (p : ℝ) * min 0 (2 - 3 * (x : ℝ)) := by
  dsimp [vimeReal]
  split_ifs with h₁ h₂
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]
    ring

private lemma continuous_vimeReal (p : Set.Icc (0 : ℝ) 1) : Continuous (vimeReal p) := by
  have hfun : vimeReal p = fun x : Set.Icc (0 : ℝ) 1 ↦
      (1 - (p : ℝ)) * min 0 (3 * (x : ℝ) - 1) + (p : ℝ) * min 0 (2 - 3 * (x : ℝ)) := by
    ext x
    exact vimeReal_eq_min_sum p x
  rw [hfun]
  fun_prop

private lemma abs_vimeReal_sub_le (p q x : Set.Icc (0 : ℝ) 1) :
    |vimeReal q x - vimeReal p x| ≤ dist q p := by
  have hx₀ : (0 : ℝ) ≤ (x : ℝ) := x.2.1
  have hx₁ : (x : ℝ) ≤ 1 := x.2.2
  have hdist : dist q p = |(q : ℝ) - (p : ℝ)| := rfl
  rw [hdist]
  dsimp [vimeReal]
  split_ifs with h₁ h₂
  · have hsub : (1 - (q : ℝ)) * (3 * (x : ℝ) - 1) - (1 - (p : ℝ)) * (3 * (x : ℝ) - 1) =
        -((q : ℝ) - (p : ℝ)) * (3 * (x : ℝ) - 1) := by ring
    rw [hsub, abs_mul, abs_neg]
    have habs : |3 * (x : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg ((q : ℝ) - (p : ℝ))]
  · simp [abs_nonneg]
  · have hsub : (q : ℝ) * (2 - 3 * (x : ℝ)) - (p : ℝ) * (2 - 3 * (x : ℝ)) =
        ((q : ℝ) - (p : ℝ)) * (2 - 3 * (x : ℝ)) := by ring
    rw [hsub, abs_mul]
    have habs : |2 - 3 * (x : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg ((q : ℝ) - (p : ℝ))]

/-- Piecewise parametric objective `f_p(x)` on `[0, 1] × [0, 1]` equal to `(1 - p)(3x - 1)` for
`x ∈ [0, 1/3]`, `0` for `x ∈ [1/3, 2/3]`, and `p(2 - 3x)` for `x ∈ [2/3, 1]`. -/
noncomputable def vimeFun (p x : Set.Icc (0 : ℝ) 1) : EReal :=
  ((if (x : ℝ) ≤ 1 / 3 then (1 - (p : ℝ)) * (3 * (x : ℝ) - 1)
    else if (x : ℝ) ≤ 2 / 3 then 0
    else (p : ℝ) * (2 - 3 * (x : ℝ)) : ℝ) : EReal)

/-- Unfolding characterization of `vimeFun`. -/
theorem vimeFun_def (p x : Set.Icc (0 : ℝ) 1) :
    vimeFun p x =
      ((if (x : ℝ) ≤ 1 / 3 then (1 - (p : ℝ)) * (3 * (x : ℝ) - 1)
        else if (x : ℝ) ≤ 2 / 3 then 0
        else (p : ℝ) * (2 - 3 * (x : ℝ)) : ℝ) : EReal) := by
  rfl

private lemma vimeFun_eq_coe_vimeReal (p x : Set.Icc (0 : ℝ) 1) :
    vimeFun p x = (vimeReal p x : EReal) := by
  rfl

/-- Formula for `vimeFun p x` on `[0, 1/3]`. -/
theorem vimeFun_eq_of_le_one_third (p x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ≤ 1 / 3) :
    vimeFun p x = (((1 - (p : ℝ)) * (3 * (x : ℝ) - 1) : ℝ) : EReal) := by
  rw [vimeFun_def]
  simp only [hx, ↓reduceIte]

/-- Formula for `vimeFun p x` on `[1/3, 2/3]`. -/
theorem vimeFun_eq_zero_of_mem_Icc (p x : Set.Icc (0 : ℝ) 1)
    (hx₁ : 1 / 3 ≤ (x : ℝ)) (hx₂ : (x : ℝ) ≤ 2 / 3) :
    vimeFun p x = 0 := by
  rw [vimeFun_def]
  split_ifs with hle
  · rw [le_antisymm hle hx₁]; norm_num
  · rfl

/-- Formula for `vimeFun p x` on `[2/3, 1]`. -/
theorem vimeFun_eq_of_two_thirds_le (p x : Set.Icc (0 : ℝ) 1) (hx : 2 / 3 ≤ (x : ℝ)) :
    vimeFun p x = (((p : ℝ) * (2 - 3 * (x : ℝ)) : ℝ) : EReal) := by
  rw [vimeFun_def]
  have hnot₁ : ¬ ((x : ℝ) ≤ 1 / 3) := by linarith
  simp only [hnot₁, ↓reduceIte]
  split_ifs with hle
  · rw [le_antisymm hle hx]; norm_num
  · rfl

private lemma min_le_vimeReal (p x : Set.Icc (0 : ℝ) 1) :
    min ((p : ℝ) - 1) (-(p : ℝ)) ≤ vimeReal p x := by
  have hp₀ : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp₁ : (p : ℝ) ≤ 1 := p.2.2
  have hx₀ : (0 : ℝ) ≤ (x : ℝ) := x.2.1
  have hx₁ : (x : ℝ) ≤ 1 := x.2.2
  dsimp [vimeReal]
  split_ifs with h₁ h₂
  · refine (min_le_left _ _).trans ?_
    nlinarith
  · exact min_le_iff.mpr (Or.inl (by linarith))
  · refine (min_le_right _ _).trans ?_
    nlinarith

private lemma iInf_vimeFun_eq (p : Set.Icc (0 : ℝ) 1) :
    (⨅ x, vimeFun p x) = ((min ((p : ℝ) - 1) (-(p : ℝ)) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rcases le_total ((p : ℝ) - 1) (-(p : ℝ)) with hle | hle
    · rw [min_eq_left hle]
      refine (iInf_le (vimeFun p) ⟨0, by norm_num⟩).trans ?_
      rw [vimeFun_eq_of_le_one_third p ⟨0, by norm_num⟩ (by norm_num)]
      exact EReal.coe_le_coe_iff.mpr (by ring_nf; rfl)
    · rw [min_eq_right hle]
      refine (iInf_le (vimeFun p) ⟨1, by norm_num⟩).trans ?_
      rw [vimeFun_eq_of_two_thirds_le p ⟨1, by norm_num⟩ (by norm_num)]
      exact EReal.coe_le_coe_iff.mpr (by ring_nf; rfl)
  · refine le_iInf fun x ↦ ?_
    rw [vimeFun_eq_coe_vimeReal]
    exact EReal.coe_le_coe_iff.mpr (min_le_vimeReal p x)

/-- For each `p ∈ [0, 1]`, `vimeFun p` is proper and bounded below. -/
theorem isProperBddBelow_vimeFun (p : Set.Icc (0 : ℝ) 1) :
    IsProperBddBelow (vimeFun p) := by
  refine isProperBddBelow_iff.mpr ⟨⟨⟨0, by norm_num⟩, ?_⟩, ⟨-1, fun x ↦ ?_⟩⟩
  · rw [vimeFun_eq_coe_vimeReal]
    exact EReal.coe_ne_top _
  · rw [vimeFun_eq_coe_vimeReal, EReal.coe_le_coe_iff]
    have hmin : (-1 : ℝ) ≤ min ((p : ℝ) - 1) (-(p : ℝ)) :=
      le_min (by linarith [p.2.1]) (by linarith [p.2.2])
    exact hmin.trans (min_le_vimeReal p x)

/-- For each `p ∈ [0, 1]`, `vimeFun p` is lower semicontinuous on `[0, 1]`. -/
theorem lowerSemicontinuous_vimeFun (p : Set.Icc (0 : ℝ) 1) :
    LowerSemicontinuous (vimeFun p) := by
  have hfun : vimeFun p = fun x ↦ (vimeReal p x : EReal) := funext (vimeFun_eq_coe_vimeReal p)
  rw [hfun]
  exact (continuous_coe_real_ereal.comp (continuous_vimeReal p)).lowerSemicontinuous

/-- The family `vimeFun` is uniformly epi-continuous on `[0, 1]`. -/
theorem isUniformlyEpiContinuous_vimeFun : IsUniformlyEpiContinuous vimeFun := by
  refine isUniformlyEpiContinuous_iff.mpr
    ⟨fun p x ε hε ↦ ⟨ε, hε, fun q hq ↦ ⟨x, Metric.mem_closedBall_self hε.le, ?_⟩⟩,
     fun p ε hε ↦ ⟨ε, hε, fun x q hq ↦ ?_⟩⟩
  · rw [vimeFun_eq_coe_vimeReal, vimeFun_eq_coe_vimeReal, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdist : dist q p ≤ ε := Metric.mem_closedBall.mp hq
    linarith [abs_vimeReal_sub_le p q x, le_abs_self (vimeReal q x - vimeReal p x)]
  · have hball : ballInfReg (vimeFun p) ε x ≤ vimeFun p x := ballInfReg_le_self hε.le x
    have hsub : ballInfReg (vimeFun p) ε x - (ε : EReal) ≤ vimeFun p x - (ε : EReal) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add hball le_rfl
    refine hsub.trans ?_
    rw [vimeFun_eq_coe_vimeReal, vimeFun_eq_coe_vimeReal, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hdist : dist q p ≤ ε := Metric.mem_closedBall.mp hq
    linarith [abs_vimeReal_sub_le p q x, neg_abs_le (vimeReal q x - vimeReal p x)]

/-- For every `ε > 0` and `p ∈ [0, 1]`, the `ε`-argmin set of `vimeFun p` is nonempty. -/
theorem epsArgmin_vimeFun_nonempty {ε : ℝ} (hε : 0 < ε) (p : Set.Icc (0 : ℝ) 1) :
    (epsArgmin (vimeFun p) ε).Nonempty :=
  epsArgmin_nonempty (isProperBddBelow_vimeFun p) hε

/-- For `ε ∈ (0, 1 / 2)`, `Ω_{f_0}(ε) ⊆ [0, 1 / 3]`. -/
theorem vime_epsArgmin_zero_subset {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    epsArgmin (vimeFun ⟨0, by norm_num⟩) ε ⊆ {x | (x : ℝ) ≤ 1 / 3} := by
  intro x hx
  change (x : ℝ) ≤ 1 / 3
  rw [mem_epsArgmin_iff, iInf_vimeFun_eq, vimeFun_eq_coe_vimeReal, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hx
  by_contra! hgt
  have hnot : ¬ ((x : ℝ) ≤ 1 / 3) := by linarith
  have hval : vimeReal ⟨0, by norm_num⟩ x = 0 := by
    dsimp [vimeReal]
    simp only [hnot, ↓reduceIte]
    split_ifs <;> ring
  rw [hval] at hx
  have hmin : min ((0 : ℝ) - 1) (-(0 : ℝ)) = -1 := by norm_num
  linarith [hε.2]

/-- For `ε ∈ (0, 1 / 2)`, `Ω_{f_1}(ε) ⊆ [2 / 3, 1]`. -/
theorem vime_epsArgmin_one_subset {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    epsArgmin (vimeFun ⟨1, by norm_num⟩) ε ⊆ {x | 2 / 3 ≤ (x : ℝ)} := by
  intro x hx
  change 2 / 3 ≤ (x : ℝ)
  rw [mem_epsArgmin_iff, iInf_vimeFun_eq, vimeFun_eq_coe_vimeReal, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hx
  by_contra! hlt
  have hval : vimeReal ⟨1, by norm_num⟩ x = 0 := by
    dsimp [vimeReal]
    split_ifs with h₁ h₂
    · ring
    · rfl
    · exact absurd hlt.le h₂
  rw [hval] at hx
  have hmin : min ((1 : ℝ) - 1) (-(1 : ℝ)) = -1 := by norm_num
  linarith [hε.2]

/-- For `ε ∈ (0, 1 / 2)` and every `p ∈ [0, 1]`, `Ω_{f_p}(ε) ∩ (1 / 3, 2 / 3) = ∅`. -/
theorem vime_epsArgmin_disjoint_middle {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (p : Set.Icc (0 : ℝ) 1) :
    epsArgmin (vimeFun p) ε ∩ {x | 1 / 3 < (x : ℝ) ∧ (x : ℝ) < 2 / 3} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hx₁, hx₂⟩ ↦ ?_
  rw [mem_epsArgmin_iff] at hx
  rw [iInf_vimeFun_eq, vimeFun_eq_zero_of_mem_Icc p x hx₁.le hx₂.le, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_le_coe_iff] at hx
  have hmin : min ((p : ℝ) - 1) (-(p : ℝ)) ≤ -(1 / 2) := by
    rcases le_or_gt (p : ℝ) (1 / 2) with hp | hp
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  linarith [hε.2]

/-- For `ε ∈ (0, 1 / 2)`, the multivalued map `p ↦ Ω_{f_p}(ε)` on `[0, 1]` admits no continuous
selection. -/
theorem vime_no_continuous_selection {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ¬ ∃ φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      Continuous φ ∧ ∀ p, φ p ∈ epsArgmin (vimeFun p) ε := by
  rintro ⟨φ, hφ_cont, hφ_mem⟩
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have h0 : (φ p₀ : ℝ) ≤ 1 / 3 := vime_epsArgmin_zero_subset hε (hφ_mem p₀)
  have h1 : 2 / 3 ≤ (φ p₁ : ℝ) := vime_epsArgmin_one_subset hε (hφ_mem p₁)
  let ψ : ℝ → ℝ := fun t ↦ (φ (Set.projIcc (0 : ℝ) 1 zero_le_one t) : ℝ)
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (hφ_cont.comp continuous_projIcc)
  have hψ0 : ψ 0 = (φ p₀ : ℝ) := by
    change (φ (Set.projIcc (0 : ℝ) 1 zero_le_one 0) : ℝ) = (φ p₀ : ℝ)
    rw [Set.projIcc_left]
  have hψ1 : ψ 1 = (φ p₁ : ℝ) := by
    change (φ (Set.projIcc (0 : ℝ) 1 zero_le_one 1) : ℝ) = (φ p₁ : ℝ)
    rw [Set.projIcc_right]
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Icc (ψ 0) (ψ 1) := by
    rw [hψ0, hψ1]
    exact ⟨by linarith, by linarith⟩
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) hψ_cont.continuousOn hmem_half
  obtain ⟨t, ht_mem, ht_eq⟩ := hivt
  let pt : Set.Icc (0 : ℝ) 1 := ⟨t, ht_mem⟩
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = pt := Set.projIcc_of_mem zero_le_one ht_mem
  have hφ_pt : (φ pt : ℝ) = 1 / 2 := by
    dsimp [ψ] at ht_eq
    rwa [hproj] at ht_eq
  have hmid : φ pt ∈ epsArgmin (vimeFun pt) ε ∩ {x | 1 / 3 < (x : ℝ) ∧ (x : ℝ) < 2 / 3} :=
    ⟨hφ_mem pt, by rw [hφ_pt]; norm_num, by rw [hφ_pt]; norm_num⟩
  rw [vime_epsArgmin_disjoint_middle hε pt] at hmid
  exact hmid

end VimeExample

/-! ### 2. Weak-Cone Perturbation Space Counterexample on `PUnit × ℤ` -/

section WeakPerturbationCounterexample

/-- Extended-real objective on `PUnit × ℤ` equal to `0` on nonnegative integers and `⊤` on
strictly negative integers. -/
def counterexampleObj : PUnit → ℤ → EReal :=
  fun _ z ↦ match z with
    | Int.ofNat _ => 0
    | Int.negSucc _ => ⊤

/-- Unfolding characterization of `counterexampleObj`. -/
theorem counterexampleObj_def (p : PUnit) (z : ℤ) :
    counterexampleObj p z =
      match z with
      | Int.ofNat _ => 0
      | Int.negSucc _ => ⊤ := by
  rfl

/-- Evaluation of `counterexampleObj` on `Int.ofNat n`. -/
theorem counterexampleObj_ofNat (p : PUnit) (n : ℕ) :
    counterexampleObj p (Int.ofNat n) = 0 := by
  rfl

@[simp, grind =]
theorem counterexampleObj_natCast (p : PUnit) (n : ℕ) :
    counterexampleObj p (n : ℤ) = 0 := by
  rfl

@[simp, grind =]
theorem counterexampleObj_negSucc (p : PUnit) (n : ℕ) :
    counterexampleObj p (Int.negSucc n) = ⊤ := by
  rfl

/-- `counterexampleObj p` is proper and bounded below for every `p : PUnit`. -/
theorem isProperBddBelow_counterexampleObj (p : PUnit) :
    IsProperBddBelow (counterexampleObj p) := by
  refine isProperBddBelow_iff.mpr ⟨⟨Int.ofNat 0, by rw [counterexampleObj_ofNat]; simp⟩,
    ⟨0, fun z ↦ ?_⟩⟩
  cases z <;> simp

/-- `counterexampleObj p` is lower semicontinuous on `ℤ` for every `p : PUnit`. -/
theorem lowerSemicontinuous_counterexampleObj (p : PUnit) :
    LowerSemicontinuous (counterexampleObj p) :=
  continuous_of_discreteTopology.lowerSemicontinuous

/-- `counterexampleObj` is uniformly epi-continuous on `PUnit`. -/
theorem isUniformlyEpiContinuous_counterexampleObj :
    IsUniformlyEpiContinuous counterexampleObj :=
  isUniformlyEpiContinuous_const (counterexampleObj ())

/-- Convex cone of pairs of nonnegative bounded real sequences `(fst, snd)` on `ℕ`, representing
bounded functions `PUnit → ℤ → ℝ` via `Int.ofNat n ↦ fst n` and `Int.negSucc n ↦ snd n`. -/
@[ext]
structure NonnegBoundedPair where
  /-- Nonnegative bounded sequence evaluated on nonnegative integers `Int.ofNat n`. -/
  fst : ℕ →ᵇ ℝ
  /-- Nonnegative bounded sequence evaluated on negative integers `Int.negSucc n`. -/
  snd : ℕ →ᵇ ℝ
  /-- Pointwise nonnegativity of `fst`. -/
  fst_nonneg : ∀ n : ℕ, 0 ≤ fst n
  /-- Pointwise nonnegativity of `snd`. -/
  snd_nonneg : ∀ n : ℕ, 0 ≤ snd n

namespace NonnegBoundedPair

/-- Zero element of `NonnegBoundedPair`. -/
instance instZero : Zero NonnegBoundedPair where
  zero := ⟨0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Pointwise addition on `NonnegBoundedPair`. -/
instance instAdd : Add NonnegBoundedPair where
  add g₁ g₂ :=
    ⟨g₁.fst + g₂.fst, g₁.snd + g₂.snd,
      fun n ↦ add_nonneg (g₁.fst_nonneg n) (g₂.fst_nonneg n),
      fun n ↦ add_nonneg (g₁.snd_nonneg n) (g₂.snd_nonneg n)⟩

/-- Nonnegative scalar multiplication on `NonnegBoundedPair`. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 NonnegBoundedPair where
  smul c g :=
    ⟨(c : ℝ) • g.fst, (c : ℝ) • g.snd,
      fun n ↦ mul_nonneg c.2 (g.fst_nonneg n),
      fun n ↦ mul_nonneg c.2 (g.snd_nonneg n)⟩

@[simp] theorem fst_zero : (0 : NonnegBoundedPair).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : NonnegBoundedPair).snd = 0 := rfl
@[simp] theorem fst_add (g₁ g₂ : NonnegBoundedPair) : (g₁ + g₂).fst = g₁.fst + g₂.fst := rfl
@[simp] theorem snd_add (g₁ g₂ : NonnegBoundedPair) : (g₁ + g₂).snd = g₁.snd + g₂.snd := rfl
@[simp] theorem fst_smul (c : ℝ≥0) (g : NonnegBoundedPair) : (c • g).fst = (c : ℝ) • g.fst := rfl
@[simp] theorem snd_smul (c : ℝ≥0) (g : NonnegBoundedPair) : (c • g).snd = (c : ℝ) • g.snd := rfl

/-- Additive commutative monoid structure on `NonnegBoundedPair`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid NonnegBoundedPair where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n g := ⟨n • g.fst, n • g.snd,
    fun k ↦ nsmul_nonneg (g.fst_nonneg k) n, fun k ↦ nsmul_nonneg (g.snd_nonneg k) n⟩
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Convex cone (`Module ℝ≥0`) structure on `NonnegBoundedPair`. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 NonnegBoundedPair where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Evaluate a `NonnegBoundedPair` as a real perturbation on `PUnit × ℤ`. -/
def eval (g : NonnegBoundedPair) (_ : PUnit) : ℤ → ℝ
  | Int.ofNat n => g.fst n
  | Int.negSucc n => g.snd n

/-- Unfolding characterization of `NonnegBoundedPair.eval`. -/
theorem eval_def (g : NonnegBoundedPair) (p : PUnit) (z : ℤ) :
    eval g p z = match z with | Int.ofNat n => g.fst n | Int.negSucc n => g.snd n := by
  rfl

/-- Evaluation of `NonnegBoundedPair.eval` on `Int.ofNat n`. -/
theorem eval_ofNat (g : NonnegBoundedPair) (p : PUnit) (n : ℕ) :
    eval g p (Int.ofNat n) = g.fst n := by rfl

@[simp, grind =]
theorem eval_natCast (g : NonnegBoundedPair) (p : PUnit) (n : ℕ) :
    eval g p (n : ℤ) = g.fst n := by rfl

@[simp, grind =]
theorem eval_negSucc (g : NonnegBoundedPair) (p : PUnit) (n : ℕ) :
    eval g p (Int.negSucc n) = g.snd n := by rfl

/-- `NonnegBoundedPair.eval` is injective, embedding `NonnegBoundedPair` faithfully into
functions `PUnit → ℤ → ℝ`. -/
theorem eval_injective : Function.Injective eval := by
  intro g₁ g₂ h
  ext n
  · exact congr_fun (congr_fun h PUnit.unit) (Int.ofNat n)
  · exact congr_fun (congr_fun h PUnit.unit) (Int.negSucc n)

private lemma summable_geom_weighted (u v : ℕ →ᵇ ℝ) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (|u n| + |v n|)) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (‖u‖ + ‖v‖)) := by
    have hs : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
      simpa only [one_div] using summable_geometric_two
    exact hs.mul_right (‖u‖ + ‖v‖)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact add_le_add (BoundedContinuousFunction.norm_coe_le_norm u n)
    (BoundedContinuousFunction.norm_coe_le_norm v n)

private lemma summable_distTerm (g₁ g₂ : NonnegBoundedPair) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|)) :=
  summable_geom_weighted (g₁.fst - g₂.fst) (g₁.snd - g₂.snd)

/-- Translation-invariant distance on `NonnegBoundedPair` combining supremum distance on
`fst + snd` with a weighted `ℓ¹` Fréchet tail on `fst` and `snd`. -/
noncomputable instance instDist : Dist NonnegBoundedPair where
  dist g₁ g₂ :=
    ‖(g₁.fst + g₁.snd) - (g₂.fst + g₂.snd)‖ +
      ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|)

/-- Explicit formula for `dist` on `NonnegBoundedPair`. -/
theorem dist_eq (g₁ g₂ : NonnegBoundedPair) :
    dist g₁ g₂ =
      ‖(g₁.fst + g₁.snd) - (g₂.fst + g₂.snd)‖ +
        ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|) :=
  rfl

private lemma term_le_dist (g₁ g₂ : NonnegBoundedPair) (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|) ≤ dist g₁ g₂ := by
  rw [dist_eq]
  have hle :
      (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|) ≤
        ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * (|g₁.fst k - g₂.fst k| + |g₁.snd k - g₂.snd k|) :=
    (summable_distTerm g₁ g₂).le_tsum n fun k _ ↦ by positivity
  linarith [norm_nonneg ((g₁.fst + g₁.snd) - (g₂.fst + g₂.snd))]

private lemma sum_norm_le_dist (g₁ g₂ : NonnegBoundedPair) :
    ‖(g₁.fst + g₁.snd) - (g₂.fst + g₂.snd)‖ ≤ dist g₁ g₂ := by
  rw [dist_eq]
  have htsum : (0 : ℝ) ≤
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * (|g₁.fst k - g₂.fst k| + |g₁.snd k - g₂.snd k|) :=
    tsum_nonneg fun k ↦ by positivity
  linarith

/-- Metric space structure on `NonnegBoundedPair`. -/
noncomputable instance instMetricSpace : MetricSpace NonnegBoundedPair where
  dist_self g := by simp [dist_eq]
  dist_comm g₁ g₂ := by
    rw [dist_eq, dist_eq, norm_sub_rev]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [abs_sub_comm (g₁.fst n), abs_sub_comm (g₁.snd n)]
  dist_triangle g₁ g₂ g₃ := by
    rw [dist_eq, dist_eq, dist_eq]
    have hnorm :
        ‖(g₁.fst + g₁.snd) - (g₃.fst + g₃.snd)‖ ≤
          ‖(g₁.fst + g₁.snd) - (g₂.fst + g₂.snd)‖ +
            ‖(g₂.fst + g₂.snd) - (g₃.fst + g₃.snd)‖ := by
      have hdecomp : (g₁.fst + g₁.snd) - (g₃.fst + g₃.snd) =
          ((g₁.fst + g₁.snd) - (g₂.fst + g₂.snd)) +
            ((g₂.fst + g₂.snd) - (g₃.fst + g₃.snd)) := by abel
      exact hdecomp ▸ norm_add_le _ _
    have htsum :
        (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₃.fst n| + |g₁.snd n - g₃.snd n|)) ≤
          (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|)) +
            (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|g₂.fst n - g₃.fst n| + |g₂.snd n - g₃.snd n|)) := by
      rw [← (summable_distTerm g₁ g₂).tsum_add (summable_distTerm g₂ g₃)]
      refine (summable_distTerm g₁ g₃).tsum_le_tsum (fun n ↦ ?_)
        ((summable_distTerm g₁ g₂).add (summable_distTerm g₂ g₃))
      have ha := abs_sub_le (g₁.fst n) (g₂.fst n) (g₃.fst n)
      have hb := abs_sub_le (g₁.snd n) (g₂.snd n) (g₃.snd n)
      have hsum : |g₁.fst n - g₃.fst n| + |g₁.snd n - g₃.snd n| ≤
          (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|) +
            (|g₂.fst n - g₃.fst n| + |g₂.snd n - g₃.snd n|) := by linarith
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    linarith
  eq_of_dist_eq_zero {g₁ g₂} h0 := by
    have hzero : ∀ n : ℕ, |g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n| ≤ 0 := fun n ↦
      nonpos_of_mul_nonpos_right ((term_le_dist g₁ g₂ n).trans_eq h0) (by positivity)
    ext n
    · exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [hzero n, abs_nonneg (g₁.snd n - g₂.snd n)]) (abs_nonneg _)))
    · exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [hzero n, abs_nonneg (g₁.fst n - g₂.fst n)]) (abs_nonneg _)))

private lemma abs_sub_sum_le_pow_mul_dist (g₁ g₂ : NonnegBoundedPair) (n : ℕ) :
    |g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n| ≤ (2 : ℝ) ^ n * dist g₁ g₂ := by
  have hmul : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n *
      (|g₁.fst n - g₂.fst n| + |g₁.snd n - g₂.snd n|)) ≤ (2 : ℝ) ^ n * dist g₁ g₂ :=
    mul_le_mul_of_nonneg_left (term_le_dist g₁ g₂ n) (by positivity)
  have hinv : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
  rwa [← mul_assoc, hinv, one_mul] at hmul

private lemma lipschitzWith_fst (n : ℕ) :
    LipschitzWith ((2 : ℝ≥0) ^ n) (fun g : NonnegBoundedPair ↦ g.fst n) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [NNReal.coe_pow, NNReal.coe_two, Real.dist_eq]
  linarith [abs_sub_sum_le_pow_mul_dist g₁ g₂ n, abs_nonneg (g₁.snd n - g₂.snd n)]

private lemma lipschitzWith_snd (n : ℕ) :
    LipschitzWith ((2 : ℝ≥0) ^ n) (fun g : NonnegBoundedPair ↦ g.snd n) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [NNReal.coe_pow, NNReal.coe_two, Real.dist_eq]
  linarith [abs_sub_sum_le_pow_mul_dist g₁ g₂ n, abs_nonneg (g₁.fst n - g₂.fst n)]

/-- Completeness of `NonnegBoundedPair`: Cauchy convergence of `fst + snd` in `ℕ →ᵇ ℝ` together
with coordinatewise convergence and cone nonnegativity ensures boundedness of the coordinatewise
limits and convergence in `dist`. -/
instance instCompleteSpace : CompleteSpace NonnegBoundedPair := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let s : ℕ → ℕ →ᵇ ℝ := fun k ↦ (u k).fst + (u k).snd
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact (sum_norm_le_dist (u j) (u k)).trans_lt (hN j hj k hk)
  obtain ⟨sLim, hsLim⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  choose aLim haLim using fun n ↦
    cauchySeq_tendsto_of_complete ((lipschitzWith_fst n).uniformContinuous.comp_cauchySeq hu)
  choose bLim hbLim using fun n ↦
    cauchySeq_tendsto_of_complete ((lipschitzWith_snd n).uniformContinuous.comp_cauchySeq hu)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ aLim n := fun n ↦
    ge_of_tendsto' (haLim n) fun k ↦ (u k).fst_nonneg n
  have hb_nonneg : ∀ n : ℕ, 0 ≤ bLim n := fun n ↦
    ge_of_tendsto' (hbLim n) fun k ↦ (u k).snd_nonneg n
  have hab_eq : ∀ n : ℕ, aLim n + bLim n = sLim n := by
    intro n
    have hs_pt : Tendsto (fun k ↦ s k n) atTop (𝓝 (sLim n)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsLim ε hε
      exact ⟨N, fun k hk ↦ (BoundedContinuousFunction.dist_coe_le_dist n).trans_lt (hN k hk)⟩
    exact tendsto_nhds_unique ((haLim n).add (hbLim n)) hs_pt
  have ha_bdd : ∀ n : ℕ, ‖aLim n‖ ≤ ‖sLim‖ := fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (ha_nonneg n)]
    exact (le_add_of_nonneg_right (hb_nonneg n)).trans_eq (hab_eq n)
      |>.trans ((le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm sLim n))
  have hb_bdd : ∀ n : ℕ, ‖bLim n‖ ≤ ‖sLim‖ := fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb_nonneg n)]
    exact (le_add_of_nonneg_left (ha_nonneg n)).trans_eq (hab_eq n)
      |>.trans ((le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm sLim n))
  let gLim : NonnegBoundedPair :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete aLim ‖sLim‖ ha_bdd,
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete bLim ‖sLim‖ hb_bdd,
      ha_nonneg, hb_nonneg⟩
  have hgLim_sum : gLim.fst + gLim.snd = sLim := by ext n; exact hab_eq n
  refine ⟨gLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε3 : (0 : ℝ) < ε / 3 := by positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hsLim (ε / 3) hε3
  obtain ⟨K₂, hK₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) hε3
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
  have hk₂ : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
  have hpart1 : ‖((u k).fst + (u k).snd) - (gLim.fst + gLim.snd)‖ < ε / 3 := by
    rw [hgLim_sum, ← dist_eq_norm]
    exact hK₁ k hk₁
  have hterm_tendsto : ∀ n : ℕ,
      Tendsto (fun j ↦ (2 : ℝ)⁻¹ ^ n *
        (|(u k).fst n - (u j).fst n| + |(u k).snd n - (u j).snd n|))
        atTop
        (𝓝 ((2 : ℝ)⁻¹ ^ n *
          (|(u k).fst n - gLim.fst n| + |(u k).snd n - gLim.snd n|))) := fun n ↦
    (((tendsto_const_nhds.sub (haLim n)).abs.add
      (tendsto_const_nhds.sub (hbLim n)).abs).const_mul ((2 : ℝ)⁻¹ ^ n))
  have hpart2 :
      (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n *
        (|(u k).fst n - gLim.fst n| + |(u k).snd n - gLim.snd n|)) ≤ ε / 3 := by
    refine Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) fun M ↦ ?_
    have hfin_tendsto :
        Tendsto (fun j ↦ ∑ n ∈ Finset.range M,
          (2 : ℝ)⁻¹ ^ n * (|(u k).fst n - (u j).fst n| + |(u k).snd n - (u j).snd n|))
          atTop
          (𝓝 (∑ n ∈ Finset.range M,
            (2 : ℝ)⁻¹ ^ n * (|(u k).fst n - gLim.fst n| + |(u k).snd n - gLim.snd n|))) := by
      induction M with
      | zero => simp
      | succ M ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hterm_tendsto M)
    refine le_of_tendsto hfin_tendsto (eventually_atTop.mpr ⟨K₂, fun j hj ↦ ?_⟩)
    have hsum_le_tsum :
        (∑ n ∈ Finset.range M,
          (2 : ℝ)⁻¹ ^ n * (|(u k).fst n - (u j).fst n| + |(u k).snd n - (u j).snd n|)) ≤
          ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|(u k).fst n - (u j).fst n| + |(u k).snd n - (u j).snd n|) :=
      (summable_distTerm (u k) (u j)).sum_le_tsum (Finset.range M) fun n _ ↦ by positivity
    have htsum_le_dist :
        (∑' n : ℕ,
          (2 : ℝ)⁻¹ ^ n * (|(u k).fst n - (u j).fst n| + |(u k).snd n - (u j).snd n|)) ≤
          dist (u k) (u j) := by
      rw [dist_eq]
      linarith [norm_nonneg (((u k).fst + (u k).snd) - ((u j).fst + (u j).snd))]
    exact (hsum_le_tsum.trans htsum_le_dist).trans (hK₂ k hk₂ j hj).le
  rw [dist_eq]
  linarith

end NonnegBoundedPair

private lemma perturbs_nonnegBoundedPair (p : PUnit) {ε : ℝ} (hε : 0 < ε)
    (g : NonnegBoundedPair) :
    ∃ δ > 0, ∃ g' : NonnegBoundedPair,
      dist g g' < ε ∧
        Metric.ediam
          (epsArgmin (fun x ↦ counterexampleObj p x + (g'.eval p x : EReal)) δ) <
            ENNReal.ofReal ε := by
  let η : ℝ := ε / 16
  have hη : 0 < η := by dsimp [η]; positivity
  have hbdd : BddBelow (Set.range g.fst) := ⟨0, by rintro _ ⟨n, rfl⟩; exact g.fst_nonneg n⟩
  obtain ⟨n₀, hn₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n : ℕ, g.fst n) hη)
  let uFun : ℕ → ℝ := fun n ↦ if n = n₀ then 0 else 2 * η
  have hu_nonneg : ∀ n : ℕ, 0 ≤ uFun n := fun n ↦ by dsimp [uFun]; split_ifs <;> positivity
  have hu_bdd : ∀ n : ℕ, ‖uFun n‖ ≤ 2 * η := fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg n)]; dsimp [uFun]; split_ifs <;> linarith
  let uBCF : ℕ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete uFun (2 * η) hu_bdd
  let g' : NonnegBoundedPair :=
    ⟨g.fst + uBCF, g.snd, fun n ↦ add_nonneg (g.fst_nonneg n) (hu_nonneg n), g.snd_nonneg⟩
  refine ⟨η, hη, g', ?_, ?_⟩
  · rw [NonnegBoundedPair.dist_eq]
    have hnorm : ‖(g.fst + g.snd) - (g'.fst + g'.snd)‖ ≤ 2 * η := by
      have hdiff : (g.fst + g.snd) - (g'.fst + g'.snd) = -uBCF := by ext n; simp [g']
      rw [hdiff, norm_neg]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hu_bdd
    have htsum :
        (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (|g.fst n - g'.fst n| + |g.snd n - g'.snd n|)) ≤ 4 * η := by
      have hgeom : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (2 * η)) = 4 * η := by
        rw [tsum_mul_right]
        have ht : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by
          simpa only [one_div] using tsum_geometric_two
        rw [ht]; ring
      rw [← hgeom]
      refine (NonnegBoundedPair.summable_distTerm g g').tsum_le_tsum (fun n ↦ ?_) ?_
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : g.fst n - g'.fst n = -uFun n := by simp [g', uBCF]
        have h2 : g.snd n - g'.snd n = 0 := by simp [g']
        rw [h1, h2, abs_neg, abs_zero, add_zero, ← Real.norm_eq_abs]
        exact hu_bdd n
      · have hs : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
          simpa only [one_div] using summable_geometric_two
        exact hs.mul_right (2 * η)
    dsimp [η] at hnorm htsum
    linarith
  · let hObj : ℤ → EReal := fun z ↦ counterexampleObj p z + (g'.eval p z : EReal)
    have hsub : epsArgmin hObj η ⊆ {Int.ofNat n₀} := by
      intro z hz
      rw [mem_epsArgmin_iff] at hz
      have hinf_le : (⨅ y : ℤ, hObj y) ≤ (g.fst n₀ : EReal) := by
        refine (iInf_le hObj (Int.ofNat n₀)).trans ?_
        simp [hObj, g', uBCF, uFun]
      cases z with
      | negSucc m =>
        have htop : hObj (Int.negSucc m) = ⊤ := by simp [hObj]
        rw [htop] at hz
        have hne_top : (⨅ y : ℤ, hObj y) + (η : EReal) ≠ ⊤ :=
          EReal.add_ne_top (ne_top_of_le_ne_top (EReal.coe_ne_top _) hinf_le) (EReal.coe_ne_top _)
        exact absurd (top_unique hz) hne_top
      | ofNat m =>
        rw [mem_singleton_iff]
        by_contra hm_ne
        have hne : m ≠ n₀ := fun h ↦ hm_ne (congrArg Int.ofNat h)
        have hval : hObj (Int.ofNat m) = ((g.fst m + 2 * η : ℝ) : EReal) := by
          simp [hObj, g', uBCF, uFun, hne]
        have hrhs : (⨅ y : ℤ, hObj y) + (η : EReal) ≤ ((g.fst n₀ + η : ℝ) : EReal) := by
          rw [EReal.coe_add]; exact add_le_add hinf_le le_rfl
        have hle_real : g.fst m + 2 * η ≤ g.fst n₀ + η :=
          EReal.coe_le_coe_iff.mp ((hval ▸ hz).trans hrhs)
        linarith [ciInf_le hbdd m]
    have hdiam0 : Metric.ediam (epsArgmin hObj η) = 0 :=
      (Metric.ediam_mono hsub).trans_eq Metric.ediam_singleton |> nonpos_iff_eq_zero.mp
    rw [hdiam0]
    exact ENNReal.ofReal_pos.mpr hε

/-- `NonnegBoundedPair` is a weak perturbation space (`IsWeakPerturbationSpace`) on `PUnit × ℤ`
for `counterexampleObj`, satisfying translation invariance, `BUC(ℤ)` evaluation, parametric
continuity, the origin-only bound `|eval g p x| ≤ dist g 0`, and small-ediameter perturbations. -/
theorem isWeakPerturbationSpace_nonnegBoundedPair :
    IsWeakPerturbationSpace counterexampleObj NonnegBoundedPair.eval where
  dist_add_right g₁ g₂ h := by
    rw [NonnegBoundedPair.dist_eq, NonnegBoundedPair.dist_eq]
    have hsum : ((g₁ + h).fst + (g₁ + h).snd) - ((g₂ + h).fst + (g₂ + h).snd) =
        (g₁.fst + g₁.snd) - (g₂.fst + g₂.snd) := by
      ext n
      simp only [NonnegBoundedPair.fst_add, NonnegBoundedPair.snd_add, add_apply, sub_apply]
      ring
    rw [hsum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1
    have ha : (g₁ + h).fst n - (g₂ + h).fst n = g₁.fst n - g₂.fst n := by
      simp only [NonnegBoundedPair.fst_add, add_apply]; ring
    have hb : (g₁ + h).snd n - (g₂ + h).snd n = g₁.snd n - g₂.snd n := by
      simp only [NonnegBoundedPair.snd_add, add_apply]; ring
    rw [ha, hb]
  eval_zero _ z := by cases z <;> rfl
  eval_add _ _ _ z := by cases z <;> rfl
  eval_smul _ _ _ z := by cases z <;> rfl
  uniformContinuous g p := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨1, one_pos, fun x y hxy ↦ ?_⟩
    have hxy_eq : x = y := by by_contra hne; linarith [Int.pairwise_one_le_dist hne]
    subst hxy_eq; simpa using hε
  bounded g p := ⟨max ‖g.fst‖ ‖g.snd‖, fun z ↦ by
    cases z with
    | ofNat n =>
      exact (BoundedContinuousFunction.norm_coe_le_norm g.fst n).trans (le_max_left _ _)
    | negSucc n =>
      exact (BoundedContinuousFunction.norm_coe_le_norm g.snd n).trans (le_max_right _ _)⟩
  continuous_buc g p ε hε := ⟨1, one_pos, fun q _ _ ↦ by
    rw [Subsingleton.elim q p]; simpa using hε⟩
  bound_eval_zero _ := by
    refine ⟨1, one_pos, fun g z ↦ ?_⟩
    rw [one_mul]
    have hsum_le : ‖g.fst + g.snd‖ ≤ dist g 0 := by
      simpa using NonnegBoundedPair.sum_norm_le_dist g 0
    cases z with
    | ofNat n =>
      rw [NonnegBoundedPair.eval_ofNat, abs_of_nonneg (g.fst_nonneg n)]
      exact (le_add_of_nonneg_right (g.snd_nonneg n)).trans
        ((le_abs_self _).trans
          ((BoundedContinuousFunction.norm_coe_le_norm (g.fst + g.snd) n).trans hsum_le))
    | negSucc n =>
      rw [NonnegBoundedPair.eval_negSucc, abs_of_nonneg (g.snd_nonneg n)]
      exact (le_add_of_nonneg_left (g.fst_nonneg n)).trans
        ((le_abs_self _).trans
          ((BoundedContinuousFunction.norm_coe_le_norm (g.fst + g.snd) n).trans hsum_le))
  perturbs p ε hε g := perturbs_nonnegBoundedPair p hε g

private def shiftAtIndex (g : NonnegBoundedPair) (N : ℕ) : NonnegBoundedPair where
  fst :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ if n = N then 0 else g.fst n) ‖g.fst‖ fun n ↦ by
        split_ifs with h
        · simp [norm_nonneg]
        · exact BoundedContinuousFunction.norm_coe_le_norm g.fst n
  snd :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ if n = N then g.fst N + g.snd N else g.snd n) (‖g.fst‖ + ‖g.snd‖) fun n ↦ by
        split_ifs with h
        · calc
            ‖g.fst N + g.snd N‖ ≤ ‖g.fst N‖ + ‖g.snd N‖ := norm_add_le _ _
            _ ≤ ‖g.fst‖ + ‖g.snd‖ :=
              add_le_add (BoundedContinuousFunction.norm_coe_le_norm g.fst N)
                (BoundedContinuousFunction.norm_coe_le_norm g.snd N)
        · exact (BoundedContinuousFunction.norm_coe_le_norm g.snd n).trans
            (le_add_of_nonneg_left (norm_nonneg _))
  fst_nonneg n := by
    change 0 ≤ (if n = N then (0 : ℝ) else g.fst n)
    split_ifs <;> [exact le_rfl; exact g.fst_nonneg n]
  snd_nonneg n := by
    change 0 ≤ (if n = N then g.fst N + g.snd N else g.snd n)
    split_ifs <;> [exact add_nonneg (g.fst_nonneg N) (g.snd_nonneg N); exact g.snd_nonneg n]

private lemma dist_shiftAtIndex (g : NonnegBoundedPair) (N : ℕ) :
    dist g (shiftAtIndex g N) = (2 : ℝ)⁻¹ ^ N * (2 * g.fst N) := by
  rw [NonnegBoundedPair.dist_eq]
  have hsum_zero : (g.fst + g.snd) - ((shiftAtIndex g N).fst + (shiftAtIndex g N).snd) = 0 := by
    ext n
    change (g.fst n + g.snd n) -
        ((if n = N then 0 else g.fst n) + (if n = N then g.fst N + g.snd N else g.snd n)) = 0
    split_ifs with h <;> [subst h; skip] <;> ring
  rw [hsum_zero, norm_zero, zero_add, tsum_eq_single N]
  · have ha : |g.fst N - (shiftAtIndex g N).fst N| = g.fst N := by
      change |g.fst N - (if N = N then 0 else g.fst N)| = g.fst N
      simp [abs_of_nonneg (g.fst_nonneg N)]
    have hb : |g.snd N - (shiftAtIndex g N).snd N| = g.fst N := by
      change |g.snd N - (if N = N then g.fst N + g.snd N else g.snd N)| = g.fst N
      simp only [↓reduceIte]
      have hsub : g.snd N - (g.fst N + g.snd N) = -g.fst N := by ring
      rw [hsub, abs_neg, abs_of_nonneg (g.fst_nonneg N)]
    rw [ha, hb]; ring
  · intro n hn
    have ha : g.fst n - (shiftAtIndex g N).fst n = 0 := by
      change g.fst n - (if n = N then 0 else g.fst n) = 0; simp [hn]
    have hb : g.snd n - (shiftAtIndex g N).snd n = 0 := by
      change g.snd n - (if n = N then g.fst N + g.snd N else g.snd n) = 0; simp [hn]
    simp [ha, hb]

/-- `NonnegBoundedPair` does not satisfy the two-point Lipschitz condition of
`IsPerturbationSpace`. -/
theorem not_isPerturbationSpace_nonnegBoundedPair :
    ¬ IsPerturbationSpace counterexampleObj NonnegBoundedPair.eval := by
  intro hG
  obtain ⟨c, hc, hlip⟩ := hG.lipschitz_eval PUnit.unit
  let onePair : NonnegBoundedPair :=
    ⟨BoundedContinuousFunction.const ℕ (1 : ℝ), 0, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  have hlim : Tendsto (fun N : ℕ ↦ c * ((2 : ℝ)⁻¹ ^ N * 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using (hpow.mul_const (2 : ℝ)).const_mul c
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos))
  have hbound := hlip onePair (shiftAtIndex onePair N) (Int.ofNat N)
  have heval1 : onePair.eval PUnit.unit (Int.ofNat N) = 1 := rfl
  have heval2 : (shiftAtIndex onePair N).eval PUnit.unit (Int.ofNat N) = 0 := by
    change (if N = N then (0 : ℝ) else 1) = 0
    simp
  have hdist : dist onePair (shiftAtIndex onePair N) = (2 : ℝ)⁻¹ ^ N * 2 := by
    simpa [onePair] using dist_shiftAtIndex onePair N
  rw [heval1, heval2, hdist] at hbound
  have hlt : c * ((2 : ℝ)⁻¹ ^ N * 2) < 1 := hN N le_rfl
  linarith [abs_of_pos (one_pos : (0 : ℝ) < 1)]

private def strongMinGapSet (k m : ℕ) : Set NonnegBoundedPair :=
  {g | ∀ n : ℕ, n ≠ k → g.fst k + 1 / ((m : ℝ) + 1) ≤ g.fst n}

private lemma isClosed_strongMinGapSet (k m : ℕ) : IsClosed (strongMinGapSet k m) := by
  have heq :
      strongMinGapSet k m =
        ⋂ (n : ℕ) (_ : n ≠ k),
          {g : NonnegBoundedPair | g.fst k + 1 / ((m : ℝ) + 1) ≤ g.fst n} := by
    ext g
    simp [strongMinGapSet]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_le ((NonnegBoundedPair.lipschitzWith_fst k).continuous.add continuous_const)
      (NonnegBoundedPair.lipschitzWith_fst n).continuous

private lemma dense_compl_strongMinGapSet (k m : ℕ) : Dense (strongMinGapSet k m)ᶜ := by
  rw [Metric.dense_iff]
  intro g r hr
  have hlim : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N * (2 * ‖g.fst‖)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using hpow.mul_const (2 * ‖g.fst‖)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hr))
  let N : ℕ := max N₀ (k + 1)
  refine ⟨shiftAtIndex g N, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_shiftAtIndex]
    have hle :
        (2 : ℝ)⁻¹ ^ N * (2 * g.fst N) ≤ (2 : ℝ)⁻¹ ^ N * (2 * ‖g.fst‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnorm : g.fst N ≤ ‖g.fst‖ :=
        (le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm g.fst N)
      linarith
    exact hle.trans_lt (hN₀ N (le_max_left N₀ (k + 1)))
  · rw [mem_compl_iff]
    intro hmem
    have hNk : N ≠ k := by omega
    have hineq := hmem N hNk
    have hfstN : (shiftAtIndex g N).fst N = 0 := by
      change (if N = N then (0 : ℝ) else g.fst N) = 0
      simp
    have hfstk : 0 ≤ (shiftAtIndex g N).fst k := (shiftAtIndex g N).fst_nonneg k
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

private lemma mem_strongMinGapSet_of_isStrongMin {g : NonnegBoundedPair} {x₀ : ℤ}
    (hx₀ : IsStrongMin (fun x ↦ counterexampleObj () x + (g.eval () x : EReal)) x₀) :
    ∃ k m : ℕ, g ∈ strongMinGapSet k m := by
  let hObj : ℤ → EReal := fun x ↦ counterexampleObj () x + (g.eval () x : EReal)
  have hlsc : LowerSemicontinuous hObj := continuous_of_discreteTopology.lowerSemicontinuous
  have heq_inf : hObj x₀ = ⨅ x, hObj x := hx₀.eq_iInf hlsc
  have hproper : IsProperBddBelow hObj :=
    (isProperBddBelow_counterexampleObj ()).add_bounded
      (isWeakPerturbationSpace_nonnegBoundedPair.bounded g ())
  have hx₀_ne_top : hObj x₀ ≠ ⊤ := heq_inf ▸ hproper.iInf_ne_top
  cases x₀ with
  | negSucc k =>
    have htop : hObj (Int.negSucc k) = ⊤ := by simp [hObj]
    exact absurd htop hx₀_ne_top
  | ofNat k =>
    obtain ⟨δ, hδ, hball⟩ := hx₀.forall_subset_closedBall (1 / 2) (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, m, fun n hnk ↦ ?_⟩
    have hnot_ball : Int.ofNat n ∉ Metric.closedBall (Int.ofNat k) (1 / 2) := by
      rw [Metric.mem_closedBall]
      have hne : (Int.ofNat n : ℤ) ≠ Int.ofNat k := fun h ↦ hnk (Int.ofNat.inj h)
      have hge1 : 1 ≤ dist (Int.ofNat n : ℤ) (Int.ofNat k) := Int.pairwise_one_le_dist hne
      linarith
    have hnot_eps : Int.ofNat n ∉ epsArgmin hObj (1 / ((m : ℝ) + 1)) := by
      intro hmem
      exact hnot_ball (hball (epsArgmin_mono hm.le hmem))
    rw [mem_epsArgmin_iff, ← heq_inf] at hnot_eps
    have hval_n : hObj (Int.ofNat n) = (g.fst n : EReal) := by simp [hObj]
    have hval_k : hObj (Int.ofNat k) = (g.fst k : EReal) := by simp [hObj]
    rw [hval_n, hval_k, ← EReal.coe_add, EReal.coe_le_coe_iff] at hnot_eps
    linarith

/-- Although `NonnegBoundedPair` satisfies every hypothesis of `IsWeakPerturbationSpace` on the
separable complete parameter space `PUnit` and complete state space `ℤ`, no dense `G_δ` subset
`U ⊆ NonnegBoundedPair` consists of perturbations for which `counterexampleObj () + g.eval ()`
attains a strong minimum on `ℤ`. -/
theorem not_exists_dense_isGδ_strongMin_nonnegBoundedPair :
    ¬ ∃ U : Set NonnegBoundedPair, IsGδ U ∧ Dense U ∧
      ∀ g ∈ U, ∃ x₀ : ℤ,
        IsStrongMin (fun x ↦ counterexampleObj () x + (NonnegBoundedPair.eval g () x : EReal))
          x₀ := by
  rintro ⟨U, hU_gδ, hU_dense, hU_min⟩
  let V : Set NonnegBoundedPair := ⋂ p : ℕ × ℕ, (strongMinGapSet p.1 p.2)ᶜ
  have hopen_compl : ∀ p : ℕ × ℕ, IsOpen (strongMinGapSet p.1 p.2)ᶜ := fun p ↦
    (isClosed_strongMinGapSet p.1 p.2).isOpen_compl
  have hV_gδ : IsGδ V := .iInter_of_isOpen hopen_compl
  have hV_dense : Dense V :=
    dense_iInter_of_isOpen hopen_compl fun p ↦ dense_compl_strongMinGapSet p.1 p.2
  have hUV_dense : Dense (U ∩ V) := hU_dense.inter_of_Gδ hU_gδ hV_gδ hV_dense
  have : Nonempty NonnegBoundedPair := ⟨0⟩
  obtain ⟨g, hgU, hgV⟩ := hUV_dense.nonempty
  obtain ⟨x₀, hx₀⟩ := hU_min g hgU
  obtain ⟨k, m, hg_mem⟩ := mem_strongMinGapSet_of_isStrongMin hx₀
  have hg_compl : g ∈ (strongMinGapSet k m)ᶜ := mem_iInter.mp hgV (k, m)
  exact hg_compl hg_mem

end WeakPerturbationCounterexample

end Papers.arxiv_2410_09526

end
