/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "Marginal Analysis of Convex
   Optimization Problems with Set-Valued Inclusion Constraints", arXiv:2412.04155 (v1),
   https://arxiv.org/abs/2412.04155. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04155.Preliminaries
public import Papers.arxiv_2412_04155.StabilitySensitivity

import PaperLib.Analysis.Convex.DenseDifferentiability
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Problem Calmness and Exact Penalization for Set-Valued Inclusion Constraints

This module formalizes Section 4 (`\label{Sect:4}`, lines 1313–1535) of Amos Uderzo,
*Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion Constraints*
(`arXiv:2412.04155v1`), strictly inside `namespace Papers.arxiv_2412_04155` under standard Lean
axioms:

- **Definition 4.1**: problem calmness
  `IsProblemCalmAt` of $(\mathsf{P}_{\bar p})$ at $\bar x \in \mathsf{Argmin}(\bar p)$, together
  with its division-free multiplicative characterization `isProblemCalmAt_iff_mul`.
- **Corollary 4.2**: `cor_4_2_qcsvi_calm` proving that every qualified
  convex problem with set-valued inclusion constraints (q.c.s.v.i.) is calm at every solution
  $\bar x \in \mathsf{Argmin}(\bar p)$.
- **Definition 4.3**: local constrained solutions `IsLocalSolutionAt` and
  exact excess penalization `HasPenaltyFunctionAt` via
  $\varphi_\lambda(x) = \varphi(x) + \lambda\,\mathrm{exc}(F(x); C)$, together with feasible-core
  value consistency `penalizedObj_eq_coe_of_mem_core` and finite-excess real equivalence
  `hasPenaltyFunctionAt_iff_real_of_eExcess_lt_top`.
- **Theorem 4.4**:
  `thm_4_4_penalty_threshold` and `thm_4_4_penalty_function_exists` establishing exact penalty
  functions from lower semicontinuity in $x$, uniform upper calmness in $p$, uniform parameter
  subregularity, and problem calmness.
- **Remark 4.5**: `rem_4_5_locallyLipschitz_implies_hypotheses`
  verifying hypotheses (i) and (ii) of Theorem 4.4 whenever $\varphi$ is locally Lipschitz around
  $(\bar p, \bar x)$.
- **Corollary 4.6 (`main.tex` lines 1499–1532)**: `convex_penalizedObj_of_isCConcave` and
  `cor_4_6_qcsvi_penalty_function` proving existence of exact penalty functions and convexity
  (both real-epigraph convexity and extended-real Jensen inequality) of the penalized objective
  for q.c.s.v.i. problems under uniform parameter subregularity.
- **Non-vacuity witnesses**: `section4_penalty_witness_real` on a genuinely multi-valued compactly
  generated polyhedral fan with nonsmooth convex objective $|p| + x$, and
  `section4_penalty_witness_banach` on an arbitrary nontrivial real Banach space.

## Main declarations

- `Papers.arxiv_2412_04155.IsProblemCalmAt`, `Papers.arxiv_2412_04155.isProblemCalmAt_iff_mul`,
  `Papers.arxiv_2412_04155.cor_4_2_qcsvi_calm`.
- `Papers.arxiv_2412_04155.IsLocalSolutionAt`, `Papers.arxiv_2412_04155.HasPenaltyFunctionAt`,
  `Papers.arxiv_2412_04155.penalizedObj_eq_coe_of_mem_core`,
  `Papers.arxiv_2412_04155.hasPenaltyFunctionAt_iff_real_of_eExcess_lt_top`.
- `Papers.arxiv_2412_04155.thm_4_4_penalty_threshold`,
  `Papers.arxiv_2412_04155.thm_4_4_penalty_function_exists`,
  `Papers.arxiv_2412_04155.rem_4_5_locallyLipschitz_implies_hypotheses`.
- `Papers.arxiv_2412_04155.convex_penalizedObj_of_isCConcave`,
  `Papers.arxiv_2412_04155.cor_4_6_qcsvi_penalty_function`.
- `Papers.arxiv_2412_04155.section4_penalty_witness_real`,
  `Papers.arxiv_2412_04155.section4_penalty_witness_banach`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.04155v1`, Section 4):
- `\label{def:propcalm}`, `\label{in:defprobcalm}` (lines 1323–1332): `IsProblemCalmAt`,
  `isProblemCalmAt_iff_mul`.
- `\label{cor:qcsvicalm}` (lines 1339–1359): `cor_4_2_qcsvi_calm`.
- `\label{def:penalf}` (lines 1361–1376): `IsLocalSolutionAt`, `HasPenaltyFunctionAt`,
  `penalizedObj_eq_coe_of_mem_core`, `hasPenaltyFunctionAt_iff_real_of_eExcess_lt_top`.
- `\label{thm:penalfexist}`, `\label{in:methem}` (lines 1383–1487): `thm_4_4_penalty_threshold`,
  `thm_4_4_penalty_function_exists`.
- `\label{rem:philocLipmsubreg}` (lines 1489–1497): `rem_4_5_locallyLipschitz_implies_hypotheses`.
- Lines 1499–1532 (Corollary 4.6 and penalized convexity): `convex_penalizedObj_of_isCConcave`,
  `cor_4_6_qcsvi_penalty_function`.

## Formalization Notes

None in Section 4.
-/

public section

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2412_04155

/-! ### Section 4.1: Problem Calmness and Qualified Convex Calmness -/

section ProblemCalmness

/-- **Definition 4.1 (`\label{def:propcalm}`, `main.tex` lines
1323–1332)**: given a parametric inclusion optimization family $(\mathsf{P})$, problem
$(\mathsf{P}_{\bar p})$ is *calm* at $\bar x$ if $\bar x \in \mathsf{Argmin}(\bar p)$ and there
exist $r > 0$ and $\lambda > 0$ such that for all $p \in \overline{B}(\bar p, r) \setminus
\{\bar p\}$ and all $x \in \overline{B}(\bar x, r) \cap \mathsf{R}(p)$,
$(\varphi(p, x) - \varphi(\bar p, \bar x)) / \mathrm{dist}(p, \bar p) \ge -\lambda$. -/
def IsProblemCalmAt {P X Y : Type*} [MetricSpace P] [PseudoMetricSpace X]
    (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) (pBar : P) (xBar : X) : Prop :=
  xBar ∈ argminSet φ F C pBar ∧
    ∃ r > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∀ p ∈ Metric.closedBall pBar r, p ≠ pBar →
        ∀ x ∈ Metric.closedBall xBar r ∩ feasibleRegion F C p,
          -lam ≤ (φ p x - φ pBar xBar) / dist p pBar

/-- Definitional unfolding of `IsProblemCalmAt`. -/
lemma isProblemCalmAt_def {P X Y : Type*} [MetricSpace P] [PseudoMetricSpace X]
    (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) (pBar : P) (xBar : X) :
    IsProblemCalmAt φ F C pBar xBar =
      (xBar ∈ argminSet φ F C pBar ∧
        ∃ r > (0 : ℝ), ∃ lam > (0 : ℝ),
          ∀ p ∈ Metric.closedBall pBar r, p ≠ pBar →
            ∀ x ∈ Metric.closedBall xBar r ∩ feasibleRegion F C p,
              -lam ≤ (φ p x - φ pBar xBar) / dist p pBar) := by
  rfl

/-- Characterization of `IsProblemCalmAt`. -/
@[simp, grind =]
lemma isProblemCalmAt_iff {P X Y : Type*} [MetricSpace P] [PseudoMetricSpace X]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} {pBar : P} {xBar : X} :
    IsProblemCalmAt φ F C pBar xBar ↔
      xBar ∈ argminSet φ F C pBar ∧
        ∃ r > (0 : ℝ), ∃ lam > (0 : ℝ),
          ∀ p ∈ Metric.closedBall pBar r, p ≠ pBar →
            ∀ x ∈ Metric.closedBall xBar r ∩ feasibleRegion F C p,
              -lam ≤ (φ p x - φ pBar xBar) / dist p pBar :=
  Iff.rfl

/-- Division-free multiplicative characterization of `IsProblemCalmAt`: since $\bar x \in
\mathsf{Argmin}(\bar p)$ already gives $\varphi(\bar p, \bar x) \le \varphi(\bar p, x)$ for
$p = \bar p$, the quotient bound on $\overline{B}(\bar p, r) \setminus \{\bar p\}$ is equivalent to
$\varphi(\bar p, \bar x) - \varphi(p, x) \le \lambda\,\mathrm{dist}(p, \bar p)$ for all
$p \in \overline{B}(\bar p, r)$. -/
theorem isProblemCalmAt_iff_mul {P X Y : Type*} [MetricSpace P] [PseudoMetricSpace X]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} {pBar : P} {xBar : X} :
    IsProblemCalmAt φ F C pBar xBar ↔
      xBar ∈ argminSet φ F C pBar ∧
        ∃ r > (0 : ℝ), ∃ lam > (0 : ℝ),
          ∀ p ∈ Metric.closedBall pBar r,
            ∀ x ∈ Metric.closedBall xBar r ∩ feasibleRegion F C p,
              φ pBar xBar - φ p x ≤ lam * dist p pBar := by
  rw [isProblemCalmAt_def]
  refine and_congr_right fun hxBar ↦ ?_
  have hxBar_min := (mem_argminSet_iff_forall_le.mp hxBar).2
  refine exists_congr fun r ↦ and_congr_right fun _ ↦
    exists_congr fun lam ↦ and_congr_right fun _ ↦ ⟨fun h p hp x hx ↦ ?_, fun h p hp hne x hx ↦ ?_⟩
  · rcases eq_or_ne p pBar with rfl | hne
    · simp only [dist_self, mul_zero, sub_nonpos]
      exact hxBar_min x hx.2
    · have hd : 0 < dist p pBar := dist_pos.mpr hne
      have hdiv := (le_div_iff₀ hd).mp (h p hp hne x hx)
      linarith
  · have hd : 0 < dist p pBar := dist_pos.mpr hne
    rw [le_div_iff₀ hd]
    linarith [h p hp x hx]

/-- **Corollary 4.2 (`\label{cor:qcsvicalm}`, `main.tex` lines 1339–1359)**: if the family of
problems $(\mathsf{P})$ is qualified convex with set-valued inclusion constraints (q.c.s.v.i.),
then for every $\bar p \in P$ and every $\bar x \in \mathsf{Argmin}(\bar p)$, problem
$(\mathsf{P}_{\bar p})$ is calm at $\bar x$. -/
theorem cor_4_2_qcsvi_calm {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y}
    (hQ : IsQCSVI φ F C)
    {pBar : P} {xBar : X} (hxBar : xBar ∈ argminSet φ F C pBar) :
    IsProblemCalmAt φ F C pBar xBar := by
  obtain ⟨_, _, h_branch⟩ := thm_3_2_optimalValue_dichotomy_locallyLipschitz hQ
  rcases h_branch with hbot | ⟨v, hv_eq, hv_conv, _, hv_cont⟩
  · have hcontra : ((φ pBar xBar : ℝ) : EReal) = ⊥ :=
      (mem_argminSet_iff.mp hxBar).2.trans (hbot pBar)
    exact absurd hcontra (EReal.coe_ne_bot _)
  · obtain ⟨r, hr, K, hKLip⟩ :=
      hv_conv.exists_lipschitzOnWith_closedBall_of_continuous hv_cont pBar
    refine isProblemCalmAt_iff_mul.mpr ⟨hxBar, r, hr, (K : ℝ) + 1, by positivity, ?_⟩
    intro p hp x hx
    have hdist_v : dist (v p) (v pBar) ≤ (K : ℝ) * dist p pBar :=
      hKLip.dist_le_mul p hp pBar (Metric.mem_closedBall_self hr.le)
    have hv_diff : v pBar - v p ≤ (K : ℝ) * dist p pBar := by
      rw [Real.dist_eq, abs_sub_comm] at hdist_v
      exact (le_abs_self _).trans hdist_v
    have hv_px : v p ≤ φ p x :=
      EReal.coe_le_coe_iff.mp ((hv_eq p).symm.trans_le (optimalValue_le_of_mem φ hx.2))
    have hv_pBar : v pBar = φ pBar xBar :=
      EReal.coe_eq_coe_iff.mp ((hv_eq pBar).symm.trans (mem_argminSet_iff.mp hxBar).2.symm)
    have hK_le : (K : ℝ) * dist p pBar ≤ ((K : ℝ) + 1) * dist p pBar :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith

end ProblemCalmness

/-! ### Section 4.2: Local Solutions and Exact Penalty Functions -/

section PenaltyFunctionDefs

/-- **Definition 4.3 (part 1, `main.tex` lines 1361–1369)**: $\bar x \in X$
is a *local solution* of the set-valued inclusion constrained problem $\min_{F_0(x) \subseteq C}
\varphi_0(x)$ if $\bar x \in F_0^{+1}(C)$ and there exists $r > 0$ such that
$\varphi_0(\bar x) \le \varphi_0(x)$ for all $x \in \overline{B}(\bar x, r) \cap F_0^{+1}(C)$. -/
def IsLocalSolutionAt {X Y : Type*} [PseudoMetricSpace X]
    (φ₀ : X → ℝ) (F₀ : X → Set Y) (C : Set Y) (xBar : X) : Prop :=
  xBar ∈ SetValuedMap.core F₀ C ∧
    ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r ∩ SetValuedMap.core F₀ C, φ₀ xBar ≤ φ₀ x

/-- Definitional unfolding of `IsLocalSolutionAt`. -/
lemma isLocalSolutionAt_def {X Y : Type*} [PseudoMetricSpace X]
    (φ₀ : X → ℝ) (F₀ : X → Set Y) (C : Set Y) (xBar : X) :
    IsLocalSolutionAt φ₀ F₀ C xBar =
      (xBar ∈ SetValuedMap.core F₀ C ∧
        ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r ∩ SetValuedMap.core F₀ C, φ₀ xBar ≤ φ₀ x) :=
  by rfl

/-- Characterization of `IsLocalSolutionAt`. -/
@[simp, grind =]
lemma isLocalSolutionAt_iff {X Y : Type*} [PseudoMetricSpace X]
    {φ₀ : X → ℝ} {F₀ : X → Set Y} {C : Set Y} {xBar : X} :
    IsLocalSolutionAt φ₀ F₀ C xBar ↔
      xBar ∈ SetValuedMap.core F₀ C ∧
        ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r ∩ SetValuedMap.core F₀ C, φ₀ xBar ≤ φ₀ x :=
  Iff.rfl

/-- Every global solution $\bar x \in \mathsf{Argmin}(\bar p)$ is a local solution of
$(\mathsf{P}_{\bar p})$. -/
lemma isLocalSolutionAt_of_mem_argminSet {P X Y : Type*} [PseudoMetricSpace X]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} {pBar : P} {xBar : X}
    (hxBar : xBar ∈ argminSet φ F C pBar) :
    IsLocalSolutionAt (φ pBar) (F pBar) C xBar := by
  obtain ⟨hfeas, hmin⟩ := mem_argminSet_iff_forall_le.mp hxBar
  rw [feasibleRegion_def] at hfeas
  refine ⟨hfeas, 1, zero_lt_one, fun x hx ↦ hmin x ?_⟩
  rw [feasibleRegion_def]
  exact hx.2

/-- **Definition 4.3 (part 2, `main.tex` lines 1370–1376)**: problem
$(\mathsf{P})$ admits an exact *penalty function* at $\bar x$ if $\bar x$ is a local solution of
$\min_{F_0(x) \subseteq C} \varphi_0(x)$ and there exists $\lambda_* \ge 0$ such that for every
$\lambda > \lambda_*$, $\bar x$ is an unconstrained local minimizer of the extended-real penalized
objective $\varphi_\lambda(x) = \varphi_0(x) + \lambda\,\mathrm{exc}(F_0(x); C)$. -/
def HasPenaltyFunctionAt {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (φ₀ : X → ℝ) (F₀ : X → Set Y) (C : Set Y) (xBar : X) : Prop :=
  IsLocalSolutionAt φ₀ F₀ C xBar ∧
    ∃ lamStar ≥ (0 : ℝ), ∀ lam : ℝ, lamStar < lam →
      ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
        (φ₀ xBar : EReal) ≤
          (φ₀ x : EReal) + ((ENNReal.ofReal lam * eExcess (F₀ x) C : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `HasPenaltyFunctionAt`. -/
lemma hasPenaltyFunctionAt_def {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    (φ₀ : X → ℝ) (F₀ : X → Set Y) (C : Set Y) (xBar : X) :
    HasPenaltyFunctionAt φ₀ F₀ C xBar =
      (IsLocalSolutionAt φ₀ F₀ C xBar ∧
        ∃ lamStar ≥ (0 : ℝ), ∀ lam : ℝ, lamStar < lam →
          ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
            (φ₀ xBar : EReal) ≤
              (φ₀ x : EReal) + ((ENNReal.ofReal lam * eExcess (F₀ x) C : ℝ≥0∞) : EReal)) := by
  rfl

/-- Characterization of `HasPenaltyFunctionAt`. -/
@[simp, grind =]
lemma hasPenaltyFunctionAt_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {φ₀ : X → ℝ} {F₀ : X → Set Y} {C : Set Y} {xBar : X} :
    HasPenaltyFunctionAt φ₀ F₀ C xBar ↔
      IsLocalSolutionAt φ₀ F₀ C xBar ∧
        ∃ lamStar ≥ (0 : ℝ), ∀ lam : ℝ, lamStar < lam →
          ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
            (φ₀ xBar : EReal) ≤
              (φ₀ x : EReal) + ((ENNReal.ofReal lam * eExcess (F₀ x) C : ℝ≥0∞) : EReal) :=
  Iff.rfl

/-- On the feasible core $x \in F_0^{+1}(C)$, the excess $\mathrm{exc}(F_0(x); C)$ vanishes
unconditionally, so the penalized objective $\varphi_0(x) + \lambda\,\mathrm{exc}(F_0(x); C)$
coincides with $\varphi_0(x)$ (in particular at $x = \bar x$). -/
theorem penalizedObj_eq_coe_of_mem_core {X Y : Type*} [PseudoEMetricSpace Y]
    (φ₀ : X → ℝ) {F₀ : X → Set Y} {C : Set Y} {x : X}
    (hx : x ∈ SetValuedMap.core F₀ C) (lam : ℝ) :
    (φ₀ x : EReal) + ((ENNReal.ofReal lam * eExcess (F₀ x) C : ℝ≥0∞) : EReal) =
      (φ₀ x : EReal) := by
  have hexc : eExcess (F₀ x) C = 0 :=
    eExcess_eq_zero_iff_subset_closure.mpr ((SetValuedMap.mem_core_iff.mp hx).trans subset_closure)
  simp [hexc]

/-- Real-valued equivalence for `HasPenaltyFunctionAt` whenever all values $F_0(x)$ have finite
excess over $C$ (`∀ x, eExcess (F₀ x) C < ⊤`). -/
theorem hasPenaltyFunctionAt_iff_real_of_eExcess_lt_top {X Y : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {φ₀ : X → ℝ} {F₀ : X → Set Y} {C : Set Y} {xBar : X}
    (hfin : ∀ x : X, eExcess (F₀ x) C < ⊤) :
    HasPenaltyFunctionAt φ₀ F₀ C xBar ↔
      IsLocalSolutionAt φ₀ F₀ C xBar ∧
        ∃ lamStar ≥ (0 : ℝ), ∀ lam : ℝ, lamStar < lam →
          ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
            φ₀ xBar ≤ φ₀ x + lam * (eExcess (F₀ x) C).toReal := by
  rw [hasPenaltyFunctionAt_def]
  refine and_congr_right fun _ ↦ exists_congr fun lamStar ↦ and_congr_right fun hlamStar ↦
    forall_congr' fun lam ↦ imp_congr_right fun hlam ↦ exists_congr fun r ↦
      and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hlam0 : 0 ≤ lam := hlamStar.trans hlam.le
  have hmul : ENNReal.ofReal lam * eExcess (F₀ x) C =
      ENNReal.ofReal (lam * (eExcess (F₀ x) C).toReal) := by
    rw [ENNReal.ofReal_mul hlam0, ENNReal.ofReal_toReal (hfin x).ne]
  have hprod_nonneg : 0 ≤ lam * (eExcess (F₀ x) C).toReal :=
    mul_nonneg hlam0 ENNReal.toReal_nonneg
  rw [hmul, EReal.coe_ennreal_ofReal, max_eq_left hprod_nonneg, ← EReal.coe_add,
    EReal.coe_le_coe_iff]

end PenaltyFunctionDefs

/-! ### Section 4.3: Sufficient Condition for Exact Penalization via Calmness -/

section PenaltyExistence

/-- **Quantitative modulus for Theorem 4.4 (`\label{thm:penalfexist}`, `main.tex` lines
1408–1487)**: if $C$ is closed, $\bar x \in \mathsf{Argmin}(\bar p)$, $\varphi(\bar p, \cdot)$ is
lower semicontinuous at $\bar x$, $\varphi(\cdot, x)$ is uniformly calm from above at $\bar p$
with constant $\gamma > 0$, $F(\cdot, x)$ is uniformly metrically subregular at $\bar p$ with
modulus $\beta > 0$, and $(\mathsf{P}_{\bar p})$ is calm at $\bar x$ with constant $\lambda_c > 0$,
then every penalty parameter $\lambda > \beta(\lambda_c + \gamma)$ makes $\bar x$ an unconstrained
local minimizer of $x \mapsto \varphi(\bar p, x) + \lambda\,\mathrm{exc}(F(\bar p, x); C)$. -/
theorem thm_4_4_penalty_threshold {P X Y : Type*} [MetricSpace P] [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y}
    (hCclosed : IsClosed C) {pBar : P} {xBar : X} (hxBar : xBar ∈ argminSet φ F C pBar)
    (h_lsc : LowerSemicontinuousAt (φ pBar) xBar)
    {γ r_γ : ℝ} (hγ_pos : 0 < γ) (hr_γ_pos : 0 < r_γ)
    (h_lip : ∀ p ∈ Metric.closedBall pBar r_γ, ∀ x ∈ Metric.closedBall xBar r_γ,
      φ p x - φ pBar x ≤ γ * dist p pBar)
    {β r_β : ℝ} (hβ_pos : 0 < β) (hr_β_pos : 0 < r_β)
    (h_sub : ∀ x ∈ Metric.closedBall xBar r_β,
      Metric.infEDist pBar (SetValuedMap.core (fun p ↦ F p x) C) ≤
        ENNReal.ofReal β * eExcess (F pBar x) C)
    {r_c lam_c : ℝ} (hr_c_pos : 0 < r_c) (hlam_c_pos : 0 < lam_c)
    (h_calm_mul : ∀ p ∈ Metric.closedBall pBar r_c,
      ∀ x ∈ Metric.closedBall xBar r_c ∩ feasibleRegion F C p,
        φ pBar xBar - φ p x ≤ lam_c * dist p pBar)
    {lam : ℝ} (hlam_gt : β * (lam_c + γ) < lam) :
    ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar r,
      (φ pBar xBar : EReal) ≤
        (φ pBar x : EReal) + ((ENNReal.ofReal lam * eExcess (F pBar x) C : ℝ≥0∞) : EReal) := by
  have hxBar_min := (mem_argminSet_iff_forall_le.mp hxBar).2
  have hsum_pos : 0 < lam_c + γ := add_pos hlam_c_pos hγ_pos
  have hlam_pos : 0 < lam := lt_trans (mul_pos hβ_pos hsum_pos) hlam_gt
  let ε : ℝ := (lam - β * (lam_c + γ)) / (2 * (lam_c + γ))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlam_gt) (by positivity)
  have hβε_pos : 0 < β + ε := add_pos hβ_pos hε_pos
  have hβε_lt_lam : (β + ε) * (lam_c + γ) < lam := by
    have hε_prod : ε * (lam_c + γ) = (lam - β * (lam_c + γ)) / 2 := by
      dsimp [ε]; field_simp [hsum_pos.ne']
    nlinarith
  let δ₀ : ℝ := min r_c r_γ
  have hδ₀_pos : 0 < δ₀ := lt_min hr_c_pos hr_γ_pos
  let η : ℝ := lam * (δ₀ / (β + ε))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ_lsc, hδ_lsc, hball_lsc⟩ :=
    Metric.mem_nhds_iff.mp (h_lsc (φ pBar xBar - η) (by linarith))
  let r₀ : ℝ := δ_lsc / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ_lsc
  let r : ℝ := min r₀ (min δ₀ r_β)
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min hδ₀_pos hr_β_pos)
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  rcases eq_or_ne (eExcess (F pBar x) C) ⊤ with htop | hne_top
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne', EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  rcases eq_or_ne (eExcess (F pBar x) C) 0 with hzero | hne_zero
  · have hx_feas : x ∈ feasibleRegion F C pBar :=
      mem_feasibleRegion_iff.mpr ((eExcess_eq_zero_iff_subset hCclosed).mp hzero)
    simp only [hzero, mul_zero, EReal.coe_ennreal_zero, add_zero, EReal.coe_le_coe_iff]
    exact hxBar_min x hx_feas
  · let E_x : ℝ := (eExcess (F pBar x) C).toReal
    have hEx_pos : 0 < E_x := ENNReal.toReal_pos hne_zero hne_top
    have hEx_eq : ENNReal.ofReal E_x = eExcess (F pBar x) C := ENNReal.ofReal_toReal hne_top
    have hrhs : (φ pBar x : EReal) +
        ((ENNReal.ofReal lam * eExcess (F pBar x) C : ℝ≥0∞) : EReal) =
        ((φ pBar x + lam * E_x : ℝ) : EReal) := by
      rw [← hEx_eq, ← ENNReal.ofReal_mul hlam_pos.le, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hlam_pos.le hEx_pos.le), EReal.coe_add]
    rw [hrhs, EReal.coe_le_coe_iff]
    rcases lt_or_ge δ₀ ((β + ε) * E_x) with hlarge | hsmall
    · have hdiv_lt : δ₀ / (β + ε) < E_x := (div_lt_iff₀ hβε_pos).mpr (by linarith)
      have hη_lt : η < lam * E_x := mul_lt_mul_of_pos_left hdiv_lt hlam_pos
      have hx_ball_lsc : x ∈ Metric.ball xBar δ_lsc := by
        rw [Metric.mem_ball]
        have hx_r : dist x xBar ≤ δ_lsc / 2 :=
          (Metric.mem_closedBall.mp hx).trans (min_le_left _ _)
        linarith
      have hlsc_x : φ pBar xBar - η < φ pBar x := hball_lsc hx_ball_lsc
      linarith
    · have hx_rβ : x ∈ Metric.closedBall xBar r_β :=
        Metric.closedBall_subset_closedBall
          ((min_le_right r₀ (min δ₀ r_β)).trans (min_le_right δ₀ r_β)) hx
      have hinf_lt : Metric.infEDist pBar (SetValuedMap.core (fun p ↦ F p x) C) <
          ENNReal.ofReal ((β + ε) * E_x) := by
        refine (h_sub x hx_rβ).trans_lt ?_
        rw [← hEx_eq, ← ENNReal.ofReal_mul hβ_pos.le,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos hβε_pos hEx_pos)]
        nlinarith
      obtain ⟨px, hpx_core, hpx_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
      have hpx_dist : dist px pBar < (β + ε) * E_x := by
        rw [edist_comm, edist_dist,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos hβε_pos hEx_pos)] at hpx_edist
        exact hpx_edist
      have hpx_δ₀ : dist px pBar ≤ δ₀ := hpx_dist.le.trans hsmall
      have hpx_rc : px ∈ Metric.closedBall pBar r_c :=
        Metric.mem_closedBall.mpr (hpx_δ₀.trans (min_le_left r_c r_γ))
      have hpx_rγ : px ∈ Metric.closedBall pBar r_γ :=
        Metric.mem_closedBall.mpr (hpx_δ₀.trans (min_le_right r_c r_γ))
      have hx_δ₀ : dist x xBar ≤ δ₀ :=
        (Metric.mem_closedBall.mp hx).trans
          ((min_le_right r₀ (min δ₀ r_β)).trans (min_le_left δ₀ r_β))
      have hx_rc : x ∈ Metric.closedBall xBar r_c :=
        Metric.mem_closedBall.mpr (hx_δ₀.trans (min_le_left r_c r_γ))
      have hx_rγ : x ∈ Metric.closedBall xBar r_γ :=
        Metric.mem_closedBall.mpr (hx_δ₀.trans (min_le_right r_c r_γ))
      have hpx_sub : F px x ⊆ C :=
        SetValuedMap.mem_core_iff (G := fun p ↦ F p x).mp hpx_core
      have hx_feas_px : x ∈ feasibleRegion F C px := mem_feasibleRegion_iff.mpr hpx_sub
      have h1 := h_calm_mul px hpx_rc x ⟨hx_rc, hx_feas_px⟩
      have h2 := h_lip px hpx_rγ x hx_rγ
      have hcomb : φ pBar xBar - φ pBar x ≤ (lam_c + γ) * dist px pBar := by linarith
      have hbound : (lam_c + γ) * dist px pBar ≤ lam * E_x := calc
        (lam_c + γ) * dist px pBar ≤ (lam_c + γ) * ((β + ε) * E_x) :=
          mul_le_mul_of_nonneg_left hpx_dist.le hsum_pos.le
        _ = ((β + ε) * (lam_c + γ)) * E_x := by ring
        _ ≤ lam * E_x := mul_le_mul_of_nonneg_right hβε_lt_lam.le hEx_pos.le
      linarith

/-- **Theorem 4.4 (`\label{thm:penalfexist}`, `main.tex` lines 1383–1487)**:
let $C \subseteq Y$ be closed and let $\bar x \in \mathsf{Argmin}(\bar p)$. Suppose:
(i) $\varphi(\bar p, \cdot)$ is lower semicontinuous at $\bar x$;
(ii) there exist $\gamma > 0$ and $r_\gamma > 0$ with
$\varphi(p, x) - \varphi(\bar p, x) \le \gamma\,\mathrm{dist}(p, \bar p)$ on
$\overline{B}(\bar p, r_\gamma) \times \overline{B}(\bar x, r_\gamma)$;
(iii) there exist $\beta > 0$ and $r_\beta > 0$ with
$\mathrm{infEDist}(\bar p, F^{+1}(\cdot, x)(C)) \le \beta\,\mathrm{exc}(F(\bar p, x); C)$ on
$\overline{B}(\bar x, r_\beta)$; and
(iv) $(\mathsf{P}_{\bar p})$ is calm at $\bar x$.
Then $(\mathsf{P}_{\bar p})$ admits an exact penalty function at $\bar x$. -/
theorem thm_4_4_penalty_function_exists {P X Y : Type*} [MetricSpace P] [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y}
    (hCclosed : IsClosed C) {pBar : P} {xBar : X} (hxBar : xBar ∈ argminSet φ F C pBar)
    (h_lsc : LowerSemicontinuousAt (φ pBar) xBar)
    (h_lip_p : ∃ γ > (0 : ℝ), ∃ r_γ > (0 : ℝ),
      ∀ p ∈ Metric.closedBall pBar r_γ, ∀ x ∈ Metric.closedBall xBar r_γ,
        φ p x - φ pBar x ≤ γ * dist p pBar)
    (h_subreg : ∃ β > (0 : ℝ), ∃ r_β > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar r_β,
        Metric.infEDist pBar (SetValuedMap.core (fun p ↦ F p x) C) ≤
          ENNReal.ofReal β * eExcess (F pBar x) C)
    (h_calm : IsProblemCalmAt φ F C pBar xBar) :
    HasPenaltyFunctionAt (φ pBar) (F pBar) C xBar := by
  obtain ⟨γ, hγ_pos, r_γ, hr_γ_pos, h_lip⟩ := h_lip_p
  obtain ⟨β, hβ_pos, r_β, hr_β_pos, h_sub⟩ := h_subreg
  obtain ⟨_, r_c, hr_c_pos, lam_c, hlam_c_pos, h_calm_mul⟩ := isProblemCalmAt_iff_mul.mp h_calm
  refine ⟨isLocalSolutionAt_of_mem_argminSet hxBar, β * (lam_c + γ), by positivity,
    fun lam hlam_gt ↦ ?_⟩
  exact thm_4_4_penalty_threshold hCclosed hxBar h_lsc hγ_pos hr_γ_pos h_lip hβ_pos hr_β_pos
    h_sub hr_c_pos hlam_c_pos h_calm_mul hlam_gt

/-- **Remark 4.5 (`\label{rem:philocLipmsubreg}`, `main.tex` lines 1489–1497)**: if
$(p, x) \mapsto \varphi(p, x)$ is Lipschitz on a neighborhood of $(\bar p, \bar x)$, then
$\varphi(\bar p, \cdot)$ is continuous (hence lower semicontinuous) at $\bar x$, and both
hypotheses (i) and (ii) of Theorem 4.4 hold. -/
theorem rem_4_5_locallyLipschitz_implies_hypotheses {P X : Type*}
    [PseudoMetricSpace P] [PseudoMetricSpace X]
    {φ : P → X → ℝ} {pBar : P} {xBar : X}
    (hLip : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (pBar, xBar),
      LipschitzOnWith K (fun q : P × X ↦ φ q.1 q.2) U) :
    ContinuousAt (φ pBar) xBar ∧
      LowerSemicontinuousAt (φ pBar) xBar ∧
      ∃ γ > (0 : ℝ), ∃ r_γ > (0 : ℝ),
        ∀ p ∈ Metric.closedBall pBar r_γ, ∀ x ∈ Metric.closedBall xBar r_γ,
          φ p x - φ pBar x ≤ γ * dist p pBar := by
  obtain ⟨K, U, hU, hKLip⟩ := hLip
  have hcont_joint : ContinuousAt (fun q : P × X ↦ φ q.1 q.2) (pBar, xBar) :=
    hKLip.continuousOn.continuousAt hU
  have hcont_x : ContinuousAt (φ pBar) xBar :=
    hcont_joint.comp (continuousAt_const.prodMk continuousAt_id)
  have hlsc_x : LowerSemicontinuousAt (φ pBar) xBar :=
    fun y hy ↦ hcont_x.eventually (Ioi_mem_nhds hy)
  obtain ⟨R, hR, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨hcont_x, hlsc_x, (K : ℝ) + 1, by positivity, R / 2, half_pos hR, fun p hp x hx ↦ ?_⟩
  have hr_lt : R / 2 < R := half_lt_self hR
  have hpU : (p, x) ∈ U := hball_U <| by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_closedBall.mp hp).trans_lt hr_lt)
      ((Metric.mem_closedBall.mp hx).trans_lt hr_lt)
  have hpBarU : (pBar, x) ∈ U := hball_U <| by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hR ((Metric.mem_closedBall.mp hx).trans_lt hr_lt)
  have hdist := hKLip.dist_le_mul (p, x) hpU (pBar, x) hpBarU
  dsimp only at hdist
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hdist
  have hdiff : φ p x - φ pBar x ≤ (K : ℝ) * dist p pBar := by
    rw [Real.dist_eq] at hdist
    exact (le_abs_self _).trans hdist
  have hK_le : (K : ℝ) * dist p pBar ≤ ((K : ℝ) + 1) * dist p pBar :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  linarith

end PenaltyExistence

/-! ### Section 4.4: Penalization and Convex Penalized Objective for Qualified Convex Problems -/

section QualifiedConvexPenalization

/-- **Convexity of the penalized objective (`main.tex` Lemma 3.5 `\label{lem:convexcF}` and lines
1521–1532)**: if $\varphi_0 : X \to \mathbb{R}$ is convex on $X$, $C \subseteq Y$ is a convex cone
containing $0$, $F_0 : X \rightrightarrows Y$ is $C$-concave, and $\lambda \ge 0$, then the
penalized objective $\psi_\lambda(x) = \varphi_0(x) + \lambda\,\mathrm{exc}(F_0(x); C)$ never
takes the value $-\infty$, has a convex real epigraph in $X \times \mathbb{R}$, and satisfies
Jensen's inequality in $\overline{\mathbb{R}}$. -/
theorem convex_penalizedObj_of_isCConcave {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ₀ : X → ℝ} (hφ₀ : ConvexOn ℝ Set.univ φ₀)
    {F₀ : X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hF₀ : IsCConcave F₀ C) {lam : ℝ} (hlam : 0 ≤ lam) :
    let ψ : X → EReal :=
      fun x ↦ (φ₀ x : EReal) + ((ENNReal.ofReal lam * eExcess (F₀ x) C : ℝ≥0∞) : EReal)
    (∀ x : X, ψ x ≠ ⊥) ∧
      Convex ℝ {xr : X × ℝ | ψ xr.1 ≤ (xr.2 : EReal)} ∧
      (∀ x₁ x₂ : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ψ (t • x₁ + (1 - t) • x₂) ≤ (t : EReal) * ψ x₁ + ((1 - t : ℝ) : EReal) * ψ x₂) := by
  intro ψ
  have hψ_le : ∀ x : X, (φ₀ x : EReal) ≤ ψ x :=
    fun _ ↦ le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  have hψ_ne_bot : ∀ x : X, ψ x ≠ ⊥ :=
    fun x ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hψ_le x)
  have hjensen : ∀ x₁ x₂ : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ (t • x₁ + (1 - t) • x₂) ≤ (t : EReal) * ψ x₁ + ((1 - t : ℝ) : EReal) * ψ x₂ := by
    intro x₁ x₂ t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [ψ]
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · simp [ψ]
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp only [ψ, ENNReal.ofReal_zero, zero_mul, EReal.coe_ennreal_zero, add_zero]
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hφ₀.2 (mem_univ x₁) (mem_univ x₂) ht_pos.le h1t_pos.le (add_sub_cancel t 1)
    rcases eq_or_ne (eExcess (F₀ x₁) C) ⊤ with htop₁ | hfin₁
    · have hψ₁_top : ψ x₁ = ⊤ := by
        dsimp [ψ]
        rw [htop₁, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne', EReal.coe_ennreal_top,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      have hlow₂ : (((1 - t) * φ₀ x₂ : ℝ) : EReal) ≤ ((1 - t : ℝ) : EReal) * ψ x₂ := by
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left (hψ_le x₂) (EReal.coe_nonneg.mpr h1t_pos.le)
      have hterm₂_ne_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow₂
      rw [hψ₁_top, EReal.coe_mul_top_of_pos ht_pos, EReal.top_add_of_ne_bot hterm₂_ne_bot]
      exact le_top
    rcases eq_or_ne (eExcess (F₀ x₂) C) ⊤ with htop₂ | hfin₂
    · have hψ₂_top : ψ x₂ = ⊤ := by
        dsimp [ψ]
        rw [htop₂, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne', EReal.coe_ennreal_top,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      have hlow₁ : ((t * φ₀ x₁ : ℝ) : EReal) ≤ (t : EReal) * ψ x₁ := by
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left (hψ_le x₁) (EReal.coe_nonneg.mpr ht_pos.le)
      have hterm₁_ne_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow₁
      rw [hψ₂_top, EReal.coe_mul_top_of_pos h1t_pos, EReal.add_top_of_ne_bot hterm₁_ne_bot]
      exact le_top
    · let e₁ : ℝ := (eExcess (F₀ x₁) C).toReal
      let e₂ : ℝ := (eExcess (F₀ x₂) C).toReal
      have he₁_nonneg : 0 ≤ e₁ := ENNReal.toReal_nonneg
      have he₂_nonneg : 0 ≤ e₂ := ENNReal.toReal_nonneg
      have he₁_eq : ENNReal.ofReal e₁ = eExcess (F₀ x₁) C := ENNReal.ofReal_toReal hfin₁
      have he₂_eq : ENNReal.ofReal e₂ = eExcess (F₀ x₂) C := ENNReal.ofReal_toReal hfin₂
      have hexc_comb : eExcess (F₀ (t • x₁ + (1 - t) • x₂)) C ≤
          ENNReal.ofReal (t * e₁ + (1 - t) * e₂) := calc
        eExcess (F₀ (t • x₁ + (1 - t) • x₂)) C
          ≤ eExcess (t • F₀ x₁ + (1 - t) • F₀ x₂ + C) C :=
            eExcess_mono_left ((isCConcave_iff.mp hF₀) x₁ x₂ t ht_pos.le ht_lt1.le)
        _ = eExcess (t • F₀ x₁ + (1 - t) • F₀ x₂) C := eExcess_add_cone_eq _ hCconv hC0 hCcone
        _ ≤ eExcess (t • F₀ x₁) C + eExcess ((1 - t) • F₀ x₂) C :=
            eExcess_add_le_cone _ _ hCconv hCcone
        _ = ENNReal.ofReal t * eExcess (F₀ x₁) C + ENNReal.ofReal (1 - t) * eExcess (F₀ x₂) C := by
            rw [eExcess_smul_cone (F₀ x₁) hC0 hCcone ht_pos.le,
              eExcess_smul_cone (F₀ x₂) hC0 hCcone h1t_pos.le]
        _ = ENNReal.ofReal (t * e₁ + (1 - t) * e₂) := by
            rw [← he₁_eq, ← he₂_eq, ← ENNReal.ofReal_mul ht_pos.le,
              ← ENNReal.ofReal_mul h1t_pos.le,
              ← ENNReal.ofReal_add (mul_nonneg ht_pos.le he₁_nonneg)
                (mul_nonneg h1t_pos.le he₂_nonneg)]
      have hψ₁_eq : ψ x₁ = ((φ₀ x₁ + lam * e₁ : ℝ) : EReal) := by
        dsimp [ψ]
        rw [← he₁_eq, ← ENNReal.ofReal_mul hlam_pos.le, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg hlam_pos.le he₁_nonneg)]
        norm_cast
      have hψ₂_eq : ψ x₂ = ((φ₀ x₂ + lam * e₂ : ℝ) : EReal) := by
        dsimp [ψ]
        rw [← he₂_eq, ← ENNReal.ofReal_mul hlam_pos.le, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg hlam_pos.le he₂_nonneg)]
        norm_cast
      have hmul_comb : ENNReal.ofReal lam * eExcess (F₀ (t • x₁ + (1 - t) • x₂)) C ≤
          ENNReal.ofReal (lam * (t * e₁ + (1 - t) * e₂)) := by
        rw [ENNReal.ofReal_mul hlam_pos.le]
        exact mul_le_mul_of_nonneg_left hexc_comb zero_le
      have hφ_comb : φ₀ (t • x₁ + (1 - t) • x₂) ≤ t * φ₀ x₁ + (1 - t) * φ₀ x₂ :=
        hφ₀.2 (mem_univ x₁) (mem_univ x₂) ht_pos.le h1t_pos.le (add_sub_cancel t 1)
      have hcomb_nonneg : 0 ≤ lam * (t * e₁ + (1 - t) * e₂) :=
        mul_nonneg hlam_pos.le
          (add_nonneg (mul_nonneg ht_pos.le he₁_nonneg) (mul_nonneg h1t_pos.le he₂_nonneg))
      have hrhs_eq : (t : EReal) * ψ x₁ + ((1 - t : ℝ) : EReal) * ψ x₂ =
          ((t * (φ₀ x₁ + lam * e₁) + (1 - t) * (φ₀ x₂ + lam * e₂) : ℝ) : EReal) := by
        rw [hψ₁_eq, hψ₂_eq]; norm_cast
      rw [hrhs_eq]
      calc
        ψ (t • x₁ + (1 - t) • x₂)
          ≤ (φ₀ (t • x₁ + (1 - t) • x₂) : EReal) +
              ((ENNReal.ofReal (lam * (t * e₁ + (1 - t) * e₂)) : ℝ≥0∞) : EReal) :=
            add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmul_comb)
        _ = ((φ₀ (t • x₁ + (1 - t) • x₂) + lam * (t * e₁ + (1 - t) * e₂) : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hcomb_nonneg]; norm_cast
        _ ≤ ((t * (φ₀ x₁ + lam * e₁) + (1 - t) * (φ₀ x₂ + lam * e₂) : ℝ) : EReal) := by
            norm_cast; linarith
  have hepi : Convex ℝ {xr : X × ℝ | ψ xr.1 ≤ (xr.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    change ψ (a • x₁ + (1 - a) • x₂) ≤ ((a * r₁ + (1 - a) * r₂ : ℝ) : EReal)
    calc
      ψ (a • x₁ + (1 - a) • x₂)
        ≤ (a : EReal) * ψ x₁ + ((1 - a : ℝ) : EReal) * ψ x₂ :=
          hjensen x₁ x₂ a ⟨ha, by linarith⟩
      _ ≤ (a : EReal) * (r₁ : EReal) + ((1 - a : ℝ) : EReal) * (r₂ : EReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ (EReal.coe_nonneg.mpr ha))
            (mul_le_mul_of_nonneg_left hx₂ (EReal.coe_nonneg.mpr hb))
      _ = ((a * r₁ + (1 - a) * r₂ : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact ⟨hψ_ne_bot, hepi, hjensen⟩

/-- **Corollary 4.6 (`main.tex` lines 1499–1532)**: if the family of problems $(\mathsf{P})$ is
qualified convex with set-valued inclusion constraints (q.c.s.v.i.), $\bar x \in
\mathsf{Argmin}(\bar p)$, and the uniform parameter subregularity bound `\eqref{in:methem}` holds
around $\bar x$, then $(\mathsf{P}_{\bar p})$ admits an exact penalty function at $\bar x$, and for
every $\lambda \ge 0$ the penalized objective
$x \mapsto \varphi(\bar p, x) + \lambda\,\mathrm{exc}(F(\bar p, x); C)$ is convex (with convex real
epigraph and extended-real Jensen inequality). -/
theorem cor_4_6_qcsvi_penalty_function {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y}
    (hQ : IsQCSVI φ F C)
    {pBar : P} {xBar : X} (hxBar : xBar ∈ argminSet φ F C pBar)
    (h_subreg : ∃ β > (0 : ℝ), ∃ r_β > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar r_β,
        Metric.infEDist pBar (SetValuedMap.core (fun p ↦ F p x) C) ≤
          ENNReal.ofReal β * eExcess (F pBar x) C) :
    HasPenaltyFunctionAt (φ pBar) (F pBar) C xBar ∧
      ∀ lam : ℝ, 0 ≤ lam →
        let ψ : X → EReal := fun x ↦
          (φ pBar x : EReal) + ((ENNReal.ofReal lam * eExcess (F pBar x) C : ℝ≥0∞) : EReal)
        Convex ℝ {xr : X × ℝ | ψ xr.1 ≤ (xr.2 : EReal)} ∧
          ∀ x₁ x₂ : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ψ (t • x₁ + (1 - t) • x₂) ≤ (t : EReal) * ψ x₁ + ((1 - t : ℝ) : EReal) * ψ x₂ := by
  obtain ⟨hC0, hCclosed, hCconv, hCcone, hφ_conv, hφ_cont, _, _, hFconc, _, _⟩ :=
    isQCSVI_iff.mp hQ
  have h_calm : IsProblemCalmAt φ F C pBar xBar := cor_4_2_qcsvi_calm hQ hxBar
  obtain ⟨K, U, hU, hKLip⟩ := hφ_conv.locallyLipschitz_of_continuous hφ_cont (pBar, xBar)
  obtain ⟨_, h_lsc, h_lip_p⟩ := rem_4_5_locallyLipschitz_implies_hypotheses ⟨K, U, hU, hKLip⟩
  have hpen : HasPenaltyFunctionAt (φ pBar) (F pBar) C xBar :=
    thm_4_4_penalty_function_exists hCclosed hxBar h_lsc h_lip_p h_subreg h_calm
  have hφ_slice : ConvexOn ℝ Set.univ (φ pBar) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have h := hφ_conv.2 (mem_univ (pBar, x₁)) (mem_univ (pBar, x₂)) ha hb hab
    have hp : a • pBar + b • pBar = pBar := by rw [← add_smul, hab, one_smul]
    simpa [hp] using h
  have hF_slice : IsCConcave (F pBar) C := by
    rw [isCConcave_iff]
    intro x₁ x₂ t ht0 ht1
    have h := (isCConcave_iff.mp hFconc) (pBar, x₁) (pBar, x₂) t ht0 ht1
    have hp : t • pBar + (1 - t) • pBar = pBar := by rw [← add_smul, add_sub_cancel, one_smul]
    simpa [hp] using h
  refine ⟨hpen, fun lam hlam ↦ ?_⟩
  obtain ⟨_, hepi, hjensen⟩ :=
    convex_penalizedObj_of_isCConcave hφ_slice hC0 hCconv hCcone hF_slice hlam
  exact ⟨hepi, hjensen⟩

end QualifiedConvexPenalization

/-! ### Section 4.5: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def section4FanOp₁ : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ

private def section4FanOp₂ : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ

/-- Generator set of a compactly generated multi-valued polyhedral fan on $\mathbb{R} \times
\mathbb{R}$ for Section 4 non-vacuity verification:
$\mathcal{G}_4 := \mathrm{conv}\{(p, x) \mapsto x - p,\ (p, x) \mapsto 2x - p\}$. -/
def section4PolyhedralFanWitness : Set ((ℝ × ℝ) →L[ℝ] ℝ) :=
  convexHull ℝ {section4FanOp₁, section4FanOp₂}

/-- **Section 4 Non-Vacuity Witness on $\mathbb{R}$**: for the nonsmooth convex objective
$\varphi(p, x) = |p| + x$, the genuinely multi-valued polyhedral fan
$F = H_{\mathcal{G}_4}$ (`paramFanMap section4PolyhedralFanWitness`), and the proper cone
$C = [0, \infty)$, all q.c.s.v.i. hypotheses and uniform parameter subregularity hold at
$(\bar p, \bar x) = (0, 0)$, instantiating `cor_4_2_qcsvi_calm`,
`thm_4_4_penalty_function_exists`, and `cor_4_6_qcsvi_penalty_function`, while unpenalized
minimization ($\lambda = 0$) fails around $\bar x = 0$. -/
theorem section4_penalty_witness_real :
    let φ : ℝ → ℝ → ℝ := fun p x ↦ |p| + x
    let F : ℝ → ℝ → Set ℝ := paramFanMap section4PolyhedralFanWitness
    let C : Set ℝ := Ici 0
    (F 0 (-1)).Nontrivial ∧
      (0 : ℝ) ∈ argminSet φ F C 0 ∧
      IsProblemCalmAt φ F C 0 0 ∧
      HasPenaltyFunctionAt (φ 0) (F 0) C 0 ∧
      (∀ r > (0 : ℝ), ∃ x ∈ Metric.closedBall (0 : ℝ) r, φ 0 x < φ 0 0) := by
  intro φ F C
  have hT₁_mem : section4FanOp₁ ∈ section4PolyhedralFanWitness :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hT₂_mem : section4FanOp₂ ∈ section4PolyhedralFanWitness :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl)
  have hGcpt : IsCompact section4PolyhedralFanWitness := by
    rw [section4PolyhedralFanWitness, convexHull_pair, segment_eq_image' ℝ]
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hG_decomp : ∀ T ∈ section4PolyhedralFanWitness,
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ T = a • section4FanOp₁ + b • section4FanOp₂ := by
    intro T hT
    rw [section4PolyhedralFanWitness, convexHull_pair, segment_eq_image' ℝ] at hT
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hT
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t,
      ContinuousLinearMap.ext fun q ↦ ?_⟩
    simp [section4FanOp₁, section4FanOp₂]; ring
  have hnontriv : (F 0 (-1)).Nontrivial := by
    refine ⟨-1, mem_paramFanMap_iff.mpr ⟨section4FanOp₁, hT₁_mem, by simp [section4FanOp₁]⟩,
      -2, mem_paramFanMap_iff.mpr ⟨section4FanOp₂, hT₂_mem, by simp [section4FanOp₂]⟩, by norm_num⟩
  have hC0 : (0 : ℝ) ∈ C := le_rfl
  have hCclosed : IsClosed C := isClosed_Ici
  have hCconv : Convex ℝ C := convex_Ici 0
  have hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C := fun _ ht _ hc ↦ mul_nonneg ht hc
  have hφ_conv : ConvexOn ℝ Set.univ (fun q : ℝ × ℝ ↦ φ q.1 q.2) := by
    refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb _ ↦ ?_⟩
    dsimp [φ]
    have habs : |a * q₁.1 + b * q₂.1| ≤ a * |q₁.1| + b * |q₂.1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  have hφ_cont : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) :=
    continuous_fst.abs.add continuous_snd
  have hCbd : ∀ p : ℝ, ∃ xHat : ℝ, IsCBounded C (F p xHat) :=
    fun p ↦ ⟨0, isCBounded_paramFanMap hGcpt C p 0⟩
  have hFlhc : ∀ p : ℝ, LowerHemicontinuous (F p) :=
    lowerHemicontinuous_paramFanMap_snd section4PolyhedralFanWitness
  have hFconc : IsCConcave (fun q : ℝ × ℝ ↦ F q.1 q.2) C :=
    isCConcave_paramFanMap section4PolyhedralFanWitness hC0
  have hFcusc : ∀ x : ℝ, IsHausdorffCUSC (fun p ↦ F p x) C :=
    isHausdorffCUSC_paramFanMap_fst hGcpt hC0
  let GX : Set (ℝ →L[ℝ] ℝ) :=
    (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T.comp (.inr ℝ ℝ ℝ)) '' section4PolyhedralFanWitness
  have hGX_coeff : ∀ Λ ∈ GX, ∃ c : ℝ, 1 ≤ c ∧ Λ = c • ContinuousLinearMap.id ℝ ℝ := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hG_decomp T hT
    refine ⟨a + 2 * b, by linarith, ContinuousLinearMap.ext fun x ↦ ?_⟩
    simp [section4FanOp₁, section4FanOp₂]; ring
  have hsub_ball : Metric.closedBall (1 : ℝ) (1 / 2) ⊆ ⋂ Λ ∈ GX, Λ ⁻¹' C := by
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    have hy_pos : (0 : ℝ) ≤ y := by linarith [(abs_le.mp hy).1]
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro Λ hΛ
    obtain ⟨c, hc1, rfl⟩ := hGX_coeff Λ hΛ
    change 0 ≤ c * y
    exact mul_nonneg (by linarith) hy_pos
  have hsur_GX : 0 < ⨅ Λ ∈ GX, exactSurjectionBound Λ := by
    have hge1 : (1 : ℝ≥0∞) ≤ ⨅ Λ ∈ GX, exactSurjectionBound Λ := by
      refine le_iInf₂ fun Λ hΛ ↦ ?_
      obtain ⟨c, hc1, rfl⟩ := hGX_coeff Λ hΛ
      have hc_pos : 0 < c := by linarith
      have hsub_c : Metric.closedBall (0 : ℝ) 1 ⊆
          (c • ContinuousLinearMap.id ℝ ℝ) '' Metric.closedBall (0 : ℝ) 1 := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
        refine ⟨y / c, ?_, by simp [mul_div_cancel₀ y hc_pos.ne']⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos hc_pos, div_le_one hc_pos]
        exact hy.trans hc1
      simpa using ofReal_le_exactSurjectionBound zero_lt_one hsub_c
    exact zero_lt_one.trans_le hge1
  have hinc : 1 < problemCIncreaseInf F C := by
    have hge := problemCIncreaseInf_paramFanMap_ge (G := section4PolyhedralFanWitness) hCcone
      (by simp : ‖(1 : ℝ)‖ = 1) (by norm_num : (0 : ℝ) < 1 / 2) hsub_ball hsur_GX
    have hpos : 0 < (⨅ Λ ∈ GX, exactSurjectionBound Λ) * ENNReal.ofReal (1 / 2) :=
      ENNReal.mul_pos hsur_GX.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne').trans_le hge
  have hxBar : (0 : ℝ) ∈ argminSet φ F C 0 := by
    rw [mem_argminSet_iff_forall_le]
    refine ⟨mem_feasibleRegion_iff.mpr ?_, fun x hx ↦ ?_⟩
    · intro y hy
      obtain ⟨T, hT, rfl⟩ := mem_paramFanMap_iff.mp hy
      obtain ⟨a, b, _, _, _, rfl⟩ := hG_decomp T hT
      simp [section4FanOp₁, section4FanOp₂, C]
    · have hmem1 : x ∈ F 0 x :=
        mem_paramFanMap_iff.mpr ⟨section4FanOp₁, hT₁_mem, by simp [section4FanOp₁]⟩
      have hx0 : 0 ≤ x := (mem_feasibleRegion_iff.mp hx) hmem1
      simp [φ, hx0]
  have h_subreg : ∃ β > (0 : ℝ), ∃ r_β > (0 : ℝ),
      ∀ x ∈ Metric.closedBall (0 : ℝ) r_β,
        Metric.infEDist (0 : ℝ) (SetValuedMap.core (fun p ↦ F p x) C) ≤
          ENNReal.ofReal β * eExcess (F 0 x) C := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    rcases le_or_gt 0 x with hx0 | hx_neg
    · have h0_core : (0 : ℝ) ∈ SetValuedMap.core (fun p ↦ F p x) C := by
        rw [SetValuedMap.mem_core_iff]
        intro y hy
        obtain ⟨T, hT, rfl⟩ := mem_paramFanMap_iff.mp hy
        obtain ⟨a, b, ha, hb, _, rfl⟩ := hG_decomp T hT
        simp only [add_apply, smul_apply, section4FanOp₁, section4FanOp₂, sub_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, C, mem_Ici,
          sub_zero]
        nlinarith
      simp [Metric.infEDist_zero_of_mem h0_core]
    · have h2x_core : 2 * x ∈ SetValuedMap.core (fun p ↦ F p x) C := by
        rw [SetValuedMap.mem_core_iff]
        intro y hy
        obtain ⟨T, hT, rfl⟩ := mem_paramFanMap_iff.mp hy
        obtain ⟨a, b, ha, hb, _, rfl⟩ := hG_decomp T hT
        simp only [add_apply, smul_apply, section4FanOp₁, section4FanOp₂, sub_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, C, mem_Ici]
        nlinarith
      have h2x_F : 2 * x ∈ F 0 x :=
        mem_paramFanMap_iff.mpr ⟨section4FanOp₂, hT₂_mem, by simp [section4FanOp₂]⟩
      calc
        Metric.infEDist (0 : ℝ) (SetValuedMap.core (fun p ↦ F p x) C)
          ≤ edist (0 : ℝ) (2 * x) := Metric.infEDist_le_edist_of_mem h2x_core
        _ = ENNReal.ofReal (-2 * x) := by
            rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_neg (by linarith)]
            ring_nf
        _ ≤ Metric.infEDist (2 * x) C := by
            rw [Metric.le_infEDist]
            intro c hc
            have hc0 : 0 ≤ c := hc
            rw [edist_dist, Real.dist_eq, abs_of_nonpos (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ eExcess (F 0 x) C := infEDist_le_eExcess h2x_F
  have hQ : IsQCSVI φ F C := isQCSVI_iff.mpr
    ⟨hC0, hCclosed, hCconv, hCcone, hφ_conv, hφ_cont, hCbd, hFlhc, hFconc, hFcusc, hinc⟩
  have hcalm := cor_4_2_qcsvi_calm hQ hxBar
  have hcor46 := cor_4_6_qcsvi_penalty_function hQ hxBar h_subreg
  refine ⟨hnontriv, hxBar, hcalm, hcor46.1, fun r hr ↦ ⟨-r, ?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr]
  · simp [φ, hr]

/-- **Section 4 Non-Vacuity Witness on Arbitrary Nontrivial Real Banach Spaces**: on every
nontrivial real Banach space $E$, choosing a unit vector $v_0 \in E$ and continuous linear
functional $\ell \in E^*$ with $\|\ell\| = 1 = \ell(v_0)$, the problem
$\min_{\ell(x) - \ell(p) \ge 0} (\|p\| + \ell(x))$ satisfies all hypotheses of
`cor_4_2_qcsvi_calm`, `thm_4_4_penalty_function_exists`, and `cor_4_6_qcsvi_penalty_function` at
$(\bar p, \bar x) = (0, 0)$. -/
theorem section4_penalty_witness_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (φ : E → E → ℝ) (F : E → E → Set ℝ),
      (0 : E) ∈ argminSet φ F (Ici (0 : ℝ)) 0 ∧
        IsProblemCalmAt φ F (Ici (0 : ℝ)) 0 0 ∧
        HasPenaltyFunctionAt (φ 0) (F 0) (Ici (0 : ℝ)) 0 := by
  obtain ⟨w, hw⟩ := exists_norm_ne_zero E
  let v₀ : E := ‖w‖⁻¹ • w
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hw]
  obtain ⟨ℓ, hℓ_norm, hℓ_v₀⟩ := exists_dual_vector ℝ v₀ (by rw [hv₀_norm]; exact one_ne_zero)
  simp only [hv₀_norm, map_one] at hℓ_v₀
  let T : (E × E) →L[ℝ] ℝ := ℓ.comp (.snd ℝ E E) - ℓ.comp (.fst ℝ E E)
  let φ : E → E → ℝ := fun p x ↦ ‖p‖ + ℓ x
  let F : E → E → Set ℝ := paramFanMap {T}
  let C : Set ℝ := Ici 0
  have hC0 : (0 : ℝ) ∈ C := le_rfl
  have hCclosed : IsClosed C := isClosed_Ici
  have hCconv : Convex ℝ C := convex_Ici 0
  have hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C := fun _ ht _ hc ↦ mul_nonneg ht hc
  have hφ_conv : ConvexOn ℝ Set.univ (fun q : E × E ↦ φ q.1 q.2) := by
    refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb _ ↦ ?_⟩
    dsimp [φ]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hnorm : ‖a • q₁.1 + b • q₂.1‖ ≤ a * ‖q₁.1‖ + b * ‖q₂.1‖ :=
      (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    linarith
  have hφ_cont : Continuous (fun q : E × E ↦ φ q.1 q.2) :=
    continuous_fst.norm.add (ℓ.continuous.comp continuous_snd)
  have hGcpt : IsCompact ({T} : Set ((E × E) →L[ℝ] ℝ)) := isCompact_singleton
  have hCbd : ∀ p : E, ∃ xHat : E, IsCBounded C (F p xHat) :=
    fun p ↦ ⟨0, isCBounded_paramFanMap hGcpt C p 0⟩
  have hFlhc : ∀ p : E, LowerHemicontinuous (F p) := lowerHemicontinuous_paramFanMap_snd {T}
  have hFconc : IsCConcave (fun q : E × E ↦ F q.1 q.2) C := isCConcave_paramFanMap {T} hC0
  have hFcusc : ∀ x : E, IsHausdorffCUSC (fun p ↦ F p x) C :=
    isHausdorffCUSC_paramFanMap_fst hGcpt hC0
  have hTinr : T.comp (.inr ℝ E E) = ℓ := ContinuousLinearMap.ext fun x ↦ by simp [T]
  have hsub_ball : Metric.closedBall v₀ (1 / 2) ⊆
      ⋂ Λ ∈ (fun S : (E × E) →L[ℝ] ℝ ↦ S.comp (.inr ℝ E E)) '' ({T} : Set _), Λ ⁻¹' C := by
    intro u hu
    simp only [Set.image_singleton, Set.mem_iInter, Set.mem_singleton_iff, forall_eq, hTinr,
      Set.mem_preimage, C, mem_Ici]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hdiff : |ℓ (u - v₀)| ≤ 1 / 2 :=
      (ℓ.le_opNorm (u - v₀)).trans (by rw [hℓ_norm, one_mul]; exact hu)
    have hsplit : ℓ u = 1 + ℓ (u - v₀) := by rw [map_sub, hℓ_v₀]; ring
    linarith [(abs_le.mp hdiff).1]
  have hsur_ℓ : 0 < ⨅ Λ ∈ (fun S : (E × E) →L[ℝ] ℝ ↦ S.comp (.inr ℝ E E)) '' ({T} : Set _),
      exactSurjectionBound Λ := by
    simp only [Set.image_singleton, iInf_singleton, hTinr]
    have h1 : (1 : ℝ≥0∞) ≤ exactSurjectionBound ℓ := by
      have hsub1 : Metric.closedBall (0 : ℝ) 1 ⊆ ℓ '' Metric.closedBall (0 : E) 1 := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
        refine ⟨y • v₀, ?_, by simp [hℓ_v₀]⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one]
        exact hy
      simpa using ofReal_le_exactSurjectionBound zero_lt_one hsub1
    exact zero_lt_one.trans_le h1
  have hinc : 1 < problemCIncreaseInf F C := by
    have hge := problemCIncreaseInf_paramFanMap_ge (G := {T}) hCcone hv₀_norm
      (by norm_num : (0 : ℝ) < 1 / 2) hsub_ball hsur_ℓ
    have hpos : 0 < (⨅ Λ ∈ (fun S : (E × E) →L[ℝ] ℝ ↦ S.comp (.inr ℝ E E)) '' ({T} : Set _),
        exactSurjectionBound Λ) * ENNReal.ofReal (1 / 2) :=
      ENNReal.mul_pos hsur_ℓ.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne').trans_le hge
  have hxBar : (0 : E) ∈ argminSet φ F C 0 := by
    rw [mem_argminSet_iff_forall_le]
    refine ⟨mem_feasibleRegion_iff.mpr ?_, fun x hx ↦ ?_⟩
    · intro y hy
      obtain ⟨_, rfl, rfl⟩ := mem_paramFanMap_iff.mp hy
      simp [T, C]
    · have hx0 : 0 ≤ ℓ x :=
        (mem_feasibleRegion_iff.mp hx) (mem_paramFanMap_iff.mpr ⟨T, rfl, by simp [T]⟩)
      simp [φ, hx0]
  have h_subreg : ∃ β > (0 : ℝ), ∃ r_β > (0 : ℝ),
      ∀ x ∈ Metric.closedBall (0 : E) r_β,
        Metric.infEDist (0 : E) (SetValuedMap.core (fun p ↦ F p x) C) ≤
          ENNReal.ofReal β * eExcess (F 0 x) C := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    rcases le_or_gt 0 (ℓ x) with hx0 | hx_neg
    · have h0_core : (0 : E) ∈ SetValuedMap.core (fun p ↦ F p x) C := by
        rw [SetValuedMap.mem_core_iff]
        intro y hy
        obtain ⟨_, rfl, rfl⟩ := mem_paramFanMap_iff.mp hy
        simpa [T, C] using hx0
      simp [Metric.infEDist_zero_of_mem h0_core]
    · let px : E := (ℓ x) • v₀
      have hpx_core : px ∈ SetValuedMap.core (fun p ↦ F p x) C := by
        rw [SetValuedMap.mem_core_iff]
        intro y hy
        obtain ⟨_, rfl, rfl⟩ := mem_paramFanMap_iff.mp hy
        simp [px, T, hℓ_v₀, C]
      have hx_F : ℓ x ∈ F 0 x := mem_paramFanMap_iff.mpr ⟨T, rfl, by simp [T]⟩
      calc
        Metric.infEDist (0 : E) (SetValuedMap.core (fun p ↦ F p x) C)
          ≤ edist (0 : E) px := Metric.infEDist_le_edist_of_mem hpx_core
        _ = ENNReal.ofReal (-ℓ x) := by
            rw [edist_dist, dist_zero_left, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one,
              abs_of_neg hx_neg]
        _ ≤ Metric.infEDist (ℓ x) C := by
            rw [Metric.le_infEDist]
            intro c hc
            have hc0 : 0 ≤ c := hc
            rw [edist_dist, Real.dist_eq, abs_of_nonpos (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ eExcess (F 0 x) C := infEDist_le_eExcess hx_F
  have hQ : IsQCSVI φ F C := isQCSVI_iff.mpr
    ⟨hC0, hCclosed, hCconv, hCcone, hφ_conv, hφ_cont, hCbd, hFlhc, hFconc, hFcusc, hinc⟩
  refine ⟨φ, F, hxBar, cor_4_2_qcsvi_calm hQ hxBar,
    (cor_4_6_qcsvi_penalty_function hQ hxBar h_subreg).1⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_04155
