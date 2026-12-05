module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.ModelCalculus

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Nonconvex Descent, Iterate Feasibility, and Multiplier Boundedness

Formalizes the single-step composite objective decrease, subproblem feasibility inclusion,
iterate feasibility, sublevel boundedness, finite step-length variation, and Lagrange multiplier
boundedness under Mangasarian–Fromovitz constraint qualification for the Moving Higher-Order
Taylor Approximations (MTA) method in Yassine Nabou and Ion Necoara, *Moving higher-order Taylor
approximations method for smooth constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.mta_descent_step`,
  `Papers.arxiv_2402_15022.compositeObj_le_sub_of_isMTADescent`
- `Papers.arxiv_2402_15022.mtaSubproblemFeasibleSet_subset_feasibleSet`,
  `Papers.arxiv_2402_15022.mem_feasibleSet_of_approxKKT_step`
- `Papers.arxiv_2402_15022.tendsto_step_norm_zero_of_summable_pow`,
  `Papers.arxiv_2402_15022.tendsto_step_norm_zero_of_summable`
- `Papers.arxiv_2402_15022.mta_iterates_feasible_bounded`,
  `Papers.arxiv_2402_15022.mta_summable_step_pow_of_lt`,
  `Papers.arxiv_2402_15022.mta_iterates_feasible_bounded_summable`
- `Papers.arxiv_2402_15022.mta_multipliers_bounded`,
  `Papers.arxiv_2402_15022.mta_multipliers_bounded_of_descent`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Lemma 4.1 (`\label{th:1}`, lines 390–435): `mta_descent_step`,
  `compositeObj_le_sub_of_isMTADescent`, `mtaSubproblemFeasibleSet_subset_feasibleSet`,
  `mem_feasibleSet_of_approxKKT_step`, `tendsto_step_norm_zero_of_summable`,
  `mta_iterates_feasible_bounded`, `mta_iterates_feasible_bounded_summable`.
- Lemma 4.2 (`\label{lem:3}`, lines 440–473): `mta_multipliers_bounded`,
  `mta_multipliers_bounded_of_descent`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Auxiliary Telescoping, Epigraph, and Bounded-Ball Lower-Bound Lemmas -/

private lemma sum_range_sub_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t - f (t + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma summable_of_mul_le_sub_succ (a : ℕ → ℝ) {f : ℕ → ℝ} {c F_inf : ℝ} (hc : 0 < c)
    (ha : ∀ k, 0 ≤ a k) (hf : ∀ k, F_inf ≤ f k) (hle : ∀ k, c * a k ≤ f k - f (k + 1)) :
    Summable a := by
  refine summable_of_sum_range_le ha (c := (f 0 - F_inf) / c) fun N ↦ ?_
  rw [le_div_iff₀ hc, mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun k _ ↦ hle k).trans
    ((sum_range_sub_succ f N).le.trans (sub_le_sub_left (hf N) _))

/-- Compactness of the convex subdifferential image of a finite-valued convex function `h : E → ℝ`
over a closed ball in a finite-dimensional real inner product space. -/
theorem isCompact_subgradientImage_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (D : ℝ) :
    IsCompact (TauCeti.subgradientImage (innerₗ E) (fun z ↦ (h z : EReal))
      (Metric.closedBall (0 : E) D)) := by
  have hepi : Convex ℝ {p : E × ℝ | (h p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hh_conv
  refine TauCeti.isCompact_subgradientImage hepi
    (fun _ ↦ EReal.coe_ne_bot _) (isCompact_closedBall 0 D) ?_
  have huniv : {x : E | (h x : EReal) ≠ ⊤} = Set.univ := Set.ext fun _ ↦ by simp
  rw [huniv, interior_univ]
  exact Set.subset_univ _

/-- Any composite objective `compositeObj F₀ h` with `C^p` smooth part `F₀` having `L_p`-Lipschitz
`p`-th derivative (`p ≥ 1`, `L_p > 0`) and convex continuous nonsmooth part `h` is bounded below on
every closed ball `{y : E | ‖y‖ ≤ D}` (`D > 0`). -/
theorem exists_lower_bound_compositeObj_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F₀ h : E → ℝ} {p : ℕ} {L_p D : ℝ} (hp : 1 ≤ p) (hLp : 0 < L_p)
    (hD : 0 < D) (hF₀_cd : ContDiff ℝ p F₀)
    (hF₀_lip : Optimization.HasLipschitzIteratedFDeriv F₀ p L_p)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h) :
    ∃ B : ℝ, ∀ y : E, ‖y‖ ≤ D → B ≤ compositeObj F₀ h y := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := (0 : E))) 1 zero_lt_one
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hr_lt : r < δ := half_lt_self hδ_pos
  let a : ℝ := D / (D + r)
  let b : ℝ := r / (D + r)
  have hDr_pos : 0 < D + r := add_pos hD hr_pos
  have ha_pos : 0 < a := div_pos hD hDr_pos
  have hb_pos : 0 < b := div_pos hr_pos hDr_pos
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self hDr_pos.ne']
  let Bh : ℝ := (h 0 - a * (h 0 + 1)) / b
  let BF₀ : ℝ := F₀ 0 -
    (∑ i ∈ Finset.Icc 1 p, (1 / (i.factorial : ℝ)) * (‖iteratedFDeriv ℝ i F₀ 0‖ * D ^ i)) -
    (L_p / ((p + 1).factorial : ℝ)) * D ^ (p + 1)
  refine ⟨BF₀ + Bh, fun y hy ↦ ?_⟩
  have hF₀_lb : BF₀ ≤ F₀ y := by
    have htay := hF₀_lip.hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hp hF₀_cd 0 y
    have h1 : Optimization.highOrderTaylorPoly F₀ p 0 y -
        (L_p / ((p + 1).factorial : ℝ)) * ‖y - 0‖ ^ (p + 1) ≤ F₀ y := by
      linarith [(abs_le.mp htay).1]
    rw [sub_zero] at h1
    have hpow_le : (L_p / ((p + 1).factorial : ℝ)) * ‖y‖ ^ (p + 1) ≤
        (L_p / ((p + 1).factorial : ℝ)) * D ^ (p + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy (p + 1)) (by positivity)
    have hpoly_lb : F₀ 0 -
        (∑ i ∈ Finset.Icc 1 p, (1 / (i.factorial : ℝ)) * (‖iteratedFDeriv ℝ i F₀ 0‖ * D ^ i)) ≤
        Optimization.highOrderTaylorPoly F₀ p 0 y := by
      rw [Optimization.highOrderTaylorPoly_def]
      have hsum_lb : -(∑ i ∈ Finset.Icc 1 p,
            (1 / (i.factorial : ℝ)) * (‖iteratedFDeriv ℝ i F₀ 0‖ * D ^ i)) ≤
          ∑ i ∈ Finset.Icc 1 p,
            (1 / (i.factorial : ℝ)) * Optimization.iteratedDirectionalDeriv F₀ i 0 (y - 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Optimization.iteratedDirectionalDeriv_def, sub_zero]
        have hop : ‖iteratedFDeriv ℝ i F₀ 0 (fun _ : Fin i ↦ y)‖ ≤
            ‖iteratedFDeriv ℝ i F₀ 0‖ * D ^ i := by
          calc ‖iteratedFDeriv ℝ i F₀ 0 (fun _ : Fin i ↦ y)‖
              ≤ ‖iteratedFDeriv ℝ i F₀ 0‖ * ∏ _ : Fin i, ‖y‖ :=
                (iteratedFDeriv ℝ i F₀ 0).le_opNorm _
            _ = ‖iteratedFDeriv ℝ i F₀ 0‖ * ‖y‖ ^ i := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ‖iteratedFDeriv ℝ i F₀ 0‖ * D ^ i :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy i) (norm_nonneg _)
        rw [Real.norm_eq_abs] at hop
        have hval_lb : -(‖iteratedFDeriv ℝ i F₀ 0‖ * D ^ i) ≤
            iteratedFDeriv ℝ i F₀ 0 (fun _ : Fin i ↦ y) := by linarith [(abs_le.mp hop).1]
        have hc_nn : 0 ≤ (1 / (i.factorial : ℝ)) := by positivity
        nlinarith
      linarith
    dsimp only [BF₀]; linarith
  have hh_lb : Bh ≤ h y := by
    let z : E := -(r / D) • y
    have hz_norm : ‖z‖ ≤ r := by
      dsimp only [z]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hr_pos.le hD.le)]
      exact (mul_le_mul_of_nonneg_left hy (div_nonneg hr_pos.le hD.le)).trans_eq
        (div_mul_cancel₀ r hD.ne')
    have hz_ub : h z ≤ h 0 + 1 := by
      have hdist : dist z 0 < δ := by rw [dist_zero_right]; exact hz_norm.trans_lt hr_lt
      have hd := hδ hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hcomb : a • z + b • y = 0 := by
      dsimp only [a, b, z]
      rw [neg_smul, smul_neg, smul_smul, ← neg_smul, ← add_smul]
      have hcoeff : -(D / (D + r) * (r / D)) + r / (D + r) = 0 := by
        field_simp [hD.ne', hDr_pos.ne']; ring
      rw [hcoeff, zero_smul]
    have hconv := hh_conv.2 (Set.mem_univ z) (Set.mem_univ y) ha_pos.le hb_pos.le hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ hb_pos]; nlinarith
  rw [compositeObj_apply]; linarith

/-! ### 2. Single-Step Descent, Subproblem Inclusion, and Step-Length Vanishing -/

section SingleStepAndInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step composite objective decrease under the moving Taylor model descent condition:
`((M_p - L_p) / (p + 1)!) * ‖x_next - x_curr‖^(p + 1) + (M / (q + 1)!) * ‖x_next - x_curr‖^(q + 1)`
is bounded above by `compositeObj F₀ h x_curr - compositeObj F₀ h x_next`. -/
theorem mta_descent_step {F₀ h : E → ℝ} {p q : ℕ} (hp : 1 ≤ p) {L_p M_p M : ℝ}
    (hF₀_cd : ContDiff ℝ p F₀)
    (hF₀_lip : Optimization.HasLipschitzIteratedFDeriv F₀ p L_p)
    {x_curr x_next : E}
    (hdesc : IsMTADescent F₀ h p q M_p M x_curr x_next) :
    ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) ≤
      compositeObj F₀ h x_curr - compositeObj F₀ h x_next := by
  have htay := hF₀_lip.hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hp hF₀_cd
    x_curr x_next
  have h1 : F₀ x_next - Optimization.highOrderTaylorPoly F₀ p x_curr x_next ≤
      (L_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) := (abs_le.mp htay).2
  rw [isMTADescent_iff, mtaObjModel_def, compositeObj_apply] at hdesc
  rw [compositeObj_apply, compositeObj_apply, sub_div]
  linarith

/-- Equivalent upper-bound form of single-step composite objective decrease under
`IsMTADescent`. -/
theorem compositeObj_le_sub_of_isMTADescent {F₀ h : E → ℝ} {p q : ℕ} (hp : 1 ≤ p)
    {L_p M_p M : ℝ} (hF₀_cd : ContDiff ℝ p F₀)
    (hF₀_lip : Optimization.HasLipschitzIteratedFDeriv F₀ p L_p)
    {x_curr x_next : E}
    (hdesc : IsMTADescent F₀ h p q M_p M x_curr x_next) :
    compositeObj F₀ h x_next ≤
      compositeObj F₀ h x_curr -
        (((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
          (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) := by
  linarith [mta_descent_step hp hF₀_cd hF₀_lip hdesc]

/-- If `L_q i ≤ M_q i` for every constraint index `i`, then the regularized Taylor subproblem
feasible set centered at any `x : E` is contained in `feasibleSet F`. -/
theorem mtaSubproblemFeasibleSet_subset_feasibleSet {m : ℕ} {F : Fin m → E → ℝ} {q : ℕ}
    (hq : 1 ≤ q) {L_q M_q : Fin m → ℝ}
    (hF_cd : ∀ i, ContDiff ℝ q (F i))
    (hF_lip : ∀ i, Optimization.HasLipschitzIteratedFDeriv (F i) q (L_q i))
    (hMq : ∀ i, L_q i ≤ M_q i) (x : E) :
    mtaSubproblemFeasibleSet F q M_q x ⊆ feasibleSet F := by
  intro y hy
  rw [mem_mtaSubproblemFeasibleSet_iff] at hy
  rw [mem_feasibleSet_iff]
  intro i
  have htay := (hF_lip i).hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hq
    (hF_cd i) x y
  have h1 : F i y - Optimization.highOrderTaylorPoly (F i) q x y ≤
      (L_q i / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) := (abs_le.mp htay).2
  have h2 : (L_q i / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) ≤
      (M_q i / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) := by
    gcongr
    exact hMq i
  have h3 : mtaConModel (F i) q (M_q i) y x ≤ 0 := hy i
  rw [mtaConModel_def] at h3
  linarith

/-- Single-step primal feasibility preservation from the dynamic model constraint violation bound
when `L_q i + η₃ ≤ M_q i` for every constraint index `i`. -/
theorem mem_feasibleSet_of_approxKKT_step {m : ℕ} {F : Fin m → E → ℝ} {q : ℕ} (hq : 1 ≤ q)
    {L_q M_q : Fin m → ℝ} {η₃ : ℝ}
    (hF_cd : ∀ i, ContDiff ℝ q (F i))
    (hF_lip : ∀ i, Optimization.HasLipschitzIteratedFDeriv (F i) q (L_q i))
    (hMq : ∀ i, L_q i + η₃ ≤ M_q i) {x_curr x_next : E}
    (hfeas_tol : ∀ i : Fin m, max 0 (mtaConModel (F i) q (M_q i) x_next x_curr) ≤
      (η₃ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) :
    x_next ∈ feasibleSet F := by
  rw [mem_feasibleSet_iff]
  intro i
  have htay := (hF_lip i).hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hq
    (hF_cd i) x_curr x_next
  have h1 : F i x_next - Optimization.highOrderTaylorPoly (F i) q x_curr x_next ≤
      (L_q i / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := (abs_le.mp htay).2
  have h2 : mtaConModel (F i) q (M_q i) x_next x_curr ≤
      (η₃ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) :=
    (le_max_right 0 _).trans (hfeas_tol i)
  rw [mtaConModel_def] at h2
  have h3 : ((L_q i + η₃) / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) ≤
      (M_q i / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by
    gcongr
    exact hMq i
  rw [add_div, add_mul] at h3
  linarith

omit [NormedSpace ℝ E] in
/-- If `∑_k ‖x (k + 1) - x k‖ ^ r < ∞`, then `‖x (k + 1) - x k‖ → 0` as `k → ∞`. -/
theorem tendsto_step_norm_zero_of_summable_pow {x : ℕ → E} {r : ℕ}
    (hsummable : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ r)) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hr0 : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ r) atTop (𝓝 0) := hsummable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hr0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hr0 (ε ^ r) (pow_pos hε r)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hge
  push Not at hge
  have hpow : ε ^ r ≤ ‖x (k + 1) - x k‖ ^ r := pow_le_pow_left₀ hε.le hge r
  linarith

omit [NormedSpace ℝ E] in
/-- If `∑_k (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1)) < ∞`, then
`‖x (k + 1) - x k‖ → 0` as `k → ∞`. -/
theorem tendsto_step_norm_zero_of_summable {x : ℕ → E} {p q : ℕ}
    (hsummable : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1))) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  tendsto_step_norm_zero_of_summable_pow
    (Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (fun _ ↦ le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)) hsummable)

end SingleStepAndInclusion

/-! ### 3. Iterate Feasibility, Boundedness, Variation Summability, and Multiplier Boundedness -/

section IteratesAndMultipliers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along any moving Taylor iterate sequence `(x k)` with `x 0 ∈ feasibleSet F`, `L_p ≤ M_p`,
`0 ≤ M`, `0 ≤ η₃`, and `L_q i + η₃ ≤ M_q i`, every subproblem feasible set is nonempty and
contained in `feasibleSet F`, every iterate is feasible and belongs to `sublevelSet F₀ h F (x 0)`,
the composite objective values are antitone and converge to a finite lower bound `F_inf`, and
`Set.range x` is bounded. -/
theorem mta_iterates_feasible_bounded {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hx0 : x 0 ∈ feasibleSet F)
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hη₃ : 0 ≤ η₃)
    (hMq : ∀ i, L_q i + η₃ ≤ M_q i)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    (∀ k, (mtaSubproblemFeasibleSet F q M_q (x k)).Nonempty ∧
      mtaSubproblemFeasibleSet F q M_q (x k) ⊆ feasibleSet F) ∧
    (∀ k, x k ∈ feasibleSet F) ∧
    (∀ k, x k ∈ sublevelSet F₀ h F (x 0)) ∧
    Antitone (fun k ↦ compositeObj F₀ h (x k)) ∧
    Bornology.IsBounded (Set.range x) ∧
    (∃ D > 0, ∀ k, ‖x k‖ ≤ D) ∧
    (∃ F_inf : ℝ, Tendsto (fun k ↦ compositeObj F₀ h (x k)) atTop (𝓝 F_inf) ∧
      ∀ k, F_inf ≤ compositeObj F₀ h (x k)) := by
  rcases hasSmoothData_iff.mp hsmooth with
    ⟨hp, hq, hLp_pos, _, hF₀_cd, hF₀_lip, hF_cd, hF_lip, hh_conv, hh_cont⟩
  have hstep : ∀ k,
      ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
      compositeObj F₀ h (x k) - compositeObj F₀ h (x (k + 1)) := fun k ↦
    mta_descent_step hp hF₀_cd hF₀_lip (hdesc k)
  have hanti : Antitone (fun k ↦ compositeObj F₀ h (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hnn : 0 ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) := by
      have h1 : 0 ≤ M_p - L_p := sub_nonneg.mpr hMp
      positivity
    linarith [hstep k]
  have hfeas : ∀ k, x k ∈ feasibleSet F := fun k ↦ by
    cases k with
    | zero => exact hx0
    | succ k =>
      exact mem_feasibleSet_of_approxKKT_step hq hF_cd hF_lip hMq
        (isMTAApproxKKT_iff.mp (hakkt k)).2.2.2.2
  have hsublevel : ∀ k, x k ∈ sublevelSet F₀ h F (x 0) := fun k ↦
    mem_sublevelSet_iff.mpr ⟨hfeas k, hanti (Nat.zero_le k)⟩
  have hsub_nonempty : ∀ k, (mtaSubproblemFeasibleSet F q M_q (x k)).Nonempty ∧
      mtaSubproblemFeasibleSet F q M_q (x k) ⊆ feasibleSet F := fun k ↦
    ⟨⟨x k, mem_mtaSubproblemFeasibleSet_iff.mpr fun i ↦ by
        rw [mtaConModel_self]
        exact mem_feasibleSet_iff.mp (hfeas k) i⟩,
      mtaSubproblemFeasibleSet_subset_feasibleSet hq hF_cd hF_lip
        (fun i ↦ by linarith [hMq i]) (x k)⟩
  have hbdd_sub : Bornology.IsBounded (sublevelSet F₀ h F (x 0)) :=
    (hasFeasibleBoundedSublevels_iff.mp hsub).2 (x 0) hx0
  have hbdd_range : Bornology.IsBounded (Set.range x) :=
    hbdd_sub.subset (by rintro _ ⟨k, rfl⟩; exact hsublevel k)
  obtain ⟨R, hR⟩ := hbdd_range.subset_closedBall (0 : E)
  let D : ℝ := max R 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hD_bound : ∀ k, ‖x k‖ ≤ D := fun k ↦ by
    have hmem : x k ∈ Metric.closedBall (0 : E) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  obtain ⟨B, hB⟩ := exists_lower_bound_compositeObj_on_ball hp hLp_pos hD_pos hF₀_cd hF₀_lip
    hh_conv hh_cont
  have hbdd_below : BddBelow (Set.range (fun k ↦ compositeObj F₀ h (x k))) :=
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hB (x k) (hD_bound k)⟩
  let F_inf : ℝ := ⨅ k, compositeObj F₀ h (x k)
  have htend : Tendsto (fun k ↦ compositeObj F₀ h (x k)) atTop (𝓝 F_inf) :=
    tendsto_atTop_ciInf hanti hbdd_below
  have hFinf_le : ∀ k, F_inf ≤ compositeObj F₀ h (x k) := fun k ↦ ciInf_le hbdd_below k
  exact ⟨hsub_nonempty, hfeas, hsublevel, hanti, hbdd_range, ⟨D, hD_pos, hD_bound⟩,
    ⟨F_inf, htend, hFinf_le⟩⟩

/-- When `L_p < M_p` and `0 ≤ M`, the `(p + 1)`-st power step-length series
`∑_k ‖x (k + 1) - x k‖ ^ (p + 1)` is summable along any moving Taylor iterate sequence. -/
theorem mta_summable_step_pow_of_lt {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hx0 : x 0 ∈ feasibleSet F)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₃ : 0 ≤ η₃)
    (hMq : ∀ i, L_q i + η₃ ≤ M_q i)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (p + 1)) := by
  obtain ⟨_, _, _, _, _, _, ⟨F_inf, _, hFinf_le⟩⟩ :=
    mta_iterates_feasible_bounded hsmooth hsub hx0 hMp.le hM hη₃ hMq hdesc hakkt
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, _, _, _, hF₀_cd, hF₀_lip, _, _, _, _⟩
  let c : ℝ := (M_p - L_p) / ((p + 1).factorial : ℝ)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hMp) (by positivity)
  refine summable_of_mul_le_sub_succ (fun k ↦ ‖x (k + 1) - x k‖ ^ (p + 1)) hc_pos
    (fun _ ↦ by positivity) hFinf_le fun k ↦ ?_
  have hstep := mta_descent_step hp hF₀_cd hF₀_lip (hdesc k)
  have hM_nn : 0 ≤ (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) := by positivity
  dsimp only [c]; linarith

/-- Under `L_p < M_p`, `0 < M`, `0 ≤ η₃`, and `L_q i + η₃ ≤ M_q i`, the moving Taylor iterates
are feasible, remain in `sublevelSet F₀ h F (x 0)`, form a bounded sequence with antitone
convergent objective values, and have summable `(q + 1)`-st and `(p + 1)`-st step-norm powers. -/
theorem mta_iterates_feasible_bounded_summable {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hx0 : x 0 ∈ feasibleSet F)
    (hMp : L_p < M_p) (hM : 0 < M) (hη₃ : 0 ≤ η₃)
    (hMq : ∀ i, L_q i + η₃ ≤ M_q i)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    (∀ k, (mtaSubproblemFeasibleSet F q M_q (x k)).Nonempty ∧
      mtaSubproblemFeasibleSet F q M_q (x k) ⊆ feasibleSet F) ∧
    (∀ k, x k ∈ feasibleSet F) ∧
    (∀ k, x k ∈ sublevelSet F₀ h F (x 0)) ∧
    Antitone (fun k ↦ compositeObj F₀ h (x k)) ∧
    Bornology.IsBounded (Set.range x) ∧
    (∃ D > 0, ∀ k, ‖x k‖ ≤ D) ∧
    (∃ F_inf : ℝ, Tendsto (fun k ↦ compositeObj F₀ h (x k)) atTop (𝓝 F_inf) ∧
      ∀ k, F_inf ≤ compositeObj F₀ h (x k)) ∧
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1)) := by
  obtain ⟨hsub_ne, hfeas, hsublvl, hanti, hbdd_range, hD, ⟨F_inf, htend, hFinf_le⟩⟩ :=
    mta_iterates_feasible_bounded hsmooth hsub hx0 hMp.le hM.le hη₃ hMq hdesc hakkt
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, _, _, _, hF₀_cd, hF₀_lip, _, _, _, _⟩
  let c : ℝ := min ((M_p - L_p) / ((p + 1).factorial : ℝ)) (M / ((q + 1).factorial : ℝ))
  have hc_pos : 0 < c := lt_min (div_pos (sub_pos.mpr hMp) (by positivity))
    (div_pos hM (by positivity))
  have hsummable := summable_of_mul_le_sub_succ
      (fun k ↦ ‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1))
      hc_pos (fun _ ↦ by positivity) hFinf_le fun k ↦ by
    have hstep := mta_descent_step hp hF₀_cd hF₀_lip (hdesc k)
    have h1 : c * ‖x (k + 1) - x k‖ ^ (p + 1) ≤
        ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (norm_nonneg _) _)
    have h2 : c * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
        (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (norm_nonneg _) _)
    linarith
  exact ⟨hsub_ne, hfeas, hsublvl, hanti, hbdd_range, hD, ⟨F_inf, htend, hFinf_le⟩, hsummable⟩

/-- On a finite-dimensional real inner product space, if `(x k)` is a bounded feasible sequence
with `‖x (k + 1) - x k‖ → 0` satisfying dynamic approximate KKT conditions at every step and
`HasMFCQ F` holds, then the Lagrange multiplier sequence `(u (k + 1))` is uniformly bounded:
there exists `C_u > 0` such that `∑ i, u (k + 1) i ≤ C_u` and `‖u (k + 1)‖ ≤ C_u` for all `k`. -/
theorem mta_multipliers_bounded [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hmfcq : HasMFCQ F)
    (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hbdd : Bornology.IsBounded (Set.range x))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    ∃ C_u > 0, (∀ k : ℕ, ∑ i : Fin m, u (k + 1) i ≤ C_u) ∧
      (∀ k : ℕ, ‖u (k + 1)‖ ≤ C_u) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, hF₀_cd, _, hF_cd, _, hh_conv, _⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  let D : ℝ := max R 1
  have hD : ∀ k, ‖x k‖ ≤ D := fun k ↦ by
    have hmem : x k ∈ Metric.closedBall (0 : E) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  have hu_nn : ∀ k i, 0 ≤ u (k + 1) i := fun k ↦ (isMTAApproxKKT_iff.mp (hakkt k)).1
  have hsum_bdd : ∃ C_u > 0, ∀ k : ℕ, ∑ i : Fin m, u (k + 1) i ≤ C_u := by
    by_contra hunbdd
    push Not at hunbdd
    let s : ℕ → ℝ := fun k ↦ ∑ i : Fin m, u (k + 1) i
    have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hu_nn k i
    have hex_step : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B < s k := by
      intro N B
      let M0 : ℝ := max B (∑ j ∈ Finset.range N, s j) + 1
      have hM0_pos : 0 < M0 := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, s j := Finset.sum_nonneg fun j _ ↦ hs_nn j
        dsimp only [M0]; linarith [le_max_right B (∑ j ∈ Finset.range N, s j)]
      obtain ⟨k, hk⟩ := hunbdd M0 hM0_pos
      have hkN : N ≤ k := by
        by_contra hlt; push Not at hlt
        have hle : s k ≤ ∑ j ∈ Finset.range N, s j :=
          Finset.single_le_sum (fun j _ ↦ hs_nn j) (Finset.mem_range.mpr hlt)
        linarith [le_max_right B (∑ j ∈ Finset.range N, s j)]
      exact ⟨k, hkN, by linarith [le_max_left B (∑ j ∈ Finset.range N, s j)]⟩
    let φ₀ : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0 1))
      (fun n prev ↦ Classical.choose (hex_step (prev + 1) ((n : ℝ) + 2)))
    have hφ₀_mono : StrictMono φ₀ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex_step (φ₀ n + 1) ((n : ℝ) + 2))).1
    have hφ₀_grow : ∀ n : ℕ, (n : ℝ) + 1 < s (φ₀ n) := fun n ↦ by
      cases n with
      | zero => simpa [φ₀] using (Classical.choose_spec (hex_step 0 1)).2
      | succ n =>
        have h := (Classical.choose_spec (hex_step (φ₀ n + 1) ((n : ℝ) + 2))).2
        change ((n + 1 : ℕ) : ℝ) + 1 < s (Classical.choose (hex_step (φ₀ n + 1) ((n : ℝ) + 2)))
        push_cast; linarith
    have hs_pos_sub : ∀ n, 0 < s (φ₀ n) := fun n ↦ lt_trans (by positivity) (hφ₀_grow n)
    have hsubdiff_comp := isCompact_subgradientImage_closedBall hh_conv D
    have hΛ_mem : ∀ n, Λ (φ₀ n + 1) ∈
        TauCeti.subgradientImage (innerₗ E) (fun z ↦ (h z : EReal))
          (Metric.closedBall (0 : E) D) := fun n ↦ by
      rw [TauCeti.mem_subgradientImage_iff]
      refine ⟨x (φ₀ n + 1), by rw [Metric.mem_closedBall, dist_zero_right]; exact hD _, ?_⟩
      rw [← convexSubdiff_def]
      exact (isMTAApproxKKT_iff.mp (hakkt (φ₀ n))).2.1
    let w : ℕ → Fin m → ℝ := fun n i ↦ u (φ₀ n + 1) i / s (φ₀ n)
    have hw_mem : ∀ n, w n ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
      fun n i _ ↦ by
        refine ⟨div_nonneg (hu_nn (φ₀ n) i) (hs_pos_sub n).le, ?_⟩
        rw [div_le_one (hs_pos_sub n)]
        exact Finset.single_le_sum (fun j _ ↦ hu_nn (φ₀ n) j) (Finset.mem_univ i)
    have hw_sum : ∀ n, ∑ i : Fin m, w n i = 1 := fun n ↦ by
      simp only [w, ← Finset.sum_div]
      exact div_self (hs_pos_sub n).ne'
    let K : Set (E × E × (Fin m → ℝ)) :=
      Metric.closedBall (0 : E) D ×ˢ
        (TauCeti.subgradientImage (innerₗ E) (fun z ↦ (h z : EReal))
          (Metric.closedBall (0 : E) D) ×ˢ
          Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1))
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 D).prod (hsubdiff_comp.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    let seq : ℕ → E × E × (Fin m → ℝ) := fun n ↦ (x (φ₀ n + 1), Λ (φ₀ n + 1), w n)
    have hseq_mem : ∀ n, seq n ∈ K := fun n ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hD _, hΛ_mem n, hw_mem n⟩
    obtain ⟨⟨x_inf, Λ_inf, u_lim⟩, hu_mem, ψ, hψ_mono, hlim⟩ := hK_comp.tendsto_subseq hseq_mem
    let φ : ℕ → ℕ := φ₀ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
    have hx_next_lim : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 x_inf) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hΛ_lim : Tendsto (fun n ↦ Λ (φ n + 1)) atTop (𝓝 Λ_inf) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hu_lim : Tendsto (fun n ↦ w (ψ n)) atTop (𝓝 u_lim) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hstep_sub : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖) atTop (𝓝 0) :=
      hstep_zero.comp hφ_mono.tendsto_atTop
    have hx_curr_lim : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 x_inf) := by
      have hdiff_zero : Tendsto (fun n ↦ x (φ n + 1) - x (φ n)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hstep_sub
      simpa [sub_zero] using hx_next_lim.sub hdiff_zero
    have hs_inv_lim : Tendsto (fun n ↦ (s (φ n))⁻¹) atTop (𝓝 0) := by
      have hs_atTop : Tendsto (fun n ↦ s (φ n)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 : (ψ n : ℝ) + 1 < s (φ n) := hφ₀_grow (ψ n)
        have h2 : (N : ℝ) ≤ (ψ n : ℝ) := by
          exact_mod_cast le_trans hn (hψ_mono.id_le n)
        linarith
      exact tendsto_inv_atTop_zero.comp hs_atTop
    have hu_lim_nn : ∀ i, 0 ≤ u_lim i := fun i ↦ (hu_mem.2.2 i (Set.mem_univ i)).1
    have hu_lim_sum : ∑ i : Fin m, u_lim i = 1 := by
      have hlim_sum : Tendsto (fun n ↦ ∑ i : Fin m, w (ψ n) i) atTop
          (𝓝 (∑ i : Fin m, u_lim i)) :=
        tendsto_finsetSum _ fun i _ ↦ (continuous_apply i).continuousAt.tendsto.comp hu_lim
      have hconst : (fun n ↦ ∑ i : Fin m, w (ψ n) i) = fun _ ↦ (1 : ℝ) :=
        funext fun n ↦ hw_sum (ψ n)
      rw [hconst] at hlim_sum
      exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
    have hx_inf_feas : x_inf ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦
      le_of_tendsto ((hF_cd i).continuous.continuousAt.tendsto.comp hx_next_lim)
        (Filter.Eventually.of_forall fun n ↦ mem_feasibleSet_iff.mp (hfeas (φ n + 1)) i)
    have hstat_lim : ∑ i : Fin m, u_lim i • ∇ (F i) x_inf = 0 := by
      have hgrad_obj_lim : Tendsto
          (fun n ↦ ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x (φ n))) (x (φ n + 1)))
          atTop (𝓝 (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_inf) x_inf)) :=
        (continuous_gradient_mtaObjModel hp hq hF₀_cd M_p M).continuousAt.tendsto.comp
          (hx_next_lim.prodMk_nhds hx_curr_lim)
      have hgrad_con_lim : ∀ i : Fin m, Tendsto
          (fun n ↦ ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x (φ n))) (x (φ n + 1)))
          atTop (𝓝 (∇ (F i) x_inf)) := fun i ↦ by
        have h1 := (continuous_gradient_mtaConModel hq (hF_cd i) (M_q i)).continuousAt.tendsto.comp
          (hx_next_lim.prodMk_nhds hx_curr_lim)
        rwa [gradient_mtaConModel_self hq (hF_cd i).contDiffAt (M_q i)] at h1
      have hdiv_tend : Tendsto
          (fun n ↦ (s (φ n))⁻¹ •
            (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x (φ n))) (x (φ n + 1)) + Λ (φ n + 1) +
              ∑ i : Fin m, u (φ n + 1) i •
                ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x (φ n))) (x (φ n + 1))))
          atTop (𝓝 (∑ i : Fin m, u_lim i • ∇ (F i) x_inf)) := by
        have hrew : (fun n ↦ (s (φ n))⁻¹ •
              (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x (φ n))) (x (φ n + 1)) + Λ (φ n + 1) +
                ∑ i : Fin m, u (φ n + 1) i •
                  ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x (φ n))) (x (φ n + 1)))) =
            fun n ↦ (s (φ n))⁻¹ •
                (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x (φ n))) (x (φ n + 1)) + Λ (φ n + 1)) +
              ∑ i : Fin m, w (ψ n) i •
                ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x (φ n))) (x (φ n + 1)) := by
          ext n
          rw [smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
          congr 1
          simp [w, φ, div_eq_inv_mul]
        rw [hrew]
        have h1 : Tendsto
            (fun n ↦ (s (φ n))⁻¹ •
              (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x (φ n))) (x (φ n + 1)) + Λ (φ n + 1)))
            atTop (𝓝 0) := by
          simpa using hs_inv_lim.smul (hgrad_obj_lim.add hΛ_lim)
        have h2 : Tendsto
            (fun n ↦ ∑ i : Fin m, w (ψ n) i •
              ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x (φ n))) (x (φ n + 1)))
            atTop (𝓝 (∑ i : Fin m, u_lim i • ∇ (F i) x_inf)) :=
          tendsto_finsetSum _ fun i _ ↦
            ((continuous_apply i).continuousAt.tendsto.comp hu_lim).smul (hgrad_con_lim i)
        simpa using h1.add h2
      have hdiv_zero : Tendsto
          (fun n ↦ ‖(s (φ n))⁻¹ •
            (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x (φ n))) (x (φ n + 1)) + Λ (φ n + 1) +
              ∑ i : Fin m, u (φ n + 1) i •
                ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x (φ n))) (x (φ n + 1)))‖)
          atTop (𝓝 0) := by
        have hpow0 : Tendsto (fun n ↦ (s (φ n))⁻¹ * (η₁ * ‖x (φ n + 1) - x (φ n)‖ ^ min p q))
            atTop (𝓝 0) := by
          have hstep_pow : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖ ^ min p q) atTop (𝓝 0) := by
            have hmin : min p q ≠ 0 := by omega
            simpa [zero_pow hmin] using hstep_sub.pow (min p q)
          simpa using hs_inv_lim.mul (hstep_pow.const_mul η₁)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow0
        have hs_pos_n : 0 < s (φ n) := hs_pos_sub (ψ n)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos_n.le)]
        exact mul_le_mul_of_nonneg_left (isMTAApproxKKT_iff.mp (hakkt (φ n))).2.2.1
          (inv_nonneg.mpr hs_pos_n.le)
      exact norm_eq_zero.mp (tendsto_nhds_unique hdiv_tend.norm hdiv_zero)
    have hcomp_lim : ∀ i : Fin m, u_lim i * F i x_inf = 0 := fun i ↦ by
      have hcon_lim : Tendsto
          (fun n ↦ mtaConModel (F i) q (M_q i) (x (φ n + 1)) (x (φ n)))
          atTop (𝓝 (F i x_inf)) := by
        have h1 := (continuous_mtaConModel (hF_cd i) (M_q i)).continuousAt.tendsto.comp
          (hx_next_lim.prodMk_nhds hx_curr_lim)
        rwa [mtaConModel_self] at h1
      have hprod_lim : Tendsto
          (fun n ↦ |w (ψ n) i * mtaConModel (F i) q (M_q i) (x (φ n + 1)) (x (φ n))|)
          atTop (𝓝 |u_lim i * F i x_inf|) :=
        (((continuous_apply i).continuousAt.tendsto.comp hu_lim).mul hcon_lim).abs
      have hprod_zero : Tendsto
          (fun n ↦ |w (ψ n) i * mtaConModel (F i) q (M_q i) (x (φ n + 1)) (x (φ n))|)
          atTop (𝓝 0) := by
        have hrhs0 : Tendsto
            (fun n ↦ (s (φ n))⁻¹ * ((η₂ / ((q + 1).factorial : ℝ)) *
              ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1)))
            atTop (𝓝 0) := by
          have hstep_pow : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero q)] using hstep_sub.pow (q + 1)
          simpa using hs_inv_lim.mul (hstep_pow.const_mul (η₂ / ((q + 1).factorial : ℝ)))
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hrhs0
        have hs_pos_n : 0 < s (φ n) := hs_pos_sub (ψ n)
        have hrew : |w (ψ n) i * mtaConModel (F i) q (M_q i) (x (φ n + 1)) (x (φ n))| =
            (s (φ n))⁻¹ *
              |u (φ n + 1) i * mtaConModel (F i) q (M_q i) (x (φ n + 1)) (x (φ n))| := by
          change |u (φ n + 1) i / s (φ n) *
              mtaConModel (F i) q (M_q i) (x (φ n + 1)) (x (φ n))| = _
          rw [div_eq_inv_mul, mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hs_pos_n)]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left ((isMTAApproxKKT_iff.mp (hakkt (φ n))).2.2.2.1 i)
          (inv_nonneg.mpr hs_pos_n.le)
      exact abs_eq_zero.mp (tendsto_nhds_unique hprod_lim hprod_zero)
    obtain ⟨d, hd⟩ := hasMFCQ_iff.mp hmfcq x_inf hx_inf_feas
    have hex_pos : ∃ i : Fin m, 0 < u_lim i := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ i : Fin m, u_lim i = 0 := fun i ↦ le_antisymm (hnone i) (hu_lim_nn i)
      have hsum0 : ∑ i : Fin m, u_lim i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
      linarith [hu_lim_sum]
    obtain ⟨i₀, hi₀_pos⟩ := hex_pos
    have hi₀_act : i₀ ∈ activeSet F x_inf := by
      rw [mem_activeSet_iff]
      rcases mul_eq_zero.mp (hcomp_lim i₀) with h1 | h2
      · linarith
      · exact h2
    have hinner_neg : ⟪∑ i : Fin m, u_lim i • ∇ (F i) x_inf, d⟫ < 0 := by
      rw [sum_inner]
      refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [real_inner_smul_left]
        by_cases hi : i ∈ activeSet F x_inf
        · exact mul_nonpos_of_nonneg_of_nonpos (hu_lim_nn i) (hd i hi).le
        · have hui0 : u_lim i = 0 := by
            rcases mul_eq_zero.mp (hcomp_lim i) with h1 | h2
            · exact h1
            · exact absurd (mem_activeSet_iff.mpr h2) hi
          rw [hui0, zero_mul]
      · rw [real_inner_smul_left]
        exact mul_neg_of_pos_of_neg hi₀_pos (hd i₀ hi₀_act)
    rw [hstat_lim, inner_zero_left] at hinner_neg
    exact lt_irrefl 0 hinner_neg
  obtain ⟨C_u, hCu_pos, hCu⟩ := hsum_bdd
  refine ⟨C_u, hCu_pos, hCu, fun k ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hCu_pos.le]
  intro i
  rw [Real.norm_of_nonneg (hu_nn k i)]
  exact (Finset.single_le_sum (fun j _ ↦ hu_nn k j) (Finset.mem_univ i)).trans (hCu k)

/-- Direct multiplier boundedness along any moving Taylor iterate sequence with
`x 0 ∈ feasibleSet F`, `L_p < M_p`, `0 ≤ M`, `0 ≤ η₃`, and `L_q i + η₃ ≤ M_q i` under bounded
feasible sublevels and `HasMFCQ F`. -/
theorem mta_multipliers_bounded_of_descent [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hmfcq : HasMFCQ F)
    (hx0 : x 0 ∈ feasibleSet F)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₃ : 0 ≤ η₃)
    (hMq : ∀ i, L_q i + η₃ ≤ M_q i)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1))) :
    ∃ C_u > 0, (∀ k : ℕ, ∑ i : Fin m, u (k + 1) i ≤ C_u) ∧
      (∀ k : ℕ, ‖u (k + 1)‖ ≤ C_u) := by
  obtain ⟨_, hfeas, _, _, hbdd_range, _, _⟩ :=
    mta_iterates_feasible_bounded hsmooth hsub hx0 hMp.le hM hη₃ hMq hdesc hakkt
  have hsum := mta_summable_step_pow_of_lt hsmooth hsub hx0 hMp hM hη₃ hMq hdesc hakkt
  have hstep_zero := tendsto_step_norm_zero_of_summable_pow hsum
  exact mta_multipliers_bounded hsmooth hmfcq hfeas hstep_zero hbdd_range hakkt

end IteratesAndMultipliers

end Papers.arxiv_2402_15022
