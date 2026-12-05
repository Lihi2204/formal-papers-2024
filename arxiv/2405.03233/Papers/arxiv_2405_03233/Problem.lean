module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Papers.arxiv_2405_03233.SmoothingPenalty
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Multi-Block Nonconvex Composite Problem, Subdifferentials, and Spectral Conditioning

Formalizes the nonsmooth Fréchet and limiting subdifferential calculus bridges, Euclidean matrix
operators, the multi-block nonconvex nonsmooth linearly constrained optimization problem, the seven
standing assumptions, and the spectral condition numbers of the last constraint block.

## Main declarations

- `Papers.arxiv_2405_03233.innerFrechetSubdiff_subset_limiting`,
  `Papers.arxiv_2405_03233.innerSubdiff_coe_eq_singleton_of_hasLipschitzGrad`,
  `Papers.arxiv_2405_03233.innerSubdiff_eq_convexSubdiff`,
  `Papers.arxiv_2405_03233.neg_mem_innerLimitingSubdiff_of_isMinOn_quad`: nonsmooth
  subdifferential inclusion, smooth singleton reduction, convex reduction, and proximal-linearized
  Fermat rule.
- `Papers.arxiv_2405_03233.prox_nonempty_and_bounded_of_bddBelow`: automatic proximal existence
  and boundedness for bounded-below proper lower semicontinuous blocks.
- `Papers.arxiv_2405_03233.Problem`, `Papers.arxiv_2405_03233.ConditionBI`,
  `Papers.arxiv_2405_03233.ConditionSU`: multi-block problem data, standing assumptions, and
  bijective/surjective spectral conditions on the last constraint block.

## Source correspondence

Formalizes Section 1 and Appendix A.1–A.2 of `arXiv:2405.03233`
(`arxiv.tex`):
- Problem `\label{eq:main}` (lines 283–287) and Assumptions `\label{ass:3}`, `\label{ass:1}`,
  `\label{ass:2}`, `\label{ass:5}`, `\label{ass:proximal:oper}`, `\label{ass:bound:x}`,
  `\label{ass:bound:xxxx}` (lines 430–473): `Problem`, `ConditionBI`, `ConditionSU`.
- Appendix A.2 subdifferential properties (a)–(c) (lines 1482–1500):
  `innerFrechetSubdiff_subset_limiting`, `innerSubdiff_coe_eq_singleton_of_hasLipschitzGrad`,
  `innerSubdiff_eq_convexSubdiff`, `innerLimitingSubdiff_coe_eq_convexSubdiff`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

/-! ### Nonsmooth Subdifferential Calculus Bridges -/

section SubdiffCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma innerSL_injective : Function.Injective (innerSL ℝ (E := H)) := by
  intro g₁ g₂ h
  apply ext_inner_right ℝ
  intro v
  exact ContinuousLinearMap.ext_iff.mp h v

/-- Every primal Fréchet subgradient of `F : H → EReal` belongs to its primal limiting
subdifferential. -/
theorem innerFrechetSubdiff_subset_limiting (F : H → EReal) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff F x ⊆ VariationalAnalysis.innerLimitingSubdiff F x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff F x

/-- For an `L`-smooth function `f : H → ℝ`, both the primal Fréchet subdifferential and the primal
limiting subdifferential of `(f · : EReal)` at `x` reduce to `{gradient f x}`. -/
theorem innerSubdiff_coe_eq_singleton_of_hasLipschitzGrad [CompleteSpace H] {L : ℝ} {f : H → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x = {gradient f x} ∧
      VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal)) x = {gradient f x} := by
  have hc1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y ↦ (hf.hasFDerivAt y).differentiableAt, ?_⟩
    have heq : fderiv ℝ f = fun y ↦ innerSL ℝ (gradient f y) :=
      funext fun y ↦ (hf.hasFDerivAt y).fderiv
    rw [heq]
    exact (innerSL ℝ).continuous.comp hf.continuous_grad
  have hlim_dual : VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x =
      {innerSL ℝ (gradient f x)} := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hc1.contDiffAt,
      (hf.hasFDerivAt x).fderiv]
  have hlim : VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal)) x =
      {gradient f x} := by
    ext g
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hlim_dual, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    exact innerSL_injective.eq_iff
  have hmem_fre : gradient f x ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun y ↦ (f y : EReal)) x := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
    have h0min : IsLocalMin (fun _ : H ↦ (0 : EReal)) x :=
      Filter.Eventually.of_forall fun _ ↦ le_rfl
    have h := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (f := fun _ ↦ (0 : EReal)) (x := x) (ξ := innerSL ℝ (gradient f x))
      (hf.hasFDerivAt x)).mpr
      (by
        rw [sub_self]
        exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
          (by simp) (by simp) h0min)
    simpa using h
  refine ⟨Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hmem_fre), hlim⟩
  exact hlim ▸ innerFrechetSubdiff_subset_limiting _ x

/-- When `F : H → EReal` never takes `⊥` and has convex epigraph in a complete inner product space,
both `innerFrechetSubdiff F x` and `innerLimitingSubdiff F x` coincide with the classical convex
subdifferential `TauCeti.subdifferential (innerₗ H) F x`. -/
theorem innerSubdiff_eq_convexSubdiff [CompleteSpace H] {F : H → EReal}
    (hne_bot : ∀ y, F y ≠ ⊥) (hepi : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)}) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff F x =
        TauCeti.subdifferential (innerₗ H) F x ∧
      VariationalAnalysis.innerLimitingSubdiff F x =
        TauCeti.subdifferential (innerₗ H) F x := by
  have hpair : ∀ (u d : H), innerSL ℝ d ∈
      TauCeti.subdifferential (VariationalAnalysis.evalPairing H) F u ↔
      d ∈ TauCeti.subdifferential (innerₗ H) F u := by
    intro u d
    simp only [TauCeti.mem_subdifferential_iff, VariationalAnalysis.evalPairing_apply,
      innerSL_apply_apply, innerₗ_apply_apply]
    exact ⟨fun ⟨hb, ht, h⟩ ↦ ⟨hb, ht, fun y ↦ by rw [real_inner_comm]; exact h y⟩,
      fun ⟨hb, ht, h⟩ ↦ ⟨hb, ht, fun y ↦ by rw [real_inner_comm]; exact h y⟩⟩
  have hfre : ∀ u, VariationalAnalysis.innerFrechetSubdiff F u =
      TauCeti.subdifferential (innerₗ H) F u := by
    intro u
    ext d
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hepi, hpair]
  refine ⟨hfre x, Set.Subset.antisymm ?_ ?_⟩
  · intro g hg
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hg
    rcases hg with ⟨hbot, htop, u, d, hd_mem, hu, hval, hd⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hbot, htop, fun z ↦ ?_⟩
    cases hFz : F z with
    | bot => exact (hne_bot z hFz).elim
    | top => exact le_top
    | coe rz =>
      have hFx : F x = ((F x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [hFx, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hseq : ∀ n, (F (u n)).toReal + ⟪z - u n, d n⟫_ℝ ≤ rz := by
        intro n
        have hsub := hd_mem n
        rw [hfre (u n), TauCeti.mem_subdifferential_iff] at hsub
        rcases hsub with ⟨hb_n, ht_n, hineq⟩
        have hFun : F (u n) = ((F (u n)).toReal : EReal) := (EReal.coe_toReal ht_n hb_n).symm
        have hzn := hineq z
        rwa [hFun, hFz, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hzn
      have htend : Tendsto (fun n ↦ (F (u n)).toReal + ⟪z - u n, d n⟫_ℝ) atTop
          (𝓝 ((F x).toReal + ⟪z - x, g⟫_ℝ)) :=
        hval.add (Tendsto.inner (tendsto_const_nhds.sub hu) hd)
      exact le_of_tendsto htend (Filter.Eventually.of_forall hseq)
  · rw [← hfre x]
    exact innerFrechetSubdiff_subset_limiting F x

/-- Specialization of `innerSubdiff_eq_convexSubdiff` to a real-valued convex function
`h : H → ℝ`. -/
theorem innerLimitingSubdiff_coe_eq_convexSubdiff [CompleteSpace H] {h : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (h y : EReal)) x =
      TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x :=
  (innerSubdiff_eq_convexSubdiff (fun _ ↦ EReal.coe_ne_bot _)
    (VariationalAnalysis.convex_epigraph_coe_of_convexOn hconv) x).2

/-- Necessary first-order optimality condition for a proximal-linearized subproblem
`min_y h(y) + ⟪y - xCurr, g⟫ + (ρ / 2) * ‖y - xCurr‖ ^ 2`: at any global minimizer `xNext` with
finite `h xNext`, `-(g + ρ • (xNext - xCurr))` lies in `innerFrechetSubdiff h xNext` and hence in
`innerLimitingSubdiff h xNext`. -/
theorem neg_mem_innerLimitingSubdiff_of_isMinOn_quad {h : H → EReal} {xCurr xNext g : H} {ρ : ℝ}
    (hbot : h xNext ≠ ⊥) (htop : h xNext ≠ ⊤)
    (hmin : IsMinOn (fun y ↦ h y + ((⟪y - xCurr, g⟫_ℝ + (ρ / 2) * ‖y - xCurr‖ ^ 2 : ℝ) : EReal))
      Set.univ xNext) :
    -(g + ρ • (xNext - xCurr)) ∈ VariationalAnalysis.innerFrechetSubdiff h xNext ∧
      -(g + ρ • (xNext - xCurr)) ∈ VariationalAnalysis.innerLimitingSubdiff h xNext := by
  set ψ : H → ℝ := fun y ↦ ⟪y - xCurr, g⟫_ℝ + (ρ / 2) * ‖y - xCurr‖ ^ 2
  have hψ_fderiv : HasFDerivAt ψ (innerSL ℝ (g + ρ • (xNext - xCurr))) xNext := by
    have h1 : HasFDerivAt (fun y : H ↦ ⟪y - xCurr, g⟫_ℝ) (innerSL ℝ g) xNext := by
      have hcomp := (innerSL ℝ g).hasFDerivAt.comp xNext ((hasFDerivAt_id xNext).sub_const xCurr)
      convert hcomp using 1
      · ext y
        change ⟪y - xCurr, g⟫_ℝ = ⟪g, y - xCurr⟫_ℝ
        exact real_inner_comm g (y - xCurr)
      · ext v; rfl
    have h2 : HasFDerivAt (fun y : H ↦ (ρ / 2) * ‖y - xCurr‖ ^ 2)
        ((ρ / 2) • (2 • innerSL ℝ (xNext - xCurr))) xNext := by
      have hnsq := (hasStrictFDerivAt_norm_sq (xNext - xCurr)).hasFDerivAt.comp xNext
        ((hasFDerivAt_id xNext).sub_const xCurr)
      simpa using hnsq.const_mul (ρ / 2)
    convert h1.add h2 using 1
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, smul_eq_mul]
    ring
  have hsum_bot : h xNext + (ψ xNext : EReal) ≠ ⊥ := by
    intro hb
    rcases EReal.add_eq_bot_iff.mp hb with h1 | h2
    · exact hbot h1
    · exact EReal.coe_ne_bot _ h2
  have hsum_top : h xNext + (ψ xNext : EReal) ≠ ⊤ :=
    EReal.add_ne_top htop (EReal.coe_ne_top _)
  have h0 : (0 : H →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun y ↦ h y + (ψ y : EReal)) xNext :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hsum_bot hsum_top
      (hmin.isLocalMin Filter.univ_mem)
  have hsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hψ_fderiv).mp h0
  have hfre : -(g + ρ • (xNext - xCurr)) ∈ VariationalAnalysis.innerFrechetSubdiff h xNext := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_neg]
    simpa using hsub
  exact ⟨hfre, innerFrechetSubdiff_subset_limiting h xNext hfre⟩

/-- For any bounded-below proper lower semicontinuous function `h : E → EReal` on a
finite-dimensional Euclidean space `E`, every proximal subproblem
`min_{y'} (μ / 2) ‖y' - x‖ ^ 2 + h(y')` with `μ > 0` attains a global minimum and its solution set
over `‖x‖ ≤ R` is uniformly bounded. -/
theorem prox_nonempty_and_bounded_of_bddBelow {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EReal}
    {c₀ : ℝ} (hbdd : ∀ y, (c₀ : EReal) ≤ h y) (hprop : ∃ u₀, h u₀ ≠ ⊤)
    (hlsc : LowerSemicontinuous h) :
    (∀ (x : EuclideanSpace ℝ (Fin d)) (μ : ℝ), 0 < μ →
      ∃ y : EuclideanSpace ℝ (Fin d),
        IsMinOn (fun y' ↦ (((μ / 2) * ‖y' - x‖ ^ 2 : ℝ) : EReal) + h y') Set.univ y) ∧
      ∀ (R μ : ℝ), 0 ≤ R → 0 < μ →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
          IsMinOn (fun y' ↦ (((μ / 2) * ‖y' - x‖ ^ 2 : ℝ) : EReal) + h y') Set.univ y →
            ‖y‖ ≤ B := by
  rcases hprop with ⟨u₀, hu₀_top⟩
  have hu₀_bot : h u₀ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c₀) (hbdd u₀)
  set r₀ : ℝ := (h u₀).toReal
  have hr₀ : h u₀ = (r₀ : EReal) := (EReal.coe_toReal hu₀_top hu₀_bot).symm
  have hbound : ∀ (R μ : ℝ), 0 ≤ R → 0 < μ → ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
      (((μ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) + h y ≤
        (((μ / 2) * ‖u₀ - x‖ ^ 2 + r₀ : ℝ) : EReal) →
      ‖y‖ ≤ R + Real.sqrt (2 * max 0 ((μ / 2) * (‖u₀‖ + R) ^ 2 + r₀ - c₀) / μ) := by
    intro R μ _ hμ x y hx hle
    have hy_top : h y ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    have hy_bot : h y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c₀) (hbdd y)
    have hy_coe : h y = ((h y).toReal : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
    have hc₀_le : c₀ ≤ (h y).toReal := by
      have hb := hbdd y; rw [hy_coe, EReal.coe_le_coe_iff] at hb; exact hb
    rw [hy_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hu₀x : ‖u₀ - x‖ ≤ ‖u₀‖ + R := (norm_sub_le u₀ x).trans (by linarith)
    have hux_sq : (μ / 2) * ‖u₀ - x‖ ^ 2 ≤ (μ / 2) * (‖u₀‖ + R) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [norm_nonneg (u₀ - x), norm_nonneg u₀]
    have hdiff : (μ / 2) * ‖y - x‖ ^ 2 ≤
        max 0 ((μ / 2) * (‖u₀‖ + R) ^ 2 + r₀ - c₀) :=
      le_trans (by linarith) (le_max_right _ _)
    have hsq : ‖y - x‖ ^ 2 ≤
        2 * max 0 ((μ / 2) * (‖u₀‖ + R) ^ 2 + r₀ - c₀) / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have hnorm_yx : ‖y - x‖ ≤
        Real.sqrt (2 * max 0 ((μ / 2) * (‖u₀‖ + R) ^ 2 + r₀ - c₀) / μ) := by
      rw [← Real.sqrt_sq (norm_nonneg (y - x))]
      exact Real.sqrt_le_sqrt hsq
    have hy : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      simpa [add_sub_cancel] using norm_add_le x (y - x)
    linarith
  refine ⟨fun x μ hμ ↦ ?_, fun R μ hR hμ ↦ ?_⟩
  · set φ : EuclideanSpace ℝ (Fin d) → EReal :=
      fun y' ↦ (((μ / 2) * ‖y' - x‖ ^ 2 : ℝ) : EReal) + h y'
    have hφ_lsc : LowerSemicontinuous φ := by
      have hq_lsc : LowerSemicontinuous (fun y' : EuclideanSpace ℝ (Fin d) ↦
          (((μ / 2) * ‖y' - x‖ ^ 2 : ℝ) : EReal)) :=
        VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
          (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))
      exact LowerSemicontinuous.add' hq_lsc hlsc fun z ↦
        EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
    set M₀ : ℝ := (μ / 2) * ‖u₀ - x‖ ^ 2 + r₀
    set S : Set (EuclideanSpace ℝ (Fin d)) := {y' | φ y' ≤ (M₀ : EReal)}
    have hu₀_mem : u₀ ∈ S := by
      change φ u₀ ≤ (M₀ : EReal)
      simp only [φ, hr₀, ← EReal.coe_add, M₀, le_refl]
    have hS_closed : IsClosed S := hφ_lsc.isClosed_preimage (M₀ : EReal)
    set B₀ : ℝ := ‖x‖ + Real.sqrt (2 * max 0 ((μ / 2) * (‖u₀‖ + ‖x‖) ^ 2 + r₀ - c₀) / μ)
    have hS_sub : S ⊆ Metric.closedBall 0 B₀ := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbound ‖x‖ μ (norm_nonneg x) hμ x y le_rfl hy
    have hS_comp : IsCompact S :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) B₀).of_isClosed_subset hS_closed hS_sub
    obtain ⟨y, hyS, hymin⟩ :=
      LowerSemicontinuousOn.exists_isMinOn ⟨u₀, hu₀_mem⟩ hS_comp (hφ_lsc.lowerSemicontinuousOn S)
    refine ⟨y, fun y' _ ↦ ?_⟩
    by_cases hy' : y' ∈ S
    · exact hymin hy'
    · have hgt : (M₀ : EReal) < φ y' := not_le.mp hy'
      exact le_trans hyS hgt.le
  · refine ⟨R + Real.sqrt (2 * max 0 ((μ / 2) * (‖u₀‖ + R) ^ 2 + r₀ - c₀) / μ),
      by positivity, fun x y hx hymin ↦ hbound R μ hR hμ x y hx ?_⟩
    have hle : (((μ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) + h y ≤
        (((μ / 2) * ‖u₀ - x‖ ^ 2 : ℝ) : EReal) + h u₀ := hymin (Set.mem_univ u₀)
    rwa [hr₀, ← EReal.coe_add] at hle

end SubdiffCalculus

/-! ### Euclidean Matrix Operators, Problem Data, and Spectral Quantities -/

section ProblemSetup

/-- Continuous linear map on Euclidean spaces induced by `M : Matrix (Fin m) (Fin d) ℝ`. -/
noncomputable def matCLM {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  M.toEuclideanLin.toContinuousLinearMap

theorem matCLM_def {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    matCLM M = M.toEuclideanLin.toContinuousLinearMap := Eq.symm rfl

@[simp, grind =]
theorem matCLM_apply {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matCLM M x = M.toEuclideanLin x := Eq.symm rfl

@[simp, grind =]
theorem matCLM_zero {m d : ℕ} : matCLM (0 : Matrix (Fin m) (Fin d) ℝ) = 0 := by
  ext x i; simp [matCLM_def]

/-- The Euclidean continuous linear map of `Mᵀ` equals the Hilbert-space adjoint of `matCLM M`. -/
theorem matCLM_transpose_eq_adjoint {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    matCLM (Mᵀ) = (matCLM M).adjoint := by
  ext z j
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  change (Mᵀ.toEuclideanLin z) j = ((matCLM M).adjoint z) j
  rw [h]
  rfl

/-- Spectral norm invariance under matrix transposition: `‖matCLM (Mᵀ)‖ = ‖matCLM M‖`. -/
@[simp, grind =]
theorem norm_matCLM_transpose {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    ‖matCLM (Mᵀ)‖ = ‖matCLM M‖ := by
  rw [matCLM_transpose_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]

/-- Adjoint inner-product identity `⟪matCLM M x, z⟫_ℝ = ⟪x, matCLM (Mᵀ) z⟫_ℝ`. -/
theorem inner_matCLM_transpose {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    ⟪matCLM M x, z⟫_ℝ = ⟪x, matCLM (Mᵀ) z⟫_ℝ := by
  rw [matCLM_transpose_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- `matCLM M = 0` if and only if `M = 0`. -/
@[simp, grind =]
theorem matCLM_eq_zero_iff {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℝ} :
    matCLM M = 0 ↔ M = 0 := by
  constructor
  · intro h
    apply Matrix.toEuclideanLin.injective
    ext x i
    have hx := ContinuousLinearMap.ext_iff.mp h x
    simpa [matCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hx
  · rintro rfl; exact matCLM_zero

/-- Index `n - 1` of the final block in `Fin n` for `n ≥ 1`. -/
abbrev lastBlock (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Finite set of the first `n - 1` block indices `{0, ..., n - 2}` in `Fin n`. -/
def initBlocks (n : ℕ) [NeZero n] : Finset (Fin n) :=
  Finset.univ.erase (lastBlock n)

theorem initBlocks_def (n : ℕ) [NeZero n] :
    initBlocks n = Finset.univ.erase (lastBlock n) := Eq.symm rfl

@[simp, grind =]
theorem mem_initBlocks_iff {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ initBlocks n ↔ i ≠ lastBlock n := by
  rw [initBlocks_def, Finset.mem_erase]
  simp

/-- Euclidean `ℓ₂` product space `∏_{i=1}^n ℝ^{d_i}` equipped with `‖x‖ ^ 2 = ∑_i ‖x_i‖ ^ 2`. -/
abbrev PrimalSpace (n : ℕ) (d : Fin n → ℕ) : Type :=
  PiLp 2 (fun i : Fin n ↦ EuclideanSpace ℝ (Fin (d i)))

/-- Multi-block nonconvex nonsmooth composite linearly constrained optimization problem
`min_{x_1, ..., x_n} ∑_i (f_i(x_i) + h_i(x_i))` subject to `∑_i A_i x_i = b`, bundled with the
seven standing structural assumptions. -/
structure Problem where
  /-- Number of primal variable blocks `n ≥ 1`. -/
  n : ℕ
  [neZero_n : NeZero n]
  /-- Dimension `m ≥ 1` of the linear constraint in `ℝ^m`. -/
  m : ℕ
  [neZero_m : NeZero m]
  /-- Dimension `d_i ≥ 1` of each primal block `x_i ∈ ℝ^{d_i}`. -/
  d : Fin n → ℕ
  [neZero_d : ∀ i, NeZero (d i)]
  /-- Linear constraint matrices `A_i ∈ ℝ^{m × d_i}`. -/
  A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ
  /-- Right-hand side vector `b ∈ ℝ^m` of the linear constraint `∑_i A_i x_i = b`. -/
  b : EuclideanSpace ℝ (Fin m)
  /-- Smooth component `f_i : ℝ^{d_i} → ℝ` of each block objective. -/
  f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ
  /-- Nonsmooth extended-real component `h_i : ℝ^{d_i} → (-∞, +∞]` of each block objective. -/
  h : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EReal
  /-- Real-valued representation `h_n : ℝ^{d_n} → ℝ` of the last block's convex Lipschitz term. -/
  hLast : EuclideanSpace ℝ (Fin (d (lastBlock n))) → ℝ
  /-- Agreement between `h` on the last block and `hLast`. -/
  h_last : ∀ u, h (lastBlock n) u = (hLast u : EReal)
  /-- Every block `h_i` never takes the value `-∞`. -/
  h_ne_bot : ∀ i x, h i x ≠ ⊥
  /-- Every block `h_i` has nonempty effective domain. -/
  h_proper : ∀ i, ∃ x, h i x ≠ ⊤
  /-- Lower semicontinuity (closedness) of each nonsmooth block `h_i`. -/
  h_lsc : ∀ i, LowerSemicontinuous (h i)
  /-- Convexity of the last block's nonsmooth component `h_n`. -/
  hLast_convex : ConvexOn ℝ Set.univ hLast
  /-- Gradient Lipschitz constants `L_i ≥ 0` for `f_i`. -/
  L : Fin n → ℝ
  /-- `L_i`-smoothness of `f_i` for every block `i`. -/
  f_smooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i))
  /-- Lipschitz constant `C_f` of `f_n` on the last block. -/
  C_f : ℝ≥0
  /-- `C_f`-Lipschitz continuity of `f_n`. -/
  fLast_lip : LipschitzWith C_f (f (lastBlock n))
  /-- Lipschitz constant `C_h` of `h_n` on the last block. -/
  C_h : ℝ≥0
  /-- `C_h`-Lipschitz continuity of `h_n`. -/
  hLast_lip : LipschitzWith C_h hLast
  /-- Surjectivity of the last block's linear operator `A_n : ℝ^{d_n} → ℝ^m`. -/
  aLast_surj : Function.Surjective (Matrix.toEuclideanLin (A (lastBlock n)))
  /-- Lower-boundedness of the penalized objective for every penalty parameter `βBar ≥ 0`. -/
  penalized_bddBelow : ∀ βBar : ℝ, 0 ≤ βBar → ∃ θUnder : ℝ,
    ∀ x : PrimalSpace n d,
      (θUnder : EReal) ≤ (∑ i, ((f i (x.ofLp i) : EReal) + h i (x.ofLp i))) +
        (((βBar / 2) * ‖(∑ i, matCLM (A i) (x.ofLp i)) - b‖ ^ 2 : ℝ) : EReal)
  /-- Nonemptiness of the exact proximal operator of `h_i` for every `x` and `μ > 0`. -/
  prox_nonempty : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin (d i))) (μ : ℝ), 0 < μ →
    ∃ y : EuclideanSpace ℝ (Fin (d i)),
      IsMinOn (fun y' ↦ (((μ / 2) * ‖y' - x‖ ^ 2 : ℝ) : EReal) + h i y') Set.univ y
  /-- Coercivity (boundedness of finite sublevel sets) of the composite objective. -/
  obj_coercive : ∀ M : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x : PrimalSpace n d,
    (∑ i, ((f i (x.ofLp i) : EReal) + h i (x.ofLp i))) ≤ (M : EReal) → ∀ i, ‖x.ofLp i‖ ≤ R
  /-- Boundedness of the proximal solution set of `h_i` on bounded inputs for all `μ > 0`. -/
  prox_bounded : ∀ (i : Fin n) (R μ : ℝ), 0 ≤ R → 0 < μ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : EuclideanSpace ℝ (Fin (d i)), ‖x‖ ≤ R →
      IsMinOn (fun y' ↦ (((μ / 2) * ‖y' - x‖ ^ 2 : ℝ) : EReal) + h i y') Set.univ y → ‖y‖ ≤ B

attribute [scoped instance] Problem.neZero_n Problem.neZero_m Problem.neZero_d

namespace Problem

variable (P : Problem)

/-- Index `n - 1` of the final block of `P`. -/
abbrev lastIdx : Fin P.n := lastBlock P.n

/-- Outer Gram matrix `A_n A_nᵀ ∈ ℝ^{m × m}` of the last constraint block. -/
def gramOuter : Matrix (Fin P.m) (Fin P.m) ℝ := P.A P.lastIdx * (P.A P.lastIdx)ᵀ

theorem gramOuter_def : P.gramOuter = P.A P.lastIdx * (P.A P.lastIdx)ᵀ := Eq.symm rfl

/-- Inner Gram matrix `A_nᵀ A_n ∈ ℝ^{d_n × d_n}` of the last constraint block. -/
def gramInner : Matrix (Fin (P.d P.lastIdx)) (Fin (P.d P.lastIdx)) ℝ :=
  (P.A P.lastIdx)ᵀ * P.A P.lastIdx

theorem gramInner_def : P.gramInner = (P.A P.lastIdx)ᵀ * P.A P.lastIdx := Eq.symm rfl

/-- Symmetry of `A_n A_nᵀ`. -/
theorem isSymm_gramOuter : P.gramOuter.IsSymm := by
  rw [gramOuter_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of `A_nᵀ A_n`. -/
theorem isSymm_gramInner : P.gramInner.IsSymm := by
  rw [gramInner_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Largest eigenvalue `λ_up = λ_max(A_n A_nᵀ)`. -/
noncomputable def lamUp : ℝ := P.isSymm_gramOuter.maxEigenvalue

/-- Smallest eigenvalue `λ_down = λ_min(A_n A_nᵀ)`. -/
noncomputable def lamDown : ℝ := P.isSymm_gramOuter.minEigenvalue

/-- Smallest eigenvalue `λ_down' = λ_min(A_nᵀ A_n)`. -/
noncomputable def lamDownPrime : ℝ := P.isSymm_gramInner.minEigenvalue

/-- Condition number `κ = λ_up / λ_down` of `A_n A_nᵀ`. -/
noncomputable def condNum : ℝ := P.lamUp / P.lamDown

/-- Maximum operator norm `A_up = max_i ‖A_i‖` across all blocks. -/
noncomputable def aUp : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖matCLM (P.A i)‖)

/-- Minimum operator norm `A_down = min_i ‖A_i‖` across all blocks. -/
noncomputable def aDown : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖matCLM (P.A i)‖)

/-- Maximum smoothness constant `L_bar = max_i L_i` across all blocks. -/
noncomputable def lBar : ℝ := Finset.univ.sup' Finset.univ_nonempty P.L

theorem lamUp_def : P.lamUp = P.isSymm_gramOuter.maxEigenvalue := Eq.symm rfl
theorem lamDown_def : P.lamDown = P.isSymm_gramOuter.minEigenvalue := Eq.symm rfl
theorem lamDownPrime_def : P.lamDownPrime = P.isSymm_gramInner.minEigenvalue := Eq.symm rfl
theorem condNum_def : P.condNum = P.lamUp / P.lamDown := Eq.symm rfl
theorem aUp_def :
    P.aUp = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖matCLM (P.A i)‖) := Eq.symm rfl
theorem aDown_def :
    P.aDown = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖matCLM (P.A i)‖) := Eq.symm rfl
theorem lBar_def : P.lBar = Finset.univ.sup' Finset.univ_nonempty P.L := Eq.symm rfl

theorem norm_matCLM_le_aUp (i : Fin P.n) : ‖matCLM (P.A i)‖ ≤ P.aUp := by
  rw [aUp_def]
  exact Finset.le_sup' (fun j ↦ ‖matCLM (P.A j)‖) (Finset.mem_univ i)

theorem aDown_le_norm_matCLM (i : Fin P.n) : P.aDown ≤ ‖matCLM (P.A i)‖ := by
  rw [aDown_def]
  exact Finset.inf'_le (fun j ↦ ‖matCLM (P.A j)‖) (Finset.mem_univ i)

theorem aUp_nonneg : 0 ≤ P.aUp :=
  (norm_nonneg (matCLM (P.A P.lastIdx))).trans (P.norm_matCLM_le_aUp P.lastIdx)

theorem aDown_pos_of_forall_ne_zero (hA : ∀ i, P.A i ≠ 0) : 0 < P.aDown := by
  rw [aDown_def, Finset.lt_inf'_iff]
  intro i _
  exact norm_pos_iff.mpr (mt matCLM_eq_zero_iff.mp (hA i))

theorem L_le_lBar (i : Fin P.n) : P.L i ≤ P.lBar := by
  rw [lBar_def]
  exact Finset.le_sup' P.L (Finset.mem_univ i)

theorem L_nonneg (i : Fin P.n) : 0 ≤ P.L i := (P.f_smooth i).nonneg

theorem lBar_nonneg : 0 ≤ P.lBar := (P.L_nonneg P.lastIdx).trans (P.L_le_lBar P.lastIdx)

/-- Bounded-gradient consequence `‖∇ f_n(u)‖ ≤ C_f` of `C_f`-Lipschitz continuity of `f_n`. -/
theorem norm_gradient_fLast_le (u : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    ‖gradient (P.f P.lastIdx) u‖ ≤ P.C_f := by
  have hd := (P.f_smooth P.lastIdx).hasFDerivAt u
  have hlip : ∀ᶠ x in 𝓝 u, ‖P.f P.lastIdx x - P.f P.lastIdx u‖ ≤ (P.C_f : ℝ) * ‖x - u‖ :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa [dist_eq_norm] using P.fLast_lip.dist_le_mul x u
  have hnorm : ‖innerSL ℝ (gradient (P.f P.lastIdx) u)‖ ≤ P.C_f :=
    hd.le_of_lip' (NNReal.coe_nonneg P.C_f) hlip
  rwa [innerSL_apply_norm ℝ] at hnorm

/-- Bounded-subgradient consequence `‖g‖ ≤ C_h` for all `g ∈ ∂ h_n(u)` from convexity and
`C_h`-Lipschitz continuity of `h_n`. -/
theorem norm_mem_subdiff_hLast_le {u g : EuclideanSpace ℝ (Fin (P.d P.lastIdx))}
    (hg : g ∈ VariationalAnalysis.innerLimitingSubdiff (P.h P.lastIdx) u) :
    ‖g‖ ≤ P.C_h := by
  have heq : P.h P.lastIdx = fun v ↦ (P.hLast v : EReal) := funext P.h_last
  rw [heq, innerLimitingSubdiff_coe_eq_convexSubdiff P.hLast_convex u,
    TauCeti.mem_subdifferential_iff] at hg
  rcases hg with ⟨_, _, hineq⟩
  have hstep := hineq (u + g)
  rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hstep
  have hlip : P.hLast (u + g) - P.hLast u ≤ (P.C_h : ℝ) * ‖g‖ := by
    have hd := P.hLast_lip.dist_le_mul (u + g) u
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
    exact (le_abs_self _).trans hd
  have hsq : ‖g‖ ^ 2 ≤ (P.C_h : ℝ) * ‖g‖ := by linarith
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0]; exact NNReal.coe_nonneg P.C_h
  · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    nlinarith

private lemma norm_matCLM_transpose_sq_eq_dot (z : EuclideanSpace ℝ (Fin P.m)) :
    ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2 = dotProduct z.ofLp (P.gramOuter *ᵥ z.ofLp) := by
  calc ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2
      = ∑ j, ((P.A P.lastIdx)ᵀ *ᵥ z.ofLp) j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl
    _ = dotProduct ((P.A P.lastIdx)ᵀ *ᵥ z.ofLp) ((P.A P.lastIdx)ᵀ *ᵥ z.ofLp) := by
        simp [dotProduct, sq]
    _ = dotProduct z.ofLp (P.gramOuter *ᵥ z.ofLp) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm, gramOuter_def]

private lemma norm_matCLM_last_sq_eq_dot (u : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    ‖matCLM (P.A P.lastIdx) u‖ ^ 2 = dotProduct u.ofLp (P.gramInner *ᵥ u.ofLp) := by
  calc ‖matCLM (P.A P.lastIdx) u‖ ^ 2
      = ∑ k, (P.A P.lastIdx *ᵥ u.ofLp) k ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl
    _ = dotProduct (P.A P.lastIdx *ᵥ u.ofLp) (P.A P.lastIdx *ᵥ u.ofLp) := by
        simp [dotProduct, sq]
    _ = dotProduct u.ofLp (P.gramInner *ᵥ u.ofLp) := by
        symm
        rw [gramInner_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]

private lemma dot_self_eq_norm_sq {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Rayleigh lower bound `λ_down * ‖z‖ ^ 2 ≤ ‖A_nᵀ z‖ ^ 2`. -/
theorem lamDown_mul_norm_sq_le (z : EuclideanSpace ℝ (Fin P.m)) :
    P.lamDown * ‖z‖ ^ 2 ≤ ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2 := by
  rw [norm_matCLM_transpose_sq_eq_dot, ← dot_self_eq_norm_sq, lamDown_def]
  exact P.isSymm_gramOuter.minEigenvalue_mul_dotProduct_le z.ofLp

/-- Rayleigh upper bound `‖A_nᵀ z‖ ^ 2 ≤ λ_up * ‖z‖ ^ 2`. -/
theorem norm_transpose_last_sq_le_lamUp_mul (z : EuclideanSpace ℝ (Fin P.m)) :
    ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2 ≤ P.lamUp * ‖z‖ ^ 2 := by
  rw [norm_matCLM_transpose_sq_eq_dot, ← dot_self_eq_norm_sq, lamUp_def]
  exact P.isSymm_gramOuter.dotProduct_mulVec_le_maxEigenvalue_mul z.ofLp

/-- Rayleigh lower bound `λ_down' * ‖u‖ ^ 2 ≤ ‖A_n u‖ ^ 2`. -/
theorem lamDownPrime_mul_norm_sq_le (u : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    P.lamDownPrime * ‖u‖ ^ 2 ≤ ‖matCLM (P.A P.lastIdx) u‖ ^ 2 := by
  rw [norm_matCLM_last_sq_eq_dot, ← dot_self_eq_norm_sq, lamDownPrime_def]
  exact P.isSymm_gramInner.minEigenvalue_mul_dotProduct_le u.ofLp

/-- Nonnegativity of `λ_down' = λ_min(A_nᵀ A_n)`. -/
theorem lamDownPrime_nonneg : 0 ≤ P.lamDownPrime := by
  obtain ⟨v, hv1, heig⟩ := P.isSymm_gramInner.exists_unit_eigenvector_minEigenvalue
  have hdot : 0 ≤ dotProduct v (P.gramInner *ᵥ v) := by
    rw [← norm_matCLM_last_sq_eq_dot P (WithLp.toLp 2 v)]
    exact sq_nonneg _
  rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, ← lamDownPrime_def] at hdot
  exact hdot

/-- Strict positivity `0 < λ_down` of `λ_min(A_n A_nᵀ)` from surjectivity of `A_n`. -/
theorem lamDown_pos : 0 < P.lamDown := by
  obtain ⟨v, hv1, heig⟩ := P.isSymm_gramOuter.exists_unit_eigenvector_minEigenvalue
  set z : EuclideanSpace ℝ (Fin P.m) := WithLp.toLp 2 v
  have hz_norm : ‖z‖ ^ 2 = 1 := by rw [← dot_self_eq_norm_sq, hv1]
  have hval : ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2 = P.lamDown := by
    rw [norm_matCLM_transpose_sq_eq_dot]
    change dotProduct v (P.gramOuter *ᵥ v) = P.lamDown
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, ← lamDown_def]
  have hne : matCLM ((P.A P.lastIdx)ᵀ) z ≠ 0 := by
    intro h0
    have hz0 : z = 0 := by
      apply ext_inner_left ℝ
      intro y
      obtain ⟨u, hu⟩ := P.aLast_surj y
      have hu' : matCLM (P.A P.lastIdx) u = y := hu
      rw [← hu', inner_matCLM_transpose, h0, inner_zero_right, inner_zero_right]
    rw [hz0, norm_zero, zero_pow two_ne_zero] at hz_norm
    norm_num at hz_norm
  rw [← hval]
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Ordering `λ_down ≤ λ_up`. -/
theorem lamDown_le_lamUp : P.lamDown ≤ P.lamUp := by
  rw [lamDown_def, lamUp_def]
  exact P.isSymm_gramOuter.minEigenvalue_le_maxEigenvalue

/-- Strict positivity `0 < λ_up`. -/
theorem lamUp_pos : 0 < P.lamUp := P.lamDown_pos.trans_le P.lamDown_le_lamUp

/-- The condition number `κ = λ_up / λ_down` satisfies `1 ≤ κ`. -/
theorem one_le_condNum : 1 ≤ P.condNum := by
  rw [condNum_def, one_le_div P.lamDown_pos]
  exact P.lamDown_le_lamUp

/-- Exact spectral-norm identity `‖A_n‖ ^ 2 = λ_up`. -/
theorem norm_matCLM_last_sq : ‖matCLM (P.A P.lastIdx)‖ ^ 2 = P.lamUp := by
  rw [← norm_matCLM_transpose]
  have hle : ‖matCLM ((P.A P.lastIdx)ᵀ)‖ ≤ Real.sqrt P.lamUp := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
    have h := P.norm_transpose_last_sq_le_lamUp_mul z
    rw [← Real.sqrt_sq (norm_nonneg (matCLM ((P.A P.lastIdx)ᵀ) z))]
    exact (Real.sqrt_le_sqrt h).trans_eq
      (by rw [Real.sqrt_mul P.lamUp_pos.le, Real.sqrt_sq (norm_nonneg z)])
  obtain ⟨v, hv1, heig⟩ := P.isSymm_gramOuter.exists_unit_eigenvector_maxEigenvalue
  set z : EuclideanSpace ℝ (Fin P.m) := WithLp.toLp 2 v
  have hz1 : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← dot_self_eq_norm_sq, hv1]
    nlinarith [norm_nonneg z]
  have hval : ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2 = P.lamUp := by
    rw [norm_matCLM_transpose_sq_eq_dot]
    change dotProduct v (P.gramOuter *ᵥ v) = P.lamUp
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, ← lamUp_def]
  have hge : P.lamUp ≤ ‖matCLM ((P.A P.lastIdx)ᵀ)‖ ^ 2 := by
    calc P.lamUp = ‖matCLM ((P.A P.lastIdx)ᵀ) z‖ ^ 2 := hval.symm
      _ ≤ (‖matCLM ((P.A P.lastIdx)ᵀ)‖ * ‖z‖) ^ 2 := by
          have hb := (matCLM ((P.A P.lastIdx)ᵀ)).le_opNorm z
          nlinarith [norm_nonneg (matCLM ((P.A P.lastIdx)ᵀ) z)]
      _ = ‖matCLM ((P.A P.lastIdx)ᵀ)‖ ^ 2 := by rw [hz1, mul_one]
  have hle_sq : ‖matCLM ((P.A P.lastIdx)ᵀ)‖ ^ 2 ≤ P.lamUp := by
    calc ‖matCLM ((P.A P.lastIdx)ᵀ)‖ ^ 2
        ≤ (Real.sqrt P.lamUp) ^ 2 := by nlinarith [norm_nonneg (matCLM ((P.A P.lastIdx)ᵀ))]
      _ = P.lamUp := Real.sq_sqrt P.lamUp_pos.le
  linarith

/-- Rayleigh upper bound `‖A_n u‖ ^ 2 ≤ λ_up * ‖u‖ ^ 2`. -/
theorem norm_last_sq_le_lamUp_mul (u : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    ‖matCLM (P.A P.lastIdx) u‖ ^ 2 ≤ P.lamUp * ‖u‖ ^ 2 := by
  have hb := (matCLM (P.A P.lastIdx)).le_opNorm u
  calc ‖matCLM (P.A P.lastIdx) u‖ ^ 2
      ≤ (‖matCLM (P.A P.lastIdx)‖ * ‖u‖) ^ 2 := by
        nlinarith [norm_nonneg (matCLM (P.A P.lastIdx) u)]
    _ = ‖matCLM (P.A P.lastIdx)‖ ^ 2 * ‖u‖ ^ 2 := by ring
    _ = P.lamUp * ‖u‖ ^ 2 := by rw [P.norm_matCLM_last_sq]

end Problem

/-- Bijective last-block condition (`Condition BI`): `A_n` is bijective and
`κ = λ_up / λ_down < 2`. -/
def ConditionBI (P : Problem) : Prop :=
  Function.Bijective (Matrix.toEuclideanLin (P.A P.lastIdx)) ∧ P.condNum < 2

theorem conditionBI_def (P : Problem) :
    ConditionBI P =
      (Function.Bijective (Matrix.toEuclideanLin (P.A P.lastIdx)) ∧ P.condNum < 2) :=
  Eq.symm rfl

theorem conditionBI_iff {P : Problem} :
    ConditionBI P ↔
      Function.Bijective (Matrix.toEuclideanLin (P.A P.lastIdx)) ∧ P.condNum < 2 :=
  Iff.symm Iff.rfl

/-- Surjective last-block condition (`Condition SU`): `A_n` is surjective. -/
def ConditionSU (P : Problem) : Prop :=
  Function.Surjective (Matrix.toEuclideanLin (P.A P.lastIdx))

theorem conditionSU_def (P : Problem) :
    ConditionSU P = Function.Surjective (Matrix.toEuclideanLin (P.A P.lastIdx)) :=
  Eq.symm rfl

theorem conditionSU_iff {P : Problem} :
    ConditionSU P ↔ Function.Surjective (Matrix.toEuclideanLin (P.A P.lastIdx)) :=
  Iff.symm Iff.rfl

theorem Problem.conditionSU (P : Problem) : ConditionSU P :=
  conditionSU_iff.mpr P.aLast_surj

/-- Under `ConditionBI P`, the smallest eigenvalues of `A_n A_nᵀ` and `A_nᵀ A_n` coincide:
`λ_down = λ_down'`. -/
theorem ConditionBI.lamDown_eq_lamDownPrime {P : Problem} (hBI : ConditionBI P) :
    P.lamDown = P.lamDownPrime := by
  rcases conditionBI_iff.mp hBI with ⟨⟨hinj, _⟩, _⟩
  apply le_antisymm
  · obtain ⟨u, hu1, heig⟩ := P.isSymm_gramInner.exists_unit_eigenvector_minEigenvalue
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hu1; norm_num at hu1
    set w : Fin P.m → ℝ := P.A P.lastIdx *ᵥ u
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlin : Matrix.toEuclideanLin (P.A P.lastIdx) (WithLp.toLp 2 u) = 0 := by
        ext k
        change w k = 0
        exact congrFun hw0 k
      have hu0 := hinj (hlin.trans (map_zero _).symm)
      exact hu_ne (congrArg WithLp.ofLp hu0)
    have hwe : P.gramOuter *ᵥ w = P.lamDownPrime • w := by
      dsimp only [w]
      rw [P.gramOuter_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← P.gramInner_def, heig, Matrix.mulVec_smul, ← P.lamDownPrime_def]
    exact (P.isSymm_gramOuter.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hwe).1
  · obtain ⟨v, hv1, heig⟩ := P.isSymm_gramOuter.exists_unit_eigenvector_minEigenvalue
    set u : Fin (P.d P.lastIdx) → ℝ := (P.A P.lastIdx)ᵀ *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hdot : dotProduct u u = P.lamDown := by
        dsimp only [u]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm, ← P.gramOuter_def, heig, dotProduct_smul, smul_eq_mul, hv1,
          mul_one, ← P.lamDown_def]
      rw [hu0, dotProduct_zero] at hdot
      linarith [P.lamDown_pos]
    have hue : P.gramInner *ᵥ u = P.lamDown • u := by
      dsimp only [u]
      rw [P.gramInner_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← P.gramOuter_def, heig, Matrix.mulVec_smul, ← P.lamDown_def]
    exact (P.isSymm_gramInner.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hue).1

theorem ConditionBI.condNum_mem_Ico {P : Problem} (hBI : ConditionBI P) :
    P.condNum ∈ Set.Ico (1 : ℝ) 2 :=
  ⟨P.one_le_condNum, (conditionBI_iff.mp hBI).2⟩

end ProblemSetup

end Papers.arxiv_2405_03233

end
