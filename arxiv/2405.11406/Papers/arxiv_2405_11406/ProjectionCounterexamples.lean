module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11406.Projections
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Genuine-Carrier Counterexamples for Approximate Projections and Disconnected Safe Sets

Explicit smooth counterexamples on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)`
certifying the sharpness of the critical-point, compact-domain, and inward-connectedness hypotheses
in `Papers.«arxiv-2405.11406».Projections` and `Papers.«arxiv-2405.11406».ExistenceAndComposition`
for `arXiv:2405.11406` (*"FESSNC: Fast Exponentially Stable and Safe Neural Controller"*), under
standard Lean axioms.

## Main declarations
- `counterexample_thm2_bounded_not_mem`: on compact bounded `Metric.closedBall 0 1 ⊆ ℝ¹`, a `C^∞`
  quadratically coercive Lyapunov function with an interior critical point where
  `approxExpStableProj` fails both the generator inequality and Lipschitz continuity.
- `counterexample_thm2_nonvanishing_grad_not_lipschitz`: on compact `Metric.closedBall 0 1 ⊆ ℝ²`, a
  `C^∞` coercive Lyapunov function with `∇ V x ≠ 0` for all `x ≠ 0` where `approxExpStableProj`
  satisfies `ℒ V ≤ c V` everywhere yet fails Lipschitz continuity near `0`.
- `counterexample_thm2_unbounded_mem`: on unbounded `Set.univ ⊆ ℝ¹`, an unstable linear drift and
  quadratic potential where `approxExpStableProj` belongs to `expStableControllers` despite
  unboundedness of the state domain.
- `counterexample_thm4_critical_point_not_mem`: on compact bounded `safeRegion h ⊆ ℝ¹` with
  `0 ∈ interior (safeRegion h)`, a `C^∞` barrier function with an interior critical point where
  `approxSafetyProj` fails the zeroing-barrier safety inequality.
- `counterexample_thm5_disconnected_safeRegion`: on disconnected compact `safeRegion h ⊆ ℝ¹` with
  `0 ∈ interior (safeRegion h)`, an unstable linear drift admitting no common controller in
  `expStableControllers ∩ safeControllerSet` for any `C²` coercive potential function.
- `counterexample_fessncController_unaligned_not_safe`: on compact `safeRegion h ⊆ ℝ²` with
  nonempty `expStableControllers ∩ safeControllerSet`, smooth `h, V` violating `⟪∇ h, ∇ V⟫ ≤ 0`
  where composed `fessncController` exits `safeControllerSet`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2405.11406v1`): Sections 3.2, 4.2,
and 5 (`\label{thm2}`, `\label{thm4}`, `\label{thm5}`, `\label{algo1}`) and Appendices A.2, A.5,
and A.6 (`\label{proof thm2}`, `\label{proof thm4}`, `\label{proof thm5}`).

## Formalization notes
Certifies on canonical `EuclideanSpace` carriers why `\label{thm2}`, `\label{thm4}`,
`\label{thm5}`, and sequential composition `\label{algo1}` in `arXiv:2405.11406v1` require the
critical-point, compact-domain, inward-connectedness, and gradient-alignment hypotheses proved in
`Projections` and `ExistenceAndComposition`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter Finset ProbabilityTheory Set TauCeti Topology
open scoped NNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace

section Counterexamples

private lemma hasGradientAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (EuclideanSpace.single i 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  convert hf using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasGradientAt_comp_coord {d : ℕ} (i : Fin d) {φ : ℝ → ℝ} {φ' : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (hφ : HasDerivAt φ φ' (x i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y i))
      (φ' • EuclideanSpace.single i 1) x :=
  HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (x := x)
    hφ (hasGradientAt_coord i x)

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_single {d : ℕ} (i : Fin d) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ j : Fin d, ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d)) j‖ ^ 2) =
      a ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- **Forward bounded-domain counterexample**: on compact bounded `Metric.closedBall 0 1` in `ℝ¹`,
`V(x) = x₀⁴ - (4/3) x₀³ + (1/2) x₀²` is `C^∞`, vanishes at `0`, and satisfies
`(1/18) ‖x‖² ≤ V(x)` globally, yet for `f = 0, g = 0, u = 0, c = -1`, `approxExpStableProj`
violates both `ℒ V ≤ c V` (at `x = 1/2` where `∇ V(1/2) = 0`) and `LipschitzOnWith` on
`Metric.closedBall 0 1`, hence is not in `expStableControllers`. -/
theorem counterexample_thm2_bounded_not_mem :
    let Xset : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ (x 0) ^ 4 - (4 / 3 : ℝ) * (x 0) ^ 3 + (1 / 2 : ℝ) * (x 0) ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := 0
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    Bornology.IsBounded Xset ∧ IsCompact Xset ∧ ContDiff ℝ (⊤ : ℕ∞) V ∧ V 0 = 0 ∧
      (∀ x, (1 / 18 : ℝ) * ‖x‖ ^ 2 ≤ V x) ∧ IsEquilibrium f g 0 ∧ LipschitzOnWith 0 u Xset ∧
      (∃ x ∈ Xset, ¬ derivativeOperator f g (approxExpStableProj f g V (-1) u) V x ≤
        (-1) * V x) ∧
      (¬ ∃ K : NNReal, LipschitzOnWith K (approxExpStableProj f g V (-1) u) Xset) ∧
      approxExpStableProj f g V (-1) u ∉ expStableControllers f g V (-1) Xset := by
  intro Xset V f g u
  have hgradV : ∀ x, ∇ V x =
      ((x 0) * (2 * x 0 - 1) ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro x
    have hd0 := (((hasDerivAt_pow 4 (x 0)).sub
      ((hasDerivAt_pow 3 (x 0)).const_mul (4 / 3 : ℝ))).add
      ((hasDerivAt_pow 2 (x 0)).const_mul (1 / 2 : ℝ)))
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 - (4 / 3 : ℝ) * t ^ 3 + (1 / 2 : ℝ) * t ^ 2)
        (x 0 * (2 * x 0 - 1) ^ 2) (x 0) := by
      rw [show x 0 * (2 * x 0 - 1) ^ 2 =
        ↑4 * x 0 ^ (4 - 1) - 4 / 3 * (↑3 * x 0 ^ (3 - 1)) + 1 / 2 * (↑2 * x 0 ^ (2 - 1)) by
        push_cast; ring]
      exact hd0
    exact (hasGradientAt_comp_coord 0 x hd).gradient
  have hcoerc : ∀ x, (1 / 18 : ℝ) * ‖x‖ ^ 2 ≤ V x := fun x ↦ by
    rw [norm_fin_one, sq_abs]; dsimp only [V]; nlinarith [sq_nonneg ((x 0) * (x 0 - 2 / 3))]
  have hhalf_mem : EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) ∈ Xset := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_single]; norm_num
  have hfail_ineq : ¬ derivativeOperator f g (approxExpStableProj f g V (-1) u) V
      (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) ≤
      (-1) * V (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) := by
    set xh := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    have hxh0 : xh 0 = 1 / 2 := by simp [xh]
    have hg0 : ∇ V xh = 0 := by rw [hgradV xh, hxh0]; norm_num
    have hVx : V xh = 1 / 48 := by dsimp only [V]; rw [hxh0]; norm_num
    rw [derivativeOperator_apply, hg0, inner_zero_left, hVx]; simp [g]
  have hnot_lip : ¬ ∃ K : NNReal, LipschitzOnWith K (approxExpStableProj f g V (-1) u) Xset := by
    rintro ⟨K, hK⟩; rw [lipschitzOnWith_iff_dist_le_mul] at hK
    set δ : ℝ := min (1 / 2) (1 / (300 * ((K : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    set xt := EuclideanSpace.single (0 : Fin 1) (1 / 2 + δ)
    set xh := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    have hxt0 : xt 0 = 1 / 2 + δ := by simp [xt]
    have hxh0 : xh 0 = 1 / 2 := by simp [xh]
    have hxt_mem : xt ∈ Xset := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_single, abs_of_nonneg (by linarith)]
      linarith
    have hph : approxExpStableProj f g V (-1) u xh = 0 := by
      have hg0 : ∇ V xh = 0 := by rw [hgradV xh, hxh0]; norm_num
      simp [approxExpStableProj_apply, u, hg0]
    have hVxt : 1 / 72 ≤ V xt := by
      have hc := hcoerc xt; rw [norm_fin_one, hxt0, sq_abs] at hc; nlinarith
    have hgxt_norm : ‖∇ V xt‖ = (1 / 2 + δ) * (2 * δ) ^ 2 := by
      rw [hgradV xt, hxt0, norm_smul, norm_single, abs_one, mul_one, Real.norm_eq_abs,
        show 2 * (1 / 2 + δ) - 1 = 2 * δ by ring,
        abs_of_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))]
    have hpt_norm : 1 / (288 * δ ^ 2) ≤ ‖approxExpStableProj f g V (-1) u xt‖ := by
      have hL0 : derivativeOperator f g u V xt = 0 := by simp [f, g, u]
      have hpos_V : 0 ≤ V xt := by linarith
      have hgn_pos : 0 < ‖∇ V xt‖ := by rw [hgxt_norm]; positivity
      rw [approxExpStableProj_apply, hL0]
      simp only [u, Pi.zero_apply, zero_sub, neg_mul, one_mul, sub_neg_eq_add, zero_add,
        max_eq_right hpos_V, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hpos_V (sq_nonneg _))]
      rw [show V xt / ‖∇ V xt‖ ^ 2 * ‖∇ V xt‖ = V xt / ‖∇ V xt‖ by field_simp [hgn_pos.ne'],
        hgxt_norm, div_le_div_iff₀ (by positivity) (by rw [← hgxt_norm]; exact hgn_pos)]
      nlinarith [sq_nonneg δ]
    have hdist_xt_xh : dist xt xh = δ := by
      rw [dist_eq_norm, show xt - xh = EuclideanSpace.single (0 : Fin 1) δ by
        ext i; fin_cases i; simp [xt, xh], norm_single, abs_of_nonneg hδ_pos.le]
    have hlip_bd := hK xt hxt_mem xh hhalf_mem
    rw [hph, dist_zero_right, hdist_xt_xh] at hlip_bd
    have hcomb : 1 / (288 * δ ^ 2) ≤ K * δ := hpt_norm.trans hlip_bd
    have h1 : 1 ≤ 288 * (K : ℝ) * δ ^ 3 := by
      have := (div_le_iff₀ (by positivity : 0 < 288 * δ ^ 2)).mp hcomb
      linarith [show (K : ℝ) * δ * (288 * δ ^ 2) = 288 * (K : ℝ) * δ ^ 3 by ring]
    have hδ_k : δ ≤ 1 / (300 * ((K : ℝ) + 1)) := min_le_right _ _
    have hK_δ : (K : ℝ) * δ < 1 / 288 := by
      have hmul : (K : ℝ) * δ ≤ (K : ℝ) / (300 * ((K : ℝ) + 1)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hδ_k K.coe_nonneg
      have hlt : (K : ℝ) / (300 * ((K : ℝ) + 1)) < 1 / 288 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [K.coe_nonneg]
      exact hmul.trans_lt hlt
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [K.coe_nonneg]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) V := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact ((hc.pow 4).sub (contDiff_const.mul (hc.pow 3))).add (contDiff_const.mul (hc.pow 2))
  refine ⟨Metric.isBounded_closedBall, isCompact_closedBall 0 1, hsmooth, by simp [V], hcoerc,
    by simp [f, g], ?_, ⟨_, hhalf_mem, hfail_ineq⟩, hnot_lip, ?_⟩
  · simp [u]
  · rw [mem_expStableControllers_iff, isExpStableController_iff]
    exact fun h ↦ hnot_lip h.1

/-- **Nonvanishing-gradient 2D counterexample**: on compact `Metric.closedBall 0 1` in `ℝ²`,
`V(x₀, x₁) = x₀⁴ + x₁⁴ + x₁²` is `C^∞`, satisfies `(1/2) ‖x‖⁴ ≤ V(x)` globally, and has
`∇ V x ≠ 0` for all `x ≠ 0` (so `approxExpStableProj` satisfies `ℒ V ≤ c V` everywhere), yet for
`f = 0, g = 0, u = 0, c = -1`, `approxExpStableProj` is still not Lipschitz on
`Metric.closedBall 0 1` because `‖∇ V x‖` lacks a linear lower bound near `0`. -/
theorem counterexample_thm2_nonvanishing_grad_not_lipschitz :
    let Xset : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 4 + (x 1) ^ 4 + (x 1) ^ 2
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := 0
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    IsCompact Xset ∧ ContDiff ℝ (⊤ : ℕ∞) V ∧ V 0 = 0 ∧
      (∀ x, (1 / 2 : ℝ) * ‖x‖ ^ 4 ≤ V x) ∧ (∀ x ≠ 0, ∇ V x ≠ 0) ∧
      (∀ x ∈ Xset, derivativeOperator f g (approxExpStableProj f g V (-1) u) V x ≤ (-1) * V x) ∧
      approxExpStableProj f g V (-1) u ∉ expStableControllers f g V (-1) Xset := by
  intro Xset V f g u
  have hgradV : ∀ x, ∇ V x =
      (4 * (x 0) ^ 3) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (4 * (x 1) ^ 3 + 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro x
    have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4)
        ((4 * (x 0) ^ 3) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * (x 0) ^ 3) (x 0) := by
        simpa using hasDerivAt_pow 4 (x 0)
      exact hasGradientAt_comp_coord 0 x hd
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 4 + (y 1) ^ 2)
        ((4 * (x 1) ^ 3 + 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
      have hd0 := (hasDerivAt_pow 4 (x 1)).add (hasDerivAt_pow 2 (x 1))
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 + t ^ 2) (4 * (x 1) ^ 3 + 2 * x 1) (x 1) := by
        rw [show 4 * (x 1) ^ 3 + 2 * x 1 =
          ↑4 * (x 1) ^ (4 - 1) + ↑2 * (x 1) ^ (2 - 1) by push_cast; ring]
        exact hd0
      exact hasGradientAt_comp_coord 1 x hd
    have hsum : HasGradientAt V
        ((4 * (x 0) ^ 3) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (4 * (x 1) ^ 3 + 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at h0 h1 ⊢
      rw [map_add]
      convert h0.add h1 using 1
      ext y; dsimp only [V, Pi.add_apply]; ring
    exact hsum.gradient
  have hgradV0 : ∀ x, ∇ V x 0 = 4 * (x 0) ^ 3 := fun x ↦ by rw [hgradV x]; simp
  have hgradV1 : ∀ x, ∇ V x 1 = 4 * (x 1) ^ 3 + 2 * x 1 := fun x ↦ by rw [hgradV x]; simp
  have hcoerc : ∀ x, (1 / 2 : ℝ) * ‖x‖ ^ 4 ≤ V x := by
    intro x
    have hns := norm_sq_fin_two x
    have h4 : ‖x‖ ^ 4 = ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 := by
      calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
        _ = ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 := by rw [hns]
    rw [h4]; dsimp only [V]
    nlinarith [sq_nonneg ((x 0) ^ 2 - (x 1) ^ 2), sq_nonneg (x 1)]
  have hnz : ∀ x ≠ 0, ∇ V x ≠ 0 := by
    intro x hx h0
    have hx0 : x 0 = 0 := by
      have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      rw [hgradV0 x] at hi
      change 4 * (x 0) ^ 3 = 0 at hi
      by_contra hne
      exact pow_ne_zero 3 hne (by linarith)
    have hx1 : x 1 = 0 := by
      have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
      rw [hgradV1 x] at hi
      change 4 * (x 1) ^ 3 + 2 * x 1 = 0 at hi
      nlinarith [sq_nonneg (x 1)]
    apply hx; ext i; fin_cases i
    · exact hx0
    · exact hx1
  have hineq_all : ∀ x ∈ Xset,
      derivativeOperator f g (approxExpStableProj f g V (-1) u) V x ≤ (-1) * V x := by
    intro x _
    refine derivativeOperator_approxExpStableProj_le f g ?_
    by_cases hx0 : x = 0
    · subst hx0; right; simp [f, g, u, V]
    · exact Or.inl (hnz x hx0)
  have hnot_mem : approxExpStableProj f g V (-1) u ∉ expStableControllers f g V (-1) Xset := by
    rw [mem_expStableControllers_iff, isExpStableController_iff]
    rintro ⟨⟨K, hK⟩, _⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hK
    set t : ℝ := min (1 / 2) (1 / (6 * ((K : ℝ) + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    set yt : EuclideanSpace ℝ (Fin 2) := t • EuclideanSpace.single 0 1
    set zt : EuclideanSpace ℝ (Fin 2) :=
      t • EuclideanSpace.single 0 1 + (t ^ 3) • EuclideanSpace.single 1 1
    have hyt_mem : yt ∈ Xset := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hns := norm_sq_fin_two yt; simp [yt] at hns; nlinarith [norm_nonneg yt]
    have hzt_mem : zt ∈ Xset := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hns := norm_sq_fin_two zt; simp [zt] at hns
      have ht6 : t ^ 6 ≤ 1 / 64 := by
        have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [sq_nonneg (t ^ 2)]
      nlinarith [norm_nonneg zt]
    have hdist_yz : dist zt yt = t ^ 3 := by
      have hsub : zt - yt = (t ^ 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        simp [zt, yt]
      rw [dist_eq_norm, hsub, norm_smul, norm_single, abs_one, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hpy1 : approxExpStableProj f g V (-1) u yt 1 = 0 := by
      have hg1 : ∇ V yt 1 = 0 := by rw [hgradV1 yt]; simp [yt]
      simp [approxExpStableProj_apply, u, hg1]
    have hpz1_lb : t / 26 ≤ |approxExpStableProj f g V (-1) u zt 1| := by
      have hL0 : derivativeOperator f g u V zt = 0 := by simp [f, g, u]
      have hVz_pos : 0 ≤ V zt := (by positivity : (0 : ℝ) ≤ (1 / 2) * ‖zt‖ ^ 4).trans (hcoerc zt)
      have hVz_ge : t ^ 4 ≤ V zt := by
        dsimp only [V]
        have hz0 : zt 0 = t := by simp [zt]
        have hz1 : zt 1 = t ^ 3 := by simp [zt]
        rw [hz0, hz1]
        linarith [show (0 : ℝ) ≤ (t ^ 3) ^ 4 + (t ^ 3) ^ 2 by positivity]
      have hgz1_ge : 2 * t ^ 3 ≤ ∇ V zt 1 := by
        have hz1 : zt 1 = t ^ 3 := by simp [zt]
        rw [hgradV1 zt, hz1]
        linarith [show (0 : ℝ) ≤ (t ^ 3) ^ 3 by positivity]
      have hgn_sq_ub : ‖∇ V zt‖ ^ 2 ≤ 52 * t ^ 6 := by
        rw [norm_sq_fin_two (∇ V zt), hgradV0 zt, hgradV1 zt]
        have hz0 : zt 0 = t := by simp [zt]
        have hz1 : zt 1 = t ^ 3 := by simp [zt]
        rw [hz0, hz1]
        have ht6_le : t ^ 6 ≤ 1 := by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        have ht9_le : (t ^ 3) ^ 3 ≤ t ^ 3 := by
          calc (t ^ 3) ^ 3 = t ^ 3 * t ^ 6 := by ring
            _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht6_le (by positivity)
            _ = t ^ 3 := mul_one _
        have hlin_ub : 4 * (t ^ 3) ^ 3 + 2 * t ^ 3 ≤ 6 * t ^ 3 := by linarith
        have hlin_nn : 0 ≤ 4 * (t ^ 3) ^ 3 + 2 * t ^ 3 := by positivity
        have hsq_ub : (4 * (t ^ 3) ^ 3 + 2 * t ^ 3) ^ 2 ≤ (6 * t ^ 3) ^ 2 :=
          pow_le_pow_left₀ hlin_nn hlin_ub 2
        linarith
      have hgn_sq_pos : 0 < ‖∇ V zt‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hnz zt (fun hz ↦ by
          have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hz
          simp [zt, ht_pos.ne'] at this)))
      have hp1 : approxExpStableProj f g V (-1) u zt 1 =
          -(V zt * ∇ V zt 1 / ‖∇ V zt‖ ^ 2) := by
        have hvec := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (approxExpStableProj_apply f g V (-1) u zt)
        rw [hL0] at hvec
        simp only [u, Pi.zero_apply, zero_sub, neg_mul, one_mul, sub_neg_eq_add, zero_add,
          max_eq_right hVz_pos] at hvec
        rw [hvec]
        change -((V zt / ‖∇ V zt‖ ^ 2) * ∇ V zt 1) = -(V zt * ∇ V zt 1 / ‖∇ V zt‖ ^ 2)
        ring
      have hgz1_nn : 0 ≤ ∇ V zt 1 := by
        have : (0 : ℝ) ≤ 2 * t ^ 3 := by positivity
        exact this.trans hgz1_ge
      rw [hp1, abs_neg, abs_div, abs_mul, abs_of_nonneg hVz_pos, abs_of_nonneg hgz1_nn,
        abs_of_pos hgn_sq_pos]
      rw [div_le_div_iff₀ (by norm_num) hgn_sq_pos]
      have hmul : t ^ 4 * (2 * t ^ 3) ≤ V zt * ∇ V zt 1 :=
        mul_le_mul hVz_ge hgz1_ge (by positivity) hVz_pos
      nlinarith
    have hcoord_le : |approxExpStableProj f g V (-1) u zt 1| ≤
        dist (approxExpStableProj f g V (-1) u zt) (approxExpStableProj f g V (-1) u yt) := by
      set diff := approxExpStableProj f g V (-1) u zt - approxExpStableProj f g V (-1) u yt
      have hd1 : diff 1 = approxExpStableProj f g V (-1) u zt 1 := by
        change approxExpStableProj f g V (-1) u zt 1 - approxExpStableProj f g V (-1) u yt 1 = _
        rw [hpy1, sub_zero]
      have hsq_le : (diff 1) ^ 2 ≤ ‖diff‖ ^ 2 := by
        rw [norm_sq_fin_two diff]; linarith [sq_nonneg (diff 0)]
      rw [dist_eq_norm, ← hd1, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg diff)]
      exact Real.sqrt_le_sqrt hsq_le
    have hlip := (hpz1_lb.trans hcoord_le).trans (hK zt hzt_mem yt hyt_mem)
    rw [hdist_yz] at hlip
    have h1 : 1 ≤ 26 * (K : ℝ) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlip (by positivity : (0 : ℝ) ≤ 26 / t)
      field_simp [ht_pos.ne'] at this
      linarith
    have ht_ub : t ≤ 1 / (6 * ((K : ℝ) + 1)) := min_le_right _ _
    have hKt : (K : ℝ) * t ^ 2 ≤ 1 / 36 := by
      have ht2 : t ^ 2 ≤ 1 / (36 * ((K : ℝ) + 1) ^ 2) := by
        have hsq := pow_le_pow_left₀ ht_pos.le ht_ub 2
        simpa [div_pow, show (6 : ℝ) ^ 2 = 36 by norm_num, mul_pow] using hsq
      calc (K : ℝ) * t ^ 2 ≤ (K : ℝ) / (36 * ((K : ℝ) + 1) ^ 2) := by
            simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ht2 K.coe_nonneg
        _ ≤ 1 / 36 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [K.coe_nonneg]
    linarith
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) V := by
    have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact ((hc0.pow 4).add (hc1.pow 4)).add (hc1.pow 2)
  exact ⟨isCompact_closedBall 0 1, hsmooth, by simp [V], hcoerc, hnz, hineq_all, hnot_mem⟩

/-- **Reverse unbounded-domain counterexample**: on unbounded `Set.univ` in `ℝ¹` with unstable
drift `f(x) = x`, `g = 0`, quadratic potential `V(x) = (1/2) ‖x‖²`, `c = -1`, and unprojected
`u = 0 ∉ expStableControllers`, `approxExpStableProj` equals the globally Lipschitz linear feedback
`x ↦ (-3/2) • x` and belongs to `expStableControllers` despite `Set.univ` being unbounded. -/
theorem counterexample_thm2_unbounded_mem :
    let Xset : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    ¬ Bornology.IsBounded Xset ∧ u ∉ expStableControllers f g V (-1) Xset ∧
      approxExpStableProj f g V (-1) u = (fun x ↦ (-3 / 2 : ℝ) • x) ∧
      approxExpStableProj f g V (-1) u ∈ expStableControllers f g V (-1) Xset := by
  intro Xset f g V u
  have hgradV : ∀ x, ∇ V x = x := fun x ↦ by
    simpa [V] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hunbdd : ¬ Bornology.IsBounded Xset := by
    intro hbd
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    set xR := EuclideanSpace.single (0 : Fin 1) (max 0 R + 1)
    have hmem := Metric.mem_closedBall.mp (hR (mem_univ xR))
    rw [dist_zero_right, norm_single, abs_of_nonneg (by positivity)] at hmem
    linarith [le_max_right 0 R]
  have hu_not_mem : u ∉ expStableControllers f g V (-1) Xset := by
    rw [mem_expStableControllers_iff, isExpStableController_iff]
    rintro ⟨_, hineq⟩
    set e0 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have h1 := hineq e0 (mem_univ _)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    rw [derivativeOperator_apply, hgradV, controlledDrift_apply] at h1
    dsimp only [f, g, u, V] at h1
    rw [Pi.zero_apply, add_zero, real_inner_self_eq_norm_sq, Pi.zero_apply, Matrix.transpose_zero,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, he0_norm] at h1
    linarith
  have hproj_eq : approxExpStableProj f g V (-1) u = fun x ↦ (-3 / 2 : ℝ) • x := by
    ext x i
    by_cases hx0 : x = 0
    · subst hx0; simp [approxExpStableProj_apply, f, g, u, V]
    · have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
      have hLV : derivativeOperator f g u V x - (-1) * V x = (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
        rw [derivativeOperator_apply, hgradV, controlledDrift_apply]
        dsimp only [f, g, u, V]
        rw [Pi.zero_apply, add_zero, real_inner_self_eq_norm_sq, Pi.zero_apply,
          Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
        ring
      have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
      rw [approxExpStableProj_apply, hLV, hgradV, max_eq_right hnn, mul_div_assoc,
        div_self hn2, mul_one]
      change 0 - (3 / 2 : ℝ) * x i = (-3 / 2 : ℝ) * x i
      ring
  refine ⟨hunbdd, hu_not_mem, hproj_eq, ?_⟩
  rw [hproj_eq, mem_expStableControllers_iff, isExpStableController_iff]
  refine ⟨⟨Real.toNNReal (3 / 2), LipschitzOnWith.of_dist_le' (K := 3 / 2) fun x _ y _ ↦ ?_⟩,
    fun x _ ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    norm_num
  · rw [derivativeOperator_apply, hgradV, controlledDrift_apply]
    have hlin : f x + (-3 / 2 : ℝ) • x = (-1 / 2 : ℝ) • x := by
      dsimp only [f]; ext j; simp; ring
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [g, V]; simp; linarith [sq_nonneg ‖x‖]

/-- **Safety critical-point counterexample**: for `h(x) = 1 - (x₀ - 1/2)²` on `ℝ¹`, `safeRegion h`
is compact and bounded (`[-1/2, 3/2]`) with `0 ∈ interior (safeRegion h)`, `f = 0`,
`g(x) = [[4 x₀]]` (`IsEquilibrium f g 0`), `u = 0`, and `α(s) = s` (`ODE.IsClassK α`), yet
`approxSafetyProj f g h α u ∉ safeControllerSet f g h α (safeRegion h)` because `∇ h(1/2) = 0`
while `-ℒ_0 h(1/2) - α(h(1/2)) = 3 > 0`. -/
theorem counterexample_thm4_critical_point_not_mem :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0 - 1 / 2) ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ 4 * x 0
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let α : ℝ → ℝ := fun s ↦ s
    Bornology.IsBounded (safeRegion h) ∧ IsCompact (safeRegion h) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (safeRegion h) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ IsEquilibrium f g 0 ∧ ODE.IsClassK α ∧
      approxSafetyProj f g h α u ∉ safeControllerSet f g h α (safeRegion h) := by
  intro h f g u α
  have hcont_h : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact contDiff_const.sub ((hc.sub contDiff_const).pow 2)
  have hsub_ball : safeRegion h ⊆ Metric.closedBall 0 (3 / 2) := by
    intro x hx
    rw [mem_safeRegion_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, abs_le]
    dsimp only [h] at hx
    constructor <;> nlinarith
  have hcpt : IsCompact (safeRegion h) :=
    (isCompact_closedBall 0 (3 / 2)).of_isClosed_subset (isClosed_safeRegion hcont_h.continuous)
      hsub_ball
  have h0int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (safeRegion h) := by
    apply safeStrictRegion_subset_interior_safeRegion hcont_h.continuous
    rw [mem_safeStrictRegion_iff]
    dsimp only [h]; simp; norm_num
  have hEq : IsEquilibrium f g 0 := by
    rw [isEquilibrium_iff]; refine ⟨rfl, ?_⟩; ext i j; simp [g]
  have hαK : ODE.IsClassK α := ODE.isClassK_id
  refine ⟨hcpt.isBounded, hcpt, h0int, hcont_h, hEq, hαK, ?_⟩
  rw [mem_safeControllerSet_iff, isSafeController_iff]
  rintro ⟨_, hineq⟩
  set xc := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
  have hxc0 : xc 0 = 1 / 2 := by simp [xc]
  have hxc_mem : xc ∈ safeRegion h := by
    rw [mem_safeRegion_iff]; dsimp only [h]; rw [hxc0]; norm_num
  have hfd1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ h x = (-2 * (x 0 - 1 / 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    intro x
    have hd0 := (hasDerivAt_const (x 0) (1 : ℝ)).sub
      (((hasDerivAt_id (x 0)).sub (hasDerivAt_const (x 0) (1 / 2 : ℝ))).pow 2)
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - (t - 1 / 2) ^ 2) (-2 * (x 0 - 1 / 2)) (x 0) := by
      rw [show -2 * (x 0 - 1 / 2) =
        0 - ↑2 * (x 0 - 1 / 2) ^ (2 - 1) * (1 - 0) by push_cast; ring]
      exact hd0
    exact (hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).fderiv
  have hgrad_xc : ∇ h xc = 0 := by
    rw [TauCeti.gradient_eq_zero_iff, hfd1 xc, hxc0]; norm_num
  have hhess_xc : hessianMatrix h xc 0 0 = -2 := by
    rw [hessianMatrix_apply]
    have hfun : fderiv ℝ h = fun x ↦
        (-2 * (x 0 - 1 / 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := funext hfd1
    rw [hfun]
    have hsc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ -2 * (x 0 - 1 / 2))
        ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) xc := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t + 1) (-2) (xc 0) := by
        simpa using ((hasDerivAt_id (xc 0)).const_mul (-2 : ℝ)).add_const (1 : ℝ)
      have hcomp := hlin.comp_hasFDerivAt xc
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := xc))
      have heq_fn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ -2 * (x 0 - 1 / 2)) =
          (fun t : ℝ ↦ -2 * t + 1) ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
        ext x; change -2 * (x 0 - 1 / 2) = -2 * x 0 + 1; ring
      rwa [← heq_fn] at hcomp
    have hsm := (hsc.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).fderiv
    rw [hsm]; simp
  have hbad := hineq xc hxc_mem
  rw [derivativeOperator_apply, hgrad_xc, inner_zero_left, zero_add] at hbad
  simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    g, Matrix.of_apply, hxc0, hhess_xc, α, h] at hbad
  norm_num at hbad

/-- **Disconnected compact safe-region counterexample**: for
`h(x) = -(x₀ + 1)(x₀ - 1)(x₀ - 2)(x₀ - 3)` on `ℝ¹`, `safeRegion h = [-1, 1] ∪ [2, 3]` is compact
and bounded with `0 ∈ interior (safeRegion h)` and `ContDiff ℝ ⊤ h`, yet for unstable drift
`f(x) = x`, `g = 0`, and `α = id`, no `C²` coercive potential function `V` with `V 0 = 0` and
`c < 0` admits a controller in `expStableControllers ∩ safeControllerSet`. -/
theorem counterexample_thm5_disconnected_safeRegion :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ -(x 0 + 1) * (x 0 - 1) * (x 0 - 2) * (x 0 - 3)
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := 0
    let α : ℝ → ℝ := fun s ↦ s
    Bornology.IsBounded (safeRegion h) ∧ IsCompact (safeRegion h) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (safeRegion h) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ ODE.IsClassK α ∧ IsEquilibrium f g 0 ∧
      ∀ (V : EuclideanSpace ℝ (Fin 1) → ℝ) (ε p c : ℝ),
        ContDiff ℝ 2 V → V 0 = 0 → 0 < ε → 0 < p →
        (∀ x ∈ safeRegion h, ε * ‖x‖ ^ p ≤ V x) → c < 0 →
        expStableControllers f g V c (safeRegion h) ∩
          safeControllerSet f g h α (safeRegion h) = ∅ := by
  intro h f g α
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hcont_h : ContDiff ℝ (⊤ : ℕ∞) h :=
    (((hc0.add contDiff_const).neg.mul (hc0.sub contDiff_const)).mul
      (hc0.sub contDiff_const)).mul (hc0.sub contDiff_const)
  have hsub_ball : safeRegion h ⊆ Metric.closedBall 0 3 := by
    intro x hx
    rw [mem_safeRegion_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, abs_le]
    have hfac : h x = -(((x 0 + 1) * (x 0 - 1)) * ((x 0 - 2) * (x 0 - 3))) := by
      dsimp only [h]; ring
    refine ⟨?_, ?_⟩ <;> by_contra hbd
    · have hp1 : 0 < (x 0 + 1) * (x 0 - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hp2 : 0 < (x 0 - 2) * (x 0 - 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith [mul_pos hp1 hp2]
    · have hp1 : 0 < (x 0 + 1) * (x 0 - 1) := mul_pos (by linarith) (by linarith)
      have hp2 : 0 < (x 0 - 2) * (x 0 - 3) := mul_pos (by linarith) (by linarith)
      linarith [mul_pos hp1 hp2]
  have hcpt : IsCompact (safeRegion h) :=
    (isCompact_closedBall 0 3).of_isClosed_subset (isClosed_safeRegion hcont_h.continuous) hsub_ball
  have h0int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (safeRegion h) :=
    safeStrictRegion_subset_interior_safeRegion hcont_h.continuous
      ((mem_safeStrictRegion_iff h 0).mpr (by simp [h]))
  have hgrad_h : ∀ x, ∇ h x =
      (-4 * (x 0) ^ 3 + 15 * (x 0) ^ 2 - 10 * x 0 - 5) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro x
    have hpoly : h = fun y : EuclideanSpace ℝ (Fin 1) ↦
        -(y 0) ^ 4 + 5 * (y 0) ^ 3 - 5 * (y 0) ^ 2 - 5 * y 0 + 6 := by ext y; dsimp only [h]; ring
    rw [hpoly]
    have hd0 := (((((hasDerivAt_pow 4 (x 0)).neg).add ((hasDerivAt_pow 3 (x 0)).const_mul 5)).sub
      ((hasDerivAt_pow 2 (x 0)).const_mul 5)).sub ((hasDerivAt_id (x 0)).const_mul 5)).add_const 6
    have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 4 + 5 * t ^ 3 - 5 * t ^ 2 - 5 * t + 6)
        (-4 * (x 0) ^ 3 + 15 * (x 0) ^ 2 - 10 * x 0 - 5) (x 0) := by
      rw [show -4 * (x 0) ^ 3 + 15 * (x 0) ^ 2 - 10 * x 0 - 5 = -(↑4 * (x 0) ^ (4 - 1)) +
        5 * (↑3 * (x 0) ^ (3 - 1)) - 5 * (↑2 * (x 0) ^ (2 - 1)) - 5 * 1 by push_cast; ring]
      exact hd0
    exact (hasGradientAt_comp_coord 0 x hd).gradient
  refine ⟨hcpt.isBounded, hcpt, h0int, hcont_h, ODE.isClassK_id,
    (isEquilibrium_iff f g 0).mpr ⟨rfl, rfl⟩, fun V ε p c _ _ hε _ hcoerc hc ↦ ?_⟩
  ext u; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hes hsf
  obtain ⟨⟨Ku, hKu⟩, hsafe⟩ := (isSafeController_iff f g h α (safeRegion h) u).mp
    ((mem_safeControllerSet_iff f g h α (safeRegion h) u).mp hsf)
  set γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hγ_coord : ∀ t, γ t 0 = t := fun t ↦ by simp [γ]
  have hγ_maps : MapsTo γ (Icc 2 3) (safeRegion h) := fun t ht ↦ by
    rw [mem_safeRegion_iff, show h (γ t) = ((t + 1) * (t - 1)) * ((t - 2) * (3 - t)) by
      dsimp only [h]; rw [hγ_coord]; ring]
    exact mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.1]))
      (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))
  set φ : ℝ → ℝ := fun t ↦ t + u (γ t) 0
  have hφ_cont : ContinuousOn φ (Icc 2 3) := continuousOn_id.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
      (hKu.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hγ_maps))
  have hφ2 : 0 ≤ φ 2 := by
    have hs2 := hsafe (γ 2) (hγ_maps ⟨by norm_num, by norm_num⟩)
    rw [derivativeOperator_apply, show ∇ h (γ 2) = (3 : ℝ) • EuclideanSpace.single 0 1 by
      rw [hgrad_h, hγ_coord]; norm_num, show h (γ 2) = 0 by dsimp only [h]; rw [hγ_coord]; norm_num,
      controlledDrift_apply, real_inner_smul_left] at hs2
    simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, Pi.add_apply,
      WithLp.ofLp_add, f, g, α, hγ_coord, Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero, add_zero, sub_zero] at hs2
    change -(3 * φ 2) ≤ 0 at hs2; linarith
  have hφ3 : φ 3 ≤ 0 := by
    have hs3 := hsafe (γ 3) (hγ_maps ⟨by norm_num, by norm_num⟩)
    rw [derivativeOperator_apply, show ∇ h (γ 3) = (-8 : ℝ) • EuclideanSpace.single 0 1 by
      rw [hgrad_h, hγ_coord]; norm_num, show h (γ 3) = 0 by dsimp only [h]; rw [hγ_coord]; norm_num,
      controlledDrift_apply, real_inner_smul_left] at hs3
    simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, Pi.add_apply,
      WithLp.ofLp_add, f, g, α, hγ_coord, Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero, add_zero, sub_zero] at hs3
    change -(-8 * φ 3) ≤ 0 at hs3; linarith
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hφ_cont ⟨hφ3, hφ2⟩
  have hcd0 : controlledDrift f u (γ tStar) = 0 := by
    ext i; fin_cases i; simpa [controlledDrift_apply, f, hγ_coord, φ] using htStar_eq
  have hL0 : derivativeOperator f g u V (γ tStar) = 0 := by
    rw [derivativeOperator_apply, hcd0, inner_zero_right, zero_add]; simp [g]
  have hnorm_pos : 0 < ‖γ tStar‖ := by
    rw [norm_fin_one, hγ_coord, abs_of_pos (by linarith [htStar_mem.1])]; linarith [htStar_mem.1]
  have hV_pos : 0 < V (γ tStar) :=
    (mul_pos hε (Real.rpow_pos_of_pos hnorm_pos p)).trans_le (hcoerc _ (hγ_maps htStar_mem))
  have hV_ineq := ((isExpStableController_iff f g V c (safeRegion h) u).mp
    ((mem_expStableControllers_iff f g V c (safeRegion h) u).mp hes)).2 _ (hγ_maps htStar_mem)
  rw [hL0] at hV_ineq
  linarith [mul_neg_of_neg_of_pos hc hV_pos]

/-- **Unaligned sequential composition counterexample (`Section 4.2` & `Algorithm 1`)**: on `ℝ²`
with `h(x) = 122/100 - (10 x₀² + x₁²)`, coercive quadratic `V(x) = (10 x₀ - 3 x₁)² + (1/10) x₁²`,
drift `f(x) = (10 ‖x‖² - 1) x`, `g = 0`, `u = 0`, `α = id`, and `c = -1`, every compact-domain and
active-locus hypothesis of `fessncController_mem_intersection` except `⟪∇ h, ∇ V⟫ ≤ 0` holds and
`expStableControllers ∩ safeControllerSet` is nonempty (via `-15 • x`), yet at `x = (1/5, 9/10)`
we have `⟪∇ h x, ∇ V x⟫ > 0` and
`fessncController f g V (-1) h α u ∉ safeControllerSet f g h α (safeRegion h)`. -/
theorem counterexample_fessncController_unaligned_not_safe :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ 122 / 100 - (10 * (x 0) ^ 2 + (x 1) ^ 2)
    let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (10 * x 0 - 3 * x 1) ^ 2 + (1 / 10 : ℝ) * (x 1) ^ 2
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (10 * ‖x‖ ^ 2 - 1) • x
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := 0
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let α : ℝ → ℝ := fun s ↦ s
    Bornology.IsBounded (safeRegion h) ∧ IsCompact (safeRegion h) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeRegion h) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ ContDiff ℝ (⊤ : ℕ∞) V ∧ V 0 = 0 ∧
      (∀ x, (1 / 12 : ℝ) * ‖x‖ ^ 2 ≤ V x) ∧ IsEquilibrium f g 0 ∧ u 0 = 0 ∧
      ODE.IsClassK α ∧
      (∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0) ∧
      (∀ x ∈ safeRegion h,
        (∀ᶠ y in 𝓝[safeRegion h] x,
          derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ (-1) * V y) ∨
        ∇ V x ≠ 0) ∧
      (expStableControllers f g V (-1) (safeRegion h) ∩
        safeControllerSet f g h α (safeRegion h)).Nonempty ∧
      fessncController f g V (-1) h α u ∉ safeControllerSet f g h α (safeRegion h) := by
  intro h V f g u α
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcont_h : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_const.sub ((contDiff_const.mul (hc0.pow 2)).add (hc1.pow 2))
  have hcont_V : ContDiff ℝ (⊤ : ℕ∞) V :=
    (((contDiff_const.mul hc0).sub (contDiff_const.mul hc1)).pow 2).add
      (contDiff_const.mul (hc1.pow 2))
  have hsub_ball : safeRegion h ⊆ Metric.closedBall 0 2 := by
    intro x hx
    rw [mem_safeRegion_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [norm_sq_fin_two]; dsimp only [h] at hx
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  have hcpt : IsCompact (safeRegion h) :=
    (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_safeRegion hcont_h.continuous) hsub_ball
  have h0int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeRegion h) :=
    safeStrictRegion_subset_interior_safeRegion hcont_h.continuous
      ((mem_safeStrictRegion_iff h 0).mpr (by dsimp only [h]; norm_num))
  have hcoerc : ∀ x, (1 / 12 : ℝ) * ‖x‖ ^ 2 ≤ V x := fun x ↦ by
    rw [norm_sq_fin_two]; dsimp only [V]
    have h1 : (10 * x 0) ^ 2 ≤ 2 * (10 * x 0 - 3 * x 1) ^ 2 + 2 * (3 * x 1) ^ 2 := by
      nlinarith [sq_nonneg ((10 * x 0 - 3 * x 1) - 3 * x 1)]
    nlinarith [sq_nonneg (x 1), sq_nonneg (10 * x 0 - 3 * x 1)]
  have hEq : IsEquilibrium f g 0 := by
    rw [isEquilibrium_iff]; exact ⟨by simp [f], rfl⟩
  have hgrad_h : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ h x = (-20 * x 0) • EuclideanSpace.single 0 1 +
        (-2 * x 1) • EuclideanSpace.single 1 1 := fun x ↦ by
    have hg0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 122 / 100 - 10 * (y 0) ^ 2)
        ((-20 * x 0) • EuclideanSpace.single 0 1) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ 122 / 100 - 10 * t ^ 2) (-20 * x 0) (x 0) := by
        convert ((hasDerivAt_pow 2 (x 0)).const_mul 10).const_sub (122 / 100 : ℝ) using 1
        norm_num; ring
      exact hasGradientAt_comp_coord 0 x hd
    have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((y 1) ^ 2))
        ((-2 * x 1) • EuclideanSpace.single 1 1) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * x 1) (x 1) := by
        convert (hasDerivAt_pow 2 (x 1)).neg using 1; norm_num
      exact hasGradientAt_comp_coord 1 x hd
    have hgtot : HasGradientAt h
        ((-20 * x 0) • EuclideanSpace.single 0 1 + (-2 * x 1) • EuclideanSpace.single 1 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hg0 hg1 ⊢
      rw [map_add]
      convert hg0.add hg1 using 1
      ext y; dsimp only [h, Pi.add_apply]; ring
    exact hgtot.gradient
  have hgrad_V : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ V x = (2 * (10 * x 0 - 3 * x 1)) •
          ((10 : ℝ) • EuclideanSpace.single 0 1 - (3 : ℝ) • EuclideanSpace.single 1 1) +
        (1 / 5 * x 1) • EuclideanSpace.single 1 1 := fun x ↦ by
    have hp0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 10 * y 0)
        ((10 : ℝ) • EuclideanSpace.single 0 1) x :=
      hasGradientAt_comp_coord 0 x (by simpa using (hasDerivAt_id (x 0)).const_mul (10 : ℝ))
    have hp1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * y 1)
        ((3 : ℝ) • EuclideanSpace.single 1 1) x :=
      hasGradientAt_comp_coord 1 x (by simpa using (hasDerivAt_id (x 1)).const_mul (3 : ℝ))
    have hp : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 10 * y 0 - 3 * y 1)
        ((10 : ℝ) • EuclideanSpace.single 0 1 - (3 : ℝ) • EuclideanSpace.single 1 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hp0 hp1 ⊢
      rw [map_sub]; exact hp0.sub hp1
    have hpsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (10 * y 0 - 3 * y 1) ^ 2)
        ((2 * (10 * x 0 - 3 * x 1)) •
          ((10 : ℝ) • EuclideanSpace.single 0 1 - (3 : ℝ) • EuclideanSpace.single 1 1)) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (10 * x 0 - 3 * x 1)) (10 * x 0 - 3 * x 1) := by
        convert hasDerivAt_pow 2 (10 * x 0 - 3 * x 1) using 1; norm_num
      exact HasDerivAt.comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 10 * y 0 - 3 * y 1) hd hp
    have hq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * (y 1) ^ 2)
        ((1 / 5 * x 1) • EuclideanSpace.single 1 1) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / 10 : ℝ) * t ^ 2) (1 / 5 * x 1) (x 1) := by
        convert ((hasDerivAt_pow 2 (x 1)).const_mul (1 / 10 : ℝ)) using 1; norm_num; ring
      exact hasGradientAt_comp_coord 1 x hd
    have hVtot : HasGradientAt V
        ((2 * (10 * x 0 - 3 * x 1)) •
            ((10 : ℝ) • EuclideanSpace.single 0 1 - (3 : ℝ) • EuclideanSpace.single 1 1) +
          (1 / 5 * x 1) • EuclideanSpace.single 1 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hpsq hq ⊢
      rw [map_add]; exact hpsq.add hq
    exact hVtot.gradient
  have hinner_hx : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪∇ h x, x⟫ = -2 * (10 * (x 0) ^ 2 + (x 1) ^ 2) := fun x ↦ by
    rw [hgrad_h, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  have hinner_Vx : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪∇ V x, x⟫ = 2 * V x := fun x ↦ by
    rw [hgrad_V, PiLp.inner_apply, Fin.sum_univ_two]; simp [V]; ring
  have hgrad_h_act :
      ∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0 := by
    intro x _ hact hzero
    have h0x : ⟪∇ h x, x⟫ = 0 := by rw [hzero, inner_zero_left]
    rw [hinner_hx] at h0x
    have hLh : derivativeOperator f g u h x = 0 := by
      rw [derivativeOperator_apply, hzero, inner_zero_left, zero_add]; simp [g]
    have hhx : h x = 122 / 100 := by dsimp only [h]; linarith
    dsimp only [α] at hact; linarith
  have hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ (-1) * V y) ∨
      ∇ V x ≠ 0 := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; left
      refine Filter.eventually_of_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num :
          (0 : ℝ) < 1 / 5))) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hysq : ‖y‖ ^ 2 < 1 / 25 := by nlinarith [norm_nonneg y]
      have hy01 : 10 * (y 0) ^ 2 + (y 1) ^ 2 ≤ 10 * ‖y‖ ^ 2 := by
        rw [norm_sq_fin_two]; nlinarith [sq_nonneg (y 1)]
      have hhy_pos : 0 ≤ h y := by dsimp only [h]; linarith
      have hf_neg : 10 * ‖y‖ ^ 2 - 1 ≤ -3 / 5 := by linarith
      have hL0h : 0 ≤ derivativeOperator f g u h y := by
        rw [derivativeOperator_apply, controlledDrift_apply, show u y = 0 from rfl, add_zero,
          show g y = 0 from rfl, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.trace_zero, mul_zero, add_zero]
        dsimp only [f]; rw [real_inner_smul_right, hinner_hx]
        have hp1 : 10 * ‖y‖ ^ 2 - 1 ≤ 0 := by linarith
        have hp2 : -2 * (10 * (y 0) ^ 2 + (y 1) ^ 2) ≤ 0 := by
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        exact mul_nonneg_of_nonpos_of_nonpos hp1 hp2
      have husf : approxSafetyProj f g h α u y = 0 := by
        rw [approxSafetyProj_apply, show u y = 0 from rfl, zero_add]
        have hres : -derivativeOperator f g u h y - α (h y) ≤ 0 := by dsimp only [α]; linarith
        rw [max_eq_left hres, zero_div, zero_smul]
      rw [derivativeOperator_apply, controlledDrift_apply, husf, add_zero,
        show g y = 0 from rfl, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.trace_zero, mul_zero, add_zero]
      dsimp only [f]; rw [real_inner_smul_right, hinner_Vx]
      have hVy : 0 ≤ V y := (mul_nonneg (by norm_num) (sq_nonneg ‖y‖)).trans (hcoerc y)
      nlinarith
    · right; intro hzero
      have h0x : ⟪∇ V x, x⟫ = 0 := by rw [hzero, inner_zero_left]
      rw [hinner_Vx] at h0x
      have hpos := mul_pos (by norm_num : (0 : ℝ) < 1 / 12) (sq_pos_of_pos (norm_pos_iff.mpr hx0))
      linarith [hcoerc x]
  have hinter : (expStableControllers f g V (-1) (safeRegion h) ∩
      safeControllerSet f g h α (safeRegion h)).Nonempty := by
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (-15 : ℝ) • x
    have hw_lip : LipschitzOnWith 15 w (safeRegion h) := by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, show w x - w y = (-15 : ℝ) • (x - y) by simp [w, smul_sub],
        norm_smul, Real.norm_eq_abs]; norm_num
    refine ⟨w, mem_inter ?_ ?_⟩
    · rw [mem_expStableControllers_iff, isExpStableController_iff]
      refine ⟨⟨15, hw_lip⟩, fun x hx ↦ ?_⟩
      rw [mem_safeRegion_iff] at hx
      have hnorm : ‖x‖ ^ 2 ≤ 122 / 100 := by
        rw [norm_sq_fin_two]; dsimp only [h] at hx; nlinarith [sq_nonneg (x 0)]
      have hfw : f x + w x = (10 * ‖x‖ ^ 2 - 16) • x := by
        ext i; dsimp only [f, w]; simp; ring
      rw [derivativeOperator_apply, controlledDrift_apply, hfw, real_inner_smul_right, hinner_Vx,
        show g x = 0 from rfl, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.trace_zero, mul_zero, add_zero]
      have hVy : 0 ≤ V x := (mul_nonneg (by norm_num) (sq_nonneg ‖x‖)).trans (hcoerc x)
      nlinarith
    · rw [mem_safeControllerSet_iff, isSafeController_iff]
      refine ⟨⟨15, hw_lip⟩, fun x hx ↦ ?_⟩
      rw [mem_safeRegion_iff] at hx
      have hnorm : ‖x‖ ^ 2 ≤ 122 / 100 := by
        rw [norm_sq_fin_two]; dsimp only [h] at hx; nlinarith [sq_nonneg (x 0)]
      have hfw : f x + w x = (10 * ‖x‖ ^ 2 - 16) • x := by
        ext i; dsimp only [f, w]; simp; ring
      rw [derivativeOperator_apply, controlledDrift_apply, hfw, real_inner_smul_right, hinner_hx,
        show g x = 0 from rfl, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.trace_zero, mul_zero, add_zero]
      dsimp only [α, h] at hx ⊢
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  refine ⟨hcpt.isBounded, hcpt, h0int, hcont_h, hcont_V, by simp [V], hcoerc, hEq, rfl,
    ODE.isClassK_id, hgrad_h_act, hreg_V, hinter, ?_⟩
  rw [mem_safeControllerSet_iff, isSafeController_iff]
  rintro ⟨_, hsafe⟩
  set xc : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 5, 9 / 10]
  have hxc0 : xc 0 = 1 / 5 := by simp [xc]
  have hxc1 : xc 1 = 9 / 10 := by simp [xc]
  have hxc_mem : xc ∈ safeRegion h := by
    rw [mem_safeRegion_iff]; dsimp only [h]; rw [hxc0, hxc1]; norm_num
  have hbad := hsafe xc hxc_mem
  have hh_xc : h xc = 1 / 100 := by dsimp only [h]; rw [hxc0, hxc1]; norm_num
  have hV_xc : V xc = 571 / 1000 := by dsimp only [V]; rw [hxc0, hxc1]; norm_num
  have hnorm_xc : ‖xc‖ ^ 2 = 17 / 20 := by
    rw [norm_sq_fin_two, hxc0, hxc1]; norm_num
  have hinner_ghV : ⟪∇ h xc, ∇ V xc⟫ = 12029 / 250 := by
    rw [hgrad_h, hgrad_V, PiLp.inner_apply, Fin.sum_univ_two, hxc0, hxc1]; simp; norm_num
  have hgradh_sq : ‖∇ h xc‖ ^ 2 = 481 / 25 := by
    rw [norm_sq_fin_two, hgrad_h, hxc0, hxc1]; simp; norm_num
  have hgradV_sq : ‖∇ V xc‖ ^ 2 = 537961 / 2500 := by
    rw [norm_sq_fin_two, hgrad_V, hxc0, hxc1]; simp; norm_num
  have hL0h_xc : derivativeOperator f g u h xc = -363 / 20 := by
    rw [derivativeOperator_apply, controlledDrift_apply, show u xc = 0 from rfl, add_zero,
      show g xc = 0 from rfl, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, mul_zero, add_zero]
    dsimp only [f]; rw [real_inner_smul_right, hinner_hx, hnorm_xc, hxc0, hxc1]; norm_num
  have hsf_res : -derivativeOperator f g u h xc - α (h xc) = 907 / 50 := by
    dsimp only [α]; rw [hL0h_xc, hh_xc]; norm_num
  set usf := approxSafetyProj f g h α u
  have husf_xc : usf xc = (907 / 962 : ℝ) • ∇ h xc := by
    dsimp only [usf]; rw [approxSafetyProj_apply, show u xc = 0 from rfl, zero_add, hsf_res,
      hgradh_sq]
    congr 1; norm_num
  have hLusf_h : derivativeOperator f g usf h xc = -1 / 100 := by
    rw [derivativeOperator_apply, controlledDrift_apply, inner_add_right, husf_xc]
    dsimp only [f]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hgradh_sq, show g xc = 0 from rfl, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.trace_zero, mul_zero, add_zero, hinner_hx, hnorm_xc, hxc0, hxc1]
    norm_num
  have hLusf_V_pos : 0 < derivativeOperator f g usf V xc - (-1) * V xc := by
    rw [derivativeOperator_apply, controlledDrift_apply, inner_add_right, husf_xc]
    dsimp only [f]
    simp only [real_inner_smul_right]
    rw [real_inner_comm (∇ h xc) (∇ V xc), hinner_ghV, show g xc = 0 from rfl,
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, mul_zero,
      add_zero, hinner_Vx, hV_xc, hnorm_xc]
    norm_num
  have hfess_eq : fessncController f g V (-1) h α u = fun y ↦ usf y -
      (max 0 (derivativeOperator f g usf V y - (-1) * V y) / ‖∇ V y‖ ^ 2) • ∇ V y := by
    ext y i; rw [fessncController_apply, approxExpStableProj_apply]
  have hLfess_h : derivativeOperator f g (fessncController f g V (-1) h α u) h xc =
      derivativeOperator f g usf h xc -
        (max 0 (derivativeOperator f g usf V xc - (-1) * V xc) / ‖∇ V xc‖ ^ 2) *
          ⟪∇ h xc, ∇ V xc⟫ := by
    rw [hfess_eq, derivativeOperator_sub_right, real_inner_smul_right]
  rw [hLfess_h, hLusf_h, max_eq_right hLusf_V_pos.le, hgradV_sq, hinner_ghV, hh_xc] at hbad
  dsimp only [α] at hbad
  nlinarith

end Counterexamples

end
end Papers.arxiv_2405_11406
end
