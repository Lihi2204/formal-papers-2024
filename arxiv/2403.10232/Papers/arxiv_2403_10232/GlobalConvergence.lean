module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import Papers.arxiv_2403_10232.SemialgebraicKLObjective
public import Papers.arxiv_2403_10232.SubsequenceConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Global Whole-Sequence Convergence (Theorems 2 and 3) and Intended-Domain Witness

This module formalizes the global whole-sequence convergence analysis from Section IV-A of
Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas (`arXiv:2403.10232v1`) under standard Lean
axioms:

1. **Quadratic Lyapunov KL transfer (`isSubdiffKLFun_add_quad_diff`)**: if `Q : E₁ → EReal`
   satisfies `VariationalAnalysis.IsSubdiffKLFun Q`, `π : E₁ →L[ℝ] E₂` is contractive
   (`‖π v‖ ≤ ‖v‖`), and `c > 0`, then the auxiliary Lyapunov functional
   `(x, y) ↦ Q x + c * ‖π x - y‖ ^ 2` satisfies `VariationalAnalysis.IsSubdiffKLFun` on `E₁ × E₂`.
2. **Theorem 2**: for any bounded `DNNNSRRun` with uniform bounds
   `0 < L_min ≤ R.L_θ k ≤ L_max` and `R.δ (k + 2) ≤ δ_max < 1` (using step-weighted auxiliary
   Lyapunov coordinates, without requiring `δ_max * L_max < L_min`), if `totalObjectiveEReal`
   satisfies `VariationalAnalysis.IsSubdiffKLFun`, then the trajectory has finite length
   `Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖)` and converges to a limiting-subdifferential critical
   point `ξ_star` (`theorem_2_of_isBounded`, `theorem_2_finite_length_and_tendsto`,
   `theorem_2_tendsto_of_mem_omegaLimitSet`, `theorem_2_const_L`).
3. **Theorem 3**: combining Theorem 2 with Proposition 4 (`SemialgebraicKLObjective`) shows whole-
   sequence convergence to a critical point for every `DNNNSRRun` with `C^1` univariate
   semialgebraic activations (`theorem_3_global_convergence_of_semialgebraic`,
   `theorem_3_global_convergence_const_L`), and chaining with `exists_dnnnsrRun` yields existence
   and global convergence from any feasible initialization under `C^2` semialgebraic activations
   (`theorem_3_exists_dnnnsrRun_global_convergence`).
4. **Joint intended-domain non-vacuity witness**: constructs a concrete non-degenerate two-layer
   partially observed matrix-completion `DNNNSRRun` with `rationalSigmoid` activations, active
   extrapolation `δ₀ = 1 / 2`, and positive regularizers satisfying all Propositions 1–4 and
   Theorems 1–3 (`exists_nondegenerate_dnnnsrRun_global_convergence`).

## Source correspondence

Read against `main.tex` (Section IV-A, lines 900–927):
- Auxiliary Lyapunov KL transfer: `isSubdiffKLFun_add_quad_diff`.
- Theorem 2 (`\label{theorem3}`, lines 910–919): `theorem_2_of_isBounded`,
  `theorem_2_finite_length_and_tendsto`, `theorem_2_tendsto_of_mem_omegaLimitSet`,
  `theorem_2_const_L`.
- Theorem 3 (lines 922–927): `theorem_3_global_convergence_of_semialgebraic`,
  `theorem_3_global_convergence_const_L`, `theorem_3_exists_dnnnsrRun_global_convergence`.
- Non-degenerate joint witness: `exists_nondegenerate_dnnnsrRun_global_convergence`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Matrix Optimization
open scoped Topology NNReal ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Quadratic Lyapunov KL Transfer on Product Inner-Product Spaces -/

section QuadraticLyapunovKL

private noncomputable def quadDiff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (c : ℝ) (π : E₁ →L[ℝ] E₂) (p : E₁ × E₂) : ℝ :=
  c * ‖π p.1 - p.2‖ ^ 2

private noncomputable def diffMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (π : E₁ →L[ℝ] E₂) : E₁ × E₂ →L[ℝ] E₂ :=
  π.comp (ContinuousLinearMap.fst ℝ E₁ E₂) - ContinuousLinearMap.snd ℝ E₁ E₂

private lemma diffMap_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (π : E₁ →L[ℝ] E₂) (p : E₁ × E₂) :
    diffMap π p = π p.1 - p.2 := rfl

private lemma hasFDerivAt_norm_sq_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E ↦ ‖y + h‖ ^ 2 - ‖y‖ ^ 2 - ((2 : ℝ) • innerSL ℝ y) h) =
      fun h ↦ ‖h‖ ^ 2 := by
    funext h
    rw [norm_add_sq_real, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
    ring
  rw [heq]
  simpa only [Asymptotics.isLittleO_iff, Real.norm_eq_abs, abs_pow, sq_abs] using
    fun c hc ↦ Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : E) hc) fun h hh ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma contDiff_quadDiff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (c : ℝ) (π : E₁ →L[ℝ] E₂) :
    ContDiff ℝ ⊤ (quadDiff c π) := by
  have heq : quadDiff c π = fun p : E₁ × E₂ ↦ c * ⟪diffMap π p, diffMap π p⟫_ℝ := by
    funext p
    rw [quadDiff, diffMap_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul ((diffMap π).contDiff.inner ℝ (diffMap π).contDiff)

private lemma hasFDerivAt_quadDiff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (c : ℝ) (π : E₁ →L[ℝ] E₂) (p : E₁ × E₂) :
    HasFDerivAt (quadDiff c π)
      ((2 * c) • ((innerSL ℝ (π p.1 - p.2)).comp (diffMap π))) p := by
  have hnorm : HasFDerivAt (fun z : E₁ × E₂ ↦ ‖diffMap π z‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ (diffMap π p)).comp (diffMap π)) p :=
    (hasFDerivAt_norm_sq_real (diffMap π p)).comp p (diffMap π).hasFDerivAt
  have hmul := hnorm.const_mul c
  have hlin : c • (((2 : ℝ) • innerSL ℝ (diffMap π p)).comp (diffMap π)) =
      (2 * c) • ((innerSL ℝ (π p.1 - p.2)).comp (diffMap π)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [diffMap_apply, smul_apply]
    ring
  rw [hlin] at hmul
  exact hmul

private lemma fderiv_quadDiff_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (c : ℝ) (π : E₁ →L[ℝ] E₂) (p v : E₁ × E₂) :
    fderiv ℝ (quadDiff c π) p v = (2 * c) * ⟪π p.1 - p.2, π v.1 - v.2⟫_ℝ := by
  rw [(hasFDerivAt_quadDiff c π p).fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul,
    innerSL_apply_apply, diffMap_apply]

private lemma mem_frechetSubdiff_comp_fst_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → EReal} {x : E₁} {y : E₂} {ζ : E₁ × E₂ →L[ℝ] ℝ}
    (hζ : ζ ∈ VariationalAnalysis.frechetSubdiff (fun p : E₁ × E₂ ↦ φ p.1) (x, y)) :
    ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ VariationalAnalysis.frechetSubdiff φ x ∧
      ∀ v₂ : E₂, ζ (0, v₂) = 0 := by
  rcases hζ with ⟨hbot, htop, hineq⟩
  dsimp only at hbot htop
  refine ⟨⟨hbot, htop, fun ε hε ↦ ?_⟩, fun v₂ ↦ ?_⟩
  · have hcont : ContinuousAt (fun x' : E₁ ↦ (x', y)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hineq ε hε)] with x' hx'
    have hsub : (x', y) - (x, y) = (x' - x, (0 : E₂)) := by ext <;> simp
    have hnorm : ‖(x' - x, (0 : E₂))‖ = ‖x' - x‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    change (((φ x).toReal + ζ (x' - x, (0 : E₂)) - ε * ‖x' - x‖ : ℝ) : EReal) ≤ φ x'
    simpa only [hsub, hnorm] using hx'
  · by_contra hne
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hne (by subst h0; change ζ 0 = 0; exact map_zero ζ)
    have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
    have hpos : 0 < |ζ (0, v₂)| := abs_pos.mpr hne
    let ε : ℝ := |ζ (0, v₂)| / (2 * ‖v₂‖)
    have hε : 0 < ε := by positivity
    have hcont : ContinuousAt (fun t : ℝ ↦ (x, y + t • v₂)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hcont' : Tendsto (fun t : ℝ ↦ (x, y + t • v₂)) (𝓝 (0 : ℝ)) (𝓝 (x, y)) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        (((φ x).toReal + ζ ((x, y + t • v₂) - (x, y)) -
          ε * ‖(x, y + t • v₂) - (x, y)‖ : ℝ) : EReal) ≤ φ x :=
      hcont'.eventually (hineq ε hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := if 0 ≤ ζ (0, v₂) then δ / 2 else -(δ / 2)
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      by_cases h0 : 0 ≤ ζ (0, v₂) <;> simp [t, h0, abs_of_pos (half_pos hδ)] <;> linarith
    have ht_ineq := hball ht_dist
    have hsub : (x, y + t • v₂) - (x, y) = t • ((0 : E₁), v₂) := by ext <;> simp
    have hnorm : ‖t • ((0 : E₁), v₂)‖ = (δ / 2) * ‖v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v₂)]
      by_cases h0 : 0 ≤ ζ (0, v₂) <;> simp [t, h0, abs_of_pos (half_pos hδ)]
    conv_rhs at ht_ineq => rw [← EReal.coe_toReal htop hbot]
    rw [hsub, map_smul, smul_eq_mul, hnorm, EReal.coe_le_coe_iff] at ht_ineq
    have hprod : t * ζ (0, v₂) = (δ / 2) * |ζ (0, v₂)| := by
      by_cases h0 : 0 ≤ ζ (0, v₂)
      · simp [t, h0, abs_of_nonneg h0]
      · simp only [t, h0, ↓reduceIte, neg_mul, abs_of_neg (lt_of_not_ge h0), mul_neg]
    have heps : ε * ((δ / 2) * ‖v₂‖) = (δ / 4) * |ζ (0, v₂)| := by
      dsimp only [ε]
      field_simp [hv₂_pos.ne']
      ring
    rw [hprod, heps] at ht_ineq
    nlinarith [hδ, hpos]

private lemma mem_limitingSubdiff_comp_fst_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → EReal} {x : E₁} {y : E₂} {ζ : E₁ × E₂ →L[ℝ] ℝ}
    (hζ : ζ ∈ VariationalAnalysis.limitingSubdiff (fun p : E₁ × E₂ ↦ φ p.1) (x, y)) :
    ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ VariationalAnalysis.limitingSubdiff φ x ∧
      ∀ v₂ : E₂, ζ (0, v₂) = 0 := by
  rcases hζ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hsplit := fun n ↦ mem_frechetSubdiff_comp_fst_prod (hmem n)
  have hc_inl : Continuous (fun ω : E₁ × E₂ →L[ℝ] ℝ ↦ ω.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) :=
    ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous
  refine ⟨⟨hbot, htop, fun n ↦ (u n).1, fun n ↦ (η n).comp (ContinuousLinearMap.inl ℝ E₁ E₂),
    fun n ↦ (hsplit n).1, (continuous_fst.tendsto (x, y)).comp hu, hval,
    (hc_inl.tendsto ζ).comp hη⟩, fun v₂ ↦ ?_⟩
  exact tendsto_nhds_unique
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : E₁), v₂)).continuous.tendsto ζ).comp hη)
    (tendsto_const_nhds.congr fun n ↦ ((hsplit n).2 v₂).symm)

private lemma mem_frechetSubdiff_comp_fst_of_mem {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → EReal} {x : E₁} (y : E₂) {w : E₁ →L[ℝ] ℝ}
    (hw : w ∈ VariationalAnalysis.frechetSubdiff φ x) :
    w.comp (ContinuousLinearMap.fst ℝ E₁ E₂) ∈
      VariationalAnalysis.frechetSubdiff (fun p : E₁ × E₂ ↦ φ p.1) (x, y) := by
  rcases hw with ⟨hbot, htop, hineq⟩
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  filter_upwards [(continuous_fst.continuousAt (x := (x, y))).eventually (hineq ε hε)] with p hp
  have heq : (w.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) (p - (x, y)) = w (p.1 - x) := rfl
  have hle : ε * ‖p.1 - x‖ ≤ ε * ‖p - (x, y)‖ :=
    mul_le_mul_of_nonneg_left (norm_fst_le (p - (x, y))) hε.le
  exact le_trans (EReal.coe_le_coe_iff.mpr (by rw [heq]; linarith)) hp

private lemma mem_limitingSubdiff_comp_fst_of_mem {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → EReal} {x : E₁} (y : E₂) {w : E₁ →L[ℝ] ℝ}
    (hw : w ∈ VariationalAnalysis.limitingSubdiff φ x) :
    w.comp (ContinuousLinearMap.fst ℝ E₁ E₂) ∈
      VariationalAnalysis.limitingSubdiff (fun p : E₁ × E₂ ↦ φ p.1) (x, y) := by
  rcases hw with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hc_fst : Continuous (fun ω : E₁ →L[ℝ] ℝ ↦ ω.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) :=
    ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ ℝ).flip
      (ContinuousLinearMap.fst ℝ E₁ E₂)).continuous
  refine ⟨hbot, htop, fun n ↦ (u n, y), fun n ↦ (η n).comp (ContinuousLinearMap.fst ℝ E₁ E₂),
    fun n ↦ mem_frechetSubdiff_comp_fst_of_mem y (hmem n), hu.prodMk_nhds tendsto_const_nhds,
    hval, (hc_fst.tendsto w).comp hη⟩

private lemma subdiff_add_quadDiff_bounds {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {Q : E₁ → EReal} {π : E₁ →L[ℝ] E₂} (hπ : ∀ v : E₁, ‖π v‖ ≤ ‖v‖)
    {c : ℝ} (hc : 0 < c) {x : E₁} {y : E₂} {u : E₁ × E₂ →L[ℝ] ℝ}
    (hu : u ∈ VariationalAnalysis.limitingSubdiff
      (fun p : E₁ × E₂ ↦ Q p.1 + ((quadDiff c π p : ℝ) : EReal)) (x, y)) :
    let w_lift := u - fderiv ℝ (quadDiff c π) (x, y)
    let w₁ := w_lift.comp (ContinuousLinearMap.inl ℝ E₁ E₂)
    w₁ ∈ VariationalAnalysis.limitingSubdiff Q x ∧
      2 * c * ‖π x - y‖ ≤ ‖u‖ ∧
      2 * Real.sqrt c * Real.sqrt (quadDiff c π (x, y)) ≤ ‖u‖ ∧
      ‖w₁‖ ≤ ‖u‖ := by
  intro w_lift w₁
  have hshift : w_lift ∈ VariationalAnalysis.limitingSubdiff (fun p : E₁ × E₂ ↦ Q p.1) (x, y) :=
    (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      ((contDiff_quadDiff c π).of_le le_top).contDiffAt).mp hu
  obtain ⟨hw₁_mem, hw_vert⟩ := mem_limitingSubdiff_comp_fst_prod hshift
  have hlin_bound : 2 * c * ‖π x - y‖ ≤ ‖u‖ := by
    by_cases hxy : π x - y = 0
    · rw [hxy, norm_zero, mul_zero]; exact norm_nonneg u
    · have hxy_pos : 0 < ‖π x - y‖ := norm_pos_iff.mpr hxy
      let v : E₁ × E₂ := (0, -(π x - y))
      have hv_norm : ‖v‖ = ‖π x - y‖ := by
        rw [Prod.norm_def, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]
      have hfd_v : fderiv ℝ (quadDiff c π) (x, y) v = 2 * c * ‖π x - y‖ ^ 2 := by
        rw [fderiv_quadDiff_apply]
        simp [v]
      have hu_v : u v = 2 * c * ‖π x - y‖ ^ 2 := by
        have hwv : w_lift v = 0 := hw_vert (-(π x - y))
        have hsub : u v - fderiv ℝ (quadDiff c π) (x, y) v = 0 := hwv
        linarith
      have hle : 2 * c * ‖π x - y‖ ^ 2 ≤ ‖u‖ * ‖π x - y‖ := by
        calc 2 * c * ‖π x - y‖ ^ 2 = ‖u v‖ := by
              rw [hu_v, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ ≤ ‖u‖ * ‖v‖ := u.le_opNorm v
          _ = ‖u‖ * ‖π x - y‖ := by rw [hv_norm]
      have hsq : (2 * c * ‖π x - y‖) * ‖π x - y‖ ≤ ‖u‖ * ‖π x - y‖ := by
        calc (2 * c * ‖π x - y‖) * ‖π x - y‖ = 2 * c * ‖π x - y‖ ^ 2 := by ring
          _ ≤ ‖u‖ * ‖π x - y‖ := hle
      exact le_of_mul_le_mul_right hsq hxy_pos
  have hsqrt_bound : 2 * Real.sqrt c * Real.sqrt (quadDiff c π (x, y)) ≤ ‖u‖ := by
    have hsq : Real.sqrt (quadDiff c π (x, y)) = Real.sqrt c * ‖π x - y‖ := by
      rw [quadDiff, Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]
    calc 2 * Real.sqrt c * Real.sqrt (quadDiff c π (x, y))
        = 2 * (Real.sqrt c * Real.sqrt c) * ‖π x - y‖ := by rw [hsq]; ring
      _ = 2 * c * ‖π x - y‖ := by rw [Real.mul_self_sqrt hc.le]
      _ ≤ ‖u‖ := hlin_bound
  have hw₁_bound : ‖w₁‖ ≤ ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound w₁ (norm_nonneg u) fun δx ↦ ?_
    let v : E₁ × E₂ := (δx, π δx)
    have hdecomp : v = (δx, (0 : E₂)) + ((0 : E₁), π δx) := by ext <;> simp [v]
    have hfd_v : fderiv ℝ (quadDiff c π) (x, y) v = 0 := by
      rw [fderiv_quadDiff_apply]
      simp [v]
    have hw_v : w_lift v = w₁ δx := by
      rw [hdecomp, map_add, hw_vert (π δx), add_zero]
      rfl
    have hu_v : u v = w₁ δx := by
      have hsub : u v - fderiv ℝ (quadDiff c π) (x, y) v = w_lift v := rfl
      rw [hfd_v, sub_zero, hw_v] at hsub
      exact hsub
    have hv_norm : ‖v‖ = ‖δx‖ := by
      rw [Prod.norm_def, max_eq_left (hπ δx)]
    calc ‖w₁ δx‖ = ‖u v‖ := by rw [hu_v]
      _ ≤ ‖u‖ * ‖v‖ := u.le_opNorm v
      _ = ‖u‖ * ‖δx‖ := by rw [hv_norm]
  exact ⟨hw₁_mem, hlin_bound, hsqrt_bound, hw₁_bound⟩

private lemma hasDerivAt_two_mul_half_add_local {η r : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : TauCeti.IsDesingularizingOn η ψ₁) (h₂ : TauCeti.IsDesingularizingOn η ψ₂)
    (hr : r ∈ Ioo 0 η) :
    HasDerivAt (fun t ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2)))
      (deriv ψ₁ (r / 2) + deriv ψ₂ (r / 2)) r := by
  have hr2 : r / 2 ∈ Ioo 0 η := ⟨half_pos hr.1, by linarith [hr.2, h₁.eta_pos]⟩
  have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) r := by
    simpa using (hasDerivAt_id r).div_const (2 : ℝ)
  have hd1 := ((h₁.differentiableAt hr2).hasDerivAt).comp r hd_half
  have hd2 := ((h₂.differentiableAt hr2).hasDerivAt).comp r hd_half
  have hd_sum : HasDerivAt (fun t : ℝ ↦ ψ₁ (t / 2) + ψ₂ (t / 2))
      (deriv ψ₁ (r / 2) * (1 / 2) + deriv ψ₂ (r / 2) * (1 / 2)) r := hd1.add hd2
  simpa only [show 2 * (deriv ψ₁ (r / 2) * (1 / 2) + deriv ψ₂ (r / 2) * (1 / 2)) =
      deriv ψ₁ (r / 2) + deriv ψ₂ (r / 2) by ring] using hd_sum.const_mul (2 : ℝ)

private lemma isDesingularizingOn_two_mul_half_add_local {η : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : TauCeti.IsDesingularizingOn η ψ₁) (h₂ : TauCeti.IsDesingularizingOn η ψ₂) :
    TauCeti.IsDesingularizingOn η (fun t ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / 2) (Ico 0 η) (Ico 0 η) := fun t ht ↦
    ⟨div_nonneg ht.1 zero_le_two, by linarith [ht.2, h₁.eta_pos]⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))) (Ico 0 η) :=
    continuousOn_const.mul
      ((h₁.continuousOn.comp (continuous_id.div_const 2).continuousOn hmaps).add
        (h₂.continuousOn.comp (continuous_id.div_const 2).continuousOn hmaps))
  have hconc : ConcaveOn ℝ (Ico 0 η) (fun t : ℝ ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))) := by
    refine ⟨convex_Ico 0 η, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb := (h₁.concaveOn.add h₂.concaveOn).2 (hmaps hx) (hmaps hy) ha hb hab
    simp only [smul_eq_mul, Pi.add_apply] at hcomb ⊢
    rw [show (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2) by ring]
    linarith
  refine ⟨h₁.eta_pos, by simp [h₁.map_zero, h₂.map_zero], hcont, hconc, fun r hr ↦ ?_⟩
  have hr2 : r / 2 ∈ Ioo 0 η := ⟨half_pos hr.1, by linarith [hr.2, h₁.eta_pos]⟩
  have hd := hasDerivAt_two_mul_half_add_local h₁ h₂ hr
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ add_pos (h₁.deriv_pos hr2) (h₂.deriv_pos hr2)⟩

private lemma ereal_add_coe_ne_bot_iff {a : EReal} {r : ℝ} :
    a + (r : EReal) ≠ ⊥ ↔ a ≠ ⊥ := by
  cases a using EReal.rec with
  | bot => simp
  | coe x => simp [← EReal.coe_add]
  | top => simp

private lemma ereal_add_coe_ne_top_iff {a : EReal} {r : ℝ} :
    a + (r : EReal) ≠ ⊤ ↔ a ≠ ⊤ := by
  cases a using EReal.rec with
  | bot => simp [EReal.bot_add]
  | coe x => simp [← EReal.coe_add]
  | top => simp

private lemma ereal_add_coe_toReal {a : EReal} (hbot : a ≠ ⊥) (htop : a ≠ ⊤) (r : ℝ) :
    (a + (r : EReal)).toReal = a.toReal + r := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

/-- **Quadratic Lyapunov KL transfer**: if `Q : E₁ → EReal` satisfies
`VariationalAnalysis.IsSubdiffKLFun Q`, `π : E₁ →L[ℝ] E₂` is contractive (`‖π v‖ ≤ ‖v‖`), and
`c > 0`, then the augmented Lyapunov functional
`p ↦ Q p.1 + ((c * ‖π p.1 - p.2‖ ^ 2 : ℝ) : EReal)` satisfies
`VariationalAnalysis.IsSubdiffKLFun` on `E₁ × E₂`. -/
theorem isSubdiffKLFun_add_quad_diff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {Q : E₁ → EReal} {π : E₁ →L[ℝ] E₂} (hkl : VariationalAnalysis.IsSubdiffKLFun Q)
    (hπ : ∀ v : E₁, ‖π v‖ ≤ ‖v‖) {c : ℝ} (hc : 0 < c) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p : E₁ × E₂ ↦ Q p.1 + ((c * ‖π p.1 - p.2‖ ^ 2 : ℝ) : EReal)) := by
  change VariationalAnalysis.IsSubdiffKLFun
    (fun p : E₁ × E₂ ↦ Q p.1 + ((quadDiff c π p : ℝ) : EReal))
  let Φ : E₁ × E₂ → EReal := fun p ↦ Q p.1 + ((quadDiff c π p : ℝ) : EReal)
  rintro ⟨x₀, y₀⟩ ⟨u₀, hu₀⟩
  have hu₀_bds := subdiff_add_quadDiff_bounds hπ hc hu₀
  have hQ₀_bot : Q x₀ ≠ ⊥ := VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hu₀_bds.1
  have hQ₀_top : Q x₀ ≠ ⊤ := VariationalAnalysis.ne_top_of_mem_limitingSubdiff hu₀_bds.1
  have hΦ₀_bot : Φ (x₀, y₀) ≠ ⊥ := ereal_add_coe_ne_bot_iff.mpr hQ₀_bot
  have hΦ₀_top : Φ (x₀, y₀) ≠ ⊤ := ereal_add_coe_ne_top_iff.mpr hQ₀_top
  rw [VariationalAnalysis.hasLocalSubdiffKLAt_iff]
  refine ⟨hΦ₀_bot, hΦ₀_top, ?_⟩
  by_cases hxy₀ : π x₀ = y₀
  · have hkl₀ : VariationalAnalysis.HasLocalSubdiffKLAt Q x₀ := hkl x₀ ⟨_, hu₀_bds.1⟩
    rcases hkl₀ with ⟨_, _, U₁, hU₁, η, ψ₁, hψ₁, hkl₁⟩
    let ψ₂ : ℝ → ℝ := TauCeti.lojasiewiczProfile (1 / (2 * Real.sqrt c)) (1 / 2)
    have hθ_mem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
    have hψ₂ : TauCeti.IsDesingularizingOn η ψ₂ :=
      TauCeti.isDesingularizingOn_lojasiewiczProfile hψ₁.eta_pos (by positivity) hθ_mem
    let ψ : ℝ → ℝ := fun t ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))
    have hval₀ : (Φ (x₀, y₀)).toReal = (Q x₀).toReal := by
      rw [ereal_add_coe_toReal hQ₀_bot hQ₀_top, quadDiff, hxy₀, sub_self, norm_zero,
        zero_pow (by norm_num), mul_zero, add_zero]
    refine ⟨U₁ ×ˢ Set.univ, prod_mem_nhds hU₁ Filter.univ_mem, η, ψ,
      isDesingularizingOn_two_mul_half_add_local hψ₁ hψ₂, ?_⟩
    rintro ⟨x, y⟩ ⟨hxU, -⟩ hp_bot hp_top hp_val u hu
    have hx_bot : Q x ≠ ⊥ := ereal_add_coe_ne_bot_iff.mp hp_bot
    have hx_top : Q x ≠ ⊤ := ereal_add_coe_ne_top_iff.mp hp_top
    rw [hval₀] at hp_val ⊢
    set t : ℝ := (Φ (x, y)).toReal - (Q x₀).toReal
    set a : ℝ := (Q x).toReal - (Q x₀).toReal
    set b : ℝ := quadDiff c π (x, y)
    have ht_eq : t = a + b := by
      dsimp only [t, a, b]
      rw [ereal_add_coe_toReal hx_bot hx_top]
      ring
    have ht_mem : t ∈ Ioo 0 η := ⟨sub_pos.mpr hp_val.1, by linarith [hp_val.2]⟩
    have ht2_mem : t / 2 ∈ Ioo 0 η := ⟨half_pos ht_mem.1, by linarith [ht_mem.2, hψ₁.eta_pos]⟩
    have hu_bds := subdiff_add_quadDiff_bounds hπ hc hu
    rw [(hasDerivAt_two_mul_half_add_local hψ₁ hψ₂ ht_mem).deriv]
    by_cases ha : t / 2 ≤ a
    · have hb_nn : 0 ≤ b := mul_nonneg hc.le (sq_nonneg _)
      have ha_mem : a ∈ Ioo 0 η := ⟨(half_pos ht_mem.1).trans_le ha, by linarith [ht_mem.2]⟩
      have h1 := hkl₁ x hxU hx_bot hx_top ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
        _ hu_bds.1
      have hderiv_le : deriv ψ₁ a ≤ deriv ψ₁ (t / 2) + deriv ψ₂ (t / 2) :=
        (hψ₁.antitoneOn_deriv ht2_mem ha_mem ha).trans
          (le_add_of_nonneg_right (hψ₂.deriv_pos ht2_mem).le)
      exact h1.trans (mul_le_mul hderiv_le hu_bds.2.2.2 (norm_nonneg _)
        (add_pos (hψ₁.deriv_pos ht2_mem) (hψ₂.deriv_pos ht2_mem)).le)
    · have hb_gt : t / 2 < b := by linarith
      have hb_pos : 0 < b := (half_pos ht_mem.1).trans hb_gt
      have hpow_le : b ^ (-(1 / 2 : ℝ)) ≤ (t / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos ht_mem.1) hb_gt.le (by norm_num)
      have hderiv_le : (1 / (2 * Real.sqrt c)) * (Real.sqrt b)⁻¹ ≤
          deriv ψ₁ (t / 2) + deriv ψ₂ (t / 2) := by
        have h1 : (1 / (2 * Real.sqrt c)) * (Real.sqrt b)⁻¹ ≤ deriv ψ₂ (t / 2) := by
          rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) (half_pos ht_mem.1),
            Real.sqrt_eq_rpow b, ← Real.rpow_neg hb_pos.le]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        exact h1.trans (le_add_of_nonneg_left (hψ₁.deriv_pos ht2_mem).le)
      have hprod_eq : ((1 / (2 * Real.sqrt c)) * (Real.sqrt b)⁻¹) *
          (2 * Real.sqrt c * Real.sqrt b) = 1 := by
        have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
        have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        field_simp [hsc, hsb]
      calc (1 : ℝ)
          = ((1 / (2 * Real.sqrt c)) * (Real.sqrt b)⁻¹) * (2 * Real.sqrt c * Real.sqrt b) :=
            hprod_eq.symm
        _ ≤ (deriv ψ₁ (t / 2) + deriv ψ₂ (t / 2)) * ‖u‖ :=
            mul_le_mul hderiv_le hu_bds.2.2.1 (by positivity)
              (add_pos (hψ₁.deriv_pos ht2_mem) (hψ₂.deriv_pos ht2_mem)).le
  · let r : ℝ := ‖π x₀ - y₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀)
    have hcont : Continuous (fun p : E₁ × E₂ ↦ ‖π p.1 - p.2‖) :=
      ((π.continuous.comp continuous_fst).sub continuous_snd).norm
    let U : Set (E₁ × E₂) := {p | r / 2 < ‖π p.1 - p.2‖}
    have hU : U ∈ 𝓝 (x₀, y₀) :=
      (isOpen_lt continuous_const hcont).mem_nhds (by change r / 2 < r; linarith)
    let m : ℝ := c * r
    have hm_pos : 0 < m := mul_pos hc hr_pos
    let ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile m⁻¹ 0
    refine ⟨U, hU, 1, ψ,
      TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos (inv_pos.mpr hm_pos)
        ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rintro ⟨x, y⟩ hxyU _ _ hp_val u hu
    have hu_bds := subdiff_add_quadDiff_bounds hπ hc hu
    have hm_le : m ≤ ‖u‖ := by
      have hxy_lb : r / 2 < ‖π x - y‖ := hxyU
      calc m = 2 * c * (r / 2) := by ring
        _ ≤ 2 * c * ‖π x - y‖ := by nlinarith [hc.le]
        _ ≤ ‖u‖ := hu_bds.2.1
    rw [TauCeti.deriv_lojasiewiczProfile zero_lt_one (sub_pos.mpr hp_val.1), neg_zero,
      Real.rpow_zero, mul_one]
    calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
      _ ≤ m⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hm_le (inv_pos.mpr hm_pos).le

end QuadraticLyapunovKL

/-! ### 2. Global Whole-Sequence Convergence (Theorems 2 and 3) -/

section GlobalConvergenceTheorems

private noncomputable def projTheta (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    DNNNSRState l n d →L[ℝ] FCNNParams l d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ ξ.snd.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma projTheta_apply {l n : ℕ} {d : Fin (l + 2) → ℕ} (ξ : DNNNSRState l n d) :
    projTheta l n d ξ = ξ.snd.snd := rfl

private lemma norm_projTheta_le {l n : ℕ} {d : Fin (l + 2) → ℕ} (ξ : DNNNSRState l n d) :
    ‖projTheta l n d ξ‖ ≤ ‖ξ‖ := by
  have h1 : ‖ξ.snd.snd‖ ^ 2 ≤ ‖ξ.snd‖ ^ 2 := by
    conv_rhs => rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖ξ.snd.fst‖]
  have h2 : ‖ξ.snd‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    conv_rhs => rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖ξ.fst‖]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (norm_nonneg _)))

private lemma norm_sq_prod_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (u : E₁) (v : E₂) :
    ‖(u, v)‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases max_cases ‖u‖ ‖v‖ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [sq_nonneg ‖v‖]
  · rw [h]; linarith [sq_nonneg ‖u‖]

private lemma norm_sq_dnnnsrState_decomp {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ : DNNNSRState l n d) :
    ‖ξ‖ ^ 2 = (∑ q : Fin n, ∑ i : Fin l, ‖ξ.fst q i‖ ^ 2) +
      (∑ j : Fin (l + 1), ‖ξ.snd.fst j‖ ^ 2) + ‖ξ.snd.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  have hfst : (∑ q : Fin n, ‖ξ.fst q‖ ^ 2) = ∑ q : Fin n, ∑ i : Fin l, ‖ξ.fst q i‖ ^ 2 :=
    Finset.sum_congr rfl fun q _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
  rw [hfst]
  ring

private noncomputable def stepWeight {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) : ℝ :=
  ((1 + R.δ (k + 1)) / 2) * ((R.γ - 1) * R.L_θ k / 4)

private lemma stepWeight_pos {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    0 < stepWeight R k := by
  dsimp only [stepWeight]
  have h1 : 0 < 1 + R.δ (k + 1) := by linarith [R.hδ_nonneg (k + 1)]
  have h2 : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
  have h3 : 0 < R.L_θ k := R.hL_pos k
  positivity

private lemma stepWeight_ge_of_lb {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_min : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k) (k : ℕ) :
    (1 / 2) * ((R.γ - 1) * L_min / 4) ≤ stepWeight R k := by
  dsimp only [stepWeight]
  have hγ1 : 0 ≤ R.γ - 1 := sub_nonneg.mpr R.hγ_gt_one.le
  have hγ : 0 ≤ (R.γ - 1) / 4 := div_nonneg hγ1 (by norm_num)
  have h1 : (1 / 2 : ℝ) ≤ (1 + R.δ (k + 1)) / 2 := by linarith [R.hδ_nonneg (k + 1)]
  have h2 : (R.γ - 1) * L_min / 4 ≤ (R.γ - 1) * R.L_θ k / 4 := by
    calc (R.γ - 1) * L_min / 4 = L_min * ((R.γ - 1) / 4) := by ring
      _ ≤ R.L_θ k * ((R.γ - 1) / 4) := mul_le_mul_of_nonneg_right (hL_lb k) hγ
      _ = (R.γ - 1) * R.L_θ k / 4 := by ring
  exact mul_le_mul h1 h2 (by positivity) (by linarith [R.hδ_nonneg (k + 1)])

private lemma stepWeight_le_of_ub {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_max : ℝ} (hL_ub : ∀ k, R.L_θ k ≤ L_max) (k : ℕ) :
    stepWeight R k ≤ (R.γ - 1) * L_max / 4 := by
  dsimp only [stepWeight]
  have hγ : 0 ≤ (R.γ - 1) / 4 := div_nonneg (sub_nonneg.mpr R.hγ_gt_one.le) (by norm_num)
  have h1 : (1 + R.δ (k + 1)) / 2 ≤ 1 := by linarith [R.hδ_lt_one (k + 1)]
  have h2 : (R.γ - 1) * R.L_θ k / 4 ≤ (R.γ - 1) * L_max / 4 := by
    calc (R.γ - 1) * R.L_θ k / 4 = R.L_θ k * ((R.γ - 1) / 4) := by ring
      _ ≤ L_max * ((R.γ - 1) / 4) := mul_le_mul_of_nonneg_right (hL_ub k) hγ
      _ = (R.γ - 1) * L_max / 4 := by ring
  have hnn : 0 ≤ (R.γ - 1) * R.L_θ k / 4 :=
    mul_nonneg hγ (R.hL_pos k).le |>.trans_eq (by ring)
  exact (mul_le_mul h1 h2 hnn zero_le_one).trans_eq (one_mul _)

private noncomputable def lyapunovState {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    DNNNSRState l n d × FCNNParams l d :=
  (ξ k, Real.sqrt (stepWeight R k) • ((ξ k).snd.snd - thetaPrev ξ k))

private lemma lyapunovState_fst {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    (lyapunovState R k).1 = ξ k := rfl

private lemma lyapunovState_snd {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    (lyapunovState R k).2 = Real.sqrt (stepWeight R k) • ((ξ k).snd.snd - thetaPrev ξ k) := rfl

private abbrev zeroProjTheta (l n : ℕ) (d : Fin (l + 2) → ℕ) :
    DNNNSRState l n d →L[ℝ] FCNNParams l d := 0

private lemma norm_zeroProjTheta_le {l n : ℕ} {d : Fin (l + 2) → ℕ} (ξ : DNNNSRState l n d) :
    ‖zeroProjTheta l n d ξ‖ ≤ ‖ξ‖ := by
  simp [zeroProjTheta]

private lemma isBounded_lyapunovState_of_isBounded {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_max : ℝ} (hL_ub : ∀ k, R.L_θ k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range ξ)) :
    Bornology.IsBounded (Set.range (lyapunovState R)) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  let R₀ : ℝ := max r 0
  have hξ_norm : ∀ k, ‖ξ k‖ ≤ R₀ := fun k ↦ by
    have h := hr (Set.mem_range_self k)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left r 0)
  let w_max : ℝ := (R.γ - 1) * L_max / 4
  have hw_max_pos : 0 < w_max := by
    have hγ := sub_pos.mpr R.hγ_gt_one
    have hL := (R.hL_pos 0).trans_le (hL_ub 0)
    positivity
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max R₀ (Real.sqrt w_max * (2 * R₀)), ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hprev : ‖thetaPrev ξ k‖ ≤ R₀ := by
    cases k with
    | zero => rw [thetaPrev_zero]; exact (norm_projTheta_le (ξ 0)).trans (hξ_norm 0)
    | succ m => rw [thetaPrev_succ]; exact (norm_projTheta_le (ξ m)).trans (hξ_norm m)
  have hdiff : ‖(ξ k).snd.snd - thetaPrev ξ k‖ ≤ 2 * R₀ := by
    calc ‖(ξ k).snd.snd - thetaPrev ξ k‖
        ≤ ‖(ξ k).snd.snd‖ + ‖thetaPrev ξ k‖ := norm_sub_le _ _
      _ ≤ ‖ξ k‖ + R₀ := add_le_add (norm_projTheta_le (ξ k)) hprev
      _ ≤ R₀ + R₀ := add_le_add (hξ_norm k) le_rfl
      _ = 2 * R₀ := by ring
  have hsnd : ‖(lyapunovState R k).2‖ ≤ Real.sqrt w_max * (2 * R₀) := by
    rw [lyapunovState_snd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (stepWeight_le_of_ub R hL_ub k)) hdiff
      (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [lyapunovState_fst]
  exact max_le ((hξ_norm k).trans (le_max_left _ _)) (hsnd.trans (le_max_right _ _))

private noncomputable def lyapunovObj {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (act : Fin (l + 1) → ℝ → ℝ) (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ)
    (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ) (M : ℝ)
    (p : DNNNSRState l n d × FCNNParams l d) : EReal :=
  totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M p.1 +
    ((quadDiff 1 (zeroProjTheta l n d) p : ℝ) : EReal)

private lemma lyapunovObj_coe {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    {p : DNNNSRState l n d × FCNNParams l d} (hp : paramsLinfNorm p.1.snd.snd ≤ M) :
    lyapunovObj act Ω X hdim lam α β μ_h μ_v M p =
      ((totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
          p.1.fst p.1.snd.fst p.1.snd.snd +
        quadDiff 1 (zeroProjTheta l n d) p : ℝ) : EReal) := by
  dsimp only [lyapunovObj]
  rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hp, EReal.coe_add]

private lemma quadDiff_lyapunovState {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    quadDiff 1 (zeroProjTheta l n d) (lyapunovState R k) =
      stepWeight R k * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by
  dsimp only [quadDiff, lyapunovState, zeroProjTheta]
  rw [zero_apply, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (stepWeight_pos R k).le, one_mul]

private lemma norm_sq_sub_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  linarith

private lemma theorem_2_hH1_hc_xi {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    {a₁ η : ℝ} (ha₁_h : a₁ ≤ 1 / (2 * (1 + ∑ i : Fin l, μ_h i)))
    (ha₁_v : a₁ ≤ 1 / (2 * (1 + ∑ j : Fin (l + 1), μ_v j))) (ha₁_η : a₁ ≤ η / 2) (k : ℕ) :
    a₁ * ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
      (∑ q : Fin n, ∑ i : Fin l,
        ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
      (∑ j : Fin (l + 1),
        ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
      (η / 2) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 := by
  let μ_h_max : ℝ := 1 + ∑ i : Fin l, μ_h i
  let μ_v_max : ℝ := 1 + ∑ j : Fin (l + 1), μ_v j
  have hc1 : a₁ * (∑ q : Fin n, ∑ i : Fin l, ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) ≤
      ∑ q : Fin n, ∑ i : Fin l,
        ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hμ := hμ_h i
    have hμ_le : μ_h i ≤ μ_h_max :=
      (Finset.single_le_sum (fun i' _ ↦ (hμ_h i').le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hinv : 1 / (2 * μ_h_max) ≤ 1 / (2 * μ_h i) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hμ_le])
    have hgam : 1 / (2 * μ_h i) ≤ (2 * R.γ_h - 1) / (2 * μ_h i) :=
      div_le_div_of_nonneg_right (by linarith only [R.hγ_h_ge_one]) (by positivity)
    exact ha₁_h.trans (hinv.trans hgam)
  have hc2 : a₁ * (∑ j : Fin (l + 1), ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) ≤
      ∑ j : Fin (l + 1),
        ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hμ := hμ_v j
    have hμ_le : μ_v j ≤ μ_v_max :=
      (Finset.single_le_sum (fun j' _ ↦ (hμ_v j').le) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hinv : 1 / (2 * μ_v_max) ≤ 1 / (2 * μ_v j) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hμ_le])
    have hgam : 1 / (2 * μ_v j) ≤ (2 * R.γ_v - 1) / (2 * μ_v j) :=
      div_le_div_of_nonneg_right (by linarith only [R.hγ_v_ge_one]) (by positivity)
    exact ha₁_v.trans (hinv.trans hgam)
  have hc3 : a₁ * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 ≤
      (η / 2) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ha₁_η (sq_nonneg _)
  rw [norm_sq_dnnnsrState_decomp (ξ (k + 1) - ξ k)]
  change a₁ * ((∑ q : Fin n, ∑ i : Fin l, ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
    (∑ j : Fin (l + 1), ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
    ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) ≤ _
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add hc1 hc2) hc3

private lemma theorem_2_hH1_hu_diff {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_max η : ℝ} (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hη_pos : 0 < η) (k : ℕ) :
    let w_max : ℝ := (R.γ - 1) * L_max / 4
    (η / (4 * w_max)) * ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ ^ 2 ≤
      (η / 2) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 +
        (η / 2) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by
  intro w_max
  have hγ_pos : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
  have hL_max_pos : 0 < L_max := (R.hL_pos 0).trans_le (hL_ub 0)
  have hw_max_pos : 0 < w_max := by positivity
  have ha₂ : 0 < η / (4 * w_max) := by positivity
  have htri := norm_sq_sub_le_two_mul_add (lyapunovState R (k + 1)).2 (lyapunovState R k).2
  have hn1 : ‖(lyapunovState R (k + 1)).2‖ ^ 2 ≤
      w_max * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 := by
    rw [lyapunovState_snd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (stepWeight_pos R (k + 1)).le, thetaPrev_succ]
    exact mul_le_mul_of_nonneg_right (stepWeight_le_of_ub R hL_ub (k + 1)) (sq_nonneg _)
  have hn0 : ‖(lyapunovState R k).2‖ ^ 2 ≤
      w_max * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by
    rw [lyapunovState_snd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (stepWeight_pos R k).le]
    exact mul_le_mul_of_nonneg_right (stepWeight_le_of_ub R hL_ub k) (sq_nonneg _)
  have hcoef : (η / (4 * w_max)) * (2 * w_max) = η / 2 := by
    field_simp [hw_max_pos.ne']
    ring
  calc (η / (4 * w_max)) * ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ ^ 2
      ≤ (η / (4 * w_max)) * (2 * ‖(lyapunovState R (k + 1)).2‖ ^ 2 +
          2 * ‖(lyapunovState R k).2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htri ha₂.le
    _ ≤ (η / (4 * w_max)) * (2 * (w_max * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) +
          2 * (w_max * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hn1 zero_le_two)
          (mul_le_mul_of_nonneg_left hn0 zero_le_two)) ha₂.le
    _ = ((η / (4 * w_max)) * (2 * w_max)) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 +
          ((η / (4 * w_max)) * (2 * w_max)) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by ring
    _ = (η / 2) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 +
          (η / 2) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by rw [hcoef]

private lemma theorem_2_hH1_gap {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_min δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max) (k : ℕ) :
    ((1 - δ_max) / 2) * ((R.γ - 1) * L_min / 4) ≤
      ((1 - R.δ (k + 2)) / 2) * ((R.γ - 1) * R.L_θ (k + 1) / 4) := by
  have hγ_pos : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
  have hd : (1 - δ_max) / 2 ≤ (1 - R.δ (k + 2)) / 2 := by linarith [hδ_ub k]
  have hL : (R.γ - 1) * L_min / 4 ≤ (R.γ - 1) * R.L_θ (k + 1) / 4 := by
    have hγ0 : 0 ≤ (R.γ - 1) / 4 := div_nonneg hγ_pos.le (by norm_num)
    calc (R.γ - 1) * L_min / 4 = L_min * ((R.γ - 1) / 4) := by ring
      _ ≤ R.L_θ (k + 1) * ((R.γ - 1) / 4) := mul_le_mul_of_nonneg_right (hL_lb (k + 1)) hγ0
      _ = (R.γ - 1) * R.L_θ (k + 1) / 4 := by ring
  exact mul_le_mul hd hL (by positivity) (by linarith [R.hδ_lt_one (k + 2)])

private lemma theorem_2_hH1 {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max) :
    ∃ a' > (0 : ℝ), ∀ k,
      lyapunovObj act Ω X hdim lam α β μ_h μ_v M (lyapunovState R (k + 1)) +
          ((a' * ‖lyapunovState R (k + 1) - lyapunovState R k‖ ^ 2 : ℝ) : EReal) ≤
        lyapunovObj act Ω X hdim lam α β μ_h μ_v M (lyapunovState R k) := by
  let μ_h_max : ℝ := 1 + ∑ i : Fin l, μ_h i
  let μ_v_max : ℝ := 1 + ∑ j : Fin (l + 1), μ_v j
  have hμh_pos : 0 < μ_h_max :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hμ_h i).le)
  have hμv_pos : 0 < μ_v_max :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (hμ_v j).le)
  let a_h : ℝ := 1 / (2 * μ_h_max)
  let a_v : ℝ := 1 / (2 * μ_v_max)
  let w_min : ℝ := (R.γ - 1) * L_min / 4
  let w_max : ℝ := (R.γ - 1) * L_max / 4
  let η : ℝ := ((1 - δ_max) / 2) * w_min
  have hγ_pos : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
  have hL_max_pos : 0 < L_max := hL_min.trans_le ((hL_lb 0).trans (hL_ub 0))
  have hw_min_pos : 0 < w_min := by positivity
  have hw_max_pos : 0 < w_max := by positivity
  have hη_pos : 0 < η := by have hd : 0 < 1 - δ_max := sub_pos.mpr hδ_max; positivity
  let a₁ : ℝ := min a_h (min a_v (η / 2))
  let a₂ : ℝ := η / (4 * w_max)
  let a : ℝ := min a₁ a₂
  have ha₁ : 0 < a₁ := lt_min (by positivity) (lt_min (by positivity) (half_pos hη_pos))
  have ha₂ : 0 < a₂ := by positivity
  have ha_pos : 0 < a := lt_min ha₁ ha₂
  refine ⟨a, ha_pos, fun k ↦ ?_⟩
  rw [lyapunovObj_coe (R.paramsLinfNorm_le hM (k + 1)),
    lyapunovObj_coe (R.paramsLinfNorm_le hM k), ← EReal.coe_add, EReal.coe_le_coe_iff,
    lyapunovState_fst, lyapunovState_fst]
  have hdesc := oneStep_lyapunov_descent R hM hα hβ hμ_h hμ_v k
  have hnorm_z : a * ‖lyapunovState R (k + 1) - lyapunovState R k‖ ^ 2 ≤
      a₁ * ‖ξ (k + 1) - ξ k‖ ^ 2 +
        a₂ * ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ ^ 2 := by
    have hprod : ‖lyapunovState R (k + 1) - lyapunovState R k‖ ^ 2 ≤
        ‖ξ (k + 1) - ξ k‖ ^ 2 + ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ ^ 2 :=
      norm_sq_prod_le (ξ (k + 1) - ξ k) ((lyapunovState R (k + 1)).2 - (lyapunovState R k).2)
    have h1 := mul_le_mul_of_nonneg_left hprod ha_pos.le
    rw [mul_add] at h1
    exact h1.trans (add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) (sq_nonneg _)))
  have hc_xi := theorem_2_hH1_hc_xi R hμ_h hμ_v (a₁ := a₁) (η := η) (min_le_left a_h _)
    ((min_le_right a_h _).trans (min_le_left a_v _))
    ((min_le_right a_h _).trans (min_le_right a_v _)) k
  have hu_diff := theorem_2_hH1_hu_diff R hL_ub hη_pos k
  have hθ_curr : quadDiff 1 (zeroProjTheta l n d) (lyapunovState R (k + 1)) +
        η * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 ≤
      ((R.γ - 1) * R.L_θ (k + 1) / 4) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 := by
    rw [quadDiff_lyapunovState R (k + 1), thetaPrev_succ]
    have hgap := theorem_2_hH1_gap R hL_min hL_lb hδ_ub k
    have hcoef : stepWeight R (k + 1) + η ≤ (R.γ - 1) * R.L_θ (k + 1) / 4 := by
      dsimp only [stepWeight, η, w_min] at hgap ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖)
    linarith
  have hθ_prev : (R.δ (k + 1) * (R.γ - 1) * R.L_θ k / 4) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 +
        (η / 2) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 ≤
      quadDiff 1 (zeroProjTheta l n d) (lyapunovState R k) := by
    rw [quadDiff_lyapunovState R k]
    cases k with
    | zero => simp [thetaPrev_zero]
    | succ m =>
      have hgap := (half_le_self hη_pos.le).trans (theorem_2_hH1_gap R hL_min hL_lb hδ_ub m)
      have hcoef : R.δ (m + 2) * (R.γ - 1) * R.L_θ (m + 1) / 4 + η / 2 ≤ stepWeight R (m + 1) := by
        dsimp only [stepWeight, η, w_min] at hgap ⊢; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (sq_nonneg ‖(ξ (m + 1)).snd.snd - thetaPrev ξ (m + 1)‖)
      linarith
  linarith

private lemma norm_fst_lyapunovState_sub {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (k : ℕ) :
    ‖ξ (k + 1) - ξ k‖ ≤ ‖lyapunovState R (k + 1) - lyapunovState R k‖ := by
  have h : ‖(lyapunovState R (k + 1) - lyapunovState R k).1‖ ≤
      ‖lyapunovState R (k + 1) - lyapunovState R k‖ :=
    norm_fst_le _
  rwa [Prod.fst_sub, lyapunovState_fst, lyapunovState_fst] at h

private lemma norm_theta_sub_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (ξ₁ ξ₂ : DNNNSRState l n d) :
    ‖ξ₁.snd.snd - ξ₂.snd.snd‖ ≤ ‖ξ₁ - ξ₂‖ := by
  have h1 : ‖projTheta l n d (ξ₁ - ξ₂)‖ ≤ ‖ξ₁ - ξ₂‖ := norm_projTheta_le (ξ₁ - ξ₂)
  have h2 : projTheta l n d (ξ₁ - ξ₂) = ξ₁.snd.snd - ξ₂.snd.snd := rfl
  rwa [h2] at h1

private lemma opNorm_comp_fst_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (w : E₁ →L[ℝ] ℝ) :
    ‖w.comp (ContinuousLinearMap.fst ℝ E₁ E₂)‖ ≤ ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦
    (w.le_opNorm v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg w))

private lemma opNorm_fderiv_quadDiff_zero_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (p : E₁ × E₂) :
    ‖fderiv ℝ (quadDiff 1 (0 : E₁ →L[ℝ] E₂)) p‖ ≤ 2 * ‖p.2‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_quadDiff_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
  simp only [zero_apply, zero_sub, inner_neg_left, inner_neg_right, neg_neg, mul_one]
  calc 2 * |⟪p.2, v.2⟫_ℝ| ≤ 2 * (‖p.2‖ * ‖v.2‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p.2 v.2) zero_le_two
    _ ≤ 2 * (‖p.2‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
          zero_le_two
    _ = 2 * ‖p.2‖ * ‖v‖ := by ring

private lemma norm_lyapunovState_snd_succ_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_max : ℝ} (hL_ub : ∀ k, R.L_θ k ≤ L_max) (k : ℕ) :
    ‖(lyapunovState R (k + 1)).2‖ ≤
      Real.sqrt ((R.γ - 1) * L_max / 4) * ‖lyapunovState R (k + 1) - lyapunovState R k‖ := by
  rw [lyapunovState_snd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), thetaPrev_succ]
  calc Real.sqrt (stepWeight R (k + 1)) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖
      ≤ Real.sqrt ((R.γ - 1) * L_max / 4) * ‖ξ (k + 1) - ξ k‖ :=
        mul_le_mul (Real.sqrt_le_sqrt (stepWeight_le_of_ub R hL_ub (k + 1)))
          (norm_theta_sub_le (ξ (k + 1)) (ξ k)) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((R.γ - 1) * L_max / 4) * ‖lyapunovState R (k + 1) - lyapunovState R k‖ :=
        mul_le_mul_of_nonneg_left (norm_fst_lyapunovState_sub R k) (Real.sqrt_nonneg _)

private lemma norm_theta_sub_thetaPrev_le_lyapunov {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    {L_min L_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (k : ℕ) :
    ‖(ξ k).snd.snd - thetaPrev ξ k‖ ≤
      ((1 + Real.sqrt ((R.γ - 1) * L_max / 4)) /
          Real.sqrt ((1 / 2) * ((R.γ - 1) * L_min / 4))) *
        ‖lyapunovState R (k + 1) - lyapunovState R k‖ := by
  have hγ_pos : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
  have hc_min_pos : 0 < (1 / 2) * ((R.γ - 1) * L_min / 4) := by positivity
  have hsc_pos : 0 < Real.sqrt ((1 / 2) * ((R.γ - 1) * L_min / 4)) := Real.sqrt_pos.mpr hc_min_pos
  have hlb : Real.sqrt ((1 / 2) * ((R.γ - 1) * L_min / 4)) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ≤
      ‖(lyapunovState R k).2‖ := by
    rw [lyapunovState_snd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (stepWeight_ge_of_lb R hL_min hL_lb k)) (norm_nonneg _)
  have h2_snd : ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ ≤
      ‖lyapunovState R (k + 1) - lyapunovState R k‖ := by
    have h : ‖(lyapunovState R (k + 1) - lyapunovState R k).2‖ ≤
        ‖lyapunovState R (k + 1) - lyapunovState R k‖ := norm_snd_le _
    rwa [Prod.snd_sub] at h
  have hu_next := norm_lyapunovState_snd_succ_le R hL_ub k
  have htri : ‖(lyapunovState R k).2‖ ≤
      ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ + ‖(lyapunovState R (k + 1)).2‖ := by
    calc ‖(lyapunovState R k).2‖
        = ‖-((lyapunovState R (k + 1)).2 - (lyapunovState R k).2) +
            (lyapunovState R (k + 1)).2‖ := by congr 1; abel
      _ ≤ ‖-((lyapunovState R (k + 1)).2 - (lyapunovState R k).2)‖ +
            ‖(lyapunovState R (k + 1)).2‖ := norm_add_le _ _
      _ = ‖(lyapunovState R (k + 1)).2 - (lyapunovState R k).2‖ +
            ‖(lyapunovState R (k + 1)).2‖ := by rw [norm_neg]
  have hub : ‖(lyapunovState R k).2‖ ≤
      (1 + Real.sqrt ((R.γ - 1) * L_max / 4)) * ‖lyapunovState R (k + 1) - lyapunovState R k‖ := by
    linarith [htri, h2_snd, hu_next]
  rw [div_mul_eq_mul_div, le_div_iff₀' hsc_pos]
  exact hlb.trans hub

private lemma opNorm_fderiv_quadDiff_zero_state {l n : ℕ} {d : Fin (l + 2) → ℕ}
    (p : DNNNSRState l n d × FCNNParams l d) :
    ‖fderiv ℝ (quadDiff 1 (zeroProjTheta l n d)) p‖ ≤ 2 * ‖p.2‖ :=
  opNorm_fderiv_quadDiff_zero_le p

private lemma theorem_2_hH2_mem {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    {p : DNNNSRState l n d × FCNNParams l d} {w : DNNNSRState l n d →L[ℝ] ℝ}
    (hw_mem : w ∈ VariationalAnalysis.limitingSubdiff
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) p.1) :
    w.comp (ContinuousLinearMap.fst ℝ (DNNNSRState l n d) (FCNNParams l d)) +
        fderiv ℝ (quadDiff 1 (zeroProjTheta l n d)) p ∈
      VariationalAnalysis.limitingSubdiff (lyapunovObj act Ω X hdim lam α β μ_h μ_v M) p := by
  let π := zeroProjTheta l n d
  change w.comp (ContinuousLinearMap.fst ℝ _ _) + fderiv ℝ (quadDiff 1 π) p ∈
    VariationalAnalysis.limitingSubdiff
      (fun q : DNNNSRState l n d × FCNNParams l d ↦
        totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M q.1 +
          ((quadDiff 1 π q : ℝ) : EReal)) p
  rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    ((contDiff_quadDiff 1 π).of_le le_top).contDiffAt, add_sub_cancel_right]
  exact mem_limitingSubdiff_comp_fst_of_mem p.2 hw_mem

private lemma theorem_2_hH2 {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) :
    ∃ b > (0 : ℝ), ∀ k,
      ∃ u ∈ VariationalAnalysis.limitingSubdiff
          (lyapunovObj act Ω X hdim lam α β μ_h μ_v M) (lyapunovState R (k + 1)),
        ‖u‖ ≤ b * ‖lyapunovState R (k + 1) - lyapunovState R k‖ := by
  obtain ⟨b₀, hb₀, hstep⟩ := exists_limitingSubdiff_totalObjectiveEReal_step_of_bounds
    R hM hα hβ hμ_h hμ_v hact hL_min hL_lb hL_ub
  let w_max : ℝ := (R.γ - 1) * L_max / 4
  let c_min : ℝ := (1 / 2) * ((R.γ - 1) * L_min / 4)
  have hγ_pos : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
  have hL_max_pos : 0 < L_max := hL_min.trans_le ((hL_lb 0).trans (hL_ub 0))
  have hw_max_pos : 0 < w_max := by positivity
  have hc_min_pos : 0 < c_min := by positivity
  let b : ℝ := b₀ * (1 + (1 + Real.sqrt w_max) / Real.sqrt c_min) + 2 * Real.sqrt w_max
  have hb_pos : 0 < b := by positivity
  refine ⟨b, hb_pos, fun k ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_norm⟩ := hstep k
  refine ⟨w.comp (ContinuousLinearMap.fst ℝ (DNNNSRState l n d) (FCNNParams l d)) +
      fderiv ℝ (quadDiff 1 (zeroProjTheta l n d)) (lyapunovState R (k + 1)),
    theorem_2_hH2_mem hw_mem, ?_⟩
  have h1 := norm_fst_lyapunovState_sub R k
  have hu_next := norm_lyapunovState_snd_succ_le R hL_ub k
  have hθ_prev := norm_theta_sub_thetaPrev_le_lyapunov R hL_min hL_lb hL_ub k
  have hw_step : ‖w.comp (ContinuousLinearMap.fst ℝ (DNNNSRState l n d) (FCNNParams l d))‖ ≤
      (b₀ * (1 + (1 + Real.sqrt w_max) / Real.sqrt c_min)) *
        ‖lyapunovState R (k + 1) - lyapunovState R k‖ :=
    (opNorm_comp_fst_le w).trans <| hw_norm.trans <|
      (mul_le_mul_of_nonneg_left (add_le_add h1 hθ_prev) hb₀.le).trans_eq (by ring)
  have hfd_step : ‖fderiv ℝ (quadDiff 1 (zeroProjTheta l n d)) (lyapunovState R (k + 1))‖ ≤
      (2 * Real.sqrt w_max) * ‖lyapunovState R (k + 1) - lyapunovState R k‖ :=
    (opNorm_fderiv_quadDiff_zero_state (lyapunovState R (k + 1))).trans <|
      (mul_le_mul_of_nonneg_left hu_next zero_le_two).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hw_step hfd_step).trans_eq (by dsimp only [b]; ring))

private lemma theorem_2_hH3 {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (hM : 0 ≤ M)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    (p : DNNNSRState l n d × FCNNParams l d) (σ : ℕ → ℕ) (_ : StrictMono σ)
    (hlim : Tendsto (lyapunovState R ∘ σ) atTop (𝓝 p)) :
    lyapunovObj act Ω X hdim lam α β μ_h μ_v M p ≠ ⊤ ∧
      Tendsto (fun j ↦ (lyapunovObj act Ω X hdim lam α β μ_h μ_v M
        (lyapunovState R (σ j))).toReal) atTop
        (𝓝 (lyapunovObj act Ω X hdim lam α β μ_h μ_v M p).toReal) := by
  have hξ_lim : Tendsto (ξ ∘ σ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hθ_cont : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.snd) :=
    (projTheta l n d).continuous
  have hθ_lim : Tendsto (fun j ↦ (ξ (σ j)).snd.snd) atTop (𝓝 p.1.snd.snd) :=
    (hθ_cont.tendsto p.1).comp hξ_lim
  have hp_box : paramsLinfNorm p.1.snd.snd ≤ M :=
    (isClosed_paramsLinfBall M).mem_of_tendsto hθ_lim
      (Eventually.of_forall fun j ↦ R.paramsLinfNorm_le hM (σ j))
  have hp_coe := lyapunovObj_coe (act := act) (Ω := Ω) (X := X) (hdim := hdim)
    (lam := lam) (α := α) (β := β) (μ_h := μ_h) (μ_v := μ_v) (M := M) hp_box
  have hcont_Qreal : Continuous (fun ζ : DNNNSRState l n d ↦
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd) :=
    continuous_totalObjectiveReal (fun j ↦ (hact j).continuous)
  have hcont_Φreal : Continuous (fun q : DNNNSRState l n d × FCNNParams l d ↦
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v q.1.fst q.1.snd.fst q.1.snd.snd +
        quadDiff 1 (zeroProjTheta l n d) q) :=
    (hcont_Qreal.comp continuous_fst).add
      (contDiff_quadDiff 1 (zeroProjTheta l n d)).continuous
  refine ⟨by rw [hp_coe]; exact EReal.coe_ne_top _, ?_⟩
  rw [hp_coe, EReal.toReal_coe]
  exact ((hcont_Φreal.tendsto p).comp hlim).congr fun j ↦ by
    dsimp only [Function.comp_apply]
    rw [lyapunovObj_coe (R.paramsLinfNorm_le hM (σ j)), EReal.toReal_coe]

private lemma isSubdiffKLFun_lyapunovObj {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M)) :
    VariationalAnalysis.IsSubdiffKLFun (lyapunovObj act Ω X hdim lam α β μ_h μ_v M) := by
  change VariationalAnalysis.IsSubdiffKLFun
    (fun p : DNNNSRState l n d × FCNNParams l d ↦
      totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M p.1 +
        ((1 * ‖zeroProjTheta l n d p.1 - p.2‖ ^ 2 : ℝ) : EReal))
  exact isSubdiffKLFun_add_quad_diff hkl norm_zeroProjTheta_le zero_lt_one

private lemma isCriticalPoint_of_zero_mem_lyapunovObj {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}
    {z_star : DNNNSRState l n d × FCNNParams l d}
    (hz_crit : (0 : DNNNSRState l n d × FCNNParams l d →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (lyapunovObj act Ω X hdim lam α β μ_h μ_v M) z_star) :
    IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) z_star.1 := by
  have hbds := subdiff_add_quadDiff_bounds (π := zeroProjTheta l n d)
    norm_zeroProjTheta_le zero_lt_one hz_crit
  have hw0 : ((0 : DNNNSRState l n d × FCNNParams l d →L[ℝ] ℝ) -
      fderiv ℝ (quadDiff 1 (zeroProjTheta l n d)) (z_star.1, z_star.2)).comp
      (ContinuousLinearMap.inl ℝ (DNNNSRState l n d) (FCNNParams l d)) = 0 := by
    rw [← norm_le_zero_iff]
    simpa only [norm_zero] using hbds.2.2.2
  rw [isCriticalPoint_iff, ← hw0]
  exact hbds.1

/-- **Theorem 2 (`arXiv:2403.10232v1`) for bounded `DNNNSRRun`s**:
assuming `VariationalAnalysis.IsSubdiffKLFun` for `totalObjectiveEReal`, uniform bounds
`0 < L_min ≤ R.L_θ k ≤ L_max` and `R.δ (k + 2) ≤ δ_max < 1`, and boundedness of `Set.range ξ`,
the sequence `ξ` has finite length `∑ k, ‖ξ (k + 1) - ξ k‖ < ∞` and converges to a critical point
`ξ_star` of `totalObjectiveEReal`, with objective convergence `Q(ξ_k) → Q(ξ_star)`. -/
theorem theorem_2_of_isBounded {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max)
    (hbdd : Bornology.IsBounded (Set.range ξ))
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M)) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : DNNNSRState l n d,
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_star ∧
        Tendsto (fun k ↦ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd) atTop
          (𝓝 (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            ξ_star.fst ξ_star.snd.fst ξ_star.snd.snd)) := by
  have hbot : ∀ p, lyapunovObj act Ω X hdim lam α β μ_h μ_v M p ≠ ⊥ := fun p ↦
    ereal_add_coe_ne_bot_iff.mpr (totalObjectiveEReal_ne_bot l d act Ω X hdim lam α β μ_h μ_v M _)
  have hΦ_kl := isSubdiffKLFun_lyapunovObj hkl
  have hz_bdd : Bornology.IsBounded (Set.range (lyapunovState R)) :=
    isBounded_lyapunovState_of_isBounded R hL_ub hbdd
  have htop : ∀ m, lyapunovObj act Ω X hdim lam α β μ_h μ_v M (lyapunovState R m) ≠ ⊤ :=
    fun m ↦ by
      rw [lyapunovObj_coe (R.paramsLinfNorm_le hM m)]
      exact EReal.coe_ne_top _
  have hH1 := theorem_2_hH1 R hM hα hβ hμ_h hμ_v hL_min hL_lb hL_ub hδ_max hδ_ub
  have hH2 := theorem_2_hH2 R hM hα hβ hμ_h hμ_v hact hL_min hL_lb hL_ub
  have hH3 := theorem_2_hH3 R hM hact
  have : ProperSpace (DNNNSRState l n d × FCNNParams l d) :=
    FiniteDimensional.proper ℝ (DNNNSRState l n d × FCNNParams l d)
  obtain ⟨_, _, hz_sum, z_star, hz_lim, hz_crit⟩ :=
    TauCeti.summable_norm_sub_and_tendsto_of_kl_descent
      hbot hΦ_kl hz_bdd htop hH1 hH2 hH3
  have hξ_sum : Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_fst_lyapunovState_sub R k) hz_sum
  have hξ_lim : Tendsto ξ atTop (𝓝 z_star.1) := (continuous_fst.tendsto z_star).comp hz_lim
  have hξ_crit := isCriticalPoint_of_zero_mem_lyapunovObj hz_crit
  have hcont_Qreal : Continuous (fun ζ : DNNNSRState l n d ↦
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd) :=
    continuous_totalObjectiveReal (fun j ↦ (hact j).continuous)
  exact ⟨hξ_sum, z_star.1, hξ_lim, hξ_crit, (hcont_Qreal.tendsto z_star.1).comp hξ_lim⟩

/-- **Theorem 2 (`arXiv:2403.10232v1`)**: under `0 ≤ lam`, `0 ≤ α`, `0 ≤ β`,
`0 < μ_h`, `0 < μ_v`, `0 ≤ M`, `C^1` activations, uniform bounds `0 < L_min ≤ R.L_θ k ≤ L_max`
and `R.δ (k + 2) ≤ δ_max < 1`, and `VariationalAnalysis.IsSubdiffKLFun` for `totalObjectiveEReal`,
every `DNNNSRRun` has finite length and converges to a critical point of `totalObjectiveEReal`. -/
theorem theorem_2_finite_length_and_tendsto {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M)) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : DNNNSRState l n d,
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_star ∧
        Tendsto (fun k ↦ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd) atTop
          (𝓝 (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            ξ_star.fst ξ_star.snd.fst ξ_star.snd.snd)) :=
  theorem_2_of_isBounded R hM hα hβ hμ_h hμ_v hact hL_min hL_lb hL_ub hδ_max hδ_ub
    (proposition_3_isBounded_range R hM hlam hα hβ hμ_h hμ_v hact) hkl

/-- **Theorem 2 (`arXiv:2403.10232v1`, `\label{theorem3}` literal limit-point form)**:
any cluster point `ξ_bar ∈ TauCeti.omegaLimitSet ξ` of a `DNNNSRRun` satisfying the KL and
uniform smoothness/extrapolation hypotheses is the full-sequence limit of `ξ` and is a critical
point of `totalObjectiveEReal`. -/
theorem theorem_2_tendsto_of_mem_omegaLimitSet {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M))
    {ξ_bar : DNNNSRState l n d} (hξ_bar : ξ_bar ∈ TauCeti.omegaLimitSet ξ) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      Tendsto ξ atTop (𝓝 ξ_bar) ∧
      IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_bar := by
  obtain ⟨hsum, ξ_star, hlim, hcrit, -⟩ := theorem_2_finite_length_and_tendsto R
    hM hlam hα hβ hμ_h hμ_v hact hL_min hL_lb hL_ub hδ_max hδ_ub hkl
  obtain ⟨σ, hσ, hσ_lim⟩ := TauCeti.mem_omegaLimitSet_iff_exists_subseq.mp hξ_bar
  have heq : ξ_bar = ξ_star := tendsto_nhds_unique hσ_lim (hlim.comp hσ.tendsto_atTop)
  subst heq
  exact ⟨hsum, hlim, hcrit⟩

/-- **Theorem 2 specialization to constant `L_θ`** and `R.δ (k + 2) ≤ δ_max < 1`. -/
theorem theorem_2_const_L {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_θ δ_max : ℝ} (hL : 0 < L_θ) (hL_eq : ∀ k, R.L_θ k = L_θ)
    (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M)) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : DNNNSRState l n d,
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_star ∧
        Tendsto (fun k ↦ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd) atTop
          (𝓝 (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            ξ_star.fst ξ_star.snd.fst ξ_star.snd.snd)) :=
  theorem_2_finite_length_and_tendsto R hM hlam hα hβ hμ_h hμ_v hact hL
    (fun k ↦ (hL_eq k).ge) (fun k ↦ (hL_eq k).le) hδ_max hδ_ub hkl

/-- **Theorem 3 (`arXiv:2403.10232v1`, Section IV-A, lines 922–927)**:
for any `DNNNSRRun` whose layer activations are `C^1` and univariate semialgebraic under
`0 ≤ lam`, `0 ≤ α`, `0 ≤ β`, `0 < μ_h`, `0 < μ_v`, `0 ≤ M`, and uniform bounds
`0 < L_min ≤ R.L_θ k ≤ L_max` and `R.δ (k + 2) ≤ δ_max < 1`, the full sequence has finite length
and converges to a critical point of `totalObjectiveEReal`. -/
theorem theorem_3_global_convergence_of_semialgebraic {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact_c1 : ∀ j, ContDiff ℝ 1 (act j))
    (hact_sa : ∀ j, TauCeti.IsUnarySemialgebraic (act j))
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : DNNNSRState l n d,
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_star ∧
        Tendsto (fun k ↦ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd) atTop
          (𝓝 (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            ξ_star.fst ξ_star.snd.fst ξ_star.snd.snd)) :=
  theorem_2_finite_length_and_tendsto R hM hlam hα hβ hμ_h hμ_v hact_c1
    hL_min hL_lb hL_ub hδ_max hδ_ub
    (proposition_4_isSubdiffKLFun_totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M hact_sa)

/-- **Theorem 3 with constant `L_θ`** and `R.δ (k + 2) ≤ δ_max < 1`. -/
theorem theorem_3_global_convergence_const_L {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact_c1 : ∀ j, ContDiff ℝ 1 (act j))
    (hact_sa : ∀ j, TauCeti.IsUnarySemialgebraic (act j))
    {L_θ δ_max : ℝ} (hL : 0 < L_θ) (hL_eq : ∀ k, R.L_θ k = L_θ)
    (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : DNNNSRState l n d,
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_star ∧
        Tendsto (fun k ↦ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd) atTop
          (𝓝 (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
            ξ_star.fst ξ_star.snd.fst ξ_star.snd.snd)) :=
  theorem_3_global_convergence_of_semialgebraic R hM hlam hα hβ hμ_h hμ_v hact_c1 hact_sa
    hL (fun k ↦ (hL_eq k).ge) (fun k ↦ (hL_eq k).le) hδ_max hδ_ub

/-- **End-to-end Algorithm 1 existence and global convergence**: from any feasible initialization
`ξ₀` (`paramsLinfNorm ξ₀.snd.snd ≤ M`), any `C^2` univariate semialgebraic activations, `γ > 1`,
`γ_h ≥ 1`, `γ_v ≥ 1`, and constant `δ₀ ∈ [0, 1)`, there exists a constant-`L_θ` `DNNNSRRun`
starting at `ξ₀` with finite length and converging to a critical point of `totalObjectiveEReal`. -/
theorem theorem_3_exists_dnnnsrRun_global_convergence {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M γ γ_h γ_v δ₀ : ℝ}
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hM : 0 ≤ M) (hγ : 1 < γ) (hγ_h : 1 ≤ γ_h) (hγ_v : 1 ≤ γ_v)
    (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt_one : δ₀ < 1)
    (hact_c2 : ∀ j, ContDiff ℝ 2 (act j))
    (hact_sa : ∀ j, TauCeti.IsUnarySemialgebraic (act j))
    (ξ₀ : DNNNSRState l n d) (hInit : paramsLinfNorm ξ₀.snd.snd ≤ M) :
    ∃ ξ : ℕ → DNNNSRState l n d,
      ξ 0 = ξ₀ ∧
      ∃ _ : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ,
        Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
        ∃ ξ_star : DNNNSRState l n d,
          Tendsto ξ atTop (𝓝 ξ_star) ∧
          IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_star := by
  obtain ⟨ξ, hξ0, R, _, _, _, hδ_eq, L_θ, hL_pos, hL_eq⟩ := exists_dnnnsrRun Ω X hdim hlam hα hβ
    hμ_h hμ_v hM hγ hγ_h hγ_v hδ₀_nonneg hδ₀_lt_one hact_c2 ξ₀ hInit
  have hact_c1 : ∀ j, ContDiff ℝ 1 (act j) := fun j ↦ (hact_c2 j).of_le (by norm_num)
  obtain ⟨hsum, ξ_star, hlim, hcrit, -⟩ := theorem_3_global_convergence_const_L R hM hlam hα hβ
    hμ_h hμ_v hact_c1 hact_sa hL_pos hL_eq hδ₀_lt_one (fun k ↦ (hδ_eq (k + 2)).le)
  exact ⟨ξ, hξ0, R, hsum, ξ_star, hlim, hcrit⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- **Joint intended-domain non-vacuity witness**: constructs a non-degenerate two-layer (`l = 1`),
two-column (`n = 2`), width-`![2, 2, 2]` FCNN matrix-completion problem with incomplete observation
mask `Ω = {p | p.1 = 0 ∨ p.2 = 1}`, nonzero matrix `X`, `rationalSigmoid` activations, active
extrapolation `δ₀ = 1 / 2`, and positive regularizers `lam = α = β = μ_h = μ_v = M = 1`,
proving that an infinite `DNNNSRRun` exists and satisfies Propositions 1–4 and Theorems 1–3
simultaneously. -/
theorem exists_nondegenerate_dnnnsrRun_global_convergence :
    let d : Fin 3 → ℕ := fun _ ↦ 2
    let act : Fin 2 → ℝ → ℝ := fun _ ↦ rationalSigmoid
    let Ω : Set (Fin (d 0) × Fin 2) := {p : Fin 2 × Fin 2 | p.1 = 0 ∨ p.2 = 1}
    let X : Matrix (Fin (d 0)) (Fin 2) ℝ :=
      (Matrix.of ![![1, 2], ![3, 4]] : Matrix (Fin 2) (Fin 2) ℝ)
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let μ_h : Fin 1 → ℝ := fun _ ↦ 1
    let μ_v : Fin 2 → ℝ := fun _ ↦ 1
    ((1 : Fin 2), (0 : Fin 2)) ∉ Ω ∧
    ∃ ξ : ℕ → DNNNSRState 1 2 d,
      ξ 0 = 0 ∧
      ∃ _ : DNNNSRRun 1 d act Ω X rfl 1 α β μ_h μ_v 1 ξ,
        Bornology.IsBounded (Set.range ξ) ∧
        (TauCeti.omegaLimitSet ξ).Nonempty ∧
        Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
        ∃ ξ_star : DNNNSRState 1 2 d,
          Tendsto ξ atTop (𝓝 ξ_star) ∧
          IsCriticalPoint
            (totalObjectiveEReal 1 d act Ω X rfl 1 α β μ_h μ_v 1) ξ_star := by
  intro d act Ω X α β μ_h μ_v
  have hnot_mem : ((1 : Fin 2), (0 : Fin 2)) ∉ Ω := by decide
  have hInit : paramsLinfNorm (0 : DNNNSRState 1 2 d).snd.snd ≤ 1 := by
    change paramsLinfNorm (0 : FCNNParams 1 d) ≤ 1
    rw [paramsLinfNorm_zero]
    norm_num
  obtain ⟨ξ, hξ0, R, hsum, ξ_star, hlim, hcrit⟩ :=
    theorem_3_exists_dnnnsrRun_global_convergence (l := 1) (n := 2) (d := d) (act := act)
      Ω X rfl (lam := 1) (α := α) (β := β) (μ_h := μ_h) (μ_v := μ_v) (M := 1)
      (γ := 2) (γ_h := 1) (γ_v := 1) (δ₀ := 1 / 2)
      zero_le_one (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_lt_one) zero_le_one one_lt_two le_rfl le_rfl (by norm_num) (by norm_num)
      (fun _ ↦ contDiff_two_rationalSigmoid) (fun _ ↦ isUnarySemialgebraic_rationalSigmoid)
      0 hInit
  have hact1 : ∀ j, ContDiff ℝ 1 (act j) := fun _ ↦ contDiff_two_rationalSigmoid.of_le (by norm_num)
  have hbdd := proposition_3_isBounded_range R zero_le_one zero_le_one (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hact1
  exact ⟨hnot_mem, ξ, hξ0, R, hbdd, TauCeti.nonempty_omegaLimitSet_of_isBounded hbdd,
    hsum, ξ_star, hlim, hcrit⟩

end GlobalConvergenceTheorems

end Papers.arxiv_2403_10232
