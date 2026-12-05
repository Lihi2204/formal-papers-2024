module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.Sensitivity
public import Papers.arxiv_2408_09661.SmoothingJacobian

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothing Uniform Inverse Bound, SSOSC Coercivity, and Derivative Bounds

Derivation of Assumption 3.1 (`HasUniformInverseBound`) from lower-level strong regularity,
together with SSOSC coercivity on the tangent space of strictly active constraints, Gram
orthogonal decomposition, LICQ left-inverse multipliers, and $C^1$ partial-derivative /
mean-value bounds for $(x, y) \mapsto \nabla_y f(x, y)$ and $\nabla_y g_i(x, y)$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.hasUniformInverseBound_of_hasLowerStrongRegularity`:
  derivation of `HasUniformInverseBound` from `HasLowerStrongRegularity`.
- `Papers.arxiv_2408_09661.BilevelProblem.ssoscCoercive`, `strictGramDecomp`, `activeLeftInvSM`:
  SSOSC coercivity, Gram orthogonal splitting, and active-gradient left inverses.
- `Papers.arxiv_2408_09661.BilevelProblem.mvt_xy_approx`, `mvt_xy_lip`,
  `contDiff_grad_lowerObj_sm`, `contDiff_grad_lowerIneq_sm`, `compact_xy_bounds`: mean-value
  and uniform derivative bounds on unit closed balls.

## Source correspondence

- `arXiv:2408.09661v1`, Section 3.1 (`\label{implicit-c}`, lines 1454-1592) and Section 3.2
  (Assumption `\label{C-bound}`, lines 1598-1620).

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Section 1: Uniform Inverse Bound from Lower-Level Strong Regularity -/

/-- Derivation of Assumption 3.1 (`HasUniformInverseBound`) from lower-level strong regularity
for any local KKT solution mapping `(ySol, uSol)` continuous at `xBar` with
`(ySol xBar, uSol xBar) = (yBar, uBar)`. -/
theorem hasUniformInverseBound_of_hasLowerStrongRegularity (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    {ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {uSol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    (hval : ySol xBar = yBar ∧ uSol xBar = uBar)
    (hcont : ContinuousAt (fun x ↦ WithLp.toLp 2 (ySol x, uSol x)) xBar) :
    ∃ δ > (0 : ℝ), ∃ μ > (0 : ℝ), P.HasUniformInverseBound xBar ySol uSol δ ρBar μ := by
  obtain ⟨δ_A, hδ_A, μ_A, hμ_A, hinv_A⟩ :=
    P.exists_uniform_bound_kktOperatorA_inv hsmooth hkkt hsr
  obtain ⟨δ_B, hδ_B, μ_B, hμ_B, hinv_B⟩ :=
    P.exists_uniform_sbal_inverse_bound hsmooth hkkt hsr hρBar
  have hsol_nhd : ∀ᶠ x in 𝓝 xBar,
      WithLp.toLp 2 (ySol x, uSol x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) δ_A :=
    hcont.eventually <| by
      rw [← hval.1, ← hval.2]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_A)
  let vMap : Euc d → Euc m := fun x ↦ uSol x + P.lowerIneq x (ySol x)
  have hv_cont : ContinuousAt vMap xBar := by
    have hg_c : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2) :=
      (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.continuous
    have hp_c : ContinuousAt (fun x ↦ WithLp.toLp 2 (x, ySol x)) xBar :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous.continuousAt).comp
        (continuousAt_id.prodMk (((WithLp.fstL 2 ℝ (Euc l) (Euc m)).continuous.continuousAt).comp
          hcont))
    exact (((WithLp.sndL 2 ℝ (Euc l) (Euc m)).continuous.continuousAt).comp hcont).add
      (hg_c.continuousAt.comp hp_c)
  rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨_, _, hcompl, _⟩
  have hstrict_nhd : ∀ i : Fin m, 0 < uBar i → ∀ᶠ x in 𝓝 xBar, 0 < vMap x i := fun i hui ↦ by
    have h0 : 0 < vMap xBar i := by
      have hgi := (mul_eq_zero.mp (hcompl i)).resolve_left hui.ne'
      simp [vMap, hval.1, hval.2, hgi, hui]
    exact (((ep i).continuous.continuousAt).comp hv_cont).eventually (lt_mem_nhds h0)
  have hinact_nhd : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → ∀ᶠ x in 𝓝 xBar, vMap x i < 0 :=
    fun i hgi ↦ by
      have h0 : vMap xBar i < 0 := by
        have hui := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne
        simp [vMap, hval.1, hval.2, hui, hgi]
      exact (((ep i).continuous.continuousAt).comp hv_cont).eventually (gt_mem_nhds h0)
  have hall_nhd : ∀ᶠ x in 𝓝 xBar, x ∈ Metric.ball xBar δ_A ∧
      WithLp.toLp 2 (ySol x, uSol x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) δ_A ∧
      (∀ i : Fin m, 0 < uBar i → 0 < vMap x i) ∧
      (∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → vMap x i < 0) := by
    refine Eventually.and (Metric.ball_mem_nhds xBar hδ_A) (Eventually.and hsol_nhd
      (Eventually.and ?_ ?_))
    · refine Filter.eventually_all.mpr fun i ↦ ?_
      by_cases h : 0 < uBar i
      · exact (hstrict_nhd i h).mono fun _ ha _ ↦ ha
      · exact Eventually.of_forall fun _ h' ↦ absurd h' h
    · refine Filter.eventually_all.mpr fun i ↦ ?_
      by_cases h : P.lowerIneq xBar yBar i < 0
      · exact (hinact_nhd i h).mono fun _ ha _ ↦ ha
      · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hall_nhd
  refine ⟨min δ₂ δ_B, lt_min hδ₂ hδ_B, max μ_A μ_B, lt_of_lt_of_le hμ_A (le_max_left _ _), ?_⟩
  rw [P.hasUniformInverseBound_def]
  refine ⟨lt_min hδ₂ hδ_B, hρBar, lt_of_lt_of_le hμ_A (le_max_left _ _), fun x hx W hW ↦ ?_,
    fun r ρ hr hρ hrρ xys hxys ↦ ?_⟩
  · obtain ⟨hxA, hsolA, hst, hin⟩ := hδ₂_sub (Metric.ball_subset_ball (min_le_left _ _) hx)
    rcases mem_clarkeJacobian_negOrthantProj_iff.mp hW with ⟨w, rfl, hw_pos, hw_neg, hw_z⟩
    have hw_Icc (i : Fin m) : w i ∈ Set.Icc (0 : ℝ) 1 := by
      rcases lt_trichotomy (vMap x i) 0 with hlt | heq | hgt
      · rw [hw_neg i hlt]; exact ⟨zero_le_one, le_rfl⟩
      · exact hw_z i heq
      · rw [hw_pos i hgt]; exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨e, he, hne⟩ := hasBoundedInverseCLM_iff.mp (hinv_A x (ySol x) (uSol x) w hxA hsolA
      hw_Icc (fun i hi ↦ hw_pos i (hst i hi)) (fun i hi ↦ hw_neg i (hin i hi)))
    exact hasBoundedInverseCLM_iff.mpr ⟨e, he, hne.trans (le_max_left _ _)⟩
  · have h1 := hinv_B r ρ hr hρ (Metric.ball_subset_ball (min_le_right _ _) hrρ) xys
      (by simpa [hval.1, hval.2] using Metric.ball_subset_ball (min_le_right _ _) hxys)
    simp only [hasBoundedInverseCLM_iff] at h1
    rcases h1 with ⟨⟨eC, heC, hnC⟩, ⟨eB, heB, hnB⟩⟩
    exact ⟨hasBoundedInverseCLM_iff.mpr ⟨eC, heC, hnC.trans (le_max_right _ _)⟩,
      hasBoundedInverseCLM_iff.mpr ⟨eB, heB, hnB.trans (le_max_right _ _)⟩⟩

/-! ### Section 2: SSOSC Coercivity, Gram Decomposition, and Active Left Inverses -/

/-- Coercivity of the lower-level Lagrangian Hessian on the orthogonal complement of strictly
active inequality constraint gradients under `HasLowerStrongRegularity`. -/
theorem ssoscCoercive (P : BilevelProblem d l m p q) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ cH > (0 : ℝ), ∀ dy : EuclideanSpace ℝ (Fin l),
      (∀ i : Fin m, 0 < uBar i → inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dy = 0) →
      cH * ‖dy‖ ^ 2 ≤ inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy) dy := by
  let S : Set (Euc l) := Metric.sphere (0 : Euc l) 1 ∩
    {dy | ∀ i : Fin m, 0 < uBar i → inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dy = 0}
  have hS_closed : IsClosed {dy : Euc l | ∀ i : Fin m, 0 < uBar i →
      inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dy = 0} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hS_comp : IsCompact S := (isCompact_sphere (0 : Euc l) 1).inter_right hS_closed
  by_cases hne : S.Nonempty
  · have hcont : ContinuousOn (fun dy : Euc l ↦
        inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy) dy) S :=
      (((P.lowerLagrangianHessianYY xBar yBar uBar).continuous.inner continuous_id)).continuousOn
    obtain ⟨dy₀, hdy₀, hmin⟩ := hS_comp.exists_isMinOn hne hcont
    rcases P.hasLowerStrongRegularity_iff.mp hsr with ⟨hlicq_sr, hssosc_sr⟩
    have hdy₀_aff : dy₀ ∈ (affineSpan ℝ (P.criticalCone xBar yBar) : Set _) :=
      (P.affineSpan_criticalCone_eq hkkt hlicq_sr).symm ▸ hdy₀.2
    have hcH : 0 < inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy₀) dy₀ :=
      hssosc_sr dy₀ hdy₀_aff (fun h0 ↦ by simp [S, h0] at hdy₀)
    refine ⟨_, hcH, fun dy hdy ↦ ?_⟩
    by_cases h0 : dy = 0
    · simp [h0]
    · have hnorm : 0 < ‖dy‖ := norm_pos_iff.mpr h0
      have hunit : (‖dy‖⁻¹ • dy) ∈ S := ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnorm.ne'], fun i hi ↦ by
        rw [real_inner_smul_right, hdy i hi, mul_zero]⟩
      have hm : inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy₀) dy₀ ≤
          inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar (‖dy‖⁻¹ • dy)) (‖dy‖⁻¹ • dy) :=
        hmin hunit
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hm
      calc inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy₀) dy₀ * ‖dy‖ ^ 2
          ≤ (‖dy‖⁻¹ * (‖dy‖⁻¹ * inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy) dy)) *
              ‖dy‖ ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
        _ = inner ℝ (P.lowerLagrangianHessianYY xBar yBar uBar dy) dy := by
            field_simp [hnorm.ne']
  · refine ⟨1, zero_lt_one, fun dy hdy ↦ ?_⟩
    by_cases h0 : dy = 0
    · simp [h0]
    · refine False.elim (hne ⟨‖dy‖⁻¹ • dy, ?_, fun i hi ↦ by
        rw [real_inner_smul_right, hdy i hi, mul_zero]⟩)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne']

/-- Orthogonal Gram decomposition of any `dy` into a component `dyT` orthogonal to all strictly
active constraint gradients (`0 < uBar i`) and a normal component `dyN` bounded linearly by the
absolute active-gradient inner products. -/
theorem strictGramDecomp (P : BilevelProblem d l m p q) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hlicq : (P.lowerLevelNLP xBar).HasLICQ yBar) :
    ∃ CN ≥ (0 : ℝ), ∀ dy : EuclideanSpace ℝ (Fin l),
      ∃ dyT dyN : EuclideanSpace ℝ (Fin l),
        dy = dyT + dyN ∧
        (∀ i : Fin m, 0 < uBar i →
          inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dyT = 0) ∧
        inner ℝ dyT dyN = 0 ∧
        ‖dy‖ ^ 2 = ‖dyT‖ ^ 2 + ‖dyN‖ ^ 2 ∧
        ‖dyN‖ ≤ CN * ∑ i : Fin m,
          if 0 < uBar i then
            |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dy| else 0 := by
  classical
  let A := {i : Fin m // 0 < uBar i}
  let v : A → Euc l := fun i ↦ ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar
  let S_op : EuclideanSpace ℝ A →L[ℝ] Euc l :=
    ∑ i : A, ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (v i)
  have hS_apply (c : EuclideanSpace ℝ A) : S_op c = ∑ i : A, c i • v i := by
    simp [S_op, sum_apply, ContinuousLinearMap.smulRight_apply]
  rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨_, _, hcompl, _⟩
  have hS_inj : Function.Injective S_op := fun c₁ c₂ hc ↦ by
    have hker : S_op (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
    rw [hS_apply] at hker
    let lam : Fin m → ℝ := fun j ↦ if h : 0 < uBar j then (c₁ - c₂) ⟨j, h⟩ else 0
    have hsum : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar = 0 := by
      let Fpos : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < uBar j
      have heq1 : ∑ i : A, (c₁ - c₂) i • v i =
          ∑ j ∈ Fpos, lam j • ∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar :=
        Finset.sum_bij (fun (i : A) _ ↦ i.1)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ by simp [lam, i.2, v])
      have heq2 : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar =
          ∑ j ∈ Fpos, lam j • ∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar := by
        rw [← Finset.sum_subset (Finset.subset_univ Fpos) fun j _ hj ↦ by
          simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [lam, hj]]
      rw [heq2, ← heq1, hker]
    have h0 := (P.lowerLevelNLP_hasLICQ_iff xBar yBar).mp hlicq lam (fun j hj ↦ by
      by_cases hpos : 0 < uBar j
      · exact absurd ((mul_eq_zero.mp (hcompl j)).resolve_left hpos.ne') hj
      · simp [lam, hpos]) hsum
    ext i; have hi := h0 i.1; simp only [lam, i.2, ↓reduceDIte] at hi
    exact sub_eq_zero.mp hi
  let G : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A := S_op.adjoint.comp S_op
  have hG_inj : Function.Injective G.toLinearMap := fun c₁ c₂ hc ↦ by
    change G c₁ = G c₂ at hc
    have hker : G (c₁ - c₂) = 0 := by rw [G.map_sub, hc, sub_self]
    have h0 : inner ℝ (c₁ - c₂) (G (c₁ - c₂)) = 0 := by rw [hker, inner_zero_right]
    change inner ℝ (c₁ - c₂) (S_op.adjoint (S_op (c₁ - c₂))) = 0 at h0
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h0
    exact hS_inj (by rw [← sub_eq_zero, ← map_sub]; exact h0)
  let eG : EuclideanSpace ℝ A ≃L[ℝ] EuclideanSpace ℝ A :=
    (LinearEquiv.ofBijective G.toLinearMap
      ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩).toContinuousLinearEquiv
  refine ⟨‖S_op‖ * ‖eG.symm.toContinuousLinearMap‖, by positivity, fun dy ↦ ?_⟩
  let c := eG.symm (S_op.adjoint dy)
  let dyN := S_op c
  let dyT := dy - dyN
  have hSadj_T : S_op.adjoint dyT = 0 := by
    change S_op.adjoint (dy - S_op (eG.symm (S_op.adjoint dy))) = 0
    rw [map_sub, show S_op.adjoint (S_op (eG.symm (S_op.adjoint dy))) =
      eG (eG.symm (S_op.adjoint dy)) from rfl, eG.apply_symm_apply, sub_self]
  have hSadj_coord (w : Euc l) (i : A) : (S_op.adjoint w) i = inner ℝ (v i) w := by
    have h2 : (S_op.adjoint w) i = inner ℝ (S_op.adjoint w) (EuclideanSpace.single i (1 : ℝ)) := by
      simp [EuclideanSpace.inner_single_right]
    rw [h2, ContinuousLinearMap.adjoint_inner_left, hS_apply,
      show ∑ j : A, (EuclideanSpace.single i (1 : ℝ)) j • v j = v i by
        simp [PiLp.single_apply], real_inner_comm]
  refine ⟨dyT, dyN, by simp [dyT], fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · change inner ℝ (v ⟨i, hi⟩) dyT = 0
    rw [← hSadj_coord dyT ⟨i, hi⟩, hSadj_T]; rfl
  · change inner ℝ dyT (S_op c) = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hSadj_T, inner_zero_left]
  · rw [show dy = dyT + dyN by simp [dyT]]
    have hadd : ‖dyT + dyN‖ ^ 2 = ‖dyT‖ ^ 2 + 2 * inner ℝ dyT dyN + ‖dyN‖ ^ 2 :=
      norm_add_sq_real dyT dyN
    have horth : inner ℝ dyT dyN = 0 := by
      change inner ℝ dyT (S_op c) = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, hSadj_T, inner_zero_left]
    rw [horth, mul_zero, add_zero] at hadd; exact hadd
  · have hc_norm : ‖S_op.adjoint dy‖ ≤ ∑ i : Fin m,
        if 0 < uBar i then |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) dy| else 0 := by
      have h1 : ‖S_op.adjoint dy‖ ≤ ∑ i : A, |(S_op.adjoint dy) i| := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)).trans_eq (by
          simp [Real.norm_eq_abs])
      refine h1.trans_eq ?_
      let Fpos : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < uBar j
      have heq1 : ∑ i : A, |(S_op.adjoint dy) i| =
          ∑ j ∈ Fpos, (if 0 < uBar j then |inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar) dy|
            else 0) :=
        Finset.sum_bij (fun (i : A) _ ↦ i.1)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ by simp [i.2, hSadj_coord dy i, v])
      rw [heq1, ← Finset.sum_subset (Finset.subset_univ Fpos) fun j _ hj ↦ by
        simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]]
    calc ‖dyN‖ = ‖S_op (eG.symm (S_op.adjoint dy))‖ := rfl
      _ ≤ ‖S_op‖ * ‖eG.symm (S_op.adjoint dy)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖S_op‖ * (‖eG.symm.toContinuousLinearMap‖ * ‖S_op.adjoint dy‖) :=
          mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm eG.symm.toContinuousLinearMap _) (norm_nonneg _)
      _ = (‖S_op‖ * ‖eG.symm.toContinuousLinearMap‖) * ‖S_op.adjoint dy‖ := (mul_assoc _ _ _).symm
      _ ≤ (‖S_op‖ * ‖eG.symm.toContinuousLinearMap‖) * _ :=
          mul_le_mul_of_nonneg_left hc_norm (by positivity)

/-- Left inverse for the linear combination of active inequality gradients under LICQ. -/
theorem activeLeftInvSM (P : BilevelProblem d l m p q) {x : EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin l)} (hlicq : (P.lowerLevelNLP x).HasLICQ y) :
    let F : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq x y i = 0
    ∃ L : EuclideanSpace ℝ (Fin l) →L[ℝ] (F → ℝ),
      ∀ c : F → ℝ, L (∑ i : F, c i • ∇ (fun y' ↦ P.lowerIneq x y' i.1) y) = c := by
  classical
  intro F
  let A₀ : (F → ℝ) →ₗ[ℝ] Euc l :=
    { toFun := fun c ↦ ∑ i : F, c i • ∇ (fun y' ↦ P.lowerIneq x y' i.1) y
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker A₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    let lam : Fin m → ℝ := fun j ↦ if hj : j ∈ F then c ⟨j, hj⟩ else 0
    have hsum : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y = 0 := by
      have heq : A₀ c = ∑ j ∈ F, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y :=
        Finset.sum_bij (fun (i : F) _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ by simp [lam, i.2])
      rw [← Finset.sum_subset (Finset.subset_univ F) fun j _ hj ↦ by simp [lam, hj], ← heq]
      exact LinearMap.mem_ker.mp hc
    ext i; simpa [lam, i.2] using (P.lowerLevelNLP_hasLICQ_iff x y).mp hlicq lam
      (fun j hj ↦ by simp [lam, F, hj]) hsum i.1
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective A₀ hker
  exact ⟨L₀.toContinuousLinearMap, fun c ↦ LinearMap.congr_fun hL₀ c⟩

/-! ### Section 3: $C^1$ Smoothness, Mean-Value, and Uniform Derivative Bounds -/

/-- First-order remainder estimate separating `x`-variation and `y`-linearization for $C^1$ maps. -/
theorem mvt_xy_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) → E} (hΦ : ContDiff ℝ 1 Φ)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)} {Mx η : ℝ}
    (hx_b : ∀ x ∈ Metric.closedBall xBar 1, ∀ y ∈ Metric.closedBall yBar 1,
      ‖fderiv ℝ (fun x' ↦ Φ (WithLp.toLp 2 (x', y))) x‖ ≤ Mx)
    {δ₀ : ℝ} (hδ₁ : δ₀ ≤ 1)
    (hy_b : ∀ x ∈ Metric.ball xBar δ₀, ∀ y ∈ Metric.ball yBar δ₀,
      ‖fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (x, y'))) y -
        fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xBar, y'))) yBar‖ ≤ η)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {y₁ y₂ : EuclideanSpace ℝ (Fin l)}
    (hx₁ : x₁ ∈ Metric.ball xBar δ₀) (hx₂ : x₂ ∈ Metric.ball xBar δ₀)
    (hy₁ : y₁ ∈ Metric.ball yBar δ₀) (hy₂ : y₂ ∈ Metric.ball yBar δ₀) :
    ‖Φ (WithLp.toLp 2 (x₁, y₁)) - Φ (WithLp.toLp 2 (x₂, y₂)) -
        fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xBar, y'))) yBar (y₁ - y₂)‖ ≤
      Mx * ‖x₁ - x₂‖ + η * ‖y₁ - y₂‖ := by
  let L0 := fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xBar, y'))) yBar
  have hfd_x (x' : Euc d) (y' : Euc l) :
      DifferentiableAt ℝ (fun a ↦ Φ (WithLp.toLp 2 (a, y'))) x' :=
    ((hΦ.differentiable one_ne_zero _).comp x'
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp x'
        ((hasFDerivAt_id x').prodMk
          (hasFDerivAt_const y' x'))).differentiableAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hfd_y (x' : Euc d) (y' : Euc l) :
      DifferentiableAt ℝ (fun b ↦ Φ (WithLp.toLp 2 (x', b))) y' :=
    ((hΦ.differentiable one_ne_zero _).comp y'
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp y'
        ((hasFDerivAt_const x' y').prodMk
          (hasFDerivAt_id y'))).differentiableAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hx1_c : x₁ ∈ Metric.closedBall xBar 1 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ₁ hx₁)
  have hx2_c : x₂ ∈ Metric.closedBall xBar 1 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ₁ hx₂)
  have hy1_c : y₁ ∈ Metric.closedBall yBar 1 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ₁ hy₁)
  have h1 : ‖Φ (WithLp.toLp 2 (x₁, y₁)) - Φ (WithLp.toLp 2 (x₂, y₁))‖ ≤ Mx * ‖x₁ - x₂‖ :=
    (convex_closedBall xBar 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x' _ ↦ hfd_x x' y₁) (fun x' hx' ↦ hx_b x' hx' y₁ hy1_c) hx2_c hx1_c
  have h2 : ‖(Φ (WithLp.toLp 2 (x₂, y₁)) - L0 y₁) - (Φ (WithLp.toLp 2 (x₂, y₂)) - L0 y₂)‖ ≤
      η * ‖y₁ - y₂‖ :=
    (convex_ball yBar δ₀).norm_image_sub_le_of_norm_fderiv_le
      (fun y' _ ↦ (hfd_y x₂ y').sub L0.differentiableAt) (fun y' hy' ↦ by
        rw [fderiv_sub (hfd_y x₂ y') L0.differentiableAt, L0.fderiv]
        exact hy_b x₂ hx₂ y' hy') hy₂ hy₁
  have heq : Φ (WithLp.toLp 2 (x₁, y₁)) - Φ (WithLp.toLp 2 (x₂, y₂)) - L0 (y₁ - y₂) =
      (Φ (WithLp.toLp 2 (x₁, y₁)) - Φ (WithLp.toLp 2 (x₂, y₁))) +
        ((Φ (WithLp.toLp 2 (x₂, y₁)) - L0 y₁) - (Φ (WithLp.toLp 2 (x₂, y₂)) - L0 y₂)) := by
    rw [map_sub L0 y₁ y₂]; abel
  rw [heq]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Coordinatewise mean-value Lipschitz bound on unit closed balls for $C^1$ maps of `(x, y)`. -/
theorem mvt_xy_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) → E} (hΦ : ContDiff ℝ 1 Φ)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)} {Mx My : ℝ}
    (hx_b : ∀ x ∈ Metric.closedBall xBar 1, ∀ y ∈ Metric.closedBall yBar 1,
      ‖fderiv ℝ (fun x' ↦ Φ (WithLp.toLp 2 (x', y))) x‖ ≤ Mx)
    (hy_b : ∀ x ∈ Metric.closedBall xBar 1, ∀ y ∈ Metric.closedBall yBar 1,
      ‖fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (x, y'))) y‖ ≤ My)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {y₁ y₂ : EuclideanSpace ℝ (Fin l)}
    (hx₁ : x₁ ∈ Metric.closedBall xBar 1) (hx₂ : x₂ ∈ Metric.closedBall xBar 1)
    (hy₁ : y₁ ∈ Metric.closedBall yBar 1) (hy₂ : y₂ ∈ Metric.closedBall yBar 1) :
    ‖Φ (WithLp.toLp 2 (x₁, y₁)) - Φ (WithLp.toLp 2 (x₂, y₂))‖ ≤
      Mx * ‖x₁ - x₂‖ + My * ‖y₁ - y₂‖ := by
  have hfd_x (x' : Euc d) (y' : Euc l) :
      DifferentiableAt ℝ (fun a ↦ Φ (WithLp.toLp 2 (a, y'))) x' :=
    ((hΦ.differentiable one_ne_zero _).comp x'
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp x'
        ((hasFDerivAt_id x').prodMk
          (hasFDerivAt_const y' x'))).differentiableAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hfd_y (x' : Euc d) (y' : Euc l) :
      DifferentiableAt ℝ (fun b ↦ Φ (WithLp.toLp 2 (x', b))) y' :=
    ((hΦ.differentiable one_ne_zero _).comp y'
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp y'
        ((hasFDerivAt_const x' y').prodMk
          (hasFDerivAt_id y'))).differentiableAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h1 := (convex_closedBall xBar 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x' _ ↦ hfd_x x' y₁) (fun x' hx' ↦ hx_b x' hx' y₁ hy₁) hx₂ hx₁
  have h2 := (convex_closedBall yBar 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y' _ ↦ hfd_y x₂ y') (fun y' hy' ↦ hy_b x₂ hx₂ y' hy') hy₂ hy₁
  rw [← sub_add_sub_cancel (Φ (WithLp.toLp 2 (x₁, y₁))) (Φ (WithLp.toLp 2 (x₂, y₁)))]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma hasFDerivAt_sliceY (x : Euc d) (y : Euc l) :
    HasFDerivAt (fun y' ↦ WithLp.toLp 2 (x, y'))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))) y := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let inr := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have he : (fun y' ↦ (WithLp.toLp 2 (x, y') : WithLp 2 (Euc d × Euc l))) =
      fun y' ↦ e (x, 0) + inr y' := by
    ext y' : 1; apply WithLp.ofLp_injective 2; simp [e, inr]
  rw [he]; exact inr.hasFDerivAt.const_add _

/-- $C^1$ regularity of the lower-level objective gradient `(x, y) ↦ ∇_y f(x, y)`. -/
theorem contDiff_grad_lowerObj_sm (P : BilevelProblem d l m p q)
    (hs : P.HasStandingSmoothness) :
    ContDiff ℝ 1 (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let inr := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have hf2 := (P.hasStandingSmoothness_def.mp hs).2.2.2.1
  let f' : WithLp 2 (Euc d × Euc l) → ℝ := fun z ↦ P.lowerObj z.ofLp.1 z.ofLp.2
  have heq : (fun xy : WithLp 2 (Euc d × Euc l) ↦ ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) =
      fun xy ↦ (InnerProductSpace.toDual ℝ (Euc l)).symm ((fderiv ℝ f' xy).comp inr) := by
    ext xy : 1
    have hc : HasFDerivAt (P.lowerObj xy.ofLp.1) ((fderiv ℝ f' xy).comp inr) xy.ofLp.2 :=
      (((hf2.of_le (by norm_num)).differentiable one_ne_zero xy).hasFDerivAt.comp
        xy.ofLp.2 (hasFDerivAt_sliceY xy.ofLp.1 xy.ofLp.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hc' : HasFDerivAt (P.lowerObj xy.ofLp.1)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))
          ((InnerProductSpace.toDual ℝ (Euc l)).symm ((fderiv ℝ f' xy).comp inr))) xy.ofLp.2 := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hc
    exact (hasGradientAt_iff_hasFDerivAt.mpr hc').gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (((ContinuousLinearMap.compL ℝ (Euc l) (WithLp 2 (Euc d × Euc l)) ℝ).flip inr).contDiff.comp
      (hf2.fderiv_right (m := 1) (by norm_num)))

/-- $C^1$ regularity of the lower-level inequality gradient `(x, y) ↦ ∇_y g_i(x, y)`. -/
theorem contDiff_grad_lowerIneq_sm (P : BilevelProblem d l m p q)
    (hs : P.HasStandingSmoothness) (i : Fin m) :
    ContDiff ℝ 1 (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let inr := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have hgi2 : ContDiff ℝ 2 (fun z : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq z.ofLp.1 z.ofLp.2 i) :=
    (ep i).contDiff.comp (P.hasStandingSmoothness_def.mp hs).2.2.2.2
  let gi' : WithLp 2 (Euc d × Euc l) → ℝ := fun z ↦ P.lowerIneq z.ofLp.1 z.ofLp.2 i
  have heq : (fun xy : WithLp 2 (Euc d × Euc l) ↦
        ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) =
      fun xy ↦ (InnerProductSpace.toDual ℝ (Euc l)).symm ((fderiv ℝ gi' xy).comp inr) := by
    ext xy : 1
    have hc : HasFDerivAt (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i)
        ((fderiv ℝ gi' xy).comp inr) xy.ofLp.2 :=
      (((hgi2.of_le (by norm_num)).differentiable one_ne_zero xy).hasFDerivAt.comp
        xy.ofLp.2 (hasFDerivAt_sliceY xy.ofLp.1 xy.ofLp.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hc' : HasFDerivAt (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))
          ((InnerProductSpace.toDual ℝ (Euc l)).symm ((fderiv ℝ gi' xy).comp inr))) xy.ofLp.2 := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hc
    exact (hasGradientAt_iff_hasFDerivAt.mpr hc').gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (((ContinuousLinearMap.compL ℝ (Euc l) (WithLp 2 (Euc d × Euc l)) ℝ).flip inr).contDiff.comp
      (hgi2.fderiv_right (m := 1) (by norm_num)))

/-- Uniform partial derivative bounds on unit closed balls around `(xBar, yBar)`. -/
theorem compact_xy_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) → E} (hΦ : ContDiff ℝ 1 Φ)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) :
    ∃ Mx My : ℝ, 0 ≤ Mx ∧ 0 ≤ My ∧
      ∀ x ∈ Metric.closedBall xBar 1, ∀ y ∈ Metric.closedBall yBar 1,
        ‖fderiv ℝ (fun x' ↦ Φ (WithLp.toLp 2 (x', y))) x‖ ≤ Mx ∧
        ‖fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (x, y'))) y‖ ≤ My := by
  let K : Set (WithLp 2 (Euc d × Euc l)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm ''
      (Metric.closedBall xBar 1 ×ˢ Metric.closedBall yBar 1)
  have hK : IsCompact K := ((isCompact_closedBall xBar 1).prod (isCompact_closedBall yBar 1)).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
  let dx_f : WithLp 2 (Euc d × Euc l) → (Euc d →L[ℝ] E) :=
    fun xy ↦ fderiv ℝ (fun x' ↦ Φ (WithLp.toLp 2 (x', xy.ofLp.2))) xy.ofLp.1
  let dy_f : WithLp 2 (Euc d × Euc l) → (Euc l →L[ℝ] E) :=
    fun xy ↦ fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xy.ofLp.1, y'))) xy.ofLp.2
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let inl := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc d) (Euc l))
  let inr := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have hdx_eq : dx_f = fun xy ↦ (fderiv ℝ Φ xy).comp inl := by
    ext xy v; dsimp [dx_f]
    have hline : HasFDerivAt (fun x' ↦ WithLp.toLp 2 (x', xy.ofLp.2)) inl xy.ofLp.1 := by
      have he : (fun x' ↦ (WithLp.toLp 2 (x', xy.ofLp.2) : WithLp 2 (Euc d × Euc l))) =
          fun x' ↦ e (0, xy.ofLp.2) + inl x' := by
        ext x' : 1; apply WithLp.ofLp_injective 2; simp [e, inl]
      rw [he]; exact inl.hasFDerivAt.const_add _
    have hfd : HasFDerivAt (fun x' ↦ Φ (WithLp.toLp 2 (x', xy.ofLp.2)))
        ((fderiv ℝ Φ xy).comp inl) xy.ofLp.1 :=
      ((hΦ.differentiable one_ne_zero xy).hasFDerivAt.comp xy.ofLp.1
        hline).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact DFunLike.congr_fun hfd.fderiv v
  have hdy_eq : dy_f = fun xy ↦ (fderiv ℝ Φ xy).comp inr := by
    ext xy v; dsimp [dy_f]
    have hfd : HasFDerivAt (fun y' ↦ Φ (WithLp.toLp 2 (xy.ofLp.1, y')))
        ((fderiv ℝ Φ xy).comp inr) xy.ofLp.2 :=
      ((hΦ.differentiable one_ne_zero xy).hasFDerivAt.comp xy.ofLp.2
        (hasFDerivAt_sliceY xy.ofLp.1 xy.ofLp.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact DFunLike.congr_fun hfd.fderiv v
  have hdx_cont : Continuous dx_f := by
    rw [hdx_eq]
    exact (((ContinuousLinearMap.compL ℝ (Euc d) _ E).flip inl).continuous).comp
      (hΦ.continuous_fderiv one_ne_zero)
  have hdy_cont : Continuous dy_f := by
    rw [hdy_eq]
    exact (((ContinuousLinearMap.compL ℝ (Euc l) _ E).flip inr).continuous).comp
      (hΦ.continuous_fderiv one_ne_zero)
  have hne : K.Nonempty := ⟨WithLp.toLp 2 (xBar, yBar),
    ⟨(xBar, yBar), ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩,
      rfl⟩⟩
  obtain ⟨p₁, _, hp₁⟩ := hK.exists_isMaxOn hne hdx_cont.norm.continuousOn
  obtain ⟨p₂, _, hp₂⟩ := hK.exists_isMaxOn hne hdy_cont.norm.continuousOn
  refine ⟨‖dx_f p₁‖, ‖dy_f p₂‖, norm_nonneg _, norm_nonneg _, fun x hx y hy ↦ ?_⟩
  have hmem : WithLp.toLp 2 (x, y) ∈ K := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact ⟨hp₁ hmem, hp₂ hmem⟩

end BilevelProblem

end Papers.arxiv_2408_09661
