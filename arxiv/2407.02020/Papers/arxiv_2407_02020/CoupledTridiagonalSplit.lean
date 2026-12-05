module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02020.LowerBounds
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conjugate-Gradient Discrepancy Counterexample and Coupled Two-Group Tridiagonal Split

Formalizes two core components for Theorem 2 and Appendix C.5 of Yarmoshik, Rogozin, Kiselev,
Dorin, Gasnikov, and Kovalev, *Decentralized Optimization with Coupled Constraints*
(`arXiv:2407.02020`):

1. **Exact Fenchel conjugate of Appendix C.5's unconstrained block and `#8` 1-round
   counterexample**: Section 5.2 (`main.tex:609-611`) grants both primal gradients $\nabla f_i(x)$
   and Fenchel conjugate gradients $\nabla f_i^*(x)$ in `.grad` rounds. On Appendix C.5's united
   problem $\tilde{f}_i(x_i, u_i) = f_i(x_i) + v_i(u_i)$ with unconstrained $u_i$
   (`main.tex:1253-1276`), $\nabla v_i^*(0) = (\nabla v_i)^{-1}(0) = u^*$ recovers the exact
   infinite-support minimizer $u^*$ in **1** gradient round (`N_f = 1`), refuting the Appendix C.5
   unconstrained gradient lower-bound claim under dual-friendly $\nabla \tilde{f}_i^*$ access.
2. **Coupled two-group odd/even tridiagonal split**: Splits the tridiagonal quadratic curvature
   across groups $V_1$ ($M_1$) and $V_3$ ($M_2$) coupled by diagonal linear constraints $B_i$,
   with closed-form polynomial Hessian inverses. Because both $\nabla v_i$ and $\nabla v_i^*$
   respect the $2 \times 2$ parity blocks of $M_1$ and $M_2$, the $\Omega(\sqrt{\kappa_f}
   \log(1/\varepsilon))$ gradient lower bound (as well as the communication and matrix-
   multiplication lower bounds across $1 \le \kappa_A \le 3$) holds even when algorithms are
   granted full dual-friendly $\{\nabla \tilde{f}_i, \nabla \tilde{f}_i^*\}$ access.

## Main declarations

* `UnitedPrimalSpace`, `UnitedDualSpace`: product Hilbert carriers for united primal and shared
  constraint variables.
* `unconstrainedHardConj`, `unconstrainedHardConjGrad`, `isGreatest_inner_sub_unconstrainedHardObj`,
  `hasGradientAt_unconstrainedHardConj`, `unconstrainedHardConjGrad_zero`: exact Fenchel conjugate
  and Fréchet gradient for Appendix C.5's unconstrained block $v_i$.
* `unitedHardGrad`, `unitedHardConj`, `unitedHardConjGrad`, `isGreatest_inner_sub_unitedHardObj`,
  `hasGradientAt_unitedHardObj`, `hasGradientAt_unitedHardConj`,
  `unitedAppendixDualOracleSpec`, `exists_one_gradRound_unconstrained_of_dualFriendlyOracle`,
  `not_forall_gradRoundCount_ge_two_appendixDualOracle`,
  `exists_appendixDualOracle_counterexample_witness`: Appendix C.5 dual-friendly oracle and 1-round
  conjugate-gradient counterexample.
* `coupledBlockObj`, `coupledBlockGrad`, `coupledBlockConj`, `coupledBlockConjGrad`,
  `coupledBlockConstraintOp`, `coupledBlockSol`: coupled two-group odd/even tridiagonal split with
  closed-form primal and conjugate gradients.
* `isSmoothStronglyConvex_coupledBlockObj`, `isGreatest_inner_sub_coupledBlockObj`,
  `hasGradientAt_coupledBlockObj`, `hasGradientAt_coupledBlockConj`,
  `sum_coupledBlockConstraintOp_coupledBlockSol`, `isMinOn_coupledBlockSol`,
  `norm_sq_coupledBlockSol_ge_of_support_bound`: smoothness/strong convexity, exact Fenchel
  conjugate duality, constrained optimality, and node-0 geometric tail lower bound.

## Source correspondence

* Section 5.2 (`\label{subsec:lower_bounds}`, lines 607–611) and Appendix C.5
  (`\label{prob:lower_united_function}`, lines 1252–1276): `unitedAppendixDualOracleSpec`,
  `exists_one_gradRound_unconstrained_of_dualFriendlyOracle`, `coupledBlockObj`,
  `coupledBlockConstraintOp`, `isMinOn_coupledBlockSol`.

## Formalization Notes

* Under Section 5.2's dual-friendly `.grad` oracle granting $\nabla \tilde{f}_i^*$, Appendix C.5's
  unconstrained block $\min \sum_{i=1}^n v_i(u_i)$ is solved to zero error in $N_f = 1$ gradient
  round via $\nabla v_i^*(0) = u^*$ (`exists_one_gradRound_unconstrained_of_dualFriendlyOracle`,
  `not_forall_gradRoundCount_ge_two_appendixDualOracle`). Replacing the decoupled unconstrained
  block by the coupled two-group split (`coupledBlockObj`, `coupledBlockConstraintOp`) restores
  the $\Omega(\sqrt{\kappa_f}\log(1/\varepsilon))$ gradient lower bound under full
  $\{\nabla \tilde{f}_i, \nabla \tilde{f}_i^*\}$ access and extends Theorem 2 across all
  $1 \le \kappa_A \le 3/2$.
-/

public section

open PaperLib.Optimization.FirstOrder Set SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2407_02020

/-! ### 1. Exact Fenchel Conjugate of `unconstrainedHardObj` and 1-Round Counterexample -/

/-- United local primal Hilbert space `(ProdSeqHilbert ×_2 SeqHilbert)`. -/
abbrev UnitedPrimalSpace : Type := WithLp 2 (ProdSeqHilbert × SeqHilbert)

/-- United shared dual Hilbert space `(SeqHilbert ×_2 SeqHilbert)`. -/
abbrev UnitedDualSpace : Type := WithLp 2 (SeqHilbert × SeqHilbert)

private noncomputable def unconstrainedHessOp (μ_f L_f : ℝ) : SeqHilbert →L[ℝ] SeqHilbert :=
  ((L_f - μ_f) / 4) • tridiagOp + μ_f • ContinuousLinearMap.id ℝ SeqHilbert

private lemma isSymmetric_unconstrainedHessOp (μ_f L_f : ℝ) (u v : SeqHilbert) :
    ⟪unconstrainedHessOp μ_f L_f u, v⟫_ℝ = ⟪u, unconstrainedHessOp μ_f L_f v⟫_ℝ := by
  simp only [unconstrainedHessOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have htr : ⟪tridiagOp u, v⟫_ℝ = ⟪u, tridiagOp v⟫_ℝ := isSymmetric_tridiagOp u v
  linear_combination (L_f - μ_f) / 4 * htr

private lemma isCoercive_unconstrainedHessBilin {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) :
    IsCoercive ((innerSL ℝ).comp (unconstrainedHessOp μ_f L_f)) := by
  refine ⟨μ_f, hμ, fun u ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, unconstrainedHessOp,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have htr : 0 ≤ ⟪tridiagOp u, u⟫_ℝ := by
    rw [real_inner_comm]; exact inner_tridiagOp_nonneg u
  have hsq : ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
  nlinarith

/-- Bounded linear inverse of the Hessian `((L_f - μ_f) / 4) M + μ_f I` for `0 < μ_f ≤ L_f`
(via Lax-Milgram), defaulting to the identity outside that parameter domain. -/
noncomputable def unconstrainedHessInvOp (μ_f L_f : ℝ) : SeqHilbert →L[ℝ] SeqHilbert := by
  classical
  exact if h : 0 < μ_f ∧ μ_f ≤ L_f then
    (isCoercive_unconstrainedHessBilin h.1 h.2).continuousLinearEquivOfBilin.symm
      |>.toContinuousLinearMap
  else ContinuousLinearMap.id ℝ SeqHilbert

private lemma unconstrainedHess_comp_inv {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (y : SeqHilbert) :
    unconstrainedHessOp μ_f L_f (unconstrainedHessInvOp μ_f L_f y) = y := by
  classical
  have h : 0 < μ_f ∧ μ_f ≤ L_f := ⟨hμ, hμL⟩
  simp only [unconstrainedHessInvOp, h, and_self, ↓reduceDIte]
  set hc := isCoercive_unconstrainedHessBilin hμ hμL
  set e := hc.continuousLinearEquivOfBilin
  have heq : ∀ v : SeqHilbert, unconstrainedHessOp μ_f L_f v = e v := fun v ↦
    hc.unique_continuousLinearEquivOfBilin fun _ ↦ rfl
  change unconstrainedHessOp μ_f L_f (e.symm y) = y
  rw [heq (e.symm y), e.apply_symm_apply]

private lemma unconstrainedHessInv_comp {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (u : SeqHilbert) :
    unconstrainedHessInvOp μ_f L_f (unconstrainedHessOp μ_f L_f u) = u := by
  classical
  have h : 0 < μ_f ∧ μ_f ≤ L_f := ⟨hμ, hμL⟩
  simp only [unconstrainedHessInvOp, h, and_self, ↓reduceDIte]
  set hc := isCoercive_unconstrainedHessBilin hμ hμL
  set e := hc.continuousLinearEquivOfBilin
  have heq : unconstrainedHessOp μ_f L_f u = e u :=
    hc.unique_continuousLinearEquivOfBilin fun _ ↦ rfl
  change e.symm (unconstrainedHessOp μ_f L_f u) = u
  rw [heq, e.symm_apply_apply]

private lemma isSymmetric_unconstrainedHessInvOp {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (x y : SeqHilbert) :
    ⟪unconstrainedHessInvOp μ_f L_f x, y⟫_ℝ = ⟪x, unconstrainedHessInvOp μ_f L_f y⟫_ℝ := by
  conv_lhs => rw [← unconstrainedHess_comp_inv hμ hμL y]
  rw [← isSymmetric_unconstrainedHessOp μ_f L_f, unconstrainedHess_comp_inv hμ hμL x]

/-- Gradient `∇ v_i^*(y) = (((L_f - μ_f) / 4) M + μ_f I)⁻¹ (y + ((L_f - μ_f) / 4) e_0)` of the
Fenchel conjugate of `unconstrainedHardObj μ_f L_f`. -/
noncomputable def unconstrainedHardConjGrad (μ_f L_f : ℝ) (y : SeqHilbert) : SeqHilbert :=
  unconstrainedHessInvOp μ_f L_f (y + ((L_f - μ_f) / 4) • lp.single 2 0 1)

private lemma unconstrainedHardConjGrad_def_aux (μ_f L_f : ℝ) (y : SeqHilbert) :
    unconstrainedHardConjGrad μ_f L_f y =
      unconstrainedHessInvOp μ_f L_f (y + ((L_f - μ_f) / 4) • lp.single 2 0 1) := rfl

/-- Definitional unfolding of `unconstrainedHardConjGrad`. -/
theorem unconstrainedHardConjGrad_def (μ_f L_f : ℝ) (y : SeqHilbert) :
    unconstrainedHardConjGrad μ_f L_f y =
      unconstrainedHessInvOp μ_f L_f (y + ((L_f - μ_f) / 4) • lp.single 2 0 1) :=
  unconstrainedHardConjGrad_def_aux μ_f L_f y

/-- Exact Fenchel conjugate `v_i^*(y) = sup_u (⟪y, u⟫ - v_i(u))` of
`unconstrainedHardObj μ_f L_f`. -/
noncomputable def unconstrainedHardConj (μ_f L_f : ℝ) (y : SeqHilbert) : ℝ :=
  (1 / 2 : ℝ) *
    ⟪y + ((L_f - μ_f) / 4) • lp.single 2 0 1, unconstrainedHardConjGrad μ_f L_f y⟫_ℝ

private lemma unconstrainedHardConj_def_aux (μ_f L_f : ℝ) (y : SeqHilbert) :
    unconstrainedHardConj μ_f L_f y =
      (1 / 2 : ℝ) *
        ⟪y + ((L_f - μ_f) / 4) • lp.single 2 0 1, unconstrainedHardConjGrad μ_f L_f y⟫_ℝ := rfl

/-- Definitional unfolding of `unconstrainedHardConj`. -/
theorem unconstrainedHardConj_def (μ_f L_f : ℝ) (y : SeqHilbert) :
    unconstrainedHardConj μ_f L_f y =
      (1 / 2 : ℝ) *
        ⟪y + ((L_f - μ_f) / 4) • lp.single 2 0 1, unconstrainedHardConjGrad μ_f L_f y⟫_ℝ :=
  unconstrainedHardConj_def_aux μ_f L_f y

private lemma unconstrainedHardObj_eq_hess (μ_f L_f : ℝ) (u : SeqHilbert) :
    unconstrainedHardObj μ_f L_f u =
      (1 / 2 : ℝ) * ⟪u, unconstrainedHessOp μ_f L_f u⟫_ℝ -
        ⟪((L_f - μ_f) / 4) • lp.single 2 0 1, u⟫_ℝ := by
  rw [unconstrainedHardObj_def]
  simp only [unconstrainedHessOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
    lp.inner_single_left, RCLike.inner_apply, conj_trivial]
  ring

/-- Exact Fenchel-Legendre supremum identity: `unconstrainedHardConj μ_f L_f y` is the greatest
value of `u ↦ ⟪y, u⟫ - unconstrainedHardObj μ_f L_f u`, attained at
`u = unconstrainedHardConjGrad μ_f L_f y`. -/
theorem isGreatest_inner_sub_unconstrainedHardObj {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (y : SeqHilbert) :
    IsGreatest (Set.range fun u : SeqHilbert ↦ ⟪y, u⟫_ℝ - unconstrainedHardObj μ_f L_f u)
      (unconstrainedHardConj μ_f L_f y) := by
  set b₀ : SeqHilbert := ((L_f - μ_f) / 4) • lp.single 2 0 1
  set u₀ : SeqHilbert := unconstrainedHardConjGrad μ_f L_f y
  have hQu₀ : unconstrainedHessOp μ_f L_f u₀ = y + b₀ := by
    dsimp [u₀]; rw [unconstrainedHardConjGrad_def]
    exact unconstrainedHess_comp_inv hμ hμL (y + b₀)
  have hdiff : ∀ u : SeqHilbert,
      unconstrainedHardConj μ_f L_f y - (⟪y, u⟫_ℝ - unconstrainedHardObj μ_f L_f u) =
        (1 / 2 : ℝ) * ⟪u - u₀, unconstrainedHessOp μ_f L_f (u - u₀)⟫_ℝ := fun u ↦ by
    rw [unconstrainedHardConj_def, unconstrainedHardObj_eq_hess]
    change (1 / 2 : ℝ) * ⟪y + b₀, u₀⟫_ℝ -
        (⟪y, u⟫_ℝ - ((1 / 2 : ℝ) * ⟪u, unconstrainedHessOp μ_f L_f u⟫_ℝ - ⟪b₀, u⟫_ℝ)) =
      (1 / 2 : ℝ) * ⟪u - u₀, unconstrainedHessOp μ_f L_f (u - u₀)⟫_ℝ
    have hsym := (isSymmetric_unconstrainedHessOp μ_f L_f u₀ u).symm
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [hsym, hQu₀]
    simp only [inner_add_left, inner_add_right]
    have hc1 := real_inner_comm y u
    have hc2 := real_inner_comm b₀ u
    have hc3 := real_inner_comm y u₀
    have hc4 := real_inner_comm b₀ u₀
    linarith
  refine ⟨⟨u₀, ?_⟩, ?_⟩
  · have h0 := hdiff u₀; simp only [sub_self, map_zero, inner_zero_left, mul_zero] at h0; linarith
  · rintro _ ⟨u, rfl⟩
    have hpos : 0 ≤ ⟪u - u₀, unconstrainedHessOp μ_f L_f (u - u₀)⟫_ℝ := by
      simp only [unconstrainedHessOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have := inner_tridiagOp_nonneg (u - u₀)
      have : 0 ≤ μ_f * ‖u - u₀‖ ^ 2 := by positivity
      nlinarith
    linarith [hdiff u]

/-- Fréchet gradient verification for `unconstrainedHardConj μ_f L_f`. -/
theorem hasGradientAt_unconstrainedHardConj {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (y : SeqHilbert) :
    HasGradientAt (unconstrainedHardConj μ_f L_f) (unconstrainedHardConjGrad μ_f L_f y) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  set b₀ : SeqHilbert := ((L_f - μ_f) / 4) • lp.single 2 0 1
  set S := unconstrainedHessInvOp μ_f L_f
  have hshift : HasFDerivAt (fun z : SeqHilbert ↦ z + b₀) (ContinuousLinearMap.id ℝ SeqHilbert) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).add_const b₀
  have hS : HasFDerivAt (fun z : SeqHilbert ↦ S (z + b₀)) S y := S.hasFDerivAt.comp y hshift
  have hquad := (hshift.inner ℝ hS).const_mul (1 / 2 : ℝ)
  convert hquad using 1
  · ext z; rw [unconstrainedHardConj_def, unconstrainedHardConjGrad_def]
  · ext h
    have hsym := isSymmetric_unconstrainedHessInvOp hμ hμL (y + b₀) h
    have hcomm := real_inner_comm h (S (y + b₀))
    rw [unconstrainedHardConjGrad_def]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    linarith

/-- Evaluating `∇ v_i^*(0)` yields the exact infinite-support minimizer
`u^* = geomSeqHilbert (geomDecayRatio (2 μ_f / (L_f - μ_f)))` in one oracle evaluation. -/
theorem unconstrainedHardConjGrad_zero {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f < L_f) :
    let η_f := 2 * μ_f / (L_f - μ_f)
    let hν : |geomDecayRatio η_f| < 1 := by
      have h := geomDecayRatio_mem_Ioo (show 0 < η_f by have := sub_pos.mpr hμL; positivity)
      rw [abs_of_pos h.1]; exact h.2
    unconstrainedHardConjGrad μ_f L_f 0 = geomSeqHilbert (geomDecayRatio η_f) hν := by
  intro η_f hν
  have hgap : 0 < L_f - μ_f := sub_pos.mpr hμL
  have hη : 0 < η_f := by dsimp [η_f]; positivity
  set uStar := geomSeqHilbert (geomDecayRatio η_f) hν
  have hstat := tridiagQuadObj_stationarity hη
  dsimp only at hstat
  have hQu : unconstrainedHessOp μ_f L_f uStar = ((L_f - μ_f) / 4) • lp.single 2 0 1 := by
    ext k
    have hk := congr_arg (fun z : SeqHilbert ↦ z k) hstat
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    simp only [unconstrainedHessOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ((L_f - μ_f) / 4) * (2 * η_f) = μ_f := by
      dsimp [η_f]; field_simp [hgap.ne']; ring
    have h1 : (tridiagOp uStar) k =
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) k - 2 * η_f * uStar k := by
      linarith
    rw [h1]
    linear_combination -hcoeff * uStar k
  rw [unconstrainedHardConjGrad_def, zero_add, ← hQu, unconstrainedHessInv_comp hμ hμL.le]

/-- Primal gradient `∇ \tilde{f}_i(x, u) = (∇ f_i(x), ∇ v_i(u))` of Appendix C.5's `unitedHardObj`.
-/
noncomputable def unitedHardGrad (μ_f L_f c : ℝ) (w : UnitedPrimalSpace) : UnitedPrimalSpace :=
  WithLp.toLp 2 (hardPrimalGrad μ_f L_f c w.ofLp.1, unconstrainedHardGrad μ_f L_f w.ofLp.2)

private lemma unitedHardGrad_def_aux (μ_f L_f c : ℝ) (w : UnitedPrimalSpace) :
    unitedHardGrad μ_f L_f c w =
      WithLp.toLp 2 (hardPrimalGrad μ_f L_f c w.ofLp.1, unconstrainedHardGrad μ_f L_f w.ofLp.2) :=
  rfl

/-- Definitional unfolding of `unitedHardGrad`. -/
theorem unitedHardGrad_def (μ_f L_f c : ℝ) (w : UnitedPrimalSpace) :
    unitedHardGrad μ_f L_f c w =
      WithLp.toLp 2 (hardPrimalGrad μ_f L_f c w.ofLp.1, unconstrainedHardGrad μ_f L_f w.ofLp.2) :=
  unitedHardGrad_def_aux μ_f L_f c w

/-- Exact Fenchel conjugate `\tilde{f}_i^*(v, y) = f_i^*(v) + v_i^*(y)` of `unitedHardObj`. -/
noncomputable def unitedHardConj (μ_f L_f c : ℝ) (z : UnitedPrimalSpace) : ℝ :=
  hardDualConj μ_f L_f c z.ofLp.1 + unconstrainedHardConj μ_f L_f z.ofLp.2

private lemma unitedHardConj_def_aux (μ_f L_f c : ℝ) (z : UnitedPrimalSpace) :
    unitedHardConj μ_f L_f c z =
      hardDualConj μ_f L_f c z.ofLp.1 + unconstrainedHardConj μ_f L_f z.ofLp.2 := rfl

/-- Definitional unfolding of `unitedHardConj`. -/
theorem unitedHardConj_def (μ_f L_f c : ℝ) (z : UnitedPrimalSpace) :
    unitedHardConj μ_f L_f c z =
      hardDualConj μ_f L_f c z.ofLp.1 + unconstrainedHardConj μ_f L_f z.ofLp.2 :=
  unitedHardConj_def_aux μ_f L_f c z

/-- Conjugate gradient `∇ \tilde{f}_i^*(v, y) = (∇ f_i^*(v), ∇ v_i^*(y))` of `unitedHardConj`. -/
noncomputable def unitedHardConjGrad (μ_f L_f c : ℝ) (z : UnitedPrimalSpace) : UnitedPrimalSpace :=
  WithLp.toLp 2 (hardDualConjGrad μ_f L_f c z.ofLp.1, unconstrainedHardConjGrad μ_f L_f z.ofLp.2)

private lemma unitedHardConjGrad_def_aux (μ_f L_f c : ℝ) (z : UnitedPrimalSpace) :
    unitedHardConjGrad μ_f L_f c z =
      WithLp.toLp 2 (hardDualConjGrad μ_f L_f c z.ofLp.1,
        unconstrainedHardConjGrad μ_f L_f z.ofLp.2) := rfl

/-- Definitional unfolding of `unitedHardConjGrad`. -/
theorem unitedHardConjGrad_def (μ_f L_f c : ℝ) (z : UnitedPrimalSpace) :
    unitedHardConjGrad μ_f L_f c z =
      WithLp.toLp 2 (hardDualConjGrad μ_f L_f c z.ofLp.1,
        unconstrainedHardConjGrad μ_f L_f z.ofLp.2) :=
  unitedHardConjGrad_def_aux μ_f L_f c z

/-- Exact Fenchel-Legendre supremum verification for `unitedHardConj`: `\tilde{f}_i^*(z)` is the
greatest value of `w ↦ ⟪z, w⟫ - unitedHardObj μ_f L_f c w`. -/
theorem isGreatest_inner_sub_unitedHardObj {μ_f L_f : ℝ} (c : ℝ) (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (z : UnitedPrimalSpace) :
    IsGreatest (Set.range fun w : UnitedPrimalSpace ↦ ⟪z, w⟫_ℝ - unitedHardObj μ_f L_f c w)
      (unitedHardConj μ_f L_f c z) := by
  have hLf : 0 < L_f := hμ.trans_le hμL
  obtain ⟨⟨u₀, hu₀⟩, hub⟩ := isGreatest_inner_sub_unconstrainedHardObj hμ hμL z.ofLp.2
  dsimp only at hu₀
  let x₀ : ProdSeqHilbert := hardDualConjGrad μ_f L_f c z.ofLp.1
  have hx₀_tight :
      ⟪z.ofLp.1, x₀⟫_ℝ - hardPrimalObj μ_f L_f c x₀ = hardDualConj μ_f L_f c z.ofLp.1 :=
    (inner_sub_hardPrimalObj_eq_hardDualConj_iff c hμ hLf x₀ z.ofLp.1).mpr <| by
      refine WithLp.ofLp_injective 2 (Prod.ext (lp.ext <| funext fun n ↦ ?_)
        (lp.ext <| funext fun n ↦ ?_))
      · dsimp only [x₀]; rw [hardDualConjGrad_apply_fst]
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      · dsimp only [x₀]; rw [hardDualConjGrad_apply_snd]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨WithLp.toLp 2 (x₀, u₀), ?_⟩, ?_⟩
  · change ⟪z, WithLp.toLp 2 (x₀, u₀)⟫_ℝ - unitedHardObj μ_f L_f c (WithLp.toLp 2 (x₀, u₀)) =
      unitedHardConj μ_f L_f c z
    rw [WithLp.prod_inner_apply, unitedHardObj_def, unitedHardConj_def]
    dsimp only [WithLp.ofLp_toLp]
    linarith
  · rintro _ ⟨w, rfl⟩
    change ⟪z, w⟫_ℝ - unitedHardObj μ_f L_f c w ≤ unitedHardConj μ_f L_f c z
    rw [WithLp.prod_inner_apply, unitedHardObj_def, unitedHardConj_def]
    have h1 := inner_sub_hardPrimalObj_le_hardDualConj c hμ hLf w.ofLp.1 z.ofLp.1
    have h2 : ⟪z.ofLp.2, w.ofLp.2⟫_ℝ - unconstrainedHardObj μ_f L_f w.ofLp.2 ≤
        unconstrainedHardConj μ_f L_f z.ofLp.2 := hub ⟨w.ofLp.2, rfl⟩
    linarith

/-- Product gradient rule for separable sums `g₁(z_1) + g₂(z_2)` on `WithLp 2 (E₁ × E₂)`. -/
theorem hasGradientAt_prod_add {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ} {d₁ : E₁} {d₂ : E₂} (w : WithLp 2 (E₁ × E₂))
    (h₁ : HasGradientAt g₁ d₁ w.ofLp.1) (h₂ : HasGradientAt g₂ d₂ w.ofLp.2) :
    HasGradientAt (fun z : WithLp 2 (E₁ × E₂) ↦ g₁ z.ofLp.1 + g₂ z.ofLp.2)
      (WithLp.toLp 2 (d₁, d₂)) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at h₁ h₂ ⊢
  let p₁ := WithLp.fstL 2 ℝ E₁ E₂
  let p₂ := WithLp.sndL 2 ℝ E₁ E₂
  have hf : HasFDerivAt (fun z : WithLp 2 (E₁ × E₂) ↦ g₁ z.ofLp.1 + g₂ z.ofLp.2)
      ((innerSL ℝ d₁).comp p₁ + (innerSL ℝ d₂).comp p₂) w :=
    (h₁.comp w p₁.hasFDerivAt).add (h₂.comp w p₂.hasFDerivAt)
  have hdf : (innerSL ℝ d₁).comp p₁ + (innerSL ℝ d₂).comp p₂ =
      innerSL ℝ (WithLp.toLp 2 (d₁, d₂)) := by
    ext h; simp [p₁, p₂, WithLp.prod_inner_apply]
  rwa [hdf] at hf

/-- Fréchet gradient verification for `unitedHardObj`. -/
theorem hasGradientAt_unitedHardObj (μ_f L_f c : ℝ) (w : UnitedPrimalSpace) :
    HasGradientAt (unitedHardObj μ_f L_f c) (unitedHardGrad μ_f L_f c w) w := by
  have hp :
      HasGradientAt (hardPrimalObj μ_f L_f c) (hardPrimalGrad μ_f L_f c w.ofLp.1) w.ofLp.1 := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    let pL := WithLp.fstL 2 ℝ SeqHilbert SeqHilbert
    let tL := WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
    have h1 := ((hasFDerivAt_half_norm_sq (w.ofLp.1.ofLp.1 + lp.single 2 0 c)).comp w.ofLp.1
      (pL.hasFDerivAt.add_const (lp.single 2 0 c))).const_mul μ_f
    have h2 := ((hasFDerivAt_half_norm_sq w.ofLp.1.ofLp.2).comp w.ofLp.1
      tL.hasFDerivAt).const_mul L_f
    have hf : HasFDerivAt
        (fun x : ProdSeqHilbert ↦
          μ_f * ((1 / 2 : ℝ) * ‖x.ofLp.1 + lp.single 2 0 c‖ ^ 2) +
            L_f * ((1 / 2 : ℝ) * ‖x.ofLp.2‖ ^ 2))
        (μ_f • (innerSL ℝ (w.ofLp.1.ofLp.1 + lp.single 2 0 c)).comp pL +
          L_f • (innerSL ℝ w.ofLp.1.ofLp.2).comp tL) w.ofLp.1 := h1.add h2
    have hfun : (fun x : ProdSeqHilbert ↦
          μ_f * ((1 / 2 : ℝ) * ‖x.ofLp.1 + lp.single 2 0 c‖ ^ 2) +
            L_f * ((1 / 2 : ℝ) * ‖x.ofLp.2‖ ^ 2)) =
        hardPrimalObj μ_f L_f c := by
      ext x; rw [hardPrimalObj_def]; ring
    have hdf : μ_f • (innerSL ℝ (w.ofLp.1.ofLp.1 + lp.single 2 0 c)).comp pL +
          L_f • (innerSL ℝ w.ofLp.1.ofLp.2).comp tL =
        innerSL ℝ (hardPrimalGrad μ_f L_f c w.ofLp.1) := by
      ext h
      rw [hardPrimalGrad_def]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        WithLp.prod_inner_apply, pL, tL, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst,
        WithLp.snd, inner_smul_left, inner_add_left, RCLike.conj_to_real, smul_eq_mul]
    rwa [hfun, hdf] at hf
  have hsum :=
    hasGradientAt_prod_add w hp (hasGradientAt_unconstrainedHardObj_grad μ_f L_f w.ofLp.2)
  rw [show unitedHardObj μ_f L_f c =
      fun z : UnitedPrimalSpace ↦ hardPrimalObj μ_f L_f c z.ofLp.1 +
        unconstrainedHardObj μ_f L_f z.ofLp.2 from funext (unitedHardObj_def μ_f L_f c),
    unitedHardGrad_def]
  exact hsum

/-- Fréchet gradient verification for `unitedHardConj`. -/
theorem hasGradientAt_unitedHardConj {μ_f L_f : ℝ} (c : ℝ) (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f)
    (z : UnitedPrimalSpace) :
    HasGradientAt (unitedHardConj μ_f L_f c) (unitedHardConjGrad μ_f L_f c z) z := by
  have hsum := hasGradientAt_prod_add z (hasGradientAt_hardDualConj μ_f L_f c z.ofLp.1)
    (hasGradientAt_unconstrainedHardConj hμ hμL z.ofLp.2)
  rw [show unitedHardConj μ_f L_f c =
      fun w : UnitedPrimalSpace ↦ hardDualConj μ_f L_f c w.ofLp.1 +
        unconstrainedHardConj μ_f L_f w.ofLp.2 from funext (unitedHardConj_def μ_f L_f c),
    unitedHardConjGrad_def]
  exact hsum

/-- Section 5.2 dual-friendly first-order oracle specification (`{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}`)
for Appendix C.5's united problem. -/
noncomputable def unitedAppendixDualOracleSpec (m : ℕ) (μ_f L_f μ_A L_A : ℝ) :
    FirstOrderOracleSpec (3 * m) UnitedPrimalSpace SeqHilbert where
  gradSet i w :=
    {unitedHardGrad μ_f L_f (hardShift μ_f μ_A L_A m i) w,
     unitedHardConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) w}
  matMulPrimal i y := (unitedConstraintOp m μ_A L_A i).adjoint y
  matMulDual i w := unitedConstraintOp m μ_A L_A i w
  b _ := 0

private lemma unitedAppendixDualOracleSpec_gradSet_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (w : UnitedPrimalSpace) :
    (unitedAppendixDualOracleSpec m μ_f L_f μ_A L_A).gradSet i w =
      {unitedHardGrad μ_f L_f (hardShift μ_f μ_A L_A m i) w,
       unitedHardConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) w} := rfl

@[simp, grind =]
theorem unitedAppendixDualOracleSpec_gradSet (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (w : UnitedPrimalSpace) :
    (unitedAppendixDualOracleSpec m μ_f L_f μ_A L_A).gradSet i w =
      {unitedHardGrad μ_f L_f (hardShift μ_f μ_A L_A m i) w,
       unitedHardConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) w} :=
  unitedAppendixDualOracleSpec_gradSet_aux m μ_f L_f μ_A L_A i w

/-- Counterexample to Appendix C.5 (`main.tex:1273-1276`) under Section 5.2's dual-friendly oracle
(`main.tex:609-611`): for any `0 < μ_f < L_f`, `μ_A, L_A`, and graph `G`, there exists a valid
`FirstOrderDecentralizedAlg` on `unitedAppendixDualOracleSpec` that performs **1** gradient round
(`N_f = 1`, `N_A = 0`, `N_W = 0`) and recovers the exact unconstrained minimizer `u^*` at every
node. -/
theorem exists_one_gradRound_unconstrained_of_dualFriendlyOracle (m : ℕ)
    (G : SimpleGraph (Fin (3 * m))) {μ_f L_f : ℝ} (μ_A L_A : ℝ)
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) :
    let η_f := 2 * μ_f / (L_f - μ_f)
    let hν : |geomDecayRatio η_f| < 1 := by
      have h := geomDecayRatio_mem_Ioo (show 0 < η_f by have := sub_pos.mpr hμLf; positivity)
      rw [abs_of_pos h.1]; exact h.2
    ∃ alg : FirstOrderDecentralizedAlg (3 * m) G
        (unitedAppendixDualOracleSpec m μ_f L_f μ_A L_A),
      gradRoundCount alg.sched 1 = 1 ∧
      matMulRoundCount alg.sched 1 = 0 ∧
      commRoundCount alg.sched 1 = 0 ∧
      ∀ i : Fin (3 * m),
        (alg.iterate 1 i).ofLp.2 = geomSeqHilbert (geomDecayRatio η_f) hν := by
  intro η_f hν
  let spec := unitedAppendixDualOracleSpec m μ_f L_f μ_A L_A
  let sched : ℕ → DecentralizedRound := fun _ ↦ .grad
  have hmem1 : ∀ i : Fin (3 * m),
      unitedHardConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) 0 ∈ localMem G spec sched 1 i := by
    intro i
    rw [localMem_succ_grad G spec (hk := rfl) i]
    refine Submodule.subset_span (Or.inr ?_)
    rw [Set.mem_iUnion₂]
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [unitedAppendixDualOracleSpec_gradSet]
    exact Or.inr rfl
  refine ⟨{
    sched := sched
    iterate := fun k i ↦
      if k = 0 then 0 else unitedHardConjGrad μ_f L_f (hardShift μ_f μ_A L_A m i) 0
    adapted := fun k i ↦ by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact localMem_mono G spec sched (Nat.succ_le_succ (Nat.zero_le k)) i (hmem1 i)
  }, by simp [sched], by simp [sched], by simp [sched], fun i ↦ ?_⟩
  simp only [one_ne_zero, ↓reduceIte, unitedHardConjGrad_def, WithLp.ofLp_toLp, WithLp.ofLp_zero,
    Prod.snd_zero]
  exact unconstrainedHardConjGrad_zero hμf hμLf

/-- Refutation of any `≥ 2`-round gradient lower bound on Appendix C.5's unconstrained block under
`unitedAppendixDualOracleSpec`: for every `ε ≥ 0`, not every algorithm reaching squared error `≤ ε`
requires at least `2` gradient rounds. -/
theorem not_forall_gradRoundCount_ge_two_appendixDualOracle {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (3 * m))) {μ_f L_f μ_A L_A ε : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hε : 0 ≤ ε) :
    let η_f := 2 * μ_f / (L_f - μ_f)
    let hν : |geomDecayRatio η_f| < 1 := by
      have h := geomDecayRatio_mem_Ioo (show 0 < η_f by have := sub_pos.mpr hμLf; positivity)
      rw [abs_of_pos h.1]; exact h.2
    ¬ (∀ (alg : FirstOrderDecentralizedAlg (3 * m) G
          (unitedAppendixDualOracleSpec m μ_f L_f μ_A L_A)) (K : ℕ),
        ‖(alg.iterate K ⟨0, by omega⟩).ofLp.2 -
          geomSeqHilbert (geomDecayRatio η_f) hν‖ ^ 2 ≤ ε →
        2 ≤ gradRoundCount alg.sched K) := by
  intro η_f hν hall
  obtain ⟨alg, hgrad, _, _, hsol⟩ :=
    exists_one_gradRound_unconstrained_of_dualFriendlyOracle m G μ_A L_A hμf hμLf
  have herr : ‖(alg.iterate 1 ⟨0, by omega⟩).ofLp.2 -
      geomSeqHilbert (geomDecayRatio η_f) hν‖ ^ 2 ≤ ε := by
    rw [hsol ⟨0, by omega⟩, sub_self, norm_zero, zero_pow two_ne_zero]; exact hε
  have h2 := hall alg 1 herr
  omega

/-- Concrete non-vacuity witness (`m = 1, μ_f = 1, L_f = 4, μ_A = 1, L_A = 3`) instantiating
`exists_one_gradRound_unconstrained_of_dualFriendlyOracle` with `IsSmoothStronglyConvex 1 4`. -/
theorem exists_appendixDualOracle_counterexample_witness :
    ∃ (alg : FirstOrderDecentralizedAlg 3 (SimpleGraph.pathGraph 3)
        (unitedAppendixDualOracleSpec 1 1 4 1 3)),
      (∀ i : Fin 3, IsSmoothStronglyConvex 1 4 (unitedHardObj 1 4 (hardShift 1 1 3 1 i))) ∧
      gradRoundCount alg.sched 1 = 1 ∧
      ∀ i : Fin 3, (alg.iterate 1 i).ofLp.2 =
        geomSeqHilbert (geomDecayRatio (2 * 1 / (4 - 1))) (by
          have h := geomDecayRatio_mem_Ioo (by norm_num : (0 : ℝ) < 2 * 1 / (4 - 1))
          rw [abs_of_pos h.1]; exact h.2) := by
  obtain ⟨alg, hgrad, _, _, hsol⟩ :=
    exists_one_gradRound_unconstrained_of_dualFriendlyOracle 1 (SimpleGraph.pathGraph 3)
      (μ_f := 1) (L_f := 4) 1 3 (by norm_num) (by norm_num)
  exact ⟨alg, fun i ↦ isSmoothStronglyConvex_unitedHardObj _ (by norm_num) (by norm_num),
    hgrad, hsol⟩

/-! ### 2. Coupled Two-Group Odd/Even Tridiagonal Split -/

private noncomputable def coordZeroOp : SeqHilbert →L[ℝ] SeqHilbert :=
  (innerSL ℝ (lp.single 2 0 1)).smulRight (lp.single 2 0 1)

private lemma coordZeroOp_apply (u : SeqHilbert) (n : ℕ) :
    coordZeroOp u n = if n = 0 then u 0 else 0 := by
  simp only [coordZeroOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp

private lemma inner_coordZeroOp_left (u v : SeqHilbert) :
    ⟪coordZeroOp u, v⟫_ℝ = u 0 * v 0 := by
  have heq : coordZeroOp u = lp.single 2 0 (u 0) := by
    ext n; rw [coordZeroOp_apply, lp.coeFn_single, Pi.single_apply]
  rw [heq, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma isSymmetric_coordZeroOp (u v : SeqHilbert) :
    ⟪coordZeroOp u, v⟫_ℝ = ⟪u, coordZeroOp v⟫_ℝ := by
  calc ⟪coordZeroOp u, v⟫_ℝ = u 0 * v 0 := inner_coordZeroOp_left u v
    _ = v 0 * u 0 := mul_comm _ _
    _ = ⟪coordZeroOp v, u⟫_ℝ := (inner_coordZeroOp_left v u).symm
    _ = ⟪u, coordZeroOp v⟫_ℝ := real_inner_comm u (coordZeroOp v)

private noncomputable def M1TailOp : SeqHilbert →L[ℝ] SeqHilbert :=
  M1Op - coordZeroOp

private lemma M1TailOp_apply_zero (u : SeqHilbert) : M1TailOp u 0 = 0 := by
  simp [M1TailOp, M1Op_apply_zero, coordZeroOp_apply]

private lemma M1TailOp_apply_odd (u : SeqHilbert) (k : ℕ) :
    M1TailOp u (2 * k + 1) = u (2 * k + 1) - u (2 * k + 2) := by
  simp [M1TailOp, M1Op_apply_odd, coordZeroOp_apply]

private lemma M1TailOp_apply_even_succ (u : SeqHilbert) (k : ℕ) :
    M1TailOp u (2 * k + 2) = u (2 * k + 2) - u (2 * k + 1) := by
  simp [M1TailOp, M1Op_apply_even_succ, coordZeroOp_apply]

private lemma isSymmetric_M1Op (u v : SeqHilbert) : ⟪M1Op u, v⟫_ℝ = ⟪u, M1Op v⟫_ℝ := by
  rw [M1Op_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]

private lemma isSymmetric_M2Op (u v : SeqHilbert) : ⟪M2Op u, v⟫_ℝ = ⟪u, M2Op v⟫_ℝ := by
  rw [M2Op_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]

private lemma isSymmetric_M1TailOp (u v : SeqHilbert) : ⟪M1TailOp u, v⟫_ℝ = ⟪u, M1TailOp v⟫_ℝ := by
  simp only [M1TailOp, sub_apply, inner_sub_left, inner_sub_right]
  rw [isSymmetric_M1Op u v, isSymmetric_coordZeroOp u v]

private lemma coordZeroOp_comp_self : coordZeroOp.comp coordZeroOp = coordZeroOp := by
  ext u n; simp only [ContinuousLinearMap.comp_apply, coordZeroOp_apply]
  split_ifs <;> simp

private lemma coordZeroOp_comp_M1TailOp : coordZeroOp.comp M1TailOp = 0 := by
  ext u n; simp [coordZeroOp_apply, M1TailOp_apply_zero]

private lemma M1TailOp_comp_coordZeroOp : M1TailOp.comp coordZeroOp = 0 := by
  ext u n; simp only [ContinuousLinearMap.comp_apply, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => exact M1TailOp_apply_zero _
    | succ k =>
      rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, M1TailOp_apply_even_succ]
      simp [coordZeroOp_apply]
  · rw [M1TailOp_apply_odd]; simp [coordZeroOp_apply]

private lemma M1TailOp_comp_self : M1TailOp.comp M1TailOp = (2 : ℝ) • M1TailOp := by
  ext u n; simp only [ContinuousLinearMap.comp_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp [M1TailOp_apply_zero]
    | succ k =>
      rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, M1TailOp_apply_even_succ,
        M1TailOp_apply_even_succ, M1TailOp_apply_odd]
      ring
  · rw [M1TailOp_apply_odd, M1TailOp_apply_odd, M1TailOp_apply_even_succ]; ring

private lemma M2Op_comp_self : M2Op.comp M2Op = (2 : ℝ) • M2Op := by
  ext u n; simp only [ContinuousLinearMap.comp_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, M2Op_apply_even, M2Op_apply_even, M2Op_apply_odd]; ring
  · rw [M2Op_apply_odd, M2Op_apply_odd, M2Op_apply_even]; ring

private noncomputable def groupHessOp (m : ℕ) (μ_f L_f : ℝ) (i : Fin (3 * m)) :
    SeqHilbert →L[ℝ] SeqHilbert :=
  if i.val < m then
    (2 * μ_f * L_f / (L_f + μ_f)) • coordZeroOp +
      L_f • (ContinuousLinearMap.id ℝ SeqHilbert - coordZeroOp) -
      ((L_f - μ_f) / 2) • M1TailOp
  else if i.val < 2 * m then
    L_f • ContinuousLinearMap.id ℝ SeqHilbert
  else
    L_f • ContinuousLinearMap.id ℝ SeqHilbert - ((L_f - μ_f) / 2) • M2Op

private noncomputable def groupConjHessOp (m : ℕ) (μ_f L_f : ℝ) (i : Fin (3 * m)) :
    SeqHilbert →L[ℝ] SeqHilbert :=
  if i.val < m then
    (1 / L_f) • ContinuousLinearMap.id ℝ SeqHilbert +
      ((L_f - μ_f) / (2 * μ_f * L_f)) • M1Op
  else if i.val < 2 * m then
    (1 / L_f) • ContinuousLinearMap.id ℝ SeqHilbert
  else
    (1 / L_f) • ContinuousLinearMap.id ℝ SeqHilbert +
      ((L_f - μ_f) / (2 * μ_f * L_f)) • M2Op

private lemma isSymmetric_groupHessOp (m : ℕ) (μ_f L_f : ℝ) (i : Fin (3 * m))
    (u v : SeqHilbert) :
    ⟪groupHessOp m μ_f L_f i u, v⟫_ℝ = ⟪u, groupHessOp m μ_f L_f i v⟫_ℝ := by
  unfold groupHessOp
  split_ifs
  · simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, isSymmetric_coordZeroOp u v, isSymmetric_M1TailOp u v]
  · simp [inner_smul_left, inner_smul_right]
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      isSymmetric_M2Op u v]

private lemma isSymmetric_groupConjHessOp (m : ℕ) (μ_f L_f : ℝ) (i : Fin (3 * m))
    (u v : SeqHilbert) :
    ⟪groupConjHessOp m μ_f L_f i u, v⟫_ℝ = ⟪u, groupConjHessOp m μ_f L_f i v⟫_ℝ := by
  unfold groupConjHessOp
  split_ifs
  · simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      isSymmetric_M1Op u v]
  · simp [inner_smul_left, inner_smul_right]
  · simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      isSymmetric_M2Op u v]

private lemma groupHessOp_comp_groupConjHessOp (m : ℕ) {μ_f L_f : ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_f) (i : Fin (3 * m)) (y : SeqHilbert) :
    groupHessOp m μ_f L_f i (groupConjHessOp m μ_f L_f i y) = y := by
  have hsum_pos : 0 < L_f + μ_f := by linarith
  unfold groupHessOp groupConjHessOp
  split_ifs with h1 h2
  · have hM1 : M1Op y = coordZeroOp y + M1TailOp y := by simp [M1TailOp]
    have hP2 : coordZeroOp (coordZeroOp y) = coordZeroOp y :=
      DFunLike.congr_fun coordZeroOp_comp_self y
    have hPT : coordZeroOp (M1TailOp y) = 0 :=
      DFunLike.congr_fun coordZeroOp_comp_M1TailOp y
    have hTP : M1TailOp (coordZeroOp y) = 0 :=
      DFunLike.congr_fun M1TailOp_comp_coordZeroOp y
    have hT2 : M1TailOp (M1TailOp y) = (2 : ℝ) • M1TailOp y :=
      DFunLike.congr_fun M1TailOp_comp_self y
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, hM1, map_add,
      map_smul, hP2, hPT, hTP, hT2]
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [hμ.ne', hL.ne', hsum_pos.ne']
    ring
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_one_div_cancel hL.ne', one_smul]
  · have hM2 : M2Op (M2Op y) = (2 : ℝ) • M2Op y := DFunLike.congr_fun M2Op_comp_self y
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      hM2]
    ext n
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hμ.ne', hL.ne']
    ring

private lemma groupHessOp_inner_bounds (m : ℕ) {μ_f L_f : ℝ}
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) (i : Fin (3 * m)) (d : SeqHilbert) :
    μ_f * ‖d‖ ^ 2 ≤ ⟪d, groupHessOp m μ_f L_f i d⟫_ℝ ∧
      ⟪d, groupHessOp m μ_f L_f i d⟫_ℝ ≤ L_f * ‖d‖ ^ 2 := by
  have hsum_pos : 0 < L_f + μ_f := by linarith
  unfold groupHessOp
  split_ifs with h1 h2
  · set d0 := coordZeroOp d
    set d1 := d - d0
    have hP2 : coordZeroOp d0 = d0 := DFunLike.congr_fun coordZeroOp_comp_self d
    have horth : ⟪d0, d1⟫_ℝ = 0 := by
      have hsym := isSymmetric_coordZeroOp d d0
      rw [show d1 = d - d0 from rfl, inner_sub_right]
      change ⟪coordZeroOp d, d⟫_ℝ - ⟪d0, d0⟫_ℝ = 0
      rw [hsym, hP2, real_inner_comm d d0, sub_self]
    have hnorm : ‖d‖ ^ 2 = ‖d0‖ ^ 2 + ‖d1‖ ^ 2 := by
      have hd : d = d0 + d1 := by simp [d1]
      conv_lhs => rw [hd]
      rw [norm_add_sq_real, horth]; ring
    have hTP : M1TailOp d0 = 0 := DFunLike.congr_fun M1TailOp_comp_coordZeroOp d
    have hTail : M1TailOp d = M1Op d1 := by
      have h1' : M1TailOp d1 = M1TailOp d := by rw [show d1 = d - d0 from rfl, map_sub, hTP]; simp
      have h2' : coordZeroOp d1 = 0 := by rw [show d1 = d - d0 from rfl, map_sub, hP2, sub_self]
      rw [← h1', M1TailOp, sub_apply, h2', sub_zero]
    have h0T : ⟪d0, M1TailOp d⟫_ℝ = 0 := by
      rw [isSymmetric_coordZeroOp d (M1TailOp d)]
      have hPT : coordZeroOp (M1TailOp d) = 0 := DFunLike.congr_fun coordZeroOp_comp_M1TailOp d
      rw [hPT, inner_zero_right]
    have hinner_d1 : ⟪d, M1TailOp d⟫_ℝ = ‖E1Op d1‖ ^ 2 := by
      have hsum_in : ⟪d0 + d1, M1TailOp d⟫_ℝ = ⟪d0, M1TailOp d⟫_ℝ + ⟪d1, M1TailOp d⟫_ℝ :=
        inner_add_left (𝕜 := ℝ) d0 d1 (M1TailOp d)
      have hd : d = d0 + d1 := by simp [d1]
      have hlhs : ⟪d, M1TailOp d⟫_ℝ = ⟪d0 + d1, M1TailOp d⟫_ℝ :=
        congr_arg (⟪·, M1TailOp d⟫_ℝ) hd
      rw [hlhs, hsum_in, h0T, zero_add, hTail, M1Op_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hE1_le : ‖E1Op d1‖ ^ 2 ≤ 2 * ‖d1‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (E1Op.le_opNorm d1) 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right norm_E1Op_sq_le (sq_nonneg _))
    have h0_id : ⟪d, d0⟫_ℝ = ‖d0‖ ^ 2 := by
      have hsum_in : ⟪d0 + d1, d0⟫_ℝ = ⟪d0, d0⟫_ℝ + ⟪d1, d0⟫_ℝ :=
        inner_add_left (𝕜 := ℝ) d0 d1 d0
      have hlhs : ⟪d, d0⟫_ℝ = ⟪d0 + d1, d0⟫_ℝ := congr_arg (⟪·, d0⟫_ℝ) (by simp [d1])
      have h10 : ⟪d1, d0⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
      rw [hlhs, hsum_in, h10, add_zero, real_inner_self_eq_norm_sq]
    have hdd : ⟪d, d⟫_ℝ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
    have hc_lo : μ_f ≤ 2 * μ_f * L_f / (L_f + μ_f) := by
      rw [le_div_iff₀ hsum_pos]; nlinarith
    have hc_hi : 2 * μ_f * L_f / (L_f + μ_f) ≤ L_f := by
      rw [div_le_iff₀ hsum_pos]; nlinarith
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_add_right, inner_smul_right]
    change _ ∧ _
    rw [show coordZeroOp d = d0 from rfl, h0_id, hdd, hinner_d1, hnorm]
    exact ⟨by nlinarith [sq_nonneg ‖E1Op d1‖, sq_nonneg ‖d0‖],
      by nlinarith [sq_nonneg ‖E1Op d1‖, sq_nonneg ‖d0‖]⟩
  · simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact ⟨by nlinarith [sq_nonneg ‖d‖], le_rfl⟩
  · have hM2 : ⟪d, M2Op d⟫_ℝ = ‖E2Op d‖ ^ 2 := by
      rw [M2Op_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hE2_le : ‖E2Op d‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (E2Op.le_opNorm d) 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right norm_E2Op_sq_le (sq_nonneg _))
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hM2]
    exact ⟨by nlinarith [sq_nonneg ‖E2Op d‖], by nlinarith [sq_nonneg ‖E2Op d‖]⟩

private noncomputable def coupledBlockShift (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m)) :
    SeqHilbert :=
  if i.val < m then
    lp.single 2 0 (Real.sqrt L_B * (L_f - μ_f) / (2 * μ_f * L_f))
  else 0

/-- Coupled two-group block local primal objective `v_i(u) = (1 / 2) ⟪u + s_i, H_i (u + s_i)⟫` on
`SeqHilbert`. -/
noncomputable def coupledBlockObj (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (u : SeqHilbert) : ℝ :=
  let s := coupledBlockShift m μ_f L_f L_B i
  (1 / 2 : ℝ) * ⟪u + s, groupHessOp m μ_f L_f i (u + s)⟫_ℝ

/-- Primal gradient `∇ v_i(u) = H_i (u + s_i)` of `coupledBlockObj`. -/
noncomputable def coupledBlockGrad (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (u : SeqHilbert) : SeqHilbert :=
  groupHessOp m μ_f L_f i (u + coupledBlockShift m μ_f L_f L_B i)

/-- Exact Fenchel conjugate `v_i^*(y) = (1 / 2) ⟪y, H_i^* y⟫ - ⟪s_i, y⟫` of `coupledBlockObj`. -/
noncomputable def coupledBlockConj (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (y : SeqHilbert) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, groupConjHessOp m μ_f L_f i y⟫_ℝ - ⟪coupledBlockShift m μ_f L_f L_B i, y⟫_ℝ

/-- Conjugate gradient `∇ v_i^*(y) = H_i^* y - s_i` of `coupledBlockConj`. -/
noncomputable def coupledBlockConjGrad (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (y : SeqHilbert) : SeqHilbert :=
  groupConjHessOp m μ_f L_f i y - coupledBlockShift m μ_f L_f L_B i

/-- Fréchet gradient verification for `coupledBlockObj`. -/
theorem hasGradientAt_coupledBlockObj (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (u : SeqHilbert) :
    HasGradientAt (coupledBlockObj m μ_f L_f L_B i) (coupledBlockGrad m μ_f L_f L_B i u) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  set s := coupledBlockShift m μ_f L_f L_B i
  set H := groupHessOp m μ_f L_f i
  have hsh : HasFDerivAt (fun x : SeqHilbert ↦ x + s) (ContinuousLinearMap.id ℝ SeqHilbert) u :=
    (hasFDerivAt_id (𝕜 := ℝ) u).add_const s
  have hH : HasFDerivAt (fun x : SeqHilbert ↦ H (x + s)) H u := H.hasFDerivAt.comp u hsh
  convert (hsh.inner ℝ hH).const_mul (1 / 2 : ℝ) using 1
  · ext z; rfl
  · ext h
    have hsym := isSymmetric_groupHessOp m μ_f L_f i (u + s) h
    have hcomm := real_inner_comm h (H (u + s))
    change ⟪coupledBlockGrad m μ_f L_f L_B i u, h⟫_ℝ =
      (1 / 2 : ℝ) * (⟪u + s, H h⟫_ℝ + ⟪h, H (u + s)⟫_ℝ)
    have hgd : coupledBlockGrad m μ_f L_f L_B i u = H (u + s) := rfl
    rw [hgd]
    linarith

/-- Fréchet gradient verification for `coupledBlockConj`. -/
theorem hasGradientAt_coupledBlockConj (m : ℕ) (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (y : SeqHilbert) :
    HasGradientAt (coupledBlockConj m μ_f L_f L_B i)
      (coupledBlockConjGrad m μ_f L_f L_B i y) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  set s := coupledBlockShift m μ_f L_f L_B i
  set Hinv := groupConjHessOp m μ_f L_f i
  have hquad := ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (Hinv.hasFDerivAt (x := y))).const_mul
    (1 / 2 : ℝ)
  have hlin : HasFDerivAt (fun z : SeqHilbert ↦ ⟪s, z⟫_ℝ) (innerSL ℝ s) y :=
    (innerSL ℝ s).hasFDerivAt
  convert hquad.sub hlin using 1
  · ext z; rfl
  · ext h
    have hsym := isSymmetric_groupConjHessOp m μ_f L_f i y h
    have hcomm := real_inner_comm h (Hinv y)
    have hgd : coupledBlockConjGrad m μ_f L_f L_B i y = Hinv y - s := rfl
    change ⟪coupledBlockConjGrad m μ_f L_f L_B i y, h⟫_ℝ =
      (1 / 2 : ℝ) * (⟪y, Hinv h⟫_ℝ + ⟪h, Hinv y⟫_ℝ) - ⟪s, h⟫_ℝ
    rw [hgd, inner_sub_left]
    linarith

/-- Every node objective `coupledBlockObj m μ_f L_f L_B i` is `L_f`-smooth and `μ_f`-strongly
convex whenever `0 < μ_f ≤ L_f`. -/
theorem isSmoothStronglyConvex_coupledBlockObj (m : ℕ) {μ_f L_f : ℝ} (L_B : ℝ)
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) (i : Fin (3 * m)) :
    IsSmoothStronglyConvex μ_f L_f (coupledBlockObj m μ_f L_f L_B i) := by
  set s := coupledBlockShift m μ_f L_f L_B i
  set H := groupHessOp m μ_f L_f i
  have hcd : ContDiff ℝ 1 (coupledBlockObj m μ_f L_f L_B i) :=
    contDiff_const.mul ((contDiff_id.add contDiff_const).inner ℝ
      (H.contDiff.comp (contDiff_id.add contDiff_const)))
  refine ⟨hμ, hμL, hcd, fun u₁ u₂ ↦ ?_⟩
  have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_coupledBlockObj m μ_f L_f L_B i u₁)
  have hbreg : bregmanDivergence (coupledBlockObj m μ_f L_f L_B i) u₂ u₁ =
      (1 / 2 : ℝ) * ⟪u₂ - u₁, H (u₂ - u₁)⟫_ℝ := by
    have hsym := isSymmetric_groupHessOp m μ_f L_f i (u₁ + s) (u₂ - u₁)
    have hexp : ⟪u₂ + s, H (u₂ + s)⟫_ℝ - ⟪u₁ + s, H (u₁ + s)⟫_ℝ =
        2 * ⟪H (u₁ + s), u₂ - u₁⟫_ℝ + ⟪u₂ - u₁, H (u₂ - u₁)⟫_ℝ := by
      have heq : u₂ + s = (u₁ + s) + (u₂ - u₁) := by abel
      conv_lhs => rw [heq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hsym,
        real_inner_comm (u₂ - u₁) (H (u₁ + s))]
      ring
    rw [hfd.bregmanDivergence_eq, innerSL_apply_apply]
    change coupledBlockObj m μ_f L_f L_B i u₂ - coupledBlockObj m μ_f L_f L_B i u₁ -
        ⟪H (u₁ + s), u₂ - u₁⟫_ℝ = _
    dsimp only [coupledBlockObj]
    linarith
  rw [hbreg]
  have hb := groupHessOp_inner_bounds m hμ hμL i (u₂ - u₁)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma coupledBlock_gap_eq (m : ℕ) {μ_f L_f : ℝ} (L_B : ℝ)
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) (i : Fin (3 * m)) (u y : SeqHilbert) :
    let u₀ := coupledBlockConjGrad m μ_f L_f L_B i y
    coupledBlockConj m μ_f L_f L_B i y - (⟪y, u⟫_ℝ - coupledBlockObj m μ_f L_f L_B i u) =
      (1 / 2 : ℝ) * ⟪u - u₀, groupHessOp m μ_f L_f i (u - u₀)⟫_ℝ := by
  intro u₀
  have hL : 0 < L_f := hμ.trans_le hμL
  set s := coupledBlockShift m μ_f L_f L_B i
  set H := groupHessOp m μ_f L_f i
  have h0_eq : u₀ + s = groupConjHessOp m μ_f L_f i y := by
    have hd : u₀ = groupConjHessOp m μ_f L_f i y - s := rfl
    rw [hd, sub_add_cancel]
  have hHu₀ : H (u₀ + s) = y := by
    rw [h0_eq]; exact groupHessOp_comp_groupConjHessOp m hμ hL i y
  have hexp : ⟪u + s, H (u + s)⟫_ℝ =
      ⟪u₀ + s, y⟫_ℝ + 2 * ⟪y, u - u₀⟫_ℝ + ⟪u - u₀, H (u - u₀)⟫_ℝ := by
    have hu_eq : u + s = (u₀ + s) + (u - u₀) := by abel
    have hsym := isSymmetric_groupHessOp m μ_f L_f i (u₀ + s) (u - u₀)
    conv_lhs => rw [hu_eq]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hsym, hHu₀,
      real_inner_comm (u - u₀) y]
    ring
  have hconj : coupledBlockConj m μ_f L_f L_B i y =
      (1 / 2 : ℝ) * ⟪y, u₀ + s⟫_ℝ - ⟪s, y⟫_ℝ := by
    change (1 / 2 : ℝ) * ⟪y, groupConjHessOp m μ_f L_f i y⟫_ℝ - ⟪s, y⟫_ℝ = _
    rw [← h0_eq]
  have hobj : coupledBlockObj m μ_f L_f L_B i u = (1 / 2 : ℝ) * ⟪u + s, H (u + s)⟫_ℝ := rfl
  have hlin : ⟪y, u - u₀⟫_ℝ = ⟪y, u⟫_ℝ - (⟪y, u₀ + s⟫_ℝ - ⟪y, s⟫_ℝ) := by
    rw [inner_add_right, inner_sub_right]; ring
  have hc1 := real_inner_comm (u₀ + s) y
  have hc2 := real_inner_comm s y
  rw [hconj, hobj, hexp]
  linarith

/-- Exact Fenchel-Legendre supremum identity for `coupledBlockObj`: `coupledBlockConj` is the
greatest value of `u ↦ ⟪y, u⟫ - coupledBlockObj m μ_f L_f L_B i u`, with equality iff
`u = coupledBlockConjGrad m μ_f L_f L_B i y`. -/
theorem isGreatest_inner_sub_coupledBlockObj (m : ℕ) {μ_f L_f : ℝ} (L_B : ℝ)
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) (i : Fin (3 * m)) (y : SeqHilbert) :
    IsGreatest (Set.range fun u : SeqHilbert ↦ ⟪y, u⟫_ℝ - coupledBlockObj m μ_f L_f L_B i u)
      (coupledBlockConj m μ_f L_f L_B i y) := by
  set u₀ := coupledBlockConjGrad m μ_f L_f L_B i y
  refine ⟨⟨u₀, ?_⟩, ?_⟩
  · have h0 := coupledBlock_gap_eq m L_B hμ hμL i u₀ y
    dsimp only at h0
    change coupledBlockConj m μ_f L_f L_B i y -
        (⟪y, u₀⟫_ℝ - coupledBlockObj m μ_f L_f L_B i u₀) =
      (1 / 2 : ℝ) * ⟪u₀ - u₀, groupHessOp m μ_f L_f i (u₀ - u₀)⟫_ℝ at h0
    rw [sub_self, map_zero, inner_zero_left, mul_zero] at h0
    linarith
  · rintro _ ⟨u, rfl⟩
    have hgap := coupledBlock_gap_eq m L_B hμ hμL i u y
    dsimp only at hgap
    have hb := (groupHessOp_inner_bounds m hμ hμL i (u - u₀)).1
    have : 0 ≤ μ_f * ‖u - u₀‖ ^ 2 := by positivity
    linarith

/-- Equality characterization in Fenchel-Young for `coupledBlockObj`. -/
theorem inner_sub_coupledBlockObj_eq_iff (m : ℕ) {μ_f L_f : ℝ} (L_B : ℝ)
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) (i : Fin (3 * m)) (u y : SeqHilbert) :
    ⟪y, u⟫_ℝ - coupledBlockObj m μ_f L_f L_B i u = coupledBlockConj m μ_f L_f L_B i y ↔
      u = coupledBlockConjGrad m μ_f L_f L_B i y := by
  set u₀ := coupledBlockConjGrad m μ_f L_f L_B i y
  have hgap := coupledBlock_gap_eq m L_B hμ hμL i u y
  dsimp only at hgap
  refine ⟨fun heq ↦ ?_, fun hu ↦ ?_⟩
  · rw [heq, sub_self] at hgap
    have hb := (groupHessOp_inner_bounds m hμ hμL i (u - u₀)).1
    have hnorm0 : ‖u - u₀‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))
  · subst hu
    change coupledBlockConj m μ_f L_f L_B i y -
        (⟪y, u₀⟫_ℝ - coupledBlockObj m μ_f L_f L_B i u₀) =
      (1 / 2 : ℝ) * ⟪u₀ - u₀, groupHessOp m μ_f L_f i (u₀ - u₀)⟫_ℝ at hgap
    rw [sub_self, map_zero, inner_zero_left, mul_zero] at hgap
    linarith

/-- Coupled block constraint scalar weight `b_i`: `√L_B` on `V_1 ∪ V_3`, `√β` on `V_2`. -/
noncomputable def coupledBlockWeight (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m)) : ℝ :=
  if i.val < m then Real.sqrt L_B
  else if i.val < 2 * m then Real.sqrt β
  else Real.sqrt L_B

private lemma coupledBlockWeight_def_aux (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m)) :
    coupledBlockWeight m L_B β i =
      if i.val < m then Real.sqrt L_B
      else if i.val < 2 * m then Real.sqrt β
      else Real.sqrt L_B := rfl

/-- Definitional unfolding of `coupledBlockWeight`. -/
theorem coupledBlockWeight_def (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m)) :
    coupledBlockWeight m L_B β i =
      if i.val < m then Real.sqrt L_B
      else if i.val < 2 * m then Real.sqrt β
      else Real.sqrt L_B :=
  coupledBlockWeight_def_aux m L_B β i

/-- Diagonal linear constraint operator `B_i u = b_i • u` on `SeqHilbert`. -/
noncomputable def coupledBlockConstraintOp (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m)) :
    SeqHilbert →L[ℝ] SeqHilbert :=
  coupledBlockWeight m L_B β i • ContinuousLinearMap.id ℝ SeqHilbert

private lemma coupledBlockConstraintOp_apply_aux (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m))
    (u : SeqHilbert) :
    coupledBlockConstraintOp m L_B β i u = coupledBlockWeight m L_B β i • u := rfl

@[simp, grind =]
theorem coupledBlockConstraintOp_apply (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m)) (u : SeqHilbert) :
    coupledBlockConstraintOp m L_B β i u = coupledBlockWeight m L_B β i • u :=
  coupledBlockConstraintOp_apply_aux m L_B β i u

@[simp, grind =]
theorem coupledBlockConstraintOp_adjoint_apply (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m))
    (z : SeqHilbert) :
    (coupledBlockConstraintOp m L_B β i).adjoint z = coupledBlockWeight m L_B β i • z :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, coupledBlockConstraintOp_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]

/-- Squared operator norm of `coupledBlockConstraintOp` equals `(coupledBlockWeight ... i)^2`. -/
theorem norm_coupledBlockConstraintOp_sq (m : ℕ) (L_B β : ℝ) (i : Fin (3 * m)) :
    ‖coupledBlockConstraintOp m L_B β i‖ ^ 2 = coupledBlockWeight m L_B β i ^ 2 := by
  have h1 : ‖coupledBlockConstraintOp m L_B β i‖ = |coupledBlockWeight m L_B β i| := by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ by
        rw [coupledBlockConstraintOp_apply, norm_smul, Real.norm_eq_abs]) ?_
    have hev := (coupledBlockConstraintOp m L_B β i).le_opNorm (seqBasisVec 0)
    have hn0 : ‖seqBasisVec 0‖ = 1 := by
      have hsq : ‖seqBasisVec 0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, seqBasisVec_def, lp.inner_single_left]
        simp
      nlinarith [norm_nonneg (seqBasisVec 0)]
    rw [coupledBlockConstraintOp_apply, norm_smul, Real.norm_eq_abs, hn0] at hev
    linarith
  rw [h1, sq_abs]

/-- Primal solution `u_i^*(z^*) = ∇ v_i^*(B_i^⊤ z^*)` reconstructed from dual optimizer `z^*`. -/
noncomputable def coupledBlockSol (m : ℕ) (μ_f L_f L_B β : ℝ) (zStar : SeqHilbert)
    (i : Fin (3 * m)) : SeqHilbert :=
  coupledBlockConjGrad m μ_f L_f L_B i (coupledBlockWeight m L_B β i • zStar)

private lemma sum_three_groups {α : Type*} [AddCommMonoid α] (m : ℕ)
    (g : Fin (3 * m) → α) (a₁ a₂ a₃ : α)
    (h₁ : ∀ i : Fin (3 * m), i.val < m → g i = a₁)
    (h₂ : ∀ i : Fin (3 * m), m ≤ i.val → i.val < 2 * m → g i = a₂)
    (h₃ : ∀ i : Fin (3 * m), 2 * m ≤ i.val → g i = a₃) :
    ∑ i : Fin (3 * m), g i = m • a₁ + m • a₂ + m • a₃ := by
  let e₁ : Fin m ↪ Fin (3 * m) := ⟨fun j ↦ ⟨j.val, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let e₂ : Fin m ↪ Fin (3 * m) :=
    ⟨fun j ↦ ⟨m + j.val, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  let e₃ : Fin m ↪ Fin (3 * m) :=
    ⟨fun j ↦ ⟨2 * m + j.val, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have he₁ : ∀ j : Fin m, (e₁ j).val = j.val := fun _ ↦ rfl
  have he₂ : ∀ j : Fin m, (e₂ j).val = m + j.val := fun _ ↦ rfl
  have he₃ : ∀ j : Fin m, (e₃ j).val = 2 * m + j.val := fun _ ↦ rfl
  let S₁ := Finset.univ.map e₁
  let S₂ := Finset.univ.map e₂
  let S₃ := Finset.univ.map e₃
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hi1
    obtain ⟨j₂, _, h2⟩ := Finset.mem_map.mp hi2
    have hval := congr_arg Fin.val h2; rw [he₂, he₁] at hval; omega
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_left.mpr fun i hi1 hi3 ↦ by
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hi1
      obtain ⟨j₃, _, h3⟩ := Finset.mem_map.mp hi3
      have hval := congr_arg Fin.val h3; rw [he₃, he₁] at hval; omega,
     Finset.disjoint_left.mpr fun i hi2 hi3 ↦ by
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hi2
      obtain ⟨j₃, _, h3⟩ := Finset.mem_map.mp hi3
      have hval := congr_arg Fin.val h3; rw [he₃, he₂] at hval; omega⟩
  have hunion : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true,
      S₁, S₂, S₃]
    by_cases hi1 : i.val < m
    · exact Or.inl (Or.inl ⟨⟨i.val, hi1⟩, Fin.ext (he₁ ⟨i.val, hi1⟩)⟩)
    · by_cases hi2 : i.val < 2 * m
      · exact Or.inl (Or.inr ⟨⟨i.val - m, by omega⟩, Fin.ext (by rw [he₂]; dsimp; omega)⟩)
      · exact Or.inr ⟨⟨i.val - 2 * m, by omega⟩, Fin.ext (by rw [he₃]; dsimp; omega)⟩
  rw [← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12,
    Finset.sum_map, Finset.sum_map, Finset.sum_map,
    Finset.sum_congr rfl (fun j _ ↦ h₁ (e₁ j) (by rw [he₁]; exact j.isLt)),
    Finset.sum_congr rfl (fun j _ ↦ h₂ (e₂ j) (by rw [he₂]; omega) (by rw [he₂]; omega)),
    Finset.sum_congr rfl (fun j _ ↦ h₃ (e₃ j) (by rw [he₃]; omega)),
    Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_fin]

/-- Average Gram operator action `(1 / (3m)) ∑_i B_i B_i^⊤ z = ((2 L_B + β) / 3) z`. -/
theorem avgGram_coupledBlockConstraintOp_apply {m : ℕ} (hm : 0 < m) {L_B β : ℝ}
    (hLB : 0 ≤ L_B) (hβ : 0 ≤ β) (z : SeqHilbert) :
    (1 / (3 * (m : ℝ))) •
        ∑ i : Fin (3 * m),
          coupledBlockConstraintOp m L_B β i
            ((coupledBlockConstraintOp m L_B β i).adjoint z) =
      ((2 * L_B + β) / 3) • z := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsB : Real.sqrt L_B * Real.sqrt L_B = L_B := Real.mul_self_sqrt hLB
  have hsβ : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ
  have hsum := sum_three_groups m
    (fun i ↦ coupledBlockConstraintOp m L_B β i
      ((coupledBlockConstraintOp m L_B β i).adjoint z))
    (L_B • z) (β • z) (L_B • z)
    (fun i hi ↦ by
      simp [coupledBlockWeight_def, hi, smul_smul, hsB])
    (fun i hi₁ hi₂ ↦ by
      simp [coupledBlockWeight_def, show ¬ i.val < m by omega, hi₂, smul_smul, hsβ])
    (fun i hi ↦ by
      simp [coupledBlockWeight_def, show ¬ i.val < m by omega, show ¬ i.val < 2 * m by omega,
        smul_smul, hsB])
  rw [hsum]
  ext n
  simp only [← Nat.cast_smul_eq_nsmul ℝ, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hm_ne]
  ring

/-- Primal feasibility `∑_{i=1}^{3m} B_i u_i^*(z^*) = 0` whenever `z^*` satisfies the tridiagonal
stationarity equation `(M + 2 η_u I) z^* = e_0` with `η_u = (2 L_B + β) μ_f / (L_B (L_f - μ_f))`.
-/
theorem sum_coupledBlockConstraintOp_coupledBlockSol (m : ℕ) {μ_f L_f L_B β : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hLB : 0 < L_B) (hβ : 0 ≤ β) {zStar : SeqHilbert}
    (hz : tridiagOp zStar + (2 * ((2 * L_B + β) * μ_f / (L_B * (L_f - μ_f)))) • zStar =
      lp.single 2 0 1) :
    ∑ i : Fin (3 * m),
      coupledBlockConstraintOp m L_B β i (coupledBlockSol m μ_f L_f L_B β zStar i) = 0 := by
  have hLf : 0 < L_f := hμf.trans hμLf
  have hgap : 0 < L_f - μ_f := sub_pos.mpr hμLf
  have hsB : Real.sqrt L_B * Real.sqrt L_B = L_B := Real.mul_self_sqrt hLB.le
  have hsβ : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ
  have hsum := sum_three_groups m
    (fun i ↦ coupledBlockConstraintOp m L_B β i (coupledBlockSol m μ_f L_f L_B β zStar i))
    ((L_B / L_f) • zStar + (L_B * (L_f - μ_f) / (2 * μ_f * L_f)) • M1Op zStar -
      (L_B * (L_f - μ_f) / (2 * μ_f * L_f)) • lp.single 2 0 1)
    ((β / L_f) • zStar)
    ((L_B / L_f) • zStar + (L_B * (L_f - μ_f) / (2 * μ_f * L_f)) • M2Op zStar)
    (fun i hi ↦ by
      simp only [coupledBlockConstraintOp_apply, coupledBlockSol, coupledBlockConjGrad,
        coupledBlockWeight_def, groupConjHessOp, coupledBlockShift, hi, ↓reduceIte, map_smul,
        add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_add, smul_smul]
      ext n
      simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
      split_ifs with hn0
      · linear_combination ((1 / L_f) * zStar n +
          (L_f - μ_f) / (2 * μ_f * L_f) * M1Op zStar n -
          (L_f - μ_f) / (2 * μ_f * L_f)) * hsB
      · linear_combination ((1 / L_f) * zStar n +
          (L_f - μ_f) / (2 * μ_f * L_f) * M1Op zStar n) * hsB)
    (fun i hi₁ hi₂ ↦ by
      simp only [coupledBlockConstraintOp_apply, coupledBlockSol, coupledBlockConjGrad,
        coupledBlockWeight_def, groupConjHessOp, coupledBlockShift, show ¬ i.val < m by omega, hi₂,
        ↓reduceIte, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      congr 1
      linear_combination (1 / L_f) * hsβ)
    (fun i hi ↦ by
      simp only [coupledBlockConstraintOp_apply, coupledBlockSol, coupledBlockConjGrad,
        coupledBlockWeight_def, groupConjHessOp, coupledBlockShift, show ¬ i.val < m by omega,
        show ¬ i.val < 2 * m by omega, ↓reduceIte, sub_zero, map_smul,
        add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add, smul_smul]
      ext n
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((1 / L_f) * zStar n +
        (L_f - μ_f) / (2 * μ_f * L_f) * M2Op zStar n) * hsB)
  rw [hsum]
  ext n
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  have hz_n := congr_arg (fun y : SeqHilbert ↦ y n) hz
  simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, tridiagOp_def, add_apply, lp.coeFn_zero,
    Pi.zero_apply] at hz_n ⊢
  have htr : M1Op zStar n + M2Op zStar n =
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) n -
        2 * ((2 * L_B + β) * μ_f / (L_B * (L_f - μ_f))) * zStar n := by
    linarith
  have hcomb : (m : ℝ) * (L_B / L_f * zStar n +
        L_B * (L_f - μ_f) / (2 * μ_f * L_f) * M1Op zStar n -
        L_B * (L_f - μ_f) / (2 * μ_f * L_f) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) n) +
      (m : ℝ) * (β / L_f * zStar n) +
      (m : ℝ) * (L_B / L_f * zStar n +
        L_B * (L_f - μ_f) / (2 * μ_f * L_f) * M2Op zStar n) =
      (m : ℝ) * ((L_B * (L_f - μ_f) / (2 * μ_f * L_f)) *
        ((M1Op zStar n + M2Op zStar n) - (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) n) +
        ((2 * L_B + β) / L_f) * zStar n) := by ring
  rw [hcomb, htr]
  field_simp [hμf.ne', hLf.ne', hLB.ne', hgap.ne']
  ring

/-- Global constrained optimality of `coupledBlockSol` via Fenchel-Young duality. -/
theorem isMinOn_coupledBlockSol (m : ℕ) {μ_f L_f L_B β : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hLB : 0 < L_B) (hβ : 0 ≤ β) {zStar : SeqHilbert}
    (hz : tridiagOp zStar + (2 * ((2 * L_B + β) * μ_f / (L_B * (L_f - μ_f)))) • zStar =
      lp.single 2 0 1) :
    IsMinOn
      (fun u : Fin (3 * m) → SeqHilbert ↦
        ∑ i : Fin (3 * m), coupledBlockObj m μ_f L_f L_B i (u i))
      {u : Fin (3 * m) → SeqHilbert |
        ∑ i : Fin (3 * m), coupledBlockConstraintOp m L_B β i (u i) = 0}
      (coupledBlockSol m μ_f L_f L_B β zStar) := by
  intro u hu; rw [Set.mem_ofPred_eq] at hu ⊢
  set uStar := coupledBlockSol m μ_f L_f L_B β zStar
  have hfeas := sum_coupledBlockConstraintOp_coupledBlockSol m hμf hμLf hLB hβ hz
  have htight : ∀ i : Fin (3 * m),
      ⟪(coupledBlockConstraintOp m L_B β i).adjoint zStar, uStar i⟫_ℝ -
        coupledBlockObj m μ_f L_f L_B i (uStar i) =
      coupledBlockConj m μ_f L_f L_B i ((coupledBlockConstraintOp m L_B β i).adjoint zStar) :=
    fun i ↦ (inner_sub_coupledBlockObj_eq_iff m L_B hμf hμLf.le i (uStar i)
      ((coupledBlockConstraintOp m L_B β i).adjoint zStar)).mpr (by
        simp [uStar, coupledBlockSol])
  have hle_pt : ∀ i : Fin (3 * m),
      ⟪(coupledBlockConstraintOp m L_B β i).adjoint zStar, u i⟫_ℝ -
        coupledBlockObj m μ_f L_f L_B i (u i) ≤
      ⟪(coupledBlockConstraintOp m L_B β i).adjoint zStar, uStar i⟫_ℝ -
        coupledBlockObj m μ_f L_f L_B i (uStar i) := fun i ↦ by
    rw [htight i]
    exact (isGreatest_inner_sub_coupledBlockObj m L_B hμf hμLf.le i _).2 ⟨u i, rfl⟩
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle_pt i
  have hdu : ∑ i : Fin (3 * m),
      (⟪(coupledBlockConstraintOp m L_B β i).adjoint zStar, u i⟫_ℝ -
        coupledBlockObj m μ_f L_f L_B i (u i)) =
      -(∑ i : Fin (3 * m), coupledBlockObj m μ_f L_f L_B i (u i)) := by
    simp_rw [Finset.sum_sub_distrib, ContinuousLinearMap.adjoint_inner_left, ← inner_sum, hu,
      inner_zero_right, zero_sub]
  have hduStar : ∑ i : Fin (3 * m),
      (⟪(coupledBlockConstraintOp m L_B β i).adjoint zStar, uStar i⟫_ℝ -
        coupledBlockObj m μ_f L_f L_B i (uStar i)) =
      -(∑ i : Fin (3 * m), coupledBlockObj m μ_f L_f L_B i (uStar i)) := by
    dsimp only [uStar]
    simp_rw [Finset.sum_sub_distrib, ContinuousLinearMap.adjoint_inner_left, ← inner_sum, hfeas,
      inner_zero_right, zero_sub]
  rw [hdu, hduStar] at hsum_le; linarith

/-- Geometric tail lower bound at node `0` (`0 < m`): if `u` vanishes on all coordinates `l ≥ s`,
then `‖u - coupledBlockSol ... 0‖^2 ≥ (L_B / (2 * L_f^2)) * ρ^(2 * s + 4)`. -/
theorem norm_sq_coupledBlockSol_ge_of_support_bound {m : ℕ} (hm : 1 ≤ m)
    {μ_f L_f L_B β ρ : ℝ} (hLf : 0 < L_f) (hLB : 0 ≤ L_B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (u : SeqHilbert) {s : ℕ} (hsupp : ∀ l : ℕ, s ≤ l → u l = 0) :
    let hρ : |ρ| < 1 := by rwa [abs_of_pos hρ0]
    (L_B / (2 * L_f ^ 2)) * ρ ^ (2 * s + 4) ≤
      ‖u - coupledBlockSol m μ_f L_f L_B β (geomSeqHilbert ρ hρ) ⟨0, by omega⟩‖ ^ 2 := by
  intro hρ
  have _ := hLf
  set zStar := geomSeqHilbert ρ hρ
  set i0 : Fin (3 * m) := ⟨0, by omega⟩
  have hi0 : i0.val < m := by simp [i0]; omega
  set uStar := coupledBlockSol m μ_f L_f L_B β zStar i0
  set k := s / 2
  have hk1 : s ≤ 2 * k + 1 := by omega
  have hk2 : s ≤ 2 * k + 2 := by omega
  have hsum_pair : uStar (2 * k + 1) + uStar (2 * k + 2) =
      (Real.sqrt L_B / L_f) * (ρ ^ (2 * k + 2) + ρ ^ (2 * k + 3)) := by
    have hne1 : 2 * k + 1 ≠ 0 := by omega
    have hne2 : 2 * k + 2 ≠ 0 := by omega
    have hz1 : zStar (2 * k + 1) = ρ ^ (2 * k + 2) := geomSeqHilbert_apply ρ hρ (2 * k + 1)
    have hz2 : zStar (2 * k + 2) = ρ ^ (2 * k + 3) := geomSeqHilbert_apply ρ hρ (2 * k + 2)
    simp only [uStar, coupledBlockSol, coupledBlockConjGrad, coupledBlockWeight_def,
      groupConjHessOp, coupledBlockShift, hi0, ↓reduceIte, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, M1Op_apply_odd, M1Op_apply_even_succ,
      lp.coeFn_single, Pi.single_apply, hne1, hne2]
    rw [hz1, hz2]
    ring
  have hpair_ge : (Real.sqrt L_B / L_f) * ρ ^ (2 * k + 2) ≤
      uStar (2 * k + 1) + uStar (2 * k + 2) := by
    rw [hsum_pair]
    have : 0 ≤ (Real.sqrt L_B / L_f) * ρ ^ (2 * k + 3) := by positivity
    linarith
  have hcs : (L_B / (2 * L_f ^ 2)) * ρ ^ (4 * k + 4) ≤
      uStar (2 * k + 1) ^ 2 + uStar (2 * k + 2) ^ 2 := by
    have hsq_sum : ((Real.sqrt L_B / L_f) * ρ ^ (2 * k + 2)) ^ 2 ≤
        (uStar (2 * k + 1) + uStar (2 * k + 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpair_ge 2
    have h2ab : (uStar (2 * k + 1) + uStar (2 * k + 2)) ^ 2 ≤
        2 * (uStar (2 * k + 1) ^ 2 + uStar (2 * k + 2) ^ 2) := by
      nlinarith [sq_nonneg (uStar (2 * k + 1) - uStar (2 * k + 2))]
    have hlhs : ((Real.sqrt L_B / L_f) * ρ ^ (2 * k + 2)) ^ 2 =
        (L_B / L_f ^ 2) * ρ ^ (4 * k + 4) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hLB, ← pow_mul, show (2 * k + 2) * 2 = 4 * k + 4 by omega]
    have hdiv2 : (L_B / (2 * L_f ^ 2)) * ρ ^ (4 * k + 4) =
        (1 / 2 : ℝ) * ((L_B / L_f ^ 2) * ρ ^ (4 * k + 4)) := by ring
    linarith
  have hpow_le : ρ ^ (2 * s + 4) ≤ ρ ^ (4 * k + 4) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  have hnorm_tsum : ‖u - uStar‖ ^ 2 = ∑' l : ℕ, (u l - uStar l) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ENNReal).toReal by norm_num) (u - uStar)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h
  have hsumm : Summable fun l : ℕ ↦ (u l - uStar l) ^ 2 := by
    have h := (lp.memℓp (u - uStar)).summable (show 0 < (2 : ENNReal).toReal by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h
  let S : Finset ℕ := {2 * k + 1, 2 * k + 2}
  have htwo : ∑ l ∈ S, (u l - uStar l) ^ 2 =
      uStar (2 * k + 1) ^ 2 + uStar (2 * k + 2) ^ 2 := by
    rw [Finset.sum_pair (by omega), hsupp _ hk1, hsupp _ hk2, zero_sub, zero_sub, neg_sq, neg_sq]
  have hle_norm : uStar (2 * k + 1) ^ 2 + uStar (2 * k + 2) ^ 2 ≤ ‖u - uStar‖ ^ 2 := by
    rw [hnorm_tsum, ← htwo]
    exact hsumm.sum_le_tsum S fun _ _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans (hcs.trans hle_norm)

/-! ### 3. Prefix-Subspace Propagation of `coupledBlockGrad` and `coupledBlockConjGrad` -/

private lemma M1Op_eq_zero_of_odd_prefix {u : SeqHilbert} {s : ℕ}
    (hu : ∀ l, s ≤ l → u l = 0) {l : ℕ} (hl : max s 1 + (1 - (max s 1) % 2) ≤ l) :
    M1Op u l = 0 ∧ M1TailOp u l = 0 := by
  have hl_pos : 1 ≤ l := by omega
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => omega
    | succ k =>
      have hk1 : s ≤ 2 * k + 1 := by omega
      have hk2 : s ≤ 2 * k + 2 := by omega
      rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, M1Op_apply_even_succ, M1TailOp_apply_even_succ,
        hu _ hk1, hu _ hk2, sub_zero]
      exact ⟨rfl, rfl⟩
  · have hk1 : s ≤ 2 * k + 1 := by omega
    have hk2 : s ≤ 2 * k + 2 := by omega
    rw [M1Op_apply_odd, M1TailOp_apply_odd, hu _ hk1, hu _ hk2, sub_zero]
    exact ⟨rfl, rfl⟩

private lemma M2Op_eq_zero_of_even_prefix {u : SeqHilbert} {s : ℕ}
    (hu : ∀ l, s ≤ l → u l = 0) {l : ℕ} (hl : s + s % 2 ≤ l) :
    M2Op u l = 0 := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk0 : s ≤ 2 * k := by omega
    have hk1 : s ≤ 2 * k + 1 := by omega
    rw [show k + k = 2 * k by omega, M2Op_apply_even, hu _ hk0, hu _ hk1, sub_zero]
  · have hk0 : s ≤ 2 * k := by omega
    have hk1 : s ≤ 2 * k + 1 := by omega
    rw [M2Op_apply_odd, hu _ hk0, hu _ hk1, sub_zero]

/-- Prefix-subspace mapping of `coupledBlockGrad` and `coupledBlockConjGrad` across the three node
groups `V_1, V_2, V_3`. -/
theorem coupledBlockGrad_and_conjGrad_mem_prefix {m : ℕ} (μ_f L_f L_B : ℝ) (i : Fin (3 * m))
    (s : ℕ) {u : SeqHilbert} (hu : u ∈ seqPrefixSubspace s) :
    let s' := if i.val < m then max s 1 + (1 - (max s 1) % 2)
      else if i.val < 2 * m then s
      else s + s % 2
    coupledBlockGrad m μ_f L_f L_B i u ∈ seqPrefixSubspace s' ∧
      coupledBlockConjGrad m μ_f L_f L_B i u ∈ seqPrefixSubspace s' := by
  dsimp only
  have hu0 := mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hu
  split_ifs with h1 h2
  · rw [mem_seqPrefixSubspace_iff_eq_zero_of_le, mem_seqPrefixSubspace_iff_eq_zero_of_le]
    have hsh0 : ∀ l, 1 ≤ l → coupledBlockShift m μ_f L_f L_B i l = 0 := fun l hl ↦ by
      have hne : l ≠ 0 := by omega
      simp only [coupledBlockShift, h1, ↓reduceIte, lp.coeFn_single, Pi.single_apply, hne]
    have hus : ∀ l, max s 1 ≤ l → (u + coupledBlockShift m μ_f L_f L_B i) l = 0 := fun l hl ↦ by
      rw [lp.coeFn_add, Pi.add_apply, hu0 l (by omega), hsh0 l (by omega), add_zero]
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hne : l ≠ 0 := by omega
      have hm1 := (M1Op_eq_zero_of_odd_prefix hus (by simpa using hl)).2
      simp only [coupledBlockGrad, groupHessOp, h1, ↓reduceIte, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordZeroOp_apply, hne, hm1, hu0 l (by omega),
        hsh0 l (by omega)]
      ring
    · have hm1 := (M1Op_eq_zero_of_odd_prefix hu0 hl).1
      simp only [coupledBlockConjGrad, groupConjHessOp, h1, ↓reduceIte, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0 l (by omega), hm1, hsh0 l (by omega)]
      ring
  · rw [mem_seqPrefixSubspace_iff_eq_zero_of_le, mem_seqPrefixSubspace_iff_eq_zero_of_le]
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · simp only [coupledBlockGrad, groupHessOp, coupledBlockShift, h1, h2, ↓reduceIte, add_zero,
        smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        hu0 l hl, mul_zero]
    · simp only [coupledBlockConjGrad, groupConjHessOp, coupledBlockShift, h1, h2, ↓reduceIte,
        sub_zero, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, hu0 l hl, mul_zero]
  · rw [mem_seqPrefixSubspace_iff_eq_zero_of_le, mem_seqPrefixSubspace_iff_eq_zero_of_le]
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hm2 := M2Op_eq_zero_of_even_prefix hu0 hl
      simp only [coupledBlockGrad, groupHessOp, coupledBlockShift, h1, h2, ↓reduceIte, add_zero,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu0 l (by omega), hm2]
      ring
    · have hm2 := M2Op_eq_zero_of_even_prefix hu0 hl
      simp only [coupledBlockConjGrad, groupConjHessOp, coupledBlockShift, h1, h2, ↓reduceIte,
        sub_zero, add_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0 l (by omega), hm2]
      ring

end Papers.arxiv_2407_02020
