module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2405_14694.DeBrangesRovnyakSarason
public import Papers.arxiv_2405_14694.OperatorClasses

import TauCeti.Analysis.Fourier.Hardy.Hankel.Classical
import TauCeti.Analysis.InnerProductSpace.Gram.Factor

/-!
# Shift Operator, Adjoint Formula, and Rank-One Defect on $\mathcal{H}(b)$

Formalizes polynomial density, invariance and restriction $T = S|_{\mathcal{H}(b)}$ of the
unilateral shift for non-extreme symbols, cyclicity, analyticity, the exact adjoint formula for
$T^*$, and Proposition 3.2 ($\Delta_T = |a(0)|^{-2} (S^* b \otimes S^* b)$ of rank $1$),
following Sections 1 and 3 of Joshi and Sholapurkar (`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».deBrangesRovnyakShift`: the shift restriction
  $T = S|_{\mathcal{H}(b)} : \mathcal{H}(b) \to_L \mathcal{H}(b)$ for non-extreme $b$.
* `Papers.«arxiv-2405.14694».dense_span_hardyBasis_deBrangesRovnyakSpace`,
  `Papers.«arxiv-2405.14694».isCyclicOperator_deBrangesRovnyakShift`,
  `Papers.«arxiv-2405.14694».isAnalyticOperator_deBrangesRovnyakShift`: polynomial density,
  cyclicity, and analyticity of $T = S|_{\mathcal{H}(b)}$.
* `Papers.«arxiv-2405.14694».mate_deBrangesRovnyakShift`,
  `Papers.«arxiv-2405.14694».adjoint_deBrangesRovnyakShift_apply`: mate formula for $T h$ and
  exact adjoint formula $T^* f = S^* f + (f^+(0)/a(0)) S^* b$.
* `Papers.«arxiv-2405.14694».defectOperator_deBrangesRovnyakShift_apply`,
  `Papers.«arxiv-2405.14694».defectOperator_deBrangesRovnyakShift_sStarB`,
  `Papers.«arxiv-2405.14694».finrank_range_defectOperator_deBrangesRovnyakShift`: Proposition 3.2
  characterizing $\Delta_T = T^* T - I$ as a rank-one operator spanned by $S^* b$.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, lines 233–238):
  - Polynomial density in $\mathcal{H}(b)$: `dense_span_hardyBasis_deBrangesRovnyakSpace`.
  - Shift invariance of $\mathcal{H}(b)$: `hardyShift_mem_deBrangesRovnyakSpace`,
    `deBrangesRovnyakShift`.
* `CH_operators_and_deBR_spaces.tex` (Section 3, Proposition 3.2,
  `\label{p2}`, lines 413–429):
  - `defectOperator_deBrangesRovnyakShift_apply`, `defectOperator_deBrangesRovnyakShift_sStarB`,
    `finrank_range_defectOperator_deBrangesRovnyakShift`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Submodule Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2405_14694

section ShiftAdjointAndProposition32

private lemma star_mul_add_star_mul_eq_one {b a : HInfty} (ha : IsPythagoreanMate b a) :
    star (a : LinfT) * (a : LinfT) + star (b : LinfT) * (b : LinfT) = 1 := by
  rcases ha with ⟨_, _, _, hae⟩; apply Lp.ext
  filter_upwards [Lp.coeFn_add (star (a : LinfT) * (a : LinfT)) (star (b : LinfT) * (b : LinfT)),
    Lp.coeFn_mul (star (a : LinfT)) (a : LinfT), Lp.coeFn_mul (star (b : LinfT)) (b : LinfT),
    Lp.coeFn_star (a : LinfT), Lp.coeFn_star (b : LinfT),
    (Lp.coeFn_one : (1 : LinfT) =ᵐ[μT] 1), hae]
    with t hadd hma hmb hsa hsb h1 ht
  rw [hadd, Pi.add_apply, hma, hmb, Pi.mul_apply, Pi.mul_apply, hsa, hsb, Pi.star_apply,
    Pi.star_apply, h1, Pi.one_apply, RCLike.star_def, Complex.conj_mul', Complex.conj_mul']
  exact_mod_cast ht

private lemma mul_op_comp_mul_op (φ ψ : LinfT) (x : L2T) :
    Lp.multiplicationOperator φ (Lp.multiplicationOperator ψ x) =
      Lp.multiplicationOperator (φ * ψ) x := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator]

private lemma mul_op_one (x : L2T) : Lp.multiplicationOperator (1 : LinfT) x = x := by
  rw [← map_one (algebraMap ℂ LinfT), Lp.multiplicationOperator_algebraMap, one_smul]; rfl

private lemma ae_coe_toeplitz_mul (c : HInfty) (x : H2) :
    ((TauCeti.toeplitz (c : _) x : H2) : L2T) =ᵐ[μT] fun t ↦ (c : LinfT) t * (x : L2T) t := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra c.property]
  filter_upwards [Lp.multiplicationOperator_ae (c : LinfT) (x : L2T)] with t ht
  exact ht.trans (smul_eq_mul _ _)

private lemma ae_mul_star (c : LinfT) (x : L2T) :
    (Lp.multiplicationOperator (star c) x : L2T) =ᵐ[μT] fun t ↦ star (c t) * x t := by
  filter_upwards [Lp.multiplicationOperator_ae (star c) x, Lp.coeFn_star c] with t ht hs
  rw [ht, hs, Pi.star_apply, smul_eq_mul]

private lemma inner_mul_op_left (φ : LinfT) (x y : L2T) :
    ⟪Lp.multiplicationOperator φ x, y⟫_ℂ = ⟪x, Lp.multiplicationOperator (star φ) y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]

private lemma sarason_pair_mem_orthogonal_iff {b a : HInfty} (f fPlus : H2) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus ↔
      Lp.multiplicationOperator (star (b : LinfT)) (f : L2T) -
        Lp.multiplicationOperator (star (a : LinfT)) (fPlus : L2T) ∈
        TauCeti.hardySubmoduleᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, sub_eq_zero,
    TauCeti.adjoint_toeplitz, TauCeti.adjoint_toeplitz,
    TauCeti.toeplitz_apply, TauCeti.toeplitz_apply]; rfl

private lemma toeplitz_commute_hardyShift_pow (a : HInfty) (n : ℕ) :
    TauCeti.toeplitz (a : _) ∘L (TauCeti.hardyShift ^ n) =
      (TauCeti.hardyShift ^ n) ∘L TauCeti.toeplitz (a : _) := by
  have h1 : Commute (TauCeti.toeplitz (a : _)) TauCeti.hardyShift := by
    rw [TauCeti.hardyShift_def]; exact (TauCeti.commute_toeplitz_fourierLp_one_iff _).mpr a.property
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
    congrArg (fun T : H2 →L[ℂ] H2 ↦ T x) (h1.pow_right n).eq

private lemma hardyShift_pow_toeplitz_hardyBasis_zero (a : HInfty) (n : ℕ) :
    (TauCeti.hardyShift ^ n) (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) =
      TauCeti.toeplitz (a : _) (TauCeti.hardyBasis n) := by
  have h := congrArg (fun T : H2 →L[ℂ] H2 ↦ T (TauCeti.hardyBasis 0))
    (toeplitz_commute_hardyShift_pow a n)
  simp only [ContinuousLinearMap.comp_apply, TauCeti.hardyShift_pow_hardyBasis, add_zero] at h
  exact h.symm

private lemma adjoint_toeplitz_commute_hardyBackwardShift (c : HInfty) :
    TauCeti.hardyBackwardShift ∘L ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) ∘L TauCeti.hardyBackwardShift := by
  have hcomm : Commute (TauCeti.toeplitz (c : _)) TauCeti.hardyShift := by
    rw [TauCeti.hardyShift_def]; exact (TauCeti.commute_toeplitz_fourierLp_one_iff _).mpr c.property
  have hadj := congrArg ContinuousLinearMap.adjoint hcomm.eq
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp] at hadj
  rw [TauCeti.hardyBackwardShift_def]; exact hadj

private lemma mate_hardyBackwardShift_apply {b a : HInfty} {f fPlus : H2}
    (hmate : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (TauCeti.hardyBackwardShift f) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
        (TauCeti.hardyBackwardShift fPlus) := by
  have hb_c := congrArg (fun T : H2 →L[ℂ] H2 ↦ T f) (adjoint_toeplitz_commute_hardyBackwardShift b)
  have ha_c := congrArg (fun T : H2 →L[ℂ] H2 ↦ T fPlus)
    (adjoint_toeplitz_commute_hardyBackwardShift a)
  simp only [ContinuousLinearMap.comp_apply] at hb_c ha_c; rw [← hb_c, hmate, ha_c]

/-- `ℋ(b)` is invariant under the backward shift `S^*`, with `(S^* f)^+ = S^* (f^+)`. -/
theorem hardyBackwardShift_mem_deBrangesRovnyakSpace {b a : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (ha : IsPythagoreanMate b a) (f : DeBrangesRovnyakSpace b hb) :
    TauCeti.hardyBackwardShift (f : TauCeti.HardySpace) ∈
      LinearMap.range (defectSqrtOp b).toLinearMap := by
  obtain ⟨fPlus, hmate, -⟩ := (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha (f : H2)).mp f.2
  rw [mem_deBrangesRovnyakSpace_iff_exists_mate hb ha]
  exact ⟨TauCeti.hardyBackwardShift fPlus, mate_hardyBackwardShift_apply hmate,
    fun g hg ↦ adjoint_toeplitz_injective_of_isOuterHardy ha.1
      (hg.symm.trans (mate_hardyBackwardShift_apply hmate))⟩

private lemma hardyBackwardShift_comp_hardyShift :
    TauCeti.hardyBackwardShift ∘L TauCeti.hardyShift = ContinuousLinearMap.id ℂ H2 := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    TauCeti.hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right,
    inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [← map_add, ← map_sub, ← map_smul, TauCeti.norm_hardyShift_apply]

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    TauCeti.HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ =
      TauCeti.hardyBasis 0 := by
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self,
    lp.single_apply]
  cases n with
  | zero => simp
  | succ n => simp

/-- Decomposition `S S^* x + x(0) e_0 = x` for `x ∈ H^2`. -/
theorem hardyShift_comp_hardyBackwardShift_add (x : TauCeti.HardySpace) :
    TauCeti.hardyShift (TauCeti.hardyBackwardShift x) +
      x.diskFunction 0 • TauCeti.hardyBasis 0 = x := by
  apply TauCeti.hardyBasis.repr.injective; ext k
  rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
  cases k with
  | zero =>
    rw [Pi.single_eq_same, mul_one, HilbertBasis.repr_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
    have h0 : ContinuousLinearMap.adjoint TauCeti.hardyShift (TauCeti.hardyBasis 0) = 0 := by
      rw [← TauCeti.hardyBackwardShift_def]; exact TauCeti.hardyBackwardShift_hardyBasis_zero
    rw [h0, inner_zero_left, zero_add, TauCeti.HardySpace.diskFunction_apply_zero,
      TauCeti.hardyBasis_repr, Nat.cast_zero]
  | succ k =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), mul_zero, add_zero,
      HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left]
    have h1 : ContinuousLinearMap.adjoint TauCeti.hardyShift (TauCeti.hardyBasis (k + 1)) =
        TauCeti.hardyBasis k := by
      rw [← TauCeti.hardyBackwardShift_def]; exact TauCeti.hardyBackwardShift_hardyBasis_succ k
    rw [h1, ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr_hardyBackwardShift]

private lemma adjoint_toeplitz_hardyBasis_zero (c : HInfty) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) (TauCeti.hardyBasis 0) =
      starRingEnd ℂ (symbolDiskFun c 0) • TauCeti.hardyBasis 0 := by
  apply TauCeti.hardyBasis.repr.injective; ext k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
    lp.single_apply, HilbertBasis.repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    TauCeti.inner_hardyBasis_toeplitz_hardyBasis, Nat.cast_zero, zero_sub]
  cases k with
  | zero =>
    rw [Pi.single_eq_same, mul_one, Nat.cast_zero, neg_zero]
    congr 1
    rw [symbolDiskFun_def,
      ← TauCeti.HardySpace.inner_reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
        ((TauCeti.toeplitz (c : _)) (TauCeti.hardyBasis 0)),
      reproducingKernel_zero_eq_hardyBasis_zero,
      TauCeti.inner_hardyBasis_toeplitz_hardyBasis, sub_self]
  | succ k =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), mul_zero,
      (TauCeti.mem_hardyMultiplierAlgebra_iff _).mp c.property _ (by omega), map_zero]

private lemma adjoint_toeplitz_hardyShift_apply (c : HInfty) (g : H2) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) (TauCeti.hardyShift g) =
      TauCeti.hardyShift (ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) g) +
        ⟪TauCeti.hardyBackwardShift (TauCeti.toeplitz (c : _) (TauCeti.hardyBasis 0)), g⟫_ℂ •
          TauCeti.hardyBasis 0 := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_left, ← TauCeti.hardyBackwardShift_def]
  have hcomm : TauCeti.toeplitz (c : _) (TauCeti.hardyShift (TauCeti.hardyBackwardShift u)) =
      TauCeti.hardyShift (TauCeti.toeplitz (c : _) (TauCeti.hardyBackwardShift u)) := by
    have hc := congrArg (fun T : H2 →L[ℂ] H2 ↦ T (TauCeti.hardyBackwardShift u))
      (toeplitz_commute_hardyShift_pow c 1)
    simpa only [pow_one, ContinuousLinearMap.comp_apply] using hc
  have hSstarS : TauCeti.hardyBackwardShift
      (TauCeti.hardyShift ((TauCeti.toeplitz (c : _)) (TauCeti.hardyBackwardShift u))) =
      (TauCeti.toeplitz (c : _)) (TauCeti.hardyBackwardShift u) :=
    congrArg (fun T : H2 →L[ℂ] H2 ↦ T _) hardyBackwardShift_comp_hardyShift
  conv_lhs => rw [← hardyShift_comp_hardyBackwardShift_add u]
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    inner_add_left, inner_smul_left]
  rw [hcomm, hSstarS, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right, TauCeti.hardyBackwardShift_def,
    ContinuousLinearMap.adjoint_adjoint,
    ← TauCeti.HardySpace.inner_reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ u,
    reproducingKernel_zero_eq_hardyBasis_zero, inner_conj_symm]
  ring

private lemma mul_op_star_fourierLp_one_fourierBasis_zero :
    Lp.multiplicationOperator (star (fourierLp (T := 1) ∞ 1))
      (fourierBasis (T := 1) (0 : ℤ)) = (TauCeti.negativeHardyBasis 0 : L2T) := by
  have hstar : star (fourierLp (T := 1) ∞ 1) = fourierLp (T := 1) ∞ (-1 : ℤ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (fourierLp (T := 1) ∞ 1),
      coeFn_fourierLp (T := 1) ∞ (1 : ℤ), coeFn_fourierLp (T := 1) ∞ (-1 : ℤ)]
      with t hst hf1 hfm1
    rw [hst, Pi.star_apply, hf1, hfm1, fourier_neg, RCLike.star_def]
  rw [hstar, Lp.multiplicationOperator_apply]
  apply (fourierBasis (T := 1)).repr.injective; ext m
  rw [fourierBasis_repr, TauCeti.fourierCoeff_fourierLp_smul,
    TauCeti.coe_negativeHardyBasis, Nat.cast_zero,
    ← fourierBasis_repr (fourierBasis (T := 1) (0 : ℤ)) (m - -1),
    HilbertBasis.repr_self, HilbertBasis.repr_self, lp.single_apply, lp.single_apply]
  by_cases hm : m = -1
  · subst hm; simp
  · have hm1 : m - -1 ≠ 0 := by omega
    have hm2 : m ≠ -0 - 1 := by omega
    rw [Pi.single_eq_of_ne hm1, Pi.single_eq_of_ne hm2]

/-- For a Pythagorean pair `(b, a)`, `S^* b` lies in `ℋ(b)` with mate `-S^* a`:
`T_{\overline{b}} (S^* (T_b e_0)) = T_{\overline{a}} (-S^* (T_a e_0))`. -/
theorem mate_hardyBackwardShift_symbol {b a : TauCeti.hardyMultiplierAlgebra}
    (ha : IsPythagoreanMate b a) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))
        (TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0))) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
        (-TauCeti.hardyBackwardShift (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0))) := by
  rw [map_neg, ← add_eq_zero_iff_eq_neg]
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inner_zero_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have hterm (c : HInfty) :
      ⟪TauCeti.toeplitz (c : _) u,
        TauCeti.hardyBackwardShift (TauCeti.toeplitz (c : _) (TauCeti.hardyBasis 0))⟫_ℂ =
        ⟪TauCeti.hardyShift (TauCeti.toeplitz (c : _) u),
          TauCeti.toeplitz (c : _) (TauCeti.hardyBasis 0)⟫_ℂ := by
    rw [TauCeti.hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right]
  rw [hterm b, hterm a]
  change ⟪(TauCeti.hardyShift (TauCeti.toeplitz (b : _) u) : L2T),
      (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0) : L2T)⟫_ℂ +
    ⟪(TauCeti.hardyShift (TauCeti.toeplitz (a : _) u) : L2T),
      (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0) : L2T)⟫_ℂ = 0
  rw [TauCeti.coe_hardyShift_apply, TauCeti.coe_hardyShift_apply,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property]
  have hmul (c : HInfty) :
      ⟪fourierLp (T := 1) ∞ 1 • Lp.multiplicationOperator (c : LinfT) (u : L2T),
        Lp.multiplicationOperator (c : LinfT) (TauCeti.hardyBasis 0 : L2T)⟫_ℂ =
      ⟪fourierLp (T := 1) ∞ 1 • (u : L2T),
        Lp.multiplicationOperator (star (c : LinfT) * (c : LinfT))
          (TauCeti.hardyBasis 0 : L2T)⟫_ℂ := by
    simp only [← Lp.multiplicationOperator_apply (fourierLp (T := 1) ∞ 1), mul_op_comp_mul_op]
    rw [mul_comm (fourierLp (T := 1) ∞ 1) (c : LinfT), ← mul_op_comp_mul_op,
      ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator,
      mul_op_comp_mul_op]
  rw [hmul b, hmul a, ← inner_add_right, ← add_apply, ← Lp.multiplicationOperator_add,
    add_comm (star (b : LinfT) * (b : LinfT)), star_mul_add_star_mul_eq_one ha, mul_op_one]
  have he0 : (TauCeti.hardyBasis 0 : L2T) = fourierBasis (T := 1) (0 : ℤ) := by
    rw [TauCeti.coe_hardyBasis, Nat.cast_zero]
  rw [he0, ← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, mul_op_star_fourierLp_one_fourierBasis_zero]
  exact (Submodule.mem_orthogonal _ _).mp (TauCeti.negativeHardyBasis 0).2 (u : L2T) u.2

/-- For a Pythagorean pair `(b, a)`, `S^* b` lies in `ℋ(b)`. -/
theorem hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace {b a : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (ha : IsPythagoreanMate b a) :
    TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)) ∈
      LinearMap.range (defectSqrtOp b).toLinearMap :=
  (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha _).mpr
    ⟨-TauCeti.hardyBackwardShift (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)),
      mate_hardyBackwardShift_symbol ha, fun _ hg ↦
        adjoint_toeplitz_injective_of_isOuterHardy ha.1
          (hg.symm.trans (mate_hardyBackwardShift_symbol ha))⟩

private lemma mate_hardyShift_of_mate {b a : HInfty} (hb : ‖(b : LinfT)‖ ≤ 1)
    (ha : IsPythagoreanMate b a) (h : DeBrangesRovnyakSpace b hb) {hPlus : H2}
    (hh : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (h : H2) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) hPlus) :
    let sStarB_b : DeBrangesRovnyakSpace b hb :=
      ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
        hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb ha⟩
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (TauCeti.hardyShift (h : H2)) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
        (TauCeti.hardyShift hPlus +
          (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0) := by
  have ha0_real : starRingEnd ℂ (symbolDiskFun a 0) = symbolDiskFun a 0 :=
    Complex.conj_eq_iff_im.mpr ha.2.2.1
  have ha0_ne : symbolDiskFun a 0 ≠ 0 := fun h0 ↦ by
    have hre := ha.2.1; rw [h0, Complex.zero_re] at hre; linarith
  have hsStarB_inner :
      ⟪(⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
          hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb ha⟩ :
          DeBrangesRovnyakSpace b hb), h⟫_ℂ =
        ⟪TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)), (h : H2)⟫_ℂ -
          ⟪TauCeti.hardyBackwardShift (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)),
            hPlus⟫_ℂ := by
    rw [inner_deBrangesRovnyakSpace_eq_add_mate hb ha _ h
      (mate_hardyBackwardShift_symbol ha) hh, inner_neg_left, sub_eq_add_neg]
  dsimp only
  rw [map_add, map_smul, adjoint_toeplitz_hardyShift_apply b (h : H2),
    adjoint_toeplitz_hardyShift_apply a hPlus, hh, adjoint_toeplitz_hardyBasis_zero a,
    ha0_real, smul_smul, div_mul_cancel₀ _ ha0_ne, hsStarB_inner, sub_smul]
  abel

/-- `ℋ(b)` is invariant under the forward shift `S` when `b` is non-extreme. -/
theorem hardyShift_mem_deBrangesRovnyakSpace {b : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) (h : DeBrangesRovnyakSpace b hb) :
    TauCeti.hardyShift (h : TauCeti.HardySpace) ∈
      LinearMap.range (defectSqrtOp b).toLinearMap := by
  have ha := pythagoreanMate_spec b hne
  obtain ⟨hPlus, hh, -⟩ := (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha (h : H2)).mp h.2
  rw [mem_deBrangesRovnyakSpace_iff_exists_mate hb ha]
  refine ⟨_, mate_hardyShift_of_mate hb ha h hh, fun _ hg ↦
    adjoint_toeplitz_injective_of_isOuterHardy ha.1
      (hg.symm.trans (mate_hardyShift_of_mate hb ha h hh))⟩

/-- The restriction `T = S|_{ℋ(b)} : ℋ(b) →L[ℂ] ℋ(b)` of the unilateral shift to `ℋ(b)` for a
non-extreme symbol `b`. -/
def deBrangesRovnyakShift (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    DeBrangesRovnyakSpace b hb →L[ℂ] DeBrangesRovnyakSpace b hb :=
  let a := pythagoreanMate b hne
  let ha := pythagoreanMate_spec b hne
  let sStarB_b : DeBrangesRovnyakSpace b hb :=
    ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
      hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb ha⟩
  let C : ℝ := Real.sqrt (1 + (1 + ‖sStarB_b‖ / ‖symbolDiskFun a 0‖) ^ 2)
  LinearMap.mkContinuous
    ({ toFun := fun h ↦
        ⟨TauCeti.hardyShift (h : TauCeti.HardySpace), hardyShift_mem_deBrangesRovnyakSpace hb hne h⟩
       map_add' := fun _ _ ↦ DeBrangesRovnyakSpace.ext (map_add TauCeti.hardyShift _ _)
       map_smul' := fun c _ ↦ DeBrangesRovnyakSpace.ext (map_smul TauCeti.hardyShift c _) } :
      DeBrangesRovnyakSpace b hb →ₗ[ℂ] DeBrangesRovnyakSpace b hb)
    C fun h ↦ by
      obtain ⟨hPlus, hh, -⟩ := (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha (h : H2)).mp h.2
      have ha0_ne : symbolDiskFun a 0 ≠ 0 := fun h0 ↦ by
        have hre := ha.2.1; rw [h0, Complex.zero_re] at hre; linarith
      have hh_norm : ‖(h : H2)‖ ^ 2 + ‖hPlus‖ ^ 2 = ‖h‖ ^ 2 := by
        have hre := congrArg RCLike.re
          (inner_deBrangesRovnyakSpace_eq_add_mate hb ha h h hh hh)
        simp only [inner_self_eq_norm_sq_to_K, map_add, ← RCLike.ofReal_pow,
          RCLike.ofReal_re] at hre
        exact hre.symm
      have h1_le : ‖(h : H2)‖ ≤ ‖h‖ := by
        nlinarith [norm_nonneg (h : H2), norm_nonneg hPlus, norm_nonneg h]
      have h2_le : ‖hPlus‖ ≤ ‖h‖ := by
        nlinarith [norm_nonneg (h : H2), norm_nonneg hPlus, norm_nonneg h]
      let T0h : DeBrangesRovnyakSpace b hb :=
        ⟨TauCeti.hardyShift (h : H2), hardyShift_mem_deBrangesRovnyakSpace hb hne h⟩
      have hT0_norm_sq : ‖T0h‖ ^ 2 =
          ‖TauCeti.hardyShift (h : H2)‖ ^ 2 +
            ‖TauCeti.hardyShift hPlus +
              (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0‖ ^ 2 := by
        have hre := congrArg RCLike.re (inner_deBrangesRovnyakSpace_eq_add_mate hb ha T0h T0h
          (mate_hardyShift_of_mate hb ha h hh) (mate_hardyShift_of_mate hb ha h hh))
        simp only [T0h, inner_self_eq_norm_sq_to_K, map_add, ← RCLike.ofReal_pow,
          RCLike.ofReal_re] at hre
        exact hre
      have hplus_bound :
          ‖TauCeti.hardyShift hPlus +
            (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0‖ ≤
            (1 + ‖sStarB_b‖ / ‖symbolDiskFun a 0‖) * ‖h‖ := by
        calc _ ≤ ‖TauCeti.hardyShift hPlus‖ +
              ‖(⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0‖ := norm_add_le _ _
          _ = ‖hPlus‖ + (‖⟪sStarB_b, h⟫_ℂ‖ / ‖symbolDiskFun a 0‖) * 1 := by
              rw [TauCeti.norm_hardyShift_apply, norm_smul, norm_div,
                TauCeti.hardyBasis.orthonormal.1 0]
          _ ≤ ‖h‖ + (‖sStarB_b‖ * ‖h‖ / ‖symbolDiskFun a 0‖) := by
              rw [mul_one]; gcongr; exact norm_inner_le_norm sStarB_b h
          _ = (1 + ‖sStarB_b‖ / ‖symbolDiskFun a 0‖) * ‖h‖ := by ring
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      change ‖T0h‖ ^ 2 ≤ (C * ‖h‖) ^ 2
      rw [mul_pow, Real.sq_sqrt (by positivity), hT0_norm_sq, TauCeti.norm_hardyShift_apply]
      have hsq1 : ‖(h : H2)‖ ^ 2 ≤ 1 * ‖h‖ ^ 2 := by
        rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) h1_le 2
      have hsq2 : ‖TauCeti.hardyShift hPlus +
          (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0‖ ^ 2 ≤
          ((1 + ‖sStarB_b‖ / ‖symbolDiskFun a 0‖) * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hplus_bound 2
      nlinarith

/-- Coercing `deBrangesRovnyakShift b hb hne f` to `TauCeti.HardySpace` applies
`TauCeti.hardyShift`. -/
@[simp]
theorem coe_deBrangesRovnyakShift_apply (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) (f : DeBrangesRovnyakSpace b hb) :
    (deBrangesRovnyakShift b hb hne f : TauCeti.HardySpace) =
      TauCeti.hardyShift (f : TauCeti.HardySpace) := by
  rw [deBrangesRovnyakShift, LinearMap.mkContinuous_apply]; rfl

/-- Every Fourier monomial `hardyBasis n` lies in `ℋ(b)` when `b` is non-extreme. -/
theorem hardyBasis_mem_deBrangesRovnyakSpace (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) (n : ℕ) :
    TauCeti.hardyBasis n ∈ LinearMap.range (defectSqrtOp b).toLinearMap := by
  have ha := pythagoreanMate_spec b hne
  induction n with
  | zero =>
    rw [mem_deBrangesRovnyakSpace_iff_exists_mate hb ha]
    have ha0_ne : starRingEnd ℂ (symbolDiskFun (pythagoreanMate b hne) 0) ≠ 0 := by
      intro h0; have h0' := congrArg (starRingEnd ℂ) h0
      rw [starRingEnd_self_apply, map_zero] at h0'
      have hre := ha.2.1; rw [h0', Complex.zero_re] at hre; linarith
    have h0_eq : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (TauCeti.hardyBasis 0) =
        ContinuousLinearMap.adjoint
          (TauCeti.toeplitz ((pythagoreanMate b hne : TauCeti.hardyMultiplierAlgebra) : _))
          ((starRingEnd ℂ (symbolDiskFun b 0) /
            starRingEnd ℂ (symbolDiskFun (pythagoreanMate b hne) 0)) • TauCeti.hardyBasis 0) := by
      rw [adjoint_toeplitz_hardyBasis_zero b, map_smul,
        adjoint_toeplitz_hardyBasis_zero (pythagoreanMate b hne),
        smul_smul, div_mul_cancel₀ _ ha0_ne]
    exact ⟨_, h0_eq, fun _ hg ↦
      adjoint_toeplitz_injective_of_isOuterHardy ha.1 (hg.symm.trans h0_eq)⟩
  | succ k ih =>
    have hstep := hardyShift_mem_deBrangesRovnyakSpace hb hne ⟨TauCeti.hardyBasis k, ih⟩
    simpa [TauCeti.hardyShift_hardyBasis] using hstep

private lemma adjoint_toeplitz_hardyBasis_eq_sum (c : HInfty) (m : ℕ) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) (TauCeti.hardyBasis m) =
      ∑ k ∈ Finset.range (m + 1),
        ⟪TauCeti.hardyBasis k,
          ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) (TauCeti.hardyBasis m)⟫_ℂ •
          TauCeti.hardyBasis k := by
  apply TauCeti.hardyBasis.repr.injective; ext j
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  have hterm (k : ℕ) : (TauCeti.hardyBasis.repr
      (⟪TauCeti.hardyBasis k,
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _)) (TauCeti.hardyBasis m)⟫_ℂ •
        TauCeti.hardyBasis k)) j =
      if j = k then ⟪TauCeti.hardyBasis k,
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (c : _))
          (TauCeti.hardyBasis m)⟫_ℂ else 0 := by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply]
    by_cases hjk : j = k <;> simp [hjk]
  simp_rw [hterm]
  by_cases hj : j < m + 1
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right (Ne.symm hkj))
      (fun hmem ↦ (hmem (Finset.mem_range.mpr hj)).elim),
      ite_eq_left rfl, HilbertBasis.repr_apply_apply]
  · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega),
      HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      TauCeti.inner_hardyBasis_toeplitz_hardyBasis,
      (TauCeti.mem_hardyMultiplierAlgebra_iff _).mp c.property _ (by omega), map_zero]

private lemma hardyFlip_comp_neg_eq_mul_fourierLp_one (hMinus : L2T)
    (hhMinus_orth : hMinus ∈ TauCeti.hardySubmoduleᗮ) :
    Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
      (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1)))
      ((TauCeti.hardyFlip ⟨hMinus, hhMinus_orth⟩ : H2) : L2T) =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) hMinus := by
  let ψ : H2 := TauCeti.hardyFlip ⟨hMinus, hhMinus_orth⟩
  have hfc_psi (k : ℕ) :
      fourierCoeff (ψ : L2T) (k : ℤ) = fourierCoeff hMinus (-(k : ℤ) - 1) := by
    rw [← TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr_hardyFlip,
      TauCeti.negativeHardyBasis_repr]
  apply (fourierBasis (T := 1)).repr.injective; ext m
  rw [fourierBasis_repr, fourierBasis_repr,
    Lp.fourierCoeff_compMeasurePreserving_neg, Lp.multiplicationOperator_apply,
    TauCeti.fourierCoeff_fourierLp_smul]
  by_cases hm : 0 ≤ -m
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm
    have hk' : -m = (k : ℤ) := hk
    rw [hk', hfc_psi k]; congr 1; omega
  · rw [TauCeti.HardySpace.fourierCoeff_eq_zero ψ (by omega)]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
    have hk' : m - 1 = (k : ℤ) := hk
    rw [hk', (TauCeti.mem_hardySubmodule_orthogonal_iff hMinus).mp hhMinus_orth k]

/-- Polynomials (finite linear combinations of `hardyBasis n`) are dense in `ℋ(b)` when `b` is
non-extreme. -/
theorem dense_span_hardyBasis_deBrangesRovnyakSpace (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      (⟨TauCeti.hardyBasis n, hardyBasis_mem_deBrangesRovnyakSpace b hb hne n⟩ :
        DeBrangesRovnyakSpace b hb))).topologicalClosure = ⊤ := by
  let P : Submodule ℂ (DeBrangesRovnyakSpace b hb) :=
    Submodule.span ℂ (Set.range fun n : ℕ ↦
      (⟨TauCeti.hardyBasis n, hardyBasis_mem_deBrangesRovnyakSpace b hb hne n⟩ :
        DeBrangesRovnyakSpace b hb))
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]; intro g hg; rw [Submodule.mem_bot]
  have hg_P : g ∈ Pᗮ := by
    change g ∈ P.topologicalClosureᗮ at hg; rwa [← Submodule.orthogonal_closure]
  have ha := pythagoreanMate_spec b hne; let a := pythagoreanMate b hne
  obtain ⟨gPlus, hg_mate, -⟩ := (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha (g : H2)).mp g.2
  have hcomm_adj : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) ∘L
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) ∘L
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) := by
    rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      TauCeti.toeplitz_comp_of_analytic (a : _) (b : _)
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp b.property),
      TauCeti.toeplitz_comp_of_analytic (b : _) (a : _)
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp a.property),
      mul_comm (a : LinfT) (b : LinfT)]
  have hTa_mem (m : ℕ) :
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (TauCeti.hardyBasis m) ∈
        LinearMap.range (defectSqrtOp b).toLinearMap := by
    rw [mem_deBrangesRovnyakSpace_iff_exists_mate hb ha]
    have hcm := congrArg (fun T : H2 →L[ℂ] H2 ↦ T (TauCeti.hardyBasis m)) hcomm_adj
    simp only [ContinuousLinearMap.comp_apply] at hcm
    refine ⟨ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (TauCeti.hardyBasis m),
      hcm, fun _ hq ↦ adjoint_toeplitz_injective_of_isOuterHardy ha.1 (hq.symm.trans hcm)⟩
  have hTa_orth (m : ℕ) :
      ⟪(⟨ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (TauCeti.hardyBasis m),
          hTa_mem m⟩ : DeBrangesRovnyakSpace b hb), g⟫_ℂ = 0 := by
    have hdecomp : (⟨ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (TauCeti.hardyBasis m),
        hTa_mem m⟩ : DeBrangesRovnyakSpace b hb) =
        ∑ k ∈ Finset.range (m + 1),
          ⟪TauCeti.hardyBasis k,
            ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (TauCeti.hardyBasis m)⟫_ℂ •
            (⟨TauCeti.hardyBasis k, hardyBasis_mem_deBrangesRovnyakSpace b hb hne k⟩ :
              DeBrangesRovnyakSpace b hb) := by
      apply DeBrangesRovnyakSpace.ext
      have hcoe := map_sum (coeHardy b hb)
        (fun k ↦ ⟪TauCeti.hardyBasis k,
          ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (TauCeti.hardyBasis m)⟫_ℂ •
          (⟨TauCeti.hardyBasis k, hardyBasis_mem_deBrangesRovnyakSpace b hb hne k⟩ :
            DeBrangesRovnyakSpace b hb)) (Finset.range (m + 1))
      simpa only [coeHardy_apply, map_smul] using
        (adjoint_toeplitz_hardyBasis_eq_sum a m).trans hcoe.symm
    have hmem_P : (⟨ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) (TauCeti.hardyBasis m),
        hTa_mem m⟩ : DeBrangesRovnyakSpace b hb) ∈ P := by
      rw [hdecomp]; exact P.sum_mem fun k _ ↦ P.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    exact (Submodule.mem_orthogonal P g).mp hg_P _ hmem_P
  have hsum_zero : TauCeti.toeplitz (a : _) (g : H2) + TauCeti.toeplitz (b : _) gPlus = 0 := by
    apply TauCeti.hardyBasis.repr.injective; ext m
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
      inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left]
    have hcm := congrArg (fun T : H2 →L[ℂ] H2 ↦ T (TauCeti.hardyBasis m)) hcomm_adj
    simp only [ContinuousLinearMap.comp_apply] at hcm
    have h0 := hTa_orth m
    rw [inner_deBrangesRovnyakSpace_eq_add_mate hb ha _ g hcm hg_mate] at h0; exact h0
  let hMinus : L2T := Lp.multiplicationOperator (star (b : LinfT)) (g : L2T) -
    Lp.multiplicationOperator (star (a : LinfT)) (gPlus : L2T)
  have hhMinus_orth : hMinus ∈ TauCeti.hardySubmoduleᗮ :=
    (sarason_pair_mem_orthogonal_iff (g : H2) gPlus).mp hg_mate
  have hgPlus_eq : (gPlus : L2T) = -Lp.multiplicationOperator (a : LinfT) hMinus := by
    have h0_L2 : Lp.multiplicationOperator (a : LinfT) (g : L2T) +
        Lp.multiplicationOperator (b : LinfT) (gPlus : L2T) = 0 := by
      rw [← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
        ← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
        ← Submodule.coe_add, hsum_zero, Submodule.coe_zero]
    dsimp only [hMinus]
    rw [map_sub, mul_op_comp_mul_op, mul_op_comp_mul_op, mul_comm (a : LinfT) (star (b : LinfT))]
    have hid : Lp.multiplicationOperator (star (b : LinfT) * (a : LinfT)) (g : L2T) +
        Lp.multiplicationOperator (star (b : LinfT) * (b : LinfT)) (gPlus : L2T) = 0 := by
      have h := congrArg (Lp.multiplicationOperator (star (b : LinfT))) h0_L2
      rwa [map_add, map_zero, mul_op_comp_mul_op, mul_op_comp_mul_op] at h
    have h1 : Lp.multiplicationOperator (star (b : LinfT) * (b : LinfT)) (gPlus : L2T) +
        Lp.multiplicationOperator ((a : LinfT) * star (a : LinfT)) (gPlus : L2T) =
        (gPlus : L2T) := by
      rw [← add_apply, ← Lp.multiplicationOperator_add, mul_comm (a : LinfT), add_comm,
        star_mul_add_star_mul_eq_one ha, mul_op_one]
    calc (gPlus : L2T)
        = Lp.multiplicationOperator (star (b : LinfT) * (b : LinfT)) (gPlus : L2T) +
            Lp.multiplicationOperator ((a : LinfT) * star (a : LinfT)) (gPlus : L2T) := h1.symm
      _ = (Lp.multiplicationOperator (star (b : LinfT) * (a : LinfT)) (g : L2T) +
            Lp.multiplicationOperator (star (b : LinfT) * (b : LinfT)) (gPlus : L2T)) +
          (-Lp.multiplicationOperator (star (b : LinfT) * (a : LinfT)) (g : L2T) +
            Lp.multiplicationOperator ((a : LinfT) * star (a : LinfT)) (gPlus : L2T)) := by abel
      _ = 0 + (-Lp.multiplicationOperator (star (b : LinfT) * (a : LinfT)) (g : L2T) +
            Lp.multiplicationOperator ((a : LinfT) * star (a : LinfT)) (gPlus : L2T)) := by rw [hid]
      _ = _ := by abel
  let ψ : H2 := TauCeti.hardyFlip ⟨hMinus, hhMinus_orth⟩
  let φL2 : L2T := star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
    (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))) (ψ : L2T))
  have hφ_mem : φL2 ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro m hm
    have hfc : fourierCoeff (φL2 : UnitAddCircle → ℂ) m =
        fourierCoeff (fun t ↦ star ((Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
          (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))) (ψ : L2T) :
            UnitAddCircle → ℂ) t)) m := by
      unfold fourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
        (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))) (ψ : L2T))]
        with t ht
      change fourier (-m) t • ((star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
        (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))) (ψ : L2T)) :
          L2T) : UnitAddCircle → ℂ) t = _
      rw [ht, Pi.star_apply]
    rw [hfc, TauCeti.fourierCoeff_star, Lp.fourierCoeff_compMeasurePreserving_neg,
      neg_neg, TauCeti.HardySpace.fourierCoeff_eq_zero ψ hm]
    simp
  let φ : H2 := ⟨φL2, hφ_mem⟩
  have hφ_orth (n : ℕ) : ⟪φ, (TauCeti.hardyShift ^ n) (TauCeti.toeplitz (a : _)
      (TauCeti.hardyBasis 0))⟫_ℂ = 0 := by
    rw [hardyShift_pow_toeplitz_hardyBasis_zero]
    have hneg : ⟪(TauCeti.negativeHardyBasis n : L2T), (gPlus : L2T)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
        (TauCeti.negativeHardyBasis n).2 (gPlus : L2T) gPlus.2)
    rw [hgPlus_eq, inner_neg_right, neg_eq_zero] at hneg
    have hshift_φ : ⟪φ, TauCeti.toeplitz (a : _) (TauCeti.hardyBasis n)⟫_ℂ =
        ⟪(TauCeti.negativeHardyBasis n : L2T), Lp.multiplicationOperator (a : LinfT) hMinus⟫_ℂ := by
      change ⟪φL2, (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis n) : L2T)⟫_ℂ = _
      have hφ_eq : φL2 =
          star (Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) hMinus) := by
        dsimp only [φL2]
        rw [hardyFlip_comp_neg_eq_mul_fourierLp_one hMinus hhMinus_orth]
      rw [hφ_eq, TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
        ← ContinuousLinearMap.adjoint_inner_left, Lp.adjoint_multiplicationOperator,
        L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards
        [Lp.multiplicationOperator_ae (star (a : LinfT))
            (star (Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) hMinus)),
          Lp.coeFn_star (a : LinfT),
          Lp.coeFn_star (Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) hMinus),
          Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) hMinus,
          coeFn_fourierLp (T := 1) ∞ (1 : ℤ),
          Lp.multiplicationOperator_ae (a : LinfT) hMinus,
          coeFn_fourierLp (T := 1) 2 (n : ℤ),
          coeFn_fourierLp (T := 1) 2 (-(n : ℤ) - 1)]
        with t hm1 hsa hst hsm hf1 hm2 hfn hfm1
      rw [hm1, smul_eq_mul, hsa, Pi.star_apply, hst, Pi.star_apply,
        hsm, smul_eq_mul, hf1, hm2, smul_eq_mul,
        TauCeti.coe_hardyBasis, TauCeti.coe_negativeHardyBasis, coe_fourierBasis, hfn, hfm1]
      simp only [RCLike.inner_apply, map_mul, RCLike.star_def, starRingEnd_self_apply]
      have hpow : fourier (T := 1) (n : ℤ) t * fourier (T := 1) 1 t =
          fourier (T := 1) (-(-(n : ℤ) - 1)) t := by
        rw [← fourier_add]; congr 1; ring_nf
      have hunit1 : fourier (T := 1) (-(-(n : ℤ) - 1)) t *
          fourier (T := 1) (-(n : ℤ) - 1) t = 1 := by
        rw [← fourier_add]
        have hidx : -(-(n : ℤ) - 1) + (-(n : ℤ) - 1) = 0 := by ring
        rw [hidx, fourier_zero]
      have hunit2 : starRingEnd ℂ (fourier (T := 1) (-(n : ℤ) - 1) t) *
          fourier (T := 1) (-(n : ℤ) - 1) t = 1 := by
        rw [Complex.conj_mul', fourier_apply, Circle.norm_coe]; norm_num
      have hconj : fourier (T := 1) (-(-(n : ℤ) - 1)) t =
          starRingEnd ℂ (fourier (T := 1) (-(n : ℤ) - 1) t) :=
        mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hunit1) (hunit1.trans hunit2.symm)
      linear_combination ((a : LinfT) t * (hMinus : L2T) t) * (hpow.trans hconj)
    rw [hshift_φ, hneg]
  have hφ_zero : φ = 0 := by
    have htop : (⊤ : Submodule ℂ H2) ≤ (innerSL ℂ φ).ker :=
      (TauCeti.isOuterHardy_iff.mp ha.1).2 ▸ Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr <| by rintro _ ⟨n, rfl⟩; exact hφ_orth n) (innerSL ℂ φ).isClosed_ker
    exact inner_self_eq_zero.mp (htop Submodule.mem_top)
  have hψ_zero : ψ = 0 := by
    have hφL2_zero : φL2 = 0 := congrArg Subtype.val hφ_zero
    have hrefl_zero :
        Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
          (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))) (ψ : L2T) = 0 := by
      have := congrArg star hφL2_zero
      simpa only [φL2, star_star, star_zero] using this
    apply Subtype.ext; rw [Submodule.coe_zero]
    have hneg : (fun t : UnitAddCircle ↦ -t) ∘ (fun t ↦ -t) = id := funext neg_neg
    have h2 := congrArg (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
      (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1)))) hrefl_zero
    rw [← Lp.compMeasurePreserving_comp_apply, map_zero] at h2
    simpa only [hneg, Lp.compMeasurePreserving_id_apply] using h2
  have hhMinus_zero : hMinus = 0 :=
    congrArg Subtype.val ((TauCeti.hardyFlip).map_eq_zero_iff.mp hψ_zero)
  have hgPlus_zero : gPlus = 0 := by
    apply Subtype.ext; rw [Submodule.coe_zero, hgPlus_eq, hhMinus_zero, map_zero, neg_zero]
  have hTag_zero : TauCeti.toeplitz (a : _) (g : H2) = 0 := by
    rw [hgPlus_zero, map_zero, add_zero] at hsum_zero
    exact hsum_zero
  apply DeBrangesRovnyakSpace.ext
  rw [coe_deBrangesRovnyakSpace_zero]
  apply (TauCeti.HardySpace.eqOn_diskFunction_zero_iff (g : H2)).mp
  intro w hw
  rw [Pi.zero_apply]
  have h0 : (TauCeti.toeplitz (a : _) (g : H2)).diskFunction w = 0 := by
    rw [hTag_zero, TauCeti.HardySpace.diskFunction_zero]
  rw [TauCeti.diskFunction_toeplitz_apply a.property (g : H2) (mem_ball_zero_iff.mp hw),
    mul_eq_zero] at h0
  exact h0.resolve_left (ha.1.diskFunction_ne_zero hw)

/-- The shift `T = S|_{ℋ(b)}` is cyclic when `b` is non-extreme (with cyclic vector `e_0`). -/
theorem isCyclicOperator_deBrangesRovnyakShift (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    IsCyclicOperator (deBrangesRovnyakShift b hb hne) := by
  let e0 : DeBrangesRovnyakSpace b hb :=
    ⟨TauCeti.hardyBasis 0, hardyBasis_mem_deBrangesRovnyakSpace b hb hne 0⟩
  refine ⟨e0, ?_⟩
  have hpow (n : ℕ) : ((deBrangesRovnyakShift b hb hne) ^ n) e0 =
      ⟨TauCeti.hardyBasis n, hardyBasis_mem_deBrangesRovnyakSpace b hb hne n⟩ := by
    induction n with
    | zero => rfl
    | succ k ih =>
      apply DeBrangesRovnyakSpace.ext; rw [pow_succ']
      change (deBrangesRovnyakShift b hb hne (((deBrangesRovnyakShift b hb hne) ^ k) e0) : H2) = _
      rw [coe_deBrangesRovnyakShift_apply, ih, TauCeti.hardyShift_hardyBasis]
  have hrange : (Set.range fun n : ℕ ↦ ((deBrangesRovnyakShift b hb hne) ^ n) e0) =
      Set.range fun n : ℕ ↦
        (⟨TauCeti.hardyBasis n, hardyBasis_mem_deBrangesRovnyakSpace b hb hne n⟩ :
          DeBrangesRovnyakSpace b hb) := by ext x; simp [hpow]
  rw [hrange]; exact dense_span_hardyBasis_deBrangesRovnyakSpace b hb hne

/-- The shift `T = S|_{ℋ(b)}` is analytic (`⋂_{n ≥ 0} T^n ℋ(b) = {0}`). -/
theorem isAnalyticOperator_deBrangesRovnyakShift (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    IsAnalyticOperator (deBrangesRovnyakShift b hb hne) := by
  intro x hx; apply DeBrangesRovnyakSpace.ext
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [coe_deBrangesRovnyakSpace_zero, map_zero, lp.coeFn_zero, Pi.zero_apply,
    TauCeti.hardyBasis_repr]
  obtain ⟨y, hy⟩ := hx (n + 1)
  have hpow (k : ℕ) (z : DeBrangesRovnyakSpace b hb) :
      (((deBrangesRovnyakShift b hb hne) ^ k) z : H2) = (TauCeti.hardyShift ^ k) (z : H2) := by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change (deBrangesRovnyakShift b hb hne (((deBrangesRovnyakShift b hb hne) ^ m) z) : H2) =
        TauCeti.hardyShift ((TauCeti.hardyShift ^ m) (z : H2))
      rw [coe_deBrangesRovnyakShift_apply, ih]
  have hcoe : (x : H2) = (TauCeti.hardyShift ^ (n + 1)) (y : H2) := by
    have hy' : (((deBrangesRovnyakShift b hb hne) ^ (n + 1)) y : H2) = (x : H2) :=
      congrArg (fun u : DeBrangesRovnyakSpace b hb ↦ (u : H2)) hy
    exact hy'.symm.trans (hpow (n + 1) y)
  rw [hcoe, TauCeti.hardyShift_pow, TauCeti.coe_toeplitz_fourierLp_natCast_apply,
    TauCeti.fourierCoeff_fourierLp_smul]
  exact TauCeti.HardySpace.fourierCoeff_eq_zero (y : H2) (by omega)

/-- Mate formula for the shift `T = S|_{ℋ(b)}`:
`(T h)^+ = S h^+ + (⟪S^* b, h⟫_b / a(0)) e_0`. -/
theorem mate_deBrangesRovnyakShift (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) (h : DeBrangesRovnyakSpace b hb) {hPlus : TauCeti.HardySpace}
    (hh : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (h : TauCeti.HardySpace) =
      ContinuousLinearMap.adjoint
        (TauCeti.toeplitz ((pythagoreanMate b hne : TauCeti.hardyMultiplierAlgebra) : _)) hPlus) :
    let a := pythagoreanMate b hne
    let sStarB_b : DeBrangesRovnyakSpace b hb :=
      ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
        hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb (pythagoreanMate_spec b hne)⟩
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))
        (deBrangesRovnyakShift b hb hne h : TauCeti.HardySpace) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))
        (TauCeti.hardyShift hPlus +
          (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0) := by
  dsimp only; rw [coe_deBrangesRovnyakShift_apply]
  exact mate_hardyShift_of_mate hb (pythagoreanMate_spec b hne) h hh

/-- Exact formula for the adjoint `T^*` of `T = S|_{ℋ(b)}`:
`T^* f = S^* f + (f^+(0) / a(0)) S^* b`. -/
theorem adjoint_deBrangesRovnyakShift_apply (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) (f : DeBrangesRovnyakSpace b hb) {fPlus : TauCeti.HardySpace}
    (hf : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (f : TauCeti.HardySpace) =
      ContinuousLinearMap.adjoint
        (TauCeti.toeplitz ((pythagoreanMate b hne : TauCeti.hardyMultiplierAlgebra) : _)) fPlus) :
    ((ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne) f :
      DeBrangesRovnyakSpace b hb) : TauCeti.HardySpace) =
      TauCeti.hardyBackwardShift (f : TauCeti.HardySpace) +
        (fPlus.diskFunction 0 / symbolDiskFun (pythagoreanMate b hne) 0) •
          TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)) := by
  let a := pythagoreanMate b hne; have ha := pythagoreanMate_spec b hne
  let sStarB_b : DeBrangesRovnyakSpace b hb :=
    ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
      hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb ha⟩
  let sStarf_b : DeBrangesRovnyakSpace b hb :=
    ⟨TauCeti.hardyBackwardShift (f : H2), hardyBackwardShift_mem_deBrangesRovnyakSpace hb ha f⟩
  have h_adj : ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne) f =
      sStarf_b + (fPlus.diskFunction 0 / symbolDiskFun a 0) • sStarB_b := by
    refine ext_inner_left ℂ fun h ↦ ?_
    obtain ⟨hPlus, hh, -⟩ := (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha (h : H2)).mp h.2
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, inner_smul_right,
      inner_deBrangesRovnyakSpace_eq_add_mate hb ha (deBrangesRovnyakShift b hb hne h) f
        (mate_deBrangesRovnyakShift b hb hne h hh) hf,
      inner_deBrangesRovnyakSpace_eq_add_mate hb ha h sStarf_b hh
        (mate_hardyBackwardShift_apply hf)]
    change ⟪TauCeti.hardyShift (h : H2), (f : H2)⟫_ℂ +
      ⟪TauCeti.hardyShift hPlus +
        (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0, fPlus⟫_ℂ =
      ⟪(h : H2), TauCeti.hardyBackwardShift (f : H2)⟫_ℂ +
        ⟪hPlus, TauCeti.hardyBackwardShift fPlus⟫_ℂ +
        (fPlus.diskFunction 0 / symbolDiskFun a 0) * ⟪h, sStarB_b⟫_ℂ
    rw [inner_add_left, inner_smul_left, TauCeti.hardyBackwardShift_def,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    have he0_inner : ⟪TauCeti.hardyBasis 0, fPlus⟫_ℂ = fPlus.diskFunction 0 := by
      rw [← reproducingKernel_zero_eq_hardyBasis_zero, TauCeti.HardySpace.inner_reproducingKernel]
    have ha0_star : starRingEnd ℂ (symbolDiskFun a 0) = symbolDiskFun a 0 :=
      Complex.conj_eq_iff_im.mpr ha.2.2.1
    rw [he0_inner, map_div₀, ha0_star, inner_conj_symm]; ring
  rw [h_adj, coe_deBrangesRovnyakSpace_add, coe_deBrangesRovnyakSpace_smul]

/-- **Proposition 3.2 (formula for `\Delta_T`)**: for `T = S|_{ℋ(b)}` with Pythagorean pair
`(b, a)`, `Δ_T h = (|a(0)|^{-2} ⟪S^* b, h⟫_b) S^* b` for every `h ∈ ℋ(b)`. -/
theorem defectOperator_deBrangesRovnyakShift_apply (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) (h : DeBrangesRovnyakSpace b hb) :
    let a := pythagoreanMate b hne
    let sStarB_b : DeBrangesRovnyakSpace b hb :=
      ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
        hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb (pythagoreanMate_spec b hne)⟩
    defectOperator (deBrangesRovnyakShift b hb hne) h =
      (((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ⟪sStarB_b, h⟫_ℂ) • sStarB_b := by
  dsimp only
  let a := pythagoreanMate b hne; have ha := pythagoreanMate_spec b hne
  let sStarB_b : DeBrangesRovnyakSpace b hb :=
    ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
      hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb ha⟩
  obtain ⟨hPlus, hh, -⟩ := (mem_deBrangesRovnyakSpace_iff_exists_mate hb ha (h : H2)).mp h.2
  rw [defectOperator_def, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sub_eq_add_neg]
  apply DeBrangesRovnyakSpace.ext
  rw [coe_deBrangesRovnyakSpace_add, coe_deBrangesRovnyakSpace_smul]
  change ((ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne)
      (deBrangesRovnyakShift b hb hne h) : DeBrangesRovnyakSpace b hb) : H2) + -(h : H2) =
    (((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ⟪sStarB_b, h⟫_ℂ) • (sStarB_b : H2)
  rw [← sub_eq_add_neg,
    adjoint_deBrangesRovnyakShift_apply b hb hne (deBrangesRovnyakShift b hb hne h)
      (mate_deBrangesRovnyakShift b hb hne h hh), coe_deBrangesRovnyakShift_apply]
  have hSstarS : TauCeti.hardyBackwardShift (TauCeti.hardyShift (h : H2)) = (h : H2) :=
    congrArg (fun T : H2 →L[ℂ] H2 ↦ T (h : H2)) hardyBackwardShift_comp_hardyShift
  have hf0 : (TauCeti.hardyShift hPlus +
      (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) • TauCeti.hardyBasis 0).diskFunction 0 =
      ⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0 := by
    rw [TauCeti.HardySpace.diskFunction_add _ _ (by norm_num),
      TauCeti.diskFunction_hardyShift _ (by norm_num), zero_mul, zero_add,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one]
  rw [hSstarS, hf0, add_sub_cancel_left]
  have ha0_eq : symbolDiskFun a 0 = (‖symbolDiskFun a 0‖ : ℂ) := by
    have h1 : symbolDiskFun a 0 = ((symbolDiskFun a 0).re : ℂ) := Complex.ext rfl ha.2.2.1
    rw [h1, Complex.norm_real, Real.norm_of_nonneg ha.2.1.le]
  have hpow2 : (((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ⟪sStarB_b, h⟫_ℂ) =
      (⟪sStarB_b, h⟫_ℂ / symbolDiskFun a 0) / symbolDiskFun a 0 := by
    conv_rhs => rw [ha0_eq]
    rw [zpow_neg, zpow_two, Complex.ofReal_inv, Complex.ofReal_mul]; ring
  rw [hpow2]

/-- Action of `Δ_T` on `S^* b`:
`Δ_T (S^* b) = (|a(0)|^{-2} ‖S^* b‖_b^2) S^* b`. -/
theorem defectOperator_deBrangesRovnyakShift_sStarB (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    let a := pythagoreanMate b hne
    let sStarB_b : DeBrangesRovnyakSpace b hb :=
      ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
        hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb (pythagoreanMate_spec b hne)⟩
    defectOperator (deBrangesRovnyakShift b hb hne) sStarB_b =
      ((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) * ‖sStarB_b‖ ^ 2 : ℝ) : ℂ) • sStarB_b := by
  dsimp only
  rw [defectOperator_deBrangesRovnyakShift_apply b hb hne _, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **Proposition 3.2 (rank of `\Delta_T`)**: when `S^* b ≠ 0`, the defect operator
`Δ_T = T^* T - I` of `T = S|_{ℋ(b)}` has rank `1`. -/
theorem finrank_range_defectOperator_deBrangesRovnyakShift (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b)
    (hsb : (⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
        hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb
          (pythagoreanMate_spec b hne)⟩ : DeBrangesRovnyakSpace b hb) ≠ 0) :
    Module.finrank ℂ
      (LinearMap.range (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap) = 1 := by
  let a := pythagoreanMate b hne; have ha := pythagoreanMate_spec b hne
  let sStarB_b : DeBrangesRovnyakSpace b hb :=
    ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
      hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb ha⟩
  have hrange_eq :
      LinearMap.range (defectOperator (deBrangesRovnyakShift b hb hne)).toLinearMap =
        Submodule.span ℂ {sStarB_b} := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      rw [ContinuousLinearMap.coe_coe, defectOperator_deBrangesRovnyakShift_apply b hb hne h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton sStarB_b))
    · rw [Submodule.span_singleton_le_iff_mem]
      let c : ℝ := ‖symbolDiskFun a 0‖ ^ (-2 : ℤ) * ‖sStarB_b‖ ^ 2
      have ha0_pos : 0 < ‖symbolDiskFun a 0‖ :=
        lt_of_lt_of_le (abs_pos.mpr ha.2.1.ne') (Complex.abs_re_le_norm _)
      have hsb_pos : 0 < ‖sStarB_b‖ := norm_pos_iff.mpr hsb
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      refine ⟨(c : ℂ)⁻¹ • sStarB_b, ?_⟩
      rw [ContinuousLinearMap.coe_coe, (defectOperator (deBrangesRovnyakShift b hb hne)).map_smul,
        defectOperator_deBrangesRovnyakShift_sStarB, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rw [hrange_eq]; exact finrank_span_singleton hsb

end ShiftAdjointAndProposition32

end Papers.arxiv_2405_14694
