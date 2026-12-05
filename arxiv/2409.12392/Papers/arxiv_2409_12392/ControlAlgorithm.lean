/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui
   Zhang, "Distributed Optimization Algorithm with Superlinear Convergence Rate",
   arXiv:2409.12392, https://arxiv.org/abs/2409.12392, DOI:
   https://doi.org/10.1007/s11432-025-4848-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2409_12392.PenaltyObjective

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Optimal Control Algorithms (DOBOC and DOBOC-K) for Distributed Optimization

This module formalizes Section III of Xu–Guo–Lu–Zhang (`arxiv-2409.12392`),
together with compiling counterexamples certifying the localized errata in Sections II and III:

1. **Section II errata disproofs**: refutation of the unguarded diagonal zero-entry equivalence on
   any loopless simple graph with positive diagonal weights, and a concrete two-agent refutation of
   the literal sum/gradient placement in equation `\eqref{traditionl method}`.
2. **Discrete Pontryagin maximum principle and FBDEs (`Optimization.ocpCostate`)**: backward
   costate recursion and uniqueness, first-order Pontryagin necessity for local minimizers of
   `Optimization.ocpCost`, global optimality sufficiency under convexity of `F` and positivity of
   `R`, explicit optimal control law, and the noncausal optimal state equation.
3. **First-order Taylor control law (`Optimization.taylorControlLaw`)**: exact equivalence with the
   repaired backward operator recursion, a compiling counterexample refuting the printed minus sign
   in line 210, and recovery of the centralized Newton step at the terminal stage when `R = 0`.
4. **DOBOC and DOBOC-`K` algorithms (`dobocDir`, `dobocStep`, `dobocIter`, `dobocKStep`,
   `dobocKIter`)**: penalty-calculus bridges, distributed closed-neighborhood updates over
   consensus weight matrices, geometric operator-sum and inverse-Hessian representations, recovery
   of decentralized gradient descent, and convergence of `dobocDir` to the Newton direction.

## Main declarations

* `not_forall_zero_iff_notMem_neighborSet_of_diag_pos`,
  `Optimization.exists_dgdStep_ne_paperSumFormula`.
* `Optimization.ocpCostate`, `Optimization.ocpCostate_terminal`, `Optimization.ocpCostate_pred`,
  `Optimization.eq_ocpCostate_of_backward`,
  `Optimization.ocpCost_pontryagin_eq_zero_of_isLocalMin`,
  `Optimization.isMinOn_ocpCost_of_pontryagin`,
  `Optimization.pontryagin_equil_iff_control_eq`,
  `Optimization.ocpState_succ_eq_sub_sum_of_equil`.
* `Optimization.taylorControlLaw`, `Optimization.forall_eq_taylorControlLaw_iff_recursion`,
  `Optimization.exists_taylorControlLaw_ne_paperMinusFormula`,
  `Optimization.terminal_taylorStep_zero_reg_eq_newtonStep`.
* `Optimization.dobocDir`, `Optimization.dobocStep`, `Optimization.dobocIter`,
  `Optimization.dobocKStep`, `Optimization.dobocKIter`, `Optimization.dobocKIter_eq_iterate`,
  `Optimization.dobocDir_zero_eq_penaltyGrad`, `Optimization.dobocDir_succ_eq_penaltyHess`,
  `Optimization.dobocDir_zero_apply_of_isConsensusWeight`,
  `Optimization.dobocDir_succ_apply_of_isConsensusWeight`,
  `Optimization.dobocDir_pos_apply_of_isConsensusWeight`, `Optimization.dobocIter_succ_apply`.
* `Optimization.dobocDir_eq_sum_pow`, `Optimization.dobocDir_eq_sum_pow_penaltyObj`,
  `Optimization.dobocDir_eq_one_sub_pow_inv`,
  `Optimization.dobocDir_eq_one_sub_pow_inv_penaltyObj`,
  `Optimization.dobocStep_zero_eq_dgdStep`, `Optimization.tendsto_dobocDir_newtonStep`,
  `Optimization.tendsto_dobocDir_newtonStep_penaltyObj`,
  `Optimization.dobocKStep_one_apply_of_isConsensusWeight`,
  `Optimization.dobocKStep_apply_of_two_le_of_isConsensusWeight`,
  `Optimization.dobocKStep_one_eq_dgdStep`,
  `Optimization.dobocKStep_eq_sub_one_sub_pow_inv_penaltyObj`.

## Source correspondence

From `Superlinear_optimization_based_on_optimal_control.tex`:
* Section `\label{s2}` errata disproofs (lines 118, 132):
  `not_forall_zero_iff_notMem_neighborSet_of_diag_pos`,
  `Optimization.exists_dgdStep_ne_paperSumFormula`.
* Equations `\label{backward}`, `\label{iteration relation}`
  (lines 184–193): `Optimization.ocpCostate`, `Optimization.ocpCostate_terminal`,
  `Optimization.ocpCostate_pred`, `Optimization.eq_ocpCostate_of_backward`,
  `Optimization.ocpCost_pontryagin_eq_zero_of_isLocalMin`,
  `Optimization.isMinOn_ocpCost_of_pontryagin`, `Optimization.pontryagin_equil_iff_control_eq`,
  `Optimization.ocpState_succ_eq_sub_sum_of_equil`.
* Equation `\label{tl}`, Lemma `\label{Lm2}`, and Remark 2
  (lines 201–241): `Optimization.taylorControlLaw`,
  `Optimization.forall_eq_taylorControlLaw_iff_recursion`,
  `Optimization.exists_taylorControlLaw_ne_paperMinusFormula`,
  `Optimization.terminal_taylorStep_zero_reg_eq_newtonStep`.
* Equations `\label{itewithhatgkm}`, Lemma 2, and Algorithm
  `\label{alg1}` (lines 244–292): `Optimization.dobocDir`, `Optimization.dobocStep`,
  `Optimization.dobocIter`, `Optimization.dobocDir_zero_eq_penaltyGrad`,
  `Optimization.dobocDir_succ_eq_penaltyHess`,
  `Optimization.dobocDir_zero_apply_of_isConsensusWeight`,
  `Optimization.dobocDir_succ_apply_of_isConsensusWeight`, `Optimization.dobocIter_succ_apply`.
* Remark 3 and equation `\label{hsf}` (lines 263–271): `Optimization.dobocDir_eq_sum_pow`,
  `Optimization.dobocDir_eq_sum_pow_penaltyObj`, `Optimization.dobocDir_eq_one_sub_pow_inv`,
  `Optimization.dobocDir_eq_one_sub_pow_inv_penaltyObj`, `Optimization.dobocStep_zero_eq_dgdStep`,
  `Optimization.tendsto_dobocDir_newtonStep`.
* Lemma 3 and Algorithm `\label{alg2}` (lines 295–326): `Optimization.dobocKStep`,
  `Optimization.dobocKIter`, `Optimization.dobocKIter_eq_iterate`,
  `Optimization.dobocKStep_one_apply_of_isConsensusWeight`,
  `Optimization.dobocKStep_apply_of_two_le_of_isConsensusWeight`,
  `Optimization.dobocKIter_succ_apply`, `Optimization.dobocKStep_one_eq_dgdStep`,
  `Optimization.dobocKStep_eq_sub_one_sub_pow_inv_penaltyObj`.

## Formalization Notes

1. **Section II, line 118**: `not_forall_zero_iff_notMem_neighborSet_of_diag_pos`
   proves that no matrix `W` with positive diagonal entries on a nonempty `SimpleGraph (Fin n)` can
   satisfy `∀ i j, (W i j = 0 ↔ j ∉ G.neighborSet i)`, justifying the `j ≠ i` guard in
   `IsConsensusWeight`.
2. **Section II, equation `\eqref{traditionl method}` (line 132)**:
   `Optimization.exists_dgdStep_ne_paperSumFormula` exhibits a two-agent consensus network where
   `dgdStep` differs from the literal sum `∑ j ∈ insert 0 (G.neighborFinset 0), (W 0 j • x j -
   lam • ∇ f_0 (x j))`.
3. **Section III, Lemma `\label{Lm2}` (line 210)**: substituting `x_t = x_{t-1} + g_{t-1}` into the
   Taylor control law `\eqref{tl}` produces a `+` sign before
   `(∇² h(x_t) + λ⁻¹ (I - Z)) g_t` rather than the printed `-` sign. Both the repaired equivalence
   `Optimization.forall_eq_taylorControlLaw_iff_recursion` and the scalar counterexample
   `Optimization.exists_taylorControlLaw_ne_paperMinusFormula` (`-3 ≠ -4`) are proved here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_12392

open PaperLib PaperLib.Optimization.FirstOrder

open Filter Finset Matrix Topology
open scoped InnerProductSpace

/-! ### Section II Errata Disproofs -/


/-- On any nonempty vertex set `Fin n`, a matrix `W` with strictly positive diagonal entries cannot
satisfy `W i j = 0 ↔ j ∉ G.neighborSet i` for all `i, j`, because `0 ∉ G.neighborSet 0` in the
loopless graph `G`. -/
theorem not_forall_zero_iff_notMem_neighborSet_of_diag_pos {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i, 0 < W i i) :
    ¬ ∀ i j, (W i j = 0 ↔ j ∉ G.neighborSet i) := by
  intro hall
  have hnot : (0 : Fin n) ∉ G.neighborSet 0 := by
    rw [SimpleGraph.mem_neighborSet]
    exact G.loopless.irrefl 0
  exact (hpos 0).ne' ((hall 0 0).mpr hnot)


namespace Optimization


section SectionIIErratum2

/-- Concrete two-agent witness on the complete graph `⊤ : SimpleGraph (Fin 2)` over
`EuclideanSpace ℝ (Fin 1)` with `W = [[1/2, 1/2], [1/2, 1/2]]`, `f 0 y = (y 0) ^ 2`,
`f 1 y = 2 * (y 0) ^ 2`, and `lam = 1`, where `dgdStep` disagrees with the literal sum
`∑ j ∈ insert 0 (G.neighborFinset 0), (W 0 j • xOff j - 1 • gradient (f 0) (xOff j))`. -/
theorem exists_dgdStep_ne_paperSumFormula :
    let G : SimpleGraph (Fin 2) := ⊤
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xOff : MultiAgentSpace 2 1),
      IsConsensusWeight G W ∧ (∀ i, Differentiable ℝ (f i)) ∧
        dgdStep f W 1 xOff 0 ≠
          ∑ j ∈ insert 0 (G.neighborFinset 0),
            (W 0 j • xOff j - (1 : ℝ) • gradient (f 0) (xOff j)) := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i y ↦ if i = 0 then (y 0) ^ 2 else 2 * (y 0) ^ 2
  set xOff : MultiAgentSpace 2 1 :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else 2
  have hGW : IsConsensusWeight G W := by
    rw [isConsensusWeight_iff]
    refine ⟨by ext i j; simp [W], ?_, fun _ ↦ by norm_num [W], fun i j hij ↦
      ⟨fun h0 ↦ absurd h0 (by norm_num [W]),
       fun hnot ↦ absurd ((SimpleGraph.mem_neighborSet G i j).mpr hij.symm) hnot⟩⟩
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num [W], fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [W, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [W, Fin.sum_univ_two]
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (f i) := fun i y ↦ by
    have hproj : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) y :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
    fin_cases i
    · simpa [f, pow_two] using hproj.fun_mul hproj
    · simpa [f, pow_two] using (hproj.fun_mul hproj).const_mul (2 : ℝ)
  refine ⟨W, f, xOff, hGW, hdiff, ?_⟩
  have hgrad0 : ∀ y : EuclideanSpace ℝ (Fin 1), gradient (f 0) y 0 = 2 * y 0 := fun y ↦ by
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) y :=
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hmul : HasFDerivAt (f 0)
        (y 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0 +
          y 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) y := by
      simpa only [f, ↓reduceIte, pow_two] using hp.fun_mul hp
    have hg : HasGradientAt (f 0) (WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * y 0) y := by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      refine hmul.congr_fderiv ?_
      ext v
      simp [PiLp.inner_apply, PiLp.proj_apply]
      ring
    simp [hg.gradient]
  intro heq
  have heq0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  rw [dgdStep_apply_of_isConsensusWeight hGW one_ne_zero (fun i ↦ hdiff i (xOff i)) 0] at heq0
  have hnb : insert (0 : Fin 2) (G.neighborFinset 0) = Finset.univ := by
    ext j; fin_cases j <;> simp [G]
  rw [hnb, Fin.sum_univ_two, Fin.sum_univ_two] at heq0
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, one_smul, hgrad0] at heq0
  norm_num [W, xOff] at heq0

end SectionIIErratum2

/-! ### Section III.A: Discrete Pontryagin Maximum Principle and FBDEs -/

section PontryaginOCP

/-- Discrete-time costate `p_k = ∑ t ∈ Finset.Ico (k + 1) (N + 2), gradient F (x t)` for the
finite-horizon optimal control problem `ocpCost F R N x₀`. -/
def ocpCostate {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (x : ℕ → MultiAgentSpace n p) (N k : ℕ) : MultiAgentSpace n p :=
  ∑ t ∈ Finset.Ico (k + 1) (N + 2), gradient F (x t)

/-- Curried definitional formula for `Optimization.ocpCostate`. -/
theorem ocpCostate_def {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (x : ℕ → MultiAgentSpace n p) (N : ℕ) :
    ocpCostate F x N = fun k ↦ ∑ t ∈ Finset.Ico (k + 1) (N + 2), gradient F (x t) :=
  rfl

@[simp, grind =]
theorem ocpCostate_apply {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (x : ℕ → MultiAgentSpace n p) (N k : ℕ) :
    ocpCostate F x N k = ∑ t ∈ Finset.Ico (k + 1) (N + 2), gradient F (x t) :=
  rfl

/-- Terminal costate condition `p_N = ∇ F(x_{N+1})`. -/
theorem ocpCostate_terminal {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (x : ℕ → MultiAgentSpace n p) (N : ℕ) :
    ocpCostate F x N N = gradient F (x (N + 1)) := by
  rw [ocpCostate_apply, Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- Backward costate difference equation `p_{k-1} = p_k + ∇ F(x_k)` for `1 ≤ k ≤ N`. -/
theorem ocpCostate_pred {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (x : ℕ → MultiAgentSpace n p) {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ocpCostate F x N (k - 1) = ocpCostate F x N k + gradient F (x k) := by
  rw [ocpCostate_apply, ocpCostate_apply, Nat.sub_add_cancel hk1,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : k < N + 2), add_comm]

/-- Uniqueness of the backward costate recursion: any sequence `pSeq` satisfying the terminal
condition `pSeq N = gradient F (x (N + 1))` and `pSeq (k - 1) = pSeq k + gradient F (x k)` for
`1 ≤ k ≤ N` agrees with `ocpCostate F x N` on `0 ≤ k ≤ N`. -/
theorem eq_ocpCostate_of_backward {n p : ℕ} {F : MultiAgentSpace n p → ℝ}
    {x : ℕ → MultiAgentSpace n p} {N : ℕ} {pSeq : ℕ → MultiAgentSpace n p}
    (hterm : pSeq N = gradient F (x (N + 1)))
    (hstep : ∀ k, 1 ≤ k → k ≤ N → pSeq (k - 1) = pSeq k + gradient F (x k)) :
    ∀ k ≤ N, pSeq k = ocpCostate F x N k := by
  suffices ∀ d ≤ N, pSeq (N - d) = ocpCostate F x N (N - d) by
    intro k hk
    simpa [Nat.sub_sub_self hk] using this (N - k) (Nat.sub_le N k)
  intro d hd
  induction d with
  | zero => simpa [ocpCostate_terminal] using hterm
  | succ d ih =>
    have hdN : d < N := Nat.lt_of_succ_le hd
    have hsub : N - (d + 1) = N - d - 1 := rfl
    rw [hsub, hstep (N - d) (by omega) (Nat.sub_le N d), ih hdN.le,
      ocpCostate_pred F x (by omega) (Nat.sub_le N d)]

private lemma ocpState_update_control {n p : ℕ} (x₀ : MultiAgentSpace n p)
    (u : ℕ → MultiAgentSpace n p) (k : ℕ) (w : MultiAgentSpace n p) (t : ℕ) :
    ocpState x₀ (Function.update u k (u k + w)) t =
      if t ≤ k then ocpState x₀ u t else ocpState x₀ u t + w := by
  rw [ocpState_eq_add_sum_range, ocpState_eq_add_sum_range]
  split_ifs with htk
  · congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := by
      have hjt : j < t := Finset.mem_range.mp hj
      omega
    exact Function.update_of_ne hne _ u
  · have hkt : k ∈ Finset.range t := Finset.mem_range.mpr (by omega)
    have hsum : ∑ j ∈ Finset.range t, Function.update u k (u k + w) j =
        ∑ j ∈ Finset.range t, (u j + if j = k then w else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range t) k (fun _ ↦ w),
      ite_eq_left_of_eq_true _ _ (eq_true hkt), add_assoc]

private lemma ocpCost_eq_sum_range_succ {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) (N : ℕ)
    (x₀ : MultiAgentSpace n p) (u : ℕ → MultiAgentSpace n p) :
    ocpCost F R N x₀ u =
      (∑ t ∈ Finset.range (N + 2), F (ocpState x₀ u t)) +
        ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ := by
  rw [ocpCost_def, Finset.sum_add_distrib, Finset.sum_range_succ _ (N + 1)]
  ring

/-- **Discrete Pontryagin first-order necessity**: if `F` is Fréchet differentiable, `R` is
self-adjoint, and `u` is a local minimizer of `ocpCost F R N x₀`, then the equilibrium condition
`R (u k) + ocpCostate F (ocpState x₀ u) N k = 0` holds for every stage `k ≤ N`. -/
theorem ocpCost_pontryagin_eq_zero_of_isLocalMin {n p : ℕ}
    {F : MultiAgentSpace n p → ℝ}
    {R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p}
    {N : ℕ} {x₀ : MultiAgentSpace n p} {u : ℕ → MultiAgentSpace n p}
    (hf : Differentiable ℝ F) (hR : IsSelfAdjoint R)
    (hmin : IsLocalMin (ocpCost F R N x₀) u) :
    ∀ k ≤ N, R (u k) + ocpCostate F (ocpState x₀ u) N k = 0 := by
  intro k hk
  suffices ∀ v : MultiAgentSpace n p,
      ⟪R (u k) + ocpCostate F (ocpState x₀ u) N k, v⟫_ℝ = 0 by
    exact inner_self_eq_zero.mp (this _)
  intro v
  let γ : ℝ → ℕ → MultiAgentSpace n p := fun s ↦ Function.update u k (u k + s • v)
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun t ↦ ?_
    by_cases htk : t = k
    · subst htk
      have hc : Continuous (fun s : ℝ ↦ u t + s • v) := by fun_prop
      simpa only [γ, Function.update_self] using hc
    · simpa only [γ, Function.update_of_ne htk] using continuous_const
  have hmin0 : IsLocalMin (ocpCost F R N x₀) (γ 0) := by rwa [hγ0]
  have hmin_s : IsLocalMin (fun s : ℝ ↦ ocpCost F R N x₀ (γ s)) 0 :=
    hγ_cont.continuousAt hmin0
  have hF_deriv : ∀ t : ℕ, HasDerivAt (fun s : ℝ ↦ F (ocpState x₀ (γ s) t))
      (if t ≤ k then 0 else ⟪gradient F (ocpState x₀ u t), v⟫_ℝ) 0 := fun t ↦ by
    have heq : (fun s : ℝ ↦ F (ocpState x₀ (γ s) t)) =
        fun s : ℝ ↦ F (if t ≤ k then ocpState x₀ u t else ocpState x₀ u t + s • v) := by
      ext s
      rw [ocpState_update_control]
    rw [heq]
    split_ifs with htk
    · exact hasDerivAt_const 0 (F (ocpState x₀ u t))
    · have hpath : HasDerivAt (fun s : ℝ ↦ ocpState x₀ u t + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ocpState x₀ u t)
      have hfd : HasFDerivAt F (innerSL ℝ (gradient F (ocpState x₀ u t)))
          (ocpState x₀ u t + (0 : ℝ) • v) := by
        simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf (ocpState x₀ u t)).hasGradientAt
      simpa [Function.comp_def] using (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt
  have hR_deriv : ∀ j : ℕ, HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪R (γ s j), γ s j⟫_ℝ)
      (if j = k then ⟪R (u k), v⟫_ℝ else 0) 0 := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk
      have hsym0 : ⟪R v, u j⟫_ℝ = ⟪v, R (u j)⟫_ℝ := hR.isSymmetric v (u j)
      have hsym : ⟪R v, u j⟫_ℝ = ⟪R (u j), v⟫_ℝ := hsym0.trans (real_inner_comm (R (u j)) v)
      have hquad : (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪R (γ s j), γ s j⟫_ℝ) =
          fun s : ℝ ↦ ((1 / 2 : ℝ) * ⟪R (u j), u j⟫_ℝ + s * ⟪R (u j), v⟫_ℝ) +
            ((1 / 2 : ℝ) * ⟪R v, v⟫_ℝ) * s ^ 2 := by
        ext s
        simp only [γ, Function.update_self, map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hsym]
        ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hquad]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪R (u j), u j⟫_ℝ + s * ⟪R (u j), v⟫_ℝ)
          ⟪R (u j), v⟫_ℝ 0 := by
        simpa only [one_mul] using
          ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪R (u j), v⟫_ℝ).const_add
            ((1 / 2 : ℝ) * ⟪R (u j), u j⟫_ℝ)
      have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
        simpa only [pow_two, mul_zero, zero_mul, add_zero] using
          (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * ⟪R v, v⟫_ℝ) * s ^ 2) 0 0 := by
        simpa only [mul_zero] using hsq0.const_mul ((1 / 2 : ℝ) * ⟪R v, v⟫_ℝ)
      simpa only [add_zero] using hd1.fun_add hd2
    · simp only [γ, Function.update_of_ne hjk, ite_eq_right_of_eq_false _ _ (eq_false hjk)]
      exact hasDerivAt_const 0 _
  have hsum_F := HasDerivAt.fun_sum fun t (_ : t ∈ Finset.range (N + 2)) ↦ hF_deriv t
  have hsum_R := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (N + 1)) ↦ hR_deriv j
  have hcost_eq : (fun s : ℝ ↦ ocpCost F R N x₀ (γ s)) =
      fun s : ℝ ↦ (∑ t ∈ Finset.range (N + 2), F (ocpState x₀ (γ s) t)) +
        ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪R (γ s j), γ s j⟫_ℝ :=
    funext fun s ↦ ocpCost_eq_sum_range_succ F R N x₀ (γ s)
  have htot : HasDerivAt (fun s : ℝ ↦ ocpCost F R N x₀ (γ s))
      ((∑ t ∈ Finset.range (N + 2), if t ≤ k then 0 else ⟪gradient F (ocpState x₀ u t), v⟫_ℝ) +
        ∑ j ∈ Finset.range (N + 1), if j = k then ⟪R (u k), v⟫_ℝ else 0) 0 := by
    rw [hcost_eq]
    exact hsum_F.fun_add hsum_R
  have hzero := hmin_s.hasDerivAt_eq_zero htot
  have hsplit : ∑ t ∈ Finset.range (N + 2),
      (if t ≤ k then (0 : ℝ) else ⟪gradient F (ocpState x₀ u t), v⟫_ℝ) =
      ⟪ocpCostate F (ocpState x₀ u) N k, v⟫_ℝ := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ N + 2)]
    have hpre : ∑ t ∈ Finset.range (k + 1),
        (if t ≤ k then (0 : ℝ) else ⟪gradient F (ocpState x₀ u t), v⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun t ht ↦
        ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
    have htail : ∑ t ∈ Finset.Ico (k + 1) (N + 2),
        (if t ≤ k then (0 : ℝ) else ⟪gradient F (ocpState x₀ u t), v⟫_ℝ) =
        ∑ t ∈ Finset.Ico (k + 1) (N + 2), ⟪gradient F (ocpState x₀ u t), v⟫_ℝ :=
      Finset.sum_congr rfl fun t ht ↦ by
        have hkt : k + 1 ≤ t := (Finset.mem_Ico.mp ht).1
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    rw [hpre, zero_add, htail, ocpCostate_apply, sum_inner]
  have hR_eval : (∑ j ∈ Finset.range (N + 1), if j = k then ⟪R (u k), v⟫_ℝ else 0) =
      ⟪R (u k), v⟫_ℝ := by
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq' (Finset.range (N + 1)) k (fun _ ↦ ⟪R (u k), v⟫_ℝ),
      ite_eq_left_of_eq_true _ _ (eq_true hk_mem)]
  rw [hsplit, hR_eval, add_comm, ← inner_add_left] at hzero
  exact hzero

private lemma sum_Ico_sum_range_swap {M : Type*} [AddCommMonoid M] (N : ℕ)
    (ϕ : ℕ → ℕ → M) :
    ∑ t ∈ Finset.Ico 1 (N + 2), ∑ k ∈ Finset.range t, ϕ t k =
      ∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.Ico (k + 1) (N + 2), ϕ t k := by
  induction N with
  | zero =>
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.range_one, Finset.sum_singleton,
      Finset.sum_singleton, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ N ih =>
    have hm2 : N + 1 + 2 = (N + 2) + 1 := by omega
    calc ∑ t ∈ Finset.Ico 1 (N + 1 + 2), ∑ k ∈ Finset.range t, ϕ t k
        = (∑ t ∈ Finset.Ico 1 (N + 2), ∑ k ∈ Finset.range t, ϕ t k) +
            ∑ k ∈ Finset.range (N + 2), ϕ (N + 2) k := by
          rw [hm2, Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 2)]
      _ = (∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.Ico (k + 1) (N + 2), ϕ t k) +
            ((∑ k ∈ Finset.range (N + 1), ϕ (N + 2) k) + ϕ (N + 2) (N + 1)) := by
          rw [ih, Finset.sum_range_succ _ (N + 1)]
      _ = (∑ k ∈ Finset.range (N + 1),
            ((∑ t ∈ Finset.Ico (k + 1) (N + 2), ϕ t k) + ϕ (N + 2) k)) +
            ϕ (N + 2) (N + 1) := by
          rw [← add_assoc, ← Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.Ico (k + 1) (N + 1 + 2), ϕ t k) +
            ∑ t ∈ Finset.Ico (N + 1 + 1) (N + 1 + 2), ϕ t (N + 1) := by
          congr 1
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkN : k < N + 1 := Finset.mem_range.mp hk
            rw [hm2, ← Finset.sum_Ico_succ_top (by omega : k + 1 ≤ N + 2)]
          · rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      _ = ∑ k ∈ Finset.range (N + 1 + 1), ∑ t ∈ Finset.Ico (k + 1) (N + 1 + 2), ϕ t k :=
          (Finset.sum_range_succ _ (N + 1)).symm

/-- **Convex Pontryagin sufficiency**: if `F` is convex and Fréchet differentiable on the whole
space, `R` is positive semidefinite (`R.IsPositive`), and `u` satisfies the Pontryagin equilibrium
`R (u k) + ocpCostate F (ocpState x₀ u) N k = 0` for all `k ≤ N`, then `u` globally minimizes
`ocpCost F R N x₀`. -/
theorem isMinOn_ocpCost_of_pontryagin {n p : ℕ}
    {F : MultiAgentSpace n p → ℝ}
    {R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p}
    {N : ℕ} {x₀ : MultiAgentSpace n p} {u : ℕ → MultiAgentSpace n p}
    (hconv : ConvexOn ℝ Set.univ F) (hf : Differentiable ℝ F)
    (hR : R.IsPositive)
    (hstat : ∀ k ≤ N, R (u k) + ocpCostate F (ocpState x₀ u) N k = 0) :
    IsMinOn (ocpCost F R N x₀) Set.univ u := by
  intro w _
  change ocpCost F R N x₀ u ≤ ocpCost F R N x₀ w
  rw [ocpCost_eq_sum_range_succ, ocpCost_eq_sum_range_succ]
  set x := ocpState x₀ u
  set y := ocpState x₀ w
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf z).hasGradientAt)).mp hconv
  have hF0 : F (x 0) = F (y 0) := by
    simp [x, y]
  have hF_sum : (∑ t ∈ Finset.range (N + 2), F (x t)) +
      (∑ k ∈ Finset.range (N + 1), ⟪ocpCostate F x N k, w k - u k⟫_ℝ) ≤
      ∑ t ∈ Finset.range (N + 2), F (y t) := by
    rw [← Finset.sum_range_add_sum_Ico (fun t ↦ F (x t)) (by omega : 1 ≤ N + 2),
      ← Finset.sum_range_add_sum_Ico (fun t ↦ F (y t)) (by omega : 1 ≤ N + 2),
      Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, hF0, add_assoc]
    gcongr
    calc (∑ t ∈ Finset.Ico 1 (N + 2), F (x t)) +
          ∑ k ∈ Finset.range (N + 1), ⟪ocpCostate F x N k, w k - u k⟫_ℝ
        = (∑ t ∈ Finset.Ico 1 (N + 2), F (x t)) +
            ∑ t ∈ Finset.Ico 1 (N + 2), ⟪gradient F (x t), y t - x t⟫_ℝ := by
          congr 1
          have hyx : ∀ t, y t - x t = ∑ k ∈ Finset.range t, (w k - u k) := fun t ↦ by
            simp only [x, y, ocpState_eq_add_sum_range, add_sub_add_left_eq_sub,
              Finset.sum_sub_distrib]
          simp_rw [hyx, inner_sum]
          rw [sum_Ico_sum_range_swap]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ocpCostate_apply, sum_inner]
      _ = ∑ t ∈ Finset.Ico 1 (N + 2), (F (x t) + ⟪gradient F (x t), y t - x t⟫_ℝ) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ t ∈ Finset.Ico 1 (N + 2), F (y t) :=
          Finset.sum_le_sum fun t _ ↦ htan (x t) (Set.mem_univ _) (y t) (Set.mem_univ _)
  obtain ⟨hRsa, hRnn⟩ := ContinuousLinearMap.isPositive_def'.mp hR
  have hR_sum : (∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ) +
      (∑ k ∈ Finset.range (N + 1), ⟪R (u k), w k - u k⟫_ℝ) ≤
      ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) * ⟪R (w k), w k⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiff_nn : 0 ≤ ⟪R (w k - u k), w k - u k⟫_ℝ := by
      simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hRnn (w k - u k)
    have hsym : ⟪R (w k - u k), u k⟫_ℝ = ⟪R (u k), w k - u k⟫_ℝ :=
      (hRsa.isSymmetric (w k - u k) (u k)).trans (real_inner_comm _ _)
    have hdecomp : (1 / 2 : ℝ) * ⟪R (w k), w k⟫_ℝ =
        (1 / 2 : ℝ) * ⟪R (u k), u k⟫_ℝ + ⟪R (u k), w k - u k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪R (w k - u k), w k - u k⟫_ℝ := by
      have hw : w k = u k + (w k - u k) := by abel
      conv_lhs => rw [hw]
      simp only [map_add, inner_add_left, inner_add_right, hsym]
      ring
    linarith
  have hvanish : (∑ k ∈ Finset.range (N + 1), ⟪R (u k), w k - u k⟫_ℝ) +
      (∑ k ∈ Finset.range (N + 1), ⟪ocpCostate F x N k, w k - u k⟫_ℝ) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← inner_add_left, hstat k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), inner_zero_left]
  linarith

/-- Equivalence between the Pontryagin equilibrium `R (u k) + ocpCostate F x N k = 0` and the
explicit optimal control law `u k = -R⁻¹ ∑_{t=k+1}^{N+1} ∇ F(x_t)`. -/
theorem pontryagin_equil_iff_control_eq {n p : ℕ} (F : MultiAgentSpace n p → ℝ)
    (R : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p)
    (x u : ℕ → MultiAgentSpace n p) (N k : ℕ) :
    (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) (u k) + ocpCostate F x N k = 0 ↔
      u k = -R.symm (∑ t ∈ Finset.Ico (k + 1) (N + 2), gradient F (x t)) := by
  rw [ocpCostate_apply, add_eq_zero_iff_eq_neg, ContinuousLinearEquiv.coe_apply,
    ← R.eq_symm_apply, map_neg]

/-- Noncausal optimal state update equation: under the Pontryagin equilibrium on `0 ≤ k ≤ N`,
`x_{k+1} = x_k - R⁻¹ ∑_{t=k+1}^{N+1} ∇ F(x_t)`. -/
theorem ocpState_succ_eq_sub_sum_of_equil {n p : ℕ} {F : MultiAgentSpace n p → ℝ}
    {R : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    {N : ℕ} {x₀ : MultiAgentSpace n p} {u : ℕ → MultiAgentSpace n p}
    (hequil : ∀ k ≤ N,
      (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) (u k) +
        ocpCostate F (ocpState x₀ u) N k = 0)
    {k : ℕ} (hk : k ≤ N) :
    ocpState x₀ u (k + 1) =
      ocpState x₀ u k -
        R.symm (∑ t ∈ Finset.Ico (k + 1) (N + 2), gradient F (ocpState x₀ u t)) := by
  have huk := (pontryagin_equil_iff_control_eq F R (ocpState x₀ u) u N k).mp (hequil k hk)
  rw [ocpState_eq_add_sum_range, Finset.sum_range_succ, ← add_assoc, ← ocpState_eq_add_sum_range,
    huk, sub_eq_add_neg]

end PontryaginOCP

/-! ### Section III.A: First-Order Taylor Control Law, Repaired Recursion, and Erratum 3 -/

section TaylorControlLaw

/-- First-order Taylor control law approximating the noncausal optimal control by linearizing each
local gradient `∇ h(x_t)` around `x_{t-1}` while keeping the linear penalty gradient at `x_t`. -/
def taylorControlLaw {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (R : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p)
    (x : ℕ → MultiAgentSpace n p) (N k : ℕ) : MultiAgentSpace n p :=
  -R.symm (∑ t ∈ Finset.Ico (k + 1) (N + 2),
    (networkGrad (fun i ↦ gradient (f i)) (x (t - 1)) +
      networkHess f (x (t - 1)) (x t - x (t - 1)) +
      lam⁻¹ • (1 - consensusMix W) (x t)))

/-- Curried definitional formula for `Optimization.taylorControlLaw`. -/
theorem taylorControlLaw_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (R : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p)
    (x : ℕ → MultiAgentSpace n p) (N : ℕ) :
    taylorControlLaw f W lam R x N = fun k ↦
      -R.symm (∑ t ∈ Finset.Ico (k + 1) (N + 2),
        (networkGrad (fun i ↦ gradient (f i)) (x (t - 1)) +
          networkHess f (x (t - 1)) (x t - x (t - 1)) +
          lam⁻¹ • (1 - consensusMix W) (x t))) :=
  rfl

@[simp, grind =]
theorem taylorControlLaw_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (R : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p)
    (x : ℕ → MultiAgentSpace n p) (N k : ℕ) :
    taylorControlLaw f W lam R x N k =
      -R.symm (∑ t ∈ Finset.Ico (k + 1) (N + 2),
        (networkGrad (fun i ↦ gradient (f i)) (x (t - 1)) +
          networkHess f (x (t - 1)) (x t - x (t - 1)) +
          lam⁻¹ • (1 - consensusMix W) (x t))) :=
  rfl

/-- **Repaired Taylor-control backward recursion**: along any trajectory satisfying
`x (t + 1) = x t + g t` for `t ≤ N`, if `H k hk` represents the operator
`R + networkHess f (x k) + lam⁻¹ • (1 - consensusMix W)`, then `g k = taylorControlLaw ... k`
holds for all `k ≤ N` if and only if `g` satisfies the terminal formula at `N` and the backward
operator equation for `k < N` with `+ (networkHess f (x t) + lam⁻¹ • (1 - consensusMix W)) (g t)`
inside the tail sum. -/
theorem forall_eq_taylorControlLaw_iff_recursion {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (R : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p)
    {x g : ℕ → MultiAgentSpace n p} {N : ℕ}
    (hx : ∀ t ≤ N, x (t + 1) = x t + g t)
    {H : ∀ k ≤ N, MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (hH : ∀ k (hk : k ≤ N),
      (H k hk : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
        (R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) +
          networkHess f (x k) + lam⁻¹ • (1 - consensusMix W)) :
    (∀ k ≤ N, g k = taylorControlLaw f W lam R x N k) ↔
      g N = -(H N le_rfl).symm
        (networkGrad (fun i ↦ gradient (f i)) (x N) + lam⁻¹ • (1 - consensusMix W) (x N)) ∧
      ∀ k (hk : k < N),
        g k = -(H k hk.le).symm
          (networkGrad (fun i ↦ gradient (f i)) (x k) + lam⁻¹ • (1 - consensusMix W) (x k) +
            ∑ t ∈ Finset.Ico (k + 1) (N + 1),
              (networkGrad (fun i ↦ gradient (f i)) (x t) +
                lam⁻¹ • (1 - consensusMix W) (x t) +
                (networkHess f (x t) + lam⁻¹ • (1 - consensusMix (p := p) W)) (g t))) := by
  let G₀ : MultiAgentSpace n p → MultiAgentSpace n p :=
    fun z ↦ networkGrad (fun i ↦ gradient (f i)) z + lam⁻¹ • (1 - consensusMix W) z
  let Q : MultiAgentSpace n p → (MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) :=
    fun z ↦ networkHess f z + lam⁻¹ • (1 - consensusMix (p := p) W)
  have hpoint : ∀ k (hk : k ≤ N),
      (g k = taylorControlLaw f W lam R x N k) ↔
        g k = -(H k hk).symm
          (G₀ (x k) + ∑ t ∈ Finset.Ico (k + 1) (N + 1), (G₀ (x t) + Q (x t) (g t))) := by
    intro k hk
    rw [taylorControlLaw_apply, ← map_neg, R.eq_symm_apply, ← map_neg, (H k hk).eq_symm_apply]
    have hshift : ∑ t ∈ Finset.Ico (k + 1) (N + 2),
        (networkGrad (fun i ↦ gradient (f i)) (x (t - 1)) +
          networkHess f (x (t - 1)) (x t - x (t - 1)) +
          lam⁻¹ • (1 - consensusMix W) (x t)) =
        ∑ s ∈ Finset.Ico k (N + 1), (G₀ (x s) + Q (x s) (g s)) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      have hlen : N + 2 - (k + 1) = N + 1 - k := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k + j ≤ N := by
        have := Finset.mem_range.mp hj
        omega
      have hsub_idx : k + 1 + j - 1 = k + j := by omega
      have hstep : x (k + 1 + j) = x (k + j) + g (k + j) := by
        simpa [show k + 1 + j = (k + j) + 1 by omega] using hx (k + j) hkj
      have hdiff : x (k + 1 + j) - x (k + j) = g (k + j) := by
        rw [hstep, add_sub_cancel_left]
      rw [hsub_idx, hdiff, hstep]
      simp only [G₀, Q, map_add, smul_add, add_apply, smul_apply]
      abel
    rw [hshift, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < N + 1)]
    have hHk : (H k hk) (g k) = R (g k) + Q (x k) (g k) := by
      rw [← ContinuousLinearEquiv.coe_apply, hH k hk]
      simp only [Q, add_apply, ContinuousLinearEquiv.coe_apply]
      abel
    rw [hHk]
    constructor <;> intro heq
    · calc R (g k) + Q (x k) (g k)
          = -((G₀ (x k) + Q (x k) (g k)) +
              ∑ t ∈ Finset.Ico (k + 1) (N + 1), (G₀ (x t) + Q (x t) (g t))) +
            Q (x k) (g k) := by rw [heq]
        _ = -(G₀ (x k) + ∑ t ∈ Finset.Ico (k + 1) (N + 1), (G₀ (x t) + Q (x t) (g t))) := by
            abel
    · calc R (g k)
          = (R (g k) + Q (x k) (g k)) - Q (x k) (g k) := by abel
        _ = -(G₀ (x k) + ∑ t ∈ Finset.Ico (k + 1) (N + 1), (G₀ (x t) + Q (x t) (g t))) -
              Q (x k) (g k) := by rw [heq]
        _ = -((G₀ (x k) + Q (x k) (g k)) +
              ∑ t ∈ Finset.Ico (k + 1) (N + 1), (G₀ (x t) + Q (x t) (g t))) := by abel
  constructor
  · intro hall
    refine ⟨?_, fun k hk ↦ (hpoint k hk.le).mp (hall k hk.le)⟩
    have hN := (hpoint N le_rfl).mp (hall N le_rfl)
    simpa [G₀] using hN
  · rintro ⟨hN, hlt⟩ k hk
    rcases eq_or_lt_of_le hk with rfl | hk'
    · refine (hpoint k le_rfl).mpr ?_
      simpa [G₀] using hN
    · exact (hpoint k hk).mpr (hlt k hk')

/-- **Compiling disproof of the minus sign in line 210**: on `n = 1, p = 1` with `G = ⊥`,
`W = [[1]]`, `lam = 1`, `N = 1`, `R = 1`, `f _ y = (1 / 2) * (y 0) ^ 2`, `x₀ = 5`, `g 0 = -3`,
and `g 1 = -1`, all hypotheses of the Taylor control recursion hold (`g 0 = -3`), whereas the
printed formula with `- (∇² h(x_t) + λ⁻¹ (I - Z)) g_t` evaluates to `-4`. -/
theorem exists_taylorControlLaw_ne_paperMinusFormula :
    ∃ (G : SimpleGraph (Fin 1)) (W : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℝ)
      (R : MultiAgentSpace 1 1 ≃L[ℝ] MultiAgentSpace 1 1)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x g : ℕ → MultiAgentSpace 1 1)
      (H : ∀ k ≤ 1, MultiAgentSpace 1 1 ≃L[ℝ] MultiAgentSpace 1 1),
      0 < lam ∧ IsConsensusWeight G W ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
        IsStrictlyPositive (R : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) ∧
        (∀ k (hk : k ≤ 1),
          (H k hk : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) =
            (R : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) +
              networkHess f (x k) + lam⁻¹ • (1 - consensusMix W)) ∧
        (∀ t ≤ 1, x (t + 1) = x t + g t) ∧
        (∀ k ≤ 1, g k = taylorControlLaw f W lam R x 1 k) ∧
        g 0 ≠ -(H 0 (Nat.zero_le 1)).symm
          (networkGrad (fun i ↦ gradient (f i)) (x 0) + lam⁻¹ • (1 - consensusMix W) (x 0) +
            ∑ t ∈ Finset.Ico 1 2,
              (networkGrad (fun i ↦ gradient (f i)) (x t) +
                lam⁻¹ • (1 - consensusMix W) (x t) -
                (networkHess f (x t) + lam⁻¹ • (1 - consensusMix (p := 1) W)) (g t))) := by
  let vec1 : ℝ → MultiAgentSpace 1 1 := fun c ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ c
  let G : SimpleGraph (Fin 1) := ⊥
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let R : MultiAgentSpace 1 1 ≃L[ℝ] MultiAgentSpace 1 1 :=
    ContinuousLinearEquiv.refl ℝ (MultiAgentSpace 1 1)
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
  let x₀ : MultiAgentSpace 1 1 := vec1 5
  let g : ℕ → MultiAgentSpace 1 1 := fun k ↦
    if k = 0 then vec1 (-3) else if k = 1 then vec1 (-1) else 0
  let x : ℕ → MultiAgentSpace 1 1 := ocpState x₀ g
  let eTwo : MultiAgentSpace 1 1 ≃L[ℝ] MultiAgentSpace 1 1 :=
    { toLinearMap := ((2 : ℝ) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1)).toLinearMap
      invFun := (1 / 2 : ℝ) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1)
      left_inv := fun v ↦ by ext i j; simp
      right_inv := fun v ↦ by ext i j; simp
      continuous_toFun :=
        ((2 : ℝ) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1)).continuous
      continuous_invFun :=
        ((1 / 2 : ℝ) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1)).continuous }
  let H : ∀ k ≤ 1, MultiAgentSpace 1 1 ≃L[ℝ] MultiAgentSpace 1 1 := fun _ _ ↦ eTwo
  have hgrad_f : ∀ y : EuclideanSpace ℝ (Fin 1), gradient (f 0) y = y := fun y ↦ by
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) y :=
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hmul : HasFDerivAt (f 0)
        ((1 / 2 : ℝ) • (y 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0 +
          y 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) y := by
      simpa only [f, pow_two] using (hp.fun_mul hp).const_mul (1 / 2 : ℝ)
    have hf_fd : HasFDerivAt (f 0) (innerSL ℝ y) y := by
      refine hmul.congr_fderiv ?_
      ext v
      simp [PiLp.inner_apply, PiLp.proj_apply]
      ring
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hf_fd).gradient
  have hhess_f : ∀ y : EuclideanSpace ℝ (Fin 1),
      TauCeti.hessianOperator (f 0) y = 1 := fun y ↦ by
    rw [← TauCeti.fderiv_gradient]
    exact ((hasFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall hgrad_f)).fderiv
  have hngrad : ∀ z : MultiAgentSpace 1 1,
      networkGrad (fun i ↦ gradient (f i)) z = z := fun z ↦ by
    ext i j
    fin_cases i
    simp [hgrad_f]
  have hnhess : ∀ z : MultiAgentSpace 1 1, networkHess f z = 1 := fun z ↦ by
    ext v i j
    fin_cases i
    simp [hhess_f]
  have hmix : consensusMix (p := 1) W = 1 := by
    ext v i j
    fin_cases i
    simp [W]
  have hx_step : ∀ t : ℕ, x (t + 1) = x t + g t := fun t ↦ by
    rw [show x (t + 1) = ocpState x₀ g (t + 1) from rfl, ocpState_eq_add_sum_range,
      Finset.sum_range_succ, ← add_assoc, ← ocpState_eq_add_sum_range]
  have hx0 : x 0 = vec1 5 := rfl
  have hx1 : x 1 = vec1 2 := by
    ext i j; rw [hx_step 0, hx0]; simp [vec1, g]; norm_num
  have hx2 : x 2 = vec1 1 := by
    ext i j; rw [show (2 : ℕ) = 1 + 1 from rfl, hx_step 1, hx1]; simp [vec1, g]; norm_num
  refine ⟨G, W, 1, R, f, x, g, H, zero_lt_one, ?_, ?_, ?_, ?_, fun t _ ↦ hx_step t, ?_, ?_⟩
  · rw [isConsensusWeight_iff]
    refine ⟨by ext i j; simp [W], ?_, fun i ↦ by fin_cases i; norm_num [W],
      fun i j hij ↦ False.elim (hij (Subsingleton.elim j i))⟩
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i; fin_cases j; norm_num [W],
      fun i ↦ by fin_cases i; simp [W], fun j ↦ by fin_cases j; simp [W]⟩
  · intro i
    have hproj : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff
    exact contDiff_const.mul (hproj.pow 2)
  · have hR1 : (R : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) = 1 := rfl
    rw [hR1]
    exact IsStrictlyPositive.iff_of_unital.mpr
      ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one,
        isUnit_one⟩
  · intro k hk
    ext v i j
    rw [hnhess, hmix, sub_self, smul_zero, add_zero]
    change (2 : ℝ) * v i j = v i j + v i j
    ring
  · intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [taylorControlLaw_apply]
      have hIco : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
      rw [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hngrad, hngrad, hnhess, hnhess, hmix]
      ext i j
      simp [R, g, hx0, hx1, hx2, vec1]
      norm_num
    · rw [taylorControlLaw_apply, Nat.Ico_succ_singleton, Finset.sum_singleton, hngrad, hnhess,
        hmix]
      ext i j
      simp [R, g, hx1, hx2, vec1]
  · intro hbad
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hngrad, hngrad, hnhess, hmix] at hbad
    simp only [sub_self, zero_apply, smul_zero, add_zero, one_apply_eq_self] at hbad
    have heTwo_symm : ∀ w : MultiAgentSpace 1 1,
        (H 0 (Nat.zero_le 1)).symm w = (1 / 2 : ℝ) • w := fun _ ↦ rfl
    rw [heTwo_symm, hx0, hx1] at hbad
    have hbad0 := congr_arg (fun v : MultiAgentSpace 1 1 ↦ v 0 0) hbad
    simp only [g, vec1, ↓reduceIte, one_ne_zero, PiLp.neg_apply, PiLp.smul_apply,
      PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hbad0
    norm_num at hbad0

/-- **Terminal zero-regularization Newton recovery**: when `R = 0`, `W` is symmetric, each `f i`
is `C²`, `H_N` represents `R + networkHess f (x N) + lam⁻¹ • (1 - consensusMix W)`, and `eH`
represents `TauCeti.hessianOperator (penaltyObj f W lam) (x N)`, the terminal Taylor update
`x N + g N` coincides with the centralized Newton step
`x N - eH.symm (gradient (penaltyObj f W lam) (x N))`. -/
theorem terminal_taylorStep_zero_reg_eq_newtonStep {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {R : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p}
    (hR : R = 0) (hW : W.IsSymm) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x : ℕ → MultiAgentSpace n p) (N : ℕ)
    {H_N eH : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (hHN : (H_N : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      R + networkHess f (x N) + lam⁻¹ • (1 - consensusMix W))
    (heH : (eH : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      TauCeti.hessianOperator (penaltyObj f W lam) (x N)) :
    x N + -H_N.symm
        (networkGrad (fun i ↦ gradient (f i)) (x N) + lam⁻¹ • (1 - consensusMix W) (x N)) =
      x N - eH.symm (gradient (penaltyObj f W lam) (x N)) := by
  have heq_equiv : H_N = eH := by
    apply ContinuousLinearEquiv.coe_inj.mp
    rw [hHN, hR, zero_add, heH, hessianOperator_penaltyObj hW lam hf (x N)]
  have hdiff : ∀ i, DifferentiableAt ℝ (f i) (x N i) :=
    fun i ↦ (hf i).differentiable (by norm_num) (x N i)
  rw [heq_equiv, ← gradient_penaltyObj hW lam hdiff, sub_eq_add_neg]

end TaylorControlLaw

/-! ### Section III.A–B: DOBOC and DOBOC-`K` Algorithms, Distributed Formulas, and Bridges -/

section DOBOCAlgorithms

/-- Inner direction recursion `l ↦ \hat g_l(x)` of the DOBOC algorithm at state `x`, initialized at
`eta • (∇ h(x) + lam⁻¹ • (I - Z) x)` and updated via the sparse operator
`I - eta • (∇² h(x) + lam⁻¹ • (I - Z))`. -/
def dobocDir {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p) :
    ℕ → MultiAgentSpace n p
  | 0 => eta • (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x)
  | l + 1 =>
    eta • (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) +
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • (networkHess f x + lam⁻¹ • (1 - consensusMix (p := p) W)))
        (dobocDir f W lam eta x l)

/-- Structural `Nat.rec` characterization of `Optimization.dobocDir`. -/
theorem dobocDir_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p) :
    dobocDir f W lam eta x =
      Nat.rec (eta • (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x))
        (fun _ gl ↦
          eta • (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) +
            ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
              eta • (networkHess f x + lam⁻¹ • (1 - consensusMix (p := p) W))) gl) := by
  funext l
  induction l with
  | zero => rfl
  | succ l ih => simp only [dobocDir, ih]

@[simp, grind =]
theorem dobocDir_zero {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p) :
    dobocDir f W lam eta x 0 =
      eta • (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) :=
  rfl

@[simp, grind =]
theorem dobocDir_succ {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p) (l : ℕ) :
    dobocDir f W lam eta x (l + 1) =
      eta • (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) +
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • (networkHess f x + lam⁻¹ • (1 - consensusMix (p := p) W)))
          (dobocDir f W lam eta x l) :=
  rfl

/-- Outer step map `x ↦ x - dobocDir f W lam eta x k` at iteration `k` of the DOBOC algorithm. -/
def dobocStep {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (k : ℕ) (x : MultiAgentSpace n p) :
    MultiAgentSpace n p :=
  x - dobocDir f W lam eta x k

/-- Curried definitional formula for `Optimization.dobocStep`. -/
theorem dobocStep_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (k : ℕ) :
    dobocStep f W lam eta k = fun x ↦ x - dobocDir f W lam eta x k :=
  rfl

@[simp, grind =]
theorem dobocStep_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (k : ℕ) (x : MultiAgentSpace n p) :
    dobocStep f W lam eta k x = x - dobocDir f W lam eta x k :=
  rfl

/-- Trajectory `k ↦ x_k` generated by the DOBOC algorithm from initial state `x₀`, where step `k`
uses `k` inner second-order communication rounds (`dobocStep ... k`). -/
def dobocIter {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x₀ : MultiAgentSpace n p) :
    ℕ → MultiAgentSpace n p
  | 0 => x₀
  | k + 1 => dobocStep f W lam eta k (dobocIter f W lam eta x₀ k)

/-- Structural `Nat.rec` characterization of `Optimization.dobocIter`. -/
theorem dobocIter_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x₀ : MultiAgentSpace n p) :
    dobocIter f W lam eta x₀ =
      Nat.rec x₀ (fun k xk ↦ dobocStep f W lam eta k xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [dobocIter, ih]

@[simp, grind =]
theorem dobocIter_zero {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x₀ : MultiAgentSpace n p) :
    dobocIter f W lam eta x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem dobocIter_succ {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x₀ : MultiAgentSpace n p) (k : ℕ) :
    dobocIter f W lam eta x₀ (k + 1) =
      dobocStep f W lam eta k (dobocIter f W lam eta x₀ k) :=
  rfl

/-- Time-invariant outer step map `x ↦ x - dobocDir f W lam eta x (K - 1)` of the DOBOC-`K`
algorithm with fixed inner communication budget `K`. -/
def dobocKStep {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x : MultiAgentSpace n p) :
    MultiAgentSpace n p :=
  x - dobocDir f W lam eta x (K - 1)

/-- Curried definitional formula for `Optimization.dobocKStep`. -/
theorem dobocKStep_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) :
    dobocKStep f W lam eta K = fun x ↦ x - dobocDir f W lam eta x (K - 1) :=
  rfl

@[simp, grind =]
theorem dobocKStep_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x : MultiAgentSpace n p) :
    dobocKStep f W lam eta K x = x - dobocDir f W lam eta x (K - 1) :=
  rfl

/-- Trajectory `k ↦ x_k` generated by the DOBOC-`K` algorithm from initial state `x₀`. -/
def dobocKIter {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x₀ : MultiAgentSpace n p) :
    ℕ → MultiAgentSpace n p
  | 0 => x₀
  | k + 1 => dobocKStep f W lam eta K (dobocKIter f W lam eta K x₀ k)

/-- Structural `Nat.rec` characterization of `Optimization.dobocKIter`. -/
theorem dobocKIter_def {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x₀ : MultiAgentSpace n p) :
    dobocKIter f W lam eta K x₀ =
      Nat.rec x₀ (fun _ xk ↦ dobocKStep f W lam eta K xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [dobocKIter, ih]

@[simp, grind =]
theorem dobocKIter_zero {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x₀ : MultiAgentSpace n p) :
    dobocKIter f W lam eta K x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem dobocKIter_succ {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x₀ : MultiAgentSpace n p) (k : ℕ) :
    dobocKIter f W lam eta K x₀ (k + 1) =
      dobocKStep f W lam eta K (dobocKIter f W lam eta K x₀ k) :=
  rfl

/-- `dobocKIter` equals function iteration `(dobocKStep f W lam eta K)^[k] x₀`. -/
theorem dobocKIter_eq_iterate {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ)
    (x₀ : MultiAgentSpace n p) (k : ℕ) :
    dobocKIter f W lam eta K x₀ k = (dobocKStep f W lam eta K)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dobocKIter_succ, ih, Function.iterate_succ_apply']

/-- Initial DOBOC direction equals `eta • gradient (penaltyObj f W lam) x` when `W` is symmetric
and each `f i` is differentiable at `x i`. -/
theorem dobocDir_zero_eq_penaltyGrad {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam eta : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    dobocDir f W lam eta x 0 = eta • gradient (penaltyObj f W lam) x := by
  rw [dobocDir_zero, gradient_penaltyObj hW lam hf]

/-- Recursive DOBOC direction step expressed via `gradient (penaltyObj f W lam) x` and
`TauCeti.hessianOperator (penaltyObj f W lam) x` for symmetric `W` and `C²` local costs. -/
theorem dobocDir_succ_eq_penaltyHess {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam eta : ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) (l : ℕ) :
    dobocDir f W lam eta x (l + 1) =
      eta • gradient (penaltyObj f W lam) x +
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) (dobocDir f W lam eta x l) := by
  have hdiff : ∀ i, DifferentiableAt ℝ (f i) (x i) :=
    fun i ↦ (hf i).differentiable (by norm_num) (x i)
  rw [dobocDir_succ, gradient_penaltyObj hW lam hdiff, hessianOperator_penaltyObj hW lam hf x]

/-- Distributed closed-neighborhood formula for agent `i`'s initial DOBOC direction `\hat g_0^i`
under `IsConsensusWeight G W`. -/
theorem dobocDir_zero_apply_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    (x : MultiAgentSpace n p) (i : Fin n) [Fintype (G.neighborSet i)] :
    dobocDir f W lam eta x 0 i =
      eta • (gradient (f i) (x i) +
        lam⁻¹ • (x i - ∑ j ∈ insert i (G.neighborFinset i), W i j • x j)) := by
  rw [dobocDir_zero]
  simp only [PiLp.smul_apply, PiLp.add_apply, networkGrad_apply, sub_apply, one_apply_eq_self,
    PiLp.sub_apply]
  rw [consensusMix_apply_of_isConsensusWeight hGW x i]

/-- Distributed closed-neighborhood recursion for agent `i`'s DOBOC direction `\hat g_{l+1}^i`
under `IsConsensusWeight G W`. -/
theorem dobocDir_succ_apply_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    (x : MultiAgentSpace n p) (l : ℕ) (i : Fin n) [Fintype (G.neighborSet i)] :
    dobocDir f W lam eta x (l + 1) i =
      eta • (gradient (f i) (x i) +
        lam⁻¹ • (x i - ∑ j ∈ insert i (G.neighborFinset i), W i j • x j)) +
      (1 - eta / lam) • dobocDir f W lam eta x l i -
      eta • TauCeti.hessianOperator (f i) (x i) (dobocDir f W lam eta x l i) +
      (eta / lam) • ∑ j ∈ insert i (G.neighborFinset i), W i j • dobocDir f W lam eta x l j := by
  set gl := dobocDir f W lam eta x l
  rw [dobocDir_succ]
  simp only [PiLp.add_apply, PiLp.smul_apply, networkGrad_apply, sub_apply, one_apply_eq_self,
    smul_apply, add_apply, PiLp.sub_apply, networkHess_apply]
  rw [consensusMix_apply_of_isConsensusWeight hGW x i,
    consensusMix_apply_of_isConsensusWeight hGW gl i, div_eq_mul_inv]
  module

/-- Predecessor-indexed (`1 ≤ l`) distributed closed-neighborhood recursion for `\hat g_l^i` in
terms of `\hat g_{l-1}` under `IsConsensusWeight G W`. -/
theorem dobocDir_pos_apply_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    (x : MultiAgentSpace n p) {l : ℕ} (hl : 1 ≤ l) (i : Fin n) [Fintype (G.neighborSet i)] :
    dobocDir f W lam eta x l i =
      eta • (gradient (f i) (x i) +
        lam⁻¹ • (x i - ∑ j ∈ insert i (G.neighborFinset i), W i j • x j)) +
      (1 - eta / lam) • dobocDir f W lam eta x (l - 1) i -
      eta • TauCeti.hessianOperator (f i) (x i) (dobocDir f W lam eta x (l - 1) i) +
      (eta / lam) •
        ∑ j ∈ insert i (G.neighborFinset i), W i j • dobocDir f W lam eta x (l - 1) j := by
  conv_lhs => rw [← Nat.sub_add_cancel hl]
  exact dobocDir_succ_apply_of_isConsensusWeight f hGW lam eta x (l - 1) i

/-- Agent `i`'s outer state update `x_{k+1}^i = x_k^i - \hat g_k^i(x_k)` in the DOBOC algorithm. -/
theorem dobocIter_succ_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x₀ : MultiAgentSpace n p)
    (k : ℕ) (i : Fin n) :
    dobocIter f W lam eta x₀ (k + 1) i =
      dobocIter f W lam eta x₀ k i -
        dobocDir f W lam eta (dobocIter f W lam eta x₀ k) k i := by
  rw [dobocIter_succ, dobocStep_apply, PiLp.sub_apply]

/-- Closed-form Neumann/geometric operator-sum representation of `dobocDir`. -/
theorem dobocDir_eq_sum_pow {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p) (l : ℕ) :
    dobocDir f W lam eta x l =
      eta • (∑ j ∈ Finset.range (l + 1),
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • (networkHess f x + lam⁻¹ • (1 - consensusMix (p := p) W))) ^ j)
        (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) := by
  set B : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p :=
    1 - eta • (networkHess f x + lam⁻¹ • (1 - consensusMix (p := p) W))
  set v : MultiAgentSpace n p :=
    networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x
  induction l with
  | zero =>
    rw [dobocDir_zero, Finset.range_one, Finset.sum_singleton, pow_zero, one_apply_eq_self]
  | succ l ih =>
    rw [dobocDir_succ, ih, map_smul, ← smul_add, Finset.sum_range_succ' _ (l + 1), pow_zero,
      add_apply, one_apply_eq_self, add_comm (v : _)]
    congr 2
    rw [sum_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', mul_apply_eq_comp]

/-- Closed-form geometric operator-sum representation of `dobocDir` in terms of `penaltyObj`
gradient and Hessian operator. -/
theorem dobocDir_eq_sum_pow_penaltyObj {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam eta : ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : MultiAgentSpace n p) (l : ℕ) :
    dobocDir f W lam eta x l =
      eta • (∑ j ∈ Finset.range (l + 1),
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j)
        (gradient (penaltyObj f W lam) x) := by
  have hdiff : ∀ i, DifferentiableAt ℝ (f i) (x i) :=
    fun i ↦ (hf i).differentiable (by norm_num) (x i)
  rw [dobocDir_eq_sum_pow, gradient_penaltyObj hW lam hdiff, hessianOperator_penaltyObj hW lam hf x]

/-- At any critical point `gradient (penaltyObj f W lam) x = 0`, all DOBOC inner directions vanish
when `W` is symmetric and each `f i` is `C²`. -/
theorem dobocDir_eq_zero_of_gradient_penaltyObj_eq_zero {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {x : MultiAgentSpace n p} (hgrad : gradient (penaltyObj f W lam) x = 0) (l : ℕ) :
    dobocDir f W lam eta x l = 0 := by
  rw [dobocDir_eq_sum_pow_penaltyObj hW lam eta hf x l, hgrad, map_zero, smul_zero]

/-- Any critical point of `penaltyObj f W lam` is a fixed point of `dobocStep`. -/
theorem dobocStep_eq_self_of_gradient_penaltyObj_eq_zero {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {x : MultiAgentSpace n p} (hgrad : gradient (penaltyObj f W lam) x = 0) (k : ℕ) :
    dobocStep f W lam eta k x = x := by
  rw [dobocStep_apply, dobocDir_eq_zero_of_gradient_penaltyObj_eq_zero hW lam eta hf hgrad k,
    sub_zero]

private lemma sum_range_pow_mul_one_sub {R : Type*} [Ring R] (B : R) (m : ℕ) :
    (∑ j ∈ Finset.range m, B ^ j) * (1 - B) = 1 - B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/-- Telescoped inverse-Hessian representation of `dobocDir`: when `e` represents the invertible
operator `networkHess f x + lam⁻¹ • (1 - consensusMix W)`,
`dobocDir f W lam eta x k = (1 - (1 - eta • e) ^ (k + 1)) (e.symm (...))`. -/
theorem dobocDir_eq_one_sub_pow_inv {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      networkHess f x + lam⁻¹ • (1 - consensusMix W)) (k : ℕ) :
    dobocDir f W lam eta x k =
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p)) ^ (k + 1))
        (e.symm (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x)) := by
  set A : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := e.toContinuousLinearMap
  set B : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := 1 - eta • A
  set v : MultiAgentSpace n p :=
    networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x
  have h1sub : 1 - B = eta • A := by simp [B]
  have htele : (∑ j ∈ Finset.range (k + 1), B ^ j) * (eta • A) = 1 - B ^ (k + 1) := by
    rw [← h1sub]
    exact sum_range_pow_mul_one_sub B (k + 1)
  have happ := DFunLike.congr_fun htele (e.symm v)
  rw [mul_apply_eq_comp, smul_apply,
    show A (e.symm v) = v from e.apply_symm_apply v, map_smul] at happ
  rw [dobocDir_eq_sum_pow, ← he]
  exact happ

/-- Penalty-calculus form of the telescoped inverse-Hessian representation of `dobocDir`. -/
theorem dobocDir_eq_one_sub_pow_inv_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x : MultiAgentSpace n p)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      TauCeti.hessianOperator (penaltyObj f W lam) x) (k : ℕ) :
    dobocDir f W lam eta x k =
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ (k + 1))
        (e.symm (gradient (penaltyObj f W lam) x)) := by
  have hdiff : ∀ i, DifferentiableAt ℝ (f i) (x i) :=
    fun i ↦ (hf i).differentiable (by norm_num) (x i)
  have he' : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      networkHess f x + lam⁻¹ • (1 - consensusMix W) :=
    he.trans (hessianOperator_penaltyObj hW lam hf x)
  rw [dobocDir_eq_one_sub_pow_inv f W lam eta x he' k,
    ← gradient_penaltyObj hW lam hdiff, ← he]

/-- Setting `eta = lam` and `k = 0` in `dobocStep` recovers decentralized gradient descent
`dgdStep f W lam x` whenever `W` is symmetric and each `f i` is differentiable at `x i`. -/
theorem dobocStep_zero_eq_dgdStep {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    dobocStep f W lam lam 0 x = dgdStep f W lam x := by
  rw [dobocStep_apply, dobocDir_zero_eq_penaltyGrad hW lam lam hf, dgdStep_def]

private lemma norm_pow_succ_le {R : Type*} [SeminormedRing R] (B : R) (k : ℕ) :
    ‖B ^ (k + 1)‖ ≤ ‖B‖ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ B (k + 1), pow_succ ‖B‖ (k + 1)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg B))

/-- When `‖1 - eta • e‖ < 1`, the DOBOC inner direction sequence `k ↦ dobocDir f W lam eta x k`
converges to the exact inverse-Hessian Newton direction `e.symm (∇ h(x) + lam⁻¹ • (I - Z) x)`. -/
theorem tendsto_dobocDir_newtonStep {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (x : MultiAgentSpace n p)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      networkHess f x + lam⁻¹ • (1 - consensusMix W))
    (hnorm : ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
      eta • (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p)‖ < 1) :
    Tendsto (dobocDir f W lam eta x) atTop
      (𝓝 (e.symm (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x))) := by
  set B : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := 1 - eta • e.toContinuousLinearMap
  set z : MultiAgentSpace n p :=
    e.symm (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x)
  have hpow0 : Tendsto (fun k : ℕ ↦ ‖B‖ ^ (k + 1) * ‖z‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hnorm).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖z‖
  have hBz : Tendsto (fun k : ℕ ↦ (B ^ (k + 1)) z) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (ContinuousLinearMap.le_opNorm (B ^ (k + 1)) z).trans
      (mul_le_mul_of_nonneg_right (norm_pow_succ_le B k) (norm_nonneg z))) hpow0
  have heq : dobocDir f W lam eta x = fun k ↦ z - (B ^ (k + 1)) z := by
    ext k
    rw [dobocDir_eq_one_sub_pow_inv f W lam eta x he k, sub_apply, one_apply_eq_self]
  rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub hBz

/-- Penalty-calculus form of `tendsto_dobocDir_newtonStep`: when `‖1 - eta • ∇² F(x)‖ < 1`,
`dobocDir f W lam eta x` converges to the exact Newton step `e.symm (gradient (penaltyObj ...) x)`
of `penaltyObj f W lam`. -/
theorem tendsto_dobocDir_newtonStep_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x : MultiAgentSpace n p)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      TauCeti.hessianOperator (penaltyObj f W lam) x)
    (hnorm : ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
      eta • TauCeti.hessianOperator (penaltyObj f W lam) x‖ < 1) :
    Tendsto (dobocDir f W lam eta x) atTop
      (𝓝 (e.symm (gradient (penaltyObj f W lam) x))) := by
  have hdiff : ∀ i, DifferentiableAt ℝ (f i) (x i) :=
    fun i ↦ (hf i).differentiable (by norm_num) (x i)
  rw [gradient_penaltyObj hW lam hdiff]
  exact tendsto_dobocDir_newtonStep f W lam eta x
    (he.trans (hessianOperator_penaltyObj hW lam hf x)) (by rwa [he])

/-! ### Section III.B: Distributed Implementation and Closed Forms of DOBOC-`K` -/

/-- Agent `i` component of `dobocKStep`. -/
theorem dobocKStep_component_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ)
    (x : MultiAgentSpace n p) (i : Fin n) :
    dobocKStep f W lam eta K x i = x i - dobocDir f W lam eta x (K - 1) i := by
  rw [dobocKStep_apply, PiLp.sub_apply]

/-- Agent `i`'s outer state update `x_{k+1}^i = x_k^i - \hat g_{K-1}^i(x_k)` in the DOBOC-`K`
algorithm. -/
theorem dobocKIter_succ_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) (K : ℕ) (x₀ : MultiAgentSpace n p)
    (k : ℕ) (i : Fin n) :
    dobocKIter f W lam eta K x₀ (k + 1) i =
      dobocKIter f W lam eta K x₀ k i -
        dobocDir f W lam eta (dobocKIter f W lam eta K x₀ k) (K - 1) i := by
  rw [dobocKIter_succ, dobocKStep_component_apply]

/-- Distributed closed-neighborhood formula for `dobocKStep` at communication budget `K = 1`
under `IsConsensusWeight G W`. -/
theorem dobocKStep_one_apply_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    (x : MultiAgentSpace n p) (i : Fin n) [Fintype (G.neighborSet i)] :
    dobocKStep f W lam eta 1 x i =
      x i - eta • (gradient (f i) (x i) +
        lam⁻¹ • (x i - ∑ j ∈ insert i (G.neighborFinset i), W i j • x j)) := by
  rw [dobocKStep_component_apply, Nat.sub_self,
    dobocDir_zero_apply_of_isConsensusWeight f hGW lam eta x i]

/-- Distributed closed-neighborhood formula for `dobocKIter` at `K = 1` under
`IsConsensusWeight G W`. -/
theorem dobocKIter_one_succ_apply_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    (x₀ : MultiAgentSpace n p) (k : ℕ) (i : Fin n) [Fintype (G.neighborSet i)] :
    dobocKIter f W lam eta 1 x₀ (k + 1) i =
      dobocKIter f W lam eta 1 x₀ k i -
        eta • (gradient (f i) (dobocKIter f W lam eta 1 x₀ k i) +
          lam⁻¹ • (dobocKIter f W lam eta 1 x₀ k i -
            ∑ j ∈ insert i (G.neighborFinset i),
              W i j • dobocKIter f W lam eta 1 x₀ k j)) := by
  rw [dobocKIter_succ, dobocKStep_one_apply_of_isConsensusWeight f hGW lam eta _ i]

/-- Distributed closed-neighborhood expansion of `dobocKStep` for `2 ≤ K` in terms of
`dobocDir f W lam eta x (K - 2)` under `IsConsensusWeight G W`. -/
theorem dobocKStep_apply_of_two_le_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    {K : ℕ} (hK : 2 ≤ K) (x : MultiAgentSpace n p) (i : Fin n) [Fintype (G.neighborSet i)] :
    dobocKStep f W lam eta K x i =
      x i -
        (eta • (gradient (f i) (x i) +
          lam⁻¹ • (x i - ∑ j ∈ insert i (G.neighborFinset i), W i j • x j)) +
        (1 - eta / lam) • dobocDir f W lam eta x (K - 2) i -
        eta • TauCeti.hessianOperator (f i) (x i) (dobocDir f W lam eta x (K - 2) i) +
        (eta / lam) •
          ∑ j ∈ insert i (G.neighborFinset i), W i j • dobocDir f W lam eta x (K - 2) j) := by
  rw [dobocKStep_component_apply,
    dobocDir_pos_apply_of_isConsensusWeight f hGW lam eta x (by omega : 1 ≤ K - 1) i,
    Nat.sub_sub]

/-- Distributed closed-neighborhood expansion of `dobocKIter` for `2 ≤ K` under
`IsConsensusWeight G W`. -/
theorem dobocKIter_succ_apply_of_two_le_of_isConsensusWeight {n p : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hGW : IsConsensusWeight G W) (lam eta : ℝ)
    {K : ℕ} (hK : 2 ≤ K) (x₀ : MultiAgentSpace n p) (k : ℕ) (i : Fin n)
    [Fintype (G.neighborSet i)] :
    dobocKIter f W lam eta K x₀ (k + 1) i =
      dobocKIter f W lam eta K x₀ k i -
        (eta • (gradient (f i) (dobocKIter f W lam eta K x₀ k i) +
          lam⁻¹ • (dobocKIter f W lam eta K x₀ k i -
            ∑ j ∈ insert i (G.neighborFinset i),
              W i j • dobocKIter f W lam eta K x₀ k j)) +
        (1 - eta / lam) •
          dobocDir f W lam eta (dobocKIter f W lam eta K x₀ k) (K - 2) i -
        eta • TauCeti.hessianOperator (f i) (dobocKIter f W lam eta K x₀ k i)
          (dobocDir f W lam eta (dobocKIter f W lam eta K x₀ k) (K - 2) i) +
        (eta / lam) •
          ∑ j ∈ insert i (G.neighborFinset i),
            W i j • dobocDir f W lam eta (dobocKIter f W lam eta K x₀ k) (K - 2) j) := by
  rw [dobocKIter_succ, dobocKStep_apply_of_two_le_of_isConsensusWeight f hGW lam eta hK _ i]

/-- Setting `K = 1` and `eta = lam` in `dobocKStep` recovers decentralized gradient descent
`dgdStep f W lam x` whenever `W` is symmetric and each `f i` is differentiable at `x i`. -/
theorem dobocKStep_one_eq_dgdStep {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ) {x : MultiAgentSpace n p}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    dobocKStep f W lam lam 1 x = dgdStep f W lam x := by
  rw [dobocKStep_apply, Nat.sub_self, ← dobocStep_apply, dobocStep_zero_eq_dgdStep hW lam hf]

/-- At `K = 1` and `eta = lam`, `dobocKIter` coincides with the iterated `dgdStep` trajectory. -/
theorem dobocKIter_one_eq_iterate_dgdStep {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (lam : ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) (x₀ : MultiAgentSpace n p) (k : ℕ) :
    dobocKIter f W lam lam 1 x₀ k = (dgdStep f W lam)^[k] x₀ := by
  have hstep : dobocKStep f W lam lam 1 = dgdStep f W lam :=
    funext fun x ↦ dobocKStep_one_eq_dgdStep hW lam fun i ↦ hf i (x i)
  rw [dobocKIter_eq_iterate, hstep]

/-- Geometric operator-sum representation of `dobocKStep` for `1 ≤ K`. -/
theorem dobocKStep_eq_sub_sum_pow {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (x : MultiAgentSpace n p) :
    dobocKStep f W lam eta K x =
      x - eta • (∑ j ∈ Finset.range K,
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • (networkHess f x + lam⁻¹ • (1 - consensusMix (p := p) W))) ^ j)
        (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x) := by
  rw [dobocKStep_apply, dobocDir_eq_sum_pow, Nat.sub_add_cancel hK]

/-- Penalty-calculus geometric operator-sum representation of `dobocKStep` for `1 ≤ K`. -/
theorem dobocKStep_eq_sub_sum_pow_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {K : ℕ} (hK : 1 ≤ K) (x : MultiAgentSpace n p) :
    dobocKStep f W lam eta K x =
      x - eta • (∑ j ∈ Finset.range K,
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ j)
        (gradient (penaltyObj f W lam) x) := by
  rw [dobocKStep_apply, dobocDir_eq_sum_pow_penaltyObj hW lam eta hf x (K - 1),
    Nat.sub_add_cancel hK]

/-- Telescoped inverse-Hessian representation of `dobocKStep` for `1 ≤ K`. -/
theorem dobocKStep_eq_sub_one_sub_pow_inv {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam eta : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (x : MultiAgentSpace n p)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      networkHess f x + lam⁻¹ • (1 - consensusMix W)) :
    dobocKStep f W lam eta K x =
      x - ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p)) ^ K)
        (e.symm (networkGrad (fun i ↦ gradient (f i)) x + lam⁻¹ • (1 - consensusMix W) x)) := by
  rw [dobocKStep_apply, dobocDir_eq_one_sub_pow_inv f W lam eta x he (K - 1),
    Nat.sub_add_cancel hK]

/-- Centralized inverse-Hessian form of `dobocKStep` for `1 ≤ K`:
`dobocKStep f W lam eta K x = x - (1 - (1 - eta • ∇² F(x)) ^ K) (e.symm (∇ F(x)))`. -/
theorem dobocKStep_eq_sub_one_sub_pow_inv_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {K : ℕ} (hK : 1 ≤ K) (x : MultiAgentSpace n p)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      TauCeti.hessianOperator (penaltyObj f W lam) x) :
    dobocKStep f W lam eta K x =
      x - ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) x) ^ K)
        (e.symm (gradient (penaltyObj f W lam) x)) := by
  rw [dobocKStep_apply, dobocDir_eq_one_sub_pow_inv_penaltyObj hW lam eta hf x he (K - 1),
    Nat.sub_add_cancel hK]

/-- Centralized inverse-Hessian update equation along `dobocKIter` for `1 ≤ K`. -/
theorem dobocKIter_succ_eq_sub_one_sub_pow_inv_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {K : ℕ} (hK : 1 ≤ K) (x₀ : MultiAgentSpace n p) (k : ℕ)
    {e : MultiAgentSpace n p ≃L[ℝ] MultiAgentSpace n p}
    (he : (e : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) =
      TauCeti.hessianOperator (penaltyObj f W lam) (dobocKIter f W lam eta K x₀ k)) :
    dobocKIter f W lam eta K x₀ (k + 1) =
      dobocKIter f W lam eta K x₀ k -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam)
              (dobocKIter f W lam eta K x₀ k)) ^ K)
          (e.symm (gradient (penaltyObj f W lam) (dobocKIter f W lam eta K x₀ k))) := by
  rw [dobocKIter_succ, dobocKStep_eq_sub_one_sub_pow_inv_penaltyObj hW lam eta hf hK _ he]

/-- Any critical point of `penaltyObj f W lam` is a fixed point of `dobocKStep`. -/
theorem dobocKStep_eq_self_of_gradient_penaltyObj_eq_zero {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (K : ℕ)
    {x : MultiAgentSpace n p} (hgrad : gradient (penaltyObj f W lam) x = 0) :
    dobocKStep f W lam eta K x = x := by
  rw [dobocKStep_apply,
    dobocDir_eq_zero_of_gradient_penaltyObj_eq_zero hW lam eta hf hgrad (K - 1), sub_zero]

end DOBOCAlgorithms

end Optimization

end Papers.arxiv_2409_12392

end
