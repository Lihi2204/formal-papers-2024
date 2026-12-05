/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.EnvelopesAndKKT
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.StochasticApproximation.VarianceReduction

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.PowersetCard
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Uniform.Permutation

/-!
# Algorithm 1: Shuffling Estimators and Per-Epoch Descent

Formalizes **Algorithm 1** (`alg:SGM1`) inner-loop updates, shuffling gradient estimators,
without-replacement variance bounds, inner-loop drift estimates, and the one-epoch proximal
descent lemma from Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based Methods for
Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0); main
multi-epoch convergence theorems and KKT complexity bounds are in `Alg1Main.lean`.

## Main declarations

- **Algorithm 1 state and epoch transitions**:
  `NLSetup.alg1Option1FEst`, `NLSetup.alg1Option2FEst`, `NLSetup.alg1GradEst`,
  `NLSetup.Alg1EpochTrace`, `NLSetup.IsAlg1Epoch`.
- **Shuffling estimator bounds** (`le:key_estimates_det`, `le:key_estimates_rand`):
  `NLSetup.alg1Option1FEst_sub_FAvg_sq_le`, `NLSetup.alg1GradEst_sub_gradPhiGammaUpper_sq_le_vec`,
  `NLSetup.alg1GradEst_avg_det_full_le`, `NLSetup.alg1GradEst_avg_det_le`,
  `NLSetup.integral_uniformMeasure_perm_adjointPrefix_sq_le`, `NLSetup.alg1GradEst_avg_rand_le`.
- **Inner-loop drift & per-epoch descent** (`le:ShGD_main_est1`, `la:phi_bound`):
  `NLSetup.alg1_drift_det_le`, `NLSetup.alg1_drift_rand_le`, `NLSetup.alg1_descent_per_epoch`.

## Source correspondence

- `sections/SGM_main_paper_alg1.tex`: `Algorithm~\ref{alg:SGM1}`,
  `\eqref{eq:approxi_Ft}`–`\eqref{eq:approxi_Ftb}`, `\eqref{eq:approx_grad_Phi}`.
- `suppdocs/SGM_supp_docs_part2.tex`: `Lemma~\ref{le:key_estimates_det}`,
  `Lemma~\ref{le:key_estimates_rand}`, `Lemma~\ref{le:ShGD_main_est1}`,
  `Lemma~\ref{la:phi_bound}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

namespace NLSetup

variable {p q m n : ℕ} (S : NLSetup p q m n)

/-! ### Algorithm 1 inner-loop updates and shuffling gradient estimators -/

/-- **Option 1** (`\eqref{eq:approxi_Ft}`) outer-map estimator after $i$ inner steps along
permutation $\pi$ from base point $w_0$ with inner iterates $w_0, w_1, \dots, w_{n-1}$:
$F_i := \frac{1}{n} \bigl( \sum_{j < i} F_{\pi(j)}(w_j) + \sum_{j \ge i} F_{\pi(j)}(w_0) \bigr)$
(represented at step index $i \in \{0, \dots, n\}$; at $i \le n$, uses the first $i$ inner
iterates `wInner ⟨j, ...⟩` and the remaining $n - i$ at `w₀`). -/
def alg1Option1FEst (π : Equiv.Perm (Fin n)) (w₀ : Euc p) (wInner : Fin n → Euc p)
    (i : ℕ) : Euc m :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n,
    if (j : ℕ) < i then S.FComp (π j) (wInner j) else S.FComp (π j) w₀

@[grind =]
theorem alg1Option1FEst_apply (π : Equiv.Perm (Fin n)) (w₀ : Euc p) (wInner : Fin n → Euc p)
    (i : ℕ) :
    S.alg1Option1FEst π w₀ wInner i =
      ((n : ℝ)⁻¹) • ∑ j : Fin n,
        if (j : ℕ) < i then S.FComp (π j) (wInner j) else S.FComp (π j) w₀ := by rfl

/-- **Option 2** (`\eqref{eq:approxi_Ftb}`) exact full-batch outer-map evaluation $F_i := F(w_0)$.
-/
def alg1Option2FEst (w₀ : Euc p) (_wInner : Fin n → Euc p) (_i : ℕ) : Euc m :=
  S.FAvg w₀

@[grind =]
theorem alg1Option2FEst_apply (w₀ : Euc p) (wInner : Fin n → Euc p) (i : ℕ) :
    S.alg1Option2FEst w₀ wInner i = S.FAvg w₀ := by rfl

/-- Shuffling hyper-gradient estimator `\eqref{eq:approx_grad_Phi}` at step $i \in \mathrm{Fin}\,n$:
$\widetilde{\nabla}\Phi_\gamma(w_i) := J_{\hat{\pi}(i)}(w_i)^\top \nabla\phi_\gamma(F_i)$. -/
def alg1GradEst (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m))
    (γ : ℝ) (πHat : Equiv.Perm (Fin n)) (FEst : Euc m) (wPt : Euc p) (i : Fin n) : Euc p :=
  (JComp (πHat i) wPt).adjoint (S.gradPhiGamma γ FEst)

@[grind =]
theorem alg1GradEst_apply (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m))
    (γ : ℝ) (πHat : Equiv.Perm (Fin n)) (FEst : Euc m) (wPt : Euc p) (i : Fin n) :
    S.alg1GradEst JComp γ πHat FEst wPt i =
      (JComp (πHat i) wPt).adjoint (S.gradPhiGamma γ FEst) := by rfl

/-- Inner loop of **Algorithm 1** (`alg:SGM1`) generating $w_0^{(t)}, \dots, w_n^{(t)}$
and outer proximal step $\widetilde{w}_t := \mathrm{prox}_{\eta f}(w_n^{(t)})$. -/
structure Alg1EpochTrace (p m n : ℕ) where
  /-- Outer permutation $\pi^{(t)}$ (used in Option 1's $F_i^{(t)}$). -/
  pi : Equiv.Perm (Fin n)
  /-- Shuffling gradient permutation $\hat{\pi}^{(t)}$. -/
  piHat : Equiv.Perm (Fin n)
  /-- Inner iterates $w_0, w_1, \dots, w_n$ indexed by `Fin (n + 1)`. -/
  wInner : Fin (n + 1) → Euc p
  /-- Outer-map estimates $F_i^{(t)}$ used at inner step $i \in \mathrm{Fin}\,n$. -/
  FEst : Fin n → Euc m
  /-- Hyper-gradient estimates $\widetilde{\nabla}\Phi_\gamma(w_i^{(t)})$
  at $i \in \mathrm{Fin}\,n$. -/
  gradEst : Fin n → Euc p
  /-- Epoch proximal output $\widetilde{w}_t$. -/
  wNext : Euc p

/-- Well-formed execution predicate for one epoch of **Algorithm 1** (`alg:SGM1`) starting at
`wPrev` with learning rate `η`, smoothing `γ`, and either Option 1 (`useOpt1 = true`) or
Option 2 (`useOpt1 = false`). At 0-indexed inner step `i : Fin n` (representing 1-indexed
iteration `i + 1`), Option 1 evaluates
`S.alg1Option1FEst tr.pi wPrev (fun j ↦ tr.wInner j.castSucc) ((i : ℕ) + 1)`. -/
@[expose] def IsAlg1Epoch (JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m))
    (γ : ℝ) (η : ℝ≥0) (useOpt1 : Bool) (wPrev : Euc p) (tr : Alg1EpochTrace p m n) : Prop :=
  tr.wInner 0 = wPrev ∧
  (∀ i : Fin n,
    tr.FEst i =
      (if useOpt1 then S.alg1Option1FEst tr.pi wPrev (fun j ↦ tr.wInner j.castSucc) ((i : ℕ) + 1)
        else S.FAvg wPrev) ∧
    tr.gradEst i = S.alg1GradEst JComp γ tr.piHat (tr.FEst i) (tr.wInner i.castSucc) i ∧
    tr.wInner i.succ = tr.wInner i.castSucc - ((η : ℝ) / n) • tr.gradEst i) ∧
  tr.wNext = proximalOp S.f η (tr.wInner ⟨n, Nat.lt_succ_self n⟩)

theorem IsAlg1Epoch.wInner_eq_sub_sum {S : NLSetup p q m n}
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {γ : ℝ} {η : ℝ≥0} {useOpt1 : Bool} {wPrev : Euc p} {tr : Alg1EpochTrace p m n}
    (he : S.IsAlg1Epoch JComp γ η useOpt1 wPrev tr) (k : ℕ) (hk : k ≤ n) :
    tr.wInner ⟨k, Nat.lt_succ_of_le hk⟩ =
      wPrev - ((η : ℝ) / n) • ∑ j : Fin n, if (j : ℕ) < k then tr.gradEst j else 0 := by
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, he.1]
    simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hk_lt : k < n := hk
    let fk : Fin n := ⟨k, hk_lt⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = fk.succ := rfl
    have hcast : fk.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
    rw [hsucc, (he.2.1 fk).2.2, hcast, ih hk_le]
    have hsplit : (∑ j : Fin n, if (j : ℕ) < k + 1 then tr.gradEst j else 0) =
        (∑ j : Fin n, if (j : ℕ) < k then tr.gradEst j else 0) + tr.gradEst fk := by
      have hterm : ∀ j : Fin n,
          (if (j : ℕ) < k + 1 then tr.gradEst j else 0) =
            (if (j : ℕ) < k then tr.gradEst j else 0) +
              (if j = fk then tr.gradEst j else 0) := by
        intro j
        by_cases hj : j = fk
        · subst hj; simp [fk]
        · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          have hiff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
          simp [hj, hiff]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit, smul_add]
    abel

/-! ### Deterministic and randomized permutation estimates (`le:key_estimates_det`,
`le:key_estimates_rand`) -/

/-- **Lemma B.1 (`le:key_estimates_det`) (a)**: For both Option 1 and Option 2, the outer-map
estimate $F_i^{(t)}$ satisfies
$\|F_i^{(t)} - F(w_0^{(t)})\|^2 \le \frac{M_F^2}{n} \sum_{j=0}^{n-1} \|w_j^{(t)} - w_0^{(t)}\|^2$.
-/
theorem alg1Option1FEst_sub_FAvg_sq_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (π : Equiv.Perm (Fin n)) (w₀ : Euc p) (wInner : Fin n → Euc p) (i : ℕ) (_hi : i ≤ n) :
    ‖S.alg1Option1FEst π w₀ wInner i - S.FAvg w₀‖ ^ 2 ≤
      (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ j : Fin n, ‖wInner j - w₀‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn.ne'
  have hMF0 := hA1.MFMax_nonneg
  have hFAvg_perm : S.FAvg w₀ = ((n : ℝ)⁻¹) • ∑ j : Fin n, S.FComp (π j) w₀ := by
    rw [FAvg_apply]
    congr 1
    exact (Equiv.sum_comp π fun k ↦ S.FComp k w₀).symm
  have hdiff : S.alg1Option1FEst π w₀ wInner i - S.FAvg w₀ =
      ((n : ℝ)⁻¹) • ∑ j : Fin n,
        if (j : ℕ) < i then (S.FComp (π j) (wInner j) - S.FComp (π j) w₀) else 0 := by
    rw [alg1Option1FEst_apply, hFAvg_perm, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 2
    ext j
    split_ifs <;> simp
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    mul_pow]
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i
  have hs_sum : (∑ j : Fin n,
      if (j : ℕ) < i then S.FComp (π j) (wInner j) - S.FComp (π j) w₀ else 0) =
      ∑ j ∈ s, (S.FComp (π j) (wInner j) - S.FComp (π j) w₀) :=
    (Finset.sum_filter (fun j : Fin n ↦ (j : ℕ) < i)
      (fun j : Fin n ↦ S.FComp (π j) (wInner j) - S.FComp (π j) w₀)).symm
  have hs_card : s.card ≤ n := by
    calc s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  have hcs := sq_sum_le_card_mul_sum_sq (s := s)
    (f := fun j : Fin n ↦ ‖S.FComp (π j) (wInner j) - S.FComp (π j) w₀‖)
  have hnorm_le : ‖∑ j ∈ s, (S.FComp (π j) (wInner j) - S.FComp (π j) w₀)‖ ^ 2 ≤
      (∑ j ∈ s, ‖S.FComp (π j) (wInner j) - S.FComp (π j) w₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hcomp_sq : ∑ j ∈ s, ‖S.FComp (π j) (wInner j) - S.FComp (π j) w₀‖ ^ 2 ≤
      AssumptionA1.MFMax MFcomp S.hn ^ 2 * ∑ j : Fin n, ‖wInner j - w₀‖ ^ 2 := by
    calc ∑ j ∈ s, ‖S.FComp (π j) (wInner j) - S.FComp (π j) w₀‖ ^ 2
        ≤ ∑ j ∈ s, (AssumptionA1.MFMax MFcomp S.hn * ‖wInner j - w₀‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact hA1.FComp_lipschitz (π j) (wInner j) w₀
      _ ≤ ∑ j : Fin n, (AssumptionA1.MFMax MFcomp S.hn * ‖wInner j - w₀‖) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = AssumptionA1.MFMax MFcomp S.hn ^ 2 * ∑ j : Fin n, ‖wInner j - w₀‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  have hs_cardR : (s.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_card
  have hchain : ‖∑ j ∈ s, (S.FComp (π j) (wInner j) - S.FComp (π j) w₀)‖ ^ 2 ≤
      (n : ℝ) * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ∑ j : Fin n, ‖wInner j - w₀‖ ^ 2) := by
    have hnonneg : 0 ≤ ∑ j ∈ s, ‖S.FComp (π j) (wInner j) - S.FComp (π j) w₀‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hnorm_le.trans (hcs.trans (le_trans
      (mul_le_mul_of_nonneg_right hs_cardR hnonneg)
      (mul_le_mul_of_nonneg_left hcomp_sq (Nat.cast_nonneg n))))
  rw [hs_sum]
  have hmul := mul_le_mul_of_nonneg_left hchain (sq_nonneg (n : ℝ)⁻¹)
  calc (n : ℝ)⁻¹ ^ 2 * ‖∑ j ∈ s, (S.FComp (π j) (wInner j) - S.FComp (π j) w₀)‖ ^ 2
      ≤ (n : ℝ)⁻¹ ^ 2 *
          ((n : ℝ) * (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ∑ j : Fin n, ‖wInner j - w₀‖ ^ 2)) :=
        hmul
    _ = (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ j : Fin n, ‖wInner j - w₀‖ ^ 2 := by
        field_simp [hn0]

/-- General decomposition for `‖(k : ℝ)⁻¹ • ∑ j ∈ s, alg1GradEst ... j - gradPhiGammaUpper w₀‖²`
over any nonempty subset `s : Finset (Fin n)` (used at prefixes `s = {0..i-1}` and `s = univ`).
Keeps the zero-mean variance term in vector form
`4 * ‖(#s)⁻¹ • ∑ j ∈ s, (J_{πHat j} w₀ - J₀)ᵀ g₀‖²`,
which is bounded deterministically by `2 * C₂ * ‖dB‖²` and in expectation under a uniform random
permutation $\hat{\pi}$ by `2 * C₂ * σ_J² / #s` via Hilbert-space without-replacement variance
reduction. -/
theorem alg1GradEst_sub_gradPhiGammaUpper_sq_le_vec
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (_hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (_hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (πHat : Equiv.Perm (Fin n)) (w₀ : Euc p) (wInner : Fin n → Euc p) (FEst : Fin n → Euc m)
    (hF : ∀ j : Fin n, ‖FEst j - S.FAvg w₀‖ ^ 2 ≤
      (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2)
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    ‖((s.card : ℝ)⁻¹) • ∑ j ∈ s, S.alg1GradEst JComp γ πHat (FEst j) (wInner j) j -
        S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 ≤
      (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
          ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 +
        4 * ‖((s.card : ℝ)⁻¹) • ∑ j ∈ s,
          (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
            (S.gradPhiGamma γ (S.FAvg w₀))‖ ^ 2 := by
  intro C₁ C₂
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hs_ne : (s.card : ℝ) ≠ 0 := hs_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  have hMF0 := hA1.MFMax_nonneg
  have hLF0 := hA1.LFMax_nonneg
  set g₀ := S.gradPhiGamma γ (S.FAvg w₀)
  set J₀ := AssumptionA1.JAvg JComp w₀
  have hgrad₀_avg : S.gradPhiGammaUpper JComp γ w₀ =
      ((s.card : ℝ)⁻¹) • ∑ _j ∈ s, J₀.adjoint g₀ := by
    rw [gradPhiGammaUpper_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  let t1 : Euc p := ((s.card : ℝ)⁻¹) • ∑ j ∈ s,
    (JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)
  let t2A : Euc p := ((s.card : ℝ)⁻¹) • ∑ j ∈ s,
    (JComp (πHat j) (wInner j) - JComp (πHat j) w₀).adjoint g₀
  let t2B : Euc p := ((s.card : ℝ)⁻¹) • ∑ j ∈ s,
    (JComp (πHat j) w₀ - J₀).adjoint g₀
  have hsplit : ((s.card : ℝ)⁻¹) • ∑ j ∈ s, S.alg1GradEst JComp γ πHat (FEst j) (wInner j) j -
      S.gradPhiGammaUpper JComp γ w₀ = t1 + (t2A + t2B) := by
    rw [hgrad₀_avg, ← smul_sub, ← Finset.sum_sub_distrib]
    dsimp only [t1, t2A, t2B]
    rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 2
    ext j
    simp only [alg1GradEst_apply, map_sub, sub_apply]
    abel_nf
  have hyoung1 : ‖t1 + (t2A + t2B)‖ ^ 2 ≤ 2 * ‖t1‖ ^ 2 + 2 * ‖t2A + t2B‖ ^ 2 := by
    have h1 := norm_add_le t1 (t2A + t2B)
    have h2 : (‖t1‖ + ‖t2A + t2B‖) ^ 2 ≤ 2 * ‖t1‖ ^ 2 + 2 * ‖t2A + t2B‖ ^ 2 := by
      nlinarith [sq_nonneg (‖t1‖ - ‖t2A + t2B‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hyoung2 : 2 * ‖t2A + t2B‖ ^ 2 ≤ 4 * ‖t2A‖ ^ 2 + 4 * ‖t2B‖ ^ 2 := by
    have h1 := norm_add_le t2A t2B
    have h2 : (‖t2A‖ + ‖t2B‖) ^ 2 ≤ 2 * ‖t2A‖ ^ 2 + 2 * ‖t2B‖ ^ 2 := by
      nlinarith [sq_nonneg (‖t2A‖ - ‖t2B‖)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have hphi_lip := S.phiGammaReal_hasLipschitzGrad hμh hγ hpos
  have ht1_bd : 2 * ‖t1‖ ^ 2 ≤ (C₁ / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
    rw [show t1 = ((s.card : ℝ)⁻¹) • ∑ j ∈ s,
        (JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀) from rfl,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := s)
      (f := fun j : Fin n ↦
        ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖)
    have hnorm : ‖∑ j ∈ s,
        (JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖ ^ 2 ≤
        (∑ j ∈ s,
          ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hterm : ∀ j ∈ s,
        ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖ ^ 2 ≤
          (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) *
            ((AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2) := by
      intro j _
      have h1 : ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖ ≤
          AssumptionA1.MFMax MFcomp S.hn *
            (‖S.K‖ ^ 2 / (μh + γ) * ‖FEst j - S.FAvg w₀‖) := by
        calc ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖
            ≤ ‖(JComp (πHat j) (wInner j)).adjoint‖ * ‖S.gradPhiGamma γ (FEst j) - g₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖JComp (πHat j) (wInner j)‖ * ‖S.gradPhiGamma γ (FEst j) - g₀‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ AssumptionA1.MFMax MFcomp S.hn *
                (‖S.K‖ ^ 2 / (μh + γ) * ‖FEst j - S.FAvg w₀‖) := by
              refine mul_le_mul ((hA1.J_bounded _ _).trans (AssumptionA1.le_MFMax S.hn _))
                (hphi_lip.lipschitz (FEst j) (S.FAvg w₀)) (norm_nonneg _) hMF0
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (AssumptionA1.MFMax MFcomp S.hn *
            (‖S.K‖ ^ 2 / (μh + γ) * ‖FEst j - S.FAvg w₀‖)) ^ 2 =
          (AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) *
            ‖FEst j - S.FAvg w₀‖ ^ 2 := by
        field_simp [hpos.ne']
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hF j) (by positivity))
    have hsum_le : ∑ j ∈ s,
        ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖ ^ 2 ≤
        (s.card : ℝ) * ((AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) *
          ((AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2)) := by
      calc ∑ j ∈ s, ‖(JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖ ^ 2
          ≤ ∑ _j ∈ s, ((AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) *
              ((AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) *
                ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = (s.card : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hfin : 2 * ((s.card : ℝ)⁻¹ ^ 2 * ‖∑ j ∈ s,
        (JComp (πHat j) (wInner j)).adjoint (S.gradPhiGamma γ (FEst j) - g₀)‖ ^ 2) ≤
        2 * ((s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ((s.card : ℝ) *
          ((AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) *
            ((AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) *
              ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hnorm.trans (hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))))
        (sq_nonneg _)) (by norm_num)
    have hsimp : 2 * ((s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ((s.card : ℝ) *
        ((AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) *
          ((AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2))))) =
        (C₁ / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
      dsimp only [C₁]
      field_simp [hs_ne, hn_pos.ne', hpos.ne']
    exact hfin.trans_eq hsimp
  have ht2A_eq : t2A =
      (((s.card : ℝ)⁻¹) • ∑ j ∈ s, (JComp (πHat j) (wInner j) - JComp (πHat j) w₀)).adjoint
        g₀ := by
    refine ext_inner_right ℝ fun v ↦ ?_
    dsimp only [t2A]
    rw [real_inner_smul_left, sum_inner, ContinuousLinearMap.adjoint_inner_left,
      smul_apply, sum_apply, real_inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ContinuousLinearMap.adjoint_inner_left
      (JComp (πHat j) (wInner j) - JComp (πHat j) w₀) v g₀
  have ht2A_bd : 4 * ‖t2A‖ ^ 2 ≤
      (2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
        ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
    have hg₀_bd : ‖g₀‖ ≤ Mh * ‖S.K‖ := S.gradPhiGamma_norm_le hμh _hMh hγ hpos (S.FAvg w₀)
    let dA : Euc p →L[ℝ] Euc m :=
      ((s.card : ℝ)⁻¹) • ∑ j ∈ s, (JComp (πHat j) (wInner j) - JComp (πHat j) w₀)
    have h1 : ‖t2A‖ ≤ Mh * ‖S.K‖ * ‖dA‖ := by
      rw [ht2A_eq]
      calc ‖dA.adjoint g₀‖
          ≤ ‖dA.adjoint‖ * ‖g₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖dA‖ * ‖g₀‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖dA‖ * (Mh * ‖S.K‖) := mul_le_mul_of_nonneg_left hg₀_bd (norm_nonneg _)
        _ = Mh * ‖S.K‖ * ‖dA‖ := mul_comm _ _
    have h2 : 4 * ‖t2A‖ ^ 2 ≤ 2 * C₂ * ‖dA‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * ‖t2A‖ ^ 2 ≤ 4 * (Mh * ‖S.K‖ * ‖dA‖) ^ 2 := hmul
        _ = 2 * C₂ * ‖dA‖ ^ 2 := by dsimp only [C₂]; ring
    have hdA_bd : ‖dA‖ ^ 2 ≤ (AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
        ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
      dsimp only [dA]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := s)
        (f := fun j : Fin n ↦ ‖JComp (πHat j) (wInner j) - JComp (πHat j) w₀‖)
      have hnorm : ‖∑ j ∈ s, (JComp (πHat j) (wInner j) - JComp (πHat j) w₀)‖ ^ 2 ≤
          (∑ j ∈ s, ‖JComp (πHat j) (wInner j) - JComp (πHat j) w₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have hterm : ∑ j ∈ s, ‖JComp (πHat j) (wInner j) - JComp (πHat j) w₀‖ ^ 2 ≤
          AssumptionA1.LFMax LFcomp S.hn ^ 2 * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
        calc ∑ j ∈ s, ‖JComp (πHat j) (wInner j) - JComp (πHat j) w₀‖ ^ 2
            ≤ ∑ j ∈ s, (AssumptionA1.LFMax LFcomp S.hn * ‖wInner j - w₀‖) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              exact (hA1.J_lipschitz (πHat j) (wInner j) w₀).trans
                (mul_le_mul_of_nonneg_right (AssumptionA1.le_LFMax S.hn _) (norm_nonneg _))
          _ ≤ ∑ j : Fin n, (AssumptionA1.LFMax LFcomp S.hn * ‖wInner j - w₀‖) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦ sq_nonneg _
          _ = AssumptionA1.LFMax LFcomp S.hn ^ 2 * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
      have hfin := mul_le_mul_of_nonneg_left
        (hnorm.trans (hcs.trans (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _))))
        (sq_nonneg (s.card : ℝ)⁻¹)
      have hsimp : (s.card : ℝ)⁻¹ ^ 2 *
          ((s.card : ℝ) * (AssumptionA1.LFMax LFcomp S.hn ^ 2 * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2)) =
          (AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
        field_simp [hs_ne]
      exact hfin.trans_eq hsimp
    have hC₂0 : 0 ≤ 2 * C₂ := by dsimp only [C₂]; positivity
    exact h2.trans (by
      calc 2 * C₂ * ‖dA‖ ^ 2
          ≤ 2 * C₂ * ((AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
              ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2) := mul_le_mul_of_nonneg_left hdA_bd hC₂0
        _ = (2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
              ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by ring)
  rw [hsplit]
  calc ‖t1 + (t2A + t2B)‖ ^ 2
      ≤ 2 * ‖t1‖ ^ 2 + 2 * ‖t2A + t2B‖ ^ 2 := hyoung1
    _ ≤ 2 * ‖t1‖ ^ 2 + (4 * ‖t2A‖ ^ 2 + 4 * ‖t2B‖ ^ 2) := add_le_add le_rfl hyoung2
    _ ≤ (C₁ / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 +
          ((2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
            ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 + 4 * ‖t2B‖ ^ 2) :=
          add_le_add ht1_bd (add_le_add ht2A_bd le_rfl)
    _ = (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / s.card) *
          ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 + 4 * ‖t2B‖ ^ 2 := by ring

/-- **Lemma B.1 (`le:key_estimates_det`) (b), full epoch ($i = n$)**: for any permutations
$\pi, \hat{\pi}$, the epoch-average residual $\mathcal{T}_{[n]}$ satisfies
$\mathcal{T}_{[n]} \le \frac{1}{n} (C_1 + 2 C_2 L_F^2) \sum_{j=0}^{n-1} \|w_j - w_0\|^2$. -/
theorem alg1GradEst_avg_det_full_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (πHat : Equiv.Perm (Fin n)) (w₀ : Euc p) (wInner : Fin n → Euc p) (FEst : Fin n → Euc m)
    (hF : ∀ j : Fin n, ‖FEst j - S.FAvg w₀‖ ^ 2 ≤
      (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2) :
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    ‖((n : ℝ)⁻¹) • ∑ j : Fin n, S.alg1GradEst JComp γ πHat (FEst j) (wInner j) j -
        S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 ≤
      (n : ℝ)⁻¹ * (C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2) *
        ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by
  intro C₁ C₂
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
  have hgen := S.alg1GradEst_sub_gradPhiGammaUpper_sq_le_vec hA1 hμh hMh hMh0 hγ hpos
    πHat w₀ wInner FEst hF Finset.univ huniv
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hsum0 : ∑ j : Fin n,
      (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
        (S.gradPhiGamma γ (S.FAvg w₀)) = 0 := by
    have hlin : ∑ j : Fin n,
        (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp πHat fun k ↦ JComp k w₀,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        AssumptionA1.JAvg_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn.ne'
      rw [mul_inv_cancel₀ hn0, one_smul, sub_self]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [sum_inner, inner_zero_left]
    have hinner : ∑ i : Fin n,
        ⟪(JComp (πHat i) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
          (S.gradPhiGamma γ (S.FAvg w₀)), v⟫ =
        ⟪S.gradPhiGamma γ (S.FAvg w₀),
          (∑ i : Fin n, (JComp (πHat i) w₀ - AssumptionA1.JAvg JComp w₀)) v⟫ := by
      rw [sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ContinuousLinearMap.adjoint_inner_left
        (JComp (πHat i) w₀ - AssumptionA1.JAvg JComp w₀) v _
    rw [hinner, hlin, zero_apply, inner_zero_right]
  rw [hcard, hsum0, smul_zero, norm_zero, zero_pow two_ne_zero, mul_zero] at hgen
  calc ‖((n : ℝ)⁻¹) • ∑ j : Fin n, S.alg1GradEst JComp γ πHat (FEst j) (wInner j) j -
          S.gradPhiGammaUpper JComp γ w₀‖ ^ 2
      ≤ (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / n) *
          ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 + 0 := hgen
    _ = (n : ℝ)⁻¹ * (C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2) *
          ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 := by ring

private lemma card_prefixFinset {n i : ℕ} (hin : i ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i).card = i := by
  have hbij : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i) =
      Finset.image (fun k : Fin i ↦ ⟨k.1, k.2.trans_le hin⟩) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    · rintro ⟨k, hk⟩; rw [← hk]; exact k.2
  rw [hbij, Finset.card_image_of_injective _
      (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)),
    Finset.card_univ, Fintype.card_fin]

/-- **Lemma B.1 (`le:key_estimates_det`) (b), prefix $1 \le i \le n$**: for any permutations
$\pi, \hat{\pi}$, $\mathcal{T}_{[i]} \le
\bigl(\frac{C_1}{n} + \frac{2 C_2 L_F^2}{i}\bigr) \sum_{j=0}^{n-1} \|w_j - w_0\|^2
+ \frac{2 n C_2 \sigma_J^2}{i}$. -/
theorem alg1GradEst_avg_det_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (πHat : Equiv.Perm (Fin n)) (w₀ : Euc p) (wInner : Fin n → Euc p) (FEst : Fin n → Euc m)
    (hF : ∀ j : Fin n, ‖FEst j - S.FAvg w₀‖ ^ 2 ≤
      (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    ‖((i : ℝ)⁻¹) • ∑ j ∈ s, S.alg1GradEst JComp γ πHat (FEst j) (wInner j) j -
        S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 ≤
      (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / i) *
          ∑ r : Fin n, ‖wInner r - w₀‖ ^ 2 +
        2 * n * C₂ * sigmaJ ^ 2 / i := by
  intro s C₁ C₂
  have hs_card : s.card = i := card_prefixFinset hin
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by rw [hs_card]; exact hi1)
  have hgen := S.alg1GradEst_sub_gradPhiGammaUpper_sq_le_vec hA1 hμh hMh hMh0 hγ hpos
    πHat w₀ wInner FEst hF s hs_ne
  rw [hs_card] at hgen
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hvar : 4 * ‖((i : ℝ)⁻¹) • ∑ j ∈ s,
      (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
        (S.gradPhiGamma γ (S.FAvg w₀))‖ ^ 2 ≤
      2 * (n : ℝ) * C₂ * sigmaJ ^ 2 / i := by
    have hg₀_bd : ‖S.gradPhiGamma γ (S.FAvg w₀)‖ ≤ Mh * ‖S.K‖ :=
      S.gradPhiGamma_norm_le hμh hMh hγ hpos (S.FAvg w₀)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg i)), mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := s)
      (f := fun j : Fin n ↦
        ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
          (S.gradPhiGamma γ (S.FAvg w₀))‖)
    have hnorm : ‖∑ j ∈ s, (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
          (S.gradPhiGamma γ (S.FAvg w₀))‖ ^ 2 ≤
        (∑ j ∈ s, ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
          (S.gradPhiGamma γ (S.FAvg w₀))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    rw [hs_card] at hcs
    have hterm_le : ∑ j ∈ s, ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
          (S.gradPhiGamma γ (S.FAvg w₀))‖ ^ 2 ≤
        (Mh * ‖S.K‖) ^ 2 *
          ∑ j : Fin n, ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by
      calc ∑ j ∈ s, ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
              (S.gradPhiGamma γ (S.FAvg w₀))‖ ^ 2
          ≤ ∑ j ∈ s, (Mh * ‖S.K‖) ^ 2 *
              ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
                  (S.gradPhiGamma γ (S.FAvg w₀))‖ ≤
                (Mh * ‖S.K‖) * ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ := by
              calc ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
                      (S.gradPhiGamma γ (S.FAvg w₀))‖
                  ≤ ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint‖ *
                      ‖S.gradPhiGamma γ (S.FAvg w₀)‖ := ContinuousLinearMap.le_opNorm _ _
                _ = ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ *
                      ‖S.gradPhiGamma γ (S.FAvg w₀)‖ := by
                    rw [ContinuousLinearMap.adjoint.norm_map]
                _ ≤ ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ * (Mh * ‖S.K‖) :=
                    mul_le_mul_of_nonneg_left hg₀_bd (norm_nonneg _)
                _ = (Mh * ‖S.K‖) * ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ := mul_comm _ _
            calc ‖(JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint
                    (S.gradPhiGamma γ (S.FAvg w₀))‖ ^ 2
                ≤ ((Mh * ‖S.K‖) * ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = (Mh * ‖S.K‖) ^ 2 * ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by
                  ring
        _ ≤ ∑ j : Fin n, (Mh * ‖S.K‖) ^ 2 *
              ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦ by positivity
        _ = (Mh * ‖S.K‖) ^ 2 *
              ∑ j : Fin n, ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by
            rw [← Finset.mul_sum]
    have hperm : ∑ j : Fin n, ‖JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 =
        ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 :=
      Equiv.sum_comp πHat fun k ↦ ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2
    have hvb : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 ≤
        sigmaJ ^ 2 := by
      simpa only [AssumptionA1.JAvg_apply] using hA1.variance_bound w₀
    have hsum_bd : ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 ≤
        (n : ℝ) * sigmaJ ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn.ne'
      have hm := mul_le_mul_of_nonneg_left hvb (Nat.cast_nonneg n)
      rwa [← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hm
    have hfin := mul_le_mul_of_nonneg_left
      (hnorm.trans (hcs.trans (mul_le_mul_of_nonneg_left
        (hterm_le.trans (mul_le_mul_of_nonneg_left (hperm ▸ hsum_bd) (sq_nonneg _)))
        (Nat.cast_nonneg i)))) (sq_nonneg (i : ℝ)⁻¹)
    have hmul4 := mul_le_mul_of_nonneg_left hfin (by norm_num : (0 : ℝ) ≤ 4)
    have hsimp : 4 * ((i : ℝ)⁻¹ ^ 2 * ((i : ℝ) * ((Mh * ‖S.K‖) ^ 2 * ((n : ℝ) * sigmaJ ^ 2)))) =
        2 * (n : ℝ) * C₂ * sigmaJ ^ 2 / i := by
      dsimp only [C₂]
      field_simp [hi0]
      ring
    exact hmul4.trans_eq hsimp
  exact hgen.trans (add_le_add le_rfl hvar)

/-! ### Randomized permutation variance bound (`le:key_estimates_rand`) -/

section RandomPermutationBound

open ProbabilityTheory

/-- Uniform without-replacement prefix average bound for a random permutation $\hat{\pi}$
distributed as `Equiv.Perm.uniformMeasure (Fin n)` applied to the adjoint vectors
$v_k := J_k(w_0)^\top g \in \mathbb{R}^p$:
$\mathbb{E}_{\hat{\pi}}\bigl[\bigl\|\frac{1}{i}\sum_{j < i}
(J_{\hat{\pi}(j)}(w_0) - J(w_0))^\top g\bigr\|^2\bigr] \le \frac{\|g\|^2 \sigma_J^2}{i}$
for every $1 \le i \le n$ and $g \in \mathbb{R}^m$. -/
theorem integral_uniformMeasure_perm_adjointPrefix_sq_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (w₀ : Euc p) (g : Euc m) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i
    ∫ πHat : Equiv.Perm (Fin n),
        ‖((i : ℝ)⁻¹) • ∑ j ∈ s,
          (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint g‖ ^ 2
        ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤ ‖g‖ ^ 2 * sigmaJ ^ 2 / i := by
  classical
  intro s
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_card : s.card = i := card_prefixFinset hin
  let _ : MeasurableSpace (Finset (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ ↦ trivial⟩
  let v : Fin n → Euc p := fun k ↦ (JComp k w₀).adjoint g
  have hv_avg : miniBatchAvg v Finset.univ = (AssumptionA1.JAvg JComp w₀).adjoint g := by
    rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, AssumptionA1.JAvg_apply]
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [real_inner_smul_left, sum_inner, ContinuousLinearMap.adjoint_inner_left,
      smul_apply, sum_apply, real_inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact ContinuousLinearMap.adjoint_inner_left (JComp k w₀) x g
  let phi : Finset (Fin n) → ℝ := fun B ↦ ‖miniBatchAvg v B - miniBatchAvg v Finset.univ‖ ^ 2
  have havg_eq : ∀ πHat : Equiv.Perm (Fin n),
      ‖((i : ℝ)⁻¹) • ∑ j ∈ s, (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint g‖ ^ 2 =
        phi (s.map πHat.toEmbedding) := by
    intro πHat
    dsimp only [phi]
    have hmap_card : (s.map πHat.toEmbedding).card = i := by rw [Finset.card_map, hs_card]
    have hmb1 : miniBatchAvg v (s.map πHat.toEmbedding) =
        ((i : ℝ)⁻¹) • ∑ j ∈ s, v (πHat j) := by
      rw [miniBatchAvg_def, hmap_card, Finset.sum_map]
      rfl
    have hdiff : ((i : ℝ)⁻¹) • ∑ j ∈ s,
          (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint g =
        ((i : ℝ)⁻¹) • ∑ j ∈ s, v (πHat j) - (AssumptionA1.JAvg JComp w₀).adjoint g := by
      have hterm : ∀ j : Fin n,
          (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint g =
            v (πHat j) - (AssumptionA1.JAvg JComp w₀).adjoint g := fun j ↦ by
        simp only [v, map_sub, sub_apply]
      simp_rw [hterm, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, hs_card,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hi0, one_smul]
    rw [hmb1, hv_avg, hdiff]
  simp_rw [havg_eq]
  have hlaw : (Equiv.Perm.uniformMeasure (Fin n)).map (fun πHat ↦ s.map πHat.toEmbedding) =
      uniformOn (_root_.Set.powersetCard (Fin n) i) := by
    rw [Equiv.Perm.uniformMeasure_def, s.map_uniformOn_perm, hs_card]
  have hint_eq : ∫ πHat : Equiv.Perm (Fin n), phi (s.map πHat.toEmbedding)
        ∂(Equiv.Perm.uniformMeasure (Fin n)) =
      ∫ B : Finset (Fin n), phi B ∂uniformOn (_root_.Set.powersetCard (Fin n) i) := by
    rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable phi).stronglyMeasurable.aestronglyMeasurable]
  rw [hint_eq]
  have hcoe : (_root_.Set.powersetCard (Fin n) i : Set (Finset (Fin n))) =
      ((Finset.univ : Finset (Fin n)).powersetCard i : Finset (Finset (Fin n))) := by
    ext B; simp [Finset.mem_powersetCard, _root_.Set.powersetCard]
  rw [hcoe, Finset.integral_uniformOn_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  have hvr := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le
    (S := (Finset.univ : Finset (Fin n))) (b := i) hi1
    (by simpa [Finset.card_univ, Fintype.card_fin] using hin) v
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hvr ⊢
  have hpop : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - miniBatchAvg v Finset.univ‖ ^ 2 ≤
      ‖g‖ ^ 2 * sigmaJ ^ 2 := by
    have hterm : ∀ k : Fin n,
        ‖v k - miniBatchAvg v Finset.univ‖ ^ 2 ≤
          ‖g‖ ^ 2 * ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by
      intro k
      rw [hv_avg]
      have hsub : v k - (AssumptionA1.JAvg JComp w₀).adjoint g =
          (JComp k w₀ - AssumptionA1.JAvg JComp w₀).adjoint g := by
        simp only [v, map_sub, sub_apply]
      rw [hsub]
      have h1 : ‖(JComp k w₀ - AssumptionA1.JAvg JComp w₀).adjoint g‖ ≤
          ‖g‖ * ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ := by
        calc ‖(JComp k w₀ - AssumptionA1.JAvg JComp w₀).adjoint g‖
            ≤ ‖(JComp k w₀ - AssumptionA1.JAvg JComp w₀).adjoint‖ * ‖g‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ * ‖g‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
          _ = ‖g‖ * ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ := mul_comm _ _
      calc ‖(JComp k w₀ - AssumptionA1.JAvg JComp w₀).adjoint g‖ ^ 2
          ≤ (‖g‖ * ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖g‖ ^ 2 * ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by ring
    have hsum : ∑ k : Fin n, ‖v k - miniBatchAvg v Finset.univ‖ ^ 2 ≤
        ‖g‖ ^ 2 * ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hterm k
    have hvb : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2 ≤
        sigmaJ ^ 2 := by
      simpa only [AssumptionA1.JAvg_apply] using hA1.variance_bound w₀
    calc (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - miniBatchAvg v Finset.univ‖ ^ 2
        ≤ (n : ℝ)⁻¹ * (‖g‖ ^ 2 * ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖g‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖JComp k w₀ - AssumptionA1.JAvg JComp w₀‖ ^ 2) := by
          ring
      _ ≤ ‖g‖ ^ 2 * sigmaJ ^ 2 := mul_le_mul_of_nonneg_left hvb (sq_nonneg _)
  exact hvr.trans (div_le_div_of_nonneg_right hpop (Nat.cast_nonneg i))

/-- **Lemma B.2 (`le:key_estimates_rand`)**: For both Option 1 and Option 2, when $\hat{\pi}$
is sampled uniformly from `Equiv.Perm (Fin n)`:
$\mathbb{E}_{\hat{\pi}}\bigl[\mathcal{T}_{[i]}(\hat{\pi})\bigr] \le
\bigl(\frac{C_1}{n} + \frac{2 C_2 L_F^2}{i}\bigr) \sum_{r=0}^{n-1} \mathbb{E}_{\hat{\pi}}\bigl[
\|w_r - w_0\|^2\bigr] + \frac{2 C_2 \sigma_J^2}{i}$. -/
theorem alg1GradEst_avg_rand_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (w₀ : Euc p)
    (wInner : Equiv.Perm (Fin n) → Fin n → Euc p)
    (FEst : Equiv.Perm (Fin n) → Fin n → Euc m)
    (hF : ∀ πHat : Equiv.Perm (Fin n), ∀ j : Fin n,
      ‖FEst πHat j - S.FAvg w₀‖ ^ 2 ≤
        (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖wInner πHat r - w₀‖ ^ 2)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    ∫ πHat : Equiv.Perm (Fin n),
        ‖((i : ℝ)⁻¹) • ∑ j ∈ s,
          S.alg1GradEst JComp γ πHat (FEst πHat j) (wInner πHat j) j -
          S.gradPhiGammaUpper JComp γ w₀‖ ^ 2
        ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
      (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / i) *
          ∑ r : Fin n, ∫ πHat : Equiv.Perm (Fin n), ‖wInner πHat r - w₀‖ ^ 2
            ∂(Equiv.Perm.uniformMeasure (Fin n)) +
        2 * C₂ * sigmaJ ^ 2 / i := by
  classical
  intro s C₁ C₂
  have hs_card : s.card = i := card_prefixFinset hin
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by rw [hs_card]; exact hi1)
  let g₀ : Euc m := S.gradPhiGamma γ (S.FAvg w₀)
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let A : Equiv.Perm (Fin n) → ℝ := fun πHat ↦
    ‖((i : ℝ)⁻¹) • ∑ j ∈ s,
      S.alg1GradEst JComp γ πHat (FEst πHat j) (wInner πHat j) j -
      S.gradPhiGammaUpper JComp γ w₀‖ ^ 2
  let B : Equiv.Perm (Fin n) → ℝ := fun πHat ↦
    (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / i) *
      ∑ r : Fin n, ‖wInner πHat r - w₀‖ ^ 2
  let D : Equiv.Perm (Fin n) → ℝ := fun πHat ↦
    4 * ‖((i : ℝ)⁻¹) • ∑ j ∈ s,
      (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint g₀‖ ^ 2
  have hpt : ∀ πHat : Equiv.Perm (Fin n), A πHat ≤ B πHat + D πHat := by
    intro πHat
    have hgen := S.alg1GradEst_sub_gradPhiGammaUpper_sq_le_vec hA1 hμh hMh hMh0 hγ hpos
      πHat w₀ (wInner πHat) (FEst πHat) (hF πHat) s hs_ne
    rw [hs_card] at hgen
    exact hgen
  have hIntA : Integrable A μ := Equiv.Perm.integrable_uniformMeasure A
  have hIntB : Integrable B μ := Equiv.Perm.integrable_uniformMeasure B
  have hIntD : Integrable D μ := Equiv.Perm.integrable_uniformMeasure D
  have hIntLe : ∫ πHat, A πHat ∂μ ≤ ∫ πHat, (B πHat + D πHat) ∂μ :=
    integral_mono hIntA (hIntB.add hIntD) hpt
  rw [integral_add hIntB hIntD] at hIntLe
  have hB_eq : ∫ πHat, B πHat ∂μ =
      (C₁ / n + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2 / i) *
        ∑ r : Fin n, ∫ πHat, ‖wInner πHat r - w₀‖ ^ 2 ∂μ := by
    dsimp only [B]
    rw [integral_const_mul]
    rw [MeasureTheory.integral_finsetSum _ (fun r _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
  have hD_le : ∫ πHat, D πHat ∂μ ≤ 2 * C₂ * sigmaJ ^ 2 / i := by
    dsimp only [D]
    rw [integral_const_mul]
    have hvar := S.integral_uniformMeasure_perm_adjointPrefix_sq_le hA1 w₀ g₀ i hi1 hin
    have hg₀_bd : ‖g₀‖ ≤ Mh * ‖S.K‖ :=
      S.gradPhiGamma_norm_le hμh hMh hγ hpos (S.FAvg w₀)
    have hg₀_sq : ‖g₀‖ ^ 2 ≤ (Mh * ‖S.K‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg₀_bd 2
    have h1 : 4 * ∫ πHat, ‖((i : ℝ)⁻¹) • ∑ j ∈ s,
          (JComp (πHat j) w₀ - AssumptionA1.JAvg JComp w₀).adjoint g₀‖ ^ 2 ∂μ ≤
        4 * (‖g₀‖ ^ 2 * sigmaJ ^ 2 / i) :=
      mul_le_mul_of_nonneg_left hvar (by norm_num)
    have h2 : 4 * (‖g₀‖ ^ 2 * sigmaJ ^ 2 / i) ≤ 2 * C₂ * sigmaJ ^ 2 / i := by
      have hnum : 4 * (‖g₀‖ ^ 2 * sigmaJ ^ 2) ≤ 4 * ((Mh * ‖S.K‖) ^ 2 * sigmaJ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₀_sq (sq_nonneg _)) (by norm_num)
      calc 4 * (‖g₀‖ ^ 2 * sigmaJ ^ 2 / i)
          = (4 * (‖g₀‖ ^ 2 * sigmaJ ^ 2)) / i := by ring
        _ ≤ (4 * ((Mh * ‖S.K‖) ^ 2 * sigmaJ ^ 2)) / i :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg i)
        _ = 2 * C₂ * sigmaJ ^ 2 / i := by dsimp only [C₂]; ring
    exact h1.trans h2
  exact hIntLe.trans (by rw [hB_eq]; exact add_le_add le_rfl hD_le)

end RandomPermutationBound

/-! ### Inner-loop drift and per-epoch descent (`le:ShGD_main_est1`, `la:phi_bound`) -/

private lemma sum_fin_val_le_sq (n : ℕ) : (∑ k : Fin n, (k : ℝ)) ≤ (n : ℝ) ^ 2 := by
  calc ∑ k : Fin n, (k : ℝ)
      ≤ ∑ _k : Fin n, (n : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by exact_mod_cast k.isLt.le
    _ = (n : ℝ) ^ 2 := by simp [Finset.sum_const, sq]

private lemma sum_fin_val_sq_le_cube (n : ℕ) :
    (∑ k : Fin n, (k : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 := by
  calc ∑ k : Fin n, (k : ℝ) ^ 2
      ≤ ∑ _k : Fin n, (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast k.isLt.le) 2
    _ = (n : ℝ) ^ 3 := by simp [Finset.sum_const]; ring

/-- **Lemma B.3 (`le:ShGD_main_est1`), deterministic part**:
Under $(2 C_1 + 4 C_2 L_F^2)\eta^2 \le \frac{1}{2}$, any deterministic epoch of Algorithm 1
satisfies
$\Delta_t := \frac{1}{n}\sum_{k=0}^{n-1} \|w_k - w_0\|^2 \le
4 \eta^2 \bigl(\|\nabla \Phi_\gamma(w_0)\|^2 + 2 C_2 \sigma_J^2\bigr)$. -/
theorem alg1_drift_det_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    {η : ℝ≥0} {useOpt1 : Bool} {w₀ : Euc p} {tr : Alg1EpochTrace p m n}
    (he : S.IsAlg1Epoch JComp γ η useOpt1 w₀ tr)
    (hstep : (2 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) +
        4 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) * (η : ℝ) ^ 2 ≤ 1 / 2) :
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    (n : ℝ)⁻¹ * ∑ k : Fin n, ‖tr.wInner k.castSucc - w₀‖ ^ 2 ≤
      4 * (η : ℝ) ^ 2 * (‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 + 2 * C₂ * sigmaJ ^ 2) := by
  intro C₂
  set C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
  set L_F : ℝ := AssumptionA1.LFMax LFcomp S.hn
  set Δ : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖tr.wInner k.castSucc - w₀‖ ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hF : ∀ j : Fin n, ‖tr.FEst j - S.FAvg w₀‖ ^ 2 ≤
      (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) * ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 := by
    intro j
    rw [(he.2.1 j).1]
    cases useOpt1
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · simp only [↓reduceIte]
      exact S.alg1Option1FEst_sub_FAvg_sq_le hA1 tr.pi w₀
        (fun r ↦ tr.wInner r.castSucc) ((j : ℕ) + 1) j.isLt
  have hpoint : ∀ k : Fin n,
      ‖tr.wInner k.castSucc - w₀‖ ^ 2 ≤
        ((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 + 4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
            ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
          4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n +
          2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · have hkfin : k.castSucc = 0 := Fin.ext hk0
      rw [hkfin, he.1, sub_self, norm_zero, zero_pow two_ne_zero]
      have hkR : ((k : ℕ) : ℝ) = 0 := by exact_mod_cast hk0
      simp only [hkR, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, add_zero, zero_mul]
      rfl
    · have hkn : (k : ℕ) ≤ n := Nat.le_of_lt k.isLt
      have hsub := he.wInner_eq_sub_sum (k : ℕ) hkn
      have hcast : (⟨(k : ℕ), Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) = k.castSucc := rfl
      rw [hcast] at hsub
      let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ)
      have hgrad_eq : ∀ j : Fin n, tr.gradEst j =
          S.alg1GradEst JComp γ tr.piHat (tr.FEst j) (tr.wInner j.castSucc) j :=
        fun j ↦ (he.2.1 j).2.1
      have hsum_s : (∑ j : Fin n, if (j : ℕ) < (k : ℕ) then tr.gradEst j else 0) =
          ∑ j ∈ s, S.alg1GradEst JComp γ tr.piHat (tr.FEst j) (tr.wInner j.castSucc) j := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ hgrad_eq j
      have hdiff_eq : tr.wInner k.castSucc - w₀ =
          (-((η : ℝ) * (k : ℝ) / n)) •
            (((k : ℝ)⁻¹) • ∑ j ∈ s,
              S.alg1GradEst JComp γ tr.piHat (tr.FEst j) (tr.wInner j.castSucc) j) := by
        rw [hsub, sub_sub_cancel_left, hsum_s, smul_smul, ← neg_smul]
        congr 1
        have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        field_simp [hk0R, hn0]
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (η : ℝ) * (k : ℝ) / n), mul_pow]
      set avgGrad : Euc p := ((k : ℝ)⁻¹) • ∑ j ∈ s,
        S.alg1GradEst JComp γ tr.piHat (tr.FEst j) (tr.wInner j.castSucc) j
      set exactGrad : Euc p := S.gradPhiGammaUpper JComp γ w₀
      have hyoung : ‖avgGrad‖ ^ 2 ≤
          2 * ‖avgGrad - exactGrad‖ ^ 2 + 2 * ‖exactGrad‖ ^ 2 := by
        have h1 : ‖avgGrad‖ ≤ ‖avgGrad - exactGrad‖ + ‖exactGrad‖ := by
          simpa only [sub_add_cancel] using norm_add_le (avgGrad - exactGrad) exactGrad
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖avgGrad - exactGrad‖ - ‖exactGrad‖)]
      have hT := S.alg1GradEst_avg_det_le hA1 hμh hMh hMh0 hγ hpos tr.piHat w₀
        (fun r ↦ tr.wInner r.castSucc) tr.FEst hF (k : ℕ) hkpos hkn
      have h1 : ‖avgGrad‖ ^ 2 ≤
          2 * ((C₁ / n + 2 * C₂ * L_F ^ 2 / k) * ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
            2 * n * C₂ * sigmaJ ^ 2 / k) + 2 * ‖exactGrad‖ ^ 2 :=
        hyoung.trans (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num)) le_rfl)
      have hcoeff_nonneg : 0 ≤ ((η : ℝ) * (k : ℝ) / n) ^ 2 := sq_nonneg _
      have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      calc ((η : ℝ) * (k : ℝ) / n) ^ 2 * ‖avgGrad‖ ^ 2
          ≤ ((η : ℝ) * (k : ℝ) / n) ^ 2 *
              (2 * ((C₁ / n + 2 * C₂ * L_F ^ 2 / k) *
                  ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
                2 * n * C₂ * sigmaJ ^ 2 / k) + 2 * ‖exactGrad‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hcoeff_nonneg
        _ = ((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 +
                4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
              ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
            4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n +
            2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖exactGrad‖ ^ 2 := by
            field_simp [hn0, hk0R]
            ring
  have hsum_pts : ∑ k : Fin n, ‖tr.wInner k.castSucc - w₀‖ ^ 2 ≤
      ∑ k : Fin n, (((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
          ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n +
        2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 *
          ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ hpoint k
  have hsum_k : (∑ k : Fin n, (k : ℝ)) ≤ (n : ℝ) ^ 2 := sum_fin_val_le_sq n
  have hsum_k2 : (∑ k : Fin n, (k : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 := sum_fin_val_sq_le_cube n
  have hΔ_bd : Δ ≤ (2 * C₁ + 4 * C₂ * L_F ^ 2) * (η : ℝ) ^ 2 * Δ +
      4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 +
      2 * (η : ℝ) ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
    dsimp only [Δ]
    have hsum_rw : ∑ k : Fin n, (((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
          ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n +
        2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) =
        ((η : ℝ) ^ 2 * (2 * C₁ * (∑ k : Fin n, (k : ℝ) ^ 2) / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (∑ k : Fin n, (k : ℝ)) / n ^ 2)) *
          ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (∑ k : Fin n, (k : ℝ)) / n +
        2 * (η : ℝ) ^ 2 * (∑ k : Fin n, (k : ℝ) ^ 2) / n ^ 2 *
          ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hsum_rw] at hsum_pts
    have hC₁0 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hsum_nn : 0 ≤ ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (n : ℝ)⁻¹ * ∑ k : Fin n, ‖tr.wInner k.castSucc - w₀‖ ^ 2 ≤
        (n : ℝ)⁻¹ * (((η : ℝ) ^ 2 * (2 * C₁ * (n : ℝ) ^ 3 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (n : ℝ) ^ 2 / n ^ 2)) *
          ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 2 / n +
        2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 3 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hsum_pts.trans ?_) (by positivity)
      gcongr
    have h2 : (n : ℝ)⁻¹ * (((η : ℝ) ^ 2 * (2 * C₁ * (n : ℝ) ^ 3 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (n : ℝ) ^ 2 / n ^ 2)) *
          ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2 +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 2 / n +
        2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 3 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) =
        (2 * C₁ + 4 * C₂ * L_F ^ 2) * (η : ℝ) ^ 2 *
            ((n : ℝ)⁻¹ * ∑ r : Fin n, ‖tr.wInner r.castSucc - w₀‖ ^ 2) +
          4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 +
          2 * (η : ℝ) ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
      field_simp [hn0]
    exact h1.trans_eq h2
  have hΔ_nn : 0 ≤ Δ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhalf : (2 * C₁ + 4 * C₂ * L_F ^ 2) * (η : ℝ) ^ 2 * Δ ≤ (1 / 2 : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right hstep hΔ_nn
  linarith

/-- **Lemma B.3 (`le:ShGD_main_est1`), randomized part**:
Under $(2 C_1 + 4 C_2 L_F^2)\eta^2 \le \frac{1}{2}$, when $\hat{\pi}$ is drawn uniformly from
`Equiv.Perm (Fin n)` starting from `w₀`,
$\frac{1}{n}\sum_{k=0}^{n-1} \mathbb{E}_{\hat{\pi}}\bigl[\|w_k(\hat{\pi}) - w_0\|^2\bigr] \le
4 \eta^2 \bigl(\|\nabla \Phi_\gamma(w_0)\|^2 + \frac{2 C_2 \sigma_J^2}{n}\bigr)$. -/
theorem alg1_drift_rand_le
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {η : ℝ≥0} {useOpt1 : Bool} {w₀ : Euc p}
    (tr : Equiv.Perm (Fin n) → Alg1EpochTrace p m n)
    (hpiHat : ∀ πHat : Equiv.Perm (Fin n), (tr πHat).piHat = πHat)
    (he : ∀ πHat : Equiv.Perm (Fin n), S.IsAlg1Epoch JComp γ η useOpt1 w₀ (tr πHat))
    (hstep : (2 * (2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2) +
        4 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * AssumptionA1.LFMax LFcomp S.hn ^ 2) * (η : ℝ) ^ 2 ≤ 1 / 2) :
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ πHat : Equiv.Perm (Fin n), ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2
          ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
      4 * (η : ℝ) ^ 2 * (‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 + 2 * C₂ * sigmaJ ^ 2 / n) := by
  intro C₂
  set C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
  set L_F : ℝ := AssumptionA1.LFMax LFcomp S.hn
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  set Δ : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ πHat, ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 ∂μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hF : ∀ πHat : Equiv.Perm (Fin n), ∀ j : Fin n,
      ‖(tr πHat).FEst j - S.FAvg w₀‖ ^ 2 ≤
        (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) *
          ∑ r : Fin n, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 := by
    intro πHat j
    rw [((he πHat).2.1 j).1]
    cases useOpt1
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · simp only [↓reduceIte]
      exact S.alg1Option1FEst_sub_FAvg_sq_le hA1 (tr πHat).pi w₀
        (fun r ↦ (tr πHat).wInner r.castSucc) ((j : ℕ) + 1) j.isLt
  have hpoint : ∀ k : Fin n,
      ∫ πHat, ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 ∂μ ≤
        ((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 + 4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
            ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
          4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n ^ 2 +
          2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · have hzero : ∀ πHat, ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 = 0 := fun πHat ↦ by
        have hkfin : k.castSucc = 0 := Fin.ext hk0
        rw [hkfin, (he πHat).1, sub_self, norm_zero, zero_pow two_ne_zero]
      have hkR : ((k : ℕ) : ℝ) = 0 := by exact_mod_cast hk0
      simp only [hzero, integral_zero, hkR, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_div, add_zero, zero_mul]
      rfl
    · have hkn : (k : ℕ) ≤ n := Nat.le_of_lt k.isLt
      let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ)
      have hpw : ∀ πHat : Equiv.Perm (Fin n),
          ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 ≤
            ((η : ℝ) * (k : ℝ) / n) ^ 2 *
              (2 * ‖((k : ℝ)⁻¹) • ∑ j ∈ s,
                  S.alg1GradEst JComp γ πHat ((tr πHat).FEst j)
                    ((tr πHat).wInner j.castSucc) j -
                  S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 +
                2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) := by
        intro πHat
        have hsub := (he πHat).wInner_eq_sub_sum (k : ℕ) hkn
        have hcast : (⟨(k : ℕ), Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) = k.castSucc := rfl
        rw [hcast] at hsub
        have hsum_s : (∑ j : Fin n, if (j : ℕ) < (k : ℕ) then (tr πHat).gradEst j else 0) =
            ∑ j ∈ s, S.alg1GradEst JComp γ πHat ((tr πHat).FEst j)
              ((tr πHat).wInner j.castSucc) j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [((he πHat).2.1 j).2.1, hpiHat πHat]
        have hdiff_eq : (tr πHat).wInner k.castSucc - w₀ =
            (-((η : ℝ) * (k : ℝ) / n)) •
              (((k : ℝ)⁻¹) • ∑ j ∈ s,
                S.alg1GradEst JComp γ πHat ((tr πHat).FEst j)
                  ((tr πHat).wInner j.castSucc) j) := by
          rw [hsub, sub_sub_cancel_left, hsum_s, smul_smul, ← neg_smul]
          congr 1
          have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
          field_simp [hk0R, hn0]
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ (η : ℝ) * (k : ℝ) / n), mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        set avgGrad : Euc p := ((k : ℝ)⁻¹) • ∑ j ∈ s,
          S.alg1GradEst JComp γ πHat ((tr πHat).FEst j) ((tr πHat).wInner j.castSucc) j
        set exactGrad : Euc p := S.gradPhiGammaUpper JComp γ w₀
        have h1 : ‖avgGrad‖ ≤ ‖avgGrad - exactGrad‖ + ‖exactGrad‖ := by
          simpa only [sub_add_cancel] using norm_add_le (avgGrad - exactGrad) exactGrad
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖avgGrad - exactGrad‖ - ‖exactGrad‖)]
      have hint_pw : ∫ πHat, ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 ∂μ ≤
          ∫ πHat, ((η : ℝ) * (k : ℝ) / n) ^ 2 *
            (2 * ‖((k : ℝ)⁻¹) • ∑ j ∈ s,
                S.alg1GradEst JComp γ πHat ((tr πHat).FEst j)
                  ((tr πHat).wInner j.castSucc) j -
                S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 +
              2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) ∂μ :=
        integral_mono (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _) hpw
      rw [integral_const_mul, integral_add (Equiv.Perm.integrable_uniformMeasure _)
          (integrable_const _),
        integral_const_mul, integral_const] at hint_pw
      have hprob1 : (μ.real Set.univ) = 1 := by simp [μ]
      simp only [smul_eq_mul, hprob1, one_mul] at hint_pw
      have hrand := S.alg1GradEst_avg_rand_le hA1 hμh hMh hMh0 hγ hpos w₀
        (fun πHat r ↦ (tr πHat).wInner r.castSucc) (fun πHat j ↦ (tr πHat).FEst j)
        hF (k : ℕ) hkpos hkn
      have h1 : ((η : ℝ) * (k : ℝ) / n) ^ 2 *
          (2 * ∫ πHat, ‖((k : ℝ)⁻¹) • ∑ j ∈ s,
                S.alg1GradEst JComp γ πHat ((tr πHat).FEst j)
                  ((tr πHat).wInner j.castSucc) j -
                S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 ∂μ +
            2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) ≤
          ((η : ℝ) * (k : ℝ) / n) ^ 2 *
            (2 * ((C₁ / n + 2 * C₂ * L_F ^ 2 / k) *
                  ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
                2 * C₂ * sigmaJ ^ 2 / k) +
              2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hrand
          (by norm_num)) le_rfl) (sq_nonneg _)
      have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      have heq : ((η : ℝ) * (k : ℝ) / n) ^ 2 *
          (2 * ((C₁ / n + 2 * C₂ * L_F ^ 2 / k) *
                ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
              2 * C₂ * sigmaJ ^ 2 / k) +
            2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) =
          ((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 +
              4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
            ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
          4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n ^ 2 +
          2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
        field_simp [hn0, hk0R]
        ring
      exact (hint_pw.trans h1).trans_eq heq
  have hsum_pts : ∑ k : Fin n, ∫ πHat, ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 ∂μ ≤
      ∑ k : Fin n, (((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
          ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n ^ 2 +
        2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ hpoint k
  have hsum_k : (∑ k : Fin n, (k : ℝ)) ≤ (n : ℝ) ^ 2 := sum_fin_val_le_sq n
  have hsum_k2 : (∑ k : Fin n, (k : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 := sum_fin_val_sq_le_cube n
  have hΔ_bd : Δ ≤ (2 * C₁ + 4 * C₂ * L_F ^ 2) * (η : ℝ) ^ 2 * Δ +
      4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 / n +
      2 * (η : ℝ) ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
    dsimp only [Δ]
    have hsum_rw : ∑ k : Fin n, (((η : ℝ) ^ 2 * (2 * C₁ * (k : ℝ) ^ 2 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (k : ℝ) / n ^ 2)) *
          ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (k : ℝ) / n ^ 2 +
        2 * (η : ℝ) ^ 2 * (k : ℝ) ^ 2 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) =
        ((η : ℝ) ^ 2 * (2 * C₁ * (∑ k : Fin n, (k : ℝ) ^ 2) / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (∑ k : Fin n, (k : ℝ)) / n ^ 2)) *
          ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (∑ k : Fin n, (k : ℝ)) / n ^ 2 +
        2 * (η : ℝ) ^ 2 * (∑ k : Fin n, (k : ℝ) ^ 2) / n ^ 2 *
          ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hsum_rw] at hsum_pts
    have hC₁0 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hsum_nn : 0 ≤ ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ πHat, ‖(tr πHat).wInner k.castSucc - w₀‖ ^ 2 ∂μ ≤
        (n : ℝ)⁻¹ * (((η : ℝ) ^ 2 * (2 * C₁ * (n : ℝ) ^ 3 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (n : ℝ) ^ 2 / n ^ 2)) *
          ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 2 / n ^ 2 +
        2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 3 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hsum_pts.trans ?_) (by positivity)
      gcongr
    have h2 : (n : ℝ)⁻¹ * (((η : ℝ) ^ 2 * (2 * C₁ * (n : ℝ) ^ 3 / n ^ 3 +
            4 * C₂ * L_F ^ 2 * (n : ℝ) ^ 2 / n ^ 2)) *
          ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ +
        4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 2 / n ^ 2 +
        2 * (η : ℝ) ^ 2 * (n : ℝ) ^ 3 / n ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) =
        (2 * C₁ + 4 * C₂ * L_F ^ 2) * (η : ℝ) ^ 2 *
            ((n : ℝ)⁻¹ * ∑ r : Fin n, ∫ πHat, ‖(tr πHat).wInner r.castSucc - w₀‖ ^ 2 ∂μ) +
          4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 / n +
          2 * (η : ℝ) ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by
      field_simp [hn0]
    exact h1.trans_eq h2
  have hΔ_nn : 0 ≤ Δ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hhalf : (2 * C₁ + 4 * C₂ * L_F ^ 2) * (η : ℝ) ^ 2 * Δ ≤ (1 / 2 : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right hstep hΔ_nn
  have hcomb : (1 / 2 : ℝ) * Δ ≤ 4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 / n +
      2 * (η : ℝ) ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2 := by linarith
  have hmul2 : Δ ≤ 2 * (4 * C₂ * sigmaJ ^ 2 * (η : ℝ) ^ 2 / n +
      2 * (η : ℝ) ^ 2 * ‖S.gradPhiGammaUpper JComp γ w₀‖ ^ 2) := by linarith
  exact hmul2.trans_eq (by ring)

/-- **Lemma B.4 (`la:phi_bound`)**: One-epoch proximal descent inequality for Algorithm 1 on the
smoothed composite objective $\Psi_\gamma(w) := \Phi_\gamma(w) + f(w)$:
for any step size $\eta > 0$ and any deterministic epoch `tr` from `wPrev`,
$\Psi_\gamma(\widetilde{w}_{\mathrm{next}}) \le \Psi_\gamma(\widetilde{w}_{\mathrm{prev}}) -
\frac{\eta(1 - 2 L_{\Phi_\gamma} \eta)}{2} \|{\mathcal{G}}_\eta(\widetilde{w}_{\mathrm{prev}})\|^2
- \frac{1 - L_{\Phi_\gamma}\eta}{2\eta}\|\widetilde{w}_{\mathrm{next}} -
\widetilde{w}_{\mathrm{prev}}\|^2 + \frac{L_\Psi \eta}{2 n}\sum_{i=0}^{n-1} \|w_i - w_0\|^2$. -/
theorem alg1_descent_per_epoch
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {LFcomp MFcomp : Fin n → ℝ} {sigmaJ μh Mh γ : ℝ}
    (hA1 : S.AssumptionA1 JComp LFcomp MFcomp sigmaJ)
    (hμh : IsStronglyConvexWith μh S.h)
    (hMh : ∀ u : Euc q, S.h u ≠ ⊤ → ‖u‖ ≤ Mh) (hMh0 : 0 ≤ Mh)
    (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    {η : ℝ≥0} (hη : 0 < η) {useOpt1 : Bool} {wPrev : Euc p}
    (hwPrev : S.f wPrev ≠ ⊤)
    {tr : Alg1EpochTrace p m n} (he : S.IsAlg1Epoch JComp γ η useOpt1 wPrev tr) :
    let L_Phi : ℝ := Mh * ‖S.K‖ * AssumptionA1.LFMax LFcomp S.hn +
      AssumptionA1.MFMax MFcomp S.hn ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)
    let C₁ : ℝ := 2 * AssumptionA1.MFMax MFcomp S.hn ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2
    let C₂ : ℝ := 2 * Mh ^ 2 * ‖S.K‖ ^ 2
    let L_Psi : ℝ := C₁ + 2 * C₂ * AssumptionA1.LFMax LFcomp S.hn ^ 2
    let wHat : Euc p :=
      proximalOp S.f η (wPrev - (η : ℝ) • S.gradPhiGammaUpper JComp γ wPrev)
    S.f tr.wNext ≠ ⊤ ∧ S.f wHat ≠ ⊤ ∧
    ((S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal) ≤
      (S.PhiGamma γ wPrev + (S.f wPrev).toReal) -
        ((η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2) *
          ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev‖ ^ 2 -
        ((1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ))) * ‖tr.wNext - wPrev‖ ^ 2 +
        (L_Psi * (η : ℝ) / (2 * n)) * ∑ r : Fin n, ‖tr.wInner r.castSucc - wPrev‖ ^ 2) := by
  intro L_Phi C₁ C₂ L_Psi wHat
  have hPhi_smooth := S.PhiGamma_hasLipschitzGrad hA1 hμh hMh hMh0 hγ hpos
  have hLip : TauCeti.HasLipschitzGrad L_Phi (S.PhiGamma γ) (S.gradPhiGammaUpper JComp γ) := by
    simpa only [L_Phi] using hPhi_smooth
  set wn : Euc p := tr.wInner ⟨n, Nat.lt_succ_self n⟩
  have hwNext_def : tr.wNext = proximalOp S.f η wn := he.2.2
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hsub_next := smul_sub_proximalOp_mem_subdifferential S.hf.isProperPotential
    S.hf.convex_epigraph S.hf.lowerSemicontinuous hη wn
  have hsub_hat := smul_sub_proximalOp_mem_subdifferential S.hf.isProperPotential
    S.hf.convex_epigraph S.hf.lowerSemicontinuous hη
    (wPrev - (η : ℝ) • S.gradPhiGammaUpper JComp γ wPrev)
  have hwNext_dom : S.f tr.wNext ≠ ⊤ := by
    rw [hwNext_def]
    exact apply_proximalOp_ne_top S.hf.isProperPotential S.hf.convex_epigraph
      S.hf.lowerSemicontinuous hη wn
  have hwHat_dom : S.f wHat ≠ ⊤ :=
    apply_proximalOp_ne_top S.hf.isProperPotential S.hf.convex_epigraph
      S.hf.lowerSemicontinuous hη (wPrev - (η : ℝ) • S.gradPhiGammaUpper JComp γ wPrev)
  refine ⟨hwNext_dom, hwHat_dom, ?_⟩
  set gradPrev : Euc p := S.gradPhiGammaUpper JComp γ wPrev
  set gMap : Euc p := S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wPrev
  have hG_eq : wHat - wPrev = -((η : ℝ) • gMap) := by
    dsimp only [gMap, wHat]
    rw [MinimaxProblem.gradMapping_apply, toMinimaxProblem_f, smul_sub, smul_sub,
      smul_smul, smul_smul, mul_inv_cancel₀ hη_ne, one_smul, one_smul]
    abel
  have hG_norm : ‖wHat - wPrev‖ ^ 2 = (η : ℝ) ^ 2 * ‖gMap‖ ^ 2 := by
    rw [hG_eq, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
  have hconv_f1 : (S.f wHat).toReal - (S.f wPrev).toReal ≤
      ⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wHat - wPrev⟫ := by
    have hsubg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc p))
      hsub_hat hwPrev
    rw [innerₗ_apply_apply, real_inner_comm] at hsubg
    have hneg : ⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wHat - wPrev⟫ =
        -⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wPrev - wHat⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hinner_f1 : ⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wHat - wPrev⟫ =
      -⟪gradPrev, wHat - wPrev⟫ - (η : ℝ)⁻¹ * ‖wHat - wPrev‖ ^ 2 := by
    have hvec : ((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat) =
        -gradPrev - ((η : ℝ)⁻¹) • (wHat - wPrev) := by
      rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]
      module
    rw [hvec, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hf1 : (S.f wHat).toReal ≤ (S.f wPrev).toReal -
      ⟪gradPrev, wHat - wPrev⟫ - (η : ℝ)⁻¹ * ‖wHat - wPrev‖ ^ 2 := by
    linarith [hconv_f1, hinner_f1]
  have hPhi1 := hLip.apply_le_add_inner_add_div_norm_sq wPrev wHat
  have hPsi_hat : S.PhiGamma γ wHat + (S.f wHat).toReal ≤
      S.PhiGamma γ wPrev + (S.f wPrev).toReal -
        (2 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) * ‖wHat - wPrev‖ ^ 2 := by
    have hlin : S.PhiGamma γ wHat + (S.f wHat).toReal ≤
        S.PhiGamma γ wPrev + (S.f wPrev).toReal -
          ((η : ℝ)⁻¹ - L_Phi / 2) * ‖wHat - wPrev‖ ^ 2 := by linarith
    have heq : ((η : ℝ)⁻¹ - L_Phi / 2) = (2 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) := by
      field_simp [hη_ne]
    rwa [heq] at hlin
  set gt : Euc p := ((n : ℝ)⁻¹) • ∑ j : Fin n, tr.gradEst j
  have hwn_eq : wn = wPrev - (η : ℝ) • gt := by
    have hsub := he.wInner_eq_sub_sum n le_rfl
    change wn = wPrev - ((η : ℝ) / n) • ∑ j : Fin n, if (j : ℕ) < n then tr.gradEst j else 0
      at hsub
    have hite : (∑ j : Fin n, if (j : ℕ) < n then tr.gradEst j else 0) =
        ∑ j : Fin n, tr.gradEst j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hite, div_eq_mul_inv, mul_smul] at hsub
    exact hsub
  have hconv_f2 : (S.f tr.wNext).toReal - (S.f wHat).toReal ≤
      ⟪((η : ℝ)⁻¹) • (wn - tr.wNext), tr.wNext - wHat⟫ := by
    have hsubg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc p))
      (hwNext_def ▸ hsub_next) hwHat_dom
    rw [innerₗ_apply_apply, real_inner_comm] at hsubg
    have hneg : ⟪((η : ℝ)⁻¹) • (wn - tr.wNext), tr.wNext - wHat⟫ =
        -⟪((η : ℝ)⁻¹) • (wn - tr.wNext), wHat - tr.wNext⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hinner_f2 : ⟪((η : ℝ)⁻¹) • (wn - tr.wNext), tr.wNext - wHat⟫ =
      -⟪gt, tr.wNext - wHat⟫ + (1 / (2 * (η : ℝ))) *
        (‖wHat - wPrev‖ ^ 2 - ‖tr.wNext - wPrev‖ ^ 2 - ‖tr.wNext - wHat‖ ^ 2) := by
    have hvec : ((η : ℝ)⁻¹) • (wn - tr.wNext) =
        -gt - ((η : ℝ)⁻¹) • (tr.wNext - wPrev) := by
      rw [hwn_eq, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]
      module
    have hpar : -2 * ⟪tr.wNext - wPrev, tr.wNext - wHat⟫ =
        ‖wHat - wPrev‖ ^ 2 - ‖tr.wNext - wPrev‖ ^ 2 - ‖tr.wNext - wHat‖ ^ 2 := by
      have hsq : ‖wHat - wPrev‖ ^ 2 = ‖(tr.wNext - wPrev) - (tr.wNext - wHat)‖ ^ 2 := by
        congr 1; abel_nf
      rw [hsq, norm_sub_sq_real]
      ring
    rw [hvec, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
    have hpar2 : -((η : ℝ)⁻¹ * ⟪tr.wNext - wPrev, tr.wNext - wHat⟫) =
        (1 / (2 * (η : ℝ))) *
          (‖wHat - wPrev‖ ^ 2 - ‖tr.wNext - wPrev‖ ^ 2 - ‖tr.wNext - wHat‖ ^ 2) := by
      rw [← hpar]
      field_simp [hη_ne]
    linarith [hpar2]
  have hf2 : (S.f tr.wNext).toReal ≤ (S.f wHat).toReal - ⟪gt, tr.wNext - wHat⟫ +
      (1 / (2 * (η : ℝ))) *
        (‖wHat - wPrev‖ ^ 2 - ‖tr.wNext - wPrev‖ ^ 2 - ‖tr.wNext - wHat‖ ^ 2) := by
    linarith [hconv_f2, hinner_f2]
  have hPhi2a := hLip.apply_le_add_inner_add_div_norm_sq wPrev tr.wNext
  have hPhi2b : S.PhiGamma γ wPrev ≤ S.PhiGamma γ wHat + ⟪gradPrev, wPrev - wHat⟫ +
      L_Phi / 2 * ‖wHat - wPrev‖ ^ 2 := by
    have hneg_ub := hLip.neg.apply_le_add_inner_add_div_norm_sq wPrev wHat
    simp only [Pi.neg_apply, inner_neg_left] at hneg_ub
    have hneg_r : ⟪gradPrev, wHat - wPrev⟫ = -⟪gradPrev, wPrev - wHat⟫ := by
      rw [← inner_neg_right, neg_sub]
    change -S.PhiGamma γ wHat ≤ -S.PhiGamma γ wPrev + -⟪gradPrev, wHat - wPrev⟫ +
      L_Phi / 2 * ‖wHat - wPrev‖ ^ 2 at hneg_ub
    linarith
  have hsum_Phi2 : S.PhiGamma γ tr.wNext ≤ S.PhiGamma γ wHat +
      ⟪gradPrev, tr.wNext - wHat⟫ +
      L_Phi / 2 * (‖tr.wNext - wPrev‖ ^ 2 + ‖wHat - wPrev‖ ^ 2) := by
    have hin : ⟪gradPrev, tr.wNext - wPrev⟫ + ⟪gradPrev, wPrev - wHat⟫ =
        ⟪gradPrev, tr.wNext - wHat⟫ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  have hyoung_gt : ⟪gradPrev - gt, tr.wNext - wHat⟫ ≤
      ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 + (1 / (2 * (η : ℝ))) * ‖tr.wNext - wHat‖ ^ 2 := by
    have hcs : ⟪gradPrev - gt, tr.wNext - wHat⟫ ≤ ‖gradPrev - gt‖ * ‖tr.wNext - wHat‖ :=
      real_inner_le_norm _ _
    have hsq : 0 ≤ ((η : ℝ) * ‖gradPrev - gt‖ - ‖tr.wNext - wHat‖) ^ 2 := sq_nonneg _
    have hdiv : ((η : ℝ) * ‖gradPrev - gt‖) * ‖tr.wNext - wHat‖ ≤
        ((η : ℝ) ^ 2 * ‖gradPrev - gt‖ ^ 2 + ‖tr.wNext - wHat‖ ^ 2) / 2 := by linarith
    calc ⟪gradPrev - gt, tr.wNext - wHat⟫
        ≤ ‖gradPrev - gt‖ * ‖tr.wNext - wHat‖ := hcs
      _ = ((η : ℝ) * ‖gradPrev - gt‖ * ‖tr.wNext - wHat‖) / (η : ℝ) := by
          field_simp [hη_ne]
      _ ≤ (((η : ℝ) ^ 2 * ‖gradPrev - gt‖ ^ 2 + ‖tr.wNext - wHat‖ ^ 2) / 2) / (η : ℝ) :=
          div_le_div_of_nonneg_right hdiv hη_pos.le
      _ = ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 + (1 / (2 * (η : ℝ))) * ‖tr.wNext - wHat‖ ^ 2 := by
          field_simp [hη_ne]
  have hin_diff : ⟪gradPrev, tr.wNext - wHat⟫ - ⟪gt, tr.wNext - wHat⟫ =
      ⟪gradPrev - gt, tr.wNext - wHat⟫ := (inner_sub_left _ _ _).symm
  have hPsi_next : S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal ≤
      S.PhiGamma γ wHat + (S.f wHat).toReal + ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 -
        (1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) * ‖tr.wNext - wPrev‖ ^ 2 +
        (1 + L_Phi * (η : ℝ)) / (2 * (η : ℝ)) * ‖wHat - wPrev‖ ^ 2 := by
    have heq1 : (1 / (2 * (η : ℝ)) - L_Phi / 2) = (1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) := by
      field_simp [hη_ne]
    have heq2 : (1 / (2 * (η : ℝ)) + L_Phi / 2) = (1 + L_Phi * (η : ℝ)) / (2 * (η : ℝ)) := by
      field_simp [hη_ne]
    have hstep1 : S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal ≤
        S.PhiGamma γ wHat + (S.f wHat).toReal + ⟪gradPrev - gt, tr.wNext - wHat⟫ -
          (1 / (2 * (η : ℝ)) - L_Phi / 2) * ‖tr.wNext - wPrev‖ ^ 2 +
          (1 / (2 * (η : ℝ)) + L_Phi / 2) * ‖wHat - wPrev‖ ^ 2 -
          (1 / (2 * (η : ℝ))) * ‖tr.wNext - wHat‖ ^ 2 := by
      linarith [hsum_Phi2, hf2, hin_diff]
    rw [heq1, heq2] at hstep1
    linarith [hstep1, hyoung_gt]
  have hcombined : S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal ≤
      S.PhiGamma γ wPrev + (S.f wPrev).toReal -
        ((η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2) * ‖gMap‖ ^ 2 -
        ((1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ))) * ‖tr.wNext - wPrev‖ ^ 2 +
        ((η : ℝ) / 2) * ‖gt - gradPrev‖ ^ 2 := by
    have hg_symm : ‖gradPrev - gt‖ ^ 2 = ‖gt - gradPrev‖ ^ 2 := by rw [norm_sub_rev]
    have hg_coeff : ((2 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) -
          (1 + L_Phi * (η : ℝ)) / (2 * (η : ℝ))) * ‖wHat - wPrev‖ ^ 2 =
        ((η : ℝ) * (1 - 2 * L_Phi * (η : ℝ)) / 2) * ‖gMap‖ ^ 2 := by
      rw [hG_norm]
      field_simp [hη_ne]
      ring
    have hadd : S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal ≤
        S.PhiGamma γ wPrev + (S.f wPrev).toReal -
          ((2 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) -
            (1 + L_Phi * (η : ℝ)) / (2 * (η : ℝ))) * ‖wHat - wPrev‖ ^ 2 -
          (1 - L_Phi * (η : ℝ)) / (2 * (η : ℝ)) * ‖tr.wNext - wPrev‖ ^ 2 +
          ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 := by
      linarith [hPsi_hat, hPsi_next]
    rwa [hg_coeff, hg_symm] at hadd
  have hF : ∀ j : Fin n, ‖tr.FEst j - S.FAvg wPrev‖ ^ 2 ≤
      (AssumptionA1.MFMax MFcomp S.hn ^ 2 / n) *
        ∑ r : Fin n, ‖tr.wInner r.castSucc - wPrev‖ ^ 2 := by
    intro j
    rw [(he.2.1 j).1]
    cases useOpt1
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · simp only [↓reduceIte]
      exact S.alg1Option1FEst_sub_FAvg_sq_le hA1 tr.pi wPrev
        (fun r ↦ tr.wInner r.castSucc) ((j : ℕ) + 1) j.isLt
  have hgt_eq : gt = ((n : ℝ)⁻¹) • ∑ j : Fin n,
      S.alg1GradEst JComp γ tr.piHat (tr.FEst j) (tr.wInner j.castSucc) j := by
    dsimp only [gt]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (he.2.1 j).2.1
  have hfull := S.alg1GradEst_avg_det_full_le hA1 hμh hMh hMh0 hγ hpos
    tr.piHat wPrev (fun r ↦ tr.wInner r.castSucc) tr.FEst hF
  rw [← hgt_eq] at hfull
  have hfull_mul := mul_le_mul_of_nonneg_left hfull
    (div_nonneg hη_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hfull_eq : ((η : ℝ) / 2) * ((n : ℝ)⁻¹ * L_Psi *
        ∑ r : Fin n, ‖tr.wInner r.castSucc - wPrev‖ ^ 2) =
      (L_Psi * (η : ℝ) / (2 * n)) * ∑ r : Fin n, ‖tr.wInner r.castSucc - wPrev‖ ^ 2 := by
    ring
  change S.PhiGamma γ tr.wNext + (S.f tr.wNext).toReal ≤ _
  linarith [hcombined, hfull_mul, hfull_eq]

end NLSetup

end Papers.arxiv_2410_22297
