

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, "A
   characterization of $(μ,ν)$-dichotomies via admissibility", arXiv:2406.04126,
   https://arxiv.org/abs/2406.04126, DOI: https://doi.org/10.1002/mana.70005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2406_04126.Prelims

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One-Sided $(\mu, \nu)$-Dichotomy and Admissibility Splitting

First half of Section 3.1 (`\label{sec: charct one sided}`) of `mainFinal.tex`: the forward
implication from a one-sided $(\mu, \nu)$-dichotomy to weighted $(\ell^1_{\beta, 0},
\ell^\infty_{\beta, \ker P_0})$ admissibility, together with the overlap uniqueness lemma, the
closed-graph admissibility solution operator, the invariant stable/unstable splitting
$X = S(n) \oplus U(n)$, and the induced continuous dichotomy projections $P_n$.

## Main declarations

* `oneSidedDichotomySol`, `oneSidedDichotomySol_def`, `oneSidedDichotomySol_summable`,
  `oneSidedDichotomySol_norm_le`, `oneSidedDichotomySol_mem_ker`, `oneSidedDichotomySol_diff`,
  `oneSided_from_dichotomy_to_admissibility`.
* `oneSidedSingleOneZero`, `oneSidedSingleOneZero_apply`, `norm_oneSidedSingleOneZero`.
* `oneSided_adm_unique_overlap`, `oneSidedAdmSolOp`, `oneSidedAdmSolOp_diff`,
  `oneSidedAdmSolOp_eq_of_diff`, `oneSidedStableSubmodule`, `oneSidedUnstableSubmodule`,
  `oneSided_isCompl_stable_unstable`, `oneSided_unstable_bijective`, `oneSidedAdmProj`,
  `oneSidedAdmProj_zero_apply`, `oneSidedAdmProj_succ_apply`, `oneSidedAdmProj_mem_stable`,
  `sub_oneSidedAdmProj_mem_unstable`, `oneSidedAdmProj_eq_self_of_mem_stable`,
  `oneSidedAdmProj_eq_zero_of_mem_unstable`, `oneSidedAdmProj_idem`, `oneSidedAdmProj_range`,
  `oneSidedAdmProj_ker`, `oneSidedAdmProj_commute`, `oneSided_isKerIsomorphism_unstable`.

## Source correspondence

* `\label{theo: from dich to adm}` (lines 400–452): `oneSided_from_dichotomy_to_admissibility`.
* `\label{aux}`, `\label{lem: spliting}`, `\label{lem: isom}`: `oneSided_adm_unique_overlap`,
  `oneSided_isCompl_stable_unstable`, `oneSided_unstable_bijective`,
  `oneSided_isKerIsomorphism_unstable`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2406_04126

/-! ### Section 1: Dichotomy implies admissibility -/

section DichotomyToAdmissibility

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Explicit candidate solution
`x_n = ∑_{k=0}^n 𝒜(n, k) P_k y_k - ∑_{k=n+1}^∞ 𝒜(n, k) (Id - P_k) y_k`
for `x_{n+1} - A_n x_n = y_{n+1}` under a one-sided `(μ, ν)`-dichotomy. -/
def oneSidedDichotomySol (A P : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {β : ℝ}
    (y : OneSidedLOne hμ hν β X) (n : ℕ) : X :=
  (∑ k ∈ Finset.range (n + 1), oneSidedEvol A n k (P k (y k))) -
    ∑' k : ℕ, oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))

/-- Definitional unfolding of `oneSidedDichotomySol`. -/
theorem oneSidedDichotomySol_def (A P : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {β : ℝ}
    (y : OneSidedLOne hμ hν β X) (n : ℕ) :
    oneSidedDichotomySol A P y n =
      (∑ k ∈ Finset.range (n + 1), oneSidedEvol A n k (P k (y k))) -
        ∑' k : ℕ, oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k)) := rfl

private lemma mul_rpow_dich_le {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {D lam β s r : ℝ} (hD : 0 ≤ D) (hs : s ≤ 1)
    (n k : ℕ) (v : X) (T : X →L[𝕜] X) (hT : ‖T‖ ≤ D * ν k * r ^ (-lam))
    (hsplit : μ n ^ β * r ^ (-lam) = s * μ k ^ β) :
    μ n ^ β * ‖T v‖ ≤ D * (oneSidedOneWeight μ ν β k * ‖v‖) := by
  have hw : 0 ≤ oneSidedOneWeight μ ν β k * ‖v‖ :=
    mul_nonneg (oneSidedOneWeight_pos hμ hν β k).le (norm_nonneg v)
  calc μ n ^ β * ‖T v‖ ≤ μ n ^ β * ((D * ν k * r ^ (-lam)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT
          (norm_nonneg v))) (Real.rpow_nonneg (hμ.pos n).le β)
    _ = D * (s * (oneSidedOneWeight μ ν β k * ‖v‖)) := by
        rw [oneSidedOneWeight_def]; linear_combination D * ν k * ‖v‖ * hsplit
    _ ≤ D * (oneSidedOneWeight μ ν β k * ‖v‖) := by
        simpa using mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw hs) hD

private lemma mul_rpow_stable_le {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {D lam β : ℝ} (hD : 0 ≤ D) (hβ : β ≤ lam) (k n : ℕ) (hkn : k ≤ n)
    (v : X) (T : X →L[𝕜] X) (hT : ‖T‖ ≤ D * ν k * (μ n / μ k) ^ (-lam)) :
    μ n ^ β * ‖T v‖ ≤ D * (oneSidedOneWeight μ ν β k * ‖v‖) := by
  have hμk := hμ.pos k; have hμn := hμ.pos n
  refine mul_rpow_dich_le hμ hν hD (Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_div hμk).mpr (hμ.le_of_le hkn)) (neg_nonpos.mpr (sub_nonneg.mpr hβ))) n k v T hT ?_
  rw [Real.div_rpow hμn.le hμk.le, Real.div_rpow hμn.le hμk.le, Real.rpow_neg hμn.le,
    Real.rpow_neg hμk.le, Real.rpow_neg hμn.le, Real.rpow_neg hμk.le, Real.rpow_sub hμn,
    Real.rpow_sub hμk]; field_simp

private lemma mul_rpow_unstable_le {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {D lam β : ℝ} (hD : 0 ≤ D) (hβ : -lam ≤ β) (n k : ℕ) (hnk : n ≤ k)
    (v : X) (T : X →L[𝕜] X) (hT : ‖T‖ ≤ D * ν k * (μ k / μ n) ^ (-lam)) :
    μ n ^ β * ‖T v‖ ≤ D * (oneSidedOneWeight μ ν β k * ‖v‖) := by
  have hμn := hμ.pos n; have hμk := hμ.pos k
  refine mul_rpow_dich_le hμ hν hD (Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_div hμn).mpr (hμ.le_of_le hnk)) (neg_nonpos.mpr (by linarith : 0 ≤ lam + β)))
    n k v T hT ?_
  rw [Real.div_rpow hμk.le hμn.le, Real.div_rpow hμk.le hμn.le, Real.rpow_neg hμk.le,
    Real.rpow_neg hμn.le, Real.rpow_neg hμk.le, Real.rpow_neg hμn.le, Real.rpow_add hμk,
    Real.rpow_add hμn]; field_simp

private lemma oneSidedDichotomySol_summable_norm {A P : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {D lam β : ℝ}
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (hβ : -lam ≤ β)
    (y : OneSidedLOne hμ hν β X) (n : ℕ) :
    Summable fun k : ℕ ↦ ‖oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))‖ := by
  have hsum_y : Summable fun k : ℕ ↦
      (μ n ^ β)⁻¹ * (D * (oneSidedOneWeight μ ν β (n + 1 + k) * ‖y (n + 1 + k)‖)) := by
    simpa [mul_assoc] using ((WeightedLp.summable_mul_norm_one y).comp_injective
      (fun a b (h : n + 1 + a = n + 1 + b) ↦ by omega)).mul_left ((μ n ^ β)⁻¹ * D)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_y
  have hbd := mul_rpow_unstable_le hμ hν hDich.D_pos.le hβ n (n + 1 + k) (by omega)
    (y (n + 1 + k)) (oneSidedEvolBack A P n (n + 1 + k)) (hDich.unstable_bound (by omega))
  calc ‖oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))‖
      = (μ n ^ β)⁻¹ * (μ n ^ β * ‖oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (hμ.pos n) β).ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Real.rpow_nonneg (hμ.pos n).le _))

/-- Summability of the backward tail series in `oneSidedDichotomySol` when `-lam ≤ β`. -/
theorem oneSidedDichotomySol_summable [CompleteSpace X] {A P : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {D lam β : ℝ}
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (hβ : -lam ≤ β)
    (y : OneSidedLOne hμ hν β X) (n : ℕ) :
    Summable fun k : ℕ ↦ oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k)) :=
  (oneSidedDichotomySol_summable_norm hDich hβ y n).of_norm

/-- Weighted `ℓ_β^∞` bound `μ_n^β ‖x_n‖ ≤ D ‖y‖_{1, β}` for `oneSidedDichotomySol`. -/
theorem oneSidedDichotomySol_norm_le {A P : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {D lam β : ℝ}
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (hβ₁ : -lam ≤ β) (hβ₂ : β ≤ lam)
    (y : OneSidedLOne hμ hν β X) (n : ℕ) :
    μ n ^ β * ‖oneSidedDichotomySol A P y n‖ ≤ D * ‖y‖ := by
  have hnorm_sum := oneSidedDichotomySol_summable_norm hDich hβ₁ y n
  have hμn := Real.rpow_nonneg (hμ.pos n).le β
  let w : ℕ → ℝ := fun k ↦ oneSidedOneWeight μ ν β k * ‖y k‖
  have hw_sum := WeightedLp.summable_mul_norm_one y
  have htail_sum : Summable fun k ↦ D * w (k + (n + 1)) :=
    (hw_sum.comp_injective (fun a b (h : a + (n + 1) = b + (n + 1)) ↦ by omega)).mul_left D
  have h1 : μ n ^ β * ‖∑ k ∈ Finset.range (n + 1), oneSidedEvol A n k (P k (y k))‖ ≤
      ∑ k ∈ Finset.range (n + 1), D * w k := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hμn).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa [ContinuousLinearMap.comp_apply] using mul_rpow_stable_le hμ hν hDich.D_pos.le hβ₂ k n
      hkn (y k) ((oneSidedEvol A n k).comp (P k)) (hDich.stable_bound hkn)
  have h2 : μ n ^ β * ‖∑' k : ℕ, oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))‖ ≤
      ∑' k : ℕ, D * w (k + (n + 1)) := by
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) hμn).trans ?_
    rw [← tsum_mul_left]; refine (hnorm_sum.mul_left _).tsum_le_tsum (fun k ↦ ?_) htail_sum
    simpa [add_comm (n + 1) k] using mul_rpow_unstable_le hμ hν hDich.D_pos.le hβ₁ n
      (n + 1 + k) (by omega) (y (n + 1 + k)) (oneSidedEvolBack A P n (n + 1 + k))
      (hDich.unstable_bound (by omega))
  calc μ n ^ β * ‖oneSidedDichotomySol A P y n‖
      ≤ μ n ^ β * ‖∑ k ∈ Finset.range (n + 1), oneSidedEvol A n k (P k (y k))‖ +
          μ n ^ β * ‖∑' k : ℕ, oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))‖ := by
        rw [oneSidedDichotomySol_def, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hμn
    _ ≤ D * ((∑ k ∈ Finset.range (n + 1), w k) + ∑' k : ℕ, w (k + (n + 1))) := by
        rw [mul_add, Finset.mul_sum, ← tsum_mul_left]; exact add_le_add h1 h2
    _ = D * ‖y‖ := by rw [hw_sum.sum_add_tsum_nat_add (n + 1), WeightedLp.norm_eq_tsum_mul_norm_one]

/-- When `y 0 = 0`, the initial value `oneSidedDichotomySol A P y 0` lies in `ker (P 0)`. -/
theorem oneSidedDichotomySol_mem_ker [CompleteSpace X] {A P : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {D lam β : ℝ}
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (hβ : -lam ≤ β)
    {y : OneSidedLOne hμ hν β X} (hy0 : y 0 = 0) :
    oneSidedDichotomySol A P y 0 ∈ LinearMap.ker (P 0 : X →ₗ[𝕜] X) := by
  rw [LinearMap.mem_ker]; change P 0 (oneSidedDichotomySol A P y 0) = 0
  rw [oneSidedDichotomySol_def, Finset.range_one, Finset.sum_singleton, oneSidedEvol_self,
    ContinuousLinearMap.id_apply, hy0, map_zero, zero_sub, map_neg,
    ContinuousLinearMap.map_tsum (P 0) (oneSidedDichotomySol_summable hDich hβ y 0)]
  have hzero : (fun k : ℕ ↦ P 0 (oneSidedEvolBack A P 0 (0 + 1 + k) (y (0 + 1 + k)))) =
      fun _ ↦ 0 := funext fun k ↦ oneSidedEvolBack_apply_mem_ker (Nat.zero_le _)
    (hDich.proj_idem _) (hDich.evol_ker_isom (Nat.zero_le _)) (y (0 + 1 + k))
  simp [hzero]

/-- `oneSidedDichotomySol A P y` solves `x (n + 1) - A n (x n) = y (n + 1)` for all `n : ℕ`. -/
theorem oneSidedDichotomySol_diff [CompleteSpace X] {A P : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} {hμ : IsOneSidedGrowthRate μ} {hν : ∀ n : ℕ, 1 ≤ ν n} {D lam β : ℝ}
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (hβ : -lam ≤ β)
    (y : OneSidedLOne hμ hν β X) (n : ℕ) :
    oneSidedDichotomySol A P y (n + 1) - A n (oneSidedDichotomySol A P y n) = y (n + 1) := by
  have hsum_n := oneSidedDichotomySol_summable hDich hβ y n
  have hstep (k : ℕ) : A n (oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))) =
      oneSidedEvolBack A P (n + 1) (n + 1 + k) (y (n + 1 + k)) := by
    rw [← ContinuousLinearMap.comp_apply, step_comp_oneSidedEvolBack (by omega)
      (hDich.proj_idem _) (hDich.commute n) (hDich.ker_isom n) (hDich.evol_ker_isom (by omega))]
  have hA_s₁ : A n (∑ k ∈ Finset.range (n + 1), oneSidedEvol A n k (P k (y k))) =
      (∑ k ∈ Finset.range (n + 2), oneSidedEvol A (n + 1) k (P k (y k))) -
        P (n + 1) (y (n + 1)) := by
    rw [map_sum, Finset.sum_congr rfl fun k hk ↦ by
      rw [← ContinuousLinearMap.comp_apply,
        ← oneSidedEvol_succ_left A (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
    have hsucc := Finset.sum_range_succ (fun k ↦ oneSidedEvol A (n + 1) k (P k (y k))) (n + 1)
    rw [oneSidedEvol_self, ContinuousLinearMap.id_apply] at hsucc; rw [hsucc, add_sub_cancel_right]
  have hA_t₁ : A n (∑' k : ℕ, oneSidedEvolBack A P n (n + 1 + k) (y (n + 1 + k))) =
      (y (n + 1) - P (n + 1) (y (n + 1))) +
        ∑' k : ℕ, oneSidedEvolBack A P (n + 1) (n + 1 + 1 + k) (y (n + 1 + 1 + k)) := by
    rw [ContinuousLinearMap.map_tsum (A n) hsum_n, tsum_congr hstep,
      ((hsum_n.map (A n) (A n).continuous).congr hstep).tsum_eq_zero_add, add_zero,
      oneSidedEvolBack_self (hDich.proj_idem (n + 1)), sub_apply, ContinuousLinearMap.id_apply]
    congr 1; exact tsum_congr fun k ↦ by rw [show n + 1 + (k + 1) = n + 1 + 1 + k by omega]
  have hA_eq : A n (oneSidedDichotomySol A P y n) =
      oneSidedDichotomySol A P y (n + 1) - y (n + 1) := by
    rw [oneSidedDichotomySol_def, oneSidedDichotomySol_def, map_sub, hA_s₁, hA_t₁]; abel
  rw [hA_eq, sub_sub_cancel]

/-- **One-sided dichotomy implies admissibility** (`\label{theo: from dich to adm}`): if
`(A_n)_{n ∈ ℕ}` admits a `(μ, ν)`-dichotomy with projections `P_n`, exponent `λ > 0`, and growth
condition `sup_n μ_n^{-ε} ν_n < +∞` for some `ε ∈ [0, λ)`, then for every
`β ∈ (-(λ - ε), λ)` and `y ∈ ℓ^1_{β, 0}`, there is a unique `x ∈ ℓ^∞_{β, ker P_0}` solving
`x_{n+1} - A_n x_n = y_{n+1}` for all `n ∈ ℕ`. -/
theorem oneSided_from_dichotomy_to_admissibility [CompleteSpace X]
    {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam eps β : ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    (hDich : HasOneSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-eps) * ν n))
    (hβ₁ : -(lam - eps) < β) (hβ₂ : β < lam) :
    ∀ y : OneSidedLOneZero 𝕜 hμ hν β X,
      ∃! x : OneSidedLInftySub 𝕜 hμ β (LinearMap.ker (P 0 : X →ₗ[𝕜] X)),
        ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
          A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1) := by
  intro y; have hβ_low : -lam ≤ β := by linarith [heps₀, hβ₁]
  let xSeq : OneSidedLInfty hμ β X := WeightedLp.ofForallMulLe
    (oneSidedDichotomySol A P (y : OneSidedLOne hμ hν β X))
    (C := D * ‖(y : OneSidedLOne hμ hν β X)‖) fun n ↦ by
      simpa [oneSidedInftyWeight_def] using
        oneSidedDichotomySol_norm_le hDich hβ_low hβ₂.le (y : OneSidedLOne hμ hν β X) n
  have hxMem : xSeq ∈ OneSidedLInftySub 𝕜 hμ β (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) := by
    rw [mem_oneSidedLInftySub_iff]
    exact oneSidedDichotomySol_mem_ker hDich hβ_low ((mem_oneSidedLOneZero_iff hμ hν β _).mp y.2)
  refine ⟨⟨xSeq, hxMem⟩, fun n ↦ oneSidedDichotomySol_diff hDich hβ_low _ n, ?_⟩
  rintro ⟨x', hx'Mem⟩ hx'Diff; apply Subtype.ext; ext n
  have hevol (m : ℕ) : oneSidedEvol A m 0 ((x' : OneSidedLInfty hμ β X) 0 - xSeq 0) =
      (x' : OneSidedLInfty hμ β X) m - xSeq m :=
    oneSidedEvol_diff_eq A (Nat.zero_le m) fun k _ _ ↦ by
      rw [hx'Diff k]; simp only [xSeq, WeightedLp.ofForallMulLe_apply]
      exact (oneSidedDichotomySol_diff hDich hβ_low _ k).symm
  have hker0 : (x' : OneSidedLInfty hμ β X) 0 - xSeq 0 ∈ LinearMap.ker (P 0 : X →ₗ[𝕜] X) :=
    (LinearMap.ker (P 0 : X →ₗ[𝕜] X)).sub_mem ((mem_oneSidedLInftySub_iff hμ β _ x').mp hx'Mem)
      ((mem_oneSidedLInftySub_iff hμ β _ xSeq).mp hxMem)
  obtain ⟨M, hM⟩ := hGrowth; let d : OneSidedLInfty hμ β X := x' - xSeq
  have hbound (m : ℕ) : ‖(x' : OneSidedLInfty hμ β X) 0 - xSeq 0‖ ≤
      (D * M * (μ 0) ^ lam * ‖d‖) * (μ m) ^ (-(lam + β - eps)) := by
    have hback : oneSidedEvolBack A P 0 m (d m) = (x' : OneSidedLInfty hμ β X) 0 - xSeq 0 := by
      have hm_ev : oneSidedEvol A m 0 ((x' : OneSidedLInfty hμ β X) 0 - xSeq 0) = d m := by
        simpa [d, WeightedLp.sub_apply] using hevol m
      rw [← hm_ev]; exact oneSidedEvolBack_apply_oneSidedEvol (Nat.zero_le m)
        (hDich.proj_idem m) (hDich.evol_ker_isom (Nat.zero_le m)) hker0
    have h1 : ‖(x' : OneSidedLInfty hμ β X) 0 - xSeq 0‖ ≤ D * ν m * (μ m / μ 0) ^ (-lam) * ‖d m‖ :=
      hback ▸ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDich.unstable_bound (Nat.zero_le m)) (norm_nonneg _))
    have hμ0 := hμ.pos 0; have hμm := hμ.pos m
    have hνm : ν m ≤ M * (μ m) ^ eps := by
      calc ν m = (μ m) ^ eps * ((μ m) ^ (-eps) * ν m) := by
            rw [← mul_assoc, ← Real.rpow_add hμm, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ M * (μ m) ^ eps := by
            rw [mul_comm (M : ℝ)]; exact mul_le_mul_of_nonneg_left (hM ⟨m, rfl⟩)
              (Real.rpow_nonneg hμm.le eps)
    have hdm : ‖d m‖ ≤ (μ m) ^ (-β) * ‖d‖ := by
      have hle := WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero d m
      rw [oneSidedInftyWeight_def] at hle
      calc ‖d m‖ = (μ m) ^ (-β) * ((μ m) ^ β * ‖d m‖) := by
            rw [← mul_assoc, ← Real.rpow_add hμm, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (μ m) ^ (-β) * ‖d‖ := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hμm.le _)
    have hpow : (μ m) ^ eps * (μ m / μ 0) ^ (-lam) * (μ m) ^ (-β) =
        (μ 0) ^ lam * (μ m) ^ (-(lam + β - eps)) := by
      rw [Real.div_rpow hμm.le hμ0.le, Real.rpow_neg hμm.le, Real.rpow_neg hμ0.le,
        Real.rpow_neg hμm.le, Real.rpow_neg hμm.le, Real.rpow_sub hμm, Real.rpow_add hμm]
      field_simp
    have hM0 : 0 ≤ M := (mul_pos (Real.rpow_pos_of_pos (hμ.pos 0) _)
      (lt_of_lt_of_le zero_lt_one (hν 0))).le.trans (hM ⟨0, rfl⟩)
    have hD0 := hDich.D_pos.le; have hr0 := Real.rpow_nonneg (div_pos hμm hμ0).le (-lam)
    exact h1.trans ((by gcongr : D * ν m * (μ m / μ 0) ^ (-lam) * ‖d m‖ ≤
      D * (M * (μ m) ^ eps) * (μ m / μ 0) ^ (-lam) * ((μ m) ^ (-β) * ‖d‖)).trans_eq (by
      linear_combination (D * M * ‖d‖) * hpow))
  have hgap : 0 < lam + β - eps := by
    by_cases hβ0 : 0 ≤ β
    · simpa [sub_add_eq_add_sub] using add_pos_of_pos_of_nonneg (sub_pos.mpr heps₁) hβ0
    · linarith
  have htend : Tendsto (fun m : ℕ ↦ (D * M * (μ 0) ^ lam * ‖d‖) *
      (μ m) ^ (-(lam + β - eps))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hgap).comp
      hμ.tendsto_atTop).const_mul (D * M * (μ 0) ^ lam * ‖d‖)
  have hzero : (x' : OneSidedLInfty hμ β X) 0 - xSeq 0 = 0 := norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound))
    (norm_nonneg _))
  have hev := hevol n; rw [hzero, map_zero] at hev; exact sub_eq_zero.mp hev.symm

end DichotomyToAdmissibility

/-! ### Section 2: Single-entry forcing sequences in `ℓ^1_{γ, 0}` -/

section SingleOneZero

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Continuous linear embedding sending `v : X` to the single-entry sequence supported at
`n ≠ 0` inside `OneSidedLOneZero 𝕜 hμ hν γ X`. -/
def oneSidedSingleOneZero
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (γ : ℝ)
    {n : ℕ} (hn : n ≠ 0) : X →L[𝕜] OneSidedLOneZero 𝕜 hμ hν γ X :=
  (WeightedLp.singleCLM (p := 1) 𝕜 n).codRestrict (OneSidedLOneZero 𝕜 hμ hν γ X) fun v ↦ by
    rw [mem_oneSidedLOneZero_iff]; simp [WeightedLp.single_apply_ne n v hn.symm]

/-- Pointwise evaluation of `oneSidedSingleOneZero`. -/
@[simp, grind =]
theorem oneSidedSingleOneZero_apply {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (γ : ℝ) {n : ℕ} (hn : n ≠ 0) (v : X) (m : ℕ) :
    ((oneSidedSingleOneZero 𝕜 hμ hν γ hn v : OneSidedLOne hμ hν γ X) m) =
      if m = n then v else 0 := by
  change WeightedLp.single 1 n v m = if m = n then v else 0; simp [Pi.single_apply]

/-- Norm formula `‖oneSidedSingleOneZero ... v‖ = μ_n^γ ν_n ‖v‖`. -/
theorem norm_oneSidedSingleOneZero {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (γ : ℝ) {n : ℕ} (hn : n ≠ 0) (v : X) :
    ‖oneSidedSingleOneZero 𝕜 hμ hν γ hn v‖ = (μ n) ^ γ * ν n * ‖v‖ := by
  change ‖(WeightedLp.single 1 n v : OneSidedLOne hμ hν γ X)‖ = (μ n) ^ γ * ν n * ‖v‖
  rw [WeightedLp.norm_single zero_lt_one n v, oneSidedOneWeight_def]

end SingleOneZero

/-! ### Section 3: Admissibility splitting and induced projections -/

section AdmissibilitySplitting

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Overlap uniqueness: if `y` belongs to `ℓ^1_{β, 0} ∩ ℓ^1_{-β, 0}` with `0 < β`, then the
unique solutions in `ℓ^∞_{β, Z}` and `ℓ^∞_{-β, Z}` coincide pointwise. -/
theorem oneSided_adm_unique_overlap
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X} {β : ℝ} (hβ : 0 < β)
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    {yPos : OneSidedLOneZero 𝕜 hμ hν β X} {yNeg : OneSidedLOneZero 𝕜 hμ hν (-β) X}
    (hy : ∀ n : ℕ, (yPos : OneSidedLOne hμ hν β X) n = (yNeg : OneSidedLOne hμ hν (-β) X) n)
    {xPos : OneSidedLInftySub 𝕜 hμ β Z} {xNeg : OneSidedLInftySub 𝕜 hμ (-β) Z}
    (hxPos : ∀ n : ℕ, (xPos : OneSidedLInfty hμ β X) (n + 1) -
      A n ((xPos : OneSidedLInfty hμ β X) n) = (yPos : OneSidedLOne hμ hν β X) (n + 1))
    (hxNeg : ∀ n : ℕ, (xNeg : OneSidedLInfty hμ (-β) X) (n + 1) -
      A n ((xNeg : OneSidedLInfty hμ (-β) X) n) = (yNeg : OneSidedLOne hμ hν (-β) X) (n + 1)) :
    ∀ n : ℕ, (xPos : OneSidedLInfty hμ β X) n = (xNeg : OneSidedLInfty hμ (-β) X) n := by
  let xIncl : OneSidedLInftySub 𝕜 hμ (-β) Z := oneSidedLInftySubInclNeg 𝕜 hμ hβ.le Z xPos
  have hEq : xIncl = xNeg := (hAdmNeg yNeg).unique (fun n ↦ by
    simp only [xIncl, oneSidedLInftySubInclNeg_apply, hxPos n, hy (n + 1)]) hxNeg
  intro n; simpa [xIncl] using congrArg (fun x : OneSidedLInftySub 𝕜 hμ (-β) Z ↦
    (x : OneSidedLInfty hμ (-β) X) n) hEq

/-- Closed-graph bounded linear solution operator `T_γ : ℓ^1_{γ, 0} →L[𝕜] ℓ^∞_{γ, Z}`
associated to proper admissibility of `(ℓ^1_{γ, 0}, ℓ^∞_{γ, Z})`. -/
def oneSidedAdmSolOp [CompleteSpace X] (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (γ : ℝ)
    (hAdm : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1)) :
    OneSidedLOneZero 𝕜 hμ hν γ X →L[𝕜] OneSidedLInftySub 𝕜 hμ γ Z :=
  have : CompleteSpace (OneSidedLOneZero 𝕜 hμ hν γ X) := completeSpace_oneSidedLOneZero hμ hν γ
  have : CompleteSpace (OneSidedLInftySub 𝕜 hμ γ Z) := completeSpace_oneSidedLInftySub hμ γ hZ
  let sol (y : OneSidedLOneZero 𝕜 hμ hν γ X) := Classical.choose (hAdm y).exists
  have hsol (y : OneSidedLOneZero 𝕜 hμ hν γ X) (n : ℕ) := Classical.choose_spec (hAdm y).exists n
  let g : OneSidedLOneZero 𝕜 hμ hν γ X →ₗ[𝕜] OneSidedLInftySub 𝕜 hμ γ Z :=
    { toFun := sol
      map_add' := fun y₁ y₂ ↦ Eq.symm <| (hAdm (y₁ + y₂)).unique (fun n ↦ by
        simp only [Submodule.coe_add, WeightedLp.add_apply, map_add]
        have h1 := hsol y₁ n; have h2 := hsol y₂ n; rw [← sub_add_sub_comm, h1, h2])
        (hsol (y₁ + y₂))
      map_smul' := fun c y ↦ Eq.symm <| (hAdm (c • y)).unique (fun n ↦ by
        simp only [RingHom.id_apply, Submodule.coe_smul, WeightedLp.smul_apply, map_smul,
          ← smul_sub]
        rw [hsol y n]) (hsol (c • y)) }
  ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u y x hu hgu ↦ by
    refine (hAdm y).unique (fun n ↦ ?_) (hsol y)
    let evalInfty (m : ℕ) :=
      (WeightedLp.evalCLM (p := ∞) 𝕜 m).comp (OneSidedLInftySub 𝕜 hμ γ Z).subtypeL
    let evalOne (m : ℕ) :=
      (WeightedLp.evalCLM (p := 1) 𝕜 m).comp (OneSidedLOneZero 𝕜 hμ hν γ X).subtypeL
    have hL1 : Tendsto (fun k ↦ (g (u k) : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((g (u k) : OneSidedLInfty hμ γ X) n)) atTop
        (𝓝 ((x : OneSidedLInfty hμ γ X) (n + 1) - A n ((x : OneSidedLInfty hμ γ X) n))) :=
      ((evalInfty (n + 1)).continuous.tendsto x |>.comp hgu).sub
        (((A n).comp (evalInfty n)).continuous.tendsto x |>.comp hgu)
    have hL2 : Tendsto (fun k ↦ (u k : OneSidedLOne hμ hν γ X) (n + 1)) atTop
        (𝓝 ((y : OneSidedLOne hμ hν γ X) (n + 1))) :=
      (evalOne (n + 1)).continuous.tendsto y |>.comp hu
    have heq : (fun k ↦ (g (u k) : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((g (u k) : OneSidedLInfty hμ γ X) n)) =
        fun k ↦ (u k : OneSidedLOne hμ hν γ X) (n + 1) := funext fun k ↦ hsol (u k) n
    rw [heq] at hL1; exact tendsto_nhds_unique hL1 hL2

/-- Difference equation satisfied by `oneSidedAdmSolOp`. -/
theorem oneSidedAdmSolOp_diff [CompleteSpace X] (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (γ : ℝ)
    (hAdm : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1))
    (y : OneSidedLOneZero 𝕜 hμ hν γ X) (n : ℕ) :
    ((oneSidedAdmSolOp A hμ hν Z hZ γ hAdm y : OneSidedLInfty hμ γ X) (n + 1)) -
      A n ((oneSidedAdmSolOp A hμ hν Z hZ γ hAdm y : OneSidedLInfty hμ γ X) n) =
      (y : OneSidedLOne hμ hν γ X) (n + 1) :=
  Classical.choose_spec (hAdm y).exists n

/-- Uniqueness characterization of `oneSidedAdmSolOp`. -/
theorem oneSidedAdmSolOp_eq_of_diff [CompleteSpace X] (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (γ : ℝ)
    (hAdm : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1))
    {y : OneSidedLOneZero 𝕜 hμ hν γ X} {x : OneSidedLInftySub 𝕜 hμ γ Z}
    (hx : ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
      A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1)) :
    x = oneSidedAdmSolOp A hμ hν Z hZ γ hAdm y :=
  (hAdm y).unique hx (oneSidedAdmSolOp_diff A hμ hν Z hZ γ hAdm y)

/-- Stable subspace `S(n) = {v ∈ X | sup_{m ≥ n} ‖𝒜(m, n) v‖ < +∞}` at time `n : ℕ`. -/
def oneSidedStableSubmodule (A : ℕ → X →L[𝕜] X) (n : ℕ) : Submodule 𝕜 X where
  carrier := {v : X | BddAbove (Set.range fun m : ℕ ↦ ‖oneSidedEvol A m n v‖)}
  zero_mem' := ⟨0, by rintro _ ⟨m, rfl⟩; simp⟩
  add_mem' := by
    rintro u v ⟨Cu, hCu⟩ ⟨Cv, hCv⟩; refine ⟨Cu + Cv, ?_⟩; rintro _ ⟨m, rfl⟩
    dsimp only; rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hCu ⟨m, rfl⟩) (hCv ⟨m, rfl⟩))
  smul_mem' := by
    rintro c v ⟨C, hC⟩; refine ⟨‖c‖ * C, ?_⟩; rintro _ ⟨m, rfl⟩
    dsimp only; rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ⟨m, rfl⟩) (norm_nonneg c)

/-- Membership in `oneSidedStableSubmodule A n`. -/
@[simp, grind =]
theorem mem_oneSidedStableSubmodule_iff (A : ℕ → X →L[𝕜] X) (n : ℕ) (v : X) :
    v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n ↔
      BddAbove (Set.range fun m : ℕ ↦ ‖oneSidedEvol A m n v‖) := Iff.rfl

/-- Equivalent `Set.Ici n` characterization of `oneSidedStableSubmodule A n`. -/
theorem mem_oneSidedStableSubmodule_iff_ici (A : ℕ → X →L[𝕜] X) (n : ℕ) (v : X) :
    v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n ↔
      BddAbove ((fun m : ℕ ↦ ‖oneSidedEvol A m n v‖) '' Set.Ici n) := by
  rw [mem_oneSidedStableSubmodule_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨m, _, rfl⟩; exact hC ⟨m, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C ‖v‖, ?_⟩⟩
  rintro _ ⟨m, rfl⟩; by_cases hnm : n ≤ m
  · exact le_trans (hC ⟨m, hnm, rfl⟩) (le_max_left _ _)
  · have hself := oneSidedEvol_self A n; rw [oneSidedEvol_def, Nat.sub_self] at hself
    have hev : oneSidedEvol A m n = ContinuousLinearMap.id 𝕜 X := by
      rw [oneSidedEvol_def, Nat.sub_eq_zero_of_le (not_le.mp hnm).le, hself]
    change ‖oneSidedEvol A m n v‖ ≤ max C ‖v‖; rw [hev, ContinuousLinearMap.id_apply]
    exact le_max_right _ _

/-- Explicit upper-bound characterization of `oneSidedStableSubmodule A n`. -/
theorem mem_oneSidedStableSubmodule_iff_exists (A : ℕ → X →L[𝕜] X) (n : ℕ) (v : X) :
    v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n ↔
      ∃ C : ℝ, ∀ m : ℕ, n ≤ m → ‖oneSidedEvol A m n v‖ ≤ C := by
  rw [mem_oneSidedStableSubmodule_iff_ici]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun m hm ↦ hC ⟨m, hm, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨m, hm, rfl⟩; exact hC m hm⟩⟩

/-- Forward invariance `A_n S(n) ⊆ S(n + 1)` of the stable subspace. -/
theorem map_mem_oneSidedStableSubmodule {A : ℕ → X →L[𝕜] X} {n : ℕ} {v : X}
    (hv : v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n) :
    A n v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A (n + 1) := by
  obtain ⟨C, hC⟩ := (mem_oneSidedStableSubmodule_iff_exists A n v).mp hv
  refine (mem_oneSidedStableSubmodule_iff_exists A (n + 1) _).mpr ⟨C, fun m hm ↦ ?_⟩
  rw [← ContinuousLinearMap.comp_apply, oneSidedEvol_succ_right A hm]
  exact hC m (Nat.le_of_succ_le hm)

/-- Unstable subspace `U(n) = 𝒜(n, 0)(Z)` at time `n : ℕ`. -/
def oneSidedUnstableSubmodule (A : ℕ → X →L[𝕜] X) (Z : Submodule 𝕜 X) (n : ℕ) : Submodule 𝕜 X :=
  Submodule.map (oneSidedEvol A n 0 : X →ₗ[𝕜] X) Z

/-- Definitional unfolding of `oneSidedUnstableSubmodule`. -/
theorem oneSidedUnstableSubmodule_def (A : ℕ → X →L[𝕜] X) (Z : Submodule 𝕜 X) (n : ℕ) :
    oneSidedUnstableSubmodule A Z n = Submodule.map (oneSidedEvol A n 0 : X →ₗ[𝕜] X) Z := rfl

/-- Membership characterization of `oneSidedUnstableSubmodule`. -/
@[simp, grind =]
theorem mem_oneSidedUnstableSubmodule_iff (A : ℕ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (n : ℕ) (v : X) :
    v ∈ oneSidedUnstableSubmodule A Z n ↔ ∃ z ∈ Z, oneSidedEvol A n 0 z = v := by
  rw [oneSidedUnstableSubmodule_def, Submodule.mem_map]; rfl

/-- At `n = 0`, `oneSidedUnstableSubmodule A Z 0 = Z`. -/
@[simp]
theorem oneSidedUnstableSubmodule_zero (A : ℕ → X →L[𝕜] X) (Z : Submodule 𝕜 X) :
    oneSidedUnstableSubmodule A Z 0 = Z := by ext v; simp

/-- Forward invariance `A_n U(n) ⊆ U(n + 1)` of the unstable subspace. -/
theorem map_mem_oneSidedUnstableSubmodule {A : ℕ → X →L[𝕜] X} {Z : Submodule 𝕜 X} {n : ℕ}
    {v : X} (hv : v ∈ oneSidedUnstableSubmodule A Z n) :
    A n v ∈ oneSidedUnstableSubmodule A Z (n + 1) := by
  obtain ⟨z, hz, rfl⟩ := (mem_oneSidedUnstableSubmodule_iff A Z n v).mp hv
  refine (mem_oneSidedUnstableSubmodule_iff A Z (n + 1) _).mpr ⟨z, hz, ?_⟩
  rw [← ContinuousLinearMap.comp_apply, oneSidedEvol_succ_left A (Nat.zero_le n)]

private lemma bdd_tail_mem_stable_of_infty {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {β : ℝ} (hβ : 0 ≤ β) {A : ℕ → X →L[𝕜] X} (x : OneSidedLInfty hμ β X) (n : ℕ)
    (hsol : ∀ m : ℕ, n ≤ m → x (m + 1) = A m (x m)) :
    x n ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n := by
  refine (mem_oneSidedStableSubmodule_iff_exists A n _).mpr ⟨‖x‖ / (μ 0) ^ β, fun m hm ↦ ?_⟩
  rw [oneSidedEvol_eq_of_sol A hm fun k hk _ ↦ hsol k hk]
  have hle := WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x m
  rw [oneSidedInftyWeight_def] at hle
  have hμ_le := Real.rpow_le_rpow (hμ.pos 0).le (hμ.le_of_le (Nat.zero_le m)) hβ
  exact (le_div_iff₀' (Real.rpow_pos_of_pos (hμ.pos 0) β)).mpr
    (le_trans (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _)) hle)

private lemma split_succ_unstable_from_sol {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {hν : ∀ n : ℕ, 1 ≤ ν n} {β : ℝ} {A : ℕ → X →L[𝕜] X} {Z : Submodule 𝕜 X}
    {k : ℕ} (v : X) {y : OneSidedLOneZero 𝕜 hμ hν β X}
    (hy : ∀ m : ℕ, (y : OneSidedLOne hμ hν β X) m = if m = k + 1 then v else 0)
    {x : OneSidedLInftySub 𝕜 hμ β Z}
    (hx : ∀ m : ℕ, (x : OneSidedLInfty hμ β X) (m + 1) -
      A m ((x : OneSidedLInfty hμ β X) m) = (y : OneSidedLOne hμ hν β X) (m + 1)) :
    v - (x : OneSidedLInfty hμ β X) (k + 1) ∈ oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z (k + 1) := by
  let xSeq : OneSidedLInfty hμ β X := x
  have hxk : oneSidedEvol A k 0 (xSeq 0) = xSeq k :=
    oneSidedEvol_eq_of_sol A (Nat.zero_le k) fun j _ hjk ↦ sub_eq_zero.mp <| by
      have hyj : (y : OneSidedLOne hμ hν β X) (j + 1) = 0 := by rw [hy]; split_ifs <;> [omega; rfl]
      simpa [hyj] using hx j
  have hdiff : xSeq (k + 1) - A k (xSeq k) = v := by simpa [hy] using hx k
  have hsub : v - xSeq (k + 1) = oneSidedEvol A (k + 1) 0 (-xSeq 0) := by
    rw [show v - xSeq (k + 1) = -(A k (xSeq k)) by rw [← hdiff]; abel, ← hxk,
      ← ContinuousLinearMap.comp_apply, ← oneSidedEvol_succ_left A (Nat.zero_le k), map_neg]
  exact (mem_oneSidedUnstableSubmodule_iff A Z (k + 1) _).mpr
    ⟨-xSeq 0, Z.neg_mem ((mem_oneSidedLInftySub_iff hμ β Z x).mp x.2), hsub.symm⟩

private lemma split_succ_from_sol {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {hν : ∀ n : ℕ, 1 ≤ ν n} {β : ℝ} (hβ : 0 ≤ β) {A : ℕ → X →L[𝕜] X} {Z : Submodule 𝕜 X}
    {k : ℕ} (v : X) {y : OneSidedLOneZero 𝕜 hμ hν β X}
    (hy : ∀ m : ℕ, (y : OneSidedLOne hμ hν β X) m = if m = k + 1 then v else 0)
    {x : OneSidedLInftySub 𝕜 hμ β Z}
    (hx : ∀ m : ℕ, (x : OneSidedLInfty hμ β X) (m + 1) -
      A m ((x : OneSidedLInfty hμ β X) m) = (y : OneSidedLOne hμ hν β X) (m + 1)) :
    (x : OneSidedLInfty hμ β X) (k + 1) ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A (k + 1) ∧
      v - (x : OneSidedLInfty hμ β X) (k + 1) ∈ oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z (k + 1) :=
  ⟨bdd_tail_mem_stable_of_infty hμ hβ (x : OneSidedLInfty hμ β X) (k + 1) fun m hm ↦ sub_eq_zero.mp
    (by have hym : (y : OneSidedLOne hμ hν β X) (m + 1) = 0 := by
          rw [hy]; split_ifs <;> [omega; rfl]
        simpa [hym] using hx m),
    split_succ_unstable_from_sol hμ v hy hx⟩

private lemma split_zero_from_sol {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {hν : ∀ n : ℕ, 1 ≤ ν n} {β : ℝ} (hβ : 0 ≤ β) {A : ℕ → X →L[𝕜] X} {Z : Submodule 𝕜 X}
    (v : X) {y : OneSidedLOneZero 𝕜 hμ hν β X}
    (hy : ∀ m : ℕ, (y : OneSidedLOne hμ hν β X) m = if m = 1 then -A 0 v else 0)
    {x : OneSidedLInftySub 𝕜 hμ β Z}
    (hx : ∀ m : ℕ, (x : OneSidedLInfty hμ β X) (m + 1) -
      A m ((x : OneSidedLInfty hμ β X) m) = (y : OneSidedLOne hμ hν β X) (m + 1)) :
    v - (x : OneSidedLInfty hμ β X) 0 ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A 0 ∧
      (x : OneSidedLInfty hμ β X) 0 ∈ oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z 0 := by
  let xSeq : OneSidedLInfty hμ β X := x
  refine ⟨?_, by
    rw [oneSidedUnstableSubmodule_zero]; exact (mem_oneSidedLInftySub_iff hμ β Z x).mp x.2⟩
  let x0 : ℕ → X := fun m ↦ if m = 0 then v else 0
  have hx0_diff : ∀ m : ℕ, x0 (m + 1) - A m (x0 m) = (y : OneSidedLOne hμ hν β X) (m + 1) := by
    rintro (_ | m) <;> simp [x0, hy]
  refine (mem_oneSidedStableSubmodule_iff_exists A 0 _).mpr
    ⟨max ‖v - xSeq 0‖ (‖xSeq‖ / (μ 0) ^ β), fun m hm ↦ ?_⟩
  have hev := oneSidedEvol_diff_eq A hm fun k _ _ ↦ (hx0_diff k).trans (hx k).symm
  rcases m with _ | m
  · simp only [oneSidedEvol_self, ContinuousLinearMap.id_apply]; exact le_max_left _ _
  · rw [show x0 0 = v from rfl] at hev
    rw [hev, show x0 (m + 1) = 0 by simp [x0], zero_sub, norm_neg]
    have hle := WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero xSeq (m + 1)
    rw [oneSidedInftyWeight_def] at hle
    have hμ_le := Real.rpow_le_rpow (hμ.pos 0).le (hμ.le_of_le (Nat.zero_le (m + 1))) hβ
    exact ((le_div_iff₀' (Real.rpow_pos_of_pos (hμ.pos 0) β)).mpr
      (le_trans (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _)) hle)).trans (le_max_right _ _)

private lemma evol_zero_at_of_adm {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X} (γ : ℝ)
    (hAdm : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1))
    {w : X} (hw : w ∈ Z) {C : ℝ}
    (hBd : ∀ m : ℕ, (μ m) ^ γ * ‖oneSidedEvol A m 0 w‖ ≤ C) (n : ℕ) :
    oneSidedEvol A n 0 w = 0 := by
  let xSeq : OneSidedLInfty hμ γ X :=
    WeightedLp.ofForallMulLe (fun m ↦ oneSidedEvol A m 0 w) (C := C) fun m ↦ by
      rw [oneSidedInftyWeight_def]; exact hBd m
  have hxMem : xSeq ∈ OneSidedLInftySub 𝕜 hμ γ Z := by
    rw [mem_oneSidedLInftySub_iff]; simpa [xSeq] using hw
  have hxDiff : ∀ m : ℕ, xSeq (m + 1) - A m (xSeq m) =
      (0 : OneSidedLOneZero 𝕜 hμ hν γ X).1 (m + 1) := fun m ↦ by
    simp only [xSeq, WeightedLp.ofForallMulLe_apply]
    rw [← ContinuousLinearMap.comp_apply, ← oneSidedEvol_succ_left A (Nat.zero_le m), sub_self]; rfl
  have hEq : (⟨xSeq, hxMem⟩ : OneSidedLInftySub 𝕜 hμ γ Z) = 0 :=
    (hAdm 0).unique hxDiff (fun _ ↦ by simp)
  simpa [xSeq] using congrArg (fun x : OneSidedLInftySub 𝕜 hμ γ Z ↦
    (x : OneSidedLInfty hμ γ X) n) hEq

/-- **Splitting lemma** (`\label{lem: spliting}`): under admissibility in `ℓ^∞_{β, Z}` and
`ℓ^∞_{-β, Z}` with `β > 0`, `X` decomposes at every `n : ℕ` as the direct sum `S(n) ⊕ U(n)`. -/
theorem oneSided_isCompl_stable_unstable
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X} {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    (n : ℕ) :
    IsCompl (oneSidedStableSubmodule (𝕜 := 𝕜) A n) (oneSidedUnstableSubmodule A Z n) := by
  rw [isCompl_iff]; constructor
  · rw [Submodule.disjoint_def]; intro v hvS hvU
    obtain ⟨w, hwZ, rfl⟩ := (mem_oneSidedUnstableSubmodule_iff A Z n v).mp hvU
    obtain ⟨M, hM⟩ := (mem_oneSidedStableSubmodule_iff_exists A n _).mp hvS
    let S₀ : ℝ := ∑ k ∈ Finset.range n, ‖oneSidedEvol A k 0 w‖
    have hμ0 : 0 < (μ 0) ^ (-β) := Real.rpow_pos_of_pos (hμ.pos 0) (-β)
    refine evol_zero_at_of_adm hμ hν (-β) hAdmNeg hwZ (C := (μ 0) ^ (-β) * max M S₀) (fun m ↦ ?_) n
    have hμ_le := Real.rpow_le_rpow_of_nonpos (hμ.pos 0) (hμ.le_of_le (Nat.zero_le m))
      (neg_nonpos.mpr hβ.le)
    have hx_bd : ‖oneSidedEvol A m 0 w‖ ≤ max M S₀ := by
      by_cases hnm : n ≤ m
      · rw [← oneSidedEvol_comp A (Nat.zero_le n) hnm, ContinuousLinearMap.comp_apply]
        exact (hM m hnm).trans (le_max_left _ _)
      · exact (Finset.single_le_sum (f := fun k ↦ ‖oneSidedEvol A k 0 w‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (not_le.mp hnm))).trans
          (le_max_right M S₀)
    exact le_trans (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hx_bd hμ0.le)
  · rw [Submodule.codisjoint_iff_exists_add_eq]; intro v; rcases n with _ | k
    · obtain ⟨x, hx, _⟩ := hAdmPos (oneSidedSingleOneZero 𝕜 hμ hν β one_ne_zero (-A 0 v))
      have hsp := split_zero_from_sol hμ hβ.le v
        (oneSidedSingleOneZero_apply 𝕜 hμ hν β one_ne_zero (-A 0 v)) hx
      exact ⟨_, _, hsp.1, hsp.2, sub_add_cancel _ _⟩
    · obtain ⟨x, hx, _⟩ := hAdmPos (oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k) v)
      have hsp := split_succ_from_sol hμ hβ.le v
        (oneSidedSingleOneZero_apply 𝕜 hμ hν β (Nat.succ_ne_zero k) v) hx
      exact ⟨_, _, hsp.1, hsp.2, add_sub_cancel _ _⟩

/-- For every `n : ℕ`, `A n` restricts to a bijection from `U(n)` onto `U(n + 1)`
(`\label{lem: isom}`). -/
theorem oneSided_unstable_bijective
    {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X} {β : ℝ}
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (n : ℕ) :
    Function.Bijective
      (fun v : oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z n ↦
        (⟨A n v.1, map_mem_oneSidedUnstableSubmodule v.2⟩ :
          oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z (n + 1))) := by
  constructor
  · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    have hA_eq : A n v₁ = A n v₂ := congrArg (·.1) hEq
    have hA_zero : A n (v₁ - v₂) = 0 := by rw [map_sub, hA_eq, sub_self]
    obtain ⟨z₀, hz₀, hz_eq⟩ := (mem_oneSidedUnstableSubmodule_iff A Z n _).mp
      ((oneSidedUnstableSubmodule A Z n).sub_mem hv₁ hv₂)
    have hvanish : ∀ m : ℕ, n + 1 ≤ m → oneSidedEvol A m 0 z₀ = 0 := fun m hm ↦ by
      rw [← oneSidedEvol_comp A (Nat.zero_le (n + 1)) hm, ContinuousLinearMap.comp_apply,
        oneSidedEvol_succ_left A (Nat.zero_le n), ContinuousLinearMap.comp_apply,
        hz_eq, hA_zero, map_zero]
    let C : ℝ := ∑ k ∈ Finset.range (n + 1), (μ k) ^ β * ‖oneSidedEvol A k 0 z₀‖
    have hzero : v₁ - v₂ = 0 := by
      rw [← hz_eq]; refine evol_zero_at_of_adm hμ hν β hAdmPos hz₀ (C := C) (fun m ↦ ?_) n
      by_cases hm : m < n + 1
      · exact Finset.single_le_sum (f := fun k ↦ (μ k) ^ β * ‖oneSidedEvol A k 0 z₀‖)
          (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hμ.pos k).le β) (norm_nonneg _))
          (Finset.mem_range.mpr hm)
      · rw [hvanish m (not_lt.mp hm), norm_zero, mul_zero]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hμ.pos k).le β)
          (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  · rintro ⟨w, hw⟩
    obtain ⟨z₀, hz₀, rfl⟩ := (mem_oneSidedUnstableSubmodule_iff A Z (n + 1) w).mp hw
    refine ⟨⟨oneSidedEvol A n 0 z₀, (mem_oneSidedUnstableSubmodule_iff A Z n _).mpr
      ⟨z₀, hz₀, rfl⟩⟩, Subtype.ext ?_⟩
    change A n (oneSidedEvol A n 0 z₀) = oneSidedEvol A (n + 1) 0 z₀
    rw [← ContinuousLinearMap.comp_apply, oneSidedEvol_succ_left A (Nat.zero_le n)]

/-- Explicit continuous projection `P_n : X →L[𝕜] X` onto `S(n)` along `U(n)` constructed from
the bounded admissibility solution operator `T_β`. -/
def oneSidedAdmProj [CompleteSpace X] (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (β : ℝ)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1)) : ℕ → X →L[𝕜] X
  | 0 =>
    let T := oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
    let eval0 : OneSidedLInftySub 𝕜 hμ β Z →L[𝕜] X :=
      (WeightedLp.evalCLM (p := ∞) 𝕜 0).comp (OneSidedLInftySub 𝕜 hμ β Z).subtypeL
    ContinuousLinearMap.id 𝕜 X -
      (eval0.comp (T.comp (oneSidedSingleOneZero 𝕜 hμ hν β one_ne_zero))).comp (-A 0)
  | k + 1 =>
    let T := oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
    let evalK : OneSidedLInftySub 𝕜 hμ β Z →L[𝕜] X :=
      (WeightedLp.evalCLM (p := ∞) 𝕜 (k + 1)).comp (OneSidedLInftySub 𝕜 hμ β Z).subtypeL
    evalK.comp (T.comp (oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k)))

/-- Evaluation of `oneSidedAdmProj` at `n = 0`. -/
theorem oneSidedAdmProj_zero_apply [CompleteSpace X] (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (β : ℝ)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1)) (v : X) :
    oneSidedAdmProj A hμ hν Z hZ β hAdmPos 0 v =
      v - ((oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
        (oneSidedSingleOneZero 𝕜 hμ hν β one_ne_zero (-A 0 v)) : OneSidedLInfty hμ β X) 0) := rfl

/-- Evaluation of `oneSidedAdmProj` at `n = k + 1`. -/
theorem oneSidedAdmProj_succ_apply [CompleteSpace X] (A : ℕ → X →L[𝕜] X) {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (β : ℝ)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (k : ℕ) (v : X) :
    oneSidedAdmProj A hμ hν Z hZ β hAdmPos (k + 1) v =
      ((oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
        (oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k) v) : OneSidedLInfty hμ β X)
        (k + 1)) := rfl

/-- Values of `oneSidedAdmProj` lie in `oneSidedStableSubmodule`. -/
theorem oneSidedAdmProj_mem_stable [CompleteSpace X] {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (n : ℕ) (v : X) :
    oneSidedAdmProj A hμ hν Z hZ β hAdmPos n v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n := by
  rcases n with _ | k
  · exact (split_zero_from_sol hμ hβ.le v
      (oneSidedSingleOneZero_apply 𝕜 hμ hν β one_ne_zero (-A 0 v))
      (oneSidedAdmSolOp_diff A hμ hν Z hZ β hAdmPos _)).1
  · exact (split_succ_from_sol hμ hβ.le v
      (oneSidedSingleOneZero_apply 𝕜 hμ hν β (Nat.succ_ne_zero k) v)
      (oneSidedAdmSolOp_diff A hμ hν Z hZ β hAdmPos _)).1

/-- Residual `v - oneSidedAdmProj ... n v` lies in `oneSidedUnstableSubmodule`. -/
theorem sub_oneSidedAdmProj_mem_unstable [CompleteSpace X] {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ}
    (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ}
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (n : ℕ) (v : X) :
    v - oneSidedAdmProj A hμ hν Z hZ β hAdmPos n v ∈ oneSidedUnstableSubmodule A Z n := by
  rcases n with _ | k
  · rw [oneSidedAdmProj_zero_apply, sub_sub_cancel, oneSidedUnstableSubmodule_zero]
    let x := oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
      (oneSidedSingleOneZero 𝕜 hμ hν β one_ne_zero (-A 0 v))
    exact (mem_oneSidedLInftySub_iff hμ β Z x.1).mp x.2
  · exact split_succ_unstable_from_sol hμ v
      (oneSidedSingleOneZero_apply 𝕜 hμ hν β (Nat.succ_ne_zero k) v)
      (oneSidedAdmSolOp_diff A hμ hν Z hZ β hAdmPos _)

/-- `oneSidedAdmProj` fixes vectors in `oneSidedStableSubmodule`. -/
theorem oneSidedAdmProj_eq_self_of_mem_stable [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    {n : ℕ} {v : X} (hv : v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n) :
    oneSidedAdmProj A hμ hν Z hZ β hAdmPos n v = v := by
  have hcomp := oneSided_isCompl_stable_unstable hμ hν hβ hAdmPos hAdmNeg n
  exact (sub_eq_zero.mp ((Submodule.disjoint_def.mp hcomp.disjoint) _
    ((oneSidedStableSubmodule A n).sub_mem hv (oneSidedAdmProj_mem_stable hμ hν hZ hβ hAdmPos n v))
    (sub_oneSidedAdmProj_mem_unstable hμ hν hZ hAdmPos n v))).symm

/-- `oneSidedAdmProj` vanishes on `oneSidedUnstableSubmodule`. -/
theorem oneSidedAdmProj_eq_zero_of_mem_unstable [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    {n : ℕ} {v : X} (hv : v ∈ oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z n) :
    oneSidedAdmProj A hμ hν Z hZ β hAdmPos n v = 0 := by
  have hcomp := oneSided_isCompl_stable_unstable hμ hν hβ hAdmPos hAdmNeg n
  have hU : oneSidedAdmProj A hμ hν Z hZ β hAdmPos n v ∈ oneSidedUnstableSubmodule A Z n := by
    simpa using (oneSidedUnstableSubmodule A Z n).sub_mem hv
      (sub_oneSidedAdmProj_mem_unstable hμ hν hZ hAdmPos n v)
  exact (Submodule.disjoint_def.mp hcomp.disjoint) _
    (oneSidedAdmProj_mem_stable hμ hν hZ hβ hAdmPos n v) hU

/-- Idempotence of `oneSidedAdmProj`. -/
theorem oneSidedAdmProj_idem [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    (n : ℕ) : IsIdempotentElem (oneSidedAdmProj A hμ hν Z hZ β hAdmPos n) := by
  ext v; exact oneSidedAdmProj_eq_self_of_mem_stable hμ hν hZ hβ hAdmPos hAdmNeg
    (oneSidedAdmProj_mem_stable hμ hν hZ hβ hAdmPos n v)

/-- Range of `oneSidedAdmProj` equals `oneSidedStableSubmodule`. -/
theorem oneSidedAdmProj_range [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    (n : ℕ) :
    LinearMap.range (oneSidedAdmProj A hμ hν Z hZ β hAdmPos n : X →ₗ[𝕜] X) =
      oneSidedStableSubmodule (𝕜 := 𝕜) A n := by
  ext v
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ oneSidedAdmProj_mem_stable hμ hν hZ hβ hAdmPos n u,
    fun hv ↦ ⟨v, oneSidedAdmProj_eq_self_of_mem_stable hμ hν hZ hβ hAdmPos hAdmNeg hv⟩⟩

/-- Kernel of `oneSidedAdmProj` equals `oneSidedUnstableSubmodule`. -/
theorem oneSidedAdmProj_ker [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    (n : ℕ) :
    LinearMap.ker (oneSidedAdmProj A hμ hν Z hZ β hAdmPos n : X →ₗ[𝕜] X) =
      oneSidedUnstableSubmodule A Z n := by
  ext v
  exact ⟨fun hv ↦ by
      simpa [show oneSidedAdmProj A hμ hν Z hZ β hAdmPos n v = 0 from hv] using
        sub_oneSidedAdmProj_mem_unstable hμ hν hZ hAdmPos n v,
    fun hv ↦ oneSidedAdmProj_eq_zero_of_mem_unstable hμ hν hZ hβ hAdmPos hAdmNeg hv⟩

/-- Intertwining `A n ∘ P n = P (n + 1) ∘ A n` for `oneSidedAdmProj`. -/
theorem oneSidedAdmProj_commute [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    (n : ℕ) :
    (A n).comp (oneSidedAdmProj A hμ hν Z hZ β hAdmPos n) =
      (oneSidedAdmProj A hμ hν Z hZ β hAdmPos (n + 1)).comp (A n) := by
  ext v; let P := oneSidedAdmProj A hμ hν Z hZ β hAdmPos
  have hS := map_mem_oneSidedStableSubmodule (oneSidedAdmProj_mem_stable hμ hν hZ hβ hAdmPos n v)
  have hU := map_mem_oneSidedUnstableSubmodule
    (sub_oneSidedAdmProj_mem_unstable hμ hν hZ hAdmPos n v)
  change A n (P n v) = P (n + 1) (A n v)
  rw [show A n v = A n (P n v) + A n (v - P n v) by rw [← map_add, add_sub_cancel], map_add,
    oneSidedAdmProj_eq_self_of_mem_stable hμ hν hZ hβ hAdmPos hAdmNeg hS,
    oneSidedAdmProj_eq_zero_of_mem_unstable hμ hν hZ hβ hAdmPos hAdmNeg hU, add_zero]

/-- `A n` induces a topological linear isomorphism `ker (P n) ≃L[𝕜] ker (P (n + 1))` for
`P = oneSidedAdmProj`. -/
theorem oneSided_isKerIsomorphism_unstable [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1))
    (n : ℕ) :
    IsKerIsomorphism (A n) (oneSidedAdmProj A hμ hν Z hZ β hAdmPos n)
      (oneSidedAdmProj A hμ hν Z hZ β hAdmPos (n + 1)) := by
  let P := oneSidedAdmProj A hμ hν Z hZ β hAdmPos
  have hker_n := oneSidedAdmProj_ker hμ hν hZ hβ hAdmPos hAdmNeg n
  have hker_succ := oneSidedAdmProj_ker hμ hν hZ hβ hAdmPos hAdmNeg (n + 1)
  rw [isKerIsomorphism_iff_bijective fun v hv ↦ by
    rw [hker_n] at hv; rw [hker_succ]; exact map_mem_oneSidedUnstableSubmodule hv]
  have hbij := oneSided_unstable_bijective hμ hν hAdmPos n
  refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hvEq ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hvEq' : (⟨A n v₁, map_mem_oneSidedUnstableSubmodule (hker_n ▸ hv₁)⟩ :
        oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z (n + 1)) =
        ⟨A n v₂, map_mem_oneSidedUnstableSubmodule (hker_n ▸ hv₂)⟩ :=
      Subtype.ext (congrArg (·.1) hvEq)
    exact Subtype.ext (congrArg (·.1) (@hbij.1 ⟨v₁, hker_n ▸ hv₁⟩ ⟨v₂, hker_n ▸ hv₂⟩ hvEq'))
  · obtain ⟨⟨v, hv'⟩, hv_eq⟩ := hbij.2 ⟨w, hker_succ ▸ hw⟩
    exact ⟨⟨v, hker_n ▸ hv'⟩, Subtype.ext (congrArg (·.1) hv_eq)⟩

end AdmissibilitySplitting

end Papers.arxiv_2406_04126
