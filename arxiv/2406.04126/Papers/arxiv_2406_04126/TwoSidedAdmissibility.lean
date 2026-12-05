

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

public import Papers.arxiv_2406_04126.TwoSidedSplitting

/-!
# Two-Sided $(\mu, \nu)$-Dichotomies and Admissibility

Quantitative bounds, Green operator estimates, and the converse admissibility-to-dichotomy
characterization for two-sided nonautonomous discrete linear systems $x_{n+1} = A_n x_n$
($n \in \mathbb{Z}$) on Banach spaces, building on the forward admissibility and splitting
infrastructure in `Papers.arxiv-2406.04126.TwoSidedSplitting`.

## Main declarations

* **Projection and direction bounds**: `twoSided_norm_admProj_le`,
  `twoSided_norm_evol_stable_le`, `twoSided_norm_evolBack_unstable_le`.
* **Green operator & converse**: `twoSidedGreenOp`, `twoSidedGreenOp_def`,
  `twoSidedGreenOp_apply_le`, `twoSidedGreenOp_apply_lt`, `twoSided_norm_green_le`,
  `twoSided_admissibility_to_dichotomy`.

## Source correspondence

`mainFinal.tex`, Section 4.1 (`\label{sec: charct two sided}`):
* Lines 998–1006, 1228–1229 (`\label{theo: adm to dich - two sided}`):
  `twoSided_admissibility_to_dichotomy`.
* Lines 1096–1104 (`\label{lem: projections are bounded two sided}`):
  `twoSided_norm_admProj_le`.
* Lines 1106–1134 (`\label{lem: bounds stable direction two sided}`):
  `twoSided_norm_evol_stable_le`.
* Lines 1136–1165 (`\label{lem: bounds unstable direction two sided}`):
  `twoSided_norm_evolBack_unstable_le`.
* Lines 1166–1226 (`\label{Green two sided}`): `twoSidedGreenOp`, `twoSided_norm_green_le`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2406_04126

section Helpers

private lemma rpow_mul_div_rpow_neg_self {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ c * (a / b) ^ (-c) = b ^ c := by
  rw [Real.rpow_neg (div_pos ha hb).le, Real.div_rpow ha.le hb.le, inv_div,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha c).ne']

private lemma rpow_neg_mul_div_rpow_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ (-c) * (b / a) ^ (-c) = b ^ (-c) := by
  rw [← Real.mul_rpow ha.le (div_pos hb ha).le, mul_div_cancel₀ b ha.ne']

private lemma rpow_shift_twice_le {a b γ g C r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 ≤ g) (hle : a ^ (2 * γ) ≤ b ^ (2 * γ)) (hgn : a ^ (-γ) * g ≤ C * b ^ (-γ) * r) :
    a ^ γ * g ≤ C * b ^ γ * r := by
  calc a ^ γ * g = a ^ (2 * γ) * (a ^ (-γ) * g) := by
          rw [show a ^ γ = a ^ (2 * γ) * a ^ (-γ) by rw [← Real.rpow_add ha]; ring_nf, mul_assoc]
    _ ≤ b ^ (2 * γ) * (a ^ (-γ) * g) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg ha.le _) hg)
    _ ≤ b ^ (2 * γ) * (C * b ^ (-γ) * r) := mul_le_mul_of_nonneg_left hgn (Real.rpow_nonneg hb.le _)
    _ = C * b ^ γ * r := by
        rw [show b ^ (2 * γ) * (C * b ^ (-γ) * r) = C * (b ^ (2 * γ) * b ^ (-γ)) * r by ring,
          ← Real.rpow_add hb]; ring_nf

private lemma weighted_single_op_bound {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {γ : ℝ}
    {T : TwoSidedLOne hμ hν γ X →L[𝕜] TwoSidedLInfty hμ γ X}
    {n m : ℤ} {v w u : X} {r C' : ℝ}
    (heq : T (WeightedLp.singleCLM 𝕜 n u) m = w) (hnu : ‖u‖ = ‖v‖)
    (hpow : (μ m) ^ γ * r = (μ n) ^ γ) (hC' : ‖T‖ ≤ C') :
    ‖w‖ ≤ C' * r * ν n * ‖v‖ := by
  let y : TwoSidedLOne hμ hν γ X := WeightedLp.singleCLM 𝕜 n u
  have hpt : (μ m) ^ γ * ‖w‖ ≤ ‖T y‖ := by
    rw [← heq]; simpa only [twoSidedInftyWeight_def, y] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (T y) m
  have hy_norm : ‖y‖ = (μ n) ^ γ * ν n * ‖v‖ := by
    dsimp only [y]; rw [WeightedLp.singleCLM_apply, WeightedLp.norm_single zero_lt_one,
      twoSidedOneWeight_def, hnu]
  have h2 : (μ m) ^ γ * ‖w‖ ≤ (μ m) ^ γ * (C' * r * ν n * ‖v‖) := calc
    (μ m) ^ γ * ‖w‖ ≤ ‖T‖ * ((μ n) ^ γ * ν n * ‖v‖) :=
        hpt.trans ((T.le_opNorm y).trans_eq (congrArg (‖T‖ * ·) hy_norm))
    _ ≤ C' * ((μ n) ^ γ * ν n * ‖v‖) := mul_le_mul_of_nonneg_right hC'
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hμ.pos n).le _) (le_trans zero_le_one (hν n)))
          (norm_nonneg v))
    _ = (μ m) ^ γ * (C' * r * ν n * ‖v‖) := by rw [← hpow]; ring
  exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos (hμ.pos m) γ)

end Helpers

/-! ### Quantitative direction bounds, Green operator, and converse -/

section DirectionBoundsAndGreen

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Uniform projection bound `‖P_n‖ ≤ D ν_n` (`n ∈ ℤ`) for `P = twoSidedAdmProj`. -/
theorem twoSided_norm_admProj_le [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    ∃ D > 0, ∀ n : ℤ, ‖twoSidedAdmProj A hμ hν β hAdmPos n‖ ≤ D * ν n := by
  classical
  set T := twoSidedAdmSolOp A hμ hν β hAdmPos
  refine ⟨‖T‖ + 1, by positivity, fun n ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (by linarith [hν n])) fun v ↦ ?_⟩
  rw [twoSidedAdmProj_apply]
  simpa only [mul_one] using weighted_single_op_bound hμ hν (T := T)
    (rfl : T (WeightedLp.singleCLM 𝕜 n v) n = T (WeightedLp.singleCLM 𝕜 n v) n) rfl
    (mul_one ((μ n) ^ β)) (by linarith : ‖T‖ ≤ ‖T‖ + 1)

/-- Exponential-type bound along the stable direction `S(n)`:
`∃ C > 0, ∀ m n, n ≤ m → ∀ v ∈ S(n), ‖𝒜(m, n) v‖ ≤ C (μ_m / μ_n)^{-β} ν_n ‖v‖`. -/
theorem twoSided_norm_evol_stable_le [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    ∃ C > 0, ∀ m n : ℤ, n ≤ m → ∀ v ∈ twoSidedStableSubmodule A n,
      ‖twoSidedEvol A m n v‖ ≤ C * (μ m / μ n) ^ (-β) * ν n * ‖v‖ := by
  classical
  set T := twoSidedAdmSolOp A hμ hν β hAdmPos
  refine ⟨‖T‖ + 1, by positivity, fun m n hnm v hv ↦ ?_⟩
  obtain ⟨Cs, hCs⟩ := mem_twoSidedStableSubmodule_iff.mp hv
  let xSeq : ℤ → X := fun k ↦ if n ≤ k then twoSidedEvol A k n v else 0
  let xNeg : TwoSidedLInfty hμ (-β) X :=
    WeightedLp.ofForallMulLe xSeq (C := (μ n) ^ (-β) * max Cs 0) fun k ↦ by
      rw [twoSidedInftyWeight_def]; by_cases hk : n ≤ k
      · simp only [xSeq, hk, ↓reduceIte]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (hμ.pos n) (hμ.le_of_le hk) (by linarith))
          ((hCs ⟨⟨k, hk⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
          (Real.rpow_nonneg (hμ.pos n).le _)
      · simp only [xSeq, hk, ↓reduceIte, norm_zero, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg (hμ.pos n).le _) (le_max_right _ _)
  let y₁ : TwoSidedLOne hμ hν β X := WeightedLp.singleCLM 𝕜 n v
  let y₂ : TwoSidedLOne hμ hν (-β) X := WeightedLp.singleCLM 𝕜 n v
  have hxNeg_sol : ∀ k : ℤ, xNeg (k + 1) - A k (xNeg k) = y₂ (k + 1) := fun k ↦ by
    rw [WeightedLp.ofForallMulLe_apply, WeightedLp.ofForallMulLe_apply]
    dsimp only [y₂]; rw [WeightedLp.singleCLM_apply]
    by_cases hk0 : n ≤ k
    · simp only [xSeq, show n ≤ k + 1 by omega, hk0, ↓reduceIte,
        WeightedLp.single_apply_ne n v (by omega : k + 1 ≠ n)]
      rw [← ContinuousLinearMap.comp_apply, twoSidedEvol_add_one_left A hk0, sub_self]
    · by_cases hk1 : n ≤ k + 1
      · have hkeq : k + 1 = n := by omega
        simp only [xSeq, hk0, ↓reduceIte, hkeq, le_rfl, twoSidedEvol_self,
          ContinuousLinearMap.id_apply, map_zero, sub_zero, WeightedLp.single_apply_self]
      · simp only [xSeq, hk1, hk0, ↓reduceIte, map_zero, sub_zero,
          WeightedLp.single_apply_ne n v (by omega : k + 1 ≠ n)]
  have hT_eq := twoSided_adm_unique_overlap hμ hν β hAdmAbs
    (fun k ↦ by simp only [y₁, y₂, WeightedLp.singleCLM_apply, WeightedLp.single_apply])
    (twoSidedAdmSolOp_diff_eq A hμ hν β hAdmPos y₁) hxNeg_sol m
  exact weighted_single_op_bound hμ hν (T := T)
    (by rw [hT_eq, WeightedLp.ofForallMulLe_apply]; simp [xSeq, hnm]) rfl
    (rpow_mul_div_rpow_neg_self (hμ.pos m) (hμ.pos n)) (by linarith : ‖T‖ ≤ ‖T‖ + 1)

/-- Exponential-type bound along the unstable direction `U(n)`:
`∃ C > 0, ∀ m n, m ≤ n → ∀ v ∈ U(n), ‖𝒜(m, n) v‖ ≤ C (μ_n / μ_m)^{-β} ν_n ‖v‖`. -/
theorem twoSided_norm_evolBack_unstable_le [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    ∃ C > 0, ∀ m n : ℤ, m ≤ n → ∀ v ∈ twoSidedUnstableSubmodule A n,
      ‖twoSidedEvolBack A (twoSidedAdmProj A hμ hν β hAdmPos) m n v‖ ≤
        C * (μ n / μ m) ^ (-β) * ν n * ‖v‖ := by
  classical
  set P := twoSidedAdmProj A hμ hν β hAdmPos
  set Tneg := twoSidedAdmSolOp A hμ hν (-β) hAdmNeg
  have hIdem := twoSidedAdmProj_isIdempotentElem hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hComm := twoSidedAdmProj_commute hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hIsom := twoSided_isKerIsomorphism_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hEvolIsom : ∀ {a b : ℤ}, a ≤ b → IsKerIsomorphism (twoSidedEvol A b a) (P a) (P b) :=
    fun {a b} hab ↦ (twoSidedEvol_isKerIsomorphism_iff A P).mp hIsom b a hab
  refine ⟨‖Tneg‖ + 1, by positivity, fun m n hmn v hv ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hm_lt
  · have hp0 := twoSidedAdmProj_eq_zero_of_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs hv
    rw [twoSidedEvolBack_self (hIdem m), sub_apply, ContinuousLinearMap.id_apply, hp0, sub_zero,
      div_self (hμ.pos m).ne', Real.one_rpow, mul_one]
    have hle1 : 1 ≤ (‖Tneg‖ + 1) * ν m := one_mul (1 : ℝ) ▸
      mul_le_mul (by linarith [norm_nonneg Tneg]) (hν m) zero_le_one (by positivity)
    exact (one_mul ‖v‖).symm.trans_le (mul_le_mul_of_nonneg_right hle1 (norm_nonneg v))
  · obtain ⟨z, hzn, hz_eq, Cz, hCz⟩ := mem_twoSidedUnstableSubmodule_iff.mp hv
    have hback_z : ∀ k : ℤ, k ≤ n → twoSidedEvolBack A P k n v = z k := fun k hk ↦ by
      have hzk_mem : z k ∈ LinearMap.ker (P k : X →ₗ[𝕜] X) := by
        rw [twoSidedAdmProj_ker hμ hν hβ hAdmPos hAdmNeg hAdmAbs k]
        exact mem_twoSidedUnstableSubmodule_iff.mpr ⟨z, rfl, fun j hj ↦ hz_eq j (by omega),
          ⟨Cz, by rintro _ ⟨j, rfl⟩; exact hCz ⟨⟨j.1, by omega⟩, rfl⟩⟩⟩
      have hevol_z : twoSidedEvol A n k (z k) = v := by
        rw [← hzn]; exact twoSidedEvol_eq_of_sol A hk fun j _ hj₂ ↦ by
          simpa only [add_sub_cancel_right] using hz_eq (j + 1) hj₂
      rw [← hevol_z]; exact twoSidedEvolBack_apply_twoSidedEvol hk (hIdem n) (hEvolIsom hk) hzk_mem
    let xSeq : ℤ → X := fun k ↦ if k < n then twoSidedEvolBack A P k n v else 0
    let xPos : TwoSidedLInfty hμ β X :=
      WeightedLp.ofForallMulLe xSeq (C := (μ n) ^ β * max Cz 0) fun k ↦ by
        rw [twoSidedInftyWeight_def]; by_cases hk : k < n
        · simp only [xSeq, hk, ↓reduceIte, hback_z k hk.le]
          exact mul_le_mul (Real.rpow_le_rpow (hμ.pos k).le (hμ.le_of_le hk.le) hβ.le)
            ((hCz ⟨⟨k, hk.le⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
            (Real.rpow_nonneg (hμ.pos n).le β)
        · simp only [xSeq, hk, ↓reduceIte, norm_zero, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (hμ.pos n).le β) (le_max_right _ _)
    let y₁ : TwoSidedLOne hμ hν β X := WeightedLp.singleCLM 𝕜 n (-v)
    let y₂ : TwoSidedLOne hμ hν (-β) X := WeightedLp.singleCLM 𝕜 n (-v)
    have hxPos_sol : ∀ k : ℤ, xPos (k + 1) - A k (xPos k) = y₁ (k + 1) := fun k ↦ by
      rw [WeightedLp.ofForallMulLe_apply, WeightedLp.ofForallMulLe_apply]
      dsimp only [y₁]; rw [WeightedLp.singleCLM_apply]
      by_cases hk1 : k + 1 < n
      · have hstep := DFunLike.congr_fun (step_comp_twoSidedEvolBack (by omega : k + 1 ≤ n)
          (hIdem n) (hComm k) (hIsom k) (hEvolIsom (by omega : k + 1 ≤ n))) v
        rw [ContinuousLinearMap.comp_apply] at hstep
        simp only [xSeq, hk1, show k < n by omega, ↓reduceIte,
          WeightedLp.single_apply_ne n (-v) (by omega : k + 1 ≠ n)]
        rw [hstep, sub_self]
      · by_cases hk0 : k < n
        · have hkeq : k + 1 = n := by omega
          have hstep := DFunLike.congr_fun (step_comp_twoSidedEvolBack (by omega : k + 1 ≤ n)
            (hIdem n) (hComm k) (hIsom k) (hEvolIsom (by omega : k + 1 ≤ n))) v
          rw [ContinuousLinearMap.comp_apply, hkeq, twoSidedEvolBack_self (hIdem n), sub_apply,
            ContinuousLinearMap.id_apply, twoSidedAdmProj_eq_zero_of_mem_unstable hμ hν hβ
              hAdmPos hAdmNeg hAdmAbs hv, sub_zero] at hstep
          have hstep' : A k (twoSidedEvolBack A P k n v) = v := hstep
          simp only [xSeq, hk0, hkeq, lt_irrefl n, ↓reduceIte, zero_sub, hstep',
            WeightedLp.single_apply_self]
        · simp only [xSeq, hk1, hk0, ↓reduceIte, map_zero, sub_zero,
            WeightedLp.single_apply_ne n (-v) (by omega : k + 1 ≠ n)]
    have hT_eq := twoSided_adm_unique_overlap hμ hν β hAdmAbs
      (fun k ↦ by simp only [y₁, y₂, WeightedLp.singleCLM_apply, WeightedLp.single_apply])
      hxPos_sol (twoSidedAdmSolOp_diff_eq A hμ hν (-β) hAdmNeg y₂) m
    exact weighted_single_op_bound hμ hν (T := Tneg)
      (by rw [← hT_eq, WeightedLp.ofForallMulLe_apply]; simp [xSeq, hm_lt]) (norm_neg v)
      (rpow_neg_mul_div_rpow_neg (hμ.pos m) (hμ.pos n)) (by linarith : ‖Tneg‖ ≤ ‖Tneg‖ + 1)

/-- Two-sided Green operator `𝒢(m, n)` associated with the admissibility projection
`P = twoSidedAdmProj A hμ hν β hAdmPos`:
`𝒜(m, n) P_n` for `n ≤ m` and `-𝒜(m, n)(Id - P_n)` for `m < n`. -/
def twoSidedGreenOp [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (m n : ℤ) : X →L[𝕜] X :=
  if n ≤ m then (twoSidedEvol A m n).comp (twoSidedAdmProj A hμ hν β hAdmPos n)
  else -(twoSidedEvolBack A (twoSidedAdmProj A hμ hν β hAdmPos) m n)

/-- Definitional formula for `twoSidedGreenOp`. -/
theorem twoSidedGreenOp_def [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (m n : ℤ) :
    twoSidedGreenOp A hμ hν β hAdmPos m n =
      if n ≤ m then (twoSidedEvol A m n).comp (twoSidedAdmProj A hμ hν β hAdmPos n)
      else -(twoSidedEvolBack A (twoSidedAdmProj A hμ hν β hAdmPos) m n) := rfl

/-- Green operator formula for `n ≤ m`. -/
@[simp, grind =]
theorem twoSidedGreenOp_apply_le [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {m n : ℤ} (hnm : n ≤ m) :
    twoSidedGreenOp A hμ hν β hAdmPos m n =
      (twoSidedEvol A m n).comp (twoSidedAdmProj A hμ hν β hAdmPos n) := by
  simp only [twoSidedGreenOp_def, hnm, ↓reduceIte]

/-- Green operator formula for `m < n`. -/
@[simp, grind =]
theorem twoSidedGreenOp_apply_lt [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {m n : ℤ} (hmn : m < n) :
    twoSidedGreenOp A hμ hν β hAdmPos m n =
      -(twoSidedEvolBack A (twoSidedAdmProj A hμ hν β hAdmPos) m n) := by
  simp only [twoSidedGreenOp_def, not_le.mpr hmn, ↓reduceIte]

private lemma twoSidedGreenOp_diff_eq [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) (v : X) (m : ℤ) :
    twoSidedGreenOp A hμ hν β hAdmPos (m + 1) n v -
      A m (twoSidedGreenOp A hμ hν β hAdmPos m n v) = (Pi.single n v : ℤ → X) (m + 1) := by
  set P := twoSidedAdmProj A hμ hν β hAdmPos
  have hIdem := twoSidedAdmProj_isIdempotentElem hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hComm := twoSidedAdmProj_commute hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hIsom := twoSided_isKerIsomorphism_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hEvolIsom : ∀ {a b : ℤ}, a ≤ b → IsKerIsomorphism (twoSidedEvol A b a) (P a) (P b) :=
    fun {a b} hab ↦ (twoSidedEvol_isKerIsomorphism_iff A P).mp hIsom b a hab
  by_cases hm0 : n ≤ m
  · rw [Pi.single_eq_of_ne (by omega : m + 1 ≠ n),
      twoSidedGreenOp_apply_le A hμ hν β hAdmPos (by omega : n ≤ m + 1),
      twoSidedGreenOp_apply_le A hμ hν β hAdmPos hm0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, twoSidedEvol_add_one_left A hm0,
      ContinuousLinearMap.comp_apply, sub_self]
  · have hstep := DFunLike.congr_fun (step_comp_twoSidedEvolBack (by omega : m + 1 ≤ n)
      (hIdem n) (hComm m) (hIsom m) (hEvolIsom (by omega : m + 1 ≤ n))) v
    by_cases hm1 : n ≤ m + 1
    · have hmeq : m + 1 = n := by omega
      rw [ContinuousLinearMap.comp_apply, hmeq, twoSidedEvolBack_self (hIdem n), sub_apply,
        ContinuousLinearMap.id_apply] at hstep
      rw [hmeq, Pi.single_eq_same, twoSidedGreenOp_apply_le A hμ hν β hAdmPos le_rfl,
        twoSidedGreenOp_apply_lt A hμ hν β hAdmPos (by omega : m < n),
        ContinuousLinearMap.comp_apply, twoSidedEvol_self, ContinuousLinearMap.id_apply,
        neg_apply, map_neg, sub_neg_eq_add, hstep]; abel
    · rw [ContinuousLinearMap.comp_apply] at hstep
      rw [Pi.single_eq_of_ne (by omega : m + 1 ≠ n),
        twoSidedGreenOp_apply_lt A hμ hν β hAdmPos (by omega : m + 1 < n),
        twoSidedGreenOp_apply_lt A hμ hν β hAdmPos (by omega : m < n),
        neg_apply, neg_apply, map_neg, hstep, sub_self]

private lemma twoSidedGreenOp_quad_le [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    ∃ C' > 0,
      (∀ m n : ℤ, n ≤ m → ‖twoSidedGreenOp A hμ hν β hAdmPos m n‖ ≤
        C' * (μ m / μ n) ^ (-β) * (ν n) ^ 2) ∧
      (∀ m n : ℤ, m < n → ‖twoSidedGreenOp A hμ hν β hAdmPos m n‖ ≤
        C' * (μ n / μ m) ^ (-β) * (ν n) ^ 2) := by
  set P := twoSidedAdmProj A hμ hν β hAdmPos
  have hIdem := twoSidedAdmProj_isIdempotentElem hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hIsom := twoSided_isKerIsomorphism_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hEvolIsom : ∀ {a b : ℤ}, a ≤ b → IsKerIsomorphism (twoSidedEvol A b a) (P a) (P b) :=
    fun {a b} hab ↦ (twoSidedEvol_isKerIsomorphism_iff A P).mp hIsom b a hab
  obtain ⟨D₀, _, hPbd⟩ := twoSided_norm_admProj_le hμ hν β hAdmPos
  obtain ⟨C₁, hC₁, hStab⟩ := twoSided_norm_evol_stable_le hμ hν hβ hAdmPos hAdmAbs
  obtain ⟨C₂, hC₂, hUnstab⟩ :=
    twoSided_norm_evolBack_unstable_le hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  set C' := max (C₁ * D₀) (C₂ * (1 + D₀))
  have hC' : 0 < C' := lt_of_lt_of_le (mul_pos hC₁ (by positivity)) (le_max_left _ _)
  refine ⟨C', hC', fun m n hnm ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC'.le (Real.rpow_nonneg (hμ.div_pos m n).le _)) (sq_nonneg _))
      fun v ↦ ?_,
    fun m n hmn ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC'.le (Real.rpow_nonneg (hμ.div_pos n m).le _)) (sq_nonneg _))
      fun v ↦ ?_⟩
  · rw [twoSidedGreenOp_apply_le A hμ hν β hAdmPos hnm, ContinuousLinearMap.comp_apply]
    have hr := (hStab m n hnm (P n v) (twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n v)).trans
      (mul_le_mul_of_nonneg_left (((P n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hPbd n)
        (norm_nonneg v))) (mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg (hμ.div_pos m n).le
        (-β))) (le_trans zero_le_one (hν n))))
    rw [show C₁ * (μ m / μ n) ^ (-β) * ν n * (D₀ * ν n * ‖v‖) =
        (C₁ * D₀) * (μ m / μ n) ^ (-β) * (ν n) ^ 2 * ‖v‖ by ring] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hμ.div_pos m n).le (-β)))
      (sq_nonneg _)) (norm_nonneg v))
  · rw [twoSidedGreenOp_apply_lt A hμ hν β hAdmPos hmn, neg_apply, norm_neg, ← DFunLike.congr_fun
      (twoSidedEvolBack_comp_id_sub_proj hmn.le (hIdem n) (hEvolIsom hmn.le)) v]
    have h2 : ‖(ContinuousLinearMap.id 𝕜 X - P n) v‖ ≤ (1 + D₀) * ν n * ‖v‖ := calc
      ‖(ContinuousLinearMap.id 𝕜 X - P n) v‖ ≤ ‖v‖ + ‖P n v‖ := norm_sub_le v (P n v)
      _ ≤ 1 * ν n * ‖v‖ + D₀ * ν n * ‖v‖ := add_le_add
          (by rw [one_mul]; exact le_mul_of_one_le_left (norm_nonneg v) (hν n))
          (((P n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hPbd n) (norm_nonneg v)))
      _ = (1 + D₀) * ν n * ‖v‖ := by ring
    have hr := (hUnstab m n hmn.le ((ContinuousLinearMap.id 𝕜 X - P n) v) (by
      simpa only [sub_apply, ContinuousLinearMap.id_apply] using
        sub_twoSidedAdmProj_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v)).trans
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hC₂.le
        (Real.rpow_nonneg (hμ.div_pos n m).le (-β))) (le_trans zero_le_one (hν n))))
    rw [show C₂ * (μ n / μ m) ^ (-β) * ν n * ((1 + D₀) * ν n * ‖v‖) =
        (C₂ * (1 + D₀)) * (μ n / μ m) ^ (-β) * (ν n) ^ 2 * ‖v‖ by ring] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hμ.div_pos n m).le (-β)))
      (sq_nonneg _)) (norm_nonneg v))

private lemma twoSidedGreenOp_eq_admSolOp [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {γ : ℝ} (hAdm : ∀ y : TwoSidedLOne hμ hν γ X,
      ∃! x : TwoSidedLInfty hμ γ X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {C' : ℝ} (hbd : ∀ (n : ℤ) (v : X) (k : ℤ),
      (μ k) ^ γ * ‖twoSidedGreenOp A hμ hν β hAdmPos k n v‖ ≤ C' * (μ n) ^ γ * (ν n) ^ 2 * ‖v‖)
    (n : ℤ) (v : X) (m : ℤ) :
    twoSidedAdmSolOp A hμ hν γ hAdm (WeightedLp.singleCLM 𝕜 n v) m =
      twoSidedGreenOp A hμ hν β hAdmPos m n v := by
  let y : TwoSidedLOne hμ hν γ X := WeightedLp.singleCLM 𝕜 n v
  let x : TwoSidedLInfty hμ γ X := WeightedLp.ofForallMulLe
    (fun k ↦ twoSidedGreenOp A hμ hν β hAdmPos k n v)
    (fun k ↦ by simpa only [twoSidedInftyWeight_def] using hbd n v k)
  have hx_sol : ∀ k : ℤ, x (k + 1) - A k (x k) = y (k + 1) := fun k ↦ by
    dsimp only [x, y]
    rw [WeightedLp.ofForallMulLe_apply, WeightedLp.ofForallMulLe_apply, WeightedLp.singleCLM_apply,
      WeightedLp.single_apply]
    exact twoSidedGreenOp_diff_eq hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v k
  simpa only [x, WeightedLp.ofForallMulLe_apply] using
    (DFunLike.congr_fun (twoSidedAdmSolOp_eq_of_sol A hμ hν γ hAdm hx_sol) m).symm

/-- Sharp `ν_n`-linear Green-operator norm bound (`‖𝒢(m, n)‖ ≤ C'' ν_n (μ_m/μ_n)^{-β}` for
`n ≤ m` and `≤ C'' ν_n (μ_n/μ_m)^{-β}` for `m < n`). -/
theorem twoSided_norm_green_le [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    ∃ C > 0,
      (∀ m n : ℤ, n ≤ m → ‖twoSidedGreenOp A hμ hν β hAdmPos m n‖ ≤
        C * ν n * (μ m / μ n) ^ (-β)) ∧
      (∀ m n : ℤ, m < n → ‖twoSidedGreenOp A hμ hν β hAdmPos m n‖ ≤
        C * ν n * (μ n / μ m) ^ (-β)) := by
  classical
  set G := twoSidedGreenOp A hμ hν β hAdmPos
  set Tpos := twoSidedAdmSolOp A hμ hν β hAdmPos
  set Tneg := twoSidedAdmSolOp A hμ hν (-β) hAdmNeg
  obtain ⟨C', _, hG_quad_le, hG_quad_lt⟩ :=
    twoSidedGreenOp_quad_le hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  have hle_pos : ∀ n v k, n ≤ k →
      (μ k) ^ β * ‖G k n v‖ ≤ C' * (μ n) ^ β * ((ν n) ^ 2 * ‖v‖) := fun n v k hnk ↦ by
    calc (μ k) ^ β * ‖G k n v‖
        ≤ (μ k) ^ β * (C' * (μ k / μ n) ^ (-β) * (ν n) ^ 2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (((G k n).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hG_quad_le k n hnk) (norm_nonneg v)))
            (Real.rpow_nonneg (hμ.pos k).le _)
      _ = C' * (μ n) ^ β * ((ν n) ^ 2 * ‖v‖) := by
          rw [show (μ k) ^ β * (C' * (μ k / μ n) ^ (-β) * (ν n) ^ 2 * ‖v‖) =
            C' * ((μ k) ^ β * (μ k / μ n) ^ (-β)) * ((ν n) ^ 2 * ‖v‖) by ring,
            rpow_mul_div_rpow_neg_self (hμ.pos k) (hμ.pos n)]
  have hle_neg : ∀ n v k, k < n →
      (μ k) ^ (-β) * ‖G k n v‖ ≤ C' * (μ n) ^ (-β) * ((ν n) ^ 2 * ‖v‖) := fun n v k hkn ↦ by
    calc (μ k) ^ (-β) * ‖G k n v‖
        ≤ (μ k) ^ (-β) * (C' * (μ n / μ k) ^ (-β) * (ν n) ^ 2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (((G k n).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hG_quad_lt k n hkn) (norm_nonneg v)))
            (Real.rpow_nonneg (hμ.pos k).le _)
      _ = C' * (μ n) ^ (-β) * ((ν n) ^ 2 * ‖v‖) := by
          rw [show (μ k) ^ (-β) * (C' * (μ n / μ k) ^ (-β) * (ν n) ^ 2 * ‖v‖) =
            C' * ((μ k) ^ (-β) * (μ n / μ k) ^ (-β)) * ((ν n) ^ 2 * ‖v‖) by ring,
            rpow_neg_mul_div_rpow_neg (hμ.pos k) (hμ.pos n)]
  have hG_Tpos :=
    twoSidedGreenOp_eq_admSolOp hμ hν hβ hAdmPos hAdmNeg hAdmAbs hAdmPos fun n v k ↦ by
      by_cases hnk : n ≤ k
      · simpa only [mul_assoc] using hle_pos n v k hnk
      · simpa only [mul_assoc] using rpow_shift_twice_le (hμ.pos k) (hμ.pos n) (norm_nonneg _)
          (Real.rpow_le_rpow (hμ.pos k).le (hμ.le_of_le (not_le.mp hnk).le) (by linarith))
          (hle_neg n v k (not_le.mp hnk))
  have hG_Tneg :=
    twoSidedGreenOp_eq_admSolOp hμ hν hβ hAdmPos hAdmNeg hAdmAbs hAdmNeg fun n v k ↦ by
      by_cases hkn : k < n
      · simpa only [mul_assoc] using hle_neg n v k hkn
      · simpa only [mul_assoc, neg_neg] using rpow_shift_twice_le (hμ.pos k) (hμ.pos n)
          (norm_nonneg _) (Real.rpow_le_rpow_of_nonpos (hμ.pos n) (hμ.le_of_le (not_lt.mp hkn))
            (by linarith)) (by simpa only [neg_neg] using hle_pos n v k (not_lt.mp hkn))
  refine ⟨max ‖Tpos‖ ‖Tneg‖ + 1, by positivity, fun m n hnm ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one (hν n)))
        (Real.rpow_nonneg (hμ.div_pos m n).le _)) fun v ↦ ?_,
    fun m n hmn ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one (hν n)))
        (Real.rpow_nonneg (hμ.div_pos n m).le _)) fun v ↦ ?_⟩
  · linarith only [weighted_single_op_bound hμ hν (T := Tpos) (hG_Tpos n v m) rfl
      (rpow_mul_div_rpow_neg_self (hμ.pos m) (hμ.pos n))
      (by linarith [le_max_left ‖Tpos‖ ‖Tneg‖] : ‖Tpos‖ ≤ max ‖Tpos‖ ‖Tneg‖ + 1)]
  · linarith only [weighted_single_op_bound hμ hν (T := Tneg) (hG_Tneg n v m) rfl
      (rpow_neg_mul_div_rpow_neg (hμ.pos m) (hμ.pos n))
      (by linarith [le_max_right ‖Tpos‖ ‖Tneg‖] : ‖Tneg‖ ≤ max ‖Tpos‖ ‖Tneg‖ + 1)]

/-- Converse characterization: if there exists `β > 0` such that all three pairs
`(ℓ_β^1, ℓ_β^∞)`, `(ℓ_{-β}^1, ℓ_{-β}^∞)`, and `(ℓ_{β, |·|}^1, ℓ_{β, |·|}^∞)` are properly
admissible, then `(A_n)_{n ∈ ℤ}` admits a `(μ, ν)`-dichotomy. -/
theorem twoSided_admissibility_to_dichotomy [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    AdmitsTwoSidedMuNuDichotomy A μ ν := by
  set P := twoSidedAdmProj A hμ hν β hAdmPos
  have hIdem := twoSidedAdmProj_isIdempotentElem hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  obtain ⟨D₀, _, hPbd⟩ := twoSided_norm_admProj_le hμ hν β hAdmPos
  obtain ⟨C, hC, hG_le, hG_lt⟩ := twoSided_norm_green_le hμ hν hβ hAdmPos hAdmNeg hAdmAbs
  refine ⟨P, max C (1 + D₀), β, hasTwoSidedMuNuDichotomyWith_iff.mpr
    ⟨lt_of_lt_of_le hC (le_max_left _ _), hβ, hIdem,
      twoSidedAdmProj_commute hμ hν hβ hAdmPos hAdmNeg hAdmAbs,
      twoSided_isKerIsomorphism_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs,
      fun m n hnm ↦ by
        rw [← twoSidedGreenOp_apply_le A hμ hν β hAdmPos hnm]
        exact (hG_le m n hnm).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (le_trans zero_le_one (hν n)))
          (Real.rpow_nonneg (hμ.div_pos m n).le _)),
      fun m n hmn ↦ ?_⟩⟩
  rcases eq_or_lt_of_le hmn with rfl | hm_lt
  · rw [twoSidedEvolBack_self (hIdem m), div_self (hμ.pos m).ne', Real.one_rpow, mul_one]
    exact (calc ‖ContinuousLinearMap.id 𝕜 X - P m‖ ≤ 1 + ‖P m‖ :=
          (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le le_rfl)
      _ ≤ 1 * ν m + D₀ * ν m := add_le_add (by simpa using hν m) (hPbd m)
      _ = (1 + D₀) * ν m := by ring).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans zero_le_one (hν m)))
  · rw [← norm_neg, ← twoSidedGreenOp_apply_lt A hμ hν β hAdmPos hm_lt]
    exact (hG_lt m n hm_lt).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (le_trans zero_le_one (hν n))) (Real.rpow_nonneg (hμ.div_pos n m).le _))

end DirectionBoundsAndGreen
end Papers.arxiv_2406_04126
