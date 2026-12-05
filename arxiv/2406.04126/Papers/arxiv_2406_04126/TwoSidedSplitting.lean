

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

/-!
# Two-Sided $(\mu, \nu)$-Dichotomies: Forward Admissibility and Splitting

First half of the characterization of two-sided $(\mu, \nu)$-dichotomies for nonautonomous
discrete linear systems $x_{n+1} = A_n x_n$ ($n \in \mathbb{Z}$) on Banach spaces via
admissibility of $(\ell^1_\beta, \ell^\infty_\beta)$, $(\ell^1_{-\beta}, \ell^\infty_{-\beta})$,
and $(\ell^1_{\beta, |\cdot|}, \ell^\infty_{\beta, |\cdot|})$.

## Main declarations

* **From dichotomy to admissibility**: `twoSidedDichotomySol`, `twoSidedDichotomySol_def`,
  `twoSidedDichotomySol_norm_mul_le`, `twoSidedDichotomySol_abs_norm_mul_le`,
  `twoSidedDichotomySol_diff_eq`, `twoSidedDichotomySol_abs_diff_eq`,
  `twoSided_from_dichotomy_to_admissibility`.
* **Admissibility overlap & closed-graph solution operators**: `twoSided_adm_unique_overlap`,
  `twoSidedAdmSolOp`, `twoSidedAdmSolOp_diff_eq`, `twoSidedAdmSolOp_eq_of_sol`.
* **Stable/unstable splitting & projections**: `twoSidedStableSubmodule`,
  `mem_twoSidedStableSubmodule_iff`, `map_twoSidedStableSubmodule`, `twoSidedUnstableSubmodule`,
  `mem_twoSidedUnstableSubmodule_iff`, `map_twoSidedUnstableSubmodule`,
  `twoSided_bijective_restrict_unstable`, `twoSidedAdmProj`, `twoSidedAdmProj_apply`,
  `twoSidedAdmProj_mem_stable`, `sub_twoSidedAdmProj_mem_unstable`,
  `twoSided_isCompl_stable_unstable`, `twoSidedAdmProj_eq_self_of_mem_stable`,
  `twoSidedAdmProj_eq_zero_of_mem_unstable`, `twoSidedAdmProj_isIdempotentElem`,
  `twoSidedAdmProj_range`, `twoSidedAdmProj_ker`, `twoSidedAdmProj_commute`,
  `twoSided_isKerIsomorphism_unstable`.

## Source correspondence

`mainFinal.tex`, Section 4.1 (`\label{sec: charct two sided}`):
* Lines 917–994 (`\label{theo: from dich to adm - two sided}`): `twoSidedDichotomySol`,
  `twoSided_from_dichotomy_to_admissibility`.
* Lines 1011–1016 (`\label{aux two sided}`): `twoSided_adm_unique_overlap`.
* Lines 1018–1025 (`\label{lem: T_beta is bounded}`): `twoSidedAdmSolOp`.
* Lines 1032–1077 (`\label{lem: spliting two sided}`): `twoSidedStableSubmodule`,
  `twoSidedUnstableSubmodule`, `twoSided_isCompl_stable_unstable`.
* Lines 1079–1091 (`\label{lem: isom two sided}`): `twoSided_bijective_restrict_unstable`,
  `twoSided_isKerIsomorphism_unstable`.
* Lines 1096–1098 (`\label{lem: projections are bounded two sided}`): `twoSidedAdmProj`
  (norm bound proved in `Papers.arxiv-2406.04126.TwoSidedAdmissibility`).

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2406_04126

section Helpers

private lemma rpow_mul_div_rpow_neg_left {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ c * (a / b) ^ (-d) = (a / b) ^ (-(d - c)) * b ^ c := by
  rw [show -(d - c) = -d + c by ring, Real.rpow_add (div_pos ha hb), mul_assoc,
    mul_comm ((a / b) ^ c) (b ^ c), ← Real.mul_rpow hb.le (div_pos ha hb).le,
    mul_div_cancel₀ a hb.ne']; ring

private lemma rpow_mul_div_rpow_neg_right {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ c * (b / a) ^ (-d) = (b / a) ^ (-(d + c)) * b ^ c := by
  have hsub : b ^ c * (b / a) ^ (-c) = a ^ c := by
    rw [Real.rpow_neg (div_pos hb ha).le, Real.div_rpow hb.le ha.le, inv_div,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb c).ne']
  rw [show -(d + c) = -d + -c by ring, Real.rpow_add (div_pos hb ha), mul_assoc,
    mul_comm ((b / a) ^ (-c)) (b ^ c), hsub, mul_comm]

private lemma le_mul_rpow_neg_of_mul_le {a c M C : ℝ} (ha : 0 < a) (hM : M * a ^ c ≤ C) :
    M ≤ max C 0 * a ^ (-c) := by
  rw [Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ha c)]
  exact hM.trans (le_max_left C 0)

private lemma dichotomy_branch_bound {wn wm r D νm ynorm vnorm : ℝ}
    (hwn : 0 < wn) (hD : 0 ≤ D) (hνm : 0 ≤ νm) (hy : 0 ≤ ynorm)
    (hstab : wn * r ≤ wm) (hv : vnorm ≤ D * νm * r * ynorm) :
    vnorm ≤ (D / wn) * (wm * νm * ynorm) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hwn, mul_comm _ wn]
  calc wn * vnorm ≤ wn * (D * νm * r * ynorm) := mul_le_mul_of_nonneg_left hv hwn.le
    _ = D * ((wn * r) * νm * ynorm) := by ring
    _ ≤ D * (wm * νm * ynorm) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstab hνm) hy) hD

end Helpers

/-! ### Section 1: From $(\mu, \nu)$-dichotomy to admissibility -/

section FromDichotomyToAdmissibility

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Explicit two-sided Green-type solution candidate for `x_{n+1} - A_n x_n = y_{n+1}` under
projections `P`: `∑' k : ℕ, 𝒜(n, n - k) P_{n-k} y_{n-k} - ∑' k : ℕ, 𝒜(n, n+1+k) (Id - P) y`. -/
def twoSidedDichotomySol (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) (n : ℤ) : X :=
  (∑' k : ℕ, twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))) -
    ∑' k : ℕ, twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ)))

/-- Definitional formula for `twoSidedDichotomySol`. -/
theorem twoSidedDichotomySol_def (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) (n : ℤ) :
    twoSidedDichotomySol A P y n =
      (∑' k : ℕ, twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))) -
        ∑' k : ℕ, twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ))) := rfl

private lemma twoSidedInftyWeight_mul_stable_le {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {lam β : ℝ} (hβ : β ≤ lam) {k n : ℤ} (hkn : k ≤ n) :
    twoSidedInftyWeight μ β n * (μ n / μ k) ^ (-lam) ≤ twoSidedInftyWeight μ β k := by
  rw [twoSidedInftyWeight_def, twoSidedInftyWeight_def,
    rpow_mul_div_rpow_neg_left (hμ.pos n) (hμ.pos k)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (hμ.pos k).le β)
    (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hkn) (by linarith))

private lemma twoSidedInftyWeight_mul_unstable_le {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {lam β : ℝ} (hβ : -lam ≤ β) {k n : ℤ} (hnk : n ≤ k) :
    twoSidedInftyWeight μ β n * (μ k / μ n) ^ (-lam) ≤ twoSidedInftyWeight μ β k := by
  rw [twoSidedInftyWeight_def, twoSidedInftyWeight_def,
    rpow_mul_div_rpow_neg_right (hμ.pos n) (hμ.pos k)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (hμ.pos k).le β)
    (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hnk) (by linarith))

private lemma twoSidedAbsInftyWeight_mul_stable_le {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {lam β : ℝ} (hβ : |β| ≤ lam) {k n : ℤ} (hkn : k ≤ n) :
    twoSidedAbsInftyWeight μ β n * (μ n / μ k) ^ (-lam) ≤ twoSidedAbsInftyWeight μ β k := by
  rw [twoSidedAbsInftyWeight_def, twoSidedAbsInftyWeight_def]
  by_cases hn : n < twoSidedThreshold μ <;> by_cases hk : k < twoSidedThreshold μ
  · simp only [hn, hk, ↓reduceIte, rpow_mul_div_rpow_neg_left (hμ.pos n) (hμ.pos k)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hμ.pos k).le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hkn) (by linarith))
  · exact absurd (lt_of_le_of_lt hkn hn) hk
  · simp only [hn, hk, ↓reduceIte]; have hn_pos := hμ.pos n; have hk_pos := hμ.pos k
    rw [show (μ n) ^ (-|β|) * (μ n / μ k) ^ (-lam) =
        (μ n) ^ (-2 * |β|) * ((μ n) ^ |β| * (μ n / μ k) ^ (-lam)) by
      rw [← mul_assoc, ← Real.rpow_add hn_pos]; ring_nf,
      rpow_mul_div_rpow_neg_left hn_pos hk_pos]
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_of_twoSidedThreshold_le hμ (not_lt.mp hn)) (by linarith [abs_nonneg β]))
      (mul_le_of_le_one_left (Real.rpow_nonneg hk_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hkn) (by linarith)))
      (by positivity) zero_le_one).trans (one_mul _).le
  · simp only [hn, hk, ↓reduceIte, rpow_mul_div_rpow_neg_left (hμ.pos n) (hμ.pos k)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hμ.pos k).le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hkn) (by linarith [abs_nonneg β]))

private lemma twoSidedAbsInftyWeight_mul_unstable_le {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {lam β : ℝ} (hβ : |β| ≤ lam) {k n : ℤ} (hnk : n ≤ k) :
    twoSidedAbsInftyWeight μ β n * (μ k / μ n) ^ (-lam) ≤ twoSidedAbsInftyWeight μ β k := by
  rw [twoSidedAbsInftyWeight_def, twoSidedAbsInftyWeight_def]
  by_cases hn : n < twoSidedThreshold μ <;> by_cases hk : k < twoSidedThreshold μ
  · simp only [hn, hk, ↓reduceIte, rpow_mul_div_rpow_neg_right (hμ.pos n) (hμ.pos k)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hμ.pos k).le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hnk) (by linarith [abs_nonneg β]))
  · simp only [hn, hk, ↓reduceIte]; have hn_pos := hμ.pos n; have hk_pos := hμ.pos k
    rw [show (μ n) ^ |β| * (μ k / μ n) ^ (-lam) =
        (μ n) ^ (2 * |β|) * ((μ n) ^ (-|β|) * (μ k / μ n) ^ (-lam)) by
      rw [← mul_assoc, ← Real.rpow_add hn_pos]; ring_nf,
      rpow_mul_div_rpow_neg_right hn_pos hk_pos]
    exact (mul_le_mul (Real.rpow_le_one hn_pos.le
      (lt_one_of_lt_twoSidedThreshold hμ hn).le (by positivity))
      (mul_le_of_le_one_left (Real.rpow_nonneg hk_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hnk) (by linarith)))
      (by positivity) zero_le_one).trans (one_mul _).le
  · exact absurd (lt_of_le_of_lt hnk hk) hn
  · simp only [hn, hk, ↓reduceIte, rpow_mul_div_rpow_neg_right (hμ.pos n) (hμ.pos k)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hμ.pos k).le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div_of_le hnk) (by linarith))

private lemma tsum_nat_neg_add_tsum_nat_succ (n : ℤ) {f : ℤ → ℝ} (hf : Summable f) :
    (∑' k : ℕ, f (n - (k : ℤ))) + (∑' k : ℕ, f (n + 1 + (k : ℤ))) = ∑' m : ℤ, f m := by
  let s : Set ℤ := {m : ℤ | m ≤ n}
  have hs := hf.tsum_subtype_add_tsum_subtype_compl s
  let e₁ : ℕ ≃ {m : ℤ // m ∈ s} :=
    { toFun := fun k ↦ ⟨n - k, by simp [s]⟩, invFun := fun m ↦ (n - m.1).toNat
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun m ↦ Subtype.ext (by have := m.2; dsimp [s] at this ⊢; omega) }
  let e₂ : ℕ ≃ {m : ℤ // m ∈ sᶜ} :=
    { toFun := fun k ↦ ⟨n + 1 + k, by simp [s]; omega⟩, invFun := fun m ↦ (m.1 - (n + 1)).toNat
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun m ↦ Subtype.ext (by
        have := m.2; simp only [mem_compl_iff, mem_ofPred_eq, not_le, s] at this; dsimp; omega) }
  rwa [← e₁.tsum_eq, ← e₂.tsum_eq] at hs

private lemma summable_dichotomy_branches [CompleteSpace X] {A P : ℤ → X →L[𝕜] X}
    {μ ν : ℤ → ℝ} {D lam : ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) {w : ℤ → ℝ} (hw : ∀ m : ℤ, 0 < w m)
    (hstab : ∀ {k n : ℤ}, k ≤ n → w n * (μ n / μ k) ^ (-lam) ≤ w k)
    (hunstab : ∀ {k n : ℤ}, n ≤ k → w n * (μ k / μ n) ^ (-lam) ≤ w k)
    {y : ℤ → X} (hy : Summable fun m : ℤ ↦ w m * ν m * ‖y m‖) (n : ℤ) :
    Summable (fun k : ℕ ↦
      twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))) ∧
    Summable (fun k : ℕ ↦
      twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ)))) ∧
    w n * ‖twoSidedDichotomySol A P y n‖ ≤ D * ∑' m : ℤ, w m * ν m * ‖y m‖ := by
  have hD := hDich.D_pos.le; have hwn := hw n
  have hsum₁ := hy.comp_injective fun (a b : ℕ) (hab : n - a = n - b) ↦ by omega
  have hsum₂ := hy.comp_injective fun (a b : ℕ) (hab : n + 1 + a = n + 1 + b) ↦ by omega
  have hbd₁ : ∀ k : ℕ, ‖twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))‖ ≤
      (D / w n) * (w (n - k) * ν (n - k) * ‖y (n - k)‖) := fun k ↦
    dichotomy_branch_bound hwn hD (le_trans zero_le_one (hν _)) (norm_nonneg _)
      (hstab (by omega : n - (k : ℤ) ≤ n))
      ((((twoSidedEvol A n (n - k)).comp (P (n - k))).le_opNorm (y (n - k))).trans
        (mul_le_mul_of_nonneg_right (hDich.stable_bound (by omega)) (norm_nonneg _)))
  have hbd₂ : ∀ k : ℕ, ‖twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ)))‖ ≤
      (D / w n) * (w (n + 1 + k) * ν (n + 1 + k) * ‖y (n + 1 + k)‖) := fun k ↦
    dichotomy_branch_bound hwn hD (le_trans zero_le_one (hν _)) (norm_nonneg _)
      (hunstab (by omega : n ≤ n + 1 + (k : ℤ)))
      (((twoSidedEvolBack A P n (n + 1 + k)).le_opNorm (y (n + 1 + k))).trans
        (mul_le_mul_of_nonneg_right (hDich.unstable_bound (by omega)) (norm_nonneg _)))
  have hns₁ : Summable fun k : ℕ ↦
      ‖twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd₁ (hsum₁.mul_left _)
  have hns₂ : Summable fun k : ℕ ↦
      ‖twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ)))‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd₂ (hsum₂.mul_left _)
  refine ⟨hns₁.of_norm, hns₂.of_norm, ?_⟩
  have hle_sum : ‖twoSidedDichotomySol A P y n‖ ≤ (D / w n) * ∑' m : ℤ, w m * ν m * ‖y m‖ :=
    (norm_sub_le _ _).trans <| (add_le_add (norm_tsum_le_tsum_norm hns₁)
      (norm_tsum_le_tsum_norm hns₂)).trans <| (add_le_add
        (hns₁.tsum_le_tsum hbd₁ (hsum₁.mul_left _))
        (hns₂.tsum_le_tsum hbd₂ (hsum₂.mul_left _))).trans_eq <| by
      rw [tsum_mul_left, tsum_mul_left, ← mul_add, tsum_nat_neg_add_tsum_nat_succ n hy]
  simpa only [← mul_assoc, mul_div_cancel₀ D hwn.ne'] using mul_le_mul_of_nonneg_left hle_sum hwn.le

private lemma twoSidedDichotomySol_diff_eq_core {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam : ℝ}
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) {y : ℤ → X}
    (hsum : ∀ n : ℤ,
      Summable (fun k : ℕ ↦
        twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))) ∧
      Summable (fun k : ℕ ↦
        twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ))))) (n : ℤ) :
    twoSidedDichotomySol A P y (n + 1) - A n (twoSidedDichotomySol A P y n) = y (n + 1) := by
  have hs₁ := (hsum n).1; have hs₂ := (hsum n).2; have hs₁' := (hsum (n + 1)).1
  have hsplit₁ : ∑' k : ℕ, twoSidedEvol A (n + 1) (n + 1 - (k : ℤ))
        (P (n + 1 - (k : ℤ)) (y (n + 1 - (k : ℤ)))) =
      P (n + 1) (y (n + 1)) +
        ∑' k : ℕ, A n (twoSidedEvol A n (n - (k : ℤ)) (P (n - (k : ℤ)) (y (n - (k : ℤ))))) := by
    rw [hs₁'.tsum_eq_zero_add]; congr 1
    · simp
    · exact tsum_congr fun k ↦ by
        rw [show (n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) = n - (k : ℤ) by omega,
          twoSidedEvol_add_one_left A (by omega : n - (k : ℤ) ≤ n),
          ContinuousLinearMap.comp_apply]
  have hterm₂ : ∀ k : ℕ,
      A n (twoSidedEvolBack A P n (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ)))) =
        twoSidedEvolBack A P (n + 1) (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ))) := fun k ↦
    DFunLike.congr_fun (step_comp_twoSidedEvolBack (by omega : n + 1 ≤ n + 1 + (k : ℤ))
      (hDich.proj_idem _) (hDich.commute n) (hDich.ker_isom n)
      (hDich.evol_ker_isom (by omega : n + 1 ≤ n + 1 + (k : ℤ)))) (y (n + 1 + k))
  have hs₂_shift : Summable fun k : ℕ ↦
      twoSidedEvolBack A P (n + 1) (n + 1 + (k : ℤ)) (y (n + 1 + (k : ℤ))) := by
    simpa only [← hterm₂] using hs₂.mapL (A n)
  have hsplit₂ : ∑' k : ℕ, A n (twoSidedEvolBack A P n (n + 1 + (k : ℤ))
        (y (n + 1 + (k : ℤ)))) =
      (y (n + 1) - P (n + 1) (y (n + 1))) + ∑' k : ℕ,
        twoSidedEvolBack A P (n + 1) (n + 1 + 1 + (k : ℤ)) (y (n + 1 + 1 + (k : ℤ))) := by
    simp_rw [hterm₂]; rw [hs₂_shift.tsum_eq_zero_add]; congr 1
    · simp only [Nat.cast_zero, add_zero, twoSidedEvolBack_self (hDich.proj_idem (n + 1)),
        sub_apply, ContinuousLinearMap.id_apply]
    · exact tsum_congr fun k ↦ by
        rw [show (n + 1 : ℤ) + ((k + 1 : ℕ) : ℤ) = n + 1 + 1 + (k : ℤ) by omega]
  rw [twoSidedDichotomySol_def, twoSidedDichotomySol_def, map_sub,
    (A n).map_tsum hs₁, (A n).map_tsum hs₂, hsplit₁, hsplit₂]; abel

/-- Pointwise weighted norm bound `(μ n) ^ β * ‖twoSidedDichotomySol A P y n‖ ≤ D * ‖y‖`
for `y : TwoSidedLOne hμ hν β X` when `-lam < β < lam`. -/
theorem twoSidedDichotomySol_norm_mul_le [CompleteSpace X] {A P : ℤ → X →L[𝕜] X}
    {μ ν : ℤ → ℝ} {D lam β : ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hβ₁ : -lam < β) (hβ₂ : β < lam) (y : TwoSidedLOne hμ hν β X) (n : ℤ) :
    twoSidedInftyWeight μ β n * ‖twoSidedDichotomySol A P (⇑y) n‖ ≤ D * ‖y‖ := by
  rw [show ‖y‖ = ∑' m : ℤ, twoSidedInftyWeight μ β m * ν m * ‖y m‖ by
    simpa only [twoSidedOneWeight_def, twoSidedInftyWeight_def] using
      WeightedLp.norm_eq_tsum_mul_norm_one y]
  exact (summable_dichotomy_branches hν hDich (twoSidedInftyWeight_pos hμ β)
    (fun hkn ↦ twoSidedInftyWeight_mul_stable_le hμ hβ₂.le hkn)
    (fun hnk ↦ twoSidedInftyWeight_mul_unstable_le hμ hβ₁.le hnk)
    (by simpa only [twoSidedOneWeight_def, twoSidedInftyWeight_def] using
      WeightedLp.summable_mul_norm_one y) n).2.2

/-- Difference equation `x (n + 1) - A n (x n) = y (n + 1)` for `twoSidedDichotomySol` on
`TwoSidedLOne hμ hν β X` when `-lam < β < lam`. -/
theorem twoSidedDichotomySol_diff_eq [CompleteSpace X] {A P : ℤ → X →L[𝕜] X}
    {μ ν : ℤ → ℝ} {D lam β : ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hβ₁ : -lam < β) (hβ₂ : β < lam) (y : TwoSidedLOne hμ hν β X) (n : ℤ) :
    twoSidedDichotomySol A P (⇑y) (n + 1) - A n (twoSidedDichotomySol A P (⇑y) n) =
      y (n + 1) :=
  twoSidedDichotomySol_diff_eq_core hDich (fun m ↦
    let hc := summable_dichotomy_branches hν hDich (twoSidedInftyWeight_pos hμ β)
      (fun hkn ↦ twoSidedInftyWeight_mul_stable_le hμ hβ₂.le hkn)
      (fun hnk ↦ twoSidedInftyWeight_mul_unstable_le hμ hβ₁.le hnk)
      (by simpa only [twoSidedOneWeight_def, twoSidedInftyWeight_def] using
        WeightedLp.summable_mul_norm_one y) m
    ⟨hc.1, hc.2.1⟩) n

/-- Pointwise weighted norm bound
`twoSidedAbsInftyWeight μ β n * ‖twoSidedDichotomySol A P y n‖ ≤ D * ‖y‖`
for `y : TwoSidedAbsLOne hμ hν β X` when `|β| < lam`. -/
theorem twoSidedDichotomySol_abs_norm_mul_le [CompleteSpace X] {A P : ℤ → X →L[𝕜] X}
    {μ ν : ℤ → ℝ} {D lam β : ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hβ : |β| < lam) (y : TwoSidedAbsLOne hμ hν β X) (n : ℤ) :
    twoSidedAbsInftyWeight μ β n * ‖twoSidedDichotomySol A P (⇑y) n‖ ≤ D * ‖y‖ := by
  rw [show ‖y‖ = ∑' m : ℤ, twoSidedAbsInftyWeight μ β m * ν m * ‖y m‖ by
    simpa only [twoSidedAbsOneWeight_def] using WeightedLp.norm_eq_tsum_mul_norm_one y]
  exact (summable_dichotomy_branches hν hDich (twoSidedAbsInftyWeight_pos hμ β)
    (fun hkn ↦ twoSidedAbsInftyWeight_mul_stable_le hμ hβ.le hkn)
    (fun hnk ↦ twoSidedAbsInftyWeight_mul_unstable_le hμ hβ.le hnk)
    (by simpa only [twoSidedAbsOneWeight_def] using WeightedLp.summable_mul_norm_one y) n).2.2

/-- Difference equation `x (n + 1) - A n (x n) = y (n + 1)` for `twoSidedDichotomySol` on
`TwoSidedAbsLOne hμ hν β X` when `|β| < lam`. -/
theorem twoSidedDichotomySol_abs_diff_eq [CompleteSpace X] {A P : ℤ → X →L[𝕜] X}
    {μ ν : ℤ → ℝ} {D lam β : ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hβ : |β| < lam) (y : TwoSidedAbsLOne hμ hν β X) (n : ℤ) :
    twoSidedDichotomySol A P (⇑y) (n + 1) - A n (twoSidedDichotomySol A P (⇑y) n) =
      y (n + 1) :=
  twoSidedDichotomySol_diff_eq_core hDich (fun m ↦
    let hc := summable_dichotomy_branches hν hDich (twoSidedAbsInftyWeight_pos hμ β)
      (fun hkn ↦ twoSidedAbsInftyWeight_mul_stable_le hμ hβ.le hkn)
      (fun hnk ↦ twoSidedAbsInftyWeight_mul_unstable_le hμ hβ.le hnk)
      (by simpa only [twoSidedAbsOneWeight_def] using WeightedLp.summable_mul_norm_one y) m
    ⟨hc.1, hc.2.1⟩) n

private lemma eq_zero_of_dichotomy_sol_stable {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    {D lam eps β' C : ℝ} {N : ℤ}
    (hμ : IsTwoSidedGrowthRate μ) (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hβ' : β' < lam - eps) {z : ℤ → X} (hz : ∀ n : ℤ, z (n + 1) = A n (z n))
    (hbd : ∀ n : ℤ, n ≤ N → (μ n) ^ β' * ‖z n‖ ≤ C) (m : ℤ) : P m (z m) = 0 := by
  let zs : ℤ → X := fun j ↦ P j (z j)
  have hzs : ∀ j : ℤ, zs (j + 1) = A j (zs j) := fun j ↦ by
    dsimp [zs]; rw [hz j, ← ContinuousLinearMap.comp_apply, ← hDich.commute j,
      ContinuousLinearMap.comp_apply]
  obtain ⟨M, hM⟩ := hNegGrowth; set M' := max M 0; set C' := max C 0
  have hbound : ∀ k : ℕ, (-min m N).toNat ≤ k →
      ‖zs m‖ ≤ D * (μ m) ^ (-lam) * M' * C' * (μ (-(k : ℤ))) ^ (lam - eps - β') := fun k hk ↦ by
    set n : ℤ := -(k : ℤ)
    have hnm : n ≤ m := by omega
    have hnN : n ≤ N := by omega
    have hn_pos := hμ.pos n; have hm_pos := hμ.pos m
    have hevol : zs m = ((twoSidedEvol A m n).comp (P n)) (z n) :=
      (twoSidedEvol_eq_of_sol A hnm fun j _ _ ↦ hzs j).symm
    have hnorm : ‖zs m‖ ≤ D * ν n * ((μ m) ^ (-lam) * (μ n) ^ lam) * ‖z n‖ := by
      rw [hevol, show (μ m) ^ (-lam) * (μ n) ^ lam = (μ m / μ n) ^ (-lam) by
        rw [Real.div_rpow hm_pos.le hn_pos.le, Real.rpow_neg hn_pos.le, div_inv_eq_mul]]
      exact (((twoSidedEvol A m n).comp (P n)).le_opNorm (z n)).trans
        (mul_le_mul_of_nonneg_right (hDich.stable_bound hnm) (norm_nonneg _))
    have hνn : ν n ≤ M' * (μ n) ^ (-eps) :=
      le_mul_rpow_neg_of_mul_le hn_pos (by rw [mul_comm]; exact hM ⟨k, rfl⟩)
    have hzn : ‖z n‖ ≤ C' * (μ n) ^ (-β') :=
      le_mul_rpow_neg_of_mul_le hn_pos (by rw [mul_comm]; exact hbd n hnN)
    have hexp : (μ n) ^ lam * (μ n) ^ (-eps) * (μ n) ^ (-β') = (μ n) ^ (lam - eps - β') := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
    calc ‖zs m‖ ≤ D * (μ m) ^ (-lam) * ((μ n) ^ lam * ν n * ‖z n‖) := by linarith only [hnorm]
      _ ≤ D * (μ m) ^ (-lam) * ((μ n) ^ lam * (M' * (μ n) ^ (-eps)) * (C' * (μ n) ^ (-β'))) := by
          gcongr; exact mul_nonneg hDich.D_pos.le (by positivity)
      _ = D * (μ m) ^ (-lam) * M' * C' * (μ (-(k : ℤ))) ^ (lam - eps - β') := by
          rw [← hexp]; ring
  have htend_rhs : Tendsto (fun k : ℕ ↦
      D * (μ m) ^ (-lam) * M' * C' * (μ (-(k : ℤ))) ^ (lam - eps - β')) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((hμ.tendsto_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).rpow_const_nhds_zero
        (sub_pos.mpr hβ')).const_mul (D * (μ m) ^ (-lam) * M' * C')
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto htend_rhs
    (eventually_atTop.mpr ⟨(-min m N).toNat, hbound⟩)) (norm_nonneg _))

private lemma eq_zero_of_dichotomy_sol_unstable {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    {D lam eps β' C : ℝ} {N : ℤ}
    (hμ : IsTwoSidedGrowthRate μ) (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hβ' : -(lam - eps) < β') {z : ℤ → X} (hz : ∀ n : ℤ, z (n + 1) = A n (z n))
    (hbd : ∀ n : ℤ, N ≤ n → (μ n) ^ β' * ‖z n‖ ≤ C) (m : ℤ) :
    (ContinuousLinearMap.id 𝕜 X - P m) (z m) = 0 := by
  let zu : ℤ → X := fun j ↦ (ContinuousLinearMap.id 𝕜 X - P j) (z j)
  have hzu : ∀ j : ℤ, zu (j + 1) = A j (zu j) := fun j ↦ by
    dsimp [zu]; simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hz j]
    have hcomm := DFunLike.congr_fun (hDich.commute j) (z j)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hcomm; rw [hcomm]
  obtain ⟨M, hM⟩ := hPosGrowth; set M' := max M 0; set C' := max C 0
  have hbound : ∀ k : ℕ, (max m N).toNat ≤ k →
      ‖zu m‖ ≤ D * (μ m) ^ lam * M' * C' * (μ (k : ℤ)) ^ (-(lam + β' - eps)) := fun k hk ↦ by
    set n : ℤ := (k : ℤ)
    have hmn : m ≤ n := by omega
    have hNn : N ≤ n := by omega
    have hn_pos := hμ.pos n; have hm_pos := hμ.pos m
    have hker : zu m ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) := by
      rw [LinearMap.mem_ker]; change P m ((ContinuousLinearMap.id 𝕜 X - P m) (z m)) = 0
      have hidem := DFunLike.congr_fun (hDich.proj_idem m).eq (z m)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hidem
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hidem, sub_self]
    have hevol : zu n = twoSidedEvol A n m (zu m) :=
      (twoSidedEvol_eq_of_sol A hmn fun j _ _ ↦ hzu j).symm
    have hback : zu m = twoSidedEvolBack A P m n (z n) := by
      rw [← twoSidedEvolBack_apply_twoSidedEvol hmn (hDich.proj_idem n)
        (hDich.evol_ker_isom hmn) hker, ← hevol]
      exact DFunLike.congr_fun (twoSidedEvolBack_comp_id_sub_proj hmn (hDich.proj_idem n)
        (hDich.evol_ker_isom hmn)) (z n)
    have hnorm : ‖zu m‖ ≤ D * ν n * ((μ m) ^ lam * (μ n) ^ (-lam)) * ‖z n‖ := by
      rw [hback, show (μ m) ^ lam * (μ n) ^ (-lam) = (μ n / μ m) ^ (-lam) by
        rw [Real.div_rpow hn_pos.le hm_pos.le, Real.rpow_neg hm_pos.le, div_inv_eq_mul, mul_comm]]
      exact ((twoSidedEvolBack A P m n).le_opNorm (z n)).trans
        (mul_le_mul_of_nonneg_right (hDich.unstable_bound hmn) (norm_nonneg _))
    have hM_k : ν n * (μ n) ^ (-eps) ≤ M := by rw [mul_comm]; exact hM ⟨k, rfl⟩
    have hνn : ν n ≤ M' * (μ n) ^ eps := by
      simpa only [neg_neg] using le_mul_rpow_neg_of_mul_le hn_pos hM_k
    have hzn : ‖z n‖ ≤ C' * (μ n) ^ (-β') :=
      le_mul_rpow_neg_of_mul_le hn_pos (by rw [mul_comm]; exact hbd n hNn)
    have hexp : (μ n) ^ (-lam) * (μ n) ^ eps * (μ n) ^ (-β') =
        (μ n) ^ (-(lam + β' - eps)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
    calc ‖zu m‖ ≤ D * (μ m) ^ lam * ((μ n) ^ (-lam) * ν n * ‖z n‖) := by linarith only [hnorm]
      _ ≤ D * (μ m) ^ lam * ((μ n) ^ (-lam) * (M' * (μ n) ^ eps) * (C' * (μ n) ^ (-β'))) := by
          gcongr; exact mul_nonneg hDich.D_pos.le (by positivity)
      _ = D * (μ m) ^ lam * M' * C' * (μ (k : ℤ)) ^ (-(lam + β' - eps)) := by
          rw [← hexp]; ring
  have htend_rhs : Tendsto (fun k : ℕ ↦
      D * (μ m) ^ lam * M' * C' * (μ (k : ℤ)) ^ (-(lam + β' - eps))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < lam + β' - eps)).comp
        (hμ.tendsto_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (D * (μ m) ^ lam * M' * C')
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto htend_rhs
    (eventually_atTop.mpr ⟨(max m N).toNat, hbound⟩)) (norm_nonneg _))

private lemma dichotomy_sol_unique_of_bounds {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    {D lam eps β₁ β₂ C : ℝ} {N₁ N₂ : ℤ}
    (hμ : IsTwoSidedGrowthRate μ) (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hβ₁ : -(lam - eps) < β₁) (hβ₂ : β₂ < lam - eps) {x x₀ y : ℤ → X}
    (hx : ∀ j : ℤ, x (j + 1) - A j (x j) = y (j + 1))
    (hx₀ : ∀ j : ℤ, x₀ (j + 1) - A j (x₀ j) = y (j + 1))
    (hbd₁ : ∀ n : ℤ, n ≤ N₂ → (μ n) ^ β₂ * ‖x n - x₀ n‖ ≤ C)
    (hbd₂ : ∀ n : ℤ, N₁ ≤ n → (μ n) ^ β₁ * ‖x n - x₀ n‖ ≤ C) :
    ∀ m : ℤ, x m = x₀ m := fun m ↦ by
  set z : ℤ → X := fun j ↦ x j - x₀ j
  have hz : ∀ j : ℤ, z (j + 1) = A j (z j) := fun j ↦ by
    dsimp [z]; rw [map_sub, sub_eq_iff_eq_add.mp (hx j), sub_eq_iff_eq_add.mp (hx₀ j)]; abel
  have hs := eq_zero_of_dichotomy_sol_stable hμ hDich hNegGrowth hβ₂ hz hbd₁ m
  have hu := eq_zero_of_dichotomy_sol_unstable hμ hDich hPosGrowth hβ₁ hz hbd₂ m
  exact sub_eq_zero.mp (calc z m = P m (z m) + (ContinuousLinearMap.id 𝕜 X - P m) (z m) :=
      (by simp only [sub_apply, ContinuousLinearMap.id_apply]; abel)
    _ = 0 := by rw [hs, hu, add_zero])

/-- If a two-sided system admits a `(μ, ν)`-dichotomy with rate `λ > 0` and nonuniformity
bounds `sup_{n ∈ ℕ} μ_{-n}^ε ν_{-n} < ∞` and `sup_{n ∈ ℕ} μ_n^{-ε} ν_n < ∞` for some
`ε ∈ [0, λ)`, then for every `β ∈ (-(λ - ε), λ - ε)` both pairs `(ℓ_β^1, ℓ_β^∞)` and
`(ℓ_{β, |·|}^1, ℓ_{β, |·|}^∞)` are properly admissible. -/
theorem twoSided_from_dichotomy_to_admissibility [CompleteSpace X]
    {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam eps β : ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (hDich : HasTwoSidedMuNuDichotomyWith A P μ ν D lam)
    (heps₀ : 0 ≤ eps) (heps₁ : eps < lam)
    (hNegGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (-(n : ℤ))) ^ eps * ν (-(n : ℤ))))
    (hPosGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ (n : ℤ)) ^ (-eps) * ν (n : ℤ)))
    (hβ₁ : -(lam - eps) < β) (hβ₂ : β < lam - eps) :
    (∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) ∧
    (∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) := by
  have hβ_low : -lam < β := by
    rcases le_total 0 β with h0 | h0
    · exact lt_of_lt_of_le (neg_lt_zero.mpr (lt_of_le_of_lt heps₀ heps₁)) h0
    · exact lt_of_le_of_lt (by linarith [heps₀]) hβ₁
  have hβ_high : β < lam := lt_of_lt_of_le hβ₂ (sub_le_self lam heps₀)
  have hβ_abs : |β| < lam - eps := abs_lt.mpr ⟨hβ₁, hβ₂⟩
  have hβ_abs_lam : |β| < lam := lt_of_lt_of_le hβ_abs (sub_le_self lam heps₀)
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · let x₀ : TwoSidedLInfty hμ β X := WeightedLp.ofForallMulLe (twoSidedDichotomySol A P (⇑y))
      (C := D * ‖y‖) (twoSidedDichotomySol_norm_mul_le hμ hν hDich hβ_low hβ_high y)
    have hx₀ : ∀ n : ℤ, x₀ (n + 1) - A n (x₀ n) = y (n + 1) := fun n ↦ by
      simpa only [x₀, WeightedLp.ofForallMulLe_apply] using
        twoSidedDichotomySol_diff_eq hμ hν hDich hβ_low hβ_high y n
    have hpt : ∀ (x : TwoSidedLInfty hμ β X) n, (μ n) ^ β * ‖x n - x₀ n‖ ≤ ‖x - x₀‖ :=
      fun x n ↦ by simpa only [twoSidedInftyWeight_def, WeightedLp.sub_apply] using
        WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (x - x₀) n
    refine ⟨x₀, hx₀, fun x hx ↦ WeightedLp.ext <| dichotomy_sol_unique_of_bounds
      hμ hDich hNegGrowth hPosGrowth hβ₁ hβ₂ hx hx₀ (C := ‖x - x₀‖) (N₁ := 0) (N₂ := 0)
      (fun n _ ↦ hpt x n) (fun n _ ↦ hpt x n)⟩
  · let x₀ : TwoSidedAbsLInfty hμ β X := WeightedLp.ofForallMulLe (twoSidedDichotomySol A P (⇑y))
      (C := D * ‖y‖) (twoSidedDichotomySol_abs_norm_mul_le hμ hν hDich hβ_abs_lam y)
    have hx₀ : ∀ n : ℤ, x₀ (n + 1) - A n (x₀ n) = y (n + 1) := fun n ↦ by
      simpa only [x₀, WeightedLp.ofForallMulLe_apply] using
        twoSidedDichotomySol_abs_diff_eq hμ hν hDich hβ_abs_lam y n
    refine ⟨x₀, hx₀, fun x hx ↦ WeightedLp.ext <| dichotomy_sol_unique_of_bounds
      hμ hDich hNegGrowth hPosGrowth (neg_lt_neg hβ_abs) hβ_abs hx hx₀ (C := ‖x - x₀‖)
      (N₁ := twoSidedThreshold μ) (N₂ := twoSidedThreshold μ - 1)
      (fun n hn ↦ by simpa only [twoSidedAbsInftyWeight_def, show n < twoSidedThreshold μ by omega,
        ↓reduceIte, WeightedLp.sub_apply] using
        WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (x - x₀) n)
      (fun n hn ↦ by simpa only [twoSidedAbsInftyWeight_def, not_lt.mpr hn, ↓reduceIte,
        WeightedLp.sub_apply] using
        WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (x - x₀) n)⟩

end FromDichotomyToAdmissibility

/-! ### Section 2: Admissibility solution operator and stable/unstable splitting -/

section AdmissibilitySplitting

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Overlap uniqueness: if `(ℓ_{β, |·|}^1, ℓ_{β, |·|}^∞)` has unique solutions, then any
`x₁ ∈ ℓ_β^∞` and `x₂ ∈ ℓ_{-β}^∞` solving `x_{n+1} - A_n x_n = y_{n+1}` for the same
`y ∈ ℓ_β^1 ∩ ℓ_{-β}^1` coincide pointwise. -/
theorem twoSided_adm_unique_overlap {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {y₁ : TwoSidedLOne hμ hν β X} {y₂ : TwoSidedLOne hμ hν (-β) X}
    (hy : ∀ n : ℤ, y₁ n = y₂ n)
    {x₁ : TwoSidedLInfty hμ β X} {x₂ : TwoSidedLInfty hμ (-β) X}
    (hx₁ : ∀ n : ℤ, x₁ (n + 1) - A n (x₁ n) = y₁ (n + 1))
    (hx₂ : ∀ n : ℤ, x₂ (n + 1) - A n (x₂ n) = y₂ (n + 1)) :
    ∀ n : ℤ, x₁ n = x₂ n := by
  let yAbs : TwoSidedAbsLOne hμ hν β X := twoSidedLOneToAbs 𝕜 hμ hν β y₁
  let x₁Abs : TwoSidedAbsLInfty hμ β X := twoSidedLInftyToAbs 𝕜 hμ β x₁
  let x₂Abs : TwoSidedAbsLInfty hμ β X := twoSidedLInftyNegToAbs 𝕜 hμ β x₂
  have h1 : ∀ n : ℤ, x₁Abs (n + 1) - A n (x₁Abs n) = yAbs (n + 1) := fun n ↦ by
    simpa [x₁Abs, yAbs] using hx₁ n
  have h2 : ∀ n : ℤ, x₂Abs (n + 1) - A n (x₂Abs n) = yAbs (n + 1) := fun n ↦ by
    simpa [x₂Abs, yAbs, hy (n + 1)] using hx₂ n
  intro n; exact DFunLike.congr_fun ((hAdmAbs yAbs).unique h1 h2) n

/-- Bounded linear solution operator `T_γ : ℓ_γ^1(ℤ, X) →L[𝕜] ℓ_γ^∞(ℤ, X)` associated with
proper admissibility of `(ℓ_γ^1, ℓ_γ^∞)`, constructed via the closed-graph theorem. -/
def twoSidedAdmSolOp [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ)
    (hAdm : ∀ y : TwoSidedLOne hμ hν γ X,
      ∃! x : TwoSidedLInfty hμ γ X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    TwoSidedLOne hμ hν γ X →L[𝕜] TwoSidedLInfty hμ γ X :=
  let sol : TwoSidedLOne hμ hν γ X → TwoSidedLInfty hμ γ X := fun y ↦ Classical.choose (hAdm y)
  have hsol : ∀ y n, sol y (n + 1) - A n (sol y n) = y (n + 1) :=
    fun y ↦ (Classical.choose_spec (hAdm y)).1
  have huniq : ∀ y (x : TwoSidedLInfty hμ γ X),
      (∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) → x = sol y :=
    fun y x hx ↦ (Classical.choose_spec (hAdm y)).2 x hx
  let lin : TwoSidedLOne hμ hν γ X →ₗ[𝕜] TwoSidedLInfty hμ γ X :=
    { toFun := sol
      map_add' := fun y₁ y₂ ↦ (huniq (y₁ + y₂) (sol y₁ + sol y₂) fun n ↦ by
        simp only [WeightedLp.add_apply, map_add]
        rw [add_sub_add_comm, hsol y₁ n, hsol y₂ n]).symm
      map_smul' := fun c y ↦ (huniq (c • y) (c • sol y) fun n ↦ by
        simp only [WeightedLp.smul_apply, map_smul]; rw [← smul_sub, hsol y n]).symm }
  ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u y x hu hgu ↦ huniq y x fun n ↦ by
    have hev1 : Tendsto (fun k ↦ (lin (u k)) (n + 1) - A n ((lin (u k)) n))
        atTop (𝓝 (x (n + 1) - A n (x n))) :=
      ((WeightedLp.evalCLM 𝕜 (n + 1)).continuous.tendsto x |>.comp hgu).sub
        (((A n).comp (WeightedLp.evalCLM 𝕜 n)).continuous.tendsto x |>.comp hgu)
    have hev2 : Tendsto (fun k ↦ (u k) (n + 1)) atTop (𝓝 (y (n + 1))) :=
      (WeightedLp.evalCLM 𝕜 (n + 1)).continuous.tendsto y |>.comp hu
    rw [show (fun k ↦ (lin (u k)) (n + 1) - A n ((lin (u k)) n)) = fun k ↦ (u k) (n + 1) from
      funext fun k ↦ hsol (u k) n] at hev1
    exact tendsto_nhds_unique hev1 hev2

/-- The output `twoSidedAdmSolOp ... y` solves `x_{n+1} - A_n x_n = y_{n+1}` for all `n : ℤ`. -/
@[simp, grind =]
theorem twoSidedAdmSolOp_diff_eq [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ)
    (hAdm : ∀ y : TwoSidedLOne hμ hν γ X,
      ∃! x : TwoSidedLInfty hμ γ X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (y : TwoSidedLOne hμ hν γ X) (n : ℤ) :
    twoSidedAdmSolOp A hμ hν γ hAdm y (n + 1) -
      A n (twoSidedAdmSolOp A hμ hν γ hAdm y n) = y (n + 1) :=
  (Classical.choose_spec (hAdm y)).1 n

/-- Any `x : TwoSidedLInfty hμ γ X` solving `x_{n+1} - A_n x_n = y_{n+1}` equals
`twoSidedAdmSolOp ... y`. -/
theorem twoSidedAdmSolOp_eq_of_sol [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (γ : ℝ)
    (hAdm : ∀ y : TwoSidedLOne hμ hν γ X,
      ∃! x : TwoSidedLInfty hμ γ X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {y : TwoSidedLOne hμ hν γ X} {x : TwoSidedLInfty hμ γ X}
    (hx : ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1)) :
    x = twoSidedAdmSolOp A hμ hν γ hAdm y :=
  (Classical.choose_spec (hAdm y)).2 x hx

/-- Stable subspace `S(n) = {v ∈ X | sup_{m ≥ n} ‖𝒜(m, n) v‖ < +∞}` for two-sided dynamics. -/
def twoSidedStableSubmodule (A : ℤ → X →L[𝕜] X) (n : ℤ) : Submodule 𝕜 X where
  carrier := {v : X | BddAbove (Set.range fun m : {m : ℤ // n ≤ m} ↦ ‖twoSidedEvol A m.1 n v‖)}
  zero_mem' := ⟨0, by rintro _ ⟨m, rfl⟩; simp⟩
  add_mem' {u v} hu hv := by
    obtain ⟨Cu, hCu⟩ := hu; obtain ⟨Cv, hCv⟩ := hv; refine ⟨Cu + Cv, ?_⟩
    rintro _ ⟨m, rfl⟩; dsimp only; rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hCu ⟨m, rfl⟩) (hCv ⟨m, rfl⟩))
  smul_mem' c {v} hv := by
    obtain ⟨Cv, hCv⟩ := hv; refine ⟨‖c‖ * Cv, ?_⟩
    rintro _ ⟨m, rfl⟩; dsimp only; rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hCv ⟨m, rfl⟩) (norm_nonneg c)

/-- Membership characterization for `twoSidedStableSubmodule`. -/
@[simp, grind =]
theorem mem_twoSidedStableSubmodule_iff {A : ℤ → X →L[𝕜] X} {n : ℤ} {v : X} :
    v ∈ twoSidedStableSubmodule A n ↔
      BddAbove (Set.range fun m : {m : ℤ // n ≤ m} ↦ ‖twoSidedEvol A m.1 n v‖) := Iff.rfl

/-- Forward invariance `A_n S(n) ⊆ S(n + 1)` of the stable subspace. -/
theorem map_twoSidedStableSubmodule (A : ℤ → X →L[𝕜] X) (n : ℤ) {v : X}
    (hv : v ∈ twoSidedStableSubmodule A n) : A n v ∈ twoSidedStableSubmodule A (n + 1) := by
  obtain ⟨C, hC⟩ := mem_twoSidedStableSubmodule_iff.mp hv
  refine mem_twoSidedStableSubmodule_iff.mpr ⟨C, ?_⟩; rintro _ ⟨m, rfl⟩; dsimp only
  rw [← ContinuousLinearMap.comp_apply, twoSidedEvol_add_one_right A m.2]
  exact hC ⟨⟨m.1, by omega⟩, rfl⟩

/-- Unstable subspace `U(n)`: vectors `v ∈ X` admitting a bounded backward trajectory
`(z_m)_{m ≤ n}` with `z_n = v` and `z_m = A_{m-1} z_{m-1}` for all `m ≤ n`. -/
def twoSidedUnstableSubmodule (A : ℤ → X →L[𝕜] X) (n : ℤ) : Submodule 𝕜 X where
  carrier := {v : X | ∃ z : ℤ → X, z n = v ∧ (∀ m : ℤ, m ≤ n → z m = A (m - 1) (z (m - 1))) ∧
    BddAbove (Set.range fun m : {m : ℤ // m ≤ n} ↦ ‖z m.1‖)}
  zero_mem' := ⟨0, rfl, fun _ _ ↦ by simp, ⟨0, by rintro _ ⟨m, rfl⟩; simp⟩⟩
  add_mem' {u v} hu hv := by
    obtain ⟨zu, hzu_n, hzu_eq, Cu, hCu⟩ := hu; obtain ⟨zv, hzv_n, hzv_eq, Cv, hCv⟩ := hv
    refine ⟨zu + zv, by simp [hzu_n, hzv_n],
      fun m hm ↦ by simp only [Pi.add_apply, map_add, hzu_eq m hm, hzv_eq m hm], ⟨Cu + Cv, ?_⟩⟩
    rintro _ ⟨m, rfl⟩; exact (norm_add_le _ _).trans (add_le_add (hCu ⟨m, rfl⟩) (hCv ⟨m, rfl⟩))
  smul_mem' c {v} hv := by
    obtain ⟨zv, hzv_n, hzv_eq, Cv, hCv⟩ := hv
    refine ⟨c • zv, by simp [hzv_n],
      fun m hm ↦ by simp only [Pi.smul_apply, map_smul, hzv_eq m hm], ⟨‖c‖ * Cv, ?_⟩⟩
    rintro _ ⟨m, rfl⟩; dsimp only; rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hCv ⟨m, rfl⟩) (norm_nonneg c)

/-- Membership characterization for `twoSidedUnstableSubmodule`. -/
@[simp, grind =]
theorem mem_twoSidedUnstableSubmodule_iff {A : ℤ → X →L[𝕜] X} {n : ℤ} {v : X} :
    v ∈ twoSidedUnstableSubmodule A n ↔
      ∃ z : ℤ → X, z n = v ∧ (∀ m : ℤ, m ≤ n → z m = A (m - 1) (z (m - 1))) ∧
        BddAbove (Set.range fun m : {m : ℤ // m ≤ n} ↦ ‖z m.1‖) := Iff.rfl

/-- Forward invariance `A_n U(n) ⊆ U(n + 1)` of the unstable subspace. -/
theorem map_twoSidedUnstableSubmodule (A : ℤ → X →L[𝕜] X) (n : ℤ) {v : X}
    (hv : v ∈ twoSidedUnstableSubmodule A n) : A n v ∈ twoSidedUnstableSubmodule A (n + 1) := by
  obtain ⟨z, hzn, hz_eq, C, hC⟩ := mem_twoSidedUnstableSubmodule_iff.mp hv
  let z' : ℤ → X := fun m ↦ if m ≤ n then z m else A n v
  refine mem_twoSidedUnstableSubmodule_iff.mpr ⟨z', ?_, fun m hm ↦ ?_, ⟨max C ‖A n v‖, ?_⟩⟩
  · simp [z', show ¬ n + 1 ≤ n by omega]
  · by_cases hmn : m ≤ n
    · simp only [z', hmn, show m - 1 ≤ n by omega, ↓reduceIte]; exact hz_eq m hmn
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      simp only [z', show ¬ n + 1 ≤ n by omega, ↓reduceIte, add_sub_cancel_right, le_rfl, hzn]
  · rintro _ ⟨m, rfl⟩; by_cases hmn : m.1 ≤ n
    · simp only [z', hmn, ↓reduceIte]; exact (hC ⟨⟨m.1, hmn⟩, rfl⟩).trans (le_max_left _ _)
    · simp only [z', hmn, ↓reduceIte]; exact le_max_right _ _

/-- For every `n : ℤ`, the restriction `A_n|_{U(n)} : U(n) → U(n + 1)` is bijective. -/
theorem twoSided_bijective_restrict_unstable {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    Function.Bijective
      (((A n).comp (twoSidedUnstableSubmodule A n).subtypeL).codRestrict
        (twoSidedUnstableSubmodule A (n + 1))
        fun v ↦ map_twoSidedUnstableSubmodule A n v.2) := by
  constructor
  · intro u₁ u₂ hu
    have hA : A n (u₁.1 - u₂.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hu
    obtain ⟨z, hzn, hz_eq, C, hC⟩ :=
      mem_twoSidedUnstableSubmodule_iff.mp ((twoSidedUnstableSubmodule A n).sub_mem u₁.2 u₂.2)
    let xSeq : ℤ → X := fun m ↦ if m ≤ n then z m else 0
    let x : TwoSidedLInfty hμ β X :=
      WeightedLp.ofForallMulLe xSeq (C := (μ n) ^ β * max C 0) fun m ↦ by
        rw [twoSidedInftyWeight_def]; by_cases hm : m ≤ n
        · simp only [xSeq, hm, ↓reduceIte]
          exact mul_le_mul (Real.rpow_le_rpow (hμ.pos m).le (hμ.le_of_le hm) hβ.le)
            ((hC ⟨⟨m, hm⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
            (Real.rpow_nonneg (hμ.pos n).le β)
        · simp only [xSeq, hm, ↓reduceIte, norm_zero, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (hμ.pos n).le β) (le_max_right _ _)
    have hx_sol : ∀ m : ℤ, x (m + 1) - A m (x m) = (0 : TwoSidedLOne hμ hν β X) (m + 1) :=
      fun m ↦ by
        rw [WeightedLp.zero_apply, WeightedLp.ofForallMulLe_apply, WeightedLp.ofForallMulLe_apply,
          sub_eq_zero]
        by_cases hm1 : m + 1 ≤ n
        · simp only [xSeq, hm1, show m ≤ n by omega, ↓reduceIte]
          simpa only [add_sub_cancel_right] using hz_eq (m + 1) hm1
        · by_cases hm0 : m ≤ n
          · have hmeq : m = n := by omega
            subst hmeq; simp only [xSeq, show ¬ m + 1 ≤ m by omega, le_rfl, ↓reduceIte, hzn, hA]
          · simp only [xSeq, hm1, hm0, ↓reduceIte, map_zero]
    have hx0 : x = 0 := (hAdmPos 0).unique hx_sol fun m ↦ by simp [WeightedLp.zero_apply]
    exact Subtype.ext (sub_eq_zero.mp (by simpa [x, xSeq, hzn] using DFunLike.congr_fun hx0 n))
  · rintro ⟨w, hw⟩
    obtain ⟨z, hzn, hz_eq, C, hC⟩ := mem_twoSidedUnstableSubmodule_iff.mp hw
    refine ⟨⟨z n, mem_twoSidedUnstableSubmodule_iff.mpr ⟨z, rfl, fun m hm ↦ hz_eq m (by omega),
      ⟨C, by rintro _ ⟨m, rfl⟩; exact hC ⟨⟨m.1, by omega⟩, rfl⟩⟩⟩⟩, Subtype.ext ?_⟩
    change A n (z n) = w; simpa only [add_sub_cancel_right, hzn] using (hz_eq (n + 1) le_rfl).symm

/-- Projection operator `P_n : X →L[𝕜] X` defined uniformly for all `n : ℤ` by
`P_n v = (T_β (single_n v))_n`. -/
def twoSidedAdmProj [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) : X →L[𝕜] X :=
  (WeightedLp.evalCLM 𝕜 n).comp
    ((twoSidedAdmSolOp A hμ hν β hAdmPos).comp (WeightedLp.singleCLM 𝕜 n))

/-- Evaluation formula for `twoSidedAdmProj`. -/
@[simp, grind =]
theorem twoSidedAdmProj_apply [CompleteSpace X] (A : ℤ → X →L[𝕜] X) {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) (v : X) :
    twoSidedAdmProj A hμ hν β hAdmPos n v =
      twoSidedAdmSolOp A hμ hν β hAdmPos (WeightedLp.singleCLM 𝕜 n v) n := rfl

/-- For every `n : ℤ` and `v : X`, `P_n v` lies in the stable subspace `S(n)`. -/
theorem twoSidedAdmProj_mem_stable [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) (v : X) :
    twoSidedAdmProj A hμ hν β hAdmPos n v ∈ twoSidedStableSubmodule A n := by
  classical
  let y : TwoSidedLOne hμ hν β X := WeightedLp.singleCLM 𝕜 n v
  let x := twoSidedAdmSolOp A hμ hν β hAdmPos y
  have hx_sol : ∀ m : ℤ, n ≤ m → x (m + 1) = A m (x m) := fun m hm ↦ by
    have hdiff := twoSidedAdmSolOp_diff_eq A hμ hν β hAdmPos y m
    have hy0 : y (m + 1) = 0 := by
      dsimp only [y]; rw [WeightedLp.singleCLM_apply, WeightedLp.single_apply_ne n v (by omega)]
    rw [hy0] at hdiff; exact sub_eq_zero.mp hdiff
  refine mem_twoSidedStableSubmodule_iff.mpr ⟨‖x‖ / (μ n) ^ β, ?_⟩
  rintro _ ⟨m, rfl⟩; dsimp only
  rw [twoSidedAdmProj_apply, twoSidedEvol_eq_of_sol A m.2 fun k hk₁ _ ↦ hx_sol k hk₁,
    le_div_iff₀ (Real.rpow_pos_of_pos (hμ.pos n) β), mul_comm _ ((μ n) ^ β)]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hμ.pos n).le (hμ.le_of_le m.2) hβ.le)
    (norm_nonneg _)).trans (by simpa only [twoSidedInftyWeight_def] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x m.1)

/-- For every `n : ℤ` and `v : X`, `v - P_n v` lies in the unstable subspace `U(n)`. -/
theorem sub_twoSidedAdmProj_mem_unstable [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) (v : X) :
    v - twoSidedAdmProj A hμ hν β hAdmPos n v ∈ twoSidedUnstableSubmodule A n := by
  classical
  let y₁ : TwoSidedLOne hμ hν β X := WeightedLp.singleCLM 𝕜 n v
  let y₂ : TwoSidedLOne hμ hν (-β) X := WeightedLp.singleCLM 𝕜 n v
  let x₁ := twoSidedAdmSolOp A hμ hν β hAdmPos y₁
  let x₂ := twoSidedAdmSolOp A hμ hν (-β) hAdmNeg y₂
  have hx_eq := twoSided_adm_unique_overlap hμ hν β hAdmAbs
    (fun m ↦ by simp only [y₁, y₂, WeightedLp.singleCLM_apply, WeightedLp.single_apply])
    (twoSidedAdmSolOp_diff_eq A hμ hν β hAdmPos y₁)
    (twoSidedAdmSolOp_diff_eq A hμ hν (-β) hAdmNeg y₂)
  let z : ℤ → X := fun m ↦ if m = n then x₁ n - v else x₁ m
  have hmem_neg : x₁ n - v ∈ twoSidedUnstableSubmodule A n := by
    rw [show x₁ n - v = z n by simp [z]]
    refine mem_twoSidedUnstableSubmodule_iff.mpr ⟨z, rfl, fun m hm ↦ ?_,
        ⟨max (‖x₂‖ / (μ n) ^ (-β)) ‖x₁ n - v‖, ?_⟩⟩
    · have hdiff := twoSidedAdmSolOp_diff_eq A hμ hν β hAdmPos y₁ (m - 1)
      simp only [sub_add_cancel] at hdiff
      change x₁ m - A (m - 1) (x₁ (m - 1)) = y₁ m at hdiff
      by_cases hmn : m = n
      · subst hmn; have hym : y₁ m = v := by
          dsimp only [y₁]; rw [WeightedLp.singleCLM_apply, WeightedLp.single_apply_self]
        rw [hym] at hdiff; simp only [z, ↓reduceIte, show m - 1 ≠ m by omega]; rw [← hdiff]; abel
      · have hy0 : y₁ m = 0 := by
          dsimp only [y₁]; rw [WeightedLp.singleCLM_apply, WeightedLp.single_apply_ne n v hmn]
        rw [hy0] at hdiff; simp only [z, hmn, show m - 1 ≠ n by omega, ↓reduceIte]
        exact sub_eq_zero.mp hdiff
    · rintro _ ⟨m, rfl⟩
      by_cases hmn : m.1 = n
      · simp only [z, hmn, ↓reduceIte, le_max_right]
      · simp only [z, hmn, ↓reduceIte]; refine le_trans ?_ (le_max_left _ _)
        rw [hx_eq m.1, le_div_iff₀ (Real.rpow_pos_of_pos (hμ.pos n) (-β)),
          mul_comm _ ((μ n) ^ (-β))]
        exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hμ.pos m.1)
          (hμ.le_of_le m.2) (by linarith)) (norm_nonneg _)).trans
          (by simpa only [twoSidedInftyWeight_def] using
            WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x₂ m.1)
  simpa only [neg_sub, twoSidedAdmProj_apply] using (twoSidedUnstableSubmodule A n).neg_mem hmem_neg

/-- Splitting `X = S(n) ⊕ U(n)` (`IsCompl`) for all `n : ℤ`. -/
theorem twoSided_isCompl_stable_unstable [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    IsCompl (twoSidedStableSubmodule A n) (twoSidedUnstableSubmodule A n) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro v hvS hvU
    obtain ⟨Cs, hCs⟩ := mem_twoSidedStableSubmodule_iff.mp hvS
    obtain ⟨z, hzn, hz_eq, Cu, hCu⟩ := mem_twoSidedUnstableSubmodule_iff.mp hvU
    let xSeq : ℤ → X := fun m ↦ if m ≤ n then z m else twoSidedEvol A m n v
    let xAbs : TwoSidedAbsLInfty hμ β X :=
      WeightedLp.ofForallMulLe xSeq (C := max Cu Cs) fun m ↦ by
        have hw1 : twoSidedAbsInftyWeight μ β m ≤ 1 := by
          rw [twoSidedAbsInftyWeight_def]; by_cases hm : m < twoSidedThreshold μ
          · simp only [hm, ↓reduceIte]; exact Real.rpow_le_one (hμ.pos m).le
              (lt_one_of_lt_twoSidedThreshold hμ hm).le (abs_nonneg β)
          · simp only [hm, ↓reduceIte]; exact Real.rpow_le_one_of_one_le_of_nonpos
              (one_le_of_twoSidedThreshold_le hμ (not_lt.mp hm)) (neg_nonpos.mpr (abs_nonneg β))
        have hxm : ‖xSeq m‖ ≤ max Cu Cs := by
          by_cases hm : m ≤ n
          · simp only [xSeq, hm, ↓reduceIte]; exact (hCu ⟨⟨m, hm⟩, rfl⟩).trans (le_max_left _ _)
          · simp only [xSeq, hm, ↓reduceIte]
            exact (hCs ⟨⟨m, by omega⟩, rfl⟩).trans (le_max_right _ _)
        exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hxm)
    have hx_sol : ∀ m : ℤ, xAbs (m + 1) - A m (xAbs m) = (0 : TwoSidedAbsLOne hμ hν β X) (m + 1) :=
      fun m ↦ by
        rw [WeightedLp.zero_apply, WeightedLp.ofForallMulLe_apply, WeightedLp.ofForallMulLe_apply,
          sub_eq_zero]
        by_cases hm1 : m + 1 ≤ n
        · simp only [xSeq, hm1, show m ≤ n by omega, ↓reduceIte]
          simpa only [add_sub_cancel_right] using hz_eq (m + 1) hm1
        · by_cases hm0 : m ≤ n
          · have hmeq : m = n := by omega
            subst hmeq; simp only [xSeq, show ¬ m + 1 ≤ m by omega, le_rfl, ↓reduceIte,
              twoSidedEvol_add_one_self, hzn]
          · simp only [xSeq, hm1, hm0, ↓reduceIte]
            rw [← ContinuousLinearMap.comp_apply, twoSidedEvol_add_one_left A (by omega)]
    have hx0 : xAbs = 0 := (hAdmAbs 0).unique hx_sol fun m ↦ by simp [WeightedLp.zero_apply]
    simpa [xAbs, xSeq, hzn] using DFunLike.congr_fun hx0 n
  · rw [codisjoint_iff, eq_top_iff]; exact fun v _ ↦ by
      simpa using Submodule.add_mem_sup (twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n v)
        (sub_twoSidedAdmProj_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v)

/-- If `v ∈ S(n)`, then `P_n v = v`. -/
theorem twoSidedAdmProj_eq_self_of_mem_stable [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {n : ℤ} {v : X} (hv : v ∈ twoSidedStableSubmodule A n) :
    twoSidedAdmProj A hμ hν β hAdmPos n v = v :=
  (sub_eq_zero.mp ((Submodule.disjoint_def.mp
    (twoSided_isCompl_stable_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n).disjoint) _
    ((twoSidedStableSubmodule A n).sub_mem hv (twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n v))
    (sub_twoSidedAdmProj_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v))).symm

/-- If `v ∈ U(n)`, then `P_n v = 0`. -/
theorem twoSidedAdmProj_eq_zero_of_mem_unstable [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    {n : ℤ} {v : X} (hv : v ∈ twoSidedUnstableSubmodule A n) :
    twoSidedAdmProj A hμ hν β hAdmPos n v = 0 :=
  (Submodule.disjoint_def.mp
    (twoSided_isCompl_stable_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n).disjoint) _
    (twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n v) (by
      rw [show twoSidedAdmProj A hμ hν β hAdmPos n v =
          v - (v - twoSidedAdmProj A hμ hν β hAdmPos n v) by abel]
      exact (twoSidedUnstableSubmodule A n).sub_mem hv
        (sub_twoSidedAdmProj_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v))

/-- Idempotence of `twoSidedAdmProj ... n`. -/
theorem twoSidedAdmProj_isIdempotentElem [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    IsIdempotentElem (twoSidedAdmProj A hμ hν β hAdmPos n) := by
  ext v; exact twoSidedAdmProj_eq_self_of_mem_stable hμ hν hβ hAdmPos hAdmNeg hAdmAbs
    (twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n v)

/-- The range of `twoSidedAdmProj ... n` equals `twoSidedStableSubmodule A n`. -/
theorem twoSidedAdmProj_range [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    LinearMap.range (twoSidedAdmProj A hμ hν β hAdmPos n : X →ₗ[𝕜] X) =
      twoSidedStableSubmodule A n := by
  ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n u,
    fun hv ↦ ⟨v, twoSidedAdmProj_eq_self_of_mem_stable hμ hν hβ hAdmPos hAdmNeg hAdmAbs hv⟩⟩

/-- The kernel of `twoSidedAdmProj ... n` equals `twoSidedUnstableSubmodule A n`. -/
theorem twoSidedAdmProj_ker [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    LinearMap.ker (twoSidedAdmProj A hμ hν β hAdmPos n : X →ₗ[𝕜] X) =
      twoSidedUnstableSubmodule A n := by
  ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hv ↦ ?_, twoSidedAdmProj_eq_zero_of_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs⟩
  have hsub := sub_twoSidedAdmProj_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v
  rwa [hv, sub_zero] at hsub

/-- Intertwining `(A n).comp (P n) = (P (n + 1)).comp (A n)` of `twoSidedAdmProj`. -/
theorem twoSidedAdmProj_commute [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    (A n).comp (twoSidedAdmProj A hμ hν β hAdmPos n) =
      (twoSidedAdmProj A hμ hν β hAdmPos (n + 1)).comp (A n) := by
  ext v; set P := twoSidedAdmProj A hμ hν β hAdmPos
  have h1 := twoSidedAdmProj_eq_self_of_mem_stable hμ hν hβ hAdmPos hAdmNeg hAdmAbs
    (map_twoSidedStableSubmodule A n (twoSidedAdmProj_mem_stable hμ hν hβ hAdmPos n v))
  have h2 := twoSidedAdmProj_eq_zero_of_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs
    (map_twoSidedUnstableSubmodule A n
      (sub_twoSidedAdmProj_mem_unstable hμ hν hβ hAdmPos hAdmNeg hAdmAbs n v))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show P (n + 1) (A n v) = P (n + 1) (A n (P n v)) + P (n + 1) (A n (v - P n v)) by
      rw [← map_add, ← map_add, add_sub_cancel], h1, h2, add_zero]

/-- For every `n : ℤ`, `A_n` restricts to a topological linear isomorphism
`ker P_n → ker P_{n+1}` for `P = twoSidedAdmProj ...`. -/
theorem twoSided_isKerIsomorphism_unstable [CompleteSpace X] {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : TwoSidedLOne hμ hν β X,
      ∃! x : TwoSidedLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmNeg : ∀ y : TwoSidedLOne hμ hν (-β) X,
      ∃! x : TwoSidedLInfty hμ (-β) X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (hAdmAbs : ∀ y : TwoSidedAbsLOne hμ hν β X,
      ∃! x : TwoSidedAbsLInfty hμ β X, ∀ n : ℤ, x (n + 1) - A n (x n) = y (n + 1))
    (n : ℤ) :
    IsKerIsomorphism (A n) (twoSidedAdmProj A hμ hν β hAdmPos n)
      (twoSidedAdmProj A hμ hν β hAdmPos (n + 1)) := by
  set P := twoSidedAdmProj A hμ hν β hAdmPos
  have hker_n := twoSidedAdmProj_ker hμ hν hβ hAdmPos hAdmNeg hAdmAbs n
  have hker_n1 := twoSidedAdmProj_ker hμ hν hβ hAdmPos hAdmNeg hAdmAbs (n + 1)
  rw [isKerIsomorphism_iff_bijective fun v hv ↦ by
    rw [hker_n1]; rw [hker_n] at hv; exact map_twoSidedUnstableSubmodule A n hv]
  have hbij := twoSided_bijective_restrict_unstable hμ hν hβ hAdmPos n
  let res := ((A n).comp (twoSidedUnstableSubmodule A n).subtypeL).codRestrict
    (twoSidedUnstableSubmodule A (n + 1)) (fun v ↦ map_twoSidedUnstableSubmodule A n v.2)
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun w ↦ ?_⟩
  · have hsub : res ⟨u₁.1, hker_n ▸ u₁.2⟩ = res ⟨u₂.1, hker_n ▸ u₂.2⟩ :=
      Subtype.ext (Subtype.mk.inj hu)
    exact Subtype.ext (Subtype.mk.inj (hbij.1 hsub))
  · obtain ⟨⟨u, hu⟩, hwu⟩ := hbij.2 ⟨w.1, hker_n1 ▸ w.2⟩
    exact ⟨⟨u, hker_n ▸ hu⟩, Subtype.ext (Subtype.mk.inj hwu)⟩

end AdmissibilitySplitting
end Papers.arxiv_2406_04126
