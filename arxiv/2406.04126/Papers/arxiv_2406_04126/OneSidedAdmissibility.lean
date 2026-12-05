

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

public import Papers.arxiv_2406_04126.OneSidedSplitting

/-!
# One-Sided $(\mu, \nu)$-Admissibility Implies Dichotomy

Second half of Section 3.1 (`\label{sec: charct one sided}`) of `mainFinal.tex`: linear-in-`ν_n`
bounds for the admissibility projections `P_n`, exponential `μ`-decay estimates on the stable and
unstable subspaces, Green's operator bounds, the converse implication from weighted
`(ℓ^1_{±β, 0}, ℓ^∞_{±β, Z})` admissibility to a one-sided `(μ, ν)`-dichotomy, and the
counterexample resolving Erratum 1.

## Main declarations

* `oneSided_norm_admProj_le`, `oneSided_norm_evol_stable_le`,
  `oneSided_norm_evolBack_unstable_le`.
* `oneSidedGreenOp`, `oneSidedGreenOp_of_le`, `oneSidedGreenOp_of_lt`, `oneSided_norm_green_le`,
  `oneSided_admissibility_to_dichotomy`.
* `not_sup_norm_admProj_le_nu_counterexample` (Erratum 1).

## Source correspondence

* `\label{theo: adm to dich}` (lines 455–462, 685–686): `oneSided_admissibility_to_dichotomy`.
* `\label{lem: projections are bounded}` (`\eqref{probound}`): `oneSided_norm_admProj_le`
  (repaired pointwise bound `‖P_n‖ ≤ D * ν n`).
* `\label{lem: bounds stable direction}`, `\label{lem: bounds unstable direction}`, `\label{Green}`:
  `oneSided_norm_evol_stable_le`, `oneSided_norm_evolBack_unstable_le`, `oneSided_norm_green_le`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2406_04126

/-! ### Section 1: Admissibility implies dichotomy -/

section AdmissibilityToDichotomy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private lemma admSolOp_single_norm_le [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) (γ : ℝ)
    (hAdm : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1))
    (k m : ℕ) (v : X) :
    ‖((oneSidedAdmSolOp A hμ hν Z hZ γ hAdm
      (oneSidedSingleOneZero 𝕜 hμ hν γ (Nat.succ_ne_zero k) v) :
        OneSidedLInftySub 𝕜 hμ γ Z) : OneSidedLInfty hμ γ X) m‖ ≤
      ‖oneSidedAdmSolOp A hμ hν Z hZ γ hAdm‖ * (μ (k + 1) / μ m) ^ γ * ν (k + 1) * ‖v‖ := by
  let T := oneSidedAdmSolOp A hμ hν Z hZ γ hAdm
  let y := oneSidedSingleOneZero 𝕜 hμ hν γ (Nat.succ_ne_zero k) v
  have hle := WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (T y : OneSidedLInfty hμ γ X) m
  rw [oneSidedInftyWeight_def] at hle
  have hT_le : ‖(T y : OneSidedLInfty hμ γ X)‖ ≤ ‖T‖ * ((μ (k + 1)) ^ γ * ν (k + 1) * ‖v‖) :=
    (T.le_opNorm y).trans_eq (by rw [norm_oneSidedSingleOneZero 𝕜 hμ hν γ (Nat.succ_ne_zero k) v])
  have hμm := hμ.pos m
  have hpow : (μ m) ^ (-γ) * (μ (k + 1)) ^ γ = (μ (k + 1) / μ m) ^ γ := by
    rw [Real.div_rpow (hμ.pos (k + 1)).le hμm.le, Real.rpow_neg hμm.le]; field_simp
  calc ‖(T y : OneSidedLInfty hμ γ X) m‖
      = (μ m) ^ (-γ) * ((μ m) ^ γ * ‖(T y : OneSidedLInfty hμ γ X) m‖) := by
        rw [← mul_assoc, ← Real.rpow_add hμm, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (μ m) ^ (-γ) * (‖T‖ * ((μ (k + 1)) ^ γ * ν (k + 1) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hle.trans hT_le) (Real.rpow_nonneg hμm.le _)
    _ = ‖T‖ * (μ (k + 1) / μ m) ^ γ * ν (k + 1) * ‖v‖ := by
        linear_combination ‖T‖ * ν (k + 1) * ‖v‖ * hpow

private lemma admSolOp_single_eq_of_diff [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) (γ : ℝ)
    (hAdm : ∀ y : OneSidedLOneZero 𝕜 hμ hν γ X, ∃! x : OneSidedLInftySub 𝕜 hμ γ Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ γ X) (n + 1) -
        A n ((x : OneSidedLInfty hμ γ X) n) = (y : OneSidedLOne hμ hν γ X) (n + 1))
    {k : ℕ} {w : X} {xFun : ℕ → X} (hx0 : xFun 0 ∈ Z)
    (hxBd : ∃ C : ℝ, ∀ j : ℕ, (μ j) ^ γ * ‖xFun j‖ ≤ C)
    (hdiff : ∀ j : ℕ, xFun (j + 1) - A j (xFun j) = if j + 1 = k + 1 then w else 0) (m : ℕ) :
    ((oneSidedAdmSolOp A hμ hν Z hZ γ hAdm
      (oneSidedSingleOneZero 𝕜 hμ hν γ (Nat.succ_ne_zero k) w) :
        OneSidedLInftySub 𝕜 hμ γ Z) : OneSidedLInfty hμ γ X) m = xFun m := by
  obtain ⟨C, hC⟩ := hxBd
  let xSeq : OneSidedLInfty hμ γ X :=
    WeightedLp.ofForallMulLe xFun (C := C) fun j ↦ by rw [oneSidedInftyWeight_def]; exact hC j
  have hxMem : xSeq ∈ OneSidedLInftySub 𝕜 hμ γ Z := by
    rw [mem_oneSidedLInftySub_iff]; simpa [xSeq] using hx0
  have hEq := oneSidedAdmSolOp_eq_of_diff A hμ hν Z hZ γ hAdm
    (y := oneSidedSingleOneZero 𝕜 hμ hν γ (Nat.succ_ne_zero k) w) (x := ⟨xSeq, hxMem⟩)
    fun j ↦ by
      simp only [xSeq, WeightedLp.ofForallMulLe_apply, oneSidedSingleOneZero_apply]
      exact hdiff j
  simpa [xSeq] using (congrArg (fun z : OneSidedLInftySub 𝕜 hμ γ Z ↦
    (z : OneSidedLInfty hμ γ X) m) hEq).symm

/-- **Repaired Lemma (`\label{lem: projections are bounded}`)**: pointwise linear-in-`ν_n` norm
bound `‖P_n‖ ≤ D ν_n` for `oneSidedAdmProj`. (The source paper claims `sup_m ‖P_m‖ ≤ D ν_n`,
which is false in general; see `not_sup_norm_admProj_le_nu_counterexample`.) -/
theorem oneSided_norm_admProj_le [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ}
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖oneSidedAdmProj A hμ hν Z hZ β hAdmPos n‖ ≤ D * ν n := by
  let T := oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
  let P := oneSidedAdmProj A hμ hν Z hZ β hAdmPos
  refine ⟨max (‖T‖ + 1) (‖P 0‖ + 1), by positivity, fun n ↦ ?_⟩
  rcases n with _ | k
  · have hP0 : ‖P 0‖ ≤ max (‖T‖ + 1) (‖P 0‖ + 1) := by linarith [le_max_right (‖T‖ + 1) (‖P 0‖ + 1)]
    simpa using mul_le_mul hP0 (hν 0) zero_le_one (by positivity)
  · have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hbd := admSolOp_single_norm_le hμ hν hZ β hAdmPos k (k + 1) v
    rw [div_self (hμ.pos (k + 1)).ne', Real.one_rpow, mul_one] at hbd
    have hT_le : ‖T‖ ≤ max (‖T‖ + 1) (‖P 0‖ + 1) := by linarith [le_max_left (‖T‖ + 1) (‖P 0‖ + 1)]
    rw [show P (k + 1) v = _ from oneSidedAdmProj_succ_apply A hμ hν Z hZ β hAdmPos k v]
    exact hbd.trans (by gcongr)

private lemma rpow_div_neg_split {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a / b) ^ (-r) = (c / b) ^ (-r) * (a / c) ^ (-r) := by
  rw [Real.div_rpow ha.le hb.le, Real.div_rpow hc.le hb.le, Real.div_rpow ha.le hc.le,
    Real.rpow_neg ha.le, Real.rpow_neg hb.le, Real.rpow_neg hc.le]; field_simp

private lemma rpow_div_flip {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ r = (b / a) ^ (-r) := by
  rw [Real.div_rpow ha.le hb.le, Real.div_rpow hb.le ha.le, Real.rpow_neg hb.le,
    Real.rpow_neg ha.le]; field_simp

/-- **Lemma (`\label{lem: bounds stable direction}`)**: exponential `μ`-decay on the stable
subspace `S(n)` for `n ≤ m`. -/
theorem oneSided_norm_evol_stable_le [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, n ≤ m → ∀ v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A n,
      ‖oneSidedEvol A m n v‖ ≤ C * (μ m / μ n) ^ (-β) * ν n * ‖v‖ := by
  let T := oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos; let K : ℝ := ‖T‖ + 1
  have hK_one : 1 ≤ K := by linarith [norm_nonneg T]
  have hsucc : ∀ k m : ℕ, k + 1 ≤ m → ∀ v ∈ oneSidedStableSubmodule (𝕜 := 𝕜) A (k + 1),
      ‖oneSidedEvol A m (k + 1) v‖ ≤ K * (μ m / μ (k + 1)) ^ (-β) * ν (k + 1) * ‖v‖ := by
    intro k m hkm v hv
    let xFun : ℕ → X := fun j ↦ if k + 1 ≤ j then oneSidedEvol A j (k + 1) v else 0
    obtain ⟨M, hM⟩ := (mem_oneSidedStableSubmodule_iff_exists A (k + 1) v).mp hv
    have hxBd : ∃ C : ℝ, ∀ j : ℕ, (μ j) ^ (-β) * ‖xFun j‖ ≤ C :=
      ⟨(μ 0) ^ (-β) * max M 0, fun j ↦ by
        have hμ_le := Real.rpow_le_rpow_of_nonpos (hμ.pos 0) (hμ.le_of_le (Nat.zero_le j))
          (neg_nonpos.mpr hβ.le)
        have hxf : ‖xFun j‖ ≤ max M 0 := by
          dsimp [xFun]
          split_ifs with hj
          · exact (hM j hj).trans (le_max_left _ _)
          · simp
        exact mul_le_mul hμ_le hxf (norm_nonneg _) (Real.rpow_nonneg (hμ.pos 0).le _)⟩
    have hxDiff : ∀ j : ℕ, xFun (j + 1) - A j (xFun j) =
        (oneSidedSingleOneZero 𝕜 hμ hν (-β) (Nat.succ_ne_zero k) v :
          OneSidedLOne hμ hν (-β) X) (j + 1) := fun j ↦ by
      simp only [oneSidedSingleOneZero_apply]
      rcases lt_trichotomy (j + 1) (k + 1) with hj | hj | hj
      · dsimp only [xFun]
        rw [ite_eq_right (by omega : ¬ k + 1 ≤ j + 1), ite_eq_right (by omega : ¬ k + 1 ≤ j),
          ite_eq_right hj.ne, map_zero, sub_self]
      · simp only [xFun, show ¬ k + 1 ≤ j by omega, ↓reduceIte, hj, le_refl, oneSidedEvol_self,
          ContinuousLinearMap.id_apply, map_zero, sub_zero]
      · have h2 : k + 1 ≤ j := by omega
        simp only [xFun, show k + 1 ≤ j + 1 by omega, h2, ↓reduceIte, hj.ne']
        rw [← ContinuousLinearMap.comp_apply, ← oneSidedEvol_succ_left A h2, sub_self]
    obtain ⟨C, hC⟩ := hxBd
    let xNeg : OneSidedLInftySub 𝕜 hμ (-β) Z := ⟨WeightedLp.ofForallMulLe xFun (C := C)
      fun j ↦ by rw [oneSidedInftyWeight_def]; exact hC j, by
        rw [mem_oneSidedLInftySub_iff]; simp [xFun]⟩
    have hEq := oneSided_adm_unique_overlap hμ hν hβ hAdmNeg
      (yPos := oneSidedSingleOneZero 𝕜 hμ hν β (Nat.succ_ne_zero k) v)
      (yNeg := oneSidedSingleOneZero 𝕜 hμ hν (-β) (Nat.succ_ne_zero k) v) (xNeg := xNeg)
      (fun j ↦ by rw [oneSidedSingleOneZero_apply, oneSidedSingleOneZero_apply])
      (oneSidedAdmSolOp_diff A hμ hν Z hZ β hAdmPos _)
      (fun j ↦ by simpa [xNeg] using hxDiff j) m
    have hbd := admSolOp_single_norm_le hμ hν hZ β hAdmPos k m v
    rw [hEq, show (xNeg : OneSidedLInfty hμ (-β) X) m = oneSidedEvol A m (k + 1) v by
      simp only [xNeg, WeightedLp.ofForallMulLe_apply, xFun, hkm, ↓reduceIte],
      rpow_div_flip (hμ.pos (k + 1)) (hμ.pos m)] at hbd
    have hr := Real.rpow_nonneg (div_pos (hμ.pos m) (hμ.pos (k + 1))).le (-β)
    have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    have hTK : ‖T‖ ≤ K := by linarith
    exact hbd.trans (by gcongr)
  let C₀ : ℝ := K * ‖A 0‖ * (ν 1 / ν 0) * (μ 0 / μ 1) ^ (-β)
  refine ⟨max K C₀, by positivity, fun m n hnm v hv ↦ ?_⟩
  rcases n with _ | k
  · rcases m with _ | m'
    · rw [oneSidedEvol_self, ContinuousLinearMap.id_apply, div_self (hμ.pos 0).ne',
        Real.one_rpow, mul_one]
      have h1 : 1 ≤ max K C₀ := le_trans hK_one (le_max_left _ _)
      have h2 := hν 0
      simpa using mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity)) le_rfl
        (norm_nonneg _) (by positivity)
    · have hbd := hsucc 0 (m' + 1) (by omega) (A 0 v) (map_mem_oneSidedStableSubmodule hv)
      have hev : oneSidedEvol A (m' + 1) 0 v = oneSidedEvol A (m' + 1) 1 (A 0 v) := by
        rw [← ContinuousLinearMap.comp_apply, oneSidedEvol_succ_right A (by omega)]
      have hν0 : 0 < ν 0 := lt_of_lt_of_le zero_lt_one (hν 0)
      have hsplit : K * (μ (m' + 1) / μ 1) ^ (-β) * ν 1 * (‖A 0‖ * ‖v‖) =
          C₀ * (μ (m' + 1) / μ 0) ^ (-β) * ν 0 * ‖v‖ := by
        rw [rpow_div_neg_split (hμ.pos (m' + 1)) (hμ.pos 1) (hμ.pos 0)]; dsimp [C₀]; field_simp
      have hnr := Real.rpow_nonneg (div_pos (hμ.pos (m' + 1)) (hμ.pos 1)).le (-β)
      have hnr0 := Real.rpow_nonneg (div_pos (hμ.pos (m' + 1)) (hμ.pos 0)).le (-β)
      have hν1 : 0 ≤ ν 1 := by linarith [hν 1]
      have hC₀ : C₀ ≤ max K C₀ := le_max_right _ _
      exact (hev ▸ hbd).trans ((by gcongr; exact (A 0).le_opNorm v :
        K * (μ (m' + 1) / μ 1) ^ (-β) * ν 1 * ‖A 0 v‖ ≤
          K * (μ (m' + 1) / μ 1) ^ (-β) * ν 1 * (‖A 0‖ * ‖v‖)).trans (hsplit ▸ by gcongr))
  · have hr := Real.rpow_nonneg (div_pos (hμ.pos m) (hμ.pos (k + 1))).le (-β)
    have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    have hKC : K ≤ max K C₀ := le_max_left _ _
    exact (hsucc k m hnm v hv).trans (by gcongr)

private lemma evolBack_head_diff_eq {A P : ℕ → X →L[𝕜] X}
    (hP_idem : ∀ n : ℕ, IsIdempotentElem (P n))
    (hP_comm : ∀ n : ℕ, (A n).comp (P n) = (P (n + 1)).comp (A n))
    (hP_ker_isom : ∀ n : ℕ, IsKerIsomorphism (A n) (P n) (P (n + 1)))
    (hP_evol_isom : ∀ m n : ℕ, n ≤ m → IsKerIsomorphism (oneSidedEvol A m n) (P n) (P m))
    {k : ℕ} {v : X} (hv : P (k + 1) v = 0) (j : ℕ) :
    (if j + 1 < k + 1 then oneSidedEvolBack A P (j + 1) (k + 1) v else 0) -
        A j (if j < k + 1 then oneSidedEvolBack A P j (k + 1) v else 0) =
      if j + 1 = k + 1 then -v else 0 := by
  rcases lt_trichotomy (j + 1) (k + 1) with hj | hj | hj
  · simp only [hj, show j < k + 1 by omega, ↓reduceIte, hj.ne]
    rw [← ContinuousLinearMap.comp_apply, step_comp_oneSidedEvolBack hj.le (hP_idem _)
      (hP_comm j) (hP_ker_isom j) (hP_evol_isom (k + 1) (j + 1) hj.le), sub_self]
  · have hjk : j = k := by omega
    subst hjk
    simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
    rw [← ContinuousLinearMap.comp_apply, step_comp_oneSidedEvolBack (le_refl _) (hP_idem _)
      (hP_comm j) (hP_ker_isom j) (hP_evol_isom (j + 1) (j + 1) (le_refl _)),
      oneSidedEvolBack_self (hP_idem (j + 1)), sub_apply, ContinuousLinearMap.id_apply,
      hv, sub_zero, zero_sub]
  · rw [ite_eq_right (by omega : ¬ j + 1 < k + 1), ite_eq_right (by omega : ¬ j < k + 1),
      ite_eq_right hj.ne', map_zero, sub_self]

/-- **Lemma (`\label{lem: bounds unstable direction}`)**: exponential `μ`-decay on the unstable
subspace `U(n)` under backward evolution `oneSidedEvolBack A P m n` for `m ≤ n`. -/
theorem oneSided_norm_evolBack_unstable_le [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, m ≤ n → ∀ v ∈ oneSidedUnstableSubmodule (𝕜 := 𝕜) A Z n,
      ‖oneSidedEvolBack A (oneSidedAdmProj A hμ hν Z hZ β hAdmPos) m n v‖ ≤
        C * (μ n / μ m) ^ (-β) * ν n * ‖v‖ := by
  let P := oneSidedAdmProj A hμ hν Z hZ β hAdmPos
  let TNeg := oneSidedAdmSolOp A hμ hν Z hZ (-β) hAdmNeg
  have hP_idem := oneSidedAdmProj_idem hμ hν hZ hβ hAdmPos hAdmNeg
  have hP_comm := oneSidedAdmProj_commute hμ hν hZ hβ hAdmPos hAdmNeg
  have hP_ker_isom := oneSided_isKerIsomorphism_unstable hμ hν hZ hβ hAdmPos hAdmNeg
  have hP_evol_isom := (oneSidedEvol_isKerIsomorphism_iff A P).mp hP_ker_isom
  have hP_ker := oneSidedAdmProj_ker hμ hν hZ hβ hAdmPos hAdmNeg
  refine ⟨‖TNeg‖ + 1, by positivity, fun m n hmn v hv ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · have hv_ker : P m v = 0 := by
      change v ∈ LinearMap.ker (P m : X →ₗ[𝕜] X); rw [hP_ker m]; exact hv
    rw [oneSidedEvolBack_self (hP_idem m), sub_apply, ContinuousLinearMap.id_apply, hv_ker,
      sub_zero, div_self (hμ.pos m).ne', Real.one_rpow, mul_one]
    have hC1 : 1 ≤ ‖TNeg‖ + 1 := by linarith [norm_nonneg TNeg]
    have hνm := hν m
    simpa using mul_le_mul (mul_le_mul hC1 hνm zero_le_one (by positivity)) le_rfl
      (norm_nonneg _) (by positivity)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); subst hk
    let xFun : ℕ → X := fun j ↦ if j < k + 1 then oneSidedEvolBack A P j (k + 1) v else 0
    have hx0 : xFun 0 ∈ Z := by
      simp only [xFun, Nat.zero_lt_succ, ↓reduceIte]
      have hker0 := oneSidedEvolBack_apply_mem_ker (Nat.zero_le _) (hP_idem _)
        (hP_evol_isom (k + 1) 0 (Nat.zero_le _)) v
      rwa [hP_ker 0, oneSidedUnstableSubmodule_zero] at hker0
    have hxBd : ∃ C : ℝ, ∀ j : ℕ, (μ j) ^ (-β) * ‖xFun j‖ ≤ C :=
      ⟨∑ j ∈ Finset.range (k + 1), (μ j) ^ (-β) * ‖xFun j‖, fun j ↦ by
        by_cases hj : j < k + 1
        · exact Finset.single_le_sum (f := fun i ↦ (μ i) ^ (-β) * ‖xFun i‖)
            (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hμ.pos i).le _) (norm_nonneg _))
            (Finset.mem_range.mpr hj)
        · simp only [xFun, hj, ↓reduceIte, norm_zero, mul_zero]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hμ.pos i).le _)
            (norm_nonneg _)⟩
    have hv_ker : P (k + 1) v = 0 := by
      change v ∈ LinearMap.ker (P (k + 1) : X →ₗ[𝕜] X); rw [hP_ker (k + 1)]; exact hv
    have hm_eq := admSolOp_single_eq_of_diff hμ hν hZ (-β) hAdmNeg hx0 hxBd
      (evolBack_head_diff_eq hP_idem hP_comm hP_ker_isom hP_evol_isom hv_ker) m
    have hbd := admSolOp_single_norm_le hμ hν hZ (-β) hAdmNeg k m (-v)
    rw [hm_eq] at hbd; simp only [xFun, hlt, ↓reduceIte, norm_neg] at hbd
    have hr := Real.rpow_nonneg (div_pos (hμ.pos (k + 1)) (hμ.pos m)).le (-β)
    have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    have hTC : ‖TNeg‖ ≤ ‖TNeg‖ + 1 := by linarith
    exact hbd.trans (by gcongr)

/-- Green's operator `𝒢(m, n)` associated to `(A, P)`: `𝒜(m, n) P_n` for `n ≤ m` and
`-𝒜(m, n) (Id - P_n)` for `m < n`. -/
def oneSidedGreenOp (A P : ℕ → X →L[𝕜] X) (m n : ℕ) : X →L[𝕜] X :=
  if n ≤ m then (oneSidedEvol A m n).comp (P n) else -oneSidedEvolBack A P m n

/-- Value of `oneSidedGreenOp` for `n ≤ m`. -/
theorem oneSidedGreenOp_of_le {A P : ℕ → X →L[𝕜] X} {m n : ℕ} (hnm : n ≤ m) :
    oneSidedGreenOp A P m n = (oneSidedEvol A m n).comp (P n) := by simp [oneSidedGreenOp, hnm]

/-- Value of `oneSidedGreenOp` for `m < n`. -/
theorem oneSidedGreenOp_of_lt {A P : ℕ → X →L[𝕜] X} {m n : ℕ} (hmn : m < n) :
    oneSidedGreenOp A P m n = -oneSidedEvolBack A P m n := by
  simp [oneSidedGreenOp, not_le.mpr hmn]

private lemma green_diff_eq {A P : ℕ → X →L[𝕜] X}
    (hP_idem : ∀ n : ℕ, IsIdempotentElem (P n))
    (hP_comm : ∀ n : ℕ, (A n).comp (P n) = (P (n + 1)).comp (A n))
    (hP_ker_isom : ∀ n : ℕ, IsKerIsomorphism (A n) (P n) (P (n + 1)))
    (hP_evol_isom : ∀ m n : ℕ, n ≤ m → IsKerIsomorphism (oneSidedEvol A m n) (P n) (P m))
    (k : ℕ) (v : X) (j : ℕ) :
    oneSidedGreenOp A P (j + 1) (k + 1) v - A j (oneSidedGreenOp A P j (k + 1) v) =
      if j + 1 = k + 1 then v else 0 := by
  rcases lt_trichotomy (j + 1) (k + 1) with hj | hj | hj
  · rw [oneSidedGreenOp_of_lt hj, oneSidedGreenOp_of_lt (by omega : j < k + 1),
      neg_apply, neg_apply, map_neg, ← ContinuousLinearMap.comp_apply,
      step_comp_oneSidedEvolBack hj.le (hP_idem _) (hP_comm j) (hP_ker_isom j)
        (hP_evol_isom (k + 1) (j + 1) hj.le), sub_self, ite_eq_right hj.ne]
  · have hjk : j = k := by omega
    subst hjk
    rw [oneSidedGreenOp_of_le (le_refl _), oneSidedGreenOp_of_lt (Nat.lt_succ_self _),
      ContinuousLinearMap.comp_apply, oneSidedEvol_self, ContinuousLinearMap.id_apply,
      neg_apply, map_neg, ← ContinuousLinearMap.comp_apply,
      step_comp_oneSidedEvolBack (le_refl _) (hP_idem _) (hP_comm j)
        (hP_ker_isom j) (hP_evol_isom (j + 1) (j + 1) (le_refl _)),
      oneSidedEvolBack_self (hP_idem (j + 1)), sub_apply, ContinuousLinearMap.id_apply]
    simp
  · rw [oneSidedGreenOp_of_le (by omega : k + 1 ≤ j + 1),
      oneSidedGreenOp_of_le (by omega : k + 1 ≤ j),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      oneSidedEvol_succ_left A (by omega : k + 1 ≤ j), ContinuousLinearMap.comp_apply,
      sub_self, ite_eq_right hj.ne']

/-- **Lemma (`\label{Green}`)**: tight linear-in-`ν_n` exponential dichotomy bounds on
`oneSidedGreenOp A (oneSidedAdmProj ...)` for both `n ≤ m` and `m < n`. -/
theorem oneSided_norm_green_le [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ m n : ℕ, n ≤ m →
        ‖oneSidedGreenOp A (oneSidedAdmProj A hμ hν Z hZ β hAdmPos) m n‖ ≤
          C * (μ m / μ n) ^ (-β) * ν n) ∧
      (∀ m n : ℕ, m < n →
        ‖oneSidedGreenOp A (oneSidedAdmProj A hμ hν Z hZ β hAdmPos) m n‖ ≤
          C * (μ n / μ m) ^ (-β) * ν n) := by
  let P := oneSidedAdmProj A hμ hν Z hZ β hAdmPos
  let TPos := oneSidedAdmSolOp A hμ hν Z hZ β hAdmPos
  let TNeg := oneSidedAdmSolOp A hμ hν Z hZ (-β) hAdmNeg
  have hP_idem := oneSidedAdmProj_idem hμ hν hZ hβ hAdmPos hAdmNeg
  have hP_comm := oneSidedAdmProj_commute hμ hν hZ hβ hAdmPos hAdmNeg
  have hP_ker_isom := oneSided_isKerIsomorphism_unstable hμ hν hZ hβ hAdmPos hAdmNeg
  have hP_evol_isom := (oneSidedEvol_isKerIsomorphism_iff A P).mp hP_ker_isom
  have hP_ker := oneSidedAdmProj_ker hμ hν hZ hβ hAdmPos hAdmNeg
  obtain ⟨DP, _, hP_bd⟩ := oneSided_norm_admProj_le hμ hν hZ hAdmPos
  obtain ⟨CS, hCS, hS_bd⟩ := oneSided_norm_evol_stable_le hμ hν hZ hβ hAdmPos hAdmNeg
  have htail_pos : ∀ (k : ℕ) (v : X),
      ∃ Cg : ℝ, ∀ m : ℕ, (μ m) ^ β * ‖oneSidedGreenOp A P m (k + 1) v‖ ≤ Cg := fun k v ↦ by
    let M₁ : ℝ := CS * (μ (k + 1)) ^ β * ν (k + 1) * (DP * ν (k + 1) * ‖v‖)
    let M₀ : ℝ := ∑ j ∈ Finset.range (k + 1), (μ j) ^ β * ‖oneSidedGreenOp A P j (k + 1) v‖
    refine ⟨max M₁ M₀, fun m ↦ ?_⟩
    by_cases hm : k + 1 ≤ m
    · rw [oneSidedGreenOp_of_le hm, ContinuousLinearMap.comp_apply]
      have hS := hS_bd m (k + 1) hm (P (k + 1) v)
        (oneSidedAdmProj_mem_stable hμ hν hZ hβ hAdmPos (k + 1) v)
      have hPv : ‖P (k + 1) v‖ ≤ DP * ν (k + 1) * ‖v‖ :=
        ((P (k + 1)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hP_bd (k + 1)) (norm_nonneg v))
      have hpow : (μ m) ^ β * (μ m / μ (k + 1)) ^ (-β) = (μ (k + 1)) ^ β := by
        rw [Real.div_rpow (hμ.pos m).le (hμ.pos (k + 1)).le, Real.rpow_neg (hμ.pos m).le,
          Real.rpow_neg (hμ.pos (k + 1)).le]; field_simp
        exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ.pos m) β).ne'
      have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
      have hnr := Real.rpow_nonneg (div_pos (hμ.pos m) (hμ.pos (k + 1))).le (-β)
      have hCS0 := hCS.le
      calc (μ m) ^ β * ‖oneSidedEvol A m (k + 1) (P (k + 1) v)‖
          ≤ (μ m) ^ β * (CS * (μ m / μ (k + 1)) ^ (-β) * ν (k + 1) * (DP * ν (k + 1) * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (hS.trans (by gcongr)) (Real.rpow_nonneg (hμ.pos m).le _)
        _ ≤ max M₁ M₀ := by
            have heq : (μ m) ^ β * (CS * (μ m / μ (k + 1)) ^ (-β) * ν (k + 1) *
                (DP * ν (k + 1) * ‖v‖)) = M₁ := by
              linear_combination (CS * ν (k + 1) * (DP * ν (k + 1) * ‖v‖)) * hpow
            exact heq ▸ le_max_left _ _
    · exact (Finset.single_le_sum (f := fun j ↦ (μ j) ^ β * ‖oneSidedGreenOp A P j (k + 1) v‖)
        (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hμ.pos j).le _) (norm_nonneg _))
        (Finset.mem_range.mpr (not_le.mp hm))).trans (le_max_right _ _)
  have hgreen_zero_mem : ∀ (k : ℕ) (v : X), oneSidedGreenOp A P 0 (k + 1) v ∈ Z := fun k v ↦ by
    rw [oneSidedGreenOp_of_lt (Nat.zero_lt_succ k), neg_apply]
    have hker0 := oneSidedEvolBack_apply_mem_ker (Nat.zero_le _) (hP_idem _)
      (hP_evol_isom (k + 1) 0 (Nat.zero_le _)) v
    rw [hP_ker 0, oneSidedUnstableSubmodule_zero] at hker0; exact Z.neg_mem hker0
  have htail_neg : ∀ (k : ℕ) (v : X),
      ∃ Cg : ℝ, ∀ j : ℕ, (μ j) ^ (-β) * ‖oneSidedGreenOp A P j (k + 1) v‖ ≤ Cg := fun k v ↦ by
    obtain ⟨Cg, hCg⟩ := htail_pos k v; refine ⟨((μ 0) ^ (2 * β))⁻¹ * Cg, fun j ↦ ?_⟩
    have hμj := hμ.pos j
    have hμ2 := Real.rpow_le_rpow (hμ.pos 0).le (hμ.le_of_le (Nat.zero_le j))
      (by linarith : 0 ≤ 2 * β)
    have hsplit : (μ j) ^ (-β) = ((μ j) ^ (2 * β))⁻¹ * (μ j) ^ β := by
      rw [show (2 : ℝ) * β = β + β by ring, Real.rpow_add hμj, Real.rpow_neg hμj.le]; field_simp
    rw [hsplit, mul_assoc]
    exact mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos (hμ.pos 0) _) hμ2) (hCg j)
      (mul_nonneg (Real.rpow_nonneg hμj.le _) (norm_nonneg _))
      (inv_nonneg.mpr (Real.rpow_nonneg (hμ.pos 0).le _))
  have hsucc_pos : ∀ k m : ℕ,
      ‖oneSidedGreenOp A P m (k + 1)‖ ≤ ‖TPos‖ * (μ m / μ (k + 1)) ^ (-β) * ν (k + 1) := by
    intro k m; have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    have hnr := Real.rpow_nonneg (div_pos (hμ.pos m) (hμ.pos (k + 1))).le (-β)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hm_eq := admSolOp_single_eq_of_diff hμ hν hZ β hAdmPos (hgreen_zero_mem k v)
      (htail_pos k v) (green_diff_eq hP_idem hP_comm hP_ker_isom hP_evol_isom k v) m
    have hbd := admSolOp_single_norm_le hμ hν hZ β hAdmPos k m v
    rwa [hm_eq, rpow_div_flip (hμ.pos (k + 1)) (hμ.pos m)] at hbd
  have hsucc_neg : ∀ k m : ℕ,
      ‖oneSidedGreenOp A P m (k + 1)‖ ≤ ‖TNeg‖ * (μ (k + 1) / μ m) ^ (-β) * ν (k + 1) := by
    intro k m; have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    have hnr := Real.rpow_nonneg (div_pos (hμ.pos (k + 1)) (hμ.pos m)).le (-β)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hm_eq := admSolOp_single_eq_of_diff hμ hν hZ (-β) hAdmNeg (hgreen_zero_mem k v)
      (htail_neg k v) (green_diff_eq hP_idem hP_comm hP_ker_isom hP_evol_isom k v) m
    have hbd := admSolOp_single_norm_le hμ hν hZ (-β) hAdmNeg k m v
    rwa [hm_eq] at hbd
  let C₀ : ℝ := ‖TPos‖ * ‖A 0‖ * (ν 1 / ν 0) * (μ 0 / μ 1) ^ (-β)
  let C : ℝ := max (max (‖TPos‖ + 1) (‖TNeg‖ + 1)) (max (‖P 0‖ + 1) C₀)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖TPos‖ + 1)
    ((le_max_left _ _).trans (le_max_left _ _)), fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩
  · rcases n with _ | k
    · rcases m with _ | m'
      · rw [oneSidedGreenOp_of_le (le_refl 0), oneSidedEvol_self, ContinuousLinearMap.id_comp,
          div_self (hμ.pos 0).ne', Real.one_rpow, mul_one]
        have hP0 : ‖P 0‖ ≤ C := (show ‖P 0‖ ≤ max (‖P 0‖ + 1) C₀ by
          linarith [le_max_left (‖P 0‖ + 1) C₀]).trans (le_max_right _ _)
        simpa using mul_le_mul hP0 (hν 0) zero_le_one (by positivity)
      · have hG_eq : oneSidedGreenOp A P (m' + 1) 0 =
            (oneSidedGreenOp A P (m' + 1) 1).comp (A 0) := by
          rw [oneSidedGreenOp_of_le (Nat.zero_le _), oneSidedGreenOp_of_le (by omega : 1 ≤ m' + 1),
            ← oneSidedEvol_succ_right A (by omega : 1 ≤ m' + 1),
            ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hP_comm 0]
        have hν0 : 0 < ν 0 := lt_of_lt_of_le zero_lt_one (hν 0)
        have hsplit : ‖TPos‖ * (μ (m' + 1) / μ 1) ^ (-β) * ν 1 * ‖A 0‖ =
            C₀ * (μ (m' + 1) / μ 0) ^ (-β) * ν 0 := by
          rw [rpow_div_neg_split (hμ.pos (m' + 1)) (hμ.pos 1) (hμ.pos 0)]; dsimp [C₀]; field_simp
        have hC₀ : C₀ ≤ C := (le_max_right _ C₀).trans (le_max_right _ _)
        have hnr0 := Real.rpow_nonneg (div_pos (hμ.pos (m' + 1)) (hμ.pos 0)).le (-β)
        have hν0' := hν0.le
        exact (hG_eq ▸ ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_right (hsucc_pos 0 (m' + 1)) (norm_nonneg _)).trans
            (hsplit ▸ by gcongr))
    · have hTP : ‖TPos‖ ≤ C :=
        (show ‖TPos‖ ≤ ‖TPos‖ + 1 by linarith).trans ((le_max_left _ _).trans (le_max_left _ _))
      have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
      have hnr := Real.rpow_nonneg (div_pos (hμ.pos m) (hμ.pos (k + 1))).le (-β)
      exact (hsucc_pos k m).trans (by gcongr)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); subst hk
    have hTN : ‖TNeg‖ ≤ C :=
      (show ‖TNeg‖ ≤ ‖TNeg‖ + 1 by linarith).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hνk : 0 ≤ ν (k + 1) := by linarith [hν (k + 1)]
    have hnr := Real.rpow_nonneg (div_pos (hμ.pos (k + 1)) (hμ.pos m)).le (-β)
    exact (hsucc_neg k m).trans (by gcongr)

/-- **One-sided admissibility implies dichotomy** (`\label{theo: adm to dich}`): if there exist a
closed subspace `Z ⊆ X` and `β > 0` such that `(ℓ^1_{β, 0}, ℓ^∞_{β, Z})` and
`(ℓ^1_{-β, 0}, ℓ^∞_{-β, Z})` are both properly admissible for `x_{n+1} - A_n x_n = y_{n+1}`,
then `(A_n)_{n ∈ ℕ}` admits a one-sided `(μ, ν)`-dichotomy. -/
theorem oneSided_admissibility_to_dichotomy [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n) {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) {β : ℝ} (hβ : 0 < β)
    (hAdmPos : ∀ y : OneSidedLOneZero 𝕜 hμ hν β X, ∃! x : OneSidedLInftySub 𝕜 hμ β Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
        A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
    (hAdmNeg : ∀ y : OneSidedLOneZero 𝕜 hμ hν (-β) X, ∃! x : OneSidedLInftySub 𝕜 hμ (-β) Z,
      ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
        A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)) :
    AdmitsOneSidedMuNuDichotomy A μ ν := by
  let P := oneSidedAdmProj A hμ hν Z hZ β hAdmPos
  have hP_idem := oneSidedAdmProj_idem hμ hν hZ hβ hAdmPos hAdmNeg
  obtain ⟨DP, _, hP_bd⟩ := oneSided_norm_admProj_le hμ hν hZ hAdmPos
  obtain ⟨CG, hCG, hG_pos, hG_neg⟩ := oneSided_norm_green_le hμ hν hZ hβ hAdmPos hAdmNeg
  refine ⟨P, max CG (1 + DP), β,
    ⟨lt_of_lt_of_le hCG (le_max_left _ _), hβ, hP_idem,
      oneSidedAdmProj_commute hμ hν hZ hβ hAdmPos hAdmNeg,
      oneSided_isKerIsomorphism_unstable hμ hν hZ hβ hAdmPos hAdmNeg,
      fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩⟩
  · rw [← oneSidedGreenOp_of_le hnm]
    have hνn : 0 ≤ ν n := by linarith [hν n]
    have hnr := Real.rpow_nonneg (div_pos (hμ.pos m) (hμ.pos n)).le (-β)
    exact (hG_pos m n hnm).trans (by
      have hC : CG ≤ max CG (1 + DP) := le_max_left _ _; nlinarith [mul_nonneg hnr hνn])
  · rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [oneSidedEvolBack_self (hP_idem m), div_self (hμ.pos m).ne', Real.one_rpow, mul_one]
      have h1 := (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hP_bd m))
      have hνm := hν m; have hD : 1 + DP ≤ max CG (1 + DP) := le_max_right _ _
      exact h1.trans (by nlinarith)
    · have hνn : 0 ≤ ν n := by linarith [hν n]
      have hnr := Real.rpow_nonneg (div_pos (hμ.pos n) (hμ.pos m)).le (-β)
      rw [← norm_neg (oneSidedEvolBack A P m n), ← oneSidedGreenOp_of_lt hlt]
      exact (hG_neg m n hlt).trans (by
        have hC : CG ≤ max CG (1 + DP) := le_max_left _ _; nlinarith [mul_nonneg hnr hνn])

end AdmissibilityToDichotomy

/-! ### Section 2: Erratum 1 counterexample (`sup_m ‖P_m‖ ≤ D ν_n`) -/

section Erratum1Counterexample

private def ceMat (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  cont := by fun_prop

private lemma ceMat_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    (ceMat a₁ b₁ c₁ d₁).comp (ceMat a₂ b₂ c₂ d₂) =
      ceMat (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  rw [ContinuousLinearMap.ext_iff]; rintro ⟨x, y⟩; ext <;> simp [ceMat] <;> ring

private lemma ceMat_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    ceMat a₁ b₁ c₁ d₁ = ceMat a₂ b₂ c₂ d₂ := by subst ha hb hc hd; rfl

private lemma ceMat_norm_le (a b c d : ℝ) :
    ‖ceMat a b c d‖ ≤ max (|a| + |b|) (|c| + |d|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (by positivity) (le_max_left _ _))
    fun ⟨x, y⟩ ↦ ?_
  have hx : |x| ≤ ‖(x, y)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : |y| ≤ ‖(x, y)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hb (u v : ℝ) : |u * x + v * y| ≤ (|u| + |v|) * ‖(x, y)‖ := by
    calc |u * x + v * y| ≤ |u| * |x| + |v| * |y| := by
          simpa [abs_mul] using abs_add_le (u * x) (v * y)
      _ ≤ (|u| + |v|) * ‖(x, y)‖ := by nlinarith [abs_nonneg u, abs_nonneg v]
  rw [Prod.norm_def]; change max |a * x + b * y| |c * x + d * y| ≤ _
  exact max_le ((hb a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((hb c d).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private def ceQ (n : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ceMat 1 0 ((2 : ℝ) ^ n) 1
private def ceQInv (n : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ceMat 1 0 (-((2 : ℝ) ^ n)) 1
private def ceA (n : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ceQ (n + 1)).comp ((ceMat (1 / 8) 0 0 8).comp (ceQInv n))
private def ceP (n : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ceQ n).comp ((ceMat 1 0 0 0).comp (ceQInv n))

private lemma ceP_eq (n : ℕ) : ceP n = ceMat 1 0 ((2 : ℝ) ^ n) 0 := by
  simp only [ceP, ceQ, ceQInv, ceMat_comp]; exact ceMat_eq (by ring) (by ring) (by ring) (by ring)

private lemma ceEvol_eq {m n : ℕ} (hnm : n ≤ m) :
    oneSidedEvol ceA m n =
      (ceQ m).comp ((ceMat ((1 / 8 : ℝ) ^ (m - n)) 0 0 ((8 : ℝ) ^ (m - n))).comp (ceQInv n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero, oneSidedEvol_self, ceQ, ceQInv, ceMat_comp]
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨x, y⟩; simp [ceMat]
  | succ d ih =>
    have hnd := Nat.le_add_right n d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left ceA hnd, ih hnd]
    simp only [ceA, ceQ, ceQInv, Nat.add_sub_cancel_left, ceMat_comp,
      show n + d + 1 - n = d + 1 by omega]
    exact ceMat_eq (by ring) (by ring) (by rw [pow_succ]; ring) (by rw [pow_succ]; ring)

private lemma ceP_ker (n : ℕ) :
    LinearMap.ker (ceP n : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ) := by
  ext ⟨x, y⟩; change ceP n (x, y) = 0 ↔ x = 0; rw [ceP_eq n]; simp [ceMat, Prod.ext_iff]

private lemma ceP_idem (n : ℕ) : IsIdempotentElem (ceP n) := by
  rw [ceP_eq n, IsIdempotentElem, ContinuousLinearMap.mul_def, ceMat_comp]
  exact ceMat_eq (by ring) (by ring) (by ring) (by ring)

private lemma ceP_ker_isom (n : ℕ) : IsKerIsomorphism (ceA n) (ceP n) (ceP (n + 1)) := by
  let e : LinearMap.ker (ceP n : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≃L[ℝ]
      LinearMap.ker (ceP (n + 1) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    { toFun := fun v ↦ ⟨ceA n v.1, by
        have hv : v.1.1 = 0 := by simpa [ceP_ker n] using v.2
        rw [ceP_ker (n + 1), LinearMap.mem_ker]; change ((ceA n) (v.1.1, v.1.2)).1 = 0
        simp [ceA, ceQ, ceQInv, ceMat, hv]⟩
      invFun := fun w ↦ ⟨(0, w.1.2 / 8), by rw [ceP_ker n, LinearMap.mem_ker]; rfl⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (ceA n) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (ceA n) c u.1)
      left_inv := fun v ↦ by
        have hv : v.1.1 = 0 := by simpa [ceP_ker n] using v.2
        ext; · exact hv.symm
        change ((ceA n) (v.1.1, v.1.2)).2 / 8 = v.1.2; simp [ceA, ceQ, ceQInv, ceMat, hv]
      right_inv := fun w ↦ by
        have hw : w.1.1 = 0 := by simpa [ceP_ker (n + 1)] using w.2
        ext
        · change ((ceA n) (0, w.1.2 / 8)).1 = w.1.1; simp [ceA, ceQ, ceQInv, ceMat, hw]
        · change ((ceA n) (0, w.1.2 / 8)).2 = w.1.2; simp [ceA, ceQ, ceQInv, ceMat]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e, fun _ ↦ rfl⟩

private lemma ceDichotomy :
    HasOneSidedMuNuDichotomyWith ceA ceP (fun n : ℕ ↦ (2 : ℝ) ^ n)
      (fun n : ℕ ↦ (2 : ℝ) ^ n) 2 2 := by
  refine ⟨by norm_num, by norm_num, ceP_idem, fun n ↦ ?_, ceP_ker_isom,
    fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩
  · simp only [ceA, ceP_eq, ceQ, ceQInv, ceMat_comp]
    exact ceMat_eq (by ring) (by ring) (by ring) (by ring)
  · have hpow : (2 : ℝ) ^ m * (1 / 8 : ℝ) ^ (m - n) =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ^ (-2 : ℝ) := by
      rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ n * (2 : ℝ) ^ (m - n) by
        rw [← pow_add, Nat.add_sub_of_le hnm]]
      rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0),
        Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul, one_div, inv_pow,
        show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_assoc]
      congr 1; rw [show (2 : ℝ) ^ (3 * (m - n)) = (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ ((m - n) * 2) by
        rw [← pow_add]; congr 1; omega]; field_simp
    have h1 : |(1 / 8 : ℝ) ^ (m - n)| + |0| ≤
        (2 : ℝ) ^ n * ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ^ (-2 : ℝ) := by
      rw [abs_zero, add_zero, abs_of_nonneg (by positivity), ← hpow]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : |(2 : ℝ) ^ m * (1 / 8 : ℝ) ^ (m - n)| + |0| ≤
        (2 : ℝ) ^ n * ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ^ (-2 : ℝ) := by
      rw [abs_zero, add_zero, abs_of_nonneg (by positivity), hpow]
    rw [ceEvol_eq hnm, ceP_eq n]
    have hcomp : ((ceQ m).comp ((ceMat ((1 / 8 : ℝ) ^ (m - n)) 0 0 ((8 : ℝ) ^ (m - n))).comp
        (ceQInv n))).comp (ceMat 1 0 ((2 : ℝ) ^ n) 0) =
        ceMat ((1 / 8 : ℝ) ^ (m - n)) 0 ((2 : ℝ) ^ m * (1 / 8 : ℝ) ^ (m - n)) 0 := by
      simp only [ceQ, ceQInv, ceMat_comp]; exact ceMat_eq (by ring) (by ring) (by ring) (by ring)
    rw [hcomp]
    exact (ceMat_norm_le _ _ _ _).trans ((max_le h1 h2).trans (by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ^ (-2 : ℝ) by
        positivity]))
  · let B := (ceQ m).comp ((ceMat 0 0 0 ((1 / 8 : ℝ) ^ (n - m))).comp (ceQInv n))
    have hB_eq : oneSidedEvolBack ceA ceP m n = B := by
      symm; refine eq_oneSidedEvolBack_of_comp hmn (ceP_idem n)
        ((oneSidedEvol_isKerIsomorphism_iff ceA ceP).mp ceP_ker_isom n m hmn) (fun ⟨x1, x2⟩ ↦ ?_) ?_
      · rw [ceP_ker m, LinearMap.mem_ker]; change (B (x1, x2)).1 = 0; simp [B, ceQ, ceQInv, ceMat]
      · have hmul : (8 : ℝ) ^ (n - m) * (1 / 8 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; norm_num
        have hinv : (ceQInv m).comp (ceQ m) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
          rw [ContinuousLinearMap.ext_iff]; rintro ⟨x, y⟩; simp [ceQInv, ceQ, ceMat]
        have hmid : (ceMat ((1 / 8 : ℝ) ^ (n - m)) 0 0 ((8 : ℝ) ^ (n - m))).comp
            (ceMat 0 0 0 ((1 / 8 : ℝ) ^ (n - m))) = ceMat 0 0 0 1 := by
          simp only [ceMat_comp]
          exact ceMat_eq (by ring) (by ring) (by ring) (by linear_combination hmul)
        have h1 : (oneSidedEvol ceA n m).comp B = ceMat 0 0 (-((2 : ℝ) ^ n)) 1 := by
          rw [ceEvol_eq hmn]; dsimp only [B]; simp only [ContinuousLinearMap.comp_assoc]
          rw [← ContinuousLinearMap.comp_assoc (ceQInv m) (ceQ m), hinv,
            ContinuousLinearMap.id_comp,
            ← ContinuousLinearMap.comp_assoc (ceMat _ _ _ _) _ (ceQInv n), hmid]
          simp only [ceQ, ceQInv, ceMat_comp]
          exact ceMat_eq (by ring) (by ring) (by ring) (by ring)
        have h2 : ContinuousLinearMap.id ℝ (ℝ × ℝ) - ceP n = ceMat 0 0 (-((2 : ℝ) ^ n)) 1 := by
          rw [ContinuousLinearMap.ext_iff]; rintro ⟨x, y⟩; simp [ceP_eq n, ceMat]; ring
        rw [h1, h2]
    have hB_mat : B =
        ceMat 0 0 (-((2 : ℝ) ^ n) * (1 / 8 : ℝ) ^ (n - m)) ((1 / 8 : ℝ) ^ (n - m)) := by
      simp only [B, ceQ, ceQInv, ceMat_comp]; exact ceMat_eq (by ring) (by ring) (by ring) (by ring)
    have hpow : (1 / 8 : ℝ) ^ (n - m) ≤ ((2 : ℝ) ^ n / (2 : ℝ) ^ m) ^ (-2 : ℝ) := by
      rw [show (2 : ℝ) ^ n / (2 : ℝ) ^ m = (2 : ℝ) ^ (n - m) by
        rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) by
          rw [← pow_add, Nat.add_sub_of_le hmn], mul_div_cancel_left₀ _ (by positivity)],
        Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul, one_div, inv_pow,
        show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hle1 : |(0 : ℝ)| + |0| ≤ 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / (2 : ℝ) ^ m) ^ (-2 : ℝ) := by
      simp only [abs_zero, add_zero]; positivity
    have hle2 : |-((2 : ℝ) ^ n) * (1 / 8 : ℝ) ^ (n - m)| + |(1 / 8 : ℝ) ^ (n - m)| ≤
        2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / (2 : ℝ) ^ m) ^ (-2 : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h2n1 : (2 : ℝ) ^ n + 1 ≤ 2 * (2 : ℝ) ^ n := by
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
      calc (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ (n - m) + (1 / 8 : ℝ) ^ (n - m)
          = ((2 : ℝ) ^ n + 1) * (1 / 8 : ℝ) ^ (n - m) := by ring
        _ ≤ 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / (2 : ℝ) ^ m) ^ (-2 : ℝ) := by
            simpa [mul_assoc] using mul_le_mul h2n1 hpow (by positivity) (by positivity)
    rw [hB_eq, hB_mat]; exact (ceMat_norm_le _ _ _ _).trans (max_le hle1 hle2)

/-- **Erratum 1 counterexample**: the source paper's `\label{lem: projections are bounded}`
(`probound`) claims `sup_m ‖P_m‖ ≤ D ν_n` for all `n`. Even when all hypotheses of
`\label{theo: adm to dich}` hold on `X = ℝ × ℝ` with `μ_n = ν_n = 2^n`, `Z = ker fst`, and
`β = 1/2`, the constructed admissibility projections satisfy `‖P_m‖ ≥ 2^m`, refuting any bound
independent of `m`. -/
theorem not_sup_norm_admProj_le_nu_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (A : ℕ → X →L[ℝ] X) (μ ν : ℕ → ℝ) (hμ : IsOneSidedGrowthRate μ)
      (hν : ∀ n : ℕ, 1 ≤ ν n) (Z : Submodule ℝ X) (hZ : IsClosed (Z : Set X))
      (β : ℝ) (_ : 0 < β)
      (hAdmPos : ∀ y : OneSidedLOneZero ℝ hμ hν β X, ∃! x : OneSidedLInftySub ℝ hμ β Z,
        ∀ n : ℕ, (x : OneSidedLInfty hμ β X) (n + 1) -
          A n ((x : OneSidedLInfty hμ β X) n) = (y : OneSidedLOne hμ hν β X) (n + 1))
      (_ : ∀ y : OneSidedLOneZero ℝ hμ hν (-β) X, ∃! x : OneSidedLInftySub ℝ hμ (-β) Z,
        ∀ n : ℕ, (x : OneSidedLInfty hμ (-β) X) (n + 1) -
          A n ((x : OneSidedLInfty hμ (-β) X) n) = (y : OneSidedLOne hμ hν (-β) X) (n + 1)),
      ¬ ∃ D : ℝ, 0 < D ∧ ∀ m n : ℕ, ‖oneSidedAdmProj A hμ hν Z hZ β hAdmPos m‖ ≤ D * ν n := by
  let μ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n; let ν : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hμ : IsOneSidedGrowthRate μ := ⟨fun _ ↦ by positivity,
    fun _ _ h ↦ pow_lt_pow_right₀ (by norm_num) h, tendsto_pow_atTop_atTop_of_one_lt (by norm_num)⟩
  have hν : ∀ n : ℕ, 1 ≤ ν n := fun n ↦ one_le_pow₀ (by norm_num)
  let Z : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ)
  have hZ : IsClosed (Z : Set (ℝ × ℝ)) := ContinuousLinearMap.isClosed_ker _
  have hGrowth : BddAbove (Set.range fun n : ℕ ↦ (μ n) ^ (-1 : ℝ) * ν n) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; simp [μ, ν, Real.rpow_neg_one]⟩
  have hAdm : ∀ γ : ℝ, -(2 - (1 : ℝ)) < γ → γ < 2 →
      ∀ y : OneSidedLOneZero ℝ hμ hν γ (ℝ × ℝ), ∃! x : OneSidedLInftySub ℝ hμ γ Z, ∀ n : ℕ,
        (x : OneSidedLInfty hμ γ (ℝ × ℝ)) (n + 1) -
          ceA n ((x : OneSidedLInfty hμ γ (ℝ × ℝ)) n) =
          (y : OneSidedLOne hμ hν γ (ℝ × ℝ)) (n + 1) := fun γ h1 h2 ↦ by
    dsimp only [Z]; rw [← ceP_ker 0]
    exact oneSided_from_dichotomy_to_admissibility hμ hν ceDichotomy
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) hGrowth h1 h2
  have hAdmPos := hAdm (1 / 2) (by norm_num) (by norm_num)
  have hAdmNeg := hAdm (-(1 / 2)) (by norm_num) (by norm_num)
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, ceA, μ, ν, hμ, hν, Z, hZ,
    1 / 2, by norm_num, hAdmPos, hAdmNeg, ?_⟩
  rintro ⟨D, _, hD⟩; let PAdm := oneSidedAdmProj ceA hμ hν Z hZ (1 / 2) hAdmPos
  have hm_ge : ∀ m : ℕ, (2 : ℝ) ^ m ≤ ‖PAdm m‖ := fun m ↦ by
    have hS : ((1 : ℝ), (2 : ℝ) ^ m) ∈ oneSidedStableSubmodule (𝕜 := ℝ) ceA m := by
      refine (mem_oneSidedStableSubmodule_iff_exists ceA m _).mpr ⟨(2 : ℝ) ^ m, fun k hk ↦ ?_⟩
      rw [ceEvol_eq hk]
      have hev : (ceQ k).comp ((ceMat ((1 / 8 : ℝ) ^ (k - m)) 0 0 ((8 : ℝ) ^ (k - m))).comp
          (ceQInv m)) (1, (2 : ℝ) ^ m) =
          ((1 / 8 : ℝ) ^ (k - m), (2 : ℝ) ^ k * (1 / 8 : ℝ) ^ (k - m)) := by
        simp [ceQ, ceQInv, ceMat]
      rw [hev, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      refine max_le ((pow_le_one₀ (by positivity) (by norm_num)).trans (one_le_pow₀ (by norm_num)))
        ?_
      rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) by
        rw [← pow_add, Nat.add_sub_of_le hk], mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [one_div, inv_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact mul_inv_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have hU : ((0 : ℝ), (2 : ℝ) ^ m) ∈ oneSidedUnstableSubmodule (𝕜 := ℝ) ceA Z m := by
      refine (mem_oneSidedUnstableSubmodule_iff ceA Z m _).mpr
        ⟨((0 : ℝ), (2 : ℝ) ^ m / (8 : ℝ) ^ m), by simp [Z, LinearMap.mem_ker], ?_⟩
      rw [ceEvol_eq (Nat.zero_le m)]
      have hval : (ceQ m).comp ((ceMat ((1 / 8 : ℝ) ^ (m - 0)) 0 0 ((8 : ℝ) ^ (m - 0))).comp
          (ceQInv 0)) ((0 : ℝ), (2 : ℝ) ^ m / (8 : ℝ) ^ m) =
          ((0 : ℝ), (8 : ℝ) ^ m * ((2 : ℝ) ^ m / (8 : ℝ) ^ m)) := by simp [ceQ, ceQInv, ceMat]
      rw [hval, mul_div_cancel₀ _ (by positivity : (8 : ℝ) ^ m ≠ 0)]
    have hP_S : PAdm m ((1 : ℝ), (2 : ℝ) ^ m) = ((1 : ℝ), (2 : ℝ) ^ m) :=
      oneSidedAdmProj_eq_self_of_mem_stable hμ hν hZ (by norm_num) hAdmPos hAdmNeg hS
    have hP_U : PAdm m ((0 : ℝ), (2 : ℝ) ^ m) = 0 :=
      oneSidedAdmProj_eq_zero_of_mem_unstable hμ hν hZ (by norm_num) hAdmPos hAdmNeg hU
    have hP_e1 : PAdm m (1, 0) = (1, (2 : ℝ) ^ m) := by
      rw [show ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (2 : ℝ) ^ m) - ((0 : ℝ), (2 : ℝ) ^ m) by ext <;> simp,
        map_sub, hP_S, hP_U, sub_zero]
    have hle := (PAdm m).le_opNorm ((1 : ℝ), (0 : ℝ))
    rw [hP_e1, show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (by positivity)] at hle
    exact (le_max_right _ _).trans hle
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  have hbd := hD m 0; simp only [ν, pow_zero, mul_one] at hbd; linarith [hm_ge m]

end Erratum1Counterexample

end Papers.arxiv_2406_04126
