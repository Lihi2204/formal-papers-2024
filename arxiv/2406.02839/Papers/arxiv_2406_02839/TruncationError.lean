

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Beom Kwon, Arun Prakash, "Scalar
   auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
   for nonlinear structural dynamics", arXiv:2406.02839, https://arxiv.org/abs/2406.02839, DOI:
   https://doi.org/10.1002/nme.7660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02839.BdfTruncation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local Truncation Error Analysis of IMEX-BDF$k$-SAV Time Integration Schemes

SAV ratio asymptotic expansions, disproof of the paper's intermediate reciprocal sign typo, and
preservation of `k`-th order displacement and velocity local truncation errors for the
IMEX-BDF$k$-SAV schemes in linear structural dynamics for Kwon and Prakash (2024), *Scalar
auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes for
nonlinear structural dynamics* (`ch-4thObjective-2SAV.tex`,
Subsection 2.5).

## Main declarations

* **IMEX-BDF$k$-SAV step ratio, scaling, and local truncation error definitions**:
  `Papers.arxiv_2406_02839.imexStepSavRatio`, `Papers.arxiv_2406_02839.imexStepSavScale`,
  `Papers.arxiv_2406_02839.imexBdfSavDispLTE`, `Papers.arxiv_2406_02839.imexBdfSavVelLTE`,
  `Papers.arxiv_2406_02839.imexBdfSavDispLTE_eq`,
  `Papers.arxiv_2406_02839.imexBdfSavVelLTE_eq`.
* **SAV ratio asymptotics, sign-typo disproof, and IMEX-BDF$k$-SAV LTE preservation**:
  `Papers.arxiv_2406_02839.imexStepSavRatio_eq_doubled`,
  `Papers.arxiv_2406_02839.isBigO_energy_dissipation_taylor`,
  `Papers.arxiv_2406_02839.isBigO_imexStepSavRatio_denom_sub_exact`,
  `Papers.arxiv_2406_02839.isBigO_one_sub_imexStepSavRatio`,
  `Papers.arxiv_2406_02839.isBigO_imexStepSavRatio_sub_quad`,
  `Papers.arxiv_2406_02839.not_forall_isBigO_imexStepSavRatio_paper_sign`,
  `Papers.arxiv_2406_02839.isBigO_one_sub_imexStepSavScale`,
  `Papers.arxiv_2406_02839.isBigO_imexBdfSavDispLTE_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_imexBdfSavVelLTE_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_imexBdfSavDispLTE`,
  `Papers.arxiv_2406_02839.isBigO_imexBdfSavVelLTE`.

## Source correspondence

* `ch-4thObjective-2SAV.tex`:
  - `\label{subsec:4th23}` and `\label{eqn:4thSAV_thetaL}`:
    `imexStepSavRatio`, `imexStepSavRatio_def`, `imexStepSavScale`, `imexStepSavScale_def`,
    `imexBdfSavDispLTE`, `imexBdfSavDispLTE_def`, `imexBdfSavDispLTE_eq`, `imexBdfSavVelLTE`,
    `imexBdfSavVelLTE_def`, `imexBdfSavVelLTE_eq`.
  - `\label{eqn:4thXi1}`: `imexStepSavRatio_eq_doubled`.
  - `\label{eqn:4thXi2}`: `isBigO_imexStepSavRatio_denom_sub_exact`.
  - `\label{eqn:4thTaylorEnergy}`: `isBigO_energy_dissipation_taylor`.
  - `\label{eqn:4thXiFinal}`: `isBigO_one_sub_imexStepSavRatio`,
    `isBigO_imexStepSavRatio_sub_quad`, `not_forall_isBigO_imexStepSavRatio_paper_sign`.
  - `\label{eqn:4thUpsilonLTE}`: `isBigO_one_sub_imexStepSavScale`,
    `isBigO_imexBdfSavDispLTE_sub_lead`, `isBigO_imexBdfSavVelLTE_sub_lead`,
    `isBigO_imexBdfSavDispLTE`, `isBigO_imexBdfSavVelLTE`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02839

/-! ### 1. Step-Level SAV Ratio, Scaling, and IMEX-BDF$k$-SAV LTE Definitions -/

/-- Step-level SAV ratio `Ξ_{n+1}` in linear structural dynamics (`fNL = 0`) advancing one step
from exact history and exact SAV scalar `Φ(t)` at time `t`. -/
noncomputable def imexStepSavRatio {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) : ℝ :=
  let uIM := imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
    (exactHistory u t Δt k) (exactHistory v t Δt k)
  let vIM := imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
    (exactHistory u t Δt k) (exactHistory v t Δt k)
  savRatio M K ψ uIM vIM
    (savNext M C K 0 (fExt (t + Δt)) ψ Δt uIM vIM (savScalar M K ψ (u t) (v t)))

/-- Definitional unfolding of `imexStepSavRatio`. -/
lemma imexStepSavRatio_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    imexStepSavRatio M C K fExt u v ψ k t Δt =
      let uIM := imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
        (exactHistory u t Δt k) (exactHistory v t Δt k)
      let vIM := imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
        (exactHistory u t Δt k) (exactHistory v t Δt k)
      savRatio M K ψ uIM vIM
        (savNext M C K 0 (fExt (t + Δt)) ψ Δt uIM vIM (savScalar M K ψ (u t) (v t))) := rfl

/-- Step-level SAV stabilization factor `Υ^{(k)}_{n+1} = savScale k Ξ_{n+1}` in linear structural
dynamics (`fNL = 0`) starting from exact history at time `t`. -/
noncomputable def imexStepSavScale {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) : ℝ :=
  savScale k (imexStepSavRatio M C K fExt u v ψ k t Δt)

/-- Definitional unfolding of `imexStepSavScale`. -/
lemma imexStepSavScale_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    imexStepSavScale M C K fExt u v ψ k t Δt =
      savScale k (imexStepSavRatio M C K fExt u v ψ k t Δt) := rfl

/-- IMEX-BDF`k`-SAV displacement local truncation error `τ_u = u_{n+1} - u(t + Δt)` in linear
structural dynamics (`fNL = 0`) starting from exact history and exact SAV scalar at time `t`. -/
noncomputable def imexBdfSavDispLTE {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (imexBdfSavStep M C K 0 (fExt (t + Δt)) ψ Δt k
    (exactHistory u t Δt k) (exactHistory v t Δt k) (savScalar M K ψ (u t) (v t))).1 -
    u (t + Δt)

/-- Definitional unfolding of `imexBdfSavDispLTE`. -/
lemma imexBdfSavDispLTE_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    imexBdfSavDispLTE M C K fExt u v ψ k t Δt =
      (imexBdfSavStep M C K 0 (fExt (t + Δt)) ψ Δt k
        (exactHistory u t Δt k) (exactHistory v t Δt k) (savScalar M K ψ (u t) (v t))).1 -
        u (t + Δt) := rfl

/-- IMEX-BDF`k`-SAV velocity local truncation error `τ_v = v_{n+1} - v(t + Δt)` in linear
structural dynamics (`fNL = 0`) starting from exact history and exact SAV scalar at time `t`. -/
noncomputable def imexBdfSavVelLTE {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (imexBdfSavStep M C K 0 (fExt (t + Δt)) ψ Δt k
    (exactHistory u t Δt k) (exactHistory v t Δt k) (savScalar M K ψ (u t) (v t))).2.1 -
    v (t + Δt)

/-- Definitional unfolding of `imexBdfSavVelLTE`. -/
lemma imexBdfSavVelLTE_def {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    imexBdfSavVelLTE M C K fExt u v ψ k t Δt =
      (imexBdfSavStep M C K 0 (fExt (t + Δt)) ψ Δt k
        (exactHistory u t Δt k) (exactHistory v t Δt k) (savScalar M K ψ (u t) (v t))).2.1 -
        v (t + Δt) := rfl

/-- Decomposition of `imexBdfSavDispLTE` into the underlying BDF`k` displacement LTE minus the SAV
scaling perturbation `(1 - Υ^{(k)}_{n+1}) • u_{n+1}^{IM}`. -/
lemma imexBdfSavDispLTE_eq {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    imexBdfSavDispLTE M C K fExt u v ψ k t Δt =
      bdfDispLTE M C K fExt u v k t Δt -
        (1 - imexStepSavScale M C K fExt u v ψ k t Δt) •
          imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
            (exactHistory u t Δt k) (exactHistory v t Δt k) := by
  rw [imexBdfSavDispLTE_def, imexBdfSavStep_fst, bdfDispLTE_def, imexStepSavScale_def,
    imexStepSavRatio_def, sub_smul, one_smul]
  abel

/-- Decomposition of `imexBdfSavVelLTE` into the underlying BDF`k` velocity LTE minus the SAV
scaling perturbation `(1 - Υ^{(k)}_{n+1}) • v_{n+1}^{IM}`. -/
lemma imexBdfSavVelLTE_eq {d : ℕ} (M C K : Matrix (Fin d) (Fin d) ℝ)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ) (k : ℕ) (t Δt : ℝ) :
    imexBdfSavVelLTE M C K fExt u v ψ k t Δt =
      bdfVelLTE M C K fExt u v k t Δt -
        (1 - imexStepSavScale M C K fExt u v ψ k t Δt) •
          imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
            (exactHistory u t Δt k) (exactHistory v t Δt k) := by
  rw [imexBdfSavVelLTE_def, imexBdfSavStep_snd_fst, bdfVelLTE_def, imexStepSavScale_def,
    imexStepSavRatio_def, sub_smul, one_smul]
  abel

/-! ### 2. SAV Ratio Asymptotics, Sign-Typo Disproof, and IMEX-BDF$k$-SAV LTE Preservation -/

private lemma solution_relations {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)}
    (hODE : IsStructuralSolution M C K 0 fExt u v a) :
    v = deriv u ∧ a = deriv v ∧
      ∀ s, fExt s = Matrix.toEuclideanLin M (a s) + Matrix.toEuclideanLin C (v s) +
        Matrix.toEuclideanLin K (u s) := by
  rw [isStructuralSolution_iff] at hODE
  refine ⟨funext fun s ↦ ((satisfiesStructuralODEAt_iff ..).mp (hODE s)).1.deriv.symm,
    funext fun s ↦ ((satisfiesStructuralODEAt_iff ..).mp (hODE s)).2.1.deriv.symm, fun s ↦ ?_⟩
  have heq := ((satisfiesStructuralODEAt_iff ..).mp (hODE s)).2.2
  simp only [Pi.zero_apply, add_zero] at heq
  exact heq.symm

private lemma isBigO_pow_le_Ioi_sav {m n : ℕ} (hmn : m ≤ n) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ Δt ^ n) (fun Δt : ℝ ↦ Δt ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have h1 : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds zero_lt_one
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with Δt hpos hlt
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hpos n),
    abs_of_pos (pow_pos hpos m)]
  exact pow_le_pow_of_le_one hpos.le (le_of_lt hlt) hmn

/-- Exact doubled quadratic-form expression for `imexStepSavRatio` when `M` and `K` are positive
semi-definite and `0 < ψ`. -/
theorem imexStepSavRatio_eq_doubled {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (C : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (hK : K.PosSemidef)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) {ψ : ℝ} (hψ : 0 < ψ) (k : ℕ) (t Δt : ℝ) :
    let uIM := imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    let vIM := imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    imexStepSavRatio M C K fExt u v ψ k t Δt =
      (inner ℝ (v t) (Matrix.toEuclideanLin M (v t)) +
          inner ℝ (u t) (Matrix.toEuclideanLin K (u t)) + 2 * ψ) /
        (inner ℝ vIM (Matrix.toEuclideanLin M vIM) +
          inner ℝ uIM (Matrix.toEuclideanLin K uIM) + 2 * ψ +
          2 * Δt * inner ℝ vIM (Matrix.toEuclideanLin C vIM - fExt (t + Δt))) := by
  intro uIM vIM
  have hden_pos : 0 < pseudoEnergy M K uIM vIM + ψ := by
    rw [← savScalar_def]; exact savScalar_pos hM hK hψ uIM vIM
  rw [imexStepSavRatio_def, savRatio_savNext M C K 0 (fExt (t + Δt)) ψ Δt uIM vIM
    (savScalar M K ψ (u t) (v t)) hden_pos.ne']
  have h2 :
      savScalar M K ψ (u t) (v t) /
          (pseudoEnergy M K uIM vIM + ψ + Δt * savTheta C 0 (fExt (t + Δt)) uIM vIM) =
        (2 * savScalar M K ψ (u t) (v t)) /
          (2 * (pseudoEnergy M K uIM vIM + ψ + Δt * savTheta C 0 (fExt (t + Δt)) uIM vIM)) :=
    (mul_div_mul_left _ _ two_ne_zero).symm
  rw [h2, savScalar_def, savTheta_zero_fNL]
  have hn : 2 * (pseudoEnergy M K (u t) (v t) + ψ) =
      2 * pseudoEnergy M K (u t) (v t) + 2 * ψ := by ring
  have hd : 2 * (pseudoEnergy M K uIM vIM + ψ +
        Δt * inner ℝ vIM (Matrix.toEuclideanLin C vIM - fExt (t + Δt))) =
      2 * pseudoEnergy M K uIM vIM + 2 * ψ +
        2 * Δt * inner ℝ vIM (Matrix.toEuclideanLin C vIM - fExt (t + Δt)) := by ring
  rw [hn, hd, two_mul_pseudoEnergy M K (u t) (v t), two_mul_pseudoEnergy M K uIM vIM]

private lemma contDiff_savTheta_of_solution {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)}
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (4 : ℕ) u) :
    ContDiff ℝ (2 : ℕ) (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) := by
  obtain ⟨hv_eq, ha_eq, hf_eq⟩ := solution_relations hODE
  have hv3 : ContDiff ℝ (3 : ℕ) v := by rw [hv_eq]; exact hu.deriv'
  have ha2 : ContDiff ℝ (2 : ℕ) a := by rw [ha_eq]; exact hv3.deriv'
  have hv2 : ContDiff ℝ (2 : ℕ) v := hv3.of_le (by norm_cast)
  have hu2 : ContDiff ℝ (2 : ℕ) u := hu.of_le (by norm_cast)
  have hf2 : ContDiff ℝ (2 : ℕ) fExt := by
    rw [funext hf_eq]
    exact (((Matrix.toEuclideanLin M).toContinuousLinearMap.contDiff.comp ha2).add
      ((Matrix.toEuclideanLin C).toContinuousLinearMap.contDiff.comp hv2)).add
      ((Matrix.toEuclideanLin K).toContinuousLinearMap.contDiff.comp hu2)
  have hrhs : ContDiff ℝ (2 : ℕ) (fun s ↦ Matrix.toEuclideanLin C (v s) - fExt s) :=
    ((Matrix.toEuclideanLin C).toContinuousLinearMap.contDiff.comp hv2).sub hf2
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj
  have heq : (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) =
      fun s ↦ ∑ i : Fin d, proj i (v s) * proj i (Matrix.toEuclideanLin C (v s) - fExt s) := by
    ext s
    rw [savTheta_zero_fNL, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [proj, mul_comm]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((proj i).contDiff.comp hv2).mul ((proj i).contDiff.comp hrhs)

private lemma exists_lipschitz_on_unit_ball {g : ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) (t : ℝ) :
    ∃ L ≥ 0, ∀ z ∈ Set.Icc (t - 1) (t + 1), |g z - g t| ≤ L * |z - t| := by
  have hne : (Set.Icc (t - 1) (t + 1)).Nonempty := ⟨t, by linarith, by linarith⟩
  obtain ⟨ym, _, hym⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hg.continuous_deriv le_rfl).norm.continuousOn
  let L := ‖deriv g ym‖
  refine ⟨L, norm_nonneg _, fun z hz ↦ ?_⟩
  have ht_mem : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hdiff : ∀ y ∈ Set.Icc (t - 1) (t + 1), DifferentiableAt ℝ g y :=
    fun y _ ↦ hg.differentiable one_ne_zero y
  have hconv : Convex ℝ (Set.Icc (t - 1) (t + 1)) := convex_Icc (t - 1) (t + 1)
  have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiff
    (fun y hy ↦ hym hy) ht_mem hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- Second-order Taylor expansion of the combined pseudo-energy and dissipation power functional
`2 Ψ(t + Δt) + 2 Δt Θ(t + Δt)` along a `C^4` linear structural dynamics solution. -/
theorem isBigO_energy_dissipation_taylor {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)}
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (4 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhds 0)
      (fun Δt ↦ 2 * pseudoEnergy M K (u (t + Δt)) (v (t + Δt)) +
        2 * Δt * savTheta C 0 (fExt (t + Δt)) (u (t + Δt)) (v (t + Δt)) -
        (2 * pseudoEnergy M K (u t) (v t) +
          deriv (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) t * Δt ^ 2))
      (fun Δt ↦ Δt ^ 3) := by
  let θ : ℝ → ℝ := fun s ↦ savTheta C 0 (fExt s) (u s) (v s)
  have hθ2 : ContDiff ℝ (2 : ℕ) θ := contDiff_savTheta_of_solution hODE hu
  have hθ_diff : Differentiable ℝ θ := hθ2.differentiable (by norm_cast)
  obtain ⟨L, _, hL⟩ := exists_lipschitz_on_unit_ball hθ2.deriv' t
  let G : ℝ → ℝ := fun s ↦
    2 * pseudoEnergy M K (u s) (v s) + 2 * (s - t) * θ s -
      (2 * pseudoEnergy M K (u t) (v t) + deriv θ t * (s - t) ^ 2)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (2 * (s - t) * (deriv θ s - deriv θ t)) s := by
    intro s
    have hE := (hasDerivAt_pseudoEnergy hM hK ((isStructuralSolution_iff ..).mp hODE s)).const_mul 2
    have hlin : HasDerivAt (fun r ↦ 2 * (r - t)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul 2
    have hmul : HasDerivAt (fun r ↦ 2 * (r - t) * θ r)
        (2 * θ s + 2 * (s - t) * deriv θ s) s :=
      hlin.mul (hθ_diff s).hasDerivAt
    have hquad : HasDerivAt (fun r ↦ 2 * pseudoEnergy M K (u t) (v t) + deriv θ t * (r - t) ^ 2)
        (deriv θ t * (2 * (s - t))) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - t) 1 s := (hasDerivAt_id' s).sub_const t
      have hp : HasDerivAt (fun r ↦ (r - t) ^ 2) (2 * (s - t)) s :=
        ((hsub.mul hsub).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ (sq (r - t)))).congr_deriv (by ring)
      exact ((hp.const_mul (deriv θ t)).const_add
        (2 * pseudoEnergy M K (u t) (v t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine ((hE.add hmul).sub hquad).congr_deriv ?_
    dsimp [θ]; ring
  refine Asymptotics.IsBigO.of_bound (2 * L) ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with Δt hΔt
  have ht_Icc : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hs_Icc : t + Δt ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith [hΔt.1], by linarith [hΔt.2]⟩
  let seg := Set.Icc (min t (t + Δt)) (max t (t + Δt))
  have hseg_sub : seg ⊆ Set.Icc (t - 1) (t + 1) :=
    Set.Icc_subset_Icc (le_min ht_Icc.1 hs_Icc.1) (max_le ht_Icc.2 hs_Icc.2)
  have hbound : ∀ z ∈ seg, ‖2 * (z - t) * (deriv θ z - deriv θ t)‖ ≤ 2 * L * |Δt| ^ 2 := by
    intro z hz
    have hzt : |z - t| ≤ |Δt| := by
      rcases hz with ⟨hz1, hz2⟩
      rcases le_total 0 Δt with hle | hle
      · rw [min_eq_left (by linarith)] at hz1; rw [max_eq_right (by linarith)] at hz2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hle]; linarith
      · rw [min_eq_right (by linarith)] at hz1; rw [max_eq_left (by linarith)] at hz2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos hle]; linarith
    have hd_lip := hL z (hseg_sub hz)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |z - t| * |deriv θ z - deriv θ t| ≤ 2 * |Δt| * (L * |z - t|) := by gcongr
      _ ≤ 2 * |Δt| * (L * |Δt|) := by gcongr
      _ = 2 * L * |Δt| ^ 2 := by ring
  have hconv : Convex ℝ (Set.Icc (min t (t + Δt)) (max t (t + Δt))) :=
    convex_Icc (min t (t + Δt)) (max t (t + Δt))
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (fun z _ ↦ (hG_deriv z).hasDerivWithinAt) hbound
    ⟨min_le_left t (t + Δt), le_max_left t (t + Δt)⟩
    ⟨min_le_right t (t + Δt), le_max_right t (t + Δt)⟩
  have hGt : G t = 0 := by simp [G]
  have hGs : G (t + Δt) =
      2 * pseudoEnergy M K (u (t + Δt)) (v (t + Δt)) +
        2 * Δt * savTheta C 0 (fExt (t + Δt)) (u (t + Δt)) (v (t + Δt)) -
        (2 * pseudoEnergy M K (u t) (v t) + deriv θ t * Δt ^ 2) := by
    dsimp [G, θ]; ring
  rw [hGt, sub_zero, hGs, add_sub_cancel_left, Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]; ring

private lemma isBigO_continuousAt_shift {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {t : ℝ} (hf : ContinuousAt f t) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun Δt ↦ f (t + Δt)) (fun _ ↦ (1 : ℝ)) := by
  have hshift : ContinuousAt (fun Δt : ℝ ↦ t + Δt) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hcomp : ContinuousAt (fun Δt ↦ ‖f (t + Δt)‖) 0 :=
    (ContinuousAt.comp (by simpa [add_zero] using hf) hshift).norm
  have hev : ∀ᶠ Δt in nhds (0 : ℝ), ‖f (t + Δt)‖ < ‖f (t + 0)‖ + 1 :=
    hcomp.eventually (Iio_mem_nhds (lt_add_one _))
  refine Asymptotics.IsBigO.of_bound (‖f (t + 0)‖ + 1) ?_
  filter_upwards [nhdsWithin_le_nhds hev] with Δt hΔt
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using hΔt.le

/-- Asymptotic perturbation bound showing that replacing the implicit BDF`k` state `(uIM, vIM)` by
the exact state `(u(t + Δt), v(t + Δt))` in the doubled denominator of `imexStepSavRatio` changes
the denominator by `O(Δt^{k+1})` as `Δt → 0+`. -/
theorem isBigO_imexStepSavRatio_denom_sub_exact {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    let uIM := fun Δt ↦ imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    let vIM := fun Δt ↦ imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        (2 * pseudoEnergy M K (uIM Δt) (vIM Δt) +
            2 * Δt * savTheta C 0 (fExt (t + Δt)) (uIM Δt) (vIM Δt)) -
          (2 * pseudoEnergy M K (u (t + Δt)) (v (t + Δt)) +
            2 * Δt * savTheta C 0 (fExt (t + Δt)) (u (t + Δt)) (v (t + Δt))))
      (fun Δt ↦ Δt ^ (k + 1)) := by
  intro uIM vIM
  obtain ⟨hv_eq, ha_eq, hf_eq⟩ := solution_relations hODE
  have hv_k2 : ContDiff ℝ (k + 2 : ℕ) v := by rw [hv_eq]; exact hu.deriv'
  have hv_cont : Continuous v := hv_k2.continuous
  have ha_cont : Continuous a := by
    rw [ha_eq]; exact hv_k2.continuous_deriv (by norm_cast; omega)
  have hf_cont : Continuous fExt := by
    rw [funext hf_eq]
    exact (((Matrix.toEuclideanLin M).toContinuousLinearMap.continuous.comp ha_cont).add
      ((Matrix.toEuclideanLin C).toContinuousLinearMap.continuous.comp hv_cont)).add
      ((Matrix.toEuclideanLin K).toContinuousLinearMap.continuous.comp hu.continuous)
  have hu_bdd := isBigO_continuousAt_shift hu.continuous.continuousAt (t := t)
  have hv_bdd := isBigO_continuousAt_shift hv_cont.continuousAt (t := t)
  have hf_bdd := isBigO_continuousAt_shift hf_cont.continuousAt (t := t)
  have heu := isBigO_bdfDispLTE hM hC hK hk hODE hu t
  have hev := isBigO_bdfVelLTE hM hC hK hk hODE hu t
  have huIM_bdd : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) uIM (fun _ ↦ (1 : ℝ)) := by
    have heu_1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ bdfDispLTE M C K fExt u v k t Δt) (fun _ ↦ (1 : ℝ)) := by
      simpa using heu.trans (isBigO_pow_le_Ioi_sav (Nat.zero_le (k + 1)))
    refine (hu_bdd.add heu_1).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp [uIM]; rw [bdfDispLTE_def]; abel
  have hvIM_bdd : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) vIM (fun _ ↦ (1 : ℝ)) := by
    have hev_1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ bdfVelLTE M C K fExt u v k t Δt) (fun _ ↦ (1 : ℝ)) := by
      simpa using hev.trans (isBigO_pow_le_Ioi_sav (Nat.zero_le (k + 1)))
    refine (hv_bdd.add hev_1).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp [vIM]; rw [bdfVelLTE_def]; abel
  have hbilin : ∀ (A : Matrix (Fin d) (Fin d) ℝ)
      (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin d)),
      Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) w₁ (fun _ ↦ (1 : ℝ)) →
      Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) w₂ (fun _ ↦ (1 : ℝ)) →
      Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun Δt ↦ w₁ Δt - w₂ Δt)
        (fun Δt ↦ Δt ^ (k + 1)) →
      Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ inner ℝ (w₁ Δt) (Matrix.toEuclideanLin A (w₁ Δt)) -
          inner ℝ (w₂ Δt) (Matrix.toEuclideanLin A (w₂ Δt)))
        (fun Δt ↦ Δt ^ (k + 1)) := by
    intro A w₁ w₂ hw₁ hw₂ hdiff
    let clmA := (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hinner_O : ∀ {x y : ℝ → EuclideanSpace ℝ (Fin d)} {g₁ g₂ : ℝ → ℝ},
        Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) x g₁ →
        Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) y g₂ →
        Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun Δt ↦ inner ℝ (x Δt) (y Δt)) (fun Δt ↦ g₁ Δt * g₂ Δt) := by
      intro x y g₁ g₂ hx hy
      have hcs : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun Δt ↦ inner ℝ (x Δt) (y Δt)) (fun Δt ↦ ‖x Δt‖ * ‖y Δt‖) :=
        Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun Δt ↦ by
          simpa only [one_mul, Real.norm_eq_abs, abs_mul, abs_norm] using
            abs_real_inner_le_norm (x Δt) (y Δt))
      exact hcs.trans (hx.norm_left.mul hy.norm_left)
    have ht1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ inner ℝ (w₁ Δt - w₂ Δt) (clmA (w₁ Δt))) (fun Δt ↦ Δt ^ (k + 1)) := by
      simpa only [mul_one] using hinner_O hdiff ((clmA.isBigO_comp _ _).trans hw₁)
    have ht2 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ inner ℝ (w₂ Δt) (clmA (w₁ Δt - w₂ Δt))) (fun Δt ↦ Δt ^ (k + 1)) := by
      simpa only [one_mul] using hinner_O hw₂ ((clmA.isBigO_comp _ _).trans hdiff)
    refine (ht1.add ht2).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_) Filter.EventuallyEq.rfl
    dsimp [clmA]
    simp only [inner_sub_left, map_sub, inner_sub_right]; ring
  have hM_diff := hbilin M vIM (fun Δt ↦ v (t + Δt)) hvIM_bdd hv_bdd hev
  have hK_diff := hbilin K uIM (fun Δt ↦ u (t + Δt)) huIM_bdd hu_bdd heu
  have hC_diff := hbilin C vIM (fun Δt ↦ v (t + Δt)) hvIM_bdd hv_bdd hev
  have hf_diff : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ inner ℝ (vIM Δt - v (t + Δt)) (fExt (t + Δt))) (fun Δt ↦ Δt ^ (k + 1)) := by
    have hcs : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ inner ℝ (vIM Δt - v (t + Δt)) (fExt (t + Δt)))
        (fun Δt ↦ ‖vIM Δt - v (t + Δt)‖ * ‖fExt (t + Δt)‖) :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun Δt ↦ by
        simpa only [one_mul, Real.norm_eq_abs, abs_mul, abs_norm] using
          abs_real_inner_le_norm (vIM Δt - v (t + Δt)) (fExt (t + Δt)))
    simpa only [mul_one] using hcs.trans (hev.norm_left.mul hf_bdd.norm_left)
  have hθ_diff : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ 2 * Δt * (savTheta C 0 (fExt (t + Δt)) (uIM Δt) (vIM Δt) -
        savTheta C 0 (fExt (t + Δt)) (u (t + Δt)) (v (t + Δt))))
      (fun Δt ↦ Δt ^ (k + 1)) := by
    have hinner : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ savTheta C 0 (fExt (t + Δt)) (uIM Δt) (vIM Δt) -
          savTheta C 0 (fExt (t + Δt)) (u (t + Δt)) (v (t + Δt)))
        (fun Δt ↦ Δt ^ (k + 1)) := by
      refine (hC_diff.sub hf_diff).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
        Filter.EventuallyEq.rfl
      dsimp only
      simp only [savTheta_zero_fNL, inner_sub_right, inner_sub_left]; ring
    have h2dt : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt : ℝ ↦ 2 * Δt) (fun Δt ↦ Δt) :=
      (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt) _).const_mul_left 2
    have hmul : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ (2 * Δt) * (savTheta C 0 (fExt (t + Δt)) (uIM Δt) (vIM Δt) -
          savTheta C 0 (fExt (t + Δt)) (u (t + Δt)) (v (t + Δt))))
        (fun Δt ↦ Δt ^ (k + 2)) := by
      simpa [pow_succ'] using h2dt.mul hinner
    exact hmul.trans (isBigO_pow_le_Ioi_sav (Nat.le_succ (k + 1)))
  refine ((hM_diff.add hK_diff).add hθ_diff).congr'
    (Filter.Eventually.of_forall fun Δt ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  rw [two_mul_pseudoEnergy M K (uIM Δt) (vIM Δt),
    two_mul_pseudoEnergy M K (u (t + Δt)) (v (t + Δt))]
  ring

private lemma imexStepSavRatio_eq_div_denom {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (C : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (hK : K.PosSemidef)
    (fExt u v : ℝ → EuclideanSpace ℝ (Fin d)) {ψ : ℝ} (hψ : 0 < ψ) (k : ℕ) (t Δt : ℝ) :
    let uIM := imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    let vIM := imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    imexStepSavRatio M C K fExt u v ψ k t Δt =
      (2 * savScalar M K ψ (u t) (v t)) /
        (2 * pseudoEnergy M K uIM vIM + 2 * ψ +
          2 * Δt * savTheta C 0 (fExt (t + Δt)) uIM vIM) := by
  intro uIM vIM
  rw [imexStepSavRatio_eq_doubled C hM hK fExt u v hψ k t Δt, savScalar_def, savTheta_zero_fNL]
  have hn : 2 * (pseudoEnergy M K (u t) (v t) + ψ) =
      2 * pseudoEnergy M K (u t) (v t) + 2 * ψ := by ring
  rw [hn, two_mul_pseudoEnergy M K (u t) (v t), two_mul_pseudoEnergy M K uIM vIM]

private lemma tendsto_zero_of_isBigO_pow_pos {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) f (fun Δt ↦ Δt ^ m)) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp : Filter.Tendsto (fun Δt : ℝ ↦ Δt ^ m) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun Δt : ℝ ↦ Δt ^ m) (nhds 0) (nhds ((0 : ℝ) ^ m)) :=
      (continuous_pow m).continuousAt
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hm)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact hf.trans_tendsto hp

/-- For every `k ≥ 1`, the step-level SAV ratio `imexStepSavRatio` is a second-order approximation
to `1`, satisfying `1 - Ξ_{n+1} = O(Δt^2)` as `Δt → 0+`. -/
theorem isBigO_one_sub_imexStepSavRatio {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ 1 - imexStepSavRatio M C K fExt u v ψ k t Δt)
      (fun Δt ↦ Δt ^ 2) := by
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hKsym : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.isHermitian
  have hu4 : ContDiff ℝ (4 : ℕ) u := hu.of_le (by norm_cast; omega)
  let N₀ : ℝ := 2 * savScalar M K ψ (u t) (v t)
  have hN₀ : 0 < N₀ := mul_pos two_pos (savScalar_pos hM.posSemidef hK hψ (u t) (v t))
  let D : ℝ → ℝ := fun Δt ↦
    let uIM := imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    let vIM := imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    2 * pseudoEnergy M K uIM vIM + 2 * ψ + 2 * Δt * savTheta C 0 (fExt (t + Δt)) uIM vIM
  have hpert := (isBigO_imexStepSavRatio_denom_sub_exact hM hC hK hk hODE hu t).trans
    (isBigO_pow_le_Ioi_sav (show 2 ≤ k + 1 by omega))
  have htay := ((isBigO_energy_dissipation_taylor hMsym hKsym hODE hu4 t).mono
    nhdsWithin_le_nhds).trans (isBigO_pow_le_Ioi_sav (by norm_num : 2 ≤ 3))
  have hquad : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ deriv (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) t * Δt ^ 2)
      (fun Δt ↦ Δt ^ 2) :=
    (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ 2) _).const_mul_left _
  have hdiff_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ D Δt - N₀) (fun Δt ↦ Δt ^ 2) := by
    refine ((hpert.add htay).add hquad).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp [D, N₀]; rw [savScalar_def]; ring
  have hD_low : ∀ᶠ Δt in nhdsWithin 0 (Set.Ioi 0), N₀ / 2 ≤ D Δt := by
    have hev := (tendsto_zero_of_isBigO_pow_pos (by norm_num) hdiff_O).eventually
      (Ioo_mem_nhds (by linarith : -(N₀ / 2) < 0) (by linarith : 0 < N₀ / 2))
    filter_upwards [hev] with Δt hΔt
    linarith [hΔt.1]
  have hdom : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ 1 - imexStepSavRatio M C K fExt u v ψ k t Δt)
      (fun Δt ↦ D Δt - N₀) := by
    refine Asymptotics.IsBigO.of_bound (2 / N₀) ?_
    filter_upwards [hD_low] with Δt hD
    have hD_pos : 0 < D Δt := lt_of_lt_of_le (half_pos hN₀) hD
    rw [imexStepSavRatio_eq_div_denom C hM.posSemidef hK fExt u v hψ k t Δt]
    change ‖1 - N₀ / D Δt‖ ≤ (2 / N₀) * ‖D Δt - N₀‖
    have h1 : 1 - N₀ / D Δt = (D Δt - N₀) / D Δt := by field_simp [hD_pos.ne']
    rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hD_pos, div_eq_mul_inv]
    have hinv : (D Δt)⁻¹ ≤ 2 / N₀ := by
      rw [inv_eq_one_div]
      have hle := one_div_le_one_div_of_le (half_pos hN₀) hD
      have hsimp : 1 / (N₀ / 2) = 2 / N₀ := by ring
      rwa [hsimp] at hle
    calc
      |D Δt - N₀| * (D Δt)⁻¹ ≤ |D Δt - N₀| * (2 / N₀) :=
        mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = (2 / N₀) * |D Δt - N₀| := mul_comm _ _
  exact hdom.trans hdiff_O

/-- Repaired sharp quadratic expansion of `imexStepSavRatio` for `k ≥ 2`:
`Ξ_{n+1} = 1 - (C_E / (2 Φ_n)) Δt^2 + O(Δt^3)` as `Δt → 0+`, where `C_E` is the time derivative of
`savTheta` at `t`. -/
theorem isBigO_imexStepSavRatio_sub_quad {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 2 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexStepSavRatio M C K fExt u v ψ k t Δt -
        (1 - (deriv (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) t /
          (2 * savScalar M K ψ (u t) (v t))) * Δt ^ 2))
      (fun Δt ↦ Δt ^ 3) := by
  have hk1 : 1 ≤ k := by omega
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hKsym : K.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.isHermitian
  have hu4 : ContDiff ℝ (4 : ℕ) u := hu.of_le (by norm_cast; omega)
  let N₀ : ℝ := 2 * savScalar M K ψ (u t) (v t)
  let CE : ℝ := deriv (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) t
  have hN₀ : 0 < N₀ := mul_pos two_pos (savScalar_pos hM.posSemidef hK hψ (u t) (v t))
  let D : ℝ → ℝ := fun Δt ↦
    let uIM := imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    let vIM := imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
      (exactHistory u t Δt k) (exactHistory v t Δt k)
    2 * pseudoEnergy M K uIM vIM + 2 * ψ + 2 * Δt * savTheta C 0 (fExt (t + Δt)) uIM vIM
  let R : ℝ → ℝ := fun Δt ↦ D Δt - (N₀ + CE * Δt ^ 2)
  have hpert := (isBigO_imexStepSavRatio_denom_sub_exact hM hC hK hk1 hODE hu t).trans
    (isBigO_pow_le_Ioi_sav (show 3 ≤ k + 1 by omega))
  have htay := (isBigO_energy_dissipation_taylor hMsym hKsym hODE hu4 t).mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hR_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) R (fun Δt ↦ Δt ^ 3) := by
    refine (hpert.add htay).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp [R, D, N₀, CE]; rw [savScalar_def]; ring
  have hD_diff_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ D Δt - N₀) (fun Δt ↦ Δt ^ 2) := by
    have h1 := hR_O.trans (isBigO_pow_le_Ioi_sav (by norm_num : 2 ≤ 3))
    have h2 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt : ℝ ↦ CE * Δt ^ 2) (fun Δt ↦ Δt ^ 2) :=
      (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ 2) _).const_mul_left CE
    refine (h1.add h2).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_) Filter.EventuallyEq.rfl
    dsimp [R]; ring
  have hD_low : ∀ᶠ Δt in nhdsWithin 0 (Set.Ioi 0), N₀ / 2 ≤ D Δt := by
    have hev := (tendsto_zero_of_isBigO_pow_pos (by norm_num) hD_diff_O).eventually
      (Ioo_mem_nhds (by linarith : -(N₀ / 2) < 0) (by linarith : 0 < N₀ / 2))
    filter_upwards [hev] with Δt hΔt
    linarith [hΔt.1]
  let num : ℝ → ℝ := fun Δt ↦ CE ^ 2 * Δt ^ 4 - R Δt * (N₀ - CE * Δt ^ 2)
  have hnum_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) num (fun Δt ↦ Δt ^ 3) := by
    have ht1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt : ℝ ↦ CE ^ 2 * Δt ^ 4) (fun Δt ↦ Δt ^ 3) :=
      ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ 4) _).const_mul_left (CE ^ 2)).trans
        (isBigO_pow_le_Ioi_sav (by norm_num : 3 ≤ 4))
    have hfac_bdd : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt : ℝ ↦ N₀ - CE * Δt ^ 2) (fun _ ↦ (1 : ℝ)) := by
      have hc1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun _ : ℝ ↦ N₀) (fun _ ↦ (1 : ℝ)) := Asymptotics.isBigO_const_const N₀ one_ne_zero _
      have hc2 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun Δt : ℝ ↦ CE * Δt ^ 2) (fun _ ↦ (1 : ℝ)) := by
        simpa using ((Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ 2) _).const_mul_left CE).trans
          (isBigO_pow_le_Ioi_sav (Nat.zero_le 2))
      exact hc1.sub hc2
    have ht2 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun Δt ↦ R Δt * (N₀ - CE * Δt ^ 2)) (fun Δt ↦ Δt ^ 3) := by
      simpa using hR_O.mul hfac_bdd
    exact ht1.sub ht2
  have hdom : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexStepSavRatio M C K fExt u v ψ k t Δt - (1 - (CE / N₀) * Δt ^ 2))
      num := by
    refine Asymptotics.IsBigO.of_bound (2 / N₀ ^ 2) ?_
    filter_upwards [hD_low] with Δt hD
    have hD_pos : 0 < D Δt := lt_of_lt_of_le (half_pos hN₀) hD
    rw [imexStepSavRatio_eq_div_denom C hM.posSemidef hK fExt u v hψ k t Δt]
    change ‖N₀ / D Δt - (1 - (CE / N₀) * Δt ^ 2)‖ ≤ (2 / N₀ ^ 2) * ‖num Δt‖
    have hid : N₀ / D Δt - (1 - (CE / N₀) * Δt ^ 2) = num Δt / (N₀ * D Δt) := by
      have hD_eq : D Δt = N₀ + CE * Δt ^ 2 + R Δt := by dsimp [R]; ring
      dsimp [num]; field_simp [hN₀.ne', hD_pos.ne']; rw [hD_eq]; ring
    have hden_pos : 0 < N₀ * D Δt := mul_pos hN₀ hD_pos
    have hden_low : N₀ ^ 2 / 2 ≤ N₀ * D Δt := by nlinarith
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    have hinv : (N₀ * D Δt)⁻¹ ≤ 2 / N₀ ^ 2 := by
      have hpos2 : 0 < N₀ ^ 2 / 2 := by positivity
      rw [inv_eq_one_div]
      have hle := one_div_le_one_div_of_le hpos2 hden_low
      have hsimp : 1 / (N₀ ^ 2 / 2) = 2 / N₀ ^ 2 := by ring
      rwa [hsimp] at hle
    calc
      |num Δt| * (N₀ * D Δt)⁻¹ ≤ |num Δt| * (2 / N₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = (2 / N₀ ^ 2) * |num Δt| := mul_comm _ _
  exact hdom.trans hnum_O

open scoped ComplexOrder in
/-- Counterexample refuting the negated `+ (C_E / (2 Φ_n)) Δt^2` sign in the quadratic SAV ratio
expansion on a smooth damped linear structural oscillator. -/
theorem not_forall_isBigO_imexStepSavRatio_paper_sign :
    ¬ ∀ (d : ℕ) (M C K : Matrix (Fin d) (Fin d) ℝ),
      M.PosDef → C.PosSemidef → K.PosSemidef →
      ∀ (fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)) (ψ : ℝ), 0 < ψ →
      ∀ (k : ℕ), 2 ≤ k →
      IsStructuralSolution M C K 0 fExt u v a →
      ContDiff ℝ (k + 3 : ℕ) u →
      ∀ (t : ℝ),
        Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
          (fun Δt ↦ imexStepSavRatio M C K fExt u v ψ k t Δt -
            (1 + (deriv (fun s ↦ savTheta C 0 (fExt s) (u s) (v s)) t /
              (2 * savScalar M K ψ (u t) (v t))) * Δt ^ 2))
          (fun Δt ↦ Δt ^ 3) := by
  intro hall
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 : ℝ)
  have hM : M.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ one_pos
  have hC : C.PosSemidef := (Matrix.posDef_diagonal_iff.mpr fun _ ↦ two_pos).posSemidef
  have hK : K.PosSemidef := hM.posSemidef
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let clm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ clm (Real.exp (-s))
  let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ clm (-Real.exp (-s))
  let a : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ clm (Real.exp (-s))
  let fZero : ℝ → EuclideanSpace ℝ (Fin 1) := 0
  have hdiag_lin : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      Matrix.toEuclideanLin (Matrix.diagonal fun _ : Fin 1 ↦ c) x = c • x := fun c x ↦ by
    ext i
    fin_cases i
    simp [Matrix.toLpLin_apply]
  have hexp_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := fun s ↦ by
    have hd := ((hasDerivAt_id' s).neg).exp
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp; ring)
  have hODE : IsStructuralSolution M C K 0 fZero u v a := by
    rw [isStructuralSolution_iff]
    intro s
    rw [satisfiesStructuralODEAt_iff]
    refine ⟨clm.hasFDerivAt.comp_hasDerivAt s (hexp_deriv s), ?_, ?_⟩
    · have hv_sc : HasDerivAt (fun r ↦ -Real.exp (-r)) (Real.exp (-s)) s :=
        ((hexp_deriv s).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (neg_neg _)
      exact clm.hasFDerivAt.comp_hasDerivAt s hv_sc
    · dsimp only [M, C, K, u, v, a, fZero]
      rw [hdiag_lin, hdiag_lin, one_smul]
      simp only [Pi.zero_apply, add_zero]
      rw [← map_smul, ← map_add, ← map_add]
      have h0 : Real.exp (-s) + (2 : ℝ) • (-Real.exp (-s)) + Real.exp (-s) = 0 := by
        simp [smul_eq_mul]; ring
      rw [h0, map_zero]
  have hu_smooth : ContDiff ℝ ((2 : ℕ) + 3 : ℕ) u :=
    clm.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)
  have htrue := isBigO_imexStepSavRatio_sub_quad hM hC hK zero_lt_one (le_rfl : 2 ≤ 2)
    hODE hu_smooth 0
  have hfalse := hall 1 M C K hM hC hK fZero u v a 1 zero_lt_one 2 le_rfl hODE hu_smooth 0
  let coeff : ℝ :=
    deriv (fun s ↦ savTheta C 0 (fZero s) (u s) (v s)) 0 / (2 * savScalar M K 1 (u 0) (v 0))
  have hdiff_O : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ (2 * coeff) * Δt ^ 2) (fun Δt ↦ Δt ^ 3) := by
    refine (htrue.sub hfalse).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp [coeff]; ring
  have hclm_norm : ‖clm 1‖ ^ 2 = 1 := by
    have hsingle : clm 1 = e₀ := by simp [clm]
    rw [hsingle, PiLp.norm_single, norm_one, one_pow]
  have hθ_eq : ∀ s : ℝ,
      savTheta C 0 (fZero s) (u s) (v s) = 2 * (Real.exp (-s) * Real.exp (-s)) := by
    intro s
    rw [savTheta_zero_fNL, show fZero s = 0 from rfl, sub_zero]
    dsimp only [C, v]
    rw [hdiag_lin, real_inner_smul_right]
    have hsm : clm (-Real.exp (-s)) = (-Real.exp (-s)) • clm 1 := by
      simpa using clm.map_smul (-Real.exp (-s)) (1 : ℝ)
    rw [hsm, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hclm_norm]
    ring
  have hCE : deriv (fun s ↦ savTheta C 0 (fZero s) (u s) (v s)) 0 = -4 := by
    rw [funext hθ_eq]
    have hd : HasDerivAt (fun s ↦ 2 * (Real.exp (-s) * Real.exp (-s))) (-4) 0 := by
      have h2 := ((hexp_deriv 0).mul (hexp_deriv 0)).const_mul 2
      simp only [neg_zero, Real.exp_zero] at h2
      exact h2.congr_deriv (by ring)
    exact hd.deriv
  have hΦ0_pos : 0 < 2 * savScalar M K 1 (u 0) (v 0) :=
    mul_pos two_pos (savScalar_pos hM.posSemidef hK zero_lt_one (u 0) (v 0))
  have hc_ne : 2 * coeff ≠ 0 := by
    dsimp [coeff]; rw [hCE]
    exact mul_ne_zero two_ne_zero (div_ne_zero (by norm_num) hΦ0_pos.ne')
  have hc_abs : 0 < |2 * coeff| := abs_pos.mpr hc_ne
  rw [Asymptotics.isBigO_iff] at hdiff_O
  obtain ⟨B, hB_ev⟩ := hdiff_O
  rw [eventually_nhdsWithin_iff] at hB_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hB_ev
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let r : ℝ := min (δ / 2) (|2 * coeff| / (2 * B'))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (div_pos hc_abs (mul_pos two_pos hB'_pos))
  have hr_lt_δ : dist r 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hineq := hδ hr_lt_δ hr_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos 2),
    abs_of_pos (pow_pos hr_pos 3)] at hineq
  have hr_le : r ≤ |2 * coeff| / (2 * B') := min_le_right _ _
  have hB_le : B ≤ B' := le_max_left B 1
  have hupper : B * r ^ 3 ≤ (|2 * coeff| / 2) * r ^ 2 := by
    calc
      B * r ^ 3 ≤ B' * r ^ 3 := mul_le_mul_of_nonneg_right hB_le (pow_nonneg hr_pos.le 3)
      _ = (B' * r) * r ^ 2 := by ring
      _ ≤ (B' * (|2 * coeff| / (2 * B'))) * r ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hB'_pos.le) (sq_nonneg r)
      _ = (|2 * coeff| / 2) * r ^ 2 := by field_simp [hB'_pos.ne']
  have hcancel := le_of_mul_le_mul_right (hineq.trans hupper) (pow_pos hr_pos 2)
  linarith

/-- For every `k ≥ 1`, the SAV stabilization factor `imexStepSavScale` satisfies
`1 - Υ^{(k)}_{n+1} = O(Δt^{2 β^{(k)}})` as `Δt → 0+`. -/
theorem isBigO_one_sub_imexStepSavScale {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ 1 - imexStepSavScale M C K fExt u v ψ k t Δt)
      (fun Δt ↦ Δt ^ (2 * betaParam k)) := by
  have hpow := (isBigO_one_sub_imexStepSavRatio hM hC hK hψ hk hODE hu t).pow (betaParam k)
  refine hpow.congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
    (Filter.Eventually.of_forall fun Δt ↦ (pow_mul Δt 2 (betaParam k)).symm)
  dsimp only
  rw [imexStepSavScale_def, savScale_def]; ring

/-- Main IMEX-BDF`k`-SAV displacement local truncation error theorem: for every `k ≥ 1`, SAV
stabilization preserves the exact `k`-th order leading displacement truncation error
`(Δt^{k+1} / ((k + 1) H^{(k)})) • u^{(k+1)}(t)` up to `O(Δt^{k+2})` as `Δt → 0+`. -/
theorem isBigO_imexBdfSavDispLTE_sub_lead {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexBdfSavDispLTE M C K fExt u v ψ k t Δt -
        (Δt ^ (k + 1) / (((k + 1 : ℝ)) * (harmonic k : ℝ))) • iteratedDeriv (k + 1) u t)
      (fun Δt ↦ Δt ^ (k + 2)) := by
  have hbdf := isBigO_bdfDispLTE_sub_lead hM hC hK hk hODE hu t
  have hscale := (isBigO_one_sub_imexStepSavScale hM hC hK hψ hk hODE hu t).trans
    (isBigO_pow_le_Ioi_sav (add_two_le_two_mul_betaParam k))
  have hu_bdd := isBigO_continuousAt_shift hu.continuous.continuousAt (t := t)
  have heu_1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfDispLTE M C K fExt u v k t Δt) (fun _ ↦ (1 : ℝ)) := by
    simpa using (isBigO_bdfDispLTE hM hC hK hk hODE hu t).trans
      (isBigO_pow_le_Ioi_sav (Nat.zero_le (k + 1)))
  have huIM_bdd : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
        (exactHistory u t Δt k) (exactHistory v t Δt k))
      (fun _ ↦ (1 : ℝ)) := by
    refine (hu_bdd.add heu_1).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only; rw [bdfDispLTE_def]; abel
  have hpert : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ (1 - imexStepSavScale M C K fExt u v ψ k t Δt) •
        imexImplicitDisp M C K 0 (fExt (t + Δt)) k Δt
          (exactHistory u t Δt k) (exactHistory v t Δt k))
      (fun Δt ↦ Δt ^ (k + 2)) := by
    simpa only [smul_eq_mul, mul_one] using hscale.smul huIM_bdd
  refine (hbdf.sub hpert).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; rw [imexBdfSavDispLTE_eq]; abel

/-- Main IMEX-BDF`k`-SAV velocity local truncation error theorem: for every `k ≥ 1`, SAV
stabilization preserves the exact `k`-th order leading velocity truncation error
`(Δt^{k+1} / ((k + 1) H^{(k)})) • u^{(k+2)}(t)` up to `O(Δt^{k+2})` as `Δt → 0+`. -/
theorem isBigO_imexBdfSavVelLTE_sub_lead {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexBdfSavVelLTE M C K fExt u v ψ k t Δt -
        (Δt ^ (k + 1) / (((k + 1 : ℝ)) * (harmonic k : ℝ))) • iteratedDeriv (k + 2) u t)
      (fun Δt ↦ Δt ^ (k + 2)) := by
  obtain ⟨hv_eq, _, _⟩ := solution_relations hODE
  have hv_cont : Continuous v := by rw [hv_eq]; exact hu.continuous_deriv (by norm_cast; omega)
  have hbdf := isBigO_bdfVelLTE_sub_lead hM hC hK hk hODE hu t
  have hscale := (isBigO_one_sub_imexStepSavScale hM hC hK hψ hk hODE hu t).trans
    (isBigO_pow_le_Ioi_sav (add_two_le_two_mul_betaParam k))
  have hv_bdd := isBigO_continuousAt_shift hv_cont.continuousAt (t := t)
  have hev_1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ bdfVelLTE M C K fExt u v k t Δt) (fun _ ↦ (1 : ℝ)) := by
    simpa using (isBigO_bdfVelLTE hM hC hK hk hODE hu t).trans
      (isBigO_pow_le_Ioi_sav (Nat.zero_le (k + 1)))
  have hvIM_bdd : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
        (exactHistory u t Δt k) (exactHistory v t Δt k))
      (fun _ ↦ (1 : ℝ)) := by
    refine (hv_bdd.add hev_1).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only; rw [bdfVelLTE_def]; abel
  have hpert : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ (1 - imexStepSavScale M C K fExt u v ψ k t Δt) •
        imexImplicitVel M C K 0 (fExt (t + Δt)) k Δt
          (exactHistory u t Δt k) (exactHistory v t Δt k))
      (fun Δt ↦ Δt ^ (k + 2)) := by
    simpa only [smul_eq_mul, mul_one] using hscale.smul hvIM_bdd
  refine (hbdf.sub hpert).congr' (Filter.Eventually.of_forall fun Δt ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; rw [imexBdfSavVelLTE_eq]; abel

private lemma isBigO_div_smul_pow_sav {d : ℕ} (c : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ (Δt ^ n / c) • x) (fun Δt ↦ Δt ^ n) := by
  have hx : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun _ : ℝ ↦ x) (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound ‖x‖ (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hsc := (Asymptotics.isBigO_refl (fun Δt : ℝ ↦ Δt ^ n)
    (nhdsWithin 0 (Set.Ioi 0))).const_mul_left c⁻¹
  rw [show (fun Δt : ℝ ↦ (Δt ^ n / c) • x) = fun Δt ↦ (c⁻¹ * Δt ^ n) • x by
    ext Δt; rw [div_eq_inv_mul]]
  simpa only [smul_eq_mul, mul_one] using hsc.smul hx

/-- Displacement local truncation error order bound `imexBdfSavDispLTE = O(Δt^{k+1})` as
`Δt → 0+` for every `k ≥ 1`. -/
theorem isBigO_imexBdfSavDispLTE {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexBdfSavDispLTE M C K fExt u v ψ k t Δt)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  have hsub := (isBigO_imexBdfSavDispLTE_sub_lead hM hC hK hψ hk hODE hu t).trans
    (isBigO_pow_le_Ioi_sav (Nat.le_succ (k + 1)))
  simpa using hsub.add
    (isBigO_div_smul_pow_sav (((k + 1 : ℝ)) * (harmonic k : ℝ)) (k + 1) (iteratedDeriv (k + 1) u t))

/-- Velocity local truncation error order bound `imexBdfSavVelLTE = O(Δt^{k+1})` as
`Δt → 0+` for every `k ≥ 1`. -/
theorem isBigO_imexBdfSavVelLTE {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fExt u v a : ℝ → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (hODE : IsStructuralSolution M C K 0 fExt u v a)
    (hu : ContDiff ℝ (k + 3 : ℕ) u) (t : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ imexBdfSavVelLTE M C K fExt u v ψ k t Δt)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  have hsub := (isBigO_imexBdfSavVelLTE_sub_lead hM hC hK hψ hk hODE hu t).trans
    (isBigO_pow_le_Ioi_sav (Nat.le_succ (k + 1)))
  simpa using hsub.add
    (isBigO_div_smul_pow_sav (((k + 1 : ℝ)) * (harmonic k : ℝ)) (k + 1) (iteratedDeriv (k + 2) u t))

end Papers.arxiv_2406_02839
