module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.DRMPC.DRMPCProblem

/-!
# Loewner Covariance Dominance and Soundness Bridge for DRMPC SI-SDP

Formalizes the deterministic mean/covariance recursions, Loewner dominance along the ambiguity
set, and soundness of the SI-SDP reformulation (`\eqref{eq:SDSIP_DRMPC}`) relative to the
distributionally robust MPC problem (`\eqref{eq:DRMPC}`) from Section 3.1–3.2 (`Main_Results.tex`)
of Das, Ganguly, Aravind, and Chatterjee (`arXiv:2408.15193`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Deterministic mean and covariance recursions (`\eqref{eq:mean_dyn}`, `\eqref{eq:st_cov}`)**:
   `detStateMean`, `trueStateCov`, `posSemidef_trueStateCov`, `trueStateCov_mono`,
   `detStateMean_eq_vecMean`, and `vecCov_eq_trueStateCov`.
2. **Loewner dominance and moment domination**:
   `cov_loewner_dominance_of_covLMIFeasible`, `expectedStateActionUpper_mono_cov`,
   `stateAction_secondMoment_eq_expectedStateActionUpper`, and trace monotonicity
   (`posSemidef_trace_mul_nonneg`, `posSemidef_trace_mul_le`).
3. **Soundness of `\eqref{eq:SDSIP_DRMPC}` (`drmpcSISDP_sound`, `drmpcOptVal_le_drmpcSISDPValue`)**:
   every decision `η` feasible for `\eqref{eq:SDSIP_DRMPC}` (with `sigmaHatW > 0`, `γ > 0`, and
   positive-semidefinite cost/constraint weights `Q, R, S, H_l, H_l^x, M_F`) induces a DRMPC
   feasible policy `η.toPolicy` whose worst-case expected cost is bounded above by
   `drmpcSISDPObjective obj η`.

## Main declarations

- `Papers.«arxiv-2408.15193».detStateMean`, `Papers.«arxiv-2408.15193».trueStateCov`,
  `Papers.«arxiv-2408.15193».posSemidef_trueStateCov`,
  `Papers.«arxiv-2408.15193».trueStateCov_mono`.
- `Papers.«arxiv-2408.15193».detStateMean_eq_vecMean`,
  `Papers.«arxiv-2408.15193».vecCov_eq_trueStateCov`,
  `Papers.«arxiv-2408.15193».cov_loewner_dominance_of_covLMIFeasible`.
- `Papers.«arxiv-2408.15193».expectedStateActionUpper_mono_cov`,
  `Papers.«arxiv-2408.15193».stateAction_secondMoment_eq_expectedStateActionUpper`,
  `Papers.«arxiv-2408.15193».posSemidef_trace_mul_nonneg`,
  `Papers.«arxiv-2408.15193».posSemidef_trace_mul_le`.
- `Papers.«arxiv-2408.15193».drmpcSISDP_sound`,
  `Papers.«arxiv-2408.15193».drmpcOptVal_le_drmpcSISDPValue`.

## Source correspondence

- `Main_Results.tex`, Section 3.1–3.2 (`\label{sec:main_results}`): equations
  `\eqref{eq:DRMPC}`, `\eqref{eq:mean_dyn}`, `\eqref{eq:st_cov}`, `\eqref{eq:st_cov_m1}`,
  `\eqref{eq:st_cov_m2}`, `\eqref{eq:const_1}`, `\eqref{eq:const_2}`, `\eqref{eq:const_3}`, and
  `\eqref{eq:SDSIP_DRMPC}`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix RealInnerProductSpace

attribute [local instance] DRMPCNoiseModel.mΩ DRMPCNoiseModel.hP

/-! ### Deterministic Mean and Covariance Recursions (`\eqref{eq:mean_dyn}`–`\eqref{eq:st_cov}`) -/

section CovarianceRecursion

/-- Deterministic mean trajectory `μ_t` under `dyn`, `pol`, and `x₀` (`\eqref{eq:mean_dyn}`). -/
def detStateMean {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => x₀
  | t + 1 =>
      if ht : t < N then dyn.A *ᵥ detStateMean dyn pol x₀ t + dyn.B *ᵥ pol.uBar ⟨t, ht⟩
      else detStateMean dyn pol x₀ t

lemma detStateMean_zero {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) :
    detStateMean dyn pol x₀ 0 = x₀ := rfl

lemma detStateMean_succ_of_lt {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) {t : ℕ} (ht : t < N) :
    detStateMean dyn pol x₀ (t + 1) =
      dyn.A *ᵥ detStateMean dyn pol x₀ t + dyn.B *ᵥ pol.uBar ⟨t, ht⟩ := by
  dsimp only [detStateMean]
  exact dite_eq_left ht

/-- Deterministic covariance matrix recursion `\Sigma_t^{true}` under policy `pol` and
time-varying noise variance sequence `σSeq : ℕ → (Fin q → ℝ)` (`\eqref{eq:st_cov}`),
initialized at `Σ_0^{true} = 0`. -/
def trueStateCov {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) (σSeq : ℕ → (Fin q → ℝ)) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | t + 1 =>
      if ht : t < N then
        let CovX_t := trueStateCov dyn pol x₀ σSeq t
        let μ_t := detStateMean dyn pol x₀ t
        let K_t := pol.K ⟨t, ht⟩
        let u_t := pol.uBar ⟨t, ht⟩
        let Abar_t := dyn.A + dyn.B * K_t
        let Dbar := fun j ↦ dyn.C j *ᵥ μ_t + dyn.D j *ᵥ u_t
        Abar_t * CovX_t * Abar_tᵀ +
          (∑ j : Fin q, σSeq t j • ((dyn.C j + dyn.D j * K_t) * CovX_t *
            (dyn.C j + dyn.D j * K_t)ᵀ)) +
          ∑ j : Fin q, σSeq t j • Matrix.vecMulVec (Dbar j) (Dbar j)
      else 0

lemma trueStateCov_zero {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) (σSeq : ℕ → (Fin q → ℝ)) :
    trueStateCov dyn pol x₀ σSeq 0 = 0 := rfl

lemma trueStateCov_succ_of_lt {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) (σSeq : ℕ → (Fin q → ℝ))
    {t : ℕ} (ht : t < N) :
    trueStateCov dyn pol x₀ σSeq (t + 1) =
      let CovX_t := trueStateCov dyn pol x₀ σSeq t
      let μ_t := detStateMean dyn pol x₀ t
      let K_t := pol.K ⟨t, ht⟩
      let u_t := pol.uBar ⟨t, ht⟩
      let Abar_t := dyn.A + dyn.B * K_t
      let Dbar := fun j ↦ dyn.C j *ᵥ μ_t + dyn.D j *ᵥ u_t
      Abar_t * CovX_t * Abar_tᵀ +
        (∑ j : Fin q, σSeq t j • ((dyn.C j + dyn.D j * K_t) * CovX_t *
          (dyn.C j + dyn.D j * K_t)ᵀ)) +
        ∑ j : Fin q, σSeq t j • Matrix.vecMulVec (Dbar j) (Dbar j) := by
  dsimp only [trueStateCov]
  exact dite_eq_left ht

lemma trueStateCov_succ_of_not_lt {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) (σSeq : ℕ → (Fin q → ℝ))
    {t : ℕ} (ht : ¬ t < N) :
    trueStateCov dyn pol x₀ σSeq (t + 1) = 0 := by
  dsimp only [trueStateCov]
  exact dite_eq_right ht

/-- `trueStateCov` is positive semidefinite at every time step whenever `σSeq` is nonnegative. -/
theorem posSemidef_trueStateCov {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ) {σSeq : ℕ → (Fin q → ℝ)}
    (hσ : ∀ t j, 0 ≤ σSeq t j) :
    ∀ t, (trueStateCov dyn pol x₀ σSeq t).PosSemidef := by
  intro t
  induction t with
  | zero => exact Matrix.PosSemidef.zero
  | succ t ih =>
      by_cases ht : t < N
      · rw [trueStateCov_succ_of_lt dyn pol x₀ σSeq ht]
        refine ((posSemidef_congruence _ ih).add ?_).add ?_
        · exact Matrix.posSemidef_sum Finset.univ fun j _ ↦
            (posSemidef_congruence _ ih).smul (hσ t j)
        · exact Matrix.posSemidef_sum Finset.univ fun j _ ↦
            (posSemidef_vecMulVec_self _).smul (hσ t j)
      · rw [trueStateCov_succ_of_not_lt dyn pol x₀ σSeq ht]
        exact Matrix.PosSemidef.zero

/-- Monotonicity of `trueStateCov` with respect to pointwise variance bounds `σ₁ t j ≤ σ₂ t j`. -/
theorem trueStateCov_mono {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (pol : AffineDeviationPolicy d m N) (x₀ : Fin d → ℝ)
    {σ₁ σ₂ : ℕ → (Fin q → ℝ)} (hσ₁ : ∀ t j, 0 ≤ σ₁ t j) (hσ_le : ∀ t j, σ₁ t j ≤ σ₂ t j) :
    ∀ t, (trueStateCov dyn pol x₀ σ₂ t - trueStateCov dyn pol x₀ σ₁ t).PosSemidef := by
  intro t
  induction t with
  | zero =>
      rw [trueStateCov_zero, trueStateCov_zero, sub_zero]
      exact Matrix.PosSemidef.zero
  | succ t ih =>
      by_cases ht : t < N
      · rw [trueStateCov_succ_of_lt dyn pol x₀ σ₂ ht, trueStateCov_succ_of_lt dyn pol x₀ σ₁ ht]
        set S₁ := trueStateCov dyn pol x₀ σ₁ t
        set S₂ := trueStateCov dyn pol x₀ σ₂ t
        set K_t := pol.K ⟨t, ht⟩
        set Abar := dyn.A + dyn.B * K_t
        set Dbar := fun j ↦ dyn.C j *ᵥ detStateMean dyn pol x₀ t + dyn.D j *ᵥ pol.uBar ⟨t, ht⟩
        have hsumC :
            (∑ j : Fin q, σ₂ t j • ((dyn.C j + dyn.D j * K_t) * S₂ * (dyn.C j + dyn.D j * K_t)ᵀ))
              -
            (∑ j : Fin q, σ₁ t j • ((dyn.C j + dyn.D j * K_t) * S₁ * (dyn.C j + dyn.D j * K_t)ᵀ))
              =
            ∑ j : Fin q, ((σ₂ t j - σ₁ t j) • ((dyn.C j + dyn.D j * K_t) * S₂ *
                (dyn.C j + dyn.D j * K_t)ᵀ) +
              σ₁ t j • ((dyn.C j + dyn.D j * K_t) * (S₂ - S₁) *
                (dyn.C j + dyn.D j * K_t)ᵀ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, sub_smul]
          abel
        have hdiff_eq : (Abar * S₂ * Abarᵀ +
            (∑ j : Fin q, σ₂ t j • ((dyn.C j + dyn.D j * K_t) * S₂ *
              (dyn.C j + dyn.D j * K_t)ᵀ)) +
            ∑ j : Fin q, σ₂ t j • Matrix.vecMulVec (Dbar j) (Dbar j)) -
            (Abar * S₁ * Abarᵀ +
            (∑ j : Fin q, σ₁ t j • ((dyn.C j + dyn.D j * K_t) * S₁ *
              (dyn.C j + dyn.D j * K_t)ᵀ)) +
            ∑ j : Fin q, σ₁ t j • Matrix.vecMulVec (Dbar j) (Dbar j)) =
            Abar * (S₂ - S₁) * Abarᵀ +
            (∑ j : Fin q, ((σ₂ t j - σ₁ t j) • ((dyn.C j + dyn.D j * K_t) * S₂ *
              (dyn.C j + dyn.D j * K_t)ᵀ) +
              σ₁ t j • ((dyn.C j + dyn.D j * K_t) * (S₂ - S₁) *
                (dyn.C j + dyn.D j * K_t)ᵀ))) +
            ∑ j : Fin q, (σ₂ t j - σ₁ t j) • Matrix.vecMulVec (Dbar j) (Dbar j) := by
          have hA : Abar * S₂ * Abarᵀ - Abar * S₁ * Abarᵀ = Abar * (S₂ - S₁) * Abarᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
          have hD : (∑ j : Fin q, σ₂ t j • Matrix.vecMulVec (Dbar j) (Dbar j)) -
              (∑ j : Fin q, σ₁ t j • Matrix.vecMulVec (Dbar j) (Dbar j)) =
              ∑ j : Fin q, (σ₂ t j - σ₁ t j) • Matrix.vecMulVec (Dbar j) (Dbar j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
          rw [← hA, ← hsumC, ← hD]
          abel
        rw [hdiff_eq]
        have hS₂ : S₂.PosSemidef :=
          posSemidef_trueStateCov dyn pol x₀ (fun s j ↦ (hσ₁ s j).trans (hσ_le s j)) t
        refine ((posSemidef_congruence Abar ih).add ?_).add ?_
        · refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
          exact ((posSemidef_congruence _ hS₂).smul (sub_nonneg.mpr (hσ_le t j))).add
            ((posSemidef_congruence _ ih).smul (hσ₁ t j))
        · exact Matrix.posSemidef_sum Finset.univ fun j _ ↦
            (posSemidef_vecMulVec_self _).smul (sub_nonneg.mpr (hσ_le t j))
      · rw [trueStateCov_succ_of_not_lt dyn pol x₀ σ₂ ht,
          trueStateCov_succ_of_not_lt dyn pol x₀ σ₁ ht, sub_zero]
        exact Matrix.PosSemidef.zero

/-- Exact agreement between `detStateMean` and the measure-theoretic mean `vecMean` of
`closedLoopStateTraj`. -/
theorem detStateMean_eq_vecMean {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) :
    ∀ t ≤ N, vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t) =
      detStateMean dyn pol x₀ t := by
  intro t ht
  induction t with
  | zero =>
      ext i
      simp [detStateMean_zero, vecMean_apply]
  | succ t ih =>
      have ht' : t < N := Nat.lt_of_succ_le ht
      have hind := closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep
      rw [meanState_succ_eq dyn pol M.P x₀ M.w M.hwMeas M.hwZeroMean M.hwL2 hind ht',
        ih ht'.le, detStateMean_succ_of_lt dyn pol x₀ ht']

/-- Exact agreement between `trueStateCov` and the measure-theoretic covariance `vecCov` of
`closedLoopStateTraj`. -/
theorem vecCov_eq_trueStateCov {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) :
    ∀ t ≤ N, vecCov M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t) =
      trueStateCov dyn pol x₀ (fun s j ↦ ∫ ω, (M.w s ω j) ^ 2 ∂M.P) t := by
  intro t ht
  induction t with
  | zero =>
      ext i j
      simp [trueStateCov_zero, vecCov_apply, vecMean_apply]
  | succ t ih =>
      have ht' : t < N := Nat.lt_of_succ_le ht
      have hind := closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep
      rw [covState_succ_eq dyn pol M.P x₀ M.w M.hwMeas M.hwZeroMean M.hwUncorr M.hwL2 hind ht',
        ih ht'.le, detStateMean_eq_vecMean dyn pol M x₀ t ht'.le,
        trueStateCov_succ_of_lt dyn pol x₀ _ ht']

end CovarianceRecursion

/-! ### Trace Monotonicity and Loewner Dominance (`cov_loewner_dominance_of_covLMIFeasible`) -/

section SoundnessBridge

/-- Nonnegativity of `tr(A * B)` for real positive semidefinite matrices `A, B ⪰ 0` over `Fin d`. -/
private lemma posSemidef_trace_mul_nonneg_fin {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let As : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm A (Matrix.isHermitian_iff_isSymm.mp hA.1)
  let Bs : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.1)
  have hmemA : As ∈ ProperCone.psdCone (Fin d) :=
    ProperCone.mem_psdCone_iff.mpr (by simpa [As] using hA)
  have hmemB : Bs ∈ ProperCone.psdCone (Fin d) :=
    ProperCone.mem_psdCone_iff.mpr (by simpa [Bs] using hB)
  have hinn := ProperCone.inner_nonneg_of_mem_psdCone hmemA hmemB
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul] at hinn
  simpa [As, Bs] using hinn

/-- Nonnegativity of `tr(A * B)` for real positive semidefinite matrices `A, B ⪰ 0`. -/
theorem posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let e := Fintype.equivFin ι
  have htr : (A * B).trace =
      ((A.submatrix e.symm e.symm) * (B.submatrix e.symm e.symm)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (e := e.symm) (g := fun i ↦ ∑ j : ι, A i j * B j i)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (Equiv.sum_comp (e := e.symm) (g := fun j ↦ A (e.symm r) j * B j (e.symm r))).symm
  rw [htr]
  exact posSemidef_trace_mul_nonneg_fin (hA.submatrix e.symm) (hB.submatrix e.symm)

/-- Trace monotonicity: `M ⪰ 0` and `P₂ ⪰ P₁` imply `tr(M * P₁) ≤ tr(M * P₂)`. -/
theorem posSemidef_trace_mul_le {ι : Type*} [Fintype ι]
    {M P₁ P₂ : Matrix ι ι ℝ} (hM : M.PosSemidef) (hP : (P₂ - P₁).PosSemidef) :
    (M * P₁).trace ≤ (M * P₂).trace := by
  have hdiff : (M * P₂).trace - (M * P₁).trace = (M * (P₂ - P₁)).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  linarith [posSemidef_trace_mul_nonneg hM hP]

lemma eta_mu_eq_detStateMean {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (η : DRMPCDecision d m N)
    (hmu0 : η.mu 0 = x₀)
    (hmuSucc : ∀ t : Fin N, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t) :
    ∀ t : Fin (N + 1), η.mu t = detStateMean dyn η.toPolicy x₀ t.1 := by
  intro ⟨t, ht⟩
  induction t with
  | zero => exact hmu0
  | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le (Nat.lt_succ_iff.mp ht)
      have hsucc := hmuSucc ⟨k, hkN⟩
      have heq_idx : (⟨k, hkN⟩ : Fin N).succ = ⟨k + 1, ht⟩ := rfl
      have hcast_idx : (⟨k, hkN⟩ : Fin N).castSucc = ⟨k, Nat.lt_succ_of_lt hkN⟩ := rfl
      rw [heq_idx, hcast_idx] at hsucc
      rw [hsucc, detStateMean_succ_of_lt dyn η.toPolicy x₀ hkN, ih (Nat.lt_succ_of_lt hkN)]
      rfl

/-- Helper induction for constant noise sequence `fun _ ↦ σbar` proving
`η.Sx t ⪰ trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) t` and `η.Sx t ≻ 0` for `t ≥ 1`. -/
private theorem cov_loewner_dominance_bar {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (x₀ : Fin d → ℝ)
    {σbar : Fin q → ℝ} (hσbar : ∀ j, 0 ≤ σbar j)
    (η : DRMPCDecision d m N)
    (hmu0 : η.mu 0 = x₀)
    (hmuSucc : ∀ t : Fin N, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t)
    (hSx0 : η.Sx 0 = 0)
    (hSxSymm : ∀ t : Fin (N + 1), (η.Sx t).IsSymm)
    (hCovLMI : IsDRMPCCovLMIFeasibleAt dyn x₀ σbar η) :
    ∀ t : Fin (N + 1),
      (η.Sx t - trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) t.1).PosSemidef ∧
      (0 < t.1 → (η.Sx t).PosDef) := by
  have hmuEq := eta_mu_eq_detStateMean dyn x₀ η hmu0 hmuSucc
  intro ⟨t, ht⟩
  induction t with
  | zero =>
      change (η.Sx 0 - trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) 0).PosSemidef ∧
        (0 < (0 : ℕ) → (η.Sx 0).PosDef)
      rw [hSx0, trueStateCov_zero, sub_self]
      exact ⟨Matrix.PosSemidef.zero, fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
  | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le (Nat.lt_succ_iff.mp ht)
      obtain ⟨ih_psd, _⟩ := ih (Nat.lt_succ_of_lt hkN)
      have hM_pd_to_Sx : ∀ C : Matrix (Fin d) (Fin d) ℝ, C.PosSemidef →
          ((η.Sx ⟨k + 1, ht⟩) - C).PosDef → (η.Sx ⟨k + 1, ht⟩).PosDef := by
        intro C hC hdiff
        have hadd : η.Sx ⟨k + 1, ht⟩ = (η.Sx ⟨k + 1, ht⟩ - C) + C := by abel
        rw [hadd]
        exact hdiff.add_posSemidef hC
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hlmi := ((isDRMPCCovLMIFeasibleAt_def dyn x₀ σbar η).mp hCovLMI).1 hkN
        rw [posDef_covInitLMI_iff dyn _ x₀ (η.uBar ⟨0, hkN⟩) hσbar] at hlmi
        dsimp only at hlmi
        have htrue1 : trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) 1 =
            ∑ j : Fin q, σbar j • Matrix.vecMulVec
              (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ η.uBar ⟨0, hkN⟩)
              (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ η.uBar ⟨0, hkN⟩) := by
          rw [trueStateCov_succ_of_lt dyn η.toPolicy x₀ _ hkN, trueStateCov_zero, detStateMean_zero]
          simp [DRMPCDecision.toPolicy_uBar]
        rw [← htrue1] at hlmi
        have hC_psd : (trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) 1).PosSemidef :=
          posSemidef_trueStateCov dyn η.toPolicy x₀ (fun _ j ↦ hσbar j) 1
        exact ⟨hlmi.posSemidef, fun _ ↦ hM_pd_to_Sx _ hC_psd hlmi⟩
      · have hlmi := ((isDRMPCCovLMIFeasibleAt_def dyn x₀ σbar η).mp hCovLMI).2 ⟨k, hkN⟩ hkpos
        have hkSymm : (η.Sx ⟨k, Nat.lt_succ_of_lt hkN⟩).IsSymm :=
          hSxSymm ⟨k, Nat.lt_succ_of_lt hkN⟩
        have hlmi' := (posDef_covUpdateLMI_iff dyn hkSymm (η.U ⟨k, hkN⟩)
          (η.mu ⟨k, Nat.lt_succ_of_lt hkN⟩) (η.uBar ⟨k, hkN⟩) hσbar).mp hlmi
        dsimp only at hlmi'
        rcases hlmi' with ⟨hkPD, hSchur⟩
        set Sxk := η.Sx ⟨k, Nat.lt_succ_of_lt hkN⟩
        set Kk := η.U ⟨k, hkN⟩ * Sxk⁻¹
        have hK_eq : η.toPolicy.K ⟨k, hkN⟩ = Kk := η.toPolicy_K_pos hkpos
        have hmu_k : η.mu ⟨k, Nat.lt_succ_of_lt hkN⟩ = detStateMean dyn η.toPolicy x₀ k :=
          hmuEq ⟨k, Nat.lt_succ_of_lt hkN⟩
        have hSxkUnit : IsUnit Sxk.det := hkPD.det_pos.ne'.isUnit
        have hCbar_cong : ∀ j : Fin q,
            (dyn.C j * Sxk + dyn.D j * η.U ⟨k, hkN⟩) * Sxk⁻¹ *
              (dyn.C j * Sxk + dyn.D j * η.U ⟨k, hkN⟩)ᵀ =
            (dyn.C j + dyn.D j * Kk) * Sxk * (dyn.C j + dyn.D j * Kk)ᵀ := by
          intro j
          have h1 : dyn.C j * Sxk + dyn.D j * η.U ⟨k, hkN⟩ =
              (dyn.C j + dyn.D j * Kk) * Sxk := by
            rw [Matrix.add_mul, Matrix.mul_assoc]
            dsimp only [Kk]
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sxk hSxkUnit, Matrix.mul_one]
          have hright : Sxk⁻¹ * (Sxk * (dyn.C j + dyn.D j * Kk)ᵀ) =
              (dyn.C j + dyn.D j * Kk)ᵀ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Sxk hSxkUnit, Matrix.one_mul]
          rw [h1, Matrix.transpose_mul, hkSymm.eq,
            Matrix.mul_assoc ((dyn.C j + dyn.D j * Kk) * Sxk), hright]
        simp_rw [hCbar_cong] at hSchur
        set SkTrue := trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) k
        set Abar := dyn.A + dyn.B * Kk
        set Dbar := fun j ↦ dyn.C j *ᵥ detStateMean dyn η.toPolicy x₀ k +
          dyn.D j *ᵥ η.uBar ⟨k, hkN⟩
        have htrue_succ : trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) (k + 1) =
            Abar * SkTrue * Abarᵀ +
              (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * SkTrue *
                (dyn.C j + dyn.D j * Kk)ᵀ)) +
              ∑ j : Fin q, σbar j • Matrix.vecMulVec (Dbar j) (Dbar j) := by
          rw [trueStateCov_succ_of_lt dyn η.toPolicy x₀ _ hkN, hK_eq]
          rfl
        have hgap : (Abar * Sxk * Abarᵀ +
            (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * Sxk *
              (dyn.C j + dyn.D j * Kk)ᵀ)) +
            ∑ j : Fin q, σbar j • Matrix.vecMulVec (Dbar j) (Dbar j)) -
            trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) (k + 1) =
            Abar * (Sxk - SkTrue) * Abarᵀ +
            ∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * (Sxk - SkTrue) *
              (dyn.C j + dyn.D j * Kk)ᵀ) := by
          rw [htrue_succ]
          have hA : Abar * Sxk * Abarᵀ - Abar * SkTrue * Abarᵀ =
              Abar * (Sxk - SkTrue) * Abarᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
          have hC : (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * Sxk *
                (dyn.C j + dyn.D j * Kk)ᵀ)) -
              (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * SkTrue *
                (dyn.C j + dyn.D j * Kk)ᵀ)) =
              ∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * (Sxk - SkTrue) *
                (dyn.C j + dyn.D j * Kk)ᵀ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
          rw [← hA, ← hC]
          abel
        have hgap_psd : (Abar * (Sxk - SkTrue) * Abarᵀ +
            ∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * (Sxk - SkTrue) *
              (dyn.C j + dyn.D j * Kk)ᵀ)).PosSemidef :=
          (posSemidef_congruence Abar ih_psd).add
            (Matrix.posSemidef_sum Finset.univ fun j _ ↦
              (posSemidef_congruence _ ih_psd).smul (hσbar j))
        have hSchur' : (η.Sx ⟨k + 1, ht⟩ -
            (Abar * Sxk * Abarᵀ +
              (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * Sxk *
                (dyn.C j + dyn.D j * Kk)ᵀ)) +
              ∑ j : Fin q, σbar j • Matrix.vecMulVec (Dbar j) (Dbar j))).PosDef := by
          have hsucc_idx : (⟨k, hkN⟩ : Fin N).succ = ⟨k + 1, ht⟩ := rfl
          rw [← hsucc_idx]
          simpa only [Dbar, Abar, Sxk, Kk, ← hmu_k] using hSchur
        have hdiff_eq : η.Sx ⟨k + 1, ht⟩ - trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) (k + 1) =
            (η.Sx ⟨k + 1, ht⟩ -
              (Abar * Sxk * Abarᵀ +
                (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * Sxk *
                  (dyn.C j + dyn.D j * Kk)ᵀ)) +
                ∑ j : Fin q, σbar j • Matrix.vecMulVec (Dbar j) (Dbar j))) +
            (Abar * (Sxk - SkTrue) * Abarᵀ +
              ∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * Kk) * (Sxk - SkTrue) *
                (dyn.C j + dyn.D j * Kk)ᵀ)) := by
          rw [← hgap]
          abel
        have hdiff_pd : (η.Sx ⟨k + 1, ht⟩ -
            trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) (k + 1)).PosDef := by
          rw [hdiff_eq]
          exact hSchur'.add_posSemidef hgap_psd
        have hC_psd : (trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) (k + 1)).PosSemidef :=
          posSemidef_trueStateCov dyn η.toPolicy x₀ (fun _ j ↦ hσbar j) (k + 1)
        exact ⟨hdiff_pd.posSemidef, fun _ ↦ hM_pd_to_Sx _ hC_psd hdiff_pd⟩

/-- Core inductive Loewner upper-bound theorem: if `η` satisfies the mean recursion and the
covariance LMIs at an upper-bound variance vector `σbar` (with `σSeq t j ≤ σbar j`), then for
every `t ≤ N`, `η.Sx t ⪰ trueStateCov dyn η.toPolicy x₀ σSeq t` (with strict `η.Sx t ≻ 0` for
`t ≥ 1`). -/
theorem cov_loewner_dominance_of_covLMIFeasible {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (x₀ : Fin d → ℝ)
    {σbar : Fin q → ℝ} (hσbar : ∀ j, 0 ≤ σbar j)
    {σSeq : ℕ → (Fin q → ℝ)} (hσ₀ : ∀ t j, 0 ≤ σSeq t j) (hσ_le : ∀ t j, σSeq t j ≤ σbar j)
    (η : DRMPCDecision d m N)
    (hmu0 : η.mu 0 = x₀)
    (hmuSucc : ∀ t : Fin N, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t)
    (hSx0 : η.Sx 0 = 0)
    (hSxSymm : ∀ t : Fin (N + 1), (η.Sx t).IsSymm)
    (hCovLMI : IsDRMPCCovLMIFeasibleAt dyn x₀ σbar η) :
    ∀ t : Fin (N + 1),
      (η.Sx t - trueStateCov dyn η.toPolicy x₀ σSeq t.1).PosSemidef ∧
      (0 < t.1 → (η.Sx t).PosDef) := by
  intro t
  have hbar := cov_loewner_dominance_bar dyn x₀ hσbar η hmu0 hmuSucc hSx0 hSxSymm hCovLMI t
  have hmono := trueStateCov_mono dyn η.toPolicy x₀ hσ₀ hσ_le t.1
  have hsub : η.Sx t - trueStateCov dyn η.toPolicy x₀ σSeq t.1 =
      (η.Sx t - trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) t.1) +
        (trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σbar) t.1 -
          trueStateCov dyn η.toPolicy x₀ σSeq t.1) := by
    abel
  refine ⟨?_, hbar.2⟩
  rw [hsub]
  exact hbar.1.add hmono

/-- Monotonicity of `expectedStateActionUpper Sx K mu uBar` in the state covariance `Sx`. -/
theorem expectedStateActionUpper_mono_cov {d m : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : (S₂ - S₁).PosSemidef) (K : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    (expectedStateActionUpper S₂ K mu uBar -
      expectedStateActionUpper S₁ K mu uBar).PosSemidef := by
  let M : Matrix (Fin d ⊕ Fin m) (Fin d) ℝ := Matrix.fromRows 1 K
  have hcong : expectedStateActionUpper S₂ K mu uBar -
      expectedStateActionUpper S₁ K mu uBar = M * (S₂ - S₁) * Mᵀ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [M, expectedStateActionUpper_def, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.add_apply, add_sub_add_right_eq_sub, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromRows_apply_inl, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
    · simp only [M, expectedStateActionUpper_def, Matrix.sub_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.add_apply, add_sub_add_right_eq_sub, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromRows_apply_inl, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.fromRows_apply_inr,
        Finset.sum_sub_distrib, sub_mul]
    · simp only [M, expectedStateActionUpper_def, Matrix.sub_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.add_apply, add_sub_add_right_eq_sub, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_sub_distrib, mul_sub]
      simp
    · simp only [M, expectedStateActionUpper_def, Matrix.sub_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, add_sub_add_right_eq_sub, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromRows_apply_inr, Finset.sum_sub_distrib, mul_sub, sub_mul]
  rw [hcong]
  exact posSemidef_congruence M hS

/-- Exact second moment of the concatenated state-action vector `(x_t, u_t)` under any
`DRMPCNoiseModel` equals `expectedStateActionUpper (vecCov M.P x_t) (pol.K t) (vecMean M.P x_t)
(pol.uBar t)`. -/
theorem stateAction_secondMoment_eq_expectedStateActionUpper {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) (t : Fin N) :
    let xt := closedLoopStateTraj dyn pol M.P x₀ M.w t.1
    let ut := closedLoopControlTraj dyn pol M.P x₀ M.w t
    let ht : M.Ω → Fin (d + m) → ℝ := fun ω ↦ concatStateAction (xt ω) (ut ω)
    (vecSecondMoment M.P ht).submatrix finSumFinEquiv finSumFinEquiv =
      expectedStateActionUpper (vecCov M.P xt) (pol.K t) (vecMean M.P xt) (pol.uBar t) := by
  intro xt ut ht
  have hxL2 : ∀ i, MemLp (fun ω ↦ xt ω i) 2 M.P :=
    memLp_two_closedLoopStateTraj dyn pol M.P x₀ M.w M.hwMeas M.hwL2
      (closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep) t.1
  have hL2_dx : ∀ i, MemLp (fun ω ↦ xt ω i - vecMean M.P xt i) 2 M.P :=
    fun i ↦ (hxL2 i).sub (memLp_const _)
  have hmean_dx : ∀ i, ∫ ω, xt ω i - vecMean M.P xt i ∂M.P = 0 := by
    intro i
    rw [integral_sub ((hxL2 i).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, vecMean_apply, sub_self]
  have hcov_apply : ∀ r s, vecCov M.P xt r s =
      ∫ ω, (xt ω r - vecMean M.P xt r) * (xt ω s - vecMean M.P xt s) ∂M.P :=
    fun r s ↦ vecCov_apply M.P xt r s
  have hsec_xt : ∀ r s, ∫ ω, xt ω r * xt ω s ∂M.P =
      vecCov M.P xt r s + vecMean M.P xt r * vecMean M.P xt s := by
    intro r s
    have h := congrFun (congrFun (vecSecondMoment_eq_vecCov_add M.P hxL2) r) s
    simpa [vecSecondMoment_apply, Matrix.vecMulVec_apply] using h
  have hu_dx : ∀ ω j, ut ω j =
      pol.uBar t j + ∑ r : Fin d, pol.K t j r * (xt ω r - vecMean M.P xt r) := by
    intro ω j
    dsimp only [ut, xt]
    rw [closedLoopControlTraj_def, closedLoopControl_def]
    simp [Matrix.mulVec, dotProduct]
  have hint_prod : ∀ i s, Integrable (fun ω ↦ (xt ω i - vecMean M.P xt i) *
      (xt ω s - vecMean M.P xt s)) M.P :=
    integrable_centered_mul_of_memLp M.P hxL2
  have hxt_dx : ∀ i r, ∫ ω, xt ω i * (xt ω r - vecMean M.P xt r) ∂M.P = vecCov M.P xt i r := by
    intro i r
    have heq : ∀ ω, xt ω i * (xt ω r - vecMean M.P xt r) =
        (xt ω i - vecMean M.P xt i) * (xt ω r - vecMean M.P xt r) +
          vecMean M.P xt i * (xt ω r - vecMean M.P xt r) := fun ω ↦ by ring
    simp_rw [heq]
    rw [integral_add (hint_prod i r) (((hL2_dx r).integrable one_le_two).const_mul _),
      integral_const_mul, hmean_dx r, mul_zero, add_zero, ← hcov_apply i r]
  have hdx_dx : ∀ i r, ∫ ω, (xt ω i - vecMean M.P xt i) * (xt ω r - vecMean M.P xt r) ∂M.P =
      vecCov M.P xt i r := fun i r ↦ (hcov_apply i r).symm
  ext p q'
  simp only [Matrix.submatrix_apply, vecSecondMoment_apply, expectedStateActionUpper_def]
  have hht_inl : ∀ ω i, ht ω (finSumFinEquiv (Sum.inl i)) = xt ω i := by
    intro ω i
    simp [ht, concatStateAction_def, Fin.append_left]
  have hht_inr : ∀ ω j, ht ω (finSumFinEquiv (Sum.inr j)) = ut ω j := by
    intro ω j
    simp [ht, concatStateAction_def, Fin.append_right]
  rcases p with i | i <;> rcases q' with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.vecMulVec_apply, hht_inl]
    exact hsec_xt i j
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.vecMulVec_apply,
      hht_inl, hht_inr, Matrix.mul_apply, Matrix.transpose_apply]
    have hexp : ∀ ω, xt ω i * ut ω j =
        pol.uBar t j * xt ω i +
          ∑ r : Fin d, pol.K t j r * (xt ω i * (xt ω r - vecMean M.P xt r)) := by
      intro ω; rw [hu_dx ω j, mul_add, Finset.mul_sum]; refine congrArg₂ (· + ·) (mul_comm _ _) ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hint1 : Integrable (fun ω ↦ pol.uBar t j * xt ω i) M.P :=
      ((hxL2 i).integrable one_le_two).const_mul _
    have hint2 : Integrable (fun ω ↦ ∑ r : Fin d, pol.K t j r *
        (xt ω i * (xt ω r - vecMean M.P xt r))) M.P :=
      integrable_finsetSum _ fun r _ ↦ ((hxL2 i).integrable_mul (hL2_dx r)).const_mul _
    simp_rw [hexp]
    rw [integral_add hint1 hint2, integral_const_mul, ← vecMean_apply M.P xt i,
      integral_finsetSum (s := Finset.univ)
        (f := fun r ω ↦ pol.K t j r * (xt ω i * (xt ω r - vecMean M.P xt r)))
        fun r _ ↦ ((hxL2 i).integrable_mul (hL2_dx r)).const_mul _]
    simp_rw [integral_const_mul, hxt_dx i]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ (mul_comm _ _)
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.vecMulVec_apply,
      hht_inl, hht_inr, Matrix.mul_apply]
    have hexp : ∀ ω, ut ω i * xt ω j =
        pol.uBar t i * xt ω j +
          ∑ r : Fin d, pol.K t i r * (xt ω j * (xt ω r - vecMean M.P xt r)) := by
      intro ω; rw [hu_dx ω i, add_mul, Finset.sum_mul]; refine congrArg₂ (· + ·) rfl ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hint1 : Integrable (fun ω ↦ pol.uBar t i * xt ω j) M.P :=
      ((hxL2 j).integrable one_le_two).const_mul _
    have hint2 : Integrable (fun ω ↦ ∑ r : Fin d, pol.K t i r *
        (xt ω j * (xt ω r - vecMean M.P xt r))) M.P :=
      integrable_finsetSum _ fun r _ ↦ ((hxL2 j).integrable_mul (hL2_dx r)).const_mul _
    have hint2_int : ∫ ω, (∑ r : Fin d, pol.K t i r * (xt ω j * (xt ω r - vecMean M.P xt r))) ∂M.P =
        ∑ r : Fin d, pol.K t i r * vecCov M.P xt j r := by
      rw [integral_finsetSum (s := Finset.univ)
        (f := fun r ω ↦ pol.K t i r * (xt ω j * (xt ω r - vecMean M.P xt r)))
        fun r _ ↦ ((hxL2 j).integrable_mul (hL2_dx r)).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, hxt_dx j r]
    simp_rw [hexp]
    rw [integral_add hint1 hint2, integral_const_mul, ← vecMean_apply M.P xt j, hint2_int]
    simp_rw [(isSymm_vecCov M.P xt).apply j _]
    rw [add_comm]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.vecMulVec_apply,
      hht_inr, Matrix.mul_apply, Matrix.transpose_apply]
    have hexp : ∀ ω, ut ω i * ut ω j =
        pol.uBar t i * pol.uBar t j +
          (∑ r : Fin d, (pol.uBar t i * pol.K t j r + pol.uBar t j * pol.K t i r) *
            (xt ω r - vecMean M.P xt r)) +
          ∑ r : Fin d, ∑ s : Fin d,
            (pol.K t i r * pol.K t j s) *
              ((xt ω r - vecMean M.P xt r) * (xt ω s - vecMean M.P xt s)) := by
      intro ω
      rw [hu_dx ω i, hu_dx ω j]
      have hcross :
          pol.uBar t i * (∑ s : Fin d, pol.K t j s * (xt ω s - vecMean M.P xt s)) +
            (∑ r : Fin d, pol.K t i r * (xt ω r - vecMean M.P xt r)) * pol.uBar t j =
          ∑ r : Fin d, (pol.uBar t i * pol.K t j r + pol.uBar t j * pol.K t i r) *
            (xt ω r - vecMean M.P xt r) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hquad :
          (∑ r : Fin d, pol.K t i r * (xt ω r - vecMean M.P xt r)) *
            (∑ s : Fin d, pol.K t j s * (xt ω s - vecMean M.P xt s)) =
          ∑ r : Fin d, ∑ s : Fin d, (pol.K t i r * pol.K t j s) *
            ((xt ω r - vecMean M.P xt r) * (xt ω s - vecMean M.P xt s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      linarith
    let fA : M.Ω → ℝ := fun _ ↦ pol.uBar t i * pol.uBar t j
    let fB : M.Ω → ℝ := fun ω ↦ ∑ r : Fin d,
      (pol.uBar t i * pol.K t j r + pol.uBar t j * pol.K t i r) *
        (xt ω r - vecMean M.P xt r)
    let fC : M.Ω → ℝ := fun ω ↦ ∑ r : Fin d, ∑ s : Fin d,
      (pol.K t i r * pol.K t j s) *
        ((xt ω r - vecMean M.P xt r) * (xt ω s - vecMean M.P xt s))
    have hintA : Integrable fA M.P := integrable_const _
    have hintB : Integrable fB M.P :=
      integrable_finsetSum _ fun r _ ↦ ((hL2_dx r).integrable one_le_two).const_mul _
    have hintC : Integrable fC M.P :=
      integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
        (hint_prod r s).const_mul _
    have hsplit : ∫ ω, ut ω i * ut ω j ∂M.P =
        (∫ ω, fA ω ∂M.P + ∫ ω, fB ω ∂M.P) + ∫ ω, fC ω ∂M.P := by
      have hcongr : ∫ ω, ut ω i * ut ω j ∂M.P = ∫ ω, (fA ω + fB ω) + fC ω ∂M.P :=
        integral_congr_ae (Filter.Eventually.of_forall hexp)
      rw [hcongr,
        integral_add (f := fun ω ↦ fA ω + fB ω) (g := fC) (hintA.add hintB) hintC,
        integral_add (f := fA) (g := fB) hintA hintB]
    have hA_val : ∫ ω, fA ω ∂M.P = pol.uBar t i * pol.uBar t j := by
      simp [fA]
    have hB_val : ∫ ω, fB ω ∂M.P = 0 := by
      dsimp only [fB]
      rw [integral_finsetSum (s := Finset.univ)
        (f := fun r ω ↦ (pol.uBar t i * pol.K t j r + pol.uBar t j * pol.K t i r) *
          (xt ω r - vecMean M.P xt r))
        fun r _ ↦ ((hL2_dx r).integrable one_le_two).const_mul _]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [integral_const_mul, hmean_dx r, mul_zero]
    have hC_val : ∫ ω, fC ω ∂M.P =
        ∑ r : Fin d, ∑ s : Fin d, (pol.K t i r * pol.K t j s) * vecCov M.P xt r s := by
      dsimp only [fC]
      rw [integral_finsetSum (s := Finset.univ)
        (f := fun r ω ↦ ∑ s : Fin d, (pol.K t i r * pol.K t j s) *
          ((xt ω r - vecMean M.P xt r) * (xt ω s - vecMean M.P xt s)))
        fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hint_prod r s).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum (s := Finset.univ)
        (f := fun s ω ↦ (pol.K t i r * pol.K t j s) *
          ((xt ω r - vecMean M.P xt r) * (xt ω s - vecMean M.P xt s)))
        fun s _ ↦ (hint_prod r s).const_mul _]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul, hdx_dx r s]
    rw [hsplit, hA_val, hB_val, hC_val, add_zero, add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma memLp_finsetSum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (∑ i ∈ s, f i) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma memLp_closedLoopControlTraj {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) (t : Fin N) (j : Fin m) :
    MemLp (fun ω ↦ closedLoopControlTraj dyn pol M.P x₀ M.w t ω j) 2 M.P := by
  have hxL2 : ∀ i, MemLp (fun ω ↦ closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω i) 2 M.P :=
    memLp_two_closedLoopStateTraj dyn pol M.P x₀ M.w M.hwMeas M.hwL2
      (closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep) t.1
  have hu : (fun ω ↦ closedLoopControlTraj dyn pol M.P x₀ M.w t ω j) =
      fun ω ↦ pol.uBar t j + ∑ r : Fin d, pol.K t j r *
        (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω r -
          vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) r) := by
    ext ω
    rw [closedLoopControlTraj_def, closedLoopControl_def]
    simp [Matrix.mulVec, dotProduct]
  rw [hu]
  refine (memLp_const _).add ?_
  have hsum : (fun ω ↦ ∑ r : Fin d, pol.K t j r *
      (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω r -
        vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) r)) =
      ∑ r : Fin d, fun ω ↦ pol.K t j r *
        (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω r -
          vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) r) := by
    ext ω; simp
  rw [hsum]
  refine memLp_finsetSum Finset.univ fun r _ ↦ ?_
  exact ((hxL2 r).sub (memLp_const _)).const_mul _

lemma memLp_concatStateAction {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) (t : Fin N) (k : Fin (d + m)) :
    MemLp (fun ω ↦ concatStateAction
      (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω)
      (closedLoopControlTraj dyn pol M.P x₀ M.w t ω) k) 2 M.P := by
  have hxL2 := memLp_two_closedLoopStateTraj dyn pol M.P x₀ M.w M.hwMeas M.hwL2
    (closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep) t.1
  have huL2 := memLp_closedLoopControlTraj dyn pol M x₀ t
  rcases hidx : finSumFinEquiv.symm k with i | j
  · have hk : k = finSumFinEquiv (Sum.inl i) := finSumFinEquiv.symm_apply_eq.mp hidx
    subst hk
    simpa [concatStateAction_def, Fin.append_left] using hxL2 i
  · have hk : k = finSumFinEquiv (Sum.inr j) := finSumFinEquiv.symm_apply_eq.mp hidx
    subst hk
    simpa [concatStateAction_def, Fin.append_right] using huL2 j

lemma vecCov_add_mean_eq_secondMoment {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → (Fin d → ℝ)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecCov P X + Matrix.vecMulVec (vecMean P X) (vecMean P X) = vecSecondMoment P X :=
  (vecSecondMoment_eq_vecCov_add P hX).symm

private lemma integrable_quadForm_of_memLp {k : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Matrix (Fin k) (Fin k) ℝ)
    (f : Fin k → ℝ) {Z : Ω → (Fin k → ℝ)} (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) :
    Integrable (fun ω ↦ Z ω ⬝ᵥ (M *ᵥ Z ω) + f ⬝ᵥ Z ω) P := by
  have hint_ij : ∀ i j : Fin k, Integrable (fun ω ↦ Z ω i * (M i j * Z ω j)) P := fun i j ↦ by
    have hmul : (fun ω ↦ Z ω i * (M i j * Z ω j)) = fun ω ↦ M i j * (Z ω i * Z ω j) := by
      ext ω; ring
    rw [hmul]
    exact (integrable_mul_of_memLp P hZ i j).const_mul (M i j)
  have hint1 : Integrable (fun ω ↦ Z ω ⬝ᵥ (M *ᵥ Z ω)) P := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
  have hint2 : Integrable (fun ω ↦ f ⬝ᵥ Z ω) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun i _ ↦ ((hZ i).integrable one_le_two).const_mul (f i)
  exact hint1.add hint2

lemma posSemidef_stateMomentBlock_sub {d m : ℕ}
    {P Q : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ} (hPQ : (P - Q).PosSemidef) :
    (stateMomentBlock P - stateMomentBlock Q).PosSemidef := by
  have heq : stateMomentBlock P - stateMomentBlock Q = (P - Q).submatrix Sum.inl Sum.inl := by
    ext i j
    simp [stateMomentBlock_apply]
  rw [heq]
  exact hPQ.submatrix Sum.inl

lemma posSemidef_actionMomentBlock_sub {d m : ℕ}
    {P Q : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ} (hPQ : (P - Q).PosSemidef) :
    (actionMomentBlock P - actionMomentBlock Q).PosSemidef := by
  have heq : actionMomentBlock P - actionMomentBlock Q = (P - Q).submatrix Sum.inr Sum.inr := by
    ext i j
    simp [actionMomentBlock_apply]
  rw [heq]
  exact hPQ.submatrix Sum.inr

lemma stateSecondMoment_eq_stateMomentBlock_concat {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) (t : Fin N) :
    vecSecondMoment M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) =
      stateMomentBlock ((vecSecondMoment M.P
        (fun ω ↦ concatStateAction
          (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω)
          (closedLoopControlTraj dyn pol M.P x₀ M.w t ω))).submatrix
        finSumFinEquiv finSumFinEquiv) := by
  ext i j
  simp [stateMomentBlock_apply, vecSecondMoment_apply, concatStateAction_def, Fin.append_left]

lemma controlSecondMoment_eq_actionMomentBlock_concat {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) (t : Fin N) :
    vecSecondMoment M.P (closedLoopControlTraj dyn pol M.P x₀ M.w t) =
      actionMomentBlock ((vecSecondMoment M.P
        (fun ω ↦ concatStateAction
          (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω)
          (closedLoopControlTraj dyn pol M.P x₀ M.w t ω))).submatrix
        finSumFinEquiv finSumFinEquiv) := by
  ext i j
  simp [actionMomentBlock_apply, vecSecondMoment_apply, concatStateAction_def, Fin.append_right]

lemma vecMean_closedLoopControlTraj_eq {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) (t : Fin N) :
    vecMean M.P (closedLoopControlTraj dyn pol M.P x₀ M.w t) = pol.uBar t := by
  have hxL2 := memLp_two_closedLoopStateTraj dyn pol M.P x₀ M.w M.hwMeas M.hwL2
    (closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep) t.1
  ext j
  rw [vecMean_apply]
  have hu : (fun ω ↦ closedLoopControlTraj dyn pol M.P x₀ M.w t ω j) =
      fun ω ↦ pol.uBar t j + ∑ r : Fin d, pol.K t j r *
        (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω r -
          vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) r) := by
    ext ω
    rw [closedLoopControlTraj_def, closedLoopControl_def]
    simp [Matrix.mulVec, dotProduct]
  have hint_r : ∀ r : Fin d, Integrable (fun ω ↦ pol.K t j r *
      (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω r -
        vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) r)) M.P :=
    fun r ↦ (((hxL2 r).integrable one_le_two).sub (integrable_const _)).const_mul _
  rw [hu, integral_add (integrable_const _) (integrable_finsetSum _ fun r _ ↦ hint_r r),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun r _ ↦ hint_r r]
  have hzero : ∑ r : Fin d, ∫ ω, pol.K t j r *
      (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω r -
        vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1) r) ∂M.P = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul,
      integral_sub ((hxL2 r).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, vecMean_apply, sub_self, mul_zero]
  rw [hzero, add_zero]

theorem expectedHorizonCost_eq_trace_sum {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (hQ : obj.Q.IsSymm) (hR : obj.R.IsSymm) (hS : obj.S.IsSymm)
    (pol : AffineDeviationPolicy d m N)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (M : DRMPCNoiseModel q N sigmaHatW gamma)
    (x₀ : Fin d → ℝ) :
    expectedHorizonCost dyn obj pol M.P x₀ M.w =
      (obj.S * vecSecondMoment M.P (closedLoopStateTraj dyn pol M.P x₀ M.w N)).trace +
        ∑ t : Fin N,
          ((obj.Q * vecSecondMoment M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1)).trace +
           (obj.R * vecSecondMoment M.P (closedLoopControlTraj dyn pol M.P x₀ M.w t)).trace) := by
  have hind := closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep
  have hxL2 := memLp_two_closedLoopStateTraj dyn pol M.P x₀ M.w M.hwMeas M.hwL2 hind
  have huL2 := memLp_closedLoopControlTraj dyn pol M x₀
  have hIntN : Integrable (fun ω ↦
      closedLoopStateTraj dyn pol M.P x₀ M.w N ω ⬝ᵥ
        (obj.S *ᵥ closedLoopStateTraj dyn pol M.P x₀ M.w N ω)) M.P := by
    simpa only [zero_dotProduct, add_zero] using
      integrable_quadForm_of_memLp M.P obj.S 0 (hxL2 N)
  have hIntX : ∀ t : Fin N, Integrable (fun ω ↦
      closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω ⬝ᵥ
        (obj.Q *ᵥ closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω)) M.P := fun t ↦ by
    simpa only [zero_dotProduct, add_zero] using
      integrable_quadForm_of_memLp M.P obj.Q 0 (hxL2 t.1)
  have hIntU : ∀ t : Fin N, Integrable (fun ω ↦
      closedLoopControlTraj dyn pol M.P x₀ M.w t ω ⬝ᵥ
        (obj.R *ᵥ closedLoopControlTraj dyn pol M.P x₀ M.w t ω)) M.P := fun t ↦ by
    simpa only [zero_dotProduct, add_zero] using
      integrable_quadForm_of_memLp M.P obj.R 0 (huL2 t)
  rw [expectedHorizonCost_def]
  simp_rw [realizedHorizonCost_def]
  have hIntSum : Integrable (fun ω ↦ ∑ t : Fin N,
      (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω ⬝ᵥ
        (obj.Q *ᵥ closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω) +
      closedLoopControlTraj dyn pol M.P x₀ M.w t ω ⬝ᵥ
        (obj.R *ᵥ closedLoopControlTraj dyn pol M.P x₀ M.w t ω))) M.P :=
    integrable_finsetSum _ fun t _ ↦ (hIntX t).add (hIntU t)
  rw [integral_add hIntN hIntSum,
    integral_finsetSum (s := Finset.univ)
      (f := fun (t : Fin N) ω ↦
        closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω ⬝ᵥ
          (obj.Q *ᵥ closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω) +
        closedLoopControlTraj dyn pol M.P x₀ M.w t ω ⬝ᵥ
          (obj.R *ᵥ closedLoopControlTraj dyn pol M.P x₀ M.w t ω))
      fun t _ ↦ (hIntX t).add (hIntU t)]
  congr 1
  · have htr := integral_quadForm_eq_trace_mul_secondMoment M.P hS 0 (hxL2 N)
    rw [vecCov_add_mean_eq_secondMoment M.P (hxL2 N)] at htr
    simpa only [zero_dotProduct, add_zero] using htr
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_add (hIntX t) (hIntU t)]
    have htrX := integral_quadForm_eq_trace_mul_secondMoment M.P hQ 0 (hxL2 t.1)
    have htrU := integral_quadForm_eq_trace_mul_secondMoment M.P hR 0 (huL2 t)
    rw [vecCov_add_mean_eq_secondMoment M.P (hxL2 t.1)] at htrX
    rw [vecCov_add_mean_eq_secondMoment M.P (huL2 t)] at htrU
    simpa only [zero_dotProduct, add_zero] using congrArg₂ (· + ·) htrX htrU

/-- Soundness of `\eqref{eq:SDSIP_DRMPC}` (`Main_Results.tex`): if `η` is feasible for
`IsDRMPCSISDPFeasible` with positive empirical variance `0 < gamma`, `0 < sigmaHatW j`,
positive-semidefinite weights `Q, R, S, H_l, H_l^x, M_F`, then `η.toPolicy` is feasible
for `\eqref{eq:DRMPC}` (`IsDRMPCFeasible`) and satisfies
`worstCaseExpectedCost ≤ drmpcSISDPObjective obj η`. -/
theorem drmpcSISDP_sound {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (hQ : obj.Q.PosSemidef) (hR : obj.R.PosSemidef) (hS : obj.S.PosSemidef)
    (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (hcSA : ∀ l, (cSA l).H.PosSemidef)
    (cS : Fin L₂ → StateQuadConstraint d)
    (hcS : ∀ l, (cS l).Hx.PosSemidef)
    (MF : Matrix (Fin d) (Fin d) ℝ) (hMF : MF.PosSemidef) (α : ℝ)
    {η : DRMPCDecision d m N}
    (hη : IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η) :
    IsDRMPCFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η.toPolicy ∧
      worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ η.toPolicy ≤
        (drmpcSISDPObjective obj η : EReal) := by
  obtain ⟨hstruct, hcovAll⟩ := (isDRMPCSISDPFeasible_def dyn sigmaHatW gamma x₀ cSA cS MF α η).mp hη
  have hbar_pos : (fun j ↦ gamma * sigmaHatW j) ∈ AmbiguityPosCovSet q sigmaHatW gamma := by
    rw [mem_ambiguityPosCovSet_iff]
    exact ⟨fun j ↦ mul_pos hγ (hσHat j), fun _ ↦ le_rfl⟩
  have hCovLMI := hcovAll (fun j ↦ gamma * sigmaHatW j) hbar_pos
  rcases (isDRMPCStructFeasible_def dyn x₀ cSA cS MF α η).mp hstruct with
    ⟨hmu0, hSx0, hU0, hSxSymm, _hPSymm, _hPNxSymm, hmuSucc, hStage, hTerm, hCSA, hCS, hMFtr⟩
  have hmuEq := eta_mu_eq_detStateMean dyn x₀ η hmu0 hmuSucc
  have hbar_nonneg : ∀ j, 0 ≤ gamma * sigmaHatW j := fun j ↦ (mul_pos hγ (hσHat j)).le
  have hModelBounds : ∀ M : DRMPCNoiseModel q N sigmaHatW gamma,
      (∀ t : Fin (N + 1),
        (η.Sx t - vecCov M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1)).PosSemidef ∧
        (0 < t.1 → (η.Sx t).PosDef)) ∧
      (∀ t : Fin N,
        (η.P t - (vecSecondMoment M.P
          (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
            (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω))).submatrix
          finSumFinEquiv finSumFinEquiv).PosSemidef) ∧
      (η.PNx - vecSecondMoment M.P
        (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N)).PosSemidef := by
    intro M
    have hdom := cov_loewner_dominance_of_covLMIFeasible dyn x₀ hbar_nonneg
      (fun t j ↦ M.hwVar_nonneg t j) (fun t j ↦ M.hwVar_le t j)
      η hmu0 hmuSucc hSx0 hSxSymm hCovLMI
    have hcov_dom : ∀ t : Fin (N + 1),
        (η.Sx t - vecCov M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1)).PosSemidef ∧
        (0 < t.1 → (η.Sx t).PosDef) := by
      intro t
      rw [vecCov_eq_trueStateCov dyn η.toPolicy M x₀ t.1 (Nat.lt_succ_iff.mp t.2)]
      exact hdom t
    have hP_dom : ∀ t : Fin N,
        (η.P t - (vecSecondMoment M.P
          (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
            (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω))).submatrix
          finSumFinEquiv finSumFinEquiv).PosSemidef := by
      intro t
      rw [stateAction_secondMoment_eq_expectedStateActionUpper dyn η.toPolicy M x₀ t]
      have hmean_eq : vecMean M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1) =
          η.mu t.castSucc := by
        rw [detStateMean_eq_vecMean dyn η.toPolicy M x₀ t.1 t.2.le]
        exact (hmuEq t.castSucc).symm
      rw [hmean_eq, η.toPolicy_uBar t]
      have hmono := expectedStateActionUpper_mono_cov (hcov_dom t.castSucc).1
        (η.toPolicy.K t) (η.mu t.castSucc) (η.uBar t)
      have hPt : (η.P t - expectedStateActionUpper (η.Sx t.castSucc) (η.toPolicy.K t)
          (η.mu t.castSucc) (η.uBar t)).PosSemidef := by
        rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
        · have ht_idx : t = ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩ := Fin.ext ht0
          have hS0 : η.Sx t.castSucc = 0 := by rw [ht_idx]; exact hSx0
          have hUt0 : η.U t = 0 := by rw [ht_idx]; exact hU0 _
          have hKt0 : η.toPolicy.K t = 0 := by rw [ht_idx]; exact η.toPolicy_K_zero _
          have hst0 := hStage t
          rw [hS0, hUt0, posSemidef_stageMomentLMI_zero] at hst0
          rwa [hS0, hKt0]
        · have hSxPD : (η.Sx t.castSucc).PosDef := (hcov_dom t.castSucc).2 htpos
          have hst := hStage t
          rw [posSemidef_stageMomentLMI_of_posDef _ (hSxSymm t.castSucc) hSxPD] at hst
          rwa [η.toPolicy_K_pos htpos]
      have hdiff : η.P t - expectedStateActionUpper
            (vecCov M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1))
            (η.toPolicy.K t) (η.mu t.castSucc) (η.uBar t) =
          (η.P t - expectedStateActionUpper (η.Sx t.castSucc) (η.toPolicy.K t)
            (η.mu t.castSucc) (η.uBar t)) +
          (expectedStateActionUpper (η.Sx t.castSucc) (η.toPolicy.K t)
            (η.mu t.castSucc) (η.uBar t) -
          expectedStateActionUpper
            (vecCov M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1))
            (η.toPolicy.K t) (η.mu t.castSucc) (η.uBar t)) := by
        abel
      rw [hdiff]
      exact hPt.add hmono
    have hPN_dom : (η.PNx - vecSecondMoment M.P
        (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N)).PosSemidef := by
      have hterm' := (posSemidef_terminalMomentLMI_iff η.PNx
        (η.Sx ⟨N, Nat.lt_succ_self N⟩) (η.mu ⟨N, Nat.lt_succ_self N⟩)).mp hTerm
      have hxNL2 : ∀ i, MemLp (fun ω ↦ closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N ω i) 2 M.P :=
        memLp_two_closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w M.hwMeas M.hwL2
          (closedLoopStateTraj_indep_noise dyn η.toPolicy M.P x₀ M.w M.hwMeas M.hwIndep) N
      rw [vecSecondMoment_eq_vecCov_add M.P hxNL2]
      have hmeanN : vecMean M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N) =
          η.mu ⟨N, Nat.lt_succ_self N⟩ := by
        rw [detStateMean_eq_vecMean dyn η.toPolicy M x₀ N le_rfl, ← hmuEq ⟨N, Nat.lt_succ_self N⟩]
      rw [hmeanN]
      have hsub : η.PNx - (vecCov M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N) +
          Matrix.vecMulVec (η.mu ⟨N, Nat.lt_succ_self N⟩) (η.mu ⟨N, Nat.lt_succ_self N⟩)) =
          (η.PNx - (η.Sx ⟨N, Nat.lt_succ_self N⟩ +
            Matrix.vecMulVec (η.mu ⟨N, Nat.lt_succ_self N⟩) (η.mu ⟨N, Nat.lt_succ_self N⟩))) +
          (η.Sx ⟨N, Nat.lt_succ_self N⟩ -
            vecCov M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N)) := by
        abel
      rw [hsub]
      exact hterm'.add (hcov_dom ⟨N, Nat.lt_succ_self N⟩).1
    exact ⟨hcov_dom, hP_dom, hPN_dom⟩
  refine ⟨?_, ?_⟩
  · rw [isDRMPCFeasible_def]
    intro M
    obtain ⟨_, hP_dom, hPN_dom⟩ := hModelBounds M
    have hind := closedLoopStateTraj_indep_noise dyn η.toPolicy M.P x₀ M.w M.hwMeas M.hwIndep
    have hxL2 := memLp_two_closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w M.hwMeas M.hwL2 hind
    refine ⟨fun t l ↦ ?_, fun t l ↦ ?_, ?_⟩
    · have hZ := memLp_concatStateAction dyn η.toPolicy M x₀ t
      have hmean_h : vecMean M.P (fun ω ↦ concatStateAction
          (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
          (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω)) =
          Sum.elim (η.mu t.castSucc) (η.uBar t) ∘ finSumFinEquiv.symm := by
        ext k
        rw [vecMean_apply]
        rcases hidx : finSumFinEquiv.symm k with i | j
        · have hk : k = finSumFinEquiv (Sum.inl i) := finSumFinEquiv.symm_apply_eq.mp hidx
          subst hk
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          simp only [concatStateAction_def, finSumFinEquiv_apply_left, Fin.append_left]
          have hmt := congrFun (detStateMean_eq_vecMean dyn η.toPolicy M x₀ t.1 t.2.le) i
          rw [vecMean_apply] at hmt
          exact hmt.trans (congrFun (hmuEq t.castSucc).symm i)
        · have hk : k = finSumFinEquiv (Sum.inr j) := finSumFinEquiv.symm_apply_eq.mp hidx
          subst hk
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          simp only [concatStateAction_def, finSumFinEquiv_apply_right, Fin.append_right]
          have hmu := congrFun (vecMean_closedLoopControlTraj_eq dyn η.toPolicy M x₀ t) j
          rw [vecMean_apply, η.toPolicy_uBar t] at hmu
          exact hmu
      have htr_sub : ((cSA l).H * vecSecondMoment M.P (fun ω ↦ concatStateAction
          (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
          (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω))).trace ≤
          (toBlockMatrix (cSA l).H * η.P t).trace := by
        have htr_eq := trace_toBlockMatrix_mul (cSA l).H ((vecSecondMoment M.P
          (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
            (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω))).submatrix
          finSumFinEquiv finSumFinEquiv)
        have hsub_id : ((vecSecondMoment M.P (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
            (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω))).submatrix
            finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
            vecSecondMoment M.P (fun ω ↦ concatStateAction
              (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1 ω)
              (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t ω)) := by
          ext a b; simp
        rw [hsub_id] at htr_eq
        rw [← htr_eq]
        exact posSemidef_trace_mul_le (toBlockMatrix_posSemidef (hcSA l)) (hP_dom t)
      have hid := integral_quadForm_eq_trace_mul_secondMoment M.P
        (Matrix.isHermitian_iff_isSymm.mp (hcSA l).1) (cSA l).f hZ
      rw [vecCov_add_mean_eq_secondMoment M.P hZ, hmean_h] at hid
      exact hid.le.trans ((add_le_add htr_sub le_rfl).trans (hCSA t l))
    · have hmean_x : vecMean M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1) =
          η.mu t.castSucc := by
        rw [detStateMean_eq_vecMean dyn η.toPolicy M x₀ t.1 t.2.le]
        exact (hmuEq t.castSucc).symm
      have hbx := posSemidef_stateMomentBlock_sub (hP_dom t)
      rw [← stateSecondMoment_eq_stateMomentBlock_concat dyn η.toPolicy M x₀ t] at hbx
      have htr_sub : ((cS l).Hx *
          vecSecondMoment M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1)).trace ≤
          ((cS l).Hx * stateMomentBlock (η.P t)).trace :=
        posSemidef_trace_mul_le (hcS l) hbx
      have hid := integral_quadForm_eq_trace_mul_secondMoment M.P
        (Matrix.isHermitian_iff_isSymm.mp (hcS l).1) (cS l).fx (hxL2 t.1)
      rw [vecCov_add_mean_eq_secondMoment M.P (hxL2 t.1), hmean_x] at hid
      exact hid.le.trans ((add_le_add htr_sub le_rfl).trans (hCS t l))
    · have hid := integral_quadForm_eq_trace_mul_secondMoment M.P
        (Matrix.isHermitian_iff_isSymm.mp hMF.1) 0 (hxL2 N)
      rw [vecCov_add_mean_eq_secondMoment M.P (hxL2 N)] at hid
      have htr_sub := posSemidef_trace_mul_le hMF hPN_dom
      have hzero : ∫ ω, closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N ω ⬝ᵥ
          (MF *ᵥ closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N ω) ∂M.P =
          (MF * vecSecondMoment M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N)).trace := by
        simpa only [zero_dotProduct, add_zero] using hid
      have hbound : ∫ ω, closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N ω ⬝ᵥ
          (MF *ᵥ closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N ω) ∂M.P ≤ α :=
        hzero.le.trans (htr_sub.trans hMFtr)
      exact hbound
  · rw [worstCaseExpectedCost_def]
    refine iSup_le fun M ↦ ?_
    rw [EReal.coe_le_coe_iff, expectedHorizonCost_eq_trace_sum dyn obj
      (Matrix.isHermitian_iff_isSymm.mp hQ.1)
      (Matrix.isHermitian_iff_isSymm.mp hR.1)
      (Matrix.isHermitian_iff_isSymm.mp hS.1) η.toPolicy M x₀,
      drmpcSISDPObjective_def]
    obtain ⟨_, hP_dom, hPN_dom⟩ := hModelBounds M
    have hN : (obj.S * vecSecondMoment M.P
        (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w N)).trace ≤
        (obj.S * η.PNx).trace := posSemidef_trace_mul_le hS hPN_dom
    have hstage : ∑ t : Fin N,
        ((obj.Q * vecSecondMoment M.P (closedLoopStateTraj dyn η.toPolicy M.P x₀ M.w t.1)).trace +
         (obj.R * vecSecondMoment M.P (closedLoopControlTraj dyn η.toPolicy M.P x₀ M.w t)).trace) ≤
        ∑ t : Fin N, (Matrix.fromBlocks obj.Q 0 0 obj.R * η.P t).trace := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [trace_blockDiag_mul]
      have hbx := posSemidef_stateMomentBlock_sub (hP_dom t)
      have hbu := posSemidef_actionMomentBlock_sub (hP_dom t)
      rw [← stateSecondMoment_eq_stateMomentBlock_concat dyn η.toPolicy M x₀ t] at hbx
      rw [← controlSecondMoment_eq_actionMomentBlock_concat dyn η.toPolicy M x₀ t] at hbu
      exact add_le_add (posSemidef_trace_mul_le hQ hbx) (posSemidef_trace_mul_le hR hbu)
    linarith

/-- Lower-bound soundness on optimal values: `drmpcOptVal ≤ drmpcSISDPValue`. -/
theorem drmpcOptVal_le_drmpcSISDPValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (hQ : obj.Q.PosSemidef) (hR : obj.R.PosSemidef) (hS : obj.S.PosSemidef)
    (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (hcSA : ∀ l, (cSA l).H.PosSemidef)
    (cS : Fin L₂ → StateQuadConstraint d)
    (hcS : ∀ l, (cS l).Hx.PosSemidef)
    (MF : Matrix (Fin d) (Fin d) ℝ) (hMF : MF.PosSemidef) (α : ℝ) :
    drmpcOptVal N dyn obj sigmaHatW gamma x₀ cSA cS MF α ≤
      drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α := by
  rw [drmpcOptVal_def, drmpcSISDPValue_def]
  refine le_sInf ?_
  rintro _ ⟨η, hη, rfl⟩
  obtain ⟨hfeas, hcost⟩ :=
    drmpcSISDP_sound dyn obj hγ hσHat hQ hR hS x₀ cSA hcSA cS hcS MF hMF α hη
  exact le_trans (sInf_le ⟨η.toPolicy, hfeas, rfl⟩) hcost

end SoundnessBridge

end Papers.arxiv_2408_15193
