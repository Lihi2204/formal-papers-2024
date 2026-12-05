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

public import Papers.arxiv_2408_15193.DRMPC.Soundness

/-!
# DRMPC Value Equality Corollary, Worst-Case Tightness, and Index-Range Erratum

Formalizes Corollary `\ref{cor:value_func_equality}`, the nonnegative epigraph equivalence for
`\eqref{eq:relaxed_DRMPC}`, worst-case ambiguity-set attainment, arbitrary-precision SI-SDP
tightness, and an explicit counterexample for the stage index-range omission in
`\eqref{eq:const_2}`–`\eqref{eq:const_3}` from Section 3.2 (`Main_Results.tex`) of Das, Ganguly,
Aravind, and Chatterjee (`arXiv:2408.15193`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Variance monotonicity and Corollary `\ref{cor:value_func_equality}`**:
   `covInitLMI_mono_sigma`, `covUpdateLMI_mono_sigma`, `isDRMPCCovLMIFeasibleAt_mono_sigma`,
   `worstCaseCovTuple`, `isDRMPCRelaxedFeasible_worstCaseCovTuple_iff`,
   `drmpcRelaxedValue_worstCaseCovTuple_eq`, `cor_value_func_equality`, and
   `cor_value_func_equality_real`, plus epigraph equivalence
   `drmpcEpigraphRelaxedValue_eq_drmpcRelaxedValue`.
2. **Worst-case noise realization and SI-SDP tightness**:
   `worstCaseNoiseModel`, `worstCaseExpectedCost_eq_worstCaseModel`, and
   `exists_drmpcSISDP_tight_approx` (plus `exists_drmpcSISDP_tight_approx_of_K0` when `K_0 = 0`),
   establishing that every strictly feasible affine-deviation policy is arbitrarily closely
   approximated in objective by a feasible SI-SDP decision.
3. **Stage index-range counterexample (`const2_const3_omitting_t0_not_sound`)**:
   explicit `d = 1, m = 1, q = 1, N = 2` multiplicative-noise counterexample satisfying all
   standing assumptions where checking `\eqref{eq:const_2}` and `\eqref{eq:const_3}` only for
   `t ≥ 1` fails to enforce `\eqref{eq:chance_constraints}` at `t = 0`.

## Main declarations

- `Papers.«arxiv-2408.15193».covInitLMI_mono_sigma`,
  `Papers.«arxiv-2408.15193».covUpdateLMI_mono_sigma`,
  `Papers.«arxiv-2408.15193».isDRMPCCovLMIFeasibleAt_mono_sigma`.
- `Papers.«arxiv-2408.15193».worstCaseCovTuple`,
  `Papers.«arxiv-2408.15193».cor_value_func_equality`,
  `Papers.«arxiv-2408.15193».cor_value_func_equality_real`,
  `Papers.«arxiv-2408.15193».drmpcEpigraphRelaxedValue`,
  `Papers.«arxiv-2408.15193».drmpcEpigraphRelaxedValue_eq_drmpcRelaxedValue`.
- `Papers.«arxiv-2408.15193».worstCaseNoiseModel`,
  `Papers.«arxiv-2408.15193».worstCaseExpectedCost_eq_worstCaseModel`,
  `Papers.«arxiv-2408.15193».exists_drmpcSISDP_tight_approx`,
  `Papers.«arxiv-2408.15193».exists_drmpcSISDP_tight_approx_of_K0`.
- `Papers.«arxiv-2408.15193».const2_const3_omitting_t0_not_sound`.

## Source correspondence

- `Main_Results.tex`, Section 3.2: Corollary `\ref{cor:value_func_equality}`,
  `\eqref{eq:const_2}`, `\eqref{eq:const_3}`, `\eqref{eq:SDSIP_DRMPC}`,
  `\eqref{eq:relaxed_DRMPC}`, and `\eqref{eq:g_func}`.

## Formalization notes

- Because `\eqref{eq:const_2}` writes `t = 1, ..., N - 1` and `\eqref{eq:const_3}` writes
  `t = 1, ..., N` rather than `t = 0, ..., N - 1`, checking only `t ≥ 1` permits violations of
  `\eqref{eq:chance_constraints}` at `t = 0` (`const2_const3_omitting_t0_not_sound`).
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix RealInnerProductSpace

attribute [local instance] DRMPCNoiseModel.mΩ DRMPCNoiseModel.hP

/-! ### LMI Monotonicity, Corollary `\ref{cor:value_func_equality}`, and Epigraph Formulation -/

section CorollaryAndEpigraph

/-- Initial covariance LMI `\eqref{eq:st_cov_m2}` is antitone in the noise variance vector `σw`:
feasibility at `σ₂` implies feasibility at any `0 ≤ σ₁ ≤ σ₂`. -/
theorem covInitLMI_mono_sigma {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (S1 : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (u₀ : Fin m → ℝ)
    {σ₁ σ₂ : Fin q → ℝ} (hσ₁ : ∀ j, 0 ≤ σ₁ j) (hσ_le : ∀ j, σ₁ j ≤ σ₂ j)
    (hPD : (covInitLMI dyn S1 x₀ u₀ σ₂).PosDef) :
    (covInitLMI dyn S1 x₀ u₀ σ₁).PosDef := by
  have hσ₂ : ∀ j, 0 ≤ σ₂ j := fun j ↦ (hσ₁ j).trans (hσ_le j)
  rw [posDef_covInitLMI_iff dyn S1 x₀ u₀ hσ₂] at hPD
  rw [posDef_covInitLMI_iff dyn S1 x₀ u₀ hσ₁]
  dsimp only at hPD ⊢
  set Dbar := fun j ↦ dyn.C j *ᵥ x₀ + dyn.D j *ᵥ u₀
  have hdiff : S1 - ∑ j : Fin q, σ₁ j • Matrix.vecMulVec (Dbar j) (Dbar j) =
      (S1 - ∑ j : Fin q, σ₂ j • Matrix.vecMulVec (Dbar j) (Dbar j)) +
        ∑ j : Fin q, (σ₂ j - σ₁ j) • Matrix.vecMulVec (Dbar j) (Dbar j) := by
    have hsum : (∑ j : Fin q, σ₂ j • Matrix.vecMulVec (Dbar j) (Dbar j)) -
        (∑ j : Fin q, σ₁ j • Matrix.vecMulVec (Dbar j) (Dbar j)) =
        ∑ j : Fin q, (σ₂ j - σ₁ j) • Matrix.vecMulVec (Dbar j) (Dbar j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    rw [← hsum]
    abel
  rw [hdiff]
  exact hPD.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun j _ ↦
    (posSemidef_vecMulVec_self _).smul (sub_nonneg.mpr (hσ_le j)))

/-- Covariance update LMI `\eqref{eq:st_cov_m1}` is antitone in the noise variance vector `σw`:
feasibility at `σ₂` implies feasibility at any `0 ≤ σ₁ ≤ σ₂`. -/
theorem covUpdateLMI_mono_sigma {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    {Snext Sx : Matrix (Fin d) (Fin d) ℝ} (hSxSymm : Sx.IsSymm)
    (U : Matrix (Fin m) (Fin d) ℝ) (mu : Fin d → ℝ) (uBar : Fin m → ℝ)
    {σ₁ σ₂ : Fin q → ℝ} (hσ₁ : ∀ j, 0 ≤ σ₁ j) (hσ_le : ∀ j, σ₁ j ≤ σ₂ j)
    (hPD : (covUpdateLMI dyn Snext Sx U mu uBar σ₂).PosDef) :
    (covUpdateLMI dyn Snext Sx U mu uBar σ₁).PosDef := by
  have hσ₂ : ∀ j, 0 ≤ σ₂ j := fun j ↦ (hσ₁ j).trans (hσ_le j)
  rw [posDef_covUpdateLMI_iff dyn hSxSymm U mu uBar hσ₂] at hPD
  rw [posDef_covUpdateLMI_iff dyn hSxSymm U mu uBar hσ₁]
  dsimp only at hPD ⊢
  rcases hPD with ⟨hSxPD, hSchur⟩
  refine ⟨hSxPD, ?_⟩
  set K := U * Sx⁻¹
  set Abar := dyn.A + dyn.B * K
  set Cbar := fun j ↦ dyn.C j * Sx + dyn.D j * U
  set Dbar := fun j ↦ dyn.C j *ᵥ mu + dyn.D j *ᵥ uBar
  have hgap : (Snext - (Abar * Sx * Abarᵀ +
        (∑ j : Fin q, σ₁ j • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) +
        ∑ j : Fin q, σ₁ j • Matrix.vecMulVec (Dbar j) (Dbar j))) =
      (Snext - (Abar * Sx * Abarᵀ +
        (∑ j : Fin q, σ₂ j • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) +
        ∑ j : Fin q, σ₂ j • Matrix.vecMulVec (Dbar j) (Dbar j))) +
      ((∑ j : Fin q, (σ₂ j - σ₁ j) • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) +
        ∑ j : Fin q, (σ₂ j - σ₁ j) • Matrix.vecMulVec (Dbar j) (Dbar j)) := by
    have h1 : (∑ j : Fin q, σ₂ j • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) -
        (∑ j : Fin q, σ₁ j • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) =
        ∑ j : Fin q, (σ₂ j - σ₁ j) • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    have h2 : (∑ j : Fin q, σ₂ j • Matrix.vecMulVec (Dbar j) (Dbar j)) -
        (∑ j : Fin q, σ₁ j • Matrix.vecMulVec (Dbar j) (Dbar j)) =
        ∑ j : Fin q, (σ₂ j - σ₁ j) • Matrix.vecMulVec (Dbar j) (Dbar j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    rw [← h1, ← h2]
    abel
  rw [hgap]
  have hSxInv_psd : Sx⁻¹.PosSemidef := hSxPD.inv.posSemidef
  have hpsd : ((∑ j : Fin q, (σ₂ j - σ₁ j) • (Cbar j * Sx⁻¹ * (Cbar j)ᵀ)) +
      ∑ j : Fin q, (σ₂ j - σ₁ j) • Matrix.vecMulVec (Dbar j) (Dbar j)).PosSemidef :=
    (Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (posSemidef_congruence (Cbar j) hSxInv_psd).smul (sub_nonneg.mpr (hσ_le j))).add
      (Matrix.posSemidef_sum Finset.univ fun j _ ↦
        (posSemidef_vecMulVec_self (Dbar j)).smul (sub_nonneg.mpr (hσ_le j)))
  exact hSchur.add_posSemidef hpsd

/-- `IsDRMPCCovLMIFeasibleAt` is antitone in the noise variance vector `σw`. -/
theorem isDRMPCCovLMIFeasibleAt_mono_sigma {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (x₀ : Fin d → ℝ)
    {η : DRMPCDecision d m N} (hSxSymm : ∀ t : Fin (N + 1), (η.Sx t).IsSymm)
    {σ₁ σ₂ : Fin q → ℝ} (hσ₁ : ∀ j, 0 ≤ σ₁ j) (hσ_le : ∀ j, σ₁ j ≤ σ₂ j)
    (hCov : IsDRMPCCovLMIFeasibleAt dyn x₀ σ₂ η) :
    IsDRMPCCovLMIFeasibleAt dyn x₀ σ₁ η := by
  rw [isDRMPCCovLMIFeasibleAt_def] at hCov ⊢
  exact ⟨fun h0 ↦ covInitLMI_mono_sigma dyn _ x₀ _ hσ₁ hσ_le (hCov.1 h0),
    fun t ht ↦ covUpdateLMI_mono_sigma dyn (hSxSymm t.castSucc) _ _ _ hσ₁ hσ_le (hCov.2 t ht)⟩

/-- Upper-vertex noise variance tuple `σ^*_k = γ \hat{σ}_w` in
`(AmbiguityPosCovSet q sigmaHatW gamma)^{drmpcNBar d m N}`. -/
def worstCaseCovTuple (q N d m : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) :
    Fin (drmpcNBar d m N) → (Fin q → ℝ) :=
  fun _ j ↦ gamma * sigmaHatW j

lemma worstCaseCovTuple_def (q N d m : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) :
    worstCaseCovTuple q N d m sigmaHatW gamma = fun _ j ↦ gamma * sigmaHatW j := rfl

lemma worstCaseCovTuple_mem {q : ℕ} (N d m : ℕ) {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j) :
    worstCaseCovTuple q N d m sigmaHatW gamma ∈
      Set.pi Set.univ fun _ : Fin (drmpcNBar d m N) ↦ AmbiguityPosCovSet q sigmaHatW gamma := by
  intro k _
  rw [worstCaseCovTuple_def, mem_ambiguityPosCovSet_iff]
  exact ⟨fun j ↦ mul_pos hγ (hσHat j), fun _ ↦ le_rfl⟩

/-- Feasibility equivalence at the worst-case covariance vertex tuple:
`IsDRMPCRelaxedFeasible ... (worstCaseCovTuple ...) η ↔ IsDRMPCSISDPFeasible ... η`. -/
theorem isDRMPCRelaxedFeasible_worstCaseCovTuple_iff {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (η : DRMPCDecision d m N) :
    IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α
      (worstCaseCovTuple q N d m sigmaHatW gamma) η ↔
      IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η := by
  rw [isDRMPCRelaxedFeasible_def, isDRMPCSISDPFeasible_def]
  constructor
  · rintro ⟨hstruct, hcovK⟩
    have hSxSymm : ∀ t : Fin (N + 1), (η.Sx t).IsSymm :=
      ((isDRMPCStructFeasible_def dyn x₀ cSA cS MF α η).mp hstruct).2.2.2.1
    have hcovBar : IsDRMPCCovLMIFeasibleAt dyn x₀ (fun j ↦ gamma * sigmaHatW j) η :=
      hcovK ⟨0, drmpcNBar_pos d m N⟩
    refine ⟨hstruct, fun σw hσw ↦ ?_⟩
    rw [mem_ambiguityPosCovSet_iff] at hσw
    exact isDRMPCCovLMIFeasibleAt_mono_sigma dyn x₀ hSxSymm
      (fun j ↦ (hσw.1 j).le) hσw.2 hcovBar
  · rintro ⟨hstruct, hcovAll⟩
    refine ⟨hstruct, fun k ↦ hcovAll (worstCaseCovTuple q N d m sigmaHatW gamma k) ?_⟩
    exact worstCaseCovTuple_mem N d m hγ hσHat k (Set.mem_univ k)

/-- Exact equality between the relaxed value at `worstCaseCovTuple` and `drmpcSISDPValue`. -/
theorem drmpcRelaxedValue_worstCaseCovTuple_eq {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    drmpcRelaxedValue N dyn obj x₀ cSA cS MF α
      (worstCaseCovTuple q N d m sigmaHatW gamma) =
      drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α := by
  rw [drmpcRelaxedValue_def, drmpcSISDPValue_def]
  congr 2
  ext η
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact isDRMPCRelaxedFeasible_worstCaseCovTuple_iff dyn hγ hσHat x₀ cSA cS MF α η

/-- **Corollary `\ref{cor:value_func_equality}` (`Main_Results.tex`, lines 183–195)**:
Under `0 < gamma` and `∀ j, 0 < sigmaHatW j`, there exists an `nBar`-tuple
`σTupleStar ∈ (AmbiguityPosCovSet q sigmaHatW gamma)^{drmpcNBar d m N}` (specifically
`worstCaseCovTuple`) that solves the global maximization problem `\eqref{eq:g_func}` over
`AmbiguityPosCovSet^{drmpcNBar}` and achieves exact value equality
`drmpcSISDPValue = drmpcRelaxedValue ... σTupleStar`. -/
theorem cor_value_func_equality {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    ∃ σTupleStar ∈
      Set.pi Set.univ (fun _ : Fin (drmpcNBar d m N) ↦ AmbiguityPosCovSet q sigmaHatW gamma),
      (∀ σTuple ∈
          Set.pi Set.univ (fun _ : Fin (drmpcNBar d m N) ↦ AmbiguityPosCovSet q sigmaHatW gamma),
        drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTuple ≤
          drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTupleStar) ∧
      drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α =
        drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTupleStar := by
  refine ⟨worstCaseCovTuple q N d m sigmaHatW gamma,
    worstCaseCovTuple_mem N d m hγ hσHat, fun σTuple hσTuple ↦ ?_, ?_⟩
  · rw [drmpcRelaxedValue_worstCaseCovTuple_eq N dyn obj hγ hσHat]
    exact drmpcRelaxedValue_le_drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α
      σTuple (fun k ↦ hσTuple k (Set.mem_univ k))
  · exact (drmpcRelaxedValue_worstCaseCovTuple_eq N dyn obj hγ hσHat x₀ cSA cS MF α).symm

private lemma posSemidef_vecMulVec_self_type {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hsym : (Matrix.vecMulVec v v).IsSymm := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
  have hq : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq]
  exact sq_nonneg _

/-- Nonnegativity of `expectedStateActionUpper Sx K mu uBar` whenever `Sx ⪰ 0`. -/
private theorem posSemidef_expectedStateActionUpper {d m : ℕ}
    {Sx : Matrix (Fin d) (Fin d) ℝ} (hSx : Sx.PosSemidef) (K : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    (expectedStateActionUpper Sx K mu uBar).PosSemidef := by
  have heq : expectedStateActionUpper Sx K mu uBar =
      (expectedStateActionUpper Sx K mu uBar - expectedStateActionUpper 0 K mu uBar) +
        Matrix.vecMulVec (Sum.elim mu uBar) (Sum.elim mu uBar) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [expectedStateActionUpper_def, Matrix.vecMulVec_apply]
  rw [heq]
  have hS0 : (Sx - 0).PosSemidef := by rwa [sub_zero]
  exact (expectedStateActionUpper_mono_cov hS0 K mu uBar).add
    (posSemidef_vecMulVec_self_type _)

/-- Under positive-semidefinite cost matrices `Q, R, S` and any nonnegative variance tuple
`σTuple` (`0 ≤ σTuple k j`), every relaxed feasible decision `η` has nonnegative objective
`0 ≤ drmpcSISDPObjective obj η`. -/
theorem drmpcSISDPObjective_nonneg_of_relaxedFeasible {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (hQ : obj.Q.PosSemidef) (hR : obj.R.PosSemidef) (hS : obj.S.PosSemidef)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    {σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)} (hσ : ∀ k j, 0 ≤ σTuple k j)
    {η : DRMPCDecision d m N}
    (hη : IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η) :
    0 ≤ drmpcSISDPObjective obj η := by
  obtain ⟨hstruct, hcov⟩ :=
    (isDRMPCRelaxedFeasible_def dyn x₀ cSA cS MF α σTuple η).mp hη
  rcases (isDRMPCStructFeasible_def dyn x₀ cSA cS MF α η).mp hstruct with
    ⟨hmu0, hSx0, hU0, hSxSymm, _hPSymm, _hPNxSymm, hmuSucc, hStage, hTerm, _hCSA, _hCS, _hMFtr⟩
  let k₀ : Fin (drmpcNBar d m N) := ⟨0, drmpcNBar_pos d m N⟩
  have hdom := cov_loewner_dominance_of_covLMIFeasible dyn x₀ (hσ k₀)
    (fun _ j ↦ hσ k₀ j) (fun _ _ ↦ le_rfl) η hmu0 hmuSucc hSx0 hSxSymm (hcov k₀)
  have hSx_psd : ∀ t : Fin (N + 1), (η.Sx t).PosSemidef := by
    intro t
    have hdiff := (hdom t).1
    have htrue := posSemidef_trueStateCov dyn η.toPolicy x₀ (fun _ j ↦ hσ k₀ j) t.1
    have hadd : η.Sx t = (η.Sx t - trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σTuple k₀) t.1) +
        trueStateCov dyn η.toPolicy x₀ (fun _ ↦ σTuple k₀) t.1 := by abel
    rw [hadd]
    exact hdiff.add htrue
  have hP_psd : ∀ t : Fin N, (η.P t).PosSemidef := by
    intro t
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
      · have hSxPD := (hdom t.castSucc).2 htpos
        have hst := hStage t
        rw [posSemidef_stageMomentLMI_of_posDef _ (hSxSymm t.castSucc) hSxPD] at hst
        rwa [η.toPolicy_K_pos htpos]
    have hadd : η.P t = (η.P t - expectedStateActionUpper (η.Sx t.castSucc) (η.toPolicy.K t)
        (η.mu t.castSucc) (η.uBar t)) +
        expectedStateActionUpper (η.Sx t.castSucc) (η.toPolicy.K t)
          (η.mu t.castSucc) (η.uBar t) := by abel
    rw [hadd]
    exact hPt.add (posSemidef_expectedStateActionUpper (hSx_psd t.castSucc) _ _ _)
  have hPNx_psd : η.PNx.PosSemidef := by
    have hterm' := (posSemidef_terminalMomentLMI_iff η.PNx
      (η.Sx ⟨N, Nat.lt_succ_self N⟩) (η.mu ⟨N, Nat.lt_succ_self N⟩)).mp hTerm
    have hadd : η.PNx = (η.PNx - (η.Sx ⟨N, Nat.lt_succ_self N⟩ +
        Matrix.vecMulVec (η.mu ⟨N, Nat.lt_succ_self N⟩) (η.mu ⟨N, Nat.lt_succ_self N⟩))) +
        (η.Sx ⟨N, Nat.lt_succ_self N⟩ +
          Matrix.vecMulVec (η.mu ⟨N, Nat.lt_succ_self N⟩) (η.mu ⟨N, Nat.lt_succ_self N⟩)) := by
      abel
    rw [hadd]
    exact hterm'.add ((hSx_psd ⟨N, Nat.lt_succ_self N⟩).add (posSemidef_vecMulVec_self _))
  rw [drmpcSISDPObjective_def]
  refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (posSemidef_trace_mul_nonneg hS hPNx_psd)
  rw [trace_blockDiag_mul]
  have hP0 : (η.P t - 0).PosSemidef := by
    rw [sub_zero]
    exact hP_psd t
  have hState : (stateMomentBlock (η.P t)).PosSemidef := by
    have h := posSemidef_stateMomentBlock_sub hP0
    have h0 : stateMomentBlock (0 : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) = 0 := rfl
    rwa [h0, sub_zero] at h
  have hAct : (actionMomentBlock (η.P t)).PosSemidef := by
    have h := posSemidef_actionMomentBlock_sub hP0
    have h0 : actionMomentBlock (0 : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) = 0 := rfl
    rwa [h0, sub_zero] at h
  exact add_nonneg (posSemidef_trace_mul_nonneg hQ hState)
    (posSemidef_trace_mul_nonneg hR hAct)

/-- **Real-valued Corollary `\ref{cor:value_func_equality}`**: when `drmpcSISDPValue` is finite
(feasible initial state `x₀ ∈ X_N` with PSD objective weights `Q, R, S`), `worstCaseCovTuple`
attains the global maximum of `drmpcRelaxedValueReal` over `AmbiguityPosCovSet^{drmpcNBar}`
and satisfies `drmpcRelaxedValueReal ... σTupleStar = (drmpcSISDPValue ...).toReal`. -/
theorem cor_value_func_equality_real {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (hQ : obj.Q.PosSemidef) (hR : obj.R.PosSemidef) (hS : obj.S.PosSemidef)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hγ : 0 < gamma) (hσHat : ∀ j, 0 < sigmaHatW j)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (hfeas : ∃ η : DRMPCDecision d m N,
      IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η) :
    ∃ σTupleStar ∈
      Set.pi Set.univ (fun _ : Fin (drmpcNBar d m N) ↦ AmbiguityPosCovSet q sigmaHatW gamma),
      (∀ σTuple ∈
          Set.pi Set.univ (fun _ : Fin (drmpcNBar d m N) ↦ AmbiguityPosCovSet q sigmaHatW gamma),
        drmpcRelaxedValueReal N dyn obj x₀ cSA cS MF α σTuple ≤
          drmpcRelaxedValueReal N dyn obj x₀ cSA cS MF α σTupleStar) ∧
      drmpcRelaxedValueReal N dyn obj x₀ cSA cS MF α σTupleStar =
        (drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α).toReal := by
  let σStar := worstCaseCovTuple q N d m sigmaHatW gamma
  have hmemStar := worstCaseCovTuple_mem N d m hγ hσHat
  have hnonneg_val : ∀ (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)),
      (∀ k j, 0 ≤ σTuple k j) →
      ∀ r ∈ (fun η : DRMPCDecision d m N ↦ drmpcSISDPObjective obj η) ''
        {η : DRMPCDecision d m N | IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η},
      (0 : ℝ) ≤ r := by
    rintro σTuple hσ0 _ ⟨η, hη, rfl⟩
    exact drmpcSISDPObjective_nonneg_of_relaxedFeasible dyn obj hQ hR hS x₀ cSA cS MF α hσ0 hη
  have hcoe_of_ne : ∀ (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)),
      (∀ k j, 0 ≤ σTuple k j) →
      (∃ η, IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η) →
      drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTuple =
        (drmpcRelaxedValueReal N dyn obj x₀ cSA cS MF α σTuple : EReal) := by
    intro σTuple hσ0 ⟨η₀, hη₀⟩
    rw [drmpcRelaxedValue_def, drmpcRelaxedValueReal_def]
    set S : Set ℝ := (fun η : DRMPCDecision d m N ↦ drmpcSISDPObjective obj η) ''
      {η : DRMPCDecision d m N | IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η}
    have hSne : S.Nonempty := ⟨drmpcSISDPObjective obj η₀, η₀, hη₀, rfl⟩
    have hbdd : BddBelow S := ⟨0, hnonneg_val σTuple hσ0⟩
    have himg : (fun η : DRMPCDecision d m N ↦ (drmpcSISDPObjective obj η : EReal)) ''
        {η : DRMPCDecision d m N | IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η} =
        ((↑) : ℝ → EReal) '' S := by ext z; simp [S]
    rw [himg]
    set x : EReal := sInf (((↑) : ℝ → EReal) '' S)
    obtain ⟨r₀, hr₀⟩ := id hSne
    have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₀) (sInf_le ⟨r₀, hr₀, rfl⟩)
    have hx_bot : x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
      (le_sInf fun z ⟨r, hr, hzr⟩ ↦ hzr ▸ EReal.coe_le_coe_iff.mpr (hnonneg_val σTuple hσ0 r hr))
    have hcoe : x = (x.toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    rw [hcoe, EReal.coe_eq_coe_iff]
    refine le_antisymm ?_ ?_
    · refine le_csInf hSne fun r hr ↦ ?_
      rw [← EReal.coe_le_coe_iff, ← hcoe]
      exact sInf_le ⟨r, hr, rfl⟩
    · rw [← EReal.coe_le_coe_iff, ← hcoe]
      exact le_sInf fun z ⟨r, hr, hzr⟩ ↦ hzr ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hr)
  obtain ⟨η₀, hη₀⟩ := hfeas
  have hη₀_rel : IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σStar η₀ :=
    (isDRMPCRelaxedFeasible_worstCaseCovTuple_iff dyn hγ hσHat x₀ cSA cS MF α η₀).mpr hη₀
  have hσStar0 : ∀ k j, 0 ≤ σStar k j := fun _ j ↦ (mul_pos hγ (hσHat j)).le
  have hcoeStar := hcoe_of_ne σStar hσStar0 ⟨η₀, hη₀_rel⟩
  have hsisdpEq : drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α =
      (drmpcRelaxedValueReal N dyn obj x₀ cSA cS MF α σStar : EReal) := by
    rw [← drmpcRelaxedValue_worstCaseCovTuple_eq N dyn obj hγ hσHat, hcoeStar]
  refine ⟨σStar, hmemStar, fun σTuple hσTuple ↦ ?_, ?_⟩
  · have hσTuple0 : ∀ k j, 0 ≤ σTuple k j :=
      fun k j ↦ ((mem_ambiguityPosCovSet_iff q sigmaHatW gamma _).mp
        (hσTuple k (Set.mem_univ k))).1 j |>.le
    have hη₀_tup : IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η₀ := by
      rw [isDRMPCRelaxedFeasible_def]
      obtain ⟨hstruct, hcov⟩ :=
        (isDRMPCSISDPFeasible_def dyn sigmaHatW gamma x₀ cSA cS MF α η₀).mp hη₀
      exact ⟨hstruct, fun k ↦ hcov (σTuple k) (hσTuple k (Set.mem_univ k))⟩
    have hcoeTup := hcoe_of_ne σTuple hσTuple0 ⟨η₀, hη₀_tup⟩
    have hle := drmpcRelaxedValue_le_drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α
      σTuple (fun k ↦ hσTuple k (Set.mem_univ k))
    rw [hcoeTup, hsisdpEq, EReal.coe_le_coe_iff] at hle
    exact hle
  · rw [hsisdpEq, EReal.toReal_coe]

/-- Nonnegative epigraph reformulation (`\eqref{eq:relaxed_DRMPC}`, lines 172–181):
`inf { r₀ ≥ 0 | ∃ η, IsDRMPCRelaxedFeasible ... σTuple η ∧ drmpcSISDPObjective obj η ≤ r₀ }`. -/
noncomputable def drmpcEpigraphRelaxedValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) : EReal :=
  sInf {z : EReal | ∃ (r₀ : ℝ) (η : DRMPCDecision d m N),
    0 ≤ r₀ ∧ IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η ∧
    drmpcSISDPObjective obj η ≤ r₀ ∧ z = (r₀ : EReal)}

/-- Exact epigraph value equality for `\eqref{eq:relaxed_DRMPC}` under PSD cost weights
`Q, R, S ⪰ 0` and nonnegative noise variances. -/
theorem drmpcEpigraphRelaxedValue_eq_drmpcRelaxedValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (hQ : obj.Q.PosSemidef) (hR : obj.R.PosSemidef) (hS : obj.S.PosSemidef)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    {σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)} (hσ : ∀ k j, 0 ≤ σTuple k j) :
    drmpcEpigraphRelaxedValue N dyn obj x₀ cSA cS MF α σTuple =
      drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTuple := by
  rw [drmpcEpigraphRelaxedValue, drmpcRelaxedValue_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨η, hη, rfl⟩
    have hnn := drmpcSISDPObjective_nonneg_of_relaxedFeasible dyn obj hQ hR hS x₀ cSA cS MF α hσ hη
    exact sInf_le ⟨drmpcSISDPObjective obj η, η, hnn, hη, le_rfl, rfl⟩
  · refine le_sInf ?_
    rintro z ⟨r₀, η, _, hη, hle, rfl⟩
    exact le_trans (sInf_le ⟨η, hη, rfl⟩) (EReal.coe_le_coe_iff.mpr hle)

end CorollaryAndEpigraph

/-! ### Worst-Case Noise Law Realization and Arbitrary-Precision SI-SDP Tightness -/

section WorstCaseAndTightness

/-- Constructive worst-case noise model in `DRMPCNoiseModel q N sigmaHatW gamma` attaining the
top covariance diagonal `j ↦ gamma * sigmaHatW j` at every stage. -/
noncomputable def worstCaseNoiseModel {q : ℕ} (N : ℕ) {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hσMax : ∀ j, 0 ≤ gamma * sigmaHatW j) :
    DRMPCNoiseModel q N sigmaHatW gamma :=
  let hw := exists_zeroMean_measure_with_variances q (fun j ↦ gamma * sigmaHatW j) hσMax
  let μ := hw.choose
  have hμ : μ ∈ AmbiguitySet q sigmaHatW gamma := by
    have hs := hw.choose_spec
    rw [mem_ambiguitySet_iff]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun j ↦ (hs.2.2.2.2 j).le⟩
  canonicalDRMPCNoiseModel N hμ

private lemma worstCaseNoiseModel_var {q : ℕ} (N : ℕ) {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (hσMax : ∀ j, 0 ≤ gamma * sigmaHatW j) (t : ℕ) (j : Fin q) :
    ∫ ω, ((worstCaseNoiseModel N hσMax).w t ω j) ^ 2 ∂(worstCaseNoiseModel N hσMax).P =
      gamma * sigmaHatW j := by
  let hw := exists_zeroMean_measure_with_variances q (fun j ↦ gamma * sigmaHatW j) hσMax
  let μ := hw.choose
  let _ : IsProbabilityMeasure μ := hw.choose_spec.1
  have hm : (worstCaseNoiseModel N hσMax).P.map ((worstCaseNoiseModel N hσMax).w t) = μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) t).map_eq
  have hsq : Measurable (fun v : Fin q → ℝ ↦ (v j) ^ 2) :=
    (measurable_pi_apply j).pow_const 2
  have hid : ∫ v : Fin q → ℝ, (v j) ^ 2 ∂μ =
      ∫ ω, ((worstCaseNoiseModel N hσMax).w t ω j) ^ 2 ∂(worstCaseNoiseModel N hσMax).P := by
    rw [← hm, integral_map ((worstCaseNoiseModel N hσMax).hwMeas t).aemeasurable
      hsq.aestronglyMeasurable]
  rw [← hid]
  exact hw.choose_spec.2.2.2.2 j

/-- Under `Q, R, S ⪰ 0` and `0 ≤ γ * σ̂_w`, the supremum `worstCaseExpectedCost` is attained
by the constructive product law `worstCaseNoiseModel`. -/
theorem worstCaseExpectedCost_eq_worstCaseModel {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (hQ : obj.Q.PosSemidef) (hR : obj.R.PosSemidef) (hS : obj.S.PosSemidef)
    {sigmaHatW : Fin q → ℝ} {gamma : ℝ} (hσMax : ∀ j, 0 ≤ gamma * sigmaHatW j)
    (x₀ : Fin d → ℝ) (pol : AffineDeviationPolicy d m N) :
    worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ pol =
      (expectedHorizonCost dyn obj pol (worstCaseNoiseModel N hσMax).P x₀
        (worstCaseNoiseModel N hσMax).w : EReal) := by
  let Mw := worstCaseNoiseModel N hσMax
  rw [worstCaseExpectedCost_def]
  refine le_antisymm (iSup_le fun M ↦ ?_) (le_iSup (fun M : DRMPCNoiseModel q N sigmaHatW gamma ↦
    (expectedHorizonCost dyn obj pol M.P x₀ M.w : EReal)) Mw)
  rw [EReal.coe_le_coe_iff,
    expectedHorizonCost_eq_trace_sum dyn obj
      (Matrix.isHermitian_iff_isSymm.mp hQ.1)
      (Matrix.isHermitian_iff_isSymm.mp hR.1)
      (Matrix.isHermitian_iff_isSymm.mp hS.1) pol M x₀,
    expectedHorizonCost_eq_trace_sum dyn obj
      (Matrix.isHermitian_iff_isSymm.mp hQ.1)
      (Matrix.isHermitian_iff_isSymm.mp hR.1)
      (Matrix.isHermitian_iff_isSymm.mp hS.1) pol Mw x₀]
  have hindM := closedLoopStateTraj_indep_noise dyn pol M.P x₀ M.w M.hwMeas M.hwIndep
  have hindW := closedLoopStateTraj_indep_noise dyn pol Mw.P x₀ Mw.w Mw.hwMeas Mw.hwIndep
  have hxL2M := memLp_two_closedLoopStateTraj dyn pol M.P x₀ M.w M.hwMeas M.hwL2 hindM
  have hxL2W := memLp_two_closedLoopStateTraj dyn pol Mw.P x₀ Mw.w Mw.hwMeas Mw.hwL2 hindW
  have hcov_le : ∀ t ≤ N,
      (vecCov Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t) -
        vecCov M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t)).PosSemidef := by
    intro t ht
    rw [vecCov_eq_trueStateCov dyn pol M x₀ t ht, vecCov_eq_trueStateCov dyn pol Mw x₀ t ht]
    have hvarW : (fun s j ↦ ∫ ω, (Mw.w s ω j) ^ 2 ∂Mw.P) = fun _ j ↦ gamma * sigmaHatW j :=
      funext fun s ↦ funext fun j ↦ worstCaseNoiseModel_var N hσMax s j
    rw [hvarW]
    exact trueStateCov_mono dyn pol x₀ (fun s j ↦ M.hwVar_nonneg s j)
      (fun s j ↦ M.hwVar_le s j) t
  have hmean_eq : ∀ t ≤ N,
      vecMean Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t) =
        vecMean M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t) := by
    intro t ht
    rw [detStateMean_eq_vecMean dyn pol Mw x₀ t ht, detStateMean_eq_vecMean dyn pol M x₀ t ht]
  have hsecX_le : ∀ t ≤ N,
      (vecSecondMoment Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t) -
        vecSecondMoment M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t)).PosSemidef := by
    intro t ht
    rw [vecSecondMoment_eq_vecCov_add Mw.P (hxL2W t),
      vecSecondMoment_eq_vecCov_add M.P (hxL2M t), hmean_eq t ht]
    simpa only [add_sub_add_right_eq_sub] using hcov_le t ht
  have hN : (obj.S * vecSecondMoment M.P (closedLoopStateTraj dyn pol M.P x₀ M.w N)).trace ≤
      (obj.S * vecSecondMoment Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w N)).trace :=
    posSemidef_trace_mul_le hS (hsecX_le N le_rfl)
  have hstage : ∑ t : Fin N,
      ((obj.Q * vecSecondMoment M.P (closedLoopStateTraj dyn pol M.P x₀ M.w t.1)).trace +
       (obj.R * vecSecondMoment M.P (closedLoopControlTraj dyn pol M.P x₀ M.w t)).trace) ≤
      ∑ t : Fin N,
        ((obj.Q * vecSecondMoment Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1)).trace +
         (obj.R * vecSecondMoment Mw.P (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t)).trace) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hQt := posSemidef_trace_mul_le hQ (hsecX_le t.1 t.2.le)
    have hPdiff : ((vecSecondMoment Mw.P (fun ω ↦ concatStateAction
        (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
        (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω))).submatrix
        finSumFinEquiv finSumFinEquiv -
      (vecSecondMoment M.P (fun ω ↦ concatStateAction
        (closedLoopStateTraj dyn pol M.P x₀ M.w t.1 ω)
        (closedLoopControlTraj dyn pol M.P x₀ M.w t ω))).submatrix
        finSumFinEquiv finSumFinEquiv).PosSemidef := by
      rw [stateAction_secondMoment_eq_expectedStateActionUpper dyn pol Mw x₀ t,
        stateAction_secondMoment_eq_expectedStateActionUpper dyn pol M x₀ t, hmean_eq t.1 t.2.le]
      exact expectedStateActionUpper_mono_cov (hcov_le t.1 t.2.le) (pol.K t) _ (pol.uBar t)
    have hu_diff := posSemidef_actionMomentBlock_sub hPdiff
    rw [← controlSecondMoment_eq_actionMomentBlock_concat dyn pol Mw x₀ t,
      ← controlSecondMoment_eq_actionMomentBlock_concat dyn pol M x₀ t] at hu_diff
    exact add_le_add hQt (posSemidef_trace_mul_le hR hu_diff)
  linarith

private lemma posDef_bound_smul_one_sub {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsSymm) :
    ((1 + ∑ i : Fin d, ∑ j : Fin d, |L i j|) • (1 : Matrix (Fin d) (Fin d) ℝ) - L).PosDef := by
  let M : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |L i j|
  have hHerm : (M • (1 : Matrix (Fin d) (Fin d) ℝ) - L).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul M).sub hL)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hvpos : 0 < v ⬝ᵥ v := by
    have hne : ∃ i : Fin d, v i ≠ 0 := by
      by_contra! hall
      exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hquad_le : v ⬝ᵥ (L *ᵥ v) ≤ (∑ i : Fin d, ∑ j : Fin d, |L i j|) * (v ⬝ᵥ v) := by
    have hterm : ∀ i j : Fin d, v i * (L i j * v j) ≤ |L i j| * (v ⬝ᵥ v) := by
      intro i j
      have h1 : v i * (L i j * v j) ≤ |L i j| * (|v i| * |v j|) := by
        calc v i * (L i j * v j)
          _ ≤ |v i * (L i j * v j)| := le_abs_self _
          _ = |L i j| * (|v i| * |v j|) := by simp only [abs_mul]; ring
      have h2 : |v i| * |v j| ≤ v ⬝ᵥ v := by
        have hsq : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
        have hi : v i ^ 2 ≤ v ⬝ᵥ v := by
          rw [dotProduct, sq]
          exact Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ i)
        have hj : v j ^ 2 ≤ v ⬝ᵥ v := by
          rw [dotProduct, sq]
          exact Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ j)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    calc v ⬝ᵥ (L *ᵥ v)
      _ = ∑ i : Fin d, ∑ j : Fin d, v i * (L i j * v j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |L i j| * (v ⬝ᵥ v) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (∑ i : Fin d, ∑ j : Fin d, |L i j|) * (v ⬝ᵥ v) := by
          simp_rw [← Finset.sum_mul]
  have hleft : star v ⬝ᵥ ((M • (1 : Matrix (Fin d) (Fin d) ℝ) - L) *ᵥ v) =
      M * (v ⬝ᵥ v) - v ⬝ᵥ (L *ᵥ v) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hleft]
  dsimp only [M]
  linarith

private lemma isSymm_expectedStateActionUpper {d m : ℕ}
    {Sx : Matrix (Fin d) (Fin d) ℝ} (hSx : Sx.IsSymm) (K : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    (expectedStateActionUpper Sx K mu uBar).IsSymm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [expectedStateActionUpper_def, Matrix.vecMulVec_apply, hSx.apply i j, mul_comm]
  · simp [expectedStateActionUpper_def, Matrix.vecMulVec_apply, Matrix.mul_apply, hSx.apply,
      mul_comm]
  · simp [expectedStateActionUpper_def, Matrix.vecMulVec_apply, Matrix.mul_apply, hSx.apply,
      mul_comm]
  · simp only [expectedStateActionUpper_def, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [mul_comm (uBar j) (uBar i)]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hSx.apply s r]
    ring

private lemma expectedStateActionUpper_add_smul_one {d m : ℕ}
    (Sx : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (K : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    expectedStateActionUpper (Sx + c • 1) K mu uBar =
      expectedStateActionUpper Sx K mu uBar + c • expectedStateActionUpper 1 K 0 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [expectedStateActionUpper_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, add_comm, add_left_comm, add_assoc]

private lemma stateMomentBlock_expectedStateActionUpper {d m : ℕ}
    (Sx : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin m) (Fin d) ℝ)
    (mu : Fin d → ℝ) (uBar : Fin m → ℝ) :
    stateMomentBlock (expectedStateActionUpper Sx K mu uBar) = Sx + Matrix.vecMulVec mu mu := by
  ext i j
  simp [stateMomentBlock_apply, expectedStateActionUpper_def]

private lemma exists_pos_forall_lt {ι : Type*} [Finite ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ < g i := by
  classical
  let _ := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ δ > 0, ∀ i ∈ s, δ < g i from
    let ⟨δ, hδ, hs⟩ := h Finset.univ
    ⟨δ, hδ, fun i ↦ hs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
      obtain ⟨δ, hδ, hs⟩ := ih
      refine ⟨min (g a / 2) δ, lt_min (half_pos (hg a)) hδ, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact (min_le_left _ _).trans_lt (half_lt_self (hg i))
      · exact (min_le_right _ _).trans_lt (hs i his)

/-- **Arbitrary-Precision Tight Approximation Theorem**:
If a policy `pol` satisfies the baseline DRMPC constraints strictly (`< rhs`) under the worst-case
covariance law `worstCaseNoiseModel`, then for every `ε > 0` there exists a feasible SI-SDP
decision `η` realizing `pol`'s feedforward sequence `uBar` and strictly positive-step feedback gains
`K_t` (`0 < t`) whose objective lies strictly within `ε` of `worstCaseExpectedCost`. -/
theorem exists_drmpcSISDP_tight_approx {d m q N L₁ L₂ : ℕ}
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
    (pol : AffineDeviationPolicy d m N)
    (hStrictSA : ∀ (t : Fin N) (l : Fin L₁),
      (∫ ω, (fun h : Fin (d + m) → ℝ ↦ h ⬝ᵥ ((cSA l).H *ᵥ h) + (cSA l).f ⬝ᵥ h)
        (concatStateAction
          (closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω)
          (closedLoopControlTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t ω))
        ∂(worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).P) < (cSA l).rhs)
    (hStrictS : ∀ (t : Fin N) (l : Fin L₂),
      (∫ ω, (closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω ⬝ᵥ
          ((cS l).Hx *ᵥ closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω) +
          (cS l).fx ⬝ᵥ closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω)
        ∂(worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).P) < (cS l).rhs)
    (hStrictTerm :
      (∫ ω, closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w N ω ⬝ᵥ
          (MF *ᵥ closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w N ω)
        ∂(worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).P) < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : DRMPCDecision d m N,
      η.toPolicy.uBar = pol.uBar ∧
      (∀ t : Fin N, 0 < t.1 → η.toPolicy.K t = pol.K t) ∧
      IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η ∧
      (drmpcSISDPObjective obj η : EReal) <
        worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ pol + (ε : EReal) := by
  let hσMax : ∀ j, 0 ≤ gamma * sigmaHatW j := fun j ↦ (mul_pos hγ (hσHat j)).le
  let Mw := worstCaseNoiseModel N hσMax
  let σbar : Fin q → ℝ := fun j ↦ gamma * sigmaHatW j
  let μ : ℕ → (Fin d → ℝ) := detStateMean dyn pol x₀
  let sigStar : ℕ → Matrix (Fin d) (Fin d) ℝ := trueStateCov dyn pol x₀ (fun _ ↦ σbar)
  have hμEq : ∀ t ≤ N, vecMean Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t) = μ t :=
    fun t ht ↦ detStateMean_eq_vecMean dyn pol Mw x₀ t ht
  have hSigEq : ∀ t ≤ N, vecCov Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t) = sigStar t := by
    intro t ht
    rw [vecCov_eq_trueStateCov dyn pol Mw x₀ t ht]
    have hvarW : (fun s j ↦ ∫ ω, (Mw.w s ω j) ^ 2 ∂Mw.P) = fun _ j ↦ σbar j :=
      funext fun s ↦ funext fun j ↦ worstCaseNoiseModel_var N hσMax s j
    rw [hvarW]
  let L_step : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦
    if ht : t < N then
      let Abar := dyn.A + dyn.B * pol.K ⟨t, ht⟩
      Abar * Abarᵀ + ∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K ⟨t, ht⟩) *
        (dyn.C j + dyn.D j * pol.K ⟨t, ht⟩)ᵀ)
    else 0
  let stepScale : ℕ → ℝ := fun t ↦ 1 + ∑ i : Fin d, ∑ j : Fin d, |L_step t i j|
  let mult : ℕ → ℝ := Nat.rec 0 (fun t prev ↦ if t = 0 then 1 else stepScale t * prev)
  have hmult_zero : mult 0 = 0 := rfl
  have hmult_one : mult 1 = 1 := rfl
  have hmult_pos : ∀ t, 0 < t → 0 < mult t := by
    intro t ht
    induction t with
    | zero => exact absurd ht (Nat.not_lt_zero 0)
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact one_pos
        · have hrec : mult (k + 1) = stepScale k * mult k := by
            change (if k = 0 then 1 else stepScale k * mult k) = _
            exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hkpos.ne'
          rw [hrec]
          have hs : 0 < stepScale k := by
            dsimp only [stepScale]
            have h0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |L_step k i j| :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
          exact mul_pos hs (ih hkpos)
  have hmult_nonneg : ∀ t, 0 ≤ mult t := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact le_rfl
    · exact (hmult_pos t ht).le
  have hL_symm : ∀ t, (L_step t).IsSymm := by
    intro t
    dsimp only [L_step]
    split_ifs with ht
    · have h1 : ((dyn.A + dyn.B * pol.K ⟨t, ht⟩) * (dyn.A + dyn.B * pol.K ⟨t, ht⟩)ᵀ).IsSymm := by
        simpa only [Matrix.mul_one] using
          Matrix.isHermitian_iff_isSymm.mp (posSemidef_congruence
            (dyn.A + dyn.B * pol.K ⟨t, ht⟩) Matrix.PosSemidef.one).1
      have h2 : (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K ⟨t, ht⟩) *
          (dyn.C j + dyn.D j * pol.K ⟨t, ht⟩)ᵀ)).IsSymm := by
        refine Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_).1
        simpa only [Matrix.mul_one] using
          (posSemidef_congruence (dyn.C j + dyn.D j * pol.K ⟨t, ht⟩)
            Matrix.PosSemidef.one).smul (hσMax j)
      exact h1.add h2
    · exact Matrix.isSymm_zero
  have hindW := closedLoopStateTraj_indep_noise dyn pol Mw.P x₀ Mw.w Mw.hwMeas Mw.hwIndep
  have hxL2W := memLp_two_closedLoopStateTraj dyn pol Mw.P x₀ Mw.w Mw.hwMeas Mw.hwL2 hindW
  let mkEta : ℝ → DRMPCDecision d m N := fun δ ↦
    { uBar := pol.uBar
      mu := fun t ↦ μ t.1
      P := fun t ↦ expectedStateActionUpper (sigStar t.1 + (δ * mult t.1) • 1)
        (pol.K t) (μ t.1) (pol.uBar t)
      Sx := fun t ↦ sigStar t.1 + (δ * mult t.1) • 1
      U := fun t ↦ if t.1 = 0 then 0 else pol.K t * (sigStar t.1 + (δ * mult t.1) • 1)
      PNx := sigStar N + Matrix.vecMulVec (μ N) (μ N) + (δ * mult N) • 1 }
  let cObj : ℝ :=
    (∑ t : Fin N, mult t.1 * (Matrix.fromBlocks obj.Q 0 0 obj.R *
      expectedStateActionUpper 1 (pol.K t) 0 0).trace) + mult N * (obj.S * 1).trace
  let cTerm : ℝ := mult N * (MF * 1).trace
  let coeffSA : Fin N → Fin L₁ → ℝ := fun t l ↦
    mult t.1 * (toBlockMatrix (cSA l).H * expectedStateActionUpper 1 (pol.K t) 0 0).trace
  let coeffS : Fin N → Fin L₂ → ℝ := fun t l ↦ mult t.1 * ((cS l).Hx * 1).trace
  let valTerm0 : ℝ := ∫ ω, closedLoopStateTraj dyn pol Mw.P x₀ Mw.w N ω ⬝ᵥ
    (MF *ᵥ closedLoopStateTraj dyn pol Mw.P x₀ Mw.w N ω) ∂Mw.P
  let valSA0 : Fin N → Fin L₁ → ℝ := fun t l ↦
    ∫ ω, (fun h : Fin (d + m) → ℝ ↦ h ⬝ᵥ ((cSA l).H *ᵥ h) + (cSA l).f ⬝ᵥ h)
      (concatStateAction (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
        (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω)) ∂Mw.P
  let valS0 : Fin N → Fin L₂ → ℝ := fun t l ↦
    ∫ ω, (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω ⬝ᵥ
      ((cS l).Hx *ᵥ closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω) +
      (cS l).fx ⬝ᵥ closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω) ∂Mw.P
  let margins : Unit ⊕ Unit ⊕ (Fin N × Fin L₁) ⊕ (Fin N × Fin L₂) → ℝ
    | Sum.inl () => ε / (1 + |cObj|)
    | Sum.inr (Sum.inl ()) => (α - valTerm0) / (1 + |cTerm|)
    | Sum.inr (Sum.inr (Sum.inl (t, l))) => ((cSA l).rhs - valSA0 t l) / (1 + |coeffSA t l|)
    | Sum.inr (Sum.inr (Sum.inr (t, l))) => ((cS l).rhs - valS0 t l) / (1 + |coeffS t l|)
  have hmargins_pos : ∀ idx, 0 < margins idx := by
    rintro (⟨⟩ | ⟨⟩ | ⟨t, l⟩ | ⟨t, l⟩)
    · exact div_pos hε (by positivity)
    · exact div_pos (sub_pos.mpr hStrictTerm) (by positivity)
    · exact div_pos (sub_pos.mpr (hStrictSA t l)) (by positivity)
    · exact div_pos (sub_pos.mpr (hStrictS t l)) (by positivity)
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_pos_forall_lt hmargins_pos
  let η := mkEta δ
  have hη_Kpos : ∀ t : Fin N, 0 < t.1 → η.toPolicy.K t = pol.K t := by
    intro t ht
    rw [η.toPolicy_K_pos ht]
    dsimp only [η, mkEta]
    have hU : (if t.1 = 0 then 0 else pol.K t * (sigStar t.1 + (δ * mult t.1) • 1)) =
        pol.K t * (sigStar t.1 + (δ * mult t.1) • 1) :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne'
    have hSigPsd : (sigStar t.1).PosSemidef :=
      posSemidef_trueStateCov dyn pol x₀ (fun _ j ↦ hσMax j) t.1
    have hSxPD : (sigStar t.1 + (δ * mult t.1) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.posSemidef_add hSigPsd
        (Matrix.PosDef.one.smul (mul_pos hδ (hmult_pos t.1 ht)))
    have hSxUnit : IsUnit (sigStar t.1 + (δ * mult t.1) • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
      hSxPD.det_pos.ne'.isUnit
    rw [hU, Matrix.mul_assoc]
    simp only [Fin.val_castSucc]
    rw [Matrix.mul_nonsing_inv _ hSxUnit, Matrix.mul_one]
  have hobj_eq : drmpcSISDPObjective obj η =
      expectedHorizonCost dyn obj pol Mw.P x₀ Mw.w + δ * cObj := by
    rw [expectedHorizonCost_eq_trace_sum dyn obj
      (Matrix.isHermitian_iff_isSymm.mp hQ.1)
      (Matrix.isHermitian_iff_isSymm.mp hR.1)
      (Matrix.isHermitian_iff_isSymm.mp hS.1) pol Mw x₀, drmpcSISDPObjective_def]
    dsimp only [η, mkEta, cObj]
    have htermN : (obj.S * (sigStar N + Matrix.vecMulVec (μ N) (μ N) + (δ * mult N) • 1)).trace =
        (obj.S * vecSecondMoment Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w N)).trace +
          δ * (mult N * (obj.S * 1).trace) := by
      rw [vecSecondMoment_eq_vecCov_add Mw.P (hxL2W N), hμEq N le_rfl, hSigEq N le_rfl,
        Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        mul_assoc]
    have hstageN : ∑ t : Fin N, (Matrix.fromBlocks obj.Q 0 0 obj.R *
        expectedStateActionUpper (sigStar t.1 + (δ * mult t.1) • 1)
          (pol.K t) (μ t.1) (pol.uBar t)).trace =
        ∑ t : Fin N,
          ((obj.Q * vecSecondMoment Mw.P (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1)).trace +
           (obj.R * vecSecondMoment Mw.P (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t)).trace) +
        δ * ∑ t : Fin N, mult t.1 * (Matrix.fromBlocks obj.Q 0 0 obj.R *
          expectedStateActionUpper 1 (pol.K t) 0 0).trace := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [expectedStateActionUpper_add_smul_one, Matrix.mul_add, Matrix.trace_add,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_blockDiag_mul,
        stateSecondMoment_eq_stateMomentBlock_concat dyn pol Mw x₀ t,
        controlSecondMoment_eq_actionMomentBlock_concat dyn pol Mw x₀ t,
        stateAction_secondMoment_eq_expectedStateActionUpper dyn pol Mw x₀ t,
        hμEq t.1 t.2.le, hSigEq t.1 t.2.le]
      ring
    rw [htermN, hstageN]
    ring
  have hSxSymm : ∀ t : Fin (N + 1), (η.Sx t).IsSymm := by
    intro t
    dsimp only [η, mkEta]
    have h1 : (sigStar t.1).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (posSemidef_trueStateCov dyn pol x₀
        (fun _ j ↦ hσMax j) t.1).1
    exact h1.add (Matrix.isSymm_one.smul (δ * mult t.1))
  have hstruct : IsDRMPCStructFeasible dyn x₀ cSA cS MF α η := by
    rw [isDRMPCStructFeasible_def]
    refine ⟨?_, ?_, ?_, hSxSymm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact detStateMean_zero dyn pol x₀
    · dsimp only [η, mkEta]
      rw [Fin.val_zero, hmult_zero, mul_zero, zero_smul, add_zero]
      exact trueStateCov_zero dyn pol x₀ _
    · intro h0
      dsimp only [η, mkEta]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro t
      exact isSymm_expectedStateActionUpper (hSxSymm t.castSucc) (pol.K t) (μ t.1) (pol.uBar t)
    · dsimp only [η, mkEta]
      have h1 : (sigStar N).IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp (posSemidef_trueStateCov dyn pol x₀
          (fun _ j ↦ hσMax j) N).1
      exact (h1.add (isSymm_vecMulVec_self (μ N))).add (Matrix.isSymm_one.smul (δ * mult N))
    · intro t
      exact detStateMean_succ_of_lt dyn pol x₀ t.2
    · intro t
      rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
      · have hS0 : η.Sx t.castSucc = 0 := by
          dsimp only [η, mkEta]
          change sigStar t.1 + (δ * mult t.1) • 1 = 0
          rw [ht0, hmult_zero, mul_zero, zero_smul, add_zero]
          exact trueStateCov_zero dyn pol x₀ _
        have hU0 : η.U t = 0 := by
          dsimp only [η, mkEta]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ht0 h
        rw [hS0, hU0, posSemidef_stageMomentLMI_zero]
        have hP0 : η.P t = expectedStateActionUpper 0 0 (η.mu t.castSucc) (η.uBar t) := by
          have h0 : η.P t - expectedStateActionUpper 0 0 (η.mu t.castSucc) (η.uBar t) = 0 := by
            ext i j
            dsimp only [η, mkEta]
            change (expectedStateActionUpper (sigStar t.1 + (δ * mult t.1) • 1)
                (pol.K t) (μ t.1) (pol.uBar t)) i j -
              (expectedStateActionUpper 0 0 (μ t.1) (pol.uBar t)) i j = 0
            have hS : sigStar t.1 + (δ * mult t.1) • (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
              rw [ht0, hmult_zero, mul_zero, zero_smul, add_zero]
              exact trueStateCov_zero dyn pol x₀ _
            rw [hS]
            rcases i with i | i <;> rcases j with j | j <;>
              simp [expectedStateActionUpper_def]
          exact sub_eq_zero.mp h0
        rw [hP0, sub_self]
        exact Matrix.PosSemidef.zero
      · have hSigPsd : (sigStar t.1).PosSemidef :=
          posSemidef_trueStateCov dyn pol x₀ (fun _ j ↦ hσMax j) t.1
        have hSxPD : (η.Sx t.castSucc).PosDef := by
          dsimp only [η, mkEta]
          rw [Fin.val_castSucc]
          exact Matrix.PosDef.posSemidef_add hSigPsd
            (Matrix.PosDef.one.smul (mul_pos hδ (hmult_pos t.1 htpos)))
        rw [posSemidef_stageMomentLMI_of_posDef _ (hSxSymm t.castSucc) hSxPD]
        have hK : η.U t * (η.Sx t.castSucc)⁻¹ = pol.K t := by
          have hU' : η.U t = pol.K t * η.Sx t.castSucc := by
            dsimp only [η, mkEta]
            exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 htpos.ne'
          rw [hU', Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hSxPD.det_pos.ne'.isUnit, Matrix.mul_one]
        rw [hK]
        change (expectedStateActionUpper (η.Sx t.castSucc) (pol.K t)
            (η.mu t.castSucc) (η.uBar t) -
          expectedStateActionUpper (η.Sx t.castSucc) (pol.K t)
            (η.mu t.castSucc) (η.uBar t)).PosSemidef
        rw [sub_self]
        exact Matrix.PosSemidef.zero
    · rw [posSemidef_terminalMomentLMI_iff]
      dsimp only [η, mkEta]
      have h0 : sigStar N + Matrix.vecMulVec (μ N) (μ N) + (δ * mult N) • 1 -
          (sigStar N + (δ * mult N) • 1 + Matrix.vecMulVec (μ N) (μ N)) =
          (0 : Matrix (Fin d) (Fin d) ℝ) := by abel
      rw [h0]
      exact Matrix.PosSemidef.zero
    · intro t l
      have hZ := memLp_concatStateAction dyn pol Mw x₀ t
      have hid := integral_quadForm_eq_trace_mul_secondMoment Mw.P
        (Matrix.isHermitian_iff_isSymm.mp (hcSA l).1) (cSA l).f hZ
      have hmean_h : vecMean Mw.P (fun ω ↦ concatStateAction
          (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
          (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω)) =
          Sum.elim (μ t.1) (pol.uBar t) ∘ finSumFinEquiv.symm := by
        ext k
        rw [vecMean_apply]
        rcases hidx : finSumFinEquiv.symm k with i | j
        · have hk : k = finSumFinEquiv (Sum.inl i) := finSumFinEquiv.symm_apply_eq.mp hidx
          subst hk
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          simp only [concatStateAction_def, finSumFinEquiv_apply_left, Fin.append_left]
          have hmt := congrFun (hμEq t.1 t.2.le) i
          rwa [vecMean_apply] at hmt
        · have hk : k = finSumFinEquiv (Sum.inr j) := finSumFinEquiv.symm_apply_eq.mp hidx
          subst hk
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          simp only [concatStateAction_def, finSumFinEquiv_apply_right, Fin.append_right]
          have hmu := congrFun (vecMean_closedLoopControlTraj_eq dyn pol Mw x₀ t) j
          rwa [vecMean_apply] at hmu
      rw [vecCov_add_mean_eq_secondMoment Mw.P hZ, hmean_h] at hid
      have htr0 : (toBlockMatrix (cSA l).H *
          expectedStateActionUpper (sigStar t.1) (pol.K t) (μ t.1) (pol.uBar t)).trace =
          ((cSA l).H * vecSecondMoment Mw.P (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
            (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω))).trace := by
        have htr_eq := trace_toBlockMatrix_mul (cSA l).H ((vecSecondMoment Mw.P
          (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
            (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω))).submatrix
          finSumFinEquiv finSumFinEquiv)
        have hsub_id : ((vecSecondMoment Mw.P (fun ω ↦ concatStateAction
            (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
            (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω))).submatrix
            finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
            vecSecondMoment Mw.P (fun ω ↦ concatStateAction
              (closedLoopStateTraj dyn pol Mw.P x₀ Mw.w t.1 ω)
              (closedLoopControlTraj dyn pol Mw.P x₀ Mw.w t ω)) := by
          ext a b; simp
        rw [hsub_id] at htr_eq
        rw [← htr_eq, stateAction_secondMoment_eq_expectedStateActionUpper dyn pol Mw x₀ t,
          hμEq t.1 t.2.le, hSigEq t.1 t.2.le]
      have hsplit : (toBlockMatrix (cSA l).H * η.P t).trace +
          (cSA l).f ⬝ᵥ Sum.elim (η.mu t.castSucc) (η.uBar t) ∘ ⇑finSumFinEquiv.symm =
          valSA0 t l + δ * coeffSA t l := by
        dsimp only [η, mkEta, valSA0, coeffSA]
        change (toBlockMatrix (cSA l).H *
            expectedStateActionUpper (sigStar t.1 + (δ * mult t.1) • 1)
              (pol.K t) (μ t.1) (pol.uBar t)).trace +
            (cSA l).f ⬝ᵥ Sum.elim (μ t.1) (pol.uBar t) ∘ ⇑finSumFinEquiv.symm = _
        rw [expectedStateActionUpper_add_smul_one, Matrix.mul_add, Matrix.trace_add,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr0, hid]
        ring
      rw [hsplit]
      have hbd := hδ_lt (Sum.inr (Sum.inr (Sum.inl (t, l))))
      dsimp only [margins] at hbd
      rw [lt_div_iff₀ (by positivity)] at hbd
      have hle : δ * coeffSA t l ≤ δ * (1 + |coeffSA t l|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ.le
      linarith
    · intro t l
      have hid := integral_quadForm_eq_trace_mul_secondMoment Mw.P
        (Matrix.isHermitian_iff_isSymm.mp (hcS l).1) (cS l).fx (hxL2W t.1)
      rw [hμEq t.1 t.2.le, hSigEq t.1 t.2.le] at hid
      have hsplit : ((cS l).Hx * stateMomentBlock (η.P t)).trace + (cS l).fx ⬝ᵥ η.mu t.castSucc =
          valS0 t l + δ * coeffS t l := by
        dsimp only [η, mkEta, valS0, coeffS]
        change ((cS l).Hx * stateMomentBlock (expectedStateActionUpper
            (sigStar t.1 + (δ * mult t.1) • 1) (pol.K t) (μ t.1) (pol.uBar t))).trace +
            (cS l).fx ⬝ᵥ μ t.1 = _
        rw [stateMomentBlock_expectedStateActionUpper,
          show sigStar t.1 + (δ * mult t.1) • 1 + Matrix.vecMulVec (μ t.1) (μ t.1) =
            (sigStar t.1 + Matrix.vecMulVec (μ t.1) (μ t.1)) + (δ * mult t.1) • 1 from by abel,
          Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hid]
        ring
      rw [hsplit]
      have hbd := hδ_lt (Sum.inr (Sum.inr (Sum.inr (t, l))))
      dsimp only [margins] at hbd
      rw [lt_div_iff₀ (by positivity)] at hbd
      have hle : δ * coeffS t l ≤ δ * (1 + |coeffS t l|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ.le
      linarith
    · have hid := integral_quadForm_eq_trace_mul_secondMoment Mw.P
        (Matrix.isHermitian_iff_isSymm.mp hMF.1) 0 (hxL2W N)
      rw [hμEq N le_rfl, hSigEq N le_rfl] at hid
      have hzero : valTerm0 = (MF * (sigStar N + Matrix.vecMulVec (μ N) (μ N))).trace := by
        dsimp only [valTerm0]
        simpa only [zero_dotProduct, add_zero] using hid
      have hsplit : (MF * η.PNx).trace = valTerm0 + δ * cTerm := by
        dsimp only [η, mkEta, cTerm]
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          ← hzero]
        ring
      rw [hsplit]
      have hbd := hδ_lt (Sum.inr (Sum.inl ()))
      dsimp only [margins] at hbd
      rw [lt_div_iff₀ (by positivity)] at hbd
      have hle : δ * cTerm ≤ δ * (1 + |cTerm|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ.le
      linarith
  have hcovBar : IsDRMPCCovLMIFeasibleAt dyn x₀ σbar η := by
    rw [isDRMPCCovLMIFeasibleAt_def]
    refine ⟨?_, ?_⟩
    · intro h0
      rw [posDef_covInitLMI_iff dyn _ x₀ (η.uBar ⟨0, h0⟩) hσMax]
      have htrue1 : sigStar 1 = ∑ j : Fin q, σbar j • Matrix.vecMulVec
          (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ pol.uBar ⟨0, h0⟩)
          (dyn.C j *ᵥ x₀ + dyn.D j *ᵥ pol.uBar ⟨0, h0⟩) := by
        dsimp only [sigStar]
        rw [trueStateCov_succ_of_lt dyn pol x₀ _ h0, trueStateCov_zero, detStateMean_zero]
        simp
      dsimp only [η, mkEta]
      change (sigStar 1 + (δ * mult 1) • 1 - _).PosDef
      rw [← htrue1, hmult_one, mul_one, add_sub_cancel_left]
      exact Matrix.PosDef.one.smul hδ
    · intro t ht
      have hSxSymm_t := hSxSymm t.castSucc
      rw [posDef_covUpdateLMI_iff dyn hSxSymm_t (η.U t) (η.mu t.castSucc) (η.uBar t) hσMax]
      have hSigPsd : (sigStar t.1).PosSemidef :=
        posSemidef_trueStateCov dyn pol x₀ (fun _ j ↦ hσMax j) t.1
      have hSxPD : (η.Sx t.castSucc).PosDef := by
        dsimp only [η, mkEta]
        rw [Fin.val_castSucc]
        exact Matrix.PosDef.posSemidef_add hSigPsd
          (Matrix.PosDef.one.smul (mul_pos hδ (hmult_pos t.1 ht)))
      refine ⟨hSxPD, ?_⟩
      have hU' : η.U t = pol.K t * η.Sx t.castSucc := by
        dsimp only [η, mkEta]
        exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne'
      have hSxUnit : IsUnit (η.Sx t.castSucc).det := hSxPD.det_pos.ne'.isUnit
      have hCbar_cong : ∀ j : Fin q,
          (dyn.C j * η.Sx t.castSucc + dyn.D j * η.U t) * (η.Sx t.castSucc)⁻¹ *
            (dyn.C j * η.Sx t.castSucc + dyn.D j * η.U t)ᵀ =
          (dyn.C j + dyn.D j * pol.K t) * η.Sx t.castSucc * (dyn.C j + dyn.D j * pol.K t)ᵀ := by
        intro j
        have h1 : dyn.C j * η.Sx t.castSucc + dyn.D j * η.U t =
            (dyn.C j + dyn.D j * pol.K t) * η.Sx t.castSucc := by
          rw [hU', Matrix.add_mul, Matrix.mul_assoc]
        have hright : (η.Sx t.castSucc)⁻¹ * (η.Sx t.castSucc * (dyn.C j + dyn.D j * pol.K t)ᵀ) =
            (dyn.C j + dyn.D j * pol.K t)ᵀ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSxUnit, Matrix.one_mul]
        rw [h1, Matrix.transpose_mul, hSxSymm_t.eq,
          Matrix.mul_assoc ((dyn.C j + dyn.D j * pol.K t) * η.Sx t.castSucc), hright]
      have hK_eq : η.U t * (η.Sx t.castSucc)⁻¹ = pol.K t := by
        rw [hU', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSxUnit, Matrix.mul_one]
      simp_rw [hCbar_cong, hK_eq]
      have htrue_succ : sigStar (t.1 + 1) =
          (dyn.A + dyn.B * pol.K t) * sigStar t.1 * (dyn.A + dyn.B * pol.K t)ᵀ +
            (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K t) * sigStar t.1 *
              (dyn.C j + dyn.D j * pol.K t)ᵀ)) +
            ∑ j : Fin q, σbar j • Matrix.vecMulVec
              (dyn.C j *ᵥ μ t.1 + dyn.D j *ᵥ pol.uBar t)
              (dyn.C j *ᵥ μ t.1 + dyn.D j *ᵥ pol.uBar t) := by
        dsimp only [sigStar]
        rw [trueStateCov_succ_of_lt dyn pol x₀ _ t.2]
      have hrec_mult : mult (t.1 + 1) = stepScale t.1 * mult t.1 := by
        change (if t.1 = 0 then 1 else stepScale t.1 * mult t.1) = _
        exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne'
      have hdiff_eq : η.Sx t.succ -
          ((dyn.A + dyn.B * pol.K t) * η.Sx t.castSucc * (dyn.A + dyn.B * pol.K t)ᵀ +
            (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K t) * η.Sx t.castSucc *
              (dyn.C j + dyn.D j * pol.K t)ᵀ)) +
            ∑ j : Fin q, σbar j • Matrix.vecMulVec
              (dyn.C j *ᵥ η.mu t.castSucc + dyn.D j *ᵥ η.uBar t)
              (dyn.C j *ᵥ η.mu t.castSucc + dyn.D j *ᵥ η.uBar t)) =
          (δ * mult t.1) • (stepScale t.1 • (1 : Matrix (Fin d) (Fin d) ℝ) - L_step t.1) := by
        dsimp only [η, mkEta, L_step]
        rw [dite_eq_left t.2]
        change (sigStar (t.1 + 1) + (δ * mult (t.1 + 1)) • 1) - _ = _
        rw [htrue_succ, hrec_mult]
        simp only [Fin.val_castSucc, Fin.eta]
        have hA_split : (dyn.A + dyn.B * pol.K t) * (sigStar t.1 + (δ * mult t.1) • 1) *
            (dyn.A + dyn.B * pol.K t)ᵀ =
            (dyn.A + dyn.B * pol.K t) * sigStar t.1 * (dyn.A + dyn.B * pol.K t)ᵀ +
            (δ * mult t.1) • ((dyn.A + dyn.B * pol.K t) * (dyn.A + dyn.B * pol.K t)ᵀ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        have hC_split : (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K t) *
            (sigStar t.1 + (δ * mult t.1) • 1) * (dyn.C j + dyn.D j * pol.K t)ᵀ)) =
            (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K t) * sigStar t.1 *
              (dyn.C j + dyn.D j * pol.K t)ᵀ)) +
            (δ * mult t.1) • (∑ j : Fin q, σbar j • ((dyn.C j + dyn.D j * pol.K t) *
              (dyn.C j + dyn.D j * pol.K t)ᵀ)) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            smul_add, smul_comm]
        rw [hA_split, hC_split, smul_sub, smul_add, smul_smul,
          mul_comm (stepScale t.1) (mult t.1), ← mul_assoc]
        abel
      rw [hdiff_eq]
      exact (posDef_bound_smul_one_sub (hL_symm t.1)).smul (mul_pos hδ (hmult_pos t.1 ht))
  have hfeas : IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η := by
    rw [isDRMPCSISDPFeasible_def]
    refine ⟨hstruct, fun σw hσw ↦ ?_⟩
    rw [mem_ambiguityPosCovSet_iff] at hσw
    exact isDRMPCCovLMIFeasibleAt_mono_sigma dyn x₀ hSxSymm
      (fun j ↦ (hσw.1 j).le) hσw.2 hcovBar
  have hobj_lt : (drmpcSISDPObjective obj η : EReal) <
      worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ pol + (ε : EReal) := by
    rw [worstCaseExpectedCost_eq_worstCaseModel dyn obj hQ hR hS hσMax x₀ pol]
    change (drmpcSISDPObjective obj η : EReal) <
      ((expectedHorizonCost dyn obj pol Mw.P x₀ Mw.w + ε : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff, hobj_eq]
    have hbd := hδ_lt (Sum.inl ())
    dsimp only [margins] at hbd
    rw [lt_div_iff₀ (by positivity)] at hbd
    have hle : δ * cObj ≤ δ * (1 + |cObj|) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ.le
    linarith
  exact ⟨η, rfl, hη_Kpos, hfeas, hobj_lt⟩

/-- Policy-equality form of `exists_drmpcSISDP_tight_approx` when `pol.K 0 = 0`
(`u_0 = \bar{u}_0`). -/
theorem exists_drmpcSISDP_tight_approx_of_K0 {d m q N L₁ L₂ : ℕ}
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
    (pol : AffineDeviationPolicy d m N)
    (hK0 : ∀ h0 : 0 < N, pol.K ⟨0, h0⟩ = 0)
    (hStrictSA : ∀ (t : Fin N) (l : Fin L₁),
      (∫ ω, (fun h : Fin (d + m) → ℝ ↦ h ⬝ᵥ ((cSA l).H *ᵥ h) + (cSA l).f ⬝ᵥ h)
        (concatStateAction
          (closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω)
          (closedLoopControlTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t ω))
        ∂(worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).P) < (cSA l).rhs)
    (hStrictS : ∀ (t : Fin N) (l : Fin L₂),
      (∫ ω, (closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω ⬝ᵥ
          ((cS l).Hx *ᵥ closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω) +
          (cS l).fx ⬝ᵥ closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w t.1 ω)
        ∂(worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).P) < (cS l).rhs)
    (hStrictTerm :
      (∫ ω, closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w N ω ⬝ᵥ
          (MF *ᵥ closedLoopStateTraj dyn pol (worstCaseNoiseModel N
            (fun j ↦ (mul_pos hγ (hσHat j)).le)).P x₀
            (worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).w N ω)
        ∂(worstCaseNoiseModel N (fun j ↦ (mul_pos hγ (hσHat j)).le)).P) < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : DRMPCDecision d m N,
      η.toPolicy = pol ∧
      IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η ∧
      (drmpcSISDPObjective obj η : EReal) <
        worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ pol + (ε : EReal) := by
  obtain ⟨η, huBar, hKpos, hfeas, hobj⟩ :=
    exists_drmpcSISDP_tight_approx dyn obj hγ hσHat hQ hR hS x₀ cSA hcSA cS hcS MF hMF α
      pol hStrictSA hStrictS hStrictTerm hε
  refine ⟨η, ?_, hfeas, hobj⟩
  ext t j
  · exact congrFun (congrFun huBar t) j
  · rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
    · have ht_eq : t = ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.2⟩ := Fin.ext ht0
      rw [ht_eq, η.toPolicy_K_zero, hK0]
    · exact congrFun (congrFun (hKpos t htpos) _) _

end WorstCaseAndTightness

/-! ### Stage Index-Range Counterexample (`\eqref{eq:const_2}`–`\eqref{eq:const_3}`) -/

section IndexRangeErratum

/-- **Erratum Counterexample for `\eqref{eq:const_2}`–`\eqref{eq:const_3}` (`Main_Results.tex`,
lines 133–143)**:
In `d = 1, m = 1, q = 1, N = 2` with `A = 1/4, B = 1, C_0 = 1/4, D_0 = 0`, `σ̂_w = 1, γ = 1`,
`x₀ = 2`, state-action constraint `h_tᵀ diag(1, 0) h_t ≤ 1`, state constraint `x_tᵀ (1) x_t ≤ 1`,
and terminal constraint `x_2ᵀ (1) x_2 ≤ 1`: restricting `\eqref{eq:const_2}` and
`\eqref{eq:const_3}` to `t ≥ 1` admits a decision `η` satisfying every structural, covariance,
moment, `t = 1` stage, and terminal LMI (because `x_1` has mean `1/2` and variance `1/4`, giving
second moment `1/2 < 1`), even though `η.toPolicy` violates `\eqref{eq:chance_constraints}` at
`t = 0` (`x₀² = 4 > 1`), refuting `IsDRMPCFeasible`. -/
theorem const2_const3_omitting_t0_not_sound :
    let dyn : MultiplicativeNoiseDynamics 1 1 1 :=
      { A := Matrix.of fun _ _ ↦ 1 / 4
        B := Matrix.of fun _ _ ↦ 1
        C := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 4
        D := fun _ ↦ 0 }
    let sigmaHatW : Fin 1 → ℝ := fun _ ↦ 1
    let gamma : ℝ := 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 2
    let cSA : Fin 1 → StateActionQuadConstraint 1 1 := fun _ ↦
      { H := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
        f := 0
        rhs := 1 }
    let cS : Fin 1 → StateQuadConstraint 1 := fun _ ↦
      { Hx := 1, fx := 0, rhs := 1 }
    let MF : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1
    ∃ η : DRMPCDecision 1 1 2,
      η.mu 0 = x₀ ∧
      η.Sx 0 = 0 ∧
      η.U ⟨0, by decide⟩ = 0 ∧
      (∀ t : Fin 3, (η.Sx t).IsSymm) ∧
      (∀ t : Fin 2, (η.P t).IsSymm) ∧
      η.PNx.IsSymm ∧
      (∀ t : Fin 2, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t) ∧
      (∀ t : Fin 2,
        (stageMomentLMI 1 1 (η.P t) (η.Sx t.castSucc) (η.U t)
          (η.mu t.castSucc) (η.uBar t)).PosSemidef) ∧
      (terminalMomentLMI 1 η.PNx (η.Sx ⟨2, by decide⟩) (η.mu ⟨2, by decide⟩)).PosSemidef ∧
      (∀ (t : Fin 2) (l : Fin 1), 0 < t.1 →
        (toBlockMatrix (cSA l).H * η.P t).trace +
          (cSA l).f ⬝ᵥ (Sum.elim (η.mu t.castSucc) (η.uBar t) ∘ finSumFinEquiv.symm) ≤
          (cSA l).rhs) ∧
      (∀ (t : Fin 2) (l : Fin 1), 0 < t.1 →
        ((cS l).Hx * stateMomentBlock (η.P t)).trace +
          (cS l).fx ⬝ᵥ η.mu t.castSucc ≤ (cS l).rhs) ∧
      (MF * η.PNx).trace ≤ α ∧
      (∀ σw ∈ AmbiguityPosCovSet 1 sigmaHatW gamma, IsDRMPCCovLMIFeasibleAt dyn x₀ σw η) ∧
      ¬ IsDRMPCFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η.toPolicy := by
  intro dyn sigmaHatW gamma x₀ cSA cS MF α
  let SxFun : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => Matrix.of fun _ _ ↦ 3 / 8
    | ⟨2, _⟩ => Matrix.of fun _ _ ↦ 1 / 4
  let muFun : Fin 3 → (Fin 1 → ℝ)
    | ⟨0, _⟩ => fun _ ↦ 2
    | ⟨1, _⟩ => fun _ ↦ 1 / 2
    | ⟨2, _⟩ => fun _ ↦ 1 / 8
  let PFun : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ
    | ⟨0, _⟩ => expectedStateActionUpper 0 0 (fun _ ↦ 2) 0
    | ⟨1, _⟩ => expectedStateActionUpper (Matrix.of fun _ _ ↦ 3 / 8) 0 (fun _ ↦ 1 / 2) 0
  let η : DRMPCDecision 1 1 2 :=
    { uBar := fun _ ↦ 0
      mu := muFun
      P := PFun
      Sx := SxFun
      U := fun _ ↦ 0
      PNx := Matrix.of fun _ _ ↦ 1 / 2 }
  have hSxSymm : ∀ t : Fin 3, (η.Sx t).IsSymm := fun t ↦ by
    ext i j; fin_cases i; fin_cases j; rfl
  have hPSymm : ∀ t : Fin 2, (η.P t).IsSymm := fun t ↦ by
    fin_cases t
    · exact isSymm_expectedStateActionUpper Matrix.isSymm_zero 0 _ 0
    · exact isSymm_expectedStateActionUpper (hSxSymm ⟨1, by decide⟩) 0 _ 0
  have hPNxSymm : η.PNx.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hmuSucc : ∀ t : Fin 2, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t := by
    intro t
    fin_cases t <;> (ext i; fin_cases i; simp [η, muFun, dyn, Matrix.mulVec, dotProduct]; norm_num)
  have hStage : ∀ t : Fin 2,
      (stageMomentLMI 1 1 (η.P t) (η.Sx t.castSucc) (η.U t)
        (η.mu t.castSucc) (η.uBar t)).PosSemidef := by
    intro t
    fin_cases t
    · change (stageMomentLMI 1 1 (PFun ⟨0, by decide⟩) 0 0 (muFun ⟨0, by decide⟩) 0).PosSemidef
      rw [posSemidef_stageMomentLMI_zero]
      dsimp only [PFun]
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    · have hS1PD : (SxFun ⟨1, by decide⟩).PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos
          (Matrix.isHermitian_iff_isSymm.mpr (hSxSymm ⟨1, by decide⟩)) fun v hv ↦ ?_
        have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
          SxFun, Matrix.of_apply]
        have hpos : 0 < v 0 * (3 / 8 * v 0) := by nlinarith [mul_self_pos.mpr hv0]
        exact hpos
      change (stageMomentLMI 1 1 (PFun ⟨1, by decide⟩) (SxFun ⟨1, by decide⟩)
        0 (muFun ⟨1, by decide⟩) 0).PosSemidef
      rw [posSemidef_stageMomentLMI_of_posDef _ (hSxSymm ⟨1, by decide⟩) hS1PD, Matrix.zero_mul]
      dsimp only [PFun]
      change (expectedStateActionUpper (Matrix.of fun _ _ ↦ 3 / 8) 0 (fun _ ↦ 1 / 2) 0 -
        expectedStateActionUpper (Matrix.of fun _ _ ↦ 3 / 8) 0 (fun _ ↦ 1 / 2) 0).PosSemidef
      rw [sub_self]
      exact Matrix.PosSemidef.zero
  have hTerm :
      (terminalMomentLMI 1 η.PNx (η.Sx ⟨2, by decide⟩) (η.mu ⟨2, by decide⟩)).PosSemidef := by
    rw [posSemidef_terminalMomentLMI_iff]
    have hge : 0 ≤ (1 / 2 - (1 / 4 + 1 / 8 * (1 / 8)) : ℝ) := by norm_num
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hPNxSymm.sub ((hSxSymm ⟨2, by decide⟩).add
        (isSymm_vecMulVec_self _)))) fun v ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      η, SxFun, muFun, Matrix.of_apply]
    nlinarith [mul_self_nonneg (v 0)]
  have hCovAll : ∀ σw ∈ AmbiguityPosCovSet 1 sigmaHatW gamma,
      IsDRMPCCovLMIFeasibleAt dyn x₀ σw η := by
    intro σw hσw
    rw [mem_ambiguityPosCovSet_iff] at hσw
    have hσ0 : 0 ≤ σw 0 := (hσw.1 0).le
    have hσ_le : σw 0 ≤ 1 := by simpa [gamma, sigmaHatW] using hσw.2 0
    have hσAll : ∀ j : Fin 1, 0 ≤ σw j := fun j ↦ by fin_cases j; exact hσ0
    rw [isDRMPCCovLMIFeasibleAt_def]
    refine ⟨fun _ ↦ ?_, fun t ht ↦ ?_⟩
    · rw [posDef_covInitLMI_iff dyn _ x₀ _ hσAll]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr ((hSxSymm ⟨1, by decide⟩).sub
          (Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_sum Finset.univ fun j _ ↦
            (posSemidef_vecMulVec_self _).smul (hσAll j)).1))) fun v hv ↦ ?_
      have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, η, SxFun, x₀, dyn, Matrix.of_apply, Matrix.mulVec_zero, add_zero]
      nlinarith [mul_self_pos.mpr hv0]
    · let t1 : Fin 2 := ⟨1, by decide⟩
      have ht1 : t = t1 := by fin_cases t <;> [exact absurd ht (Nat.lt_irrefl 0); rfl]
      subst ht1
      rw [posDef_covUpdateLMI_iff dyn (hSxSymm t1.castSucc) (η.U t1)
        (η.mu t1.castSucc) (η.uBar t1) hσAll]
      have hS1PD : (SxFun ⟨1, by decide⟩).PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos
          (Matrix.isHermitian_iff_isSymm.mpr (hSxSymm ⟨1, by decide⟩)) fun v hv ↦ ?_
        have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
          SxFun, Matrix.of_apply]
        have hpos : 0 < v 0 * (3 / 8 * v 0) := by nlinarith [mul_self_pos.mpr hv0]
        exact hpos
      refine ⟨hS1PD, ?_⟩
      have hS1Inv : (SxFun ⟨1, by decide⟩)⁻¹ 0 0 = 8 / 3 := by
        have h1 : (SxFun ⟨1, by decide⟩ * (SxFun ⟨1, by decide⟩)⁻¹) 0 0 = 1 := by
          rw [Matrix.mul_nonsing_inv _ hS1PD.det_pos.ne'.isUnit]
          rfl
        simp only [Matrix.mul_apply, Fin.sum_univ_one, SxFun, Matrix.of_apply] at h1
        linarith
      have hS2 : η.Sx t1.succ = Matrix.of fun _ _ ↦ 1 / 4 := rfl
      have hS1 : η.Sx t1.castSucc = SxFun ⟨1, by decide⟩ := rfl
      have hmu1 : η.mu t1.castSucc = fun _ ↦ 1 / 2 := rfl
      have hU1 : η.U t1 = 0 := rfl
      have huBar1 : η.uBar t1 = 0 := rfl
      have hHerm : ((η.Sx t1.succ - ((dyn.A + dyn.B * (η.U t1 * (η.Sx t1.castSucc)⁻¹)) *
          η.Sx t1.castSucc * (dyn.A + dyn.B * (η.U t1 * (η.Sx t1.castSucc)⁻¹))ᵀ +
          ∑ j : Fin 1, σw j • ((dyn.C j * η.Sx t1.castSucc + dyn.D j * η.U t1) *
            (η.Sx t1.castSucc)⁻¹ * (dyn.C j * η.Sx t1.castSucc + dyn.D j * η.U t1)ᵀ) +
          ∑ j : Fin 1, σw j • Matrix.vecMulVec
            (dyn.C j *ᵥ η.mu t1.castSucc + dyn.D j *ᵥ η.uBar t1)
            (dyn.C j *ᵥ η.mu t1.castSucc + dyn.D j *ᵥ η.uBar t1)))).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm]
        ext i j; fin_cases i; fin_cases j; rfl
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
      have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
      rw [hS2, hS1, hmu1, hU1, huBar1]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
        Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Matrix.zero_mul, add_zero, Matrix.mul_zero, Matrix.mulVec_zero,
        SxFun, dyn, Matrix.of_apply]
      rw [hS1Inv]
      nlinarith [mul_self_pos.mpr hv0]
  refine ⟨η, rfl, rfl, rfl, hSxSymm, hPSymm, hPNxSymm, hmuSucc, hStage, hTerm,
    ?_, ?_, ?_, hCovAll, ?_⟩
  · intro t l ht
    have ht1 : t = ⟨1, by decide⟩ := by fin_cases t <;> [exact absurd ht (Nat.lt_irrefl 0); rfl]
    subst ht1
    have h0 : finSumFinEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (1 + 1)) := by decide
    simp [η, PFun, cSA, toBlockMatrix_def, expectedStateActionUpper_def, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply, h0]
    norm_num
  · intro t l ht
    have ht1 : t = ⟨1, by decide⟩ := by fin_cases t <;> [exact absurd ht (Nat.lt_irrefl 0); rfl]
    subst ht1
    simp [η, PFun, cS, stateMomentBlock_apply, expectedStateActionUpper_def, Matrix.trace,
      Matrix.vecMulVec_apply]
    norm_num
  · simp [MF, η, Matrix.trace]
    norm_num
  · rw [isDRMPCFeasible_def]
    intro hfeas
    have hσMax : ∀ j : Fin 1, 0 ≤ gamma * sigmaHatW j := fun _ ↦ by norm_num
    let Mw := worstCaseNoiseModel 2 hσMax
    have hS0 := (hfeas Mw).2.1 ⟨0, by decide⟩ ⟨0, by decide⟩
    have hS0' : (∫ ω, (closedLoopStateTraj dyn η.toPolicy Mw.P x₀ Mw.w 0 ω ⬝ᵥ
        ((cS 0).Hx *ᵥ closedLoopStateTraj dyn η.toPolicy Mw.P x₀ Mw.w 0 ω) +
        (cS 0).fx ⬝ᵥ closedLoopStateTraj dyn η.toPolicy Mw.P x₀ Mw.w 0 ω) ∂Mw.P) ≤
        (cS 0).rhs := hS0
    simp only [closedLoopStateTraj_zero, x₀, cS, Matrix.one_mulVec,
      integral_const, probReal_univ, one_smul, dotProduct, Fin.sum_univ_one] at hS0'
    norm_num at hS0'

end IndexRangeErratum

end Papers.arxiv_2408_15193
