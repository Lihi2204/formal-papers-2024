module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08220.SurrogateRadonNikodym

/-!
# Surrogate-Based Geometric MCMC and Delayed-Acceptance Algorithm 1

Formalization of Section 5.4 (`eq:surrogate_mmala`, `eq:da_dino_trr_1`, `eq:da_dino_trr_2`, and
`alg:mcmc`, `sec_05.tex:100-148`) of Cao, O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`),
re-exporting `SurrogateGeometry`, `ProposalSplitting`, and `SurrogateRadonNikodym`:
1. Single-stage surrogate mMALA transition rate ratio `surrogateMmalaTRR`, Stage-1 reduced
   transition rate ratio `daStageOneReducedTRR`, and Stage-2 Delayed-Acceptance ratio
   `daStageTwoReducedTRR` (`daStageTwoAcceptProb_eq_daStageTwoReducedTRR`).
2. State-dependent surrogate mMALA proposal kernel `surrogateMmalaProposalKernel`, its exact
   Gaussian law evaluation `surrogateMmalaProposalKernel_apply_eq_hilbertGaussian`, and Markov
   property `isMarkovKernel_surrogateMmalaProposalKernel`.
3. Single-stage surrogate mMALA kernel `surrogateMmalaKernel` (`isReversible_surrogateMmalaKernel`),
   Stage-1 kernel `daStageOneKernel` (`isReversible_daStageOneKernel`), and the full two-stage
   Delayed-Acceptance DINO-mMALA kernel `daDinoMmalaKernel` of Algorithm 1
   (`isMarkovKernel_daDinoMmalaKernel`, `isReversible_daDinoMmalaKernel`,
   `invariant_daDinoMmalaKernel`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProduct NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2403_08220

/-! ### Transition Rate Ratios for Surrogate mMALA and Delayed Acceptance -/

section SurrogateTRR
variable {d_y r : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
local notation "R_r" => EuclideanSpace ℝ (Fin r)
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Transition rate ratio for the single-stage surrogate mMALA proposal targeting data misfit `Φ`
(`eq:surrogate_mmala`, `sec_05.tex:102`). -/
def surrogateMmalaTRR (dt : ℝ) (Φ : M → ℝ) (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ)
    (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) (m₁ m₂ : M) : ℝ :=
  Real.exp (Φ m₁ - Φ m₂) *
    (surrogateReducedRN dt (P_r (E_r m₂)) (d (E_r m₂)) (g_r (E_r m₂)) (E_r m₂) (E_r m₁) /
      surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁)) (E_r m₁) (E_r m₂))

/-- Definitional unfolding of `surrogateMmalaTRR`. -/
theorem surrogateMmalaTRR_def (dt : ℝ) (Φ : M → ℝ) (P_r : R_r → R_r →L[ℝ] R_r)
    (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) :
    surrogateMmalaTRR dt Φ P_r d g_r E_r =
      fun m₁ m₂ ↦
        Real.exp (Φ m₁ - Φ m₂) *
          (surrogateReducedRN dt (P_r (E_r m₂)) (d (E_r m₂)) (g_r (E_r m₂)) (E_r m₂) (E_r m₁) /
            surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁)) (E_r m₁) (E_r m₂)) :=
  by rfl

/-- Pointwise evaluation of `surrogateMmalaTRR`. -/
@[simp, grind =] theorem surrogateMmalaTRR_apply (dt : ℝ) (Φ : M → ℝ)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r)
    (m₁ m₂ : M) :
    surrogateMmalaTRR dt Φ P_r d g_r E_r m₁ m₂ =
      Real.exp (Φ m₁ - Φ m₂) *
        (surrogateReducedRN dt (P_r (E_r m₂)) (d (E_r m₂)) (g_r (E_r m₂)) (E_r m₂) (E_r m₁) /
          surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁)) (E_r m₁) (E_r m₂)) :=
  by rfl

/-- Stage-1 reduced transition rate ratio `\rho_r^{(1)}` evaluated purely in `ℝ^r`
(`eq:da_dino_trr_1`, `sec_05.tex:110`). -/
def daStageOneReducedTRR (dt : ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ)
    (g_r : R_r → R_r) (m₁ m₂ : R_r) : ℝ :=
  Real.exp (surrogateReducedMisfit C_n_inv v fNN y m₁ - surrogateReducedMisfit C_n_inv v fNN y m₂) *
    (surrogateReducedRN dt (P_r m₂) (d m₂) (g_r m₂) m₂ m₁ /
      surrogateReducedRN dt (P_r m₁) (d m₁) (g_r m₁) m₁ m₂)

/-- Definitional unfolding of `daStageOneReducedTRR`. -/
theorem daStageOneReducedTRR_def (dt : ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ)
    (g_r : R_r → R_r) :
    daStageOneReducedTRR dt C_n_inv v fNN y P_r d g_r =
      fun m₁ m₂ ↦
        Real.exp
            (surrogateReducedMisfit C_n_inv v fNN y m₁ -
              surrogateReducedMisfit C_n_inv v fNN y m₂) *
          (surrogateReducedRN dt (P_r m₂) (d m₂) (g_r m₂) m₂ m₁ /
            surrogateReducedRN dt (P_r m₁) (d m₁) (g_r m₁) m₁ m₂) := by rfl

/-- Pointwise evaluation of `daStageOneReducedTRR`. -/
@[simp, grind =] theorem daStageOneReducedTRR_apply (dt : ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (P_r : R_r → R_r →L[ℝ] R_r)
    (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (m₁ m₂ : R_r) :
    daStageOneReducedTRR dt C_n_inv v fNN y P_r d g_r m₁ m₂ =
      Real.exp
          (surrogateReducedMisfit C_n_inv v fNN y m₁ -
            surrogateReducedMisfit C_n_inv v fNN y m₂) *
        (surrogateReducedRN dt (P_r m₂) (d m₂) (g_r m₂) m₂ m₁ /
          surrogateReducedRN dt (P_r m₁) (d m₁) (g_r m₁) m₁ m₂) := by rfl

/-- Stage-2 Delayed-Acceptance transition rate ratio `\rho^{(2)}` comparing the surrogate reduced
misfit and the true data misfit `Φ` (`eq:da_dino_trr_2`, `sec_05.tex:115`). -/
def daStageTwoReducedTRR (Φ : M → ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) (E_r : M →L[ℝ] R_r) (m₁ m₂ : M) : ℝ :=
  (Real.exp (-surrogateReducedMisfit C_n_inv v fNN y (E_r m₁)) * Real.exp (-Φ m₂)) /
    (Real.exp (-surrogateReducedMisfit C_n_inv v fNN y (E_r m₂)) * Real.exp (-Φ m₁))

/-- Definitional unfolding of `daStageTwoReducedTRR`. -/
theorem daStageTwoReducedTRR_def (Φ : M → ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) (E_r : M →L[ℝ] R_r) :
    daStageTwoReducedTRR Φ C_n_inv v fNN y E_r =
      fun m₁ m₂ ↦
        (Real.exp (-surrogateReducedMisfit C_n_inv v fNN y (E_r m₁)) * Real.exp (-Φ m₂)) /
          (Real.exp (-surrogateReducedMisfit C_n_inv v fNN y (E_r m₂)) * Real.exp (-Φ m₁)) := by rfl

/-- Pointwise evaluation of `daStageTwoReducedTRR`. -/
@[simp, grind =] theorem daStageTwoReducedTRR_apply (Φ : M → ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (E_r : M →L[ℝ] R_r) (m₁ m₂ : M) :
    daStageTwoReducedTRR Φ C_n_inv v fNN y E_r m₁ m₂ =
      (Real.exp (-surrogateReducedMisfit C_n_inv v fNN y (E_r m₁)) * Real.exp (-Φ m₂)) /
        (Real.exp (-surrogateReducedMisfit C_n_inv v fNN y (E_r m₂)) * Real.exp (-Φ m₁)) := by rfl

/-- Identification of `daStageTwoAcceptProb` with `min 1 (daStageTwoReducedTRR ...)`
(`eq:da_dino_trr_2`, `alg:mcmc`). -/
theorem daStageTwoAcceptProb_eq_daStageTwoReducedTRR (Φ : M → ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (E_r : M →L[ℝ] R_r) (m₁ m₂ : M) :
    daStageTwoAcceptProb Φ (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) m₁ m₂ =
      ENNReal.ofReal (min 1 (daStageTwoReducedTRR Φ C_n_inv v fNN y E_r m₁ m₂)) := by
  rw [daStageTwoAcceptProb_eq, daStageTwoReducedTRR_apply]
  congr 2
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1

end SurrogateTRR

/-! ### Algorithm 1: Delayed-Acceptance DINO-mMALA Transition Kernel -/

section SurrogateAlgorithmOne
variable {d_y r : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
local notation "R_r" => EuclideanSpace ℝ (Fin r)
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- The position-dependent surrogate mMALA proposal transition kernel obtained by reweighting the
pCN proposal kernel by `surrogateReducedRN` (`sec_05.tex:89-98`). -/
def surrogateMmalaProposalKernel (C_pr : M →L[ℝ] M) (dt : ℝ)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r)
    (E_r : M →L[ℝ] R_r) : Kernel M M :=
  (pcnProposalKernel C_pr (pcnStepSize dt)).withDensity
    (fun m₁ m₂ ↦
      ENNReal.ofReal (surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁))
        (E_r m₁) (E_r m₂)))

/-- Definitional unfolding of `surrogateMmalaProposalKernel`. -/
theorem surrogateMmalaProposalKernel_def (C_pr : M →L[ℝ] M) (dt : ℝ)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r)
    (E_r : M →L[ℝ] R_r) :
    surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r =
      (pcnProposalKernel C_pr (pcnStepSize dt)).withDensity
        (fun m₁ m₂ ↦
          ENNReal.ofReal (surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁))
            (E_r m₁) (E_r m₂))) := by rfl

/-- Exact Gaussian law evaluation of `surrogateMmalaProposalKernel` at every state `m₁ : M`. -/
theorem surrogateMmalaProposalKernel_apply_eq_hilbertGaussian {C_pr : M →L[ℝ] M}
    (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ v : R_r, Measurable (fun z : R_r ↦ P_r z v))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) (m₁ : M) :
    surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r m₁ =
      ProbabilityTheory.hilbertGaussian
        (pcnStepSize dt • m₁ +
          (1 - pcnStepSize dt) •
            surrogateMmalaDrift C_pr ψ (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁)) E_r m₁)
        ((1 - pcnStepSize dt ^ 2) •
          surrogateLocalPostCov C_pr ψ (P_r (E_r m₁)) (d (E_r m₁)) E_r) := by
  have hq_meas : Measurable (Function.uncurry fun m₁ m₂ : M ↦
      ENNReal.ofReal (surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁))
        (E_r m₁) (E_r m₂))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_surrogateReducedRN_comp dt hP_meas hd_meas hg_meas E_r)
  rw [surrogateMmalaProposalKernel_def, Kernel.withDensity_apply _ hq_meas m₁]
  exact surrogateReducedRN_is_density_wrt_pcn hPos htc hψ hExt (hP_orth (E_r m₁))
    (hd_nn (E_r m₁)) (g_r (E_r m₁)) hdt m₁

/-- `surrogateMmalaProposalKernel` is a Markov kernel. -/
theorem isMarkovKernel_surrogateMmalaProposalKernel {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ v : R_r, Measurable (fun z : R_r ↦ P_r z v))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) :
    IsMarkovKernel (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r) :=
  ⟨fun m₁ ↦ by
    rw [surrogateMmalaProposalKernel_apply_eq_hilbertGaussian hPos htc hψ hExt hP_orth hP_meas
      hd_nn hd_meas hg_meas hdt m₁]
    infer_instance⟩

/-- Single-stage surrogate mMALA Metropolis–Hastings transition kernel (`eq:surrogate_mmala`,
`sec_05.tex:100-104`). -/
def surrogateMmalaKernel (C_pr : M →L[ℝ] M) (dt : ℝ) (Φ : M → ℝ)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r)
    (E_r : M →L[ℝ] R_r) : Kernel M M :=
  ProbabilityTheory.acceptRejectKernel
    (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r)
    (fun m₁ m₂ ↦ ENNReal.ofReal (min 1 (surrogateMmalaTRR dt Φ P_r d g_r E_r m₁ m₂)))

/-- Definitional unfolding of `surrogateMmalaKernel`. -/
theorem surrogateMmalaKernel_def (C_pr : M →L[ℝ] M) (dt : ℝ) (Φ : M → ℝ)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r)
    (E_r : M →L[ℝ] R_r) :
    surrogateMmalaKernel C_pr dt Φ P_r d g_r E_r =
      ProbabilityTheory.acceptRejectKernel
        (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r)
        (fun m₁ m₂ ↦ ENNReal.ofReal (min 1 (surrogateMmalaTRR dt Φ P_r d g_r E_r m₁ m₂))) := by rfl

/-- `surrogateMmalaKernel` is a Markov kernel. -/
theorem isMarkovKernel_surrogateMmalaKernel {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {Φ : M → ℝ} (hΦ : Measurable Φ)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ v : R_r, Measurable (fun z : R_r ↦ P_r z v))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) :
    IsMarkovKernel (surrogateMmalaKernel C_pr dt Φ P_r d g_r E_r) := by
  have _ : IsMarkovKernel (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r) :=
    isMarkovKernel_surrogateMmalaProposalKernel hPos htc hψ hExt hP_orth hP_meas hd_nn hd_meas
      hg_meas hdt
  have hρ_meas := measurable_surrogateReducedRN_comp dt hP_meas hd_meas hg_meas E_r
  have hα_meas : Measurable (Function.uncurry fun m₁ m₂ : M ↦
      ENNReal.ofReal (min 1 (surrogateMmalaTRR dt Φ P_r d g_r E_r m₁ m₂))) := by
    have htrr : Measurable (fun p : M × M ↦ surrogateMmalaTRR dt Φ P_r d g_r E_r p.1 p.2) :=
      (Real.measurable_exp.comp ((hΦ.comp measurable_fst).sub (hΦ.comp measurable_snd))).mul
        ((hρ_meas.comp measurable_swap).div hρ_meas)
    exact ENNReal.measurable_ofReal.comp (measurable_const.min htrr)
  rw [surrogateMmalaKernel_def]
  exact ProbabilityTheory.isMarkovKernel_acceptRejectKernel _ hα_meas fun m₁ m₂ ↦ by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left 1 _)

/-- **Detailed balance of single-stage surrogate mMALA (`eq:surrogate_mmala`, `sec_05.tex:104`)**:
`surrogateMmalaKernel` is reversible with respect to `posteriorMeasure (priorMeasure C_pr) Φ`. -/
theorem isReversible_surrogateMmalaKernel (C_pr : M →L[ℝ] M) {Φ : M → ℝ} (hΦ : Measurable Φ)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_meas : ∀ v : R_r, Measurable (fun z : R_r ↦ P_r z v))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) (E_r : M →L[ℝ] R_r) {dt : ℝ} (hdt : 0 < dt) :
    (surrogateMmalaKernel C_pr dt Φ P_r d g_r E_r).IsReversible
      (posteriorMeasure (priorMeasure C_pr) Φ) := by
  let μ₀ := priorMeasure C_pr
  let Q_pcn := pcnProposalKernel C_pr (pcnStepSize dt)
  have _ : IsSFiniteKernel (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  let L : M → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (Real.exp (-Φ m))
  let q : M → M → ℝ≥0∞ := fun m₁ m₂ ↦
    ENNReal.ofReal (surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁))
      (E_r m₁) (E_r m₂))
  let α : M → M → ℝ≥0∞ := fun m₁ m₂ ↦
    ENNReal.ofReal (min 1 (surrogateMmalaTRR dt Φ P_r d g_r E_r m₁ m₂))
  have hL_meas : Measurable L := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  have hq_meas : Measurable (Function.uncurry q) :=
    ENNReal.measurable_ofReal.comp
      (measurable_surrogateReducedRN_comp dt hP_meas hd_meas hg_meas E_r)
  have hα_eq : α = ProbabilityTheory.mhAcceptProb L q := funext₂ fun m₁ m₂ ↦ by
    have hL1 : 0 < Real.exp (-Φ m₁) := Real.exp_pos _
    have hq1 : 0 < surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁))
        (E_r m₁) (E_r m₂) := surrogateReducedRN_pos dt _ (hd_nn (E_r m₁)) _ _ _
    have hprod_pos : 0 < Real.exp (-Φ m₁) *
        surrogateReducedRN dt (P_r (E_r m₁)) (d (E_r m₁)) (g_r (E_r m₁)) (E_r m₁) (E_r m₂) :=
      mul_pos hL1 hq1
    have hne : L m₁ * q m₁ m₂ ≠ 0 := by
      rw [← ENNReal.ofReal_mul hL1.le]; exact ENNReal.ofReal_ne_zero_iff.mpr hprod_pos
    rw [ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hne]
    dsimp only [α, L, q]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hL1.le,
      ← ENNReal.ofReal_div_of_pos hprod_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    congr 2
    rw [surrogateMmalaTRR_apply, show Φ m₁ - Φ m₂ = -Φ m₂ - (-Φ m₁) by ring, Real.exp_sub]
    field_simp [hL1.ne', hq1.ne']
  have hα_meas : Measurable (Function.uncurry α) :=
    hα_eq ▸ ProbabilityTheory.measurable_uncurry_mhAcceptProb hL_meas hq_meas
  have hmin_meas : Measurable (fun p : M × M ↦ min (L p.1 * q p.1 p.2) (L p.2 * q p.2 p.1)) :=
    ((hL_meas.comp measurable_fst).mul hq_meas).min
      ((hL_meas.comp measurable_snd).mul (hq_meas.comp measurable_swap))
  have hrev_wd :
      (surrogateMmalaKernel C_pr dt Φ P_r d g_r E_r).IsReversible (μ₀.withDensity L) := by
    rw [surrogateMmalaKernel_def]
    refine ProbabilityTheory.isReversible_acceptRejectKernel_of_accepted hα_meas fun A B hA hB ↦ ?_
    have hflux : ∀ {S T : Set M}, MeasurableSet S → MeasurableSet T →
        (∫⁻ m₁ in S, ∫⁻ m₂ in T, α m₁ m₂ ∂(surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r m₁)
            ∂(μ₀.withDensity L)) =
          ∫⁻ p in S ×ˢ T, min (L p.1 * q p.1 p.2) (L p.2 * q p.2 p.1) ∂(μ₀ ⊗ₘ Q_pcn) :=
      fun {S T} hS hT ↦ by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul μ₀ hL_meas
          (hα_meas.setLIntegral_kernel_prod_right hT) hS]
        simp only [Pi.mul_apply]
        have hinner : ∀ m₁ : M,
            L m₁ * (∫⁻ m₂ in T, α m₁ m₂ ∂(surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r m₁)) =
              ∫⁻ m₂ in T, min (L m₁ * q m₁ m₂) (L m₂ * q m₂ m₁) ∂(Q_pcn m₁) := fun m₁ ↦ by
          have hqm : Measurable (q m₁) := hq_meas.comp measurable_prodMk_left
          have hαm : Measurable (α m₁) := hα_meas.comp measurable_prodMk_left
          rw [surrogateMmalaProposalKernel_def, Kernel.withDensity_apply Q_pcn hq_meas m₁,
            setLIntegral_withDensity_eq_setLIntegral_mul _ hqm hαm hT,
            ← lintegral_const_mul (L m₁) (hqm.mul hαm)]
          refine lintegral_congr fun m₂ ↦ ?_
          simp only [Pi.mul_apply]
          rw [← mul_assoc, hα_eq]
          exact ProbabilityTheory.mul_mhAcceptProb_eq_min
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        rw [lintegral_congr hinner, ← Measure.setLIntegral_compProd hmin_meas hS hT]
    rw [hflux hA hB, hflux hB hA]
    have hswap : (μ₀ ⊗ₘ Q_pcn).map Prod.swap = μ₀ ⊗ₘ Q_pcn :=
      ProbabilityTheory.isReversible_iff_map_swap_compProd.mp
        (isReversible_pcnProposal C_pr (abs_pcnStepSize_lt_one hdt).le)
    conv_lhs => rw [← hswap]
    rw [setLIntegral_map (hA.prod hB) hmin_meas measurable_swap, preimage_swap_prod]
    exact lintegral_congr fun p ↦ min_comm _ _
  rw [posteriorMeasure_eq_smul_withDensity μ₀ hΦ]
  exact ProbabilityTheory.isReversible_smul_measure hrev_wd _

/-- Stage-1 Delayed-Acceptance Metropolis–Hastings kernel using the surrogate mMALA proposal and
the reduced Stage-1 acceptance ratio `daStageOneReducedTRR` (`eq:da_dino_trr_1`, `alg:mcmc`). -/
def daStageOneKernel (C_pr : M →L[ℝ] M) (dt : ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (P_r : R_r → R_r →L[ℝ] R_r)
    (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) : Kernel M M :=
  ProbabilityTheory.acceptRejectKernel
    (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r)
    (fun m₁ m₂ ↦
      ENNReal.ofReal (min 1 (daStageOneReducedTRR dt C_n_inv v fNN y P_r d g_r (E_r m₁) (E_r m₂))))

/-- Definitional unfolding of `daStageOneKernel`. -/
theorem daStageOneKernel_def (C_pr : M →L[ℝ] M) (dt : ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (P_r : R_r → R_r →L[ℝ] R_r)
    (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) :
    daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r =
      ProbabilityTheory.acceptRejectKernel
        (surrogateMmalaProposalKernel C_pr dt P_r d g_r E_r)
        (fun m₁ m₂ ↦
          ENNReal.ofReal
            (min 1 (daStageOneReducedTRR dt C_n_inv v fNN y P_r d g_r (E_r m₁) (E_r m₂)))) :=
  by rfl

/-- Identification of `daStageOneKernel` as `surrogateMmalaKernel` targeting the surrogate reduced
data misfit. -/
theorem daStageOneKernel_eq_surrogateMmalaKernel (C_pr : M →L[ℝ] M) (dt : ℝ)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) :
    daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r =
      surrogateMmalaKernel C_pr dt
        (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) P_r d g_r E_r := by rfl

/-- `daStageOneKernel` is a Markov kernel. -/
theorem isMarkovKernel_daStageOneKernel {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) {fNN : R_r → Y_obs} (hfNN : Measurable fNN)
    (y : Y_obs) {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ w : R_r, Measurable (fun z : R_r ↦ P_r z w))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) :
    IsMarkovKernel (daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r) := by
  have hΦ_tilde : Measurable (fun m : M ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) := by
    simp only [surrogateReducedMisfit_apply]; fun_prop
  rw [daStageOneKernel_eq_surrogateMmalaKernel]
  exact isMarkovKernel_surrogateMmalaKernel hPos htc hψ hExt hΦ_tilde hP_orth hP_meas hd_nn
    hd_meas hg_meas hdt

/-- **Stage-1 detailed balance (`eq:da_dino_trr_1`, `sec_05.tex:106-112`)**: `daStageOneKernel` is
reversible with respect to the surrogate posterior
`posteriorMeasure (priorMeasure C_pr) (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m))`. -/
theorem isReversible_daStageOneKernel (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) {fNN : R_r → Y_obs} (hfNN : Measurable fNN) (y : Y_obs)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_meas : ∀ w : R_r, Measurable (fun z : R_r ↦ P_r z w))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) (E_r : M →L[ℝ] R_r) {dt : ℝ} (hdt : 0 < dt) :
    (daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r).IsReversible
      (posteriorMeasure (priorMeasure C_pr)
        (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m))) := by
  have hΦ_tilde : Measurable (fun m : M ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) := by
    simp only [surrogateReducedMisfit_apply]; fun_prop
  rw [daStageOneKernel_eq_surrogateMmalaKernel]
  exact isReversible_surrogateMmalaKernel C_pr hΦ_tilde hP_meas hd_nn hd_meas hg_meas E_r hdt

/-- The full two-stage Delayed-Acceptance DINO-mMALA transition kernel of Algorithm 1
(`alg:mcmc`, `sec_05.tex:113-148`). -/
def daDinoMmalaKernel (C_pr : M →L[ℝ] M) (dt : ℝ) (Φ : M → ℝ) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (P_r : R_r → R_r →L[ℝ] R_r)
    (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) : Kernel M M :=
  daTransitionKernel
    (daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r)
    Φ (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m))

/-- Definitional unfolding of `daDinoMmalaKernel`. -/
theorem daDinoMmalaKernel_def (C_pr : M →L[ℝ] M) (dt : ℝ) (Φ : M → ℝ)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs)
    (P_r : R_r → R_r →L[ℝ] R_r) (d : R_r → Fin r → ℝ) (g_r : R_r → R_r) (E_r : M →L[ℝ] R_r) :
    daDinoMmalaKernel C_pr dt Φ C_n_inv v fNN y P_r d g_r E_r =
      daTransitionKernel
        (daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r)
        Φ (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) := by rfl

/-- `daDinoMmalaKernel` is a Markov kernel. -/
theorem isMarkovKernel_daDinoMmalaKernel {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {Φ : M → ℝ} (hΦ : Measurable Φ)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) {fNN : R_r → Y_obs} (hfNN : Measurable fNN)
    (y : Y_obs) {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ w : R_r, Measurable (fun z : R_r ↦ P_r z w))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) :
    IsMarkovKernel (daDinoMmalaKernel C_pr dt Φ C_n_inv v fNN y P_r d g_r E_r) := by
  have _ : IsMarkovKernel (daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r) :=
    isMarkovKernel_daStageOneKernel hPos htc hψ hExt C_n_inv v hfNN y hP_orth hP_meas hd_nn
      hd_meas hg_meas hdt
  have hΦ_tilde : Measurable (fun m : M ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) := by
    simp only [surrogateReducedMisfit_apply]; fun_prop
  rw [daDinoMmalaKernel_def, daTransitionKernel_def]
  exact ProbabilityTheory.isMarkovKernel_delayedAcceptanceKernel _
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ_tilde.neg))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg))

/-- **Algorithm 1 (`alg:mcmc`) Posterior Reversibility (`sec_05.tex:113-148`)**: the two-stage
Delayed-Acceptance DINO-mMALA kernel is reversible with respect to the true infinite-dimensional
Bayesian posterior `posteriorMeasure (priorMeasure C_pr) Φ`. -/
theorem isReversible_daDinoMmalaKernel {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {Φ : M → ℝ} (hΦ : Measurable Φ)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) {fNN : R_r → Y_obs} (hfNN : Measurable fNN)
    (y : Y_obs) {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ w : R_r, Measurable (fun z : R_r ↦ P_r z w))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) :
    (daDinoMmalaKernel C_pr dt Φ C_n_inv v fNN y P_r d g_r E_r).IsReversible
      (posteriorMeasure (priorMeasure C_pr) Φ) := by
  have _ : IsMarkovKernel (daStageOneKernel C_pr dt C_n_inv v fNN y P_r d g_r E_r) :=
    isMarkovKernel_daStageOneKernel hPos htc hψ hExt C_n_inv v hfNN y hP_orth hP_meas hd_nn
      hd_meas hg_meas hdt
  have hΦ_tilde : Measurable (fun m : M ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) := by
    simp only [surrogateReducedMisfit_apply]; fun_prop
  have hZ_tilde : 0 < posteriorPartition (priorMeasure C_pr)
      (fun m ↦ surrogateReducedMisfit C_n_inv v fNN y (E_r m)) :=
    posteriorPartition_pos (priorMeasure C_pr) hΦ_tilde
      (fun m ↦ surrogateReducedMisfit_nonneg C_n_inv v fNN y (E_r m))
  rw [daDinoMmalaKernel_def]
  exact isReversible_daTransitionKernel (priorMeasure C_pr) _ hΦ hΦ_tilde hZ_tilde
    (isReversible_daStageOneKernel C_pr C_n_inv v hfNN y hP_meas hd_nn hd_meas hg_meas E_r hdt)

/-- **Algorithm 1 (`alg:mcmc`) Posterior Stationarity**: the true Bayesian posterior
`posteriorMeasure (priorMeasure C_pr) Φ` is invariant under `daDinoMmalaKernel`. -/
theorem invariant_daDinoMmalaKernel {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {Φ : M → ℝ} (hΦ : Measurable Φ)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) {fNN : R_r → Y_obs} (hfNN : Measurable fNN)
    (y : Y_obs) {P_r : R_r → R_r →L[ℝ] R_r} (hP_orth : ∀ z, (P_r z)† ∘L P_r z = 1)
    (hP_meas : ∀ w : R_r, Measurable (fun z : R_r ↦ P_r z w))
    {d : R_r → Fin r → ℝ} (hd_nn : ∀ z j, 0 ≤ d z j)
    (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) {dt : ℝ} (hdt : 0 < dt) :
    (daDinoMmalaKernel C_pr dt Φ C_n_inv v fNN y P_r d g_r E_r).Invariant
      (posteriorMeasure (priorMeasure C_pr) Φ) := by
  have _ : IsMarkovKernel (daDinoMmalaKernel C_pr dt Φ C_n_inv v fNN y P_r d g_r E_r) :=
    isMarkovKernel_daDinoMmalaKernel hPos htc hψ hExt hΦ C_n_inv v hfNN y hP_orth hP_meas hd_nn
      hd_meas hg_meas hdt
  exact (isReversible_daDinoMmalaKernel hPos htc hψ hExt hΦ C_n_inv v hfNN y hP_orth hP_meas
    hd_nn hd_meas hg_meas hdt).invariant

end SurrogateAlgorithmOne

end Papers.arxiv_2403_08220

end
