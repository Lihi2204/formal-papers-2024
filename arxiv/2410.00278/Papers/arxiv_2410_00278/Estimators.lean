module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_00278.Defs
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Probability.Independence.Integration

/-!
# Semigroup Decay, Poisson Resolvents, Replica Scaling, and Fluctuation Estimators

This module defines the $K$-replica Monte Carlo model, exponential semigroup decay assumptions in
$L^2_0(\mu)$ and $L^4_0(\mu)$, the forward and adjoint Poisson resolvent operators
$-\mathcal{L}^{-1}$ and $-(\mathcal{L}^*)^{-1}$, the transport coefficient
$\rho(f, g) = \langle f, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)}$, and all Green–Kubo,
half-Einstein, control-variate, and PINN residual estimators studied in `arXiv:2410.00278v1`.

## Main declarations

* `Papers.«arxiv-2410.00278».IsIIDReplicas`, `Papers.«arxiv-2410.00278».isIIDReplicas_pi`
* `Papers.«arxiv-2410.00278».SemigroupDecayL2`, `Papers.«arxiv-2410.00278».SemigroupDecayL4`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.negInvGenerator`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.poissonSol`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.adjNegInvGenerator`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.adjPoissonSol`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.transportCoeff`
* `Papers.«arxiv-2410.00278».gkEstimator`, `Papers.«arxiv-2410.00278».heEstimator`
* `Papers.«arxiv-2410.00278».gkForwardCorrEstimator`,
  `Papers.«arxiv-2410.00278».heForwardCorrEstimator`,
  `Papers.«arxiv-2410.00278».gkAdjointCorrEstimator`,
  `Papers.«arxiv-2410.00278».heAdjointCorrEstimator`,
  `Papers.«arxiv-2410.00278».gkCombinedCorrEstimator`,
  `Papers.«arxiv-2410.00278».heCombinedCorrEstimator`
* `Papers.«arxiv-2410.00278».pinnContinuousLoss`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 1 (`\eqref{eq:tc_ip}`, `\eqref{eq:poisson_G_intro}`),
  Section 2 (`\label{as:semigroup_decay}`, `\label{cor:well_posedness_poisson}`,
  `\eqref{eq:GK_estimator}`, `\eqref{eq:HE_gen_estimator}`), Section 3
  (`\eqref{eq:GK_cv_t_estimator}`–`\eqref{eq:HE_cv_both_estimator}`), Section 4.1
  (`\eqref{eq:loss_continuous}`), and Appendix A (`\label{as:semigroup_decay_L4}`).

## Formalization notes

None in this module (see `README.md` under `## Formalization Notes` for downstream notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Independent and identically distributed $K$-trajectory replicas -/

section Replicas

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- `IsIIDReplicas D X_rep P_rep` expresses that $(X^k)_{k \in \mathrm{Fin}\,K}$ on
$(\Omega_{\mathrm{rep}}, \mathbf{P}_{\mathrm{rep}})$ consists of $K$ mutually independent
realizations of `D.traj`. -/
def IsIIDReplicas (D : StationaryItoDiffusion μ ℱ W P)
    {K : ℕ} {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    (X_rep : Fin K → ℝ≥0 → Ω_rep → 𝒳) (P_rep : Measure Ω_rep) : Prop :=
  IsProbabilityMeasure P_rep ∧
    ∃ π : Fin K → Ω_rep → Ω,
      iIndepFun π P_rep ∧
      (∀ k : Fin K, HasLaw (π k) P P_rep) ∧
      ∀ (k : Fin K) (t : ℝ≥0) (ω : Ω_rep), X_rep k t ω = D.traj t (π k ω)

lemma isIIDReplicas_def (D : StationaryItoDiffusion μ ℱ W P)
    {K : ℕ} {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    (X_rep : Fin K → ℝ≥0 → Ω_rep → 𝒳) (P_rep : Measure Ω_rep) :
    IsIIDReplicas D X_rep P_rep =
      (IsProbabilityMeasure P_rep ∧
        ∃ π : Fin K → Ω_rep → Ω,
          iIndepFun π P_rep ∧
          (∀ k : Fin K, HasLaw (π k) P P_rep) ∧
          ∀ (k : Fin K) (t : ℝ≥0) (ω : Ω_rep), X_rep k t ω = D.traj t (π k ω)) := by
  rfl

lemma IsIIDReplicas.isProbabilityMeasure {D : StationaryItoDiffusion μ ℱ W P}
    {K : ℕ} {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X_rep : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X_rep P_rep) : IsProbabilityMeasure P_rep :=
  hrep.1

/-- Single-trajectory specialization ($K = 1$) on $(\Omega, \mathbf{P})$ itself. -/
theorem StationaryItoDiffusion.isIIDReplicas_one
    (D : StationaryItoDiffusion μ ℱ W P) :
    IsIIDReplicas D (fun (_ : Fin 1) ↦ D.traj) P := by
  have := D.isProbabilityMeasure
  refine ⟨this, fun _ ↦ id, ?_, fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩, fun _ _ _ ↦ rfl⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S f _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
  · simp
  · have hS : S = {0} := by ext j; fin_cases j; simp [Subsingleton.elim i 0 ▸ hi]
    subst hS; simp

/-- Canonical $K$-replica realization on the product space $(\Omega^K, \mathbf{P}^{\otimes K})$. -/
theorem isIIDReplicas_pi (D : StationaryItoDiffusion μ ℱ W P) (K : ℕ) :
    IsIIDReplicas D (fun (k : Fin K) (t : ℝ≥0) (ω : Fin K → Ω) ↦ D.traj t (ω k))
      (Measure.pi fun _ : Fin K ↦ P) := by
  have := D.isProbabilityMeasure
  refine ⟨inferInstance, fun k ω ↦ ω k, iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin K ↦ P) k).map_eq⟩,
    fun _ _ _ ↦ rfl⟩

/-- Expectation of an average of $K \ge 1$ i.i.d. trajectory functionals equals the single-path
expectation. -/
theorem IsIIDReplicas.integral_avg_eq {D : StationaryItoDiffusion μ ℱ W P}
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X_rep : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X_rep P_rep)
    {Ψ : (ℝ≥0 → Ω_rep → 𝒳) → Ω_rep → ℝ} {Ψ₁ : Ω → ℝ}
    (hΨ₁ : Integrable Ψ₁ P)
    (hcomp : ∀ (π : Fin K → Ω_rep → Ω),
      (∀ k t ω, X_rep k t ω = D.traj t (π k ω)) →
      ∀ k ω, Ψ (X_rep k) ω = Ψ₁ (π k ω)) :
    (∫ ω, ((K : ℝ)⁻¹ * ∑ k : Fin K, Ψ (X_rep k) ω) ∂P_rep) = ∫ ω, Ψ₁ ω ∂P := by
  obtain ⟨_, π, _, hlaw, hX⟩ := hrep
  have heq (k : Fin K) : Ψ (X_rep k) = Ψ₁ ∘ π k := funext (hcomp π hX k)
  have hint (k : Fin K) : Integrable (Ψ (X_rep k)) P_rep := by
    rw [heq k]
    exact (hlaw k).integrable_comp hΨ₁
  have hmean (k : Fin K) : ∫ ω, Ψ (X_rep k) ω ∂P_rep = ∫ ω, Ψ₁ ω ∂P := by
    rw [heq k]
    exact (hlaw k).integral_comp hΨ₁.1
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  field_simp [hK]

/-- Variance of an average of $K \ge 1$ i.i.d. square-integrable trajectory functionals scales by
$K^{-1}$. -/
theorem IsIIDReplicas.variance_avg_eq {D : StationaryItoDiffusion μ ℱ W P}
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X_rep : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X_rep P_rep)
    {Ψ : (ℝ≥0 → Ω_rep → 𝒳) → Ω_rep → ℝ} {Ψ₁ : Ω → ℝ}
    (hΨ₁ : MemLp Ψ₁ 2 P)
    (hcomp : ∀ (π : Fin K → Ω_rep → Ω),
      (∀ k t ω, X_rep k t ω = D.traj t (π k ω)) →
      ∀ k ω, Ψ (X_rep k) ω = Ψ₁ (π k ω)) :
    variance (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Ψ (X_rep k) ω) P_rep =
      (K : ℝ)⁻¹ * variance Ψ₁ P := by
  obtain ⟨_, π, hindep, hlaw, hX⟩ := hrep
  let Ψ' : Ω → ℝ := (hΨ₁.toLp Ψ₁ : Ω → ℝ)
  have hΨ'_meas : Measurable Ψ' := (Lp.stronglyMeasurable _).measurable
  have hΨ'_ae : Ψ₁ =ᵐ[P] Ψ' := hΨ₁.coeFn_toLp.symm
  have hZ_ae (k : Fin K) : Ψ (X_rep k) =ᵐ[P_rep] Ψ' ∘ π k := by
    have hcomp_eq : Ψ (X_rep k) = Ψ₁ ∘ π k := funext (hcomp π hX k)
    rw [hcomp_eq]
    exact ae_eq_comp_of_hasLaw (hlaw k) hΨ'_ae
  have hsum_ae : (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Ψ (X_rep k) ω) =ᵐ[P_rep]
      ((K : ℝ)⁻¹ • ∑ k : Fin K, (Ψ' ∘ π k)) := by
    filter_upwards [ae_all_iff.mpr hZ_ae] with ω hω
    simp [Pi.smul_apply, smul_eq_mul, hω]
  rw [variance_congr hsum_ae, variance_smul]
  have hindep_Z : iIndepFun (fun k ↦ Ψ' ∘ π k) P_rep :=
    hindep.comp (fun _ ↦ Ψ') (fun _ ↦ hΨ'_meas)
  have hmem_Z (k : Fin K) : MemLp (Ψ' ∘ π k) 2 P_rep :=
    (hlaw k).memLp_comp (Lp.memLp _)
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin K)))
      fun i j ↦ IndepFun (Ψ' ∘ π i) (Ψ' ∘ π j) P_rep :=
    fun i _ j _ hij ↦ hindep_Z.indepFun hij
  rw [IndepFun.variance_sum (fun k _ ↦ hmem_Z k) hpair]
  have hvar_eq (k : Fin K) : variance (Ψ' ∘ π k) P_rep = variance Ψ₁ P := by
    have hid : IdentDistrib (Ψ' ∘ π k) Ψ' P_rep P :=
      { aemeasurable_fst := hΨ'_meas.comp_aemeasurable (hlaw k).aemeasurable
        aemeasurable_snd := hΨ'_meas.aemeasurable
        map_eq := by
          rw [← AEMeasurable.map_map_of_aemeasurable hΨ'_meas.aemeasurable (hlaw k).aemeasurable,
            (hlaw k).map_eq] }
    rw [hid.variance_eq, variance_congr hΨ'_ae]
  simp_rw [hvar_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  field_simp [hK]

end Replicas

/-! ### 2. Semigroup decay assumptions, Poisson resolvents, and transport coefficient -/

section AssumptionsAndPoisson

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Exponential decay of a contraction semigroup on $L^2_0(\mu)$:
$\lVert e^{t\mathcal{L}} \rVert_{\mathcal{B}(L^2_0(\mu))} \le L e^{-\lambda t}$ for constants
$L \ge 0$ and $\lambda > 0$. -/
def SemigroupDecayL2 (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (S : ContractionSemigroup (Lp ℝ 2 μ)) (L lam : ℝ) : Prop :=
  0 ≤ L ∧ 0 < lam ∧ ∀ (t : ℝ≥0) (φ : meanZeroLp ℝ μ),
    ‖S t (φ : Lp ℝ 2 μ)‖ ≤ L * Real.exp (-lam * (t : ℝ)) * ‖(φ : Lp ℝ 2 μ)‖

lemma semigroupDecayL2_def (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (S : ContractionSemigroup (Lp ℝ 2 μ)) (L lam : ℝ) :
    SemigroupDecayL2 μ S L lam =
      (0 ≤ L ∧ 0 < lam ∧ ∀ (t : ℝ≥0) (φ : meanZeroLp ℝ μ),
        ‖S t (φ : Lp ℝ 2 μ)‖ ≤ L * Real.exp (-lam * (t : ℝ)) * ‖(φ : Lp ℝ 2 μ)‖) := by
  rfl

variable {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

@[simp, grind =]
lemma semigroupDecayL2_iff {S : ContractionSemigroup (Lp ℝ 2 μ)} {L lam : ℝ} :
    SemigroupDecayL2 μ S L lam ↔
      0 ≤ L ∧ 0 < lam ∧ ∀ (t : ℝ≥0) (φ : meanZeroLp ℝ μ),
        ‖S t (φ : Lp ℝ 2 μ)‖ ≤ L * Real.exp (-lam * (t : ℝ)) * ‖(φ : Lp ℝ 2 μ)‖ := by
  rfl

lemma SemigroupDecayL2.L_nonneg {S : ContractionSemigroup (Lp ℝ 2 μ)} {L lam : ℝ}
    (h : SemigroupDecayL2 μ S L lam) : 0 ≤ L :=
  h.1

lemma SemigroupDecayL2.lam_pos {S : ContractionSemigroup (Lp ℝ 2 μ)} {L lam : ℝ}
    (h : SemigroupDecayL2 μ S L lam) : 0 < lam :=
  h.2.1

lemma SemigroupDecayL2.norm_semigroup_le {S : ContractionSemigroup (Lp ℝ 2 μ)} {L lam : ℝ}
    (h : SemigroupDecayL2 μ S L lam) (t : ℝ≥0) (φ : meanZeroLp ℝ μ) :
    ‖S t (φ : Lp ℝ 2 μ)‖ ≤ L * Real.exp (-lam * (t : ℝ)) * ‖(φ : Lp ℝ 2 μ)‖ :=
  h.2.2 t φ

/-- $L^2_0(\mu)$ exponential decay extends with identical constants $(L, \lambda)$ from
$(e^{t\mathcal{L}})_{t \ge 0}$ to its $L^2(\mu)$-adjoint $(e^{t\mathcal{L}^*})_{t \ge 0}$. -/
theorem SemigroupDecayL2.hilbertAdjoint (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    SemigroupDecayL2 μ D.semigroup.hilbertAdjoint L lam := by
  refine ⟨hdec.L_nonneg, hdec.lam_pos, fun t φ ↦ ?_⟩
  let ψ : meanZeroLp ℝ μ := D.meanZeroAdjointSemigroup t φ
  have hψ_coe : (ψ : Lp ℝ 2 μ) = D.semigroup.hilbertAdjoint t (φ : Lp ℝ 2 μ) :=
    D.coe_meanZeroAdjointSemigroup_apply t φ
  rw [← hψ_coe]
  by_cases h0 : ‖(ψ : Lp ℝ 2 μ)‖ = 0
  · rw [h0]
    exact mul_nonneg (mul_nonneg hdec.L_nonneg (Real.exp_nonneg _)) (norm_nonneg _)
  · have hpos : 0 < ‖(ψ : Lp ℝ 2 μ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖(ψ : Lp ℝ 2 μ)‖ * ‖(ψ : Lp ℝ 2 μ)‖ ≤
        (L * Real.exp (-lam * (t : ℝ)) * ‖(φ : Lp ℝ 2 μ)‖) * ‖(ψ : Lp ℝ 2 μ)‖ := by
      calc ‖(ψ : Lp ℝ 2 μ)‖ * ‖(ψ : Lp ℝ 2 μ)‖
          = ⟪(ψ : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ := by rw [real_inner_self_eq_norm_mul_norm]
        _ = ⟪(ψ : Lp ℝ 2 μ), D.semigroup.hilbertAdjoint t (φ : Lp ℝ 2 μ)⟫_ℝ := by rw [hψ_coe]
        _ = ⟪D.semigroup t (ψ : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ := by
              rw [ContractionSemigroup.hilbertAdjoint_apply,
                ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖D.semigroup t (ψ : Lp ℝ 2 μ)‖ * ‖(φ : Lp ℝ 2 μ)‖ :=
              real_inner_le_norm _ _
        _ ≤ (L * Real.exp (-lam * (t : ℝ)) * ‖(ψ : Lp ℝ 2 μ)‖) * ‖(φ : Lp ℝ 2 μ)‖ :=
              mul_le_mul_of_nonneg_right (hdec.norm_semigroup_le t ψ) (norm_nonneg _)
        _ = (L * Real.exp (-lam * (t : ℝ)) * ‖(φ : Lp ℝ 2 μ)‖) * ‖(ψ : Lp ℝ 2 μ)‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- Exponential decay of $e^{t\mathcal{L}}$ and its $L^2(\mu)$-adjoint $e^{t\mathcal{L}^*}$ on
$L^4_0(\mu)$ with constants $L_4 > 0$ and $\lambda_4 > 0$. -/
def SemigroupDecayL4 (D : StationaryItoDiffusion μ ℱ W P) (L4 lam4 : ℝ) : Prop :=
  0 < L4 ∧ 0 < lam4 ∧
    (∀ (t : ℝ≥0) (φ : 𝒳 → ℝ) (hφ : MemLpZero φ 4 μ),
      MemLp (D.semigroup t (hφ.to_two.memLp.toLp φ)) 4 μ ∧
        eLpNorm (D.semigroup t (hφ.to_two.memLp.toLp φ)) 4 μ ≤
          ENNReal.ofReal (L4 * Real.exp (-lam4 * (t : ℝ))) * eLpNorm φ 4 μ) ∧
    (∀ (t : ℝ≥0) (φ : 𝒳 → ℝ) (hφ : MemLpZero φ 4 μ),
      MemLp (D.semigroup.hilbertAdjoint t (hφ.to_two.memLp.toLp φ)) 4 μ ∧
        eLpNorm (D.semigroup.hilbertAdjoint t (hφ.to_two.memLp.toLp φ)) 4 μ ≤
          ENNReal.ofReal (L4 * Real.exp (-lam4 * (t : ℝ))) * eLpNorm φ 4 μ)

lemma semigroupDecayL4_def (D : StationaryItoDiffusion μ ℱ W P) (L4 lam4 : ℝ) :
    SemigroupDecayL4 D L4 lam4 =
      (0 < L4 ∧ 0 < lam4 ∧
        (∀ (t : ℝ≥0) (φ : 𝒳 → ℝ) (hφ : MemLpZero φ 4 μ),
          MemLp (D.semigroup t (hφ.to_two.memLp.toLp φ)) 4 μ ∧
            eLpNorm (D.semigroup t (hφ.to_two.memLp.toLp φ)) 4 μ ≤
              ENNReal.ofReal (L4 * Real.exp (-lam4 * (t : ℝ))) * eLpNorm φ 4 μ) ∧
        (∀ (t : ℝ≥0) (φ : 𝒳 → ℝ) (hφ : MemLpZero φ 4 μ),
          MemLp (D.semigroup.hilbertAdjoint t (hφ.to_two.memLp.toLp φ)) 4 μ ∧
            eLpNorm (D.semigroup.hilbertAdjoint t (hφ.to_two.memLp.toLp φ)) 4 μ ≤
              ENNReal.ofReal (L4 * Real.exp (-lam4 * (t : ℝ))) * eLpNorm φ 4 μ)) := by
  rfl

lemma SemigroupDecayL4.L4_pos {D : StationaryItoDiffusion μ ℱ W P} {L4 lam4 : ℝ}
    (h : SemigroupDecayL4 D L4 lam4) : 0 < L4 :=
  h.1

lemma SemigroupDecayL4.lam4_pos {D : StationaryItoDiffusion μ ℱ W P} {L4 lam4 : ℝ}
    (h : SemigroupDecayL4 D L4 lam4) : 0 < lam4 :=
  h.2.1

lemma SemigroupDecayL4.semigroup_bound {D : StationaryItoDiffusion μ ℱ W P} {L4 lam4 : ℝ}
    (h : SemigroupDecayL4 D L4 lam4) (t : ℝ≥0) (φ : 𝒳 → ℝ) (hφ : MemLpZero φ 4 μ) :
    MemLp (D.semigroup t (hφ.to_two.memLp.toLp φ)) 4 μ ∧
      eLpNorm (D.semigroup t (hφ.to_two.memLp.toLp φ)) 4 μ ≤
        ENNReal.ofReal (L4 * Real.exp (-lam4 * (t : ℝ))) * eLpNorm φ 4 μ :=
  h.2.2.1 t φ hφ

lemma SemigroupDecayL4.hilbertAdjoint_bound {D : StationaryItoDiffusion μ ℱ W P} {L4 lam4 : ℝ}
    (h : SemigroupDecayL4 D L4 lam4) (t : ℝ≥0) (φ : 𝒳 → ℝ) (hφ : MemLpZero φ 4 μ) :
    MemLp (D.semigroup.hilbertAdjoint t (hφ.to_two.memLp.toLp φ)) 4 μ ∧
      eLpNorm (D.semigroup.hilbertAdjoint t (hφ.to_two.memLp.toLp φ)) 4 μ ≤
        ENNReal.ofReal (L4 * Real.exp (-lam4 * (t : ℝ))) * eLpNorm φ 4 μ :=
  h.2.2.2 t φ hφ

/-- Growth bound `(ω, M) = (-lam, max L 1)` on `D.meanZeroSemigroup` induced by `SemigroupDecayL2`.
-/
theorem StationaryItoDiffusion.hasGrowthBound_meanZeroSemigroup
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    D.meanZeroSemigroup.toStronglyContinuousSemigroup.HasGrowthBound (-lam) (max L 1) := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_right L 1) fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  have h1 : ‖D.meanZeroSemigroup.toStronglyContinuousSemigroup.realOperator t φ‖ =
      ‖D.semigroup t.toNNReal (φ : Lp ℝ 2 μ)‖ := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← Submodule.norm_coe, D.coe_meanZeroSemigroup_apply]
  rw [h1]
  have h2 := hdec.norm_semigroup_le t.toNNReal φ
  rw [Real.coe_toNNReal t ht] at h2
  have hle : L * Real.exp (-lam * t) ≤ max L 1 * Real.exp (-lam * t) :=
    mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.exp_nonneg _)
  exact h2.trans
    (by rw [← Submodule.norm_coe]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Growth bound `(ω, M) = (-lam, max L 1)` on `D.meanZeroAdjointSemigroup` induced by
`SemigroupDecayL2`. -/
theorem StationaryItoDiffusion.hasGrowthBound_meanZeroAdjointSemigroup
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.HasGrowthBound (-lam) (max L 1) := by
  have hadj := hdec.hilbertAdjoint D
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_right L 1) fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  have h1 : ‖D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.realOperator t φ‖ =
      ‖D.semigroup.hilbertAdjoint t.toNNReal (φ : Lp ℝ 2 μ)‖ := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← Submodule.norm_coe, D.coe_meanZeroAdjointSemigroup_apply]
  rw [h1]
  have h2 := hadj.norm_semigroup_le t.toNNReal φ
  rw [Real.coe_toNNReal t ht] at h2
  have hle : L * Real.exp (-lam * t) ≤ max L 1 * Real.exp (-lam * t) :=
    mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.exp_nonneg _)
  exact h2.trans
    (by rw [← Submodule.norm_coe]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Bounded negative inverse operator $-\mathcal{L}^{-1} : L^2_0(\mu) \to L^2_0(\mu)$ given by the
resolvent at $0$. -/
def StationaryItoDiffusion.negInvGenerator
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    meanZeroLp ℝ μ →L[ℝ] meanZeroLp ℝ μ :=
  D.meanZeroSemigroup.toStronglyContinuousSemigroup.resolvent
    (D.hasGrowthBound_meanZeroSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos)

lemma StationaryItoDiffusion.negInvGenerator_def
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    D.negInvGenerator hdec =
      D.meanZeroSemigroup.toStronglyContinuousSemigroup.resolvent
        (D.hasGrowthBound_meanZeroSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos) := by
  rfl

/-- Canonical solution $G = -\mathcal{L}^{-1} g \in \mathcal{D}(\mathcal{L})$ to the Poisson
equation $-\mathcal{L} G = g$ for $g \in L^2_0(\mu)$. -/
def StationaryItoDiffusion.poissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) : ↥D.generatorDomain :=
  ⟨(D.negInvGenerator hdec hg.toMeanZeroLp : Lp ℝ 2 μ),
    (D.mem_meanZeroSemigroup_domain_iff _).mp
      (D.meanZeroSemigroup.toStronglyContinuousSemigroup.resolvent_mem_domain
        (D.hasGrowthBound_meanZeroSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos)
        hg.toMeanZeroLp)⟩

@[simp]
lemma StationaryItoDiffusion.coe_poissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    (D.poissonSol hdec hg : Lp ℝ 2 μ) =
      ((D.negInvGenerator hdec hg.toMeanZeroLp : meanZeroLp ℝ μ) : Lp ℝ 2 μ) := by
  rfl

/-- Bounded negative adjoint inverse operator $-(\mathcal{L}^*)^{-1} : L^2_0(\mu) \to L^2_0(\mu)$
given by the adjoint resolvent at $0$. -/
def StationaryItoDiffusion.adjNegInvGenerator
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    meanZeroLp ℝ μ →L[ℝ] meanZeroLp ℝ μ :=
  D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.resolvent
    (D.hasGrowthBound_meanZeroAdjointSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos)

lemma StationaryItoDiffusion.adjNegInvGenerator_def
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    D.adjNegInvGenerator hdec =
      D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.resolvent
        (D.hasGrowthBound_meanZeroAdjointSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos) := by
  rfl

/-- Canonical solution $F^* = -(\mathcal{L}^*)^{-1} f \in \mathcal{D}(\mathcal{L}^*)$ to the
adjoint Poisson equation $-\mathcal{L}^* F^* = f$ for $f \in L^2_0(\mu)$. -/
def StationaryItoDiffusion.adjPoissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) : ↥D.adjointDomain :=
  ⟨(D.adjNegInvGenerator hdec hf.toMeanZeroLp : Lp ℝ 2 μ),
    (D.mem_meanZeroAdjointSemigroup_domain_iff _).mp
      (D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.resolvent_mem_domain
        (D.hasGrowthBound_meanZeroAdjointSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos)
        hf.toMeanZeroLp)⟩

@[simp]
lemma StationaryItoDiffusion.coe_adjPoissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) :
    (D.adjPoissonSol hdec hf : Lp ℝ 2 μ) =
      ((D.adjNegInvGenerator hdec hf.toMeanZeroLp : meanZeroLp ℝ μ) : Lp ℝ 2 μ) := by
  rfl

/-- Transport coefficient $\rho(f, g) = \langle f, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)}$. -/
def StationaryItoDiffusion.transportCoeff
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) : ℝ :=
  ⟪(hf.toMeanZeroLp : Lp ℝ 2 μ), (D.negInvGenerator hdec hg.toMeanZeroLp : Lp ℝ 2 μ)⟫_ℝ

lemma StationaryItoDiffusion.transportCoeff_def
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    D.transportCoeff hdec hf hg =
      ⟪(hf.toMeanZeroLp : Lp ℝ 2 μ), (D.negInvGenerator hdec hg.toMeanZeroLp : Lp ℝ 2 μ)⟫_ℝ := by
  rfl

end AssumptionsAndPoisson

/-! ### 3. Fluctuation and control-variate estimators -/

section Estimators

variable {𝒳 Ω : Type*} {K : ℕ}

/-- Standard Green–Kubo estimator:
$\widehat{\rho}^{\mathrm{GK}}_{K, T} = \frac{1}{K} \sum_{k=1}^K \int_0^T g(X^k_t) f(X^k_0)\,
\mathrm{d}t$. -/
def gkEstimator (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, g (X k t.toNNReal ω) * f (X k 0 ω)

lemma gkEstimator_def (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (T : ℝ) :
    gkEstimator X f g T = fun ω ↦
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, g (X k t.toNNReal ω) * f (X k 0 ω) := by
  rfl

@[simp, grind =]
lemma gkEstimator_apply (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (T : ℝ) (ω : Ω) :
    gkEstimator X f g T ω =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, g (X k t.toNNReal ω) * f (X k 0 ω) := by
  rfl

/-- Generalized half-Einstein estimator:
$\widehat{\rho}^{\mathrm{HE}}_{K, T} = \frac{1}{TK} \sum_{k=1}^K \int_0^T \int_0^t
w\bigl(\frac{t-s}{T}\bigr) f(X^k_s) g(X^k_t)\,\mathrm{d}s\,\mathrm{d}t$. -/
def heEstimator (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω)

lemma heEstimator_def (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (T : ℝ) :
    heEstimator X w f g T = fun ω ↦ (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω) := by
  rfl

@[simp, grind =]
lemma heEstimator_apply (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (T : ℝ) (ω : Ω) :
    heEstimator X w f g T ω = (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω) := by
  rfl

/-- Almost-sure invariance of `gkEstimator` under $\mu$-a.e. modifications of $f$ and $g$
(permitting replacement of $f, g$ by measurable `toLp` representatives). -/
theorem gkEstimator_ae_eq_of_ae_eq [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {D : StationaryItoDiffusion μ ℱ W P} [MeasurableSpace Ω]
    {X : Fin K → ℝ≥0 → Ω → 𝒳} {P_rep : Measure Ω}
    (hrep : IsIIDReplicas D X P_rep)
    {f₁ f₂ g₁ g₂ : 𝒳 → ℝ} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) (T : ℝ) :
    gkEstimator X f₁ g₁ T =ᵐ[P_rep] gkEstimator X f₂ g₂ T := by
  obtain ⟨_, π, _, hlaw, hX⟩ := hrep
  have hf_k (k : Fin K) : (fun ω ↦ f₁ (X k 0 ω)) =ᵐ[P_rep] fun ω ↦ f₂ (X k 0 ω) := by
    simp_rw [hX]
    exact ae_eq_comp_of_hasLaw (hlaw k) (D.ae_eq_traj_of_ae_eq 0 hf)
  have hg_k (k : Fin K) : ∀ᵐ ω ∂P_rep, ∀ᵐ t : ℝ ∂volume,
      g₁ (X k t.toNNReal ω) = g₂ (X k t.toNNReal ω) := by
    simp_rw [hX]
    exact ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact D.ae_ae_traj_eq_of_ae_eq hg)
  filter_upwards [ae_all_iff.mpr hf_k, ae_all_iff.mpr hg_k] with ω hωf hωg
  simp only [gkEstimator_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hωg k] with t ht
  intro _
  rw [ht, hωf k]

/-- Almost-sure invariance of `heEstimator` under $\mu$-a.e. modifications of $f$ and $g$. -/
theorem heEstimator_ae_eq_of_ae_eq [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {D : StationaryItoDiffusion μ ℱ W P} [MeasurableSpace Ω]
    {X : Fin K → ℝ≥0 → Ω → 𝒳} {P_rep : Measure Ω}
    (hrep : IsIIDReplicas D X P_rep) (w : ℝ → ℝ)
    {f₁ f₂ g₁ g₂ : 𝒳 → ℝ} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) (T : ℝ) :
    heEstimator X w f₁ g₁ T =ᵐ[P_rep] heEstimator X w f₂ g₂ T := by
  obtain ⟨_, π, _, hlaw, hX⟩ := hrep
  have hf_k (k : Fin K) : ∀ᵐ ω ∂P_rep, ∀ᵐ s : ℝ ∂volume,
      f₁ (X k s.toNNReal ω) = f₂ (X k s.toNNReal ω) := by
    simp_rw [hX]
    exact ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact D.ae_ae_traj_eq_of_ae_eq hf)
  have hg_k (k : Fin K) : ∀ᵐ ω ∂P_rep, ∀ᵐ t : ℝ ∂volume,
      g₁ (X k t.toNNReal ω) = g₂ (X k t.toNNReal ω) := by
    simp_rw [hX]
    exact ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact D.ae_ae_traj_eq_of_ae_eq hg)
  filter_upwards [ae_all_iff.mpr hf_k, ae_all_iff.mpr hg_k] with ω hωf hωg
  simp only [heEstimator_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hωg k] with t ht
  intro _
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hωf k] with s hs
  intro _
  rw [hs, ht]

/-- Asymptotic variance weight factor $\zeta_w = \int_0^1 (1 - v) w(v)^2\,\mathrm{d}v$. -/
def heWeightFactor (w : ℝ → ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, (1 - v) * (w v) ^ 2

lemma heWeightFactor_def (w : ℝ → ℝ) :
    heWeightFactor w = ∫ v in (0 : ℝ)..1, (1 - v) * (w v) ^ 2 := by
  rfl

/-- Extended-nonnegative-real weight factor
$\zeta_w = \int_{[0, 1)} (1 - v) w(v)^2\,\mathrm{d}v \in [0, +\infty]$ allowing infinite
asymptotic variance weights. -/
def heWeightFactorENNReal (w : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Set.Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - v) * (w v) ^ 2)

lemma heWeightFactorENNReal_def (w : ℝ → ℝ) :
    heWeightFactorENNReal w = ∫⁻ v in Set.Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - v) * (w v) ^ 2) := by
  rfl

/-- Static trajectory-average estimator:
$\widehat{\rho}^{\mathrm{static}}_{K, T}(h, \psi) = \frac{1}{TK} \sum_{k=1}^K \int_0^T
h(X^k_t) \psi(X^k_t)\,\mathrm{d}t$. -/
def staticEstimator (X : Fin K → ℝ≥0 → Ω → 𝒳) (h ψ : 𝒳 → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  (T * (K : ℝ))⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, h (X k t.toNNReal ω) * ψ (X k t.toNNReal ω)

@[simp, grind =]
lemma staticEstimator_apply (X : Fin K → ℝ≥0 → Ω → 𝒳) (h ψ : 𝒳 → ℝ) (T : ℝ) (ω : Ω) :
    staticEstimator X h ψ T ω = (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
      ∫ t in (0 : ℝ)..T, h (X k t.toNNReal ω) * ψ (X k t.toNNReal ω) := by
  rfl

/-- Forward control-variate Green–Kubo correction estimator with shifted observable
$g + \mathcal{L}\psi_g$. -/
def gkForwardCorrEstimator [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (ψg : ↥D.generatorDomain) : ℝ → Ω → ℝ :=
  gkEstimator X f (fun x ↦ g x + D.genApply ψg x)

@[simp, grind =]
lemma gkForwardCorrEstimator_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω) :
    gkForwardCorrEstimator D X f g ψg T ω =
      gkEstimator X f (fun x ↦ g x + D.genApply ψg x) T ω := by
  rfl

/-- Forward control-variate half-Einstein correction estimator with shifted observable
$g + \mathcal{L}\psi_g$. -/
def heForwardCorrEstimator [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (ψg : ↥D.generatorDomain) :
    ℝ → Ω → ℝ :=
  heEstimator X w f (fun x ↦ g x + D.genApply ψg x)

@[simp, grind =]
lemma heForwardCorrEstimator_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (ψg : ↥D.generatorDomain)
    (T : ℝ) (ω : Ω) :
    heForwardCorrEstimator D X w f g ψg T ω =
      heEstimator X w f (fun x ↦ g x + D.genApply ψg x) T ω := by
  rfl

/-- Adjoint control-variate Green–Kubo correction estimator with shifted observable
$f + \mathcal{L}^*\psi_f$. -/
def gkAdjointCorrEstimator [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (ψf : ↥D.adjointDomain) : ℝ → Ω → ℝ :=
  gkEstimator X (fun x ↦ f x + D.adjGenApply ψf x) g

@[simp, grind =]
lemma gkAdjointCorrEstimator_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ) (ψf : ↥D.adjointDomain) (T : ℝ) (ω : Ω) :
    gkAdjointCorrEstimator D X f g ψf T ω =
      gkEstimator X (fun x ↦ f x + D.adjGenApply ψf x) g T ω := by
  rfl

/-- Adjoint control-variate half-Einstein correction estimator with shifted observable
$f + \mathcal{L}^*\psi_f$. -/
def heAdjointCorrEstimator [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (ψf : ↥D.adjointDomain) :
    ℝ → Ω → ℝ :=
  heEstimator X w (fun x ↦ f x + D.adjGenApply ψf x) g

@[simp, grind =]
lemma heAdjointCorrEstimator_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ) (ψf : ↥D.adjointDomain)
    (T : ℝ) (ω : Ω) :
    heAdjointCorrEstimator D X w f g ψf T ω =
      heEstimator X w (fun x ↦ f x + D.adjGenApply ψf x) g T ω := by
  rfl

/-- Combined control-variate Green–Kubo correction estimator with shifted observables
$f + \mathcal{L}^*\psi_f$ and $g + \mathcal{L}\psi_g$. -/
def gkCombinedCorrEstimator [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ)
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) : ℝ → Ω → ℝ :=
  gkEstimator X (fun x ↦ f x + D.adjGenApply ψf x) (fun x ↦ g x + D.genApply ψg x)

@[simp, grind =]
lemma gkCombinedCorrEstimator_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (f g : 𝒳 → ℝ)
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω) :
    gkCombinedCorrEstimator D X f g ψf ψg T ω =
      gkEstimator X (fun x ↦ f x + D.adjGenApply ψf x) (fun x ↦ g x + D.genApply ψg x) T ω := by
  rfl

/-- Combined control-variate half-Einstein correction estimator with shifted observables
$f + \mathcal{L}^*\psi_f$ and $g + \mathcal{L}\psi_g$. -/
def heCombinedCorrEstimator [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ)
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) : ℝ → Ω → ℝ :=
  heEstimator X w (fun x ↦ f x + D.adjGenApply ψf x) (fun x ↦ g x + D.genApply ψg x)

@[simp, grind =]
lemma heCombinedCorrEstimator_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (X : Fin K → ℝ≥0 → Ω → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ)
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω) :
    heCombinedCorrEstimator D X w f g ψf ψg T ω =
      heEstimator X w (fun x ↦ f x + D.adjGenApply ψf x) (fun x ↦ g x + D.genApply ψg x) T ω := by
  rfl

/-- Continuous-level PINN mean-squared residual loss
$\mathscr{L}(\phi) = \int_{\mathcal{X}} (\mathcal{L}\phi(x) + f(x))^2\,\mu(\mathrm{d}x)$. -/
def pinnContinuousLoss [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (f : 𝒳 → ℝ) (ϕ : ↥D.generatorDomain) : ℝ :=
  ∫ x, (D.genApply ϕ x + f x) ^ 2 ∂μ

@[simp, grind =]
lemma pinnContinuousLoss_apply [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (D : StationaryItoDiffusion μ ℱ W P)
    (f : 𝒳 → ℝ) (ϕ : ↥D.generatorDomain) :
    pinnContinuousLoss D f ϕ = ∫ x, (D.genApply ϕ x + f x) ^ 2 ∂μ := by
  rfl

end Estimators

end Papers.arxiv_2410_00278

end
end
