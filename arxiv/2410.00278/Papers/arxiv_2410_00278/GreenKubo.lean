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

public import Papers.arxiv_2410_00278.Estimators

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import Mathlib.Probability.Moments.Covariance

/-!
# Poisson Equation Well-Posedness and Standard Green–Kubo Estimator Analysis

This module establishes the well-posedness of forward and adjoint Poisson equations in $L^2_0(\mu)$,
the Bochner-integral and Green–Kubo representations of the transport coefficient $\rho(f, g)$, and
the nonasymptotic bias bound and exact asymptotic variance scaling of the standard $K$-replica
Green–Kubo estimator $\widehat{\rho}^{\mathrm{GK}}_{K, T}$ for `arXiv:2410.00278v1`:

1. **Poisson resolvents and Green–Kubo formula**:
   Bochner integral representation of $-\mathcal{L}^{-1}$ on $L^2_0(\mu)$, sharp operator norm
   bounds $\lVert -\mathcal{L}^{-1} \rVert_{\mathcal{B}(L^2_0(\mu))} \le L/\lambda$ and
   $\lVert -(\mathcal{L}^*)^{-1} \rVert_{\mathcal{B}(L^2_0(\mu))} \le L/\lambda$, existence and
   uniqueness in $L^2_0(\mu)$ for $-\mathcal{L}G = g$ and $-\mathcal{L}^*F^* = f$, adjoint
   duality $\rho(f, g) = \langle F^*, g \rangle_{L^2(\mu)}$, the Green–Kubo correlation integral
   identity $\rho(f, g) = \int_0^{+\infty} \mathbf{E}[f(X_0) g(X_t)]\,\mathrm{d}t$, and diagonal
   Dirichlet positivity $\rho(g, g) = \frac{1}{2}\overline{\chi}_G \ge 0$.
2. **Time-truncation bias of the Green–Kubo estimator**:
   Integrability and expectation identity for $\widehat{\rho}^{\mathrm{GK}}_{K, T}$, and
   $|\mathbf{E}[\widehat{\rho}^{\mathrm{GK}}_{K, T}] - \rho(f, g)| \le
   \frac{L}{\lambda}\lVert g \rVert_{L^2(\mu)} \lVert f \rVert_{L^2(\mu)} e^{-\lambda T}$.
3. **Asymptotic variance of the Green–Kubo estimator**:
   $\lim_{T \to +\infty} T^{-1}\mathrm{Var}(\widehat{\rho}^{\mathrm{GK}}_{K, T}) =
   \frac{2\lVert f \rVert_{L^2(\mu)}^2 \langle g, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)}}{K}$.

## Main declarations

* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.negInvGenerator_apply_eq_integral`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.norm_negInvGenerator_le`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.norm_poissonSol_le`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.neg_genApply_poissonSol`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.eq_poissonSol_of_neg_genApply_eq`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.norm_adjNegInvGenerator_le`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.neg_adjGenApply_adjPoissonSol`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.eq_adjPoissonSol_of_neg_adjGenApply_eq`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.transportCoeff_eq_inner_adjPoissonSol`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.integrableOn_corr_Ici`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.transportCoeff_eq_greenKubo_integral`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.inner_poissonSol_eq_half_chiBar`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.transportCoeff_self_nonneg`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.transportCoeff_self_le`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.dirichletEnergy_eq_half_inner_add`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.chi_constLpTwo_one`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.diffGrad_constLpTwo_one`
* `Papers.«arxiv-2410.00278».integrable_gkEstimator`,
  `Papers.«arxiv-2410.00278».integral_gkEstimator_eq`,
  `Papers.«arxiv-2410.00278».abs_expect_gkEstimator_sub_transportCoeff_le`
* `Papers.«arxiv-2410.00278».tendsto_inv_mul_variance_gkEstimator`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 1 (`\eqref{eq:GK}`), Section 2
  (`\label{cor:well_posedness_poisson}`, `\label{prop:bias_standard_GK}`,
  `\eqref{eq:statement_bias_std_GK}`, `\label{prop:variance_standard_GK}`), and Section 3
  (`\eqref{eq:poisson_varphi_f}`, `\eqref{eq:poisson_varphi_g}`).

## Formalization notes

None in this module (see `README.md` under `## Formalization Notes` for downstream notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Well-posedness of Poisson equations and the Green–Kubo formula -/

section PoissonAndGreenKubo

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrableOn_semigroup_Ioi (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) (φ : meanZeroLp ℝ μ) :
    IntegrableOn (fun t : ℝ ↦ D.semigroup t.toNNReal (φ : Lp ℝ 2 μ)) (Set.Ioi 0) volume := by
  have hint := D.meanZeroSemigroup.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    (D.hasGrowthBound_meanZeroSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos) φ
  refine ((meanZeroLp ℝ μ).subtypeL.integrable_comp hint.integrable).congr (.of_forall fun t ↦ ?_)
  simp [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

private lemma corr_eq_inner_semigroup (D : StationaryItoDiffusion μ ℱ W P)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ) :
    ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P =
      ⟪hf.toLp f, D.semigroup t.toNNReal (hg.toLp g)⟫_ℝ := by
  simpa only [tsub_zero] using
    D.integral_traj_mul_eq_inner_semigroup (zero_le : (0 : ℝ≥0) ≤ t.toNNReal) hf hg

private lemma integral_traj_comp_eq (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0)
    {φ : 𝒳 → ℝ} (hφ : AEStronglyMeasurable φ μ) :
    (∫ ω, φ (D.traj t ω) ∂P) = ∫ x, φ x ∂μ :=
  (D.hasLaw_traj t).integral_comp hφ

private lemma opNorm_resolvent_zero_le {S : ContractionSemigroup (Lp ℝ 2 μ)}
    {S₀ : ContractionSemigroup (meanZeroLp ℝ μ)}
    (hcoe : ∀ (t : ℝ≥0) (φ : meanZeroLp ℝ μ), ((S₀ t φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) = S t φ)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ S L lam)
    (hb : S₀.toStronglyContinuousSemigroup.HasGrowthBound (-lam) (max L 1)) :
    ‖S₀.toStronglyContinuousSemigroup.resolvent hb 0 (neg_lt_zero.mpr hdec.lam_pos)‖ ≤ L / lam := by
  let T₀ := S₀.toStronglyContinuousSemigroup
  have hneg : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hdec.L_nonneg hdec.lam_pos.le) fun φ ↦ ?_
  have hint := T₀.integrableOn_resolvent_integrand hb 0 hneg φ
  have hrep : ((T₀.resolvent hb 0 hneg φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      ∫ t in Set.Ioi (0 : ℝ), S t.toNNReal (φ : Lp ℝ 2 μ) := by
    change (meanZeroLp ℝ μ).subtypeL (T₀.resolvent hb 0 hneg φ) = _
    rw [StronglyContinuousSemigroup.resolvent_apply,
      ← ContinuousLinearMap.integral_comp_comm (meanZeroLp ℝ μ).subtypeL hint.integrable]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [T₀, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, hcoe]
  rw [← Submodule.norm_coe, hrep]
  have hexp : IntegrableOn (fun t : ℝ ↦ (L * ‖(φ : Lp ℝ 2 μ)‖) * Real.exp (-lam * t))
      (Set.Ioi 0) volume := (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  calc ‖∫ t in Set.Ioi (0 : ℝ), S t.toNNReal (φ : Lp ℝ 2 μ)‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), (L * ‖(φ : Lp ℝ 2 μ)‖) * Real.exp (-lam * t) := by
          refine norm_integral_le_of_norm_le hexp.integrable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          have hle := hdec.norm_semigroup_le t.toNNReal φ
          rw [Real.coe_toNNReal t ht.le] at hle
          exact hle.trans_eq (by ring)
    _ = L / lam * ‖φ‖ := by
          rw [integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero,
            Submodule.norm_coe]
          have hlam : lam ≠ 0 := hdec.lam_pos.ne'
          field_simp [hlam]

/-- Bochner integral representation of $-\mathcal{L}^{-1}\varphi$ over $(0, +\infty)$ in
$L^2(\mu)$. -/
theorem StationaryItoDiffusion.negInvGenerator_apply_eq_integral_Ioi
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) (φ : meanZeroLp ℝ μ) :
    ((D.negInvGenerator hdec φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      ∫ t in Set.Ioi (0 : ℝ), D.semigroup t.toNNReal (φ : Lp ℝ 2 μ) := by
  have hint := D.meanZeroSemigroup.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    (D.hasGrowthBound_meanZeroSemigroup hdec) 0 (neg_lt_zero.mpr hdec.lam_pos) φ
  change (meanZeroLp ℝ μ).subtypeL (D.negInvGenerator hdec φ) = _
  rw [D.negInvGenerator_def, StronglyContinuousSemigroup.resolvent_apply,
    ← ContinuousLinearMap.integral_comp_comm (meanZeroLp ℝ μ).subtypeL hint.integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

/-- Bochner integral representation $-\mathcal{L}^{-1}\varphi = \int_0^{+\infty} e^{t\mathcal{L}}
\varphi\,\mathrm{d}t$ on $[0, +\infty)$ in $L^2(\mu)$. -/
theorem StationaryItoDiffusion.negInvGenerator_apply_eq_integral
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) (φ : meanZeroLp ℝ μ) :
    ((D.negInvGenerator hdec φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      ∫ t in Set.Ici (0 : ℝ), D.semigroup t.toNNReal (φ : Lp ℝ 2 μ) := by
  rw [D.negInvGenerator_apply_eq_integral_Ioi hdec φ]
  exact setIntegral_congr_set Ioi_ae_eq_Ici

/-- Sharp operator norm bound $\lVert -\mathcal{L}^{-1} \rVert_{\mathcal{B}(L^2_0(\mu))} \le
L / \lambda$ under exponential decay on $L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.norm_negInvGenerator_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    ‖D.negInvGenerator hdec‖ ≤ L / lam := by
  rw [D.negInvGenerator_def]
  exact opNorm_resolvent_zero_le D.coe_meanZeroSemigroup_apply hdec
    (D.hasGrowthBound_meanZeroSemigroup hdec)

/-- $L^2(\mu)$ norm bound $\lVert G \rVert_{L^2(\mu)} \le (L / \lambda) \lVert g \rVert_{L^2(\mu)}$
for the forward Poisson solution $G = -\mathcal{L}^{-1} g$. -/
theorem StationaryItoDiffusion.norm_poissonSol_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    ‖(D.poissonSol hdec hg : Lp ℝ 2 μ)‖ ≤ (L / lam) * ‖hg.memLp.toLp g‖ := by
  rw [D.coe_poissonSol, Submodule.norm_coe]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (D.norm_negInvGenerator_le hdec) (norm_nonneg _)).trans_eq
      (by rw [← Submodule.norm_coe, hg.coe_toMeanZeroLp]))

/-- The canonical forward Poisson solution $G = -\mathcal{L}^{-1} g$ lies in $L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.poissonSol_mem_meanZeroLp
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    (D.poissonSol hdec hg : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ := by
  rw [D.coe_poissonSol]
  exact (D.negInvGenerator hdec hg.toMeanZeroLp).2

/-- Forward Poisson equation $-\mathcal{L} G = g$ in $L^2(\mu)$ for $G = -\mathcal{L}^{-1} g$. -/
theorem StationaryItoDiffusion.neg_genApply_poissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    -D.genApply (D.poissonSol hdec hg) = hg.memLp.toLp g := by
  let S₀ := D.meanZeroSemigroup.toStronglyContinuousSemigroup
  have hb := D.hasGrowthBound_meanZeroSemigroup hdec
  have h0 : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  have hright := S₀.resolventRightInv hb 0 h0 hg.toMeanZeroLp
  rw [zero_smul, zero_sub] at hright
  have hcoe : -((S₀.generator ⟨S₀.resolvent hb 0 h0 hg.toMeanZeroLp,
      S₀.generator_domain.symm ▸ S₀.resolvent_mem_domain hb 0 h0 hg.toMeanZeroLp⟩ :
        meanZeroLp ℝ μ) : Lp ℝ 2 μ) = (hg.toMeanZeroLp : Lp ℝ 2 μ) := by
    simpa only [Submodule.coe_neg] using congrArg Subtype.val hright
  rw [D.coe_meanZeroSemigroup_generator_apply] at hcoe
  have hdom : (⟨((S₀.resolvent hb 0 h0 hg.toMeanZeroLp : meanZeroLp ℝ μ) : Lp ℝ 2 μ),
      (D.mem_meanZeroSemigroup_domain_iff _).mp
        (S₀.resolvent_mem_domain hb 0 h0 hg.toMeanZeroLp)⟩ : ↥D.generatorDomain) =
      D.poissonSol hdec hg := by
    apply Subtype.ext
    rw [D.coe_poissonSol, D.negInvGenerator_def]
  rwa [hdom, hg.coe_toMeanZeroLp] at hcoe

/-- Uniqueness in $L^2_0(\mu)$ for the forward Poisson equation: any
$G' \in \mathcal{D}(\mathcal{L}) \cap L^2_0(\mu)$ solving $-\mathcal{L} G' = g$ equals
$G = -\mathcal{L}^{-1} g$. -/
theorem StationaryItoDiffusion.eq_poissonSol_of_neg_genApply_eq
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ)
    {G' : ↥D.generatorDomain} (hG'_zero : (G' : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ)
    (hG'_eq : -D.genApply G' = hg.memLp.toLp g) :
    G' = D.poissonSol hdec hg := by
  let S₀ := D.meanZeroSemigroup.toStronglyContinuousSemigroup
  have hb := D.hasGrowthBound_meanZeroSemigroup hdec
  have h0 : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  let g₀ : meanZeroLp ℝ μ := ⟨(G' : Lp ℝ 2 μ), hG'_zero⟩
  have hg₀_dom : g₀ ∈ S₀.domain := (D.mem_meanZeroSemigroup_domain_iff g₀).mpr G'.2
  have hleft := S₀.resolventLeftInv hb 0 h0 ⟨g₀, hg₀_dom⟩
  have harg : (0 : ℝ) • g₀ - S₀.generator ⟨g₀, S₀.generator_domain.symm ▸ hg₀_dom⟩ =
      hg.toMeanZeroLp := by
    apply Subtype.ext
    rw [zero_smul, zero_sub, Submodule.coe_neg, D.coe_meanZeroSemigroup_generator_apply]
    have hsub : (⟨(g₀ : Lp ℝ 2 μ),
        (D.mem_meanZeroSemigroup_domain_iff g₀).mp hg₀_dom⟩ : ↥D.generatorDomain) = G' :=
      Subtype.ext rfl
    rw [hsub, hG'_eq, hg.coe_toMeanZeroLp]
  rw [harg] at hleft
  apply Subtype.ext
  rw [D.coe_poissonSol, D.negInvGenerator_def, hleft]

/-- Sharp operator norm bound $\lVert -(\mathcal{L}^*)^{-1} \rVert_{\mathcal{B}(L^2_0(\mu))} \le
L / \lambda$ under exponential decay on $L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.norm_adjNegInvGenerator_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) :
    ‖D.adjNegInvGenerator hdec‖ ≤ L / lam := by
  rw [D.adjNegInvGenerator_def]
  exact opNorm_resolvent_zero_le D.coe_meanZeroAdjointSemigroup_apply
    (hdec.hilbertAdjoint D) (D.hasGrowthBound_meanZeroAdjointSemigroup hdec)

/-- $L^2(\mu)$ norm bound $\lVert F^* \rVert_{L^2(\mu)} \le
(L / \lambda) \lVert f \rVert_{L^2(\mu)}$ for the adjoint Poisson solution
$F^* = -(\mathcal{L}^*)^{-1} f$. -/
theorem StationaryItoDiffusion.norm_adjPoissonSol_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) :
    ‖(D.adjPoissonSol hdec hf : Lp ℝ 2 μ)‖ ≤ (L / lam) * ‖hf.memLp.toLp f‖ := by
  rw [D.coe_adjPoissonSol, Submodule.norm_coe]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (D.norm_adjNegInvGenerator_le hdec) (norm_nonneg _)).trans_eq
      (by rw [← Submodule.norm_coe, hf.coe_toMeanZeroLp]))

/-- The canonical adjoint Poisson solution $F^* = -(\mathcal{L}^*)^{-1} f$ lies in $L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.adjPoissonSol_mem_meanZeroLp
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) :
    (D.adjPoissonSol hdec hf : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ := by
  rw [D.coe_adjPoissonSol]
  exact (D.adjNegInvGenerator hdec hf.toMeanZeroLp).2

/-- Adjoint Poisson equation $-\mathcal{L}^* F^* = f$ in $L^2(\mu)$ for
$F^* = -(\mathcal{L}^*)^{-1} f$. -/
theorem StationaryItoDiffusion.neg_adjGenApply_adjPoissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) :
    -D.adjGenApply (D.adjPoissonSol hdec hf) = hf.memLp.toLp f := by
  let S₀ := D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup
  have hb := D.hasGrowthBound_meanZeroAdjointSemigroup hdec
  have h0 : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  have hright := S₀.resolventRightInv hb 0 h0 hf.toMeanZeroLp
  rw [zero_smul, zero_sub] at hright
  have hcoe : -((S₀.generator ⟨S₀.resolvent hb 0 h0 hf.toMeanZeroLp,
      S₀.generator_domain.symm ▸ S₀.resolvent_mem_domain hb 0 h0 hf.toMeanZeroLp⟩ :
        meanZeroLp ℝ μ) : Lp ℝ 2 μ) = (hf.toMeanZeroLp : Lp ℝ 2 μ) := by
    simpa only [Submodule.coe_neg] using congrArg Subtype.val hright
  rw [D.coe_meanZeroAdjointSemigroup_generator_apply] at hcoe
  have hdom : (⟨((S₀.resolvent hb 0 h0 hf.toMeanZeroLp : meanZeroLp ℝ μ) : Lp ℝ 2 μ),
      (D.mem_meanZeroAdjointSemigroup_domain_iff _).mp
        (S₀.resolvent_mem_domain hb 0 h0 hf.toMeanZeroLp)⟩ : ↥D.adjointDomain) =
      D.adjPoissonSol hdec hf := by
    apply Subtype.ext
    rw [D.coe_adjPoissonSol, D.adjNegInvGenerator_def]
  rwa [hdom, hf.coe_toMeanZeroLp] at hcoe

/-- Uniqueness in $L^2_0(\mu)$ for the adjoint Poisson equation: any
$F' \in \mathcal{D}(\mathcal{L}^*) \cap L^2_0(\mu)$ solving $-\mathcal{L}^* F' = f$ equals
$F^* = -(\mathcal{L}^*)^{-1} f$. -/
theorem StationaryItoDiffusion.eq_adjPoissonSol_of_neg_adjGenApply_eq
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    {F' : ↥D.adjointDomain} (hF'_zero : (F' : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ)
    (hF'_eq : -D.adjGenApply F' = hf.memLp.toLp f) :
    F' = D.adjPoissonSol hdec hf := by
  let S₀ := D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup
  have hb := D.hasGrowthBound_meanZeroAdjointSemigroup hdec
  have h0 : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  let f₀ : meanZeroLp ℝ μ := ⟨(F' : Lp ℝ 2 μ), hF'_zero⟩
  have hf₀_dom : f₀ ∈ S₀.domain := (D.mem_meanZeroAdjointSemigroup_domain_iff f₀).mpr F'.2
  have hleft := S₀.resolventLeftInv hb 0 h0 ⟨f₀, hf₀_dom⟩
  have harg : (0 : ℝ) • f₀ - S₀.generator ⟨f₀, S₀.generator_domain.symm ▸ hf₀_dom⟩ =
      hf.toMeanZeroLp := by
    apply Subtype.ext
    rw [zero_smul, zero_sub, Submodule.coe_neg, D.coe_meanZeroAdjointSemigroup_generator_apply]
    have hsub : (⟨(f₀ : Lp ℝ 2 μ),
        (D.mem_meanZeroAdjointSemigroup_domain_iff f₀).mp hf₀_dom⟩ : ↥D.adjointDomain) = F' :=
      Subtype.ext rfl
    rw [hsub, hF'_eq, hf.coe_toMeanZeroLp]
  rw [harg] at hleft
  apply Subtype.ext
  rw [D.coe_adjPoissonSol, D.adjNegInvGenerator_def, hleft]

/-- Adjoint representation $\rho(f, g) = \langle F^*, g \rangle_{L^2(\mu)}$ of the transport
coefficient in terms of $F^* = -(\mathcal{L}^*)^{-1} f$. -/
theorem StationaryItoDiffusion.transportCoeff_eq_inner_adjPoissonSol
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    D.transportCoeff hdec hf hg =
      ⟪(D.adjPoissonSol hdec hf : Lp ℝ 2 μ), hg.memLp.toLp g⟫_ℝ := by
  rw [D.transportCoeff_def, hf.coe_toMeanZeroLp, ← D.coe_poissonSol,
    ← D.neg_adjGenApply_adjPoissonSol hdec hf, inner_neg_left, real_inner_comm,
    ← D.inner_genApply_eq_inner_adjGenApply, real_inner_comm, ← inner_neg_right,
    D.neg_genApply_poissonSol hdec hg]

/-- Integrability on $[0, +\infty)$ of the stationary two-time correlation function
$t \mapsto \mathbf{E}[f(X_0) g(X_t)]$ for $f, g \in L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.integrableOn_corr_Ici
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    IntegrableOn (fun t : ℝ ↦ ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P)
      (Set.Ici 0) volume := by
  rw [← integrableOn_congr_set_ae Ioi_ae_eq_Ici]
  have hsemi := integrableOn_semigroup_Ioi D hdec hg.toMeanZeroLp
  refine ((innerSL ℝ (hf.memLp.toLp f)).integrable_comp hsemi.integrable).congr
    (.of_forall fun t ↦ ?_)
  simp only [innerSL_apply_apply, hg.coe_toMeanZeroLp,
    corr_eq_inner_semigroup D hf.memLp hg.memLp t]

/-- Green–Kubo correlation integral identity over $(0, +\infty)$:
$\rho(f, g) = \int_0^{+\infty} \mathbf{E}[f(X_0) g(X_t)]\,\mathrm{d}t$. -/
theorem StationaryItoDiffusion.transportCoeff_eq_greenKubo_integral_Ioi
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    D.transportCoeff hdec hf hg =
      ∫ t in Set.Ioi (0 : ℝ), (∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P) := by
  have hsemi := integrableOn_semigroup_Ioi D hdec hg.toMeanZeroLp
  rw [D.transportCoeff_def, hf.coe_toMeanZeroLp,
    D.negInvGenerator_apply_eq_integral_Ioi hdec hg.toMeanZeroLp]
  change (innerSL ℝ (hf.memLp.toLp f))
      (∫ t in Set.Ioi (0 : ℝ), D.semigroup t.toNNReal (hg.toMeanZeroLp : Lp ℝ 2 μ)) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hsemi.integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [innerSL_apply_apply, hg.coe_toMeanZeroLp,
    corr_eq_inner_semigroup D hf.memLp hg.memLp t]

/-- Green–Kubo correlation integral identity over $[0, +\infty)$:
$\rho(f, g) = \int_0^{+\infty} \mathbf{E}[f(X_0) g(X_t)]\,\mathrm{d}t$. -/
theorem StationaryItoDiffusion.transportCoeff_eq_greenKubo_integral
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    D.transportCoeff hdec hf hg =
      ∫ t in Set.Ici (0 : ℝ), (∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P) := by
  rw [D.transportCoeff_eq_greenKubo_integral_Ioi hdec hf hg]
  exact setIntegral_congr_set Ioi_ae_eq_Ici

/-- Diagonal Dirichlet identity $\langle g, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)} =
\frac{1}{2}\overline{\chi}_G$ for $G = -\mathcal{L}^{-1} g$. -/
theorem StationaryItoDiffusion.inner_poissonSol_eq_half_chiBar
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    D.transportCoeff hdec hg hg = (1 / 2 : ℝ) * D.chiBar (D.poissonSol hdec hg) := by
  rw [D.chiBar_eq_two_mul_inner (D.poissonSol hdec hg), D.neg_genApply_poissonSol hdec hg,
    real_inner_comm, D.coe_poissonSol, ← hg.coe_toMeanZeroLp, ← D.transportCoeff_def]
  ring

/-- Nonnegativity $\langle g, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)} \ge 0$ of the self-transport
coefficient. -/
theorem StationaryItoDiffusion.transportCoeff_self_nonneg
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    0 ≤ D.transportCoeff hdec hg hg := by
  rw [D.inner_poissonSol_eq_half_chiBar hdec hg]
  exact mul_nonneg (by positivity) (D.chiBar_nonneg _)

/-- Upper bound $\langle g, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)} \le
(L / \lambda) \lVert g \rVert_{L^2(\mu)}^2$. -/
theorem StationaryItoDiffusion.transportCoeff_self_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) :
    D.transportCoeff hdec hg hg ≤ (L / lam) * ‖hg.memLp.toLp g‖ ^ 2 := by
  rw [D.transportCoeff_def, hg.coe_toMeanZeroLp, ← D.coe_poissonSol]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (D.norm_poissonSol_le hdec hg) (norm_nonneg _)).trans_eq (by ring))

/-- Polarization identity for the Dirichlet energy:
$\mathcal{E}(\Phi, \Psi) = \frac{1}{2}\bigl(\langle \Phi, -\mathcal{L}\Psi \rangle_{L^2(\mu)} +
\langle \Psi, -\mathcal{L}\Phi \rangle_{L^2(\mu)}\bigr)$
for $\Phi, \Psi \in \mathcal{D}(\mathcal{L})$. -/
theorem StationaryItoDiffusion.dirichletEnergy_eq_half_inner_add
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) :
    D.dirichletEnergy Φ Ψ =
      (1 / 2 : ℝ) *
        (⟪(Φ : Lp ℝ 2 μ), -D.genApply Ψ⟫_ℝ + ⟪(Ψ : Lp ℝ 2 μ), -D.genApply Φ⟫_ℝ) := by
  have hadd (k : κ) : (D.diffGrad (Φ + Ψ) k : 𝒳 → ℝ) =ᵐ[μ]
      fun x ↦ D.diffGrad Φ k x + D.diffGrad Ψ k x := by
    rw [map_add, Pi.add_apply]
    exact Lp.coeFn_add _ _
  have hae : D.carreDuChamp Φ Ψ =ᵐ[μ]
      fun x ↦ (1 / 4 : ℝ) * ((D.chi (Φ + Ψ) x - D.chi Φ x) - D.chi Ψ x) := by
    filter_upwards [ae_all_iff.mpr hadd] with x hx
    simp only [StationaryItoDiffusion.carreDuChamp_apply, StationaryItoDiffusion.chi_apply]
    have hsum : ∑ k : κ, (D.diffGrad (Φ + Ψ) k x) ^ 2 =
        (∑ k : κ, (D.diffGrad Φ k x) ^ 2) + (∑ k : κ, (D.diffGrad Ψ k x) ^ 2) +
          2 * ∑ k : κ, D.diffGrad Φ k x * D.diffGrad Ψ k x := by
      calc ∑ k : κ, (D.diffGrad (Φ + Ψ) k x) ^ 2
          = ∑ k : κ, ((D.diffGrad Φ k x) ^ 2 + (D.diffGrad Ψ k x) ^ 2 +
              2 * (D.diffGrad Φ k x * D.diffGrad Ψ k x)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hx k]; ring
        _ = (∑ k : κ, (D.diffGrad Φ k x) ^ 2) + (∑ k : κ, (D.diffGrad Ψ k x) ^ 2) +
              2 * ∑ k : κ, D.diffGrad Φ k x * D.diffGrad Ψ k x := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  rw [D.dirichletEnergy_def, integral_congr_ae hae, integral_const_mul,
    integral_sub (f := fun x ↦ D.chi (Φ + Ψ) x - D.chi Φ x)
      ((D.integrable_chi (Φ + Ψ)).sub (D.integrable_chi Φ)) (D.integrable_chi Ψ),
    integral_sub (f := D.chi (Φ + Ψ)) (D.integrable_chi (Φ + Ψ)) (D.integrable_chi Φ),
    ← D.chiBar_def, ← D.chiBar_def, ← D.chiBar_def,
    D.chiBar_eq_two_mul_inner (Φ + Ψ), D.chiBar_eq_two_mul_inner Φ, D.chiBar_eq_two_mul_inner Ψ,
    Submodule.coe_add, D.genApply_add, neg_add, inner_add_left, inner_add_right, inner_add_right]
  ring

/-- The doubled carré du champ $\chi_{\mathbf{1}}$ of the constant function
$\mathbf{1} \in \mathcal{D}(\mathcal{L})$ vanishes $\mu$-almost everywhere. -/
theorem StationaryItoDiffusion.chi_constLpTwo_one
    (D : StationaryItoDiffusion μ ℱ W P) :
    D.chi ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩ =ᵐ[μ] 0 := by
  let oneDom : ↥D.generatorDomain := ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩
  have hbar : ∫ x, D.chi oneDom x ∂μ = 0 := by
    rw [← D.chiBar_def, D.chiBar_eq_two_mul_inner oneDom, D.genApply_constLpTwo_one, neg_zero,
      inner_zero_right, mul_zero]
  exact (integral_eq_zero_iff_of_nonneg (fun x ↦ D.chi_nonneg oneDom x)
    (D.integrable_chi oneDom)).mp hbar

/-- The first-order diffusion gradient vanishes in $L^2(\mu)$ on the constant function
$\mathbf{1} \in \mathcal{D}(\mathcal{L})$. -/
theorem StationaryItoDiffusion.diffGrad_constLpTwo_one
    (D : StationaryItoDiffusion μ ℱ W P) (k : κ) :
    D.diffGrad ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩ k = 0 := by
  let oneDom : ↥D.generatorDomain := ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩
  apply Lp.ext_iff.mpr
  refine Filter.EventuallyEq.trans (D.chi_constLpTwo_one.mono fun x hx ↦ ?_)
    (Lp.coeFn_zero ℝ 2 μ).symm
  have hle : (D.diffGrad oneDom k x) ^ 2 ≤ D.chi oneDom x := by
    rw [D.chi_apply]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (D.diffGrad oneDom j x)) (Finset.mem_univ k)
  have hsq : (D.diffGrad oneDom k x) ^ 2 = 0 :=
    le_antisymm (hle.trans_eq hx) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq

end PoissonAndGreenKubo

/-! ### 2. Time-truncation bias of the standard Green–Kubo estimator -/

section GreenKuboBias

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrable_and_fubini_single_gk (D : StationaryItoDiffusion μ ℱ W P)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ ∫ t in (0 : ℝ)..T, g (D.traj t.toNNReal ω) * f (D.traj 0 ω)) P ∧
      (∫ ω, (∫ t in (0 : ℝ)..T, g (D.traj t.toNNReal ω) * f (D.traj 0 ω)) ∂P) =
        ∫ t in (0 : ℝ)..T, (∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P) := by
  have := D.isProbabilityMeasure
  let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ)
  have hf'_meas : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hg'_meas : Measurable g' := (Lp.stronglyMeasurable _).measurable
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have : Fact (volume (Set.Ioc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
  let F : ℝ × Ω → ℝ := fun p ↦ g' (D.traj p.1.toNNReal p.2) * f' (D.traj 0 p.2)
  have hF_meas : Measurable F :=
    (hg'_meas.comp (D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).mul
      (hf'_meas.comp ((D.adapted_traj 0).mono (ℱ.le 0) le_rfl |>.comp measurable_snd))
  have hF_int : Integrable F (μT.prod P) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    let C : ℝ := ∫ x, (g' x) ^ 2 ∂μ + ∫ x, (f' x) ^ 2 ∂μ
    have hslice (t : ℝ) : ∫⁻ ω, ‖F (t, ω)‖ₑ ∂P ≤ ENNReal.ofReal C := by
      have hgP : MemLp (fun ω ↦ g' (D.traj t.toNNReal ω)) 2 P :=
        (D.hasLaw_traj t.toNNReal).memLp_comp (Lp.memLp _)
      have hfP : MemLp (fun ω ↦ f' (D.traj 0 ω)) 2 P :=
        (D.hasLaw_traj 0).memLp_comp (Lp.memLp _)
      have hdom : Integrable (fun ω ↦ (g' (D.traj t.toNNReal ω)) ^ 2 +
          (f' (D.traj 0 ω)) ^ 2) P := hgP.integrable_sq.add hfP.integrable_sq
      calc ∫⁻ ω, ‖F (t, ω)‖ₑ ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal ((g' (D.traj t.toNNReal ω)) ^ 2 + (f' (D.traj 0 ω)) ^ 2) ∂P :=
            lintegral_mono fun ω ↦ by
              rw [← ofReal_norm, Real.norm_eq_abs]
              exact ENNReal.ofReal_le_ofReal (by
                dsimp only [F]
                rcases abs_cases (g' (D.traj t.toNNReal ω) * f' (D.traj 0 ω)) with
                  ⟨_, h⟩ | ⟨_, h⟩ <;>
                  nlinarith [sq_nonneg (g' (D.traj t.toNNReal ω) - f' (D.traj 0 ω)),
                    sq_nonneg (g' (D.traj t.toNNReal ω) + f' (D.traj 0 ω))])
        _ = ENNReal.ofReal C := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom
              (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)),
              integral_add (f := fun ω ↦ (g' (D.traj t.toNNReal ω)) ^ 2)
                hgP.integrable_sq hfP.integrable_sq,
              integral_traj_comp_eq D t.toNNReal (hg'_meas.pow_const 2).aestronglyMeasurable,
              integral_traj_comp_eq D 0 (hf'_meas.pow_const 2).aestronglyMeasurable]
    exact (lintegral_mono hslice).trans_lt
      ((lintegral_const _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hΨ'_int : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..T, F (t, ω)) P := by
    simpa only [μT, intervalIntegral.integral_of_le hT] using hF_int.integral_prod_right
  have hae : (fun ω ↦ ∫ t in (0 : ℝ)..T, F (t, ω)) =ᵐ[P]
      fun ω ↦ ∫ t in (0 : ℝ)..T, g (D.traj t.toNNReal ω) * f (D.traj 0 ω) := by
    filter_upwards [D.ae_eq_traj_of_ae_eq 0 hf.coeFn_toLp,
      D.ae_ae_traj_eq_of_ae_eq hg.coeFn_toLp] with ω hωf hωg
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hωg] with t ht _
    dsimp only [F, f', g']
    rw [ht, hωf]
  refine ⟨hΨ'_int.congr hae, ?_⟩
  rw [← integral_congr_ae hae, show (∫ ω, (∫ t in (0 : ℝ)..T, F (t, ω)) ∂P) =
      ∫ t in (0 : ℝ)..T, (∫ ω, F (t, ω) ∂P) by
    simp only [intervalIntegral.integral_of_le hT]
    exact (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)]
  refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae ?_
  filter_upwards [D.ae_eq_traj_of_ae_eq 0 hf.coeFn_toLp,
    D.ae_eq_traj_of_ae_eq t.toNNReal hg.coeFn_toLp] with ω hωf hωg
  dsimp only [F, f', g']
  rw [hωf, hωg, mul_comm]

/-- Integrability of the $K$-replica Green–Kubo estimator $\widehat{\rho}^{\mathrm{GK}}_{K, T}$ for
$f, g \in L^2_0(\mu)$ and $T \ge 0$. -/
theorem integrable_gkEstimator {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ}
    {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (gkEstimator X f g T) P_rep := by
  let f' : 𝒳 → ℝ := (hf.memLp.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.memLp.toLp g : 𝒳 → ℝ)
  have hΨ₁ : Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T, g' (D.traj t.toNNReal ω) * f' (D.traj 0 ω)) P :=
    (integrable_and_fubini_single_gk D (Lp.memLp _) (Lp.memLp _) hT).1
  have hrep' := hrep
  rw [isIIDReplicas_def] at hrep'
  obtain ⟨_, π, _, hlaw, hX⟩ := hrep'
  have hint' : Integrable (gkEstimator X f' g' T) P_rep := by
    rw [gkEstimator_def]
    refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul (K : ℝ)⁻¹
    have hcomp : (fun ω ↦ ∫ t in (0 : ℝ)..T, g' (X k t.toNNReal ω) * f' (X k 0 ω)) =
        (fun ω ↦ ∫ t in (0 : ℝ)..T, g' (D.traj t.toNNReal ω) * f' (D.traj 0 ω)) ∘ π k := by
      ext ω; simp only [Function.comp_apply, hX]
    rw [hcomp]
    exact (hlaw k).integrable_comp hΨ₁
  exact hint'.congr (gkEstimator_ae_eq_of_ae_eq hrep hf.memLp.coeFn_toLp hg.memLp.coeFn_toLp T)

/-- Expectation identity $\mathbf{E}[\widehat{\rho}^{\mathrm{GK}}_{K, T}] =
\int_0^T \mathbf{E}[f(X_0) g(X_t)]\,\mathrm{d}t$ for $K \ge 1$ i.i.d. replicas and $T \ge 0$. -/
theorem integral_gkEstimator_eq {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} [NeZero K]
    {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, gkEstimator X f g T ω ∂P_rep =
      ∫ t in (0 : ℝ)..T, ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P := by
  let f' : 𝒳 → ℝ := (hf.memLp.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.memLp.toLp g : 𝒳 → ℝ)
  obtain ⟨hΨ₁, hfub⟩ := integrable_and_fubini_single_gk D (Lp.memLp (hf.memLp.toLp f))
    (Lp.memLp (hg.memLp.toLp g)) hT
  rw [← integral_congr_ae
    (gkEstimator_ae_eq_of_ae_eq hrep hf.memLp.coeFn_toLp hg.memLp.coeFn_toLp T), gkEstimator_def]
  have havg := hrep.integral_avg_eq (Ψ := fun Y ω ↦ ∫ t in (0 : ℝ)..T, g' (Y t.toNNReal ω) *
      f' (Y 0 ω)) hΨ₁ (fun π hX k ω ↦ by dsimp only [f', g']; simp only [hX])
  rw [havg, hfub]
  refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae ?_
  filter_upwards [D.ae_eq_traj_of_ae_eq 0 hf.memLp.coeFn_toLp,
    D.ae_eq_traj_of_ae_eq t.toNNReal hg.memLp.coeFn_toLp] with ω hωf hωg
  rw [hωf, hωg]

/-- Exponential time-truncation bias bound for the standard Green–Kubo estimator:
$|\mathbf{E}[\widehat{\rho}^{\mathrm{GK}}_{K, T}] - \rho(f, g)| \le
\frac{L}{\lambda}\lVert g \rVert_{L^2(\mu)} \lVert f \rVert_{L^2(\mu)} e^{-\lambda T}$. -/
theorem abs_expect_gkEstimator_sub_transportCoeff_le
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 ≤ T) :
    |(∫ ω, gkEstimator X f g T ω ∂P_rep) - D.transportCoeff hdec hf hg| ≤
      (L / lam) * ‖hg.memLp.toLp g‖ * ‖hf.memLp.toLp f‖ * Real.exp (-lam * T) := by
  let c : ℝ → ℝ := fun t ↦ ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P
  have hc_Ioi : IntegrableOn c (Set.Ioi 0) volume :=
    (D.integrableOn_corr_Ici hdec hf hg).mono_set Set.Ioi_subset_Ici_self
  have hsplit := intervalIntegral.integral_interval_add_Ioi hc_Ioi
    (hc_Ioi.mono_set (Set.Ioi_subset_Ioi hT))
  rw [integral_gkEstimator_eq hrep hf hg hT, D.transportCoeff_eq_greenKubo_integral_Ioi hdec hf hg]
  change |(∫ t in (0 : ℝ)..T, c t) - ∫ t in Set.Ioi (0 : ℝ), c t| ≤ _
  rw [show (∫ t in (0 : ℝ)..T, c t) - ∫ t in Set.Ioi (0 : ℝ), c t = -(∫ t in Set.Ioi T, c t) by
      linarith, abs_neg, ← Real.norm_eq_abs]
  have hneg : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  let M : ℝ := L * ‖hg.memLp.toLp g‖ * ‖hf.memLp.toLp f‖
  have hexp_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-lam * t)) (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi hneg T).const_mul M
  calc ‖∫ t in Set.Ioi T, c t‖
      ≤ ∫ t in Set.Ioi T, M * Real.exp (-lam * t) := by
          refine norm_integral_le_of_norm_le hexp_int.integrable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
          have ht0 : 0 < t := hT.trans_lt ht
          rw [Real.norm_eq_abs]
          dsimp only [c]
          rw [corr_eq_inner_semigroup D hf.memLp hg.memLp t]
          have hle := hdec.norm_semigroup_le t.toNNReal hg.toMeanZeroLp
          rw [Real.coe_toNNReal t ht0.le, hg.coe_toMeanZeroLp] at hle
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by dsimp only [M]; ring))
    _ = (L / lam) * ‖hg.memLp.toLp g‖ * ‖hf.memLp.toLp f‖ * Real.exp (-lam * T) := by
          rw [integral_const_mul, integral_exp_mul_Ioi hneg T]
          dsimp only [M]
          have hlam_ne : lam ≠ 0 := hdec.lam_pos.ne'
          field_simp [hlam_ne]

end GreenKuboBias

/-! ### 3. Asymptotic variance of the standard Green–Kubo estimator -/

section GreenKuboVariance

private lemma intervalIntegral_toNNReal_eq_nnvolume (φ : ℝ≥0 → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T, φ r.toNNReal = ∫ s in Set.Ioc 0 T.toNNReal, φ s ∂nnvolume := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  rw [intervalIntegral.integral_of_le hT]
  have h1 : ∫ r in Set.Ioc (0 : ℝ) T, φ r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) T, φ r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) T) ↦ hr.1.le]
  rw [h1, ← integral_indicator measurableSet_Ioc, he.integral_map,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have hmem : (s : ℝ) ∈ Set.Ioc (0 : ℝ) T ↔ s ∈ Set.Ioc 0 T.toNNReal := by
    simp only [Set.mem_Ioc, NNReal.coe_pos, Real.le_toNNReal_iff_coe_le hT]
  by_cases hs : s ∈ Set.Ioc 0 T.toNNReal
  · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs, Real.toNNReal_coe]
  · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]

private lemma sq_covariance_le_variance_mul_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (covariance X Y P) ^ 2 ≤ variance X P * variance Y P := by
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * variance X P + 2 * t * covariance X Y P + variance Y P := by
    have hnn : 0 ≤ variance (t • X + Y) P := variance_nonneg _ P
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at hnn
    linarith
  by_cases ha : variance X P = 0
  · rw [ha, zero_mul]
    have hb : covariance X Y P = 0 := by
      by_contra hne
      have hq := hquad (-(variance Y P + 1) / (2 * covariance X Y P))
      rw [ha, mul_zero, zero_add,
        show 2 * (-(variance Y P + 1) / (2 * covariance X Y P)) * covariance X Y P =
          -(variance Y P + 1) by field_simp [hne]] at hq
      linarith
    rw [hb]; norm_num
  · have hapos : 0 < variance X P := lt_of_le_of_ne (variance_nonneg X P) (Ne.symm ha)
    have hmul := mul_nonneg hapos.le (hquad (-covariance X Y P / variance X P))
    have hident : variance X P *
        ((-covariance X Y P / variance X P) ^ 2 * variance X P +
          2 * (-covariance X Y P / variance X P) * covariance X Y P + variance Y P) =
        variance X P * variance Y P - (covariance X Y P) ^ 2 := by field_simp [ha]; ring
    linarith

private lemma tendsto_variance_add_of_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : ℝ → Ω → ℝ} {V : ℝ}
    (hmem : ∀ᶠ T : ℝ in atTop, MemLp (A T) 2 P ∧ MemLp (B T) 2 P)
    (hA : Tendsto (fun T ↦ variance (A T) P) atTop (𝓝 0))
    (hB : Tendsto (fun T ↦ variance (B T) P) atTop (𝓝 V)) :
    Tendsto (fun T ↦ variance (A T + B T) P) atTop (𝓝 V) := by
  have hcov : Tendsto (fun T ↦ covariance (A T) (B T) P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hA.mul hB).sqrt) (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hmem] with T ⟨hmA, hmB⟩
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (sq_covariance_le_variance_mul_variance hmA hmB)).trans_eq
      (Real.sqrt_mul (variance_nonneg _ _) _)
  refine (show Tendsto (fun T ↦ variance (A T) P + 2 * covariance (A T) (B T) P +
      variance (B T) P) atTop (𝓝 V) by simpa using (hA.add (hcov.const_mul 2)).add hB).congr' ?_
  filter_upwards [hmem] with T ⟨hmA, hmB⟩
  exact (variance_add hmA hmB).symm

private lemma integrable_pow_four_of_memLp_four
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → ℝ} (hu : MemLp u 4 ν) :
    Integrable (fun x ↦ (u x) ^ 4) ν := by
  refine (hu.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
  calc |u x| ^ 4 = (|u x| ^ 2) ^ 2 := by ring
    _ = (u x) ^ 4 := by rw [sq_abs]; ring

private lemma memLp_two_mul_of_memLp_four {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : MemLp u 4 ν) (hv : MemLp v 4 ν) :
    MemLp (fun x ↦ u x * v x) 2 ν := by
  have hm : AEStronglyMeasurable (fun x ↦ u x * v x) ν :=
    hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine ((integrable_pow_four_of_memLp_four hu).add (integrable_pow_four_of_memLp_four hv)).mono'
    (hm.pow 2) (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((u x) ^ 2 - (v x) ^ 2)]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma memLp_quadVar_and_fourth_moment_ito
    (D : StationaryItoDiffusion μ ℱ W P) (G : ↥D.generatorDomain)
    (hchiG : MemLp (D.chi G) 2 μ)
    (hH_bi : ∀ k : κ, BrownianIntegrable ℱ P (fun s ω ↦ (D.diffGrad G k) (D.traj s ω)))
    (t₀ : ℝ≥0) :
    (multiItoQuadVar (fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)) t₀ =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc 0 t₀, D.chi G (D.traj s ω) ∂nnvolume) ∧
    MemLp (multiItoQuadVar (fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)) t₀) 2 P ∧
    MemLp (indepMultiIto D.isFilteredIndepPreBrownian
      (fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)) t₀) 4 P := by
  have := D.isProbabilityMeasure
  let H : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)
  have hQV_ae : multiItoQuadVar H t₀ =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc 0 t₀, D.chi G (D.traj s ω) ∂nnvolume := by
    have hsq_ae (k : κ) :
        ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc 0 t₀) nnvolume := by
      filter_upwards [((hH_bi k).memLp_timeMeasure t₀).integrable_sq.prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair,
        H] using hω
    filter_upwards [ae_all_iff.mpr hsq_ae] with ω hω
    simp only [multiItoQuadVar_apply, itoQuadVar_apply, StationaryItoDiffusion.chi_apply]
    exact (integral_finsetSum Finset.univ fun k _ ↦ hω k).symm
  have hchi_prod :
      MemLp (fun p : ℝ≥0 × Ω ↦ D.chi G (D.traj p.1 p.2)) 2 ((timeMeasure t₀).prod P) := by
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦ D.chi G (D.traj p.1 p.2)) :=
      (D.measurable_chi G).comp D.measurable_uncurry_traj
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (hm.pow_const 2).eNorm.aemeasurable]
    have hconst : ∀ s : ℝ≥0, ∫⁻ ω, ‖(D.chi G (D.traj s ω)) ^ 2‖ₑ ∂P =
        ∫⁻ x, ‖(D.chi G x) ^ 2‖ₑ ∂μ := fun s ↦ by
      have hmap := lintegral_map' ((D.measurable_chi G).pow_const 2).eNorm.aemeasurable
        (D.hasLaw_traj s).aemeasurable
      rw [(D.hasLaw_traj s).map_eq] at hmap
      exact hmap.symm
    simp_rw [hconst, lintegral_const]
    exact ENNReal.mul_lt_top hchiG.integrable_sq.hasFiniteIntegral (measure_lt_top _ _)
  have hQV_L2 : MemLp (multiItoQuadVar H t₀) 2 P := by
    have hm : AEStronglyMeasurable (multiItoQuadVar H t₀) P :=
      (((isStronglyPredictable_multiItoQuadVar fun k ↦
        (hH_bi k).isStronglyPredictable).stronglyAdapted t₀).mono (ℱ.le t₀)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    have hsq_prod := hchi_prod.integrable_sq
    have hdom : Integrable (fun ω ↦ (t₀ : ℝ) *
        ∫ s in Set.Ioc 0 t₀, (D.chi G (D.traj s ω)) ^ 2 ∂nnvolume) P := by
      refine Integrable.const_mul ?_ (t₀ : ℝ)
      simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
    refine hdom.mono' (hm.pow 2) ?_
    filter_upwards [hQV_ae, hsq_prod.prod_left_ae,
      (hchi_prod.integrable one_le_two).prod_left_ae] with ω hω_eq hω_sq hω_m
    rw [Real.norm_of_nonneg (sq_nonneg _), hω_eq]
    have hcs := sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hω_m.aestronglyMeasurable).mpr hω_sq)
    rwa [show (fun s ↦ |D.chi G (D.traj s ω)|) = fun s ↦ D.chi G (D.traj s ω) from
      funext fun s ↦ abs_of_nonneg (D.chi_nonneg G _)] at hcs
  have hM_L4 : MemLp (indepMultiIto D.isFilteredIndepPreBrownian H t₀) 4 P := by
    have hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H t₀ ω - multiItoQuadVar H 0 ω) ^ 2) P := by
      simp_rw [multiItoQuadVar_zero_time, sub_zero]
      exact hQV_L2.integrable_sq
    refine (D.isFilteredIndepPreBrownian.memLp_four_indepMultiIto_sub
      D.ae_continuous_W hH_bi (zero_le : (0 : ℝ≥0) ≤ t₀) hQ2).ae_eq ?_
    filter_upwards [D.isFilteredIndepPreBrownian.indepMultiIto_zero_time_ae_eq
      D.ae_continuous_W hH_bi] with ω h0
    rw [h0, Pi.zero_apply, sub_zero]
  exact ⟨hQV_ae, hQV_L2, hM_L4⟩

private lemma tendsto_variance_martingale_gk
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg)) 2 μ)
    (hH_bi : ∀ k : κ, BrownianIntegrable ℱ P
      (fun s ω ↦ (D.diffGrad (D.poissonSol hdec hg) k) (D.traj s ω))) :
    Tendsto (fun T : ℝ ↦ variance (fun ω ↦ (Real.sqrt T)⁻¹ *
      ((hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj 0 ω) *
        indepMultiIto D.isFilteredIndepPreBrownian
          (fun k s ω ↦ (D.diffGrad (D.poissonSol hdec hg) k) (D.traj s ω)) T.toNNReal ω)) P)
      atTop (𝓝 (2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg)) := by
  have := D.isProbabilityMeasure
  let G : ↥D.generatorDomain := D.poissonSol hdec hg
  let f' : 𝒳 → ℝ := (hf.to_two.memLp.toLp f : 𝒳 → ℝ)
  have hf'_meas : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hf'_L4 : MemLp f' 4 μ := hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm
  have hf0_L4 : MemLp (fun ω ↦ f' (D.traj 0 ω)) 4 P := (D.hasLaw_traj 0).memLp_comp hf'_L4
  have hf0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ f' (D.traj 0 ω)) :=
    (hf'_meas.comp (D.adapted_traj 0)).stronglyMeasurable
  let H : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)
  let M : ℝ≥0 → Ω → ℝ := indepMultiIto D.isFilteredIndepPreBrownian H
  let B : ℝ → Ω → ℝ := fun T ω ↦ (Real.sqrt T)⁻¹ * (f' (D.traj 0 ω) * M T.toNNReal ω)
  let fSq : 𝒳 → ℝ := fun x ↦ (f' x) ^ 2
  have hfSq_mem : MemLp fSq 2 μ := by
    rw [memLp_two_iff_integrable_sq (hf'_meas.pow_const 2).aestronglyMeasurable]
    simpa only [fSq, show ∀ x : 𝒳, ((f' x) ^ 2) ^ 2 = (f' x) ^ 4 from fun _ ↦ by ring] using
      integrable_pow_four_of_memLp_four hf'_L4
  have hnorm_f : ∫ x, fSq x ∂μ = ‖hf.to_two.memLp.toLp f‖ ^ 2 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [fSq, f', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  let hPi : MemLpZero (meanZeroProjFun μ (D.chi G)) 2 μ :=
    memLpZero_meanZeroProjFun one_le_two hchiG
  let r : ℝ → ℝ := fun t ↦
    ∫ ω, fSq (D.traj 0 ω) * meanZeroProjFun μ (D.chi G) (D.traj t.toNNReal ω) ∂P
  have hB_eq {T : ℝ} (hT : 0 < T) :
      variance (B T) P =
        2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg +
          T⁻¹ * ∫ t in (0 : ℝ)..T, r t := by
    let t₀ : ℝ≥0 := T.toNNReal
    obtain ⟨hQV_ae, hQV_L2, hM_L4⟩ := memLp_quadVar_and_fourth_moment_ito D G hchiG hH_bi t₀
    have hB_mem : MemLp (B T) 2 P :=
      (memLp_two_mul_of_memLp_four hf0_L4 hM_L4).const_mul (Real.sqrt T)⁻¹
    have hM_mart := D.isFilteredIndepPreBrownian.martingale_indepMultiIto D.ae_continuous_W hH_bi
    have hM0 : M 0 =ᵐ[P] 0 :=
      D.isFilteredIndepPreBrownian.indepMultiIto_zero_time_ae_eq D.ae_continuous_W hH_bi
    have hprod_int : Integrable ((fun ω ↦ f' (D.traj 0 ω)) * M t₀) P :=
      (memLp_two_mul_of_memLp_four hf0_L4 hM_L4).integrable one_le_two
    have hmean0 : ∫ ω, B T ω ∂P = 0 := by
      dsimp only [B]
      rw [integral_const_mul, ← integral_condExp (ℱ.le 0)]
      have hzero : P[(fun ω ↦ f' (D.traj 0 ω)) * M t₀ | ℱ 0] =ᵐ[P] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hf0_sm hprod_int
          (hM_mart.integrable t₀), hM_mart.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t₀),
          hM0] with ω h1 h2 h3
        change P[(fun ω ↦ f' (D.traj 0 ω)) * M t₀ | ℱ 0] ω = 0
        rw [h1]
        simp only [Pi.mul_apply, Pi.zero_apply] at h3 ⊢
        dsimp only [M, H, G] at h2 h3 ⊢
        rw [h2, h3, mul_zero]
      change (Real.sqrt T)⁻¹ * ∫ ω, P[(fun ω ↦ f' (D.traj 0 ω)) * M t₀ | ℱ 0] ω ∂P = 0
      rw [integral_congr_ae hzero]
      simp
    rw [variance_of_integral_eq_zero hB_mem.aestronglyMeasurable.aemeasurable hmean0]
    have hsq_pull : ∫ ω, (B T ω) ^ 2 ∂P =
        T⁻¹ * ∫ ω, fSq (D.traj 0 ω) * multiItoQuadVar H t₀ ω ∂P := by
      have hrew : ∀ ω, (B T ω) ^ 2 = T⁻¹ * (fSq (D.traj 0 ω) * (M t₀ ω) ^ 2) := fun ω ↦ by
        dsimp only [B, fSq, t₀]; rw [mul_pow, inv_pow, Real.sq_sqrt hT.le, mul_pow]
      simp_rw [hrew, integral_const_mul]
      congr 1
      have hfSq0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ fSq (D.traj 0 ω)) := hf0_sm.pow 2
      have hint_M : Integrable ((fun ω ↦ fSq (D.traj 0 ω)) * fun ω ↦ (M t₀ ω) ^ 2) P :=
        ((memLp_two_mul_of_memLp_four hf0_L4 hM_L4).integrable_sq).congr
          (.of_forall fun ω ↦ by simp only [Pi.mul_apply, fSq, M, H, G, mul_pow])
      have hint_Q : Integrable ((fun ω ↦ fSq (D.traj 0 ω)) * multiItoQuadVar H t₀) P :=
        ((D.hasLaw_traj 0).memLp_comp hfSq_mem).integrable_mul hQV_L2
      have hcond_M_Q : P[fun ω ↦ (M t₀ ω) ^ 2 | ℱ 0] =ᵐ[P] P[multiItoQuadVar H t₀ | ℱ 0] := by
        have hae_sub : (fun ω ↦ (M t₀ ω) ^ 2) =ᵐ[P] fun ω ↦ (M t₀ ω - M 0 ω) ^ 2 := by
          filter_upwards [hM0] with ω h0; rw [h0, Pi.zero_apply, sub_zero]
        have hcond_sub :=
          D.isFilteredIndepPreBrownian.condExp_sq_indepMultiIto_sub D.ae_continuous_W hH_bi
            (zero_le : (0 : ℝ≥0) ≤ t₀)
        have hae_qv : (fun ω ↦ multiItoQuadVar H t₀ ω - multiItoQuadVar H 0 ω) =ᵐ[P]
            multiItoQuadVar H t₀ :=
          .of_forall fun ω ↦ by dsimp only; rw [multiItoQuadVar_zero_time, sub_zero]
        exact (condExp_congr_ae hae_sub).trans (hcond_sub.trans (condExp_congr_ae hae_qv))
      have hM_sq_int : Integrable (fun ω ↦ (M t₀ ω) ^ 2) P :=
        (D.isFilteredIndepPreBrownian.memLp_indepMultiIto D.ae_continuous_W hH_bi t₀).integrable_sq
      calc ∫ ω, fSq (D.traj 0 ω) * (M t₀ ω) ^ 2 ∂P
          = ∫ ω, P[(fun ω' ↦ fSq (D.traj 0 ω')) * fun ω' ↦ (M t₀ ω') ^ 2 | ℱ 0] ω ∂P :=
            (integral_condExp (ℱ.le 0)).symm
        _ = ∫ ω, fSq (D.traj 0 ω) * P[fun ω' ↦ (M t₀ ω') ^ 2 | ℱ 0] ω ∂P :=
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hfSq0_sm hint_M hM_sq_int)
        _ = ∫ ω, fSq (D.traj 0 ω) * P[multiItoQuadVar H t₀ | ℱ 0] ω ∂P :=
            integral_congr_ae (hcond_M_Q.mono fun ω hω ↦ by dsimp only; rw [hω])
        _ = ∫ ω, P[(fun ω' ↦ fSq (D.traj 0 ω')) * multiItoQuadVar H t₀ | ℱ 0] ω ∂P :=
            (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hfSq0_sm hint_Q
              (hQV_L2.integrable one_le_two))).symm
        _ = ∫ ω, fSq (D.traj 0 ω) * multiItoQuadVar H t₀ ω ∂P :=
            integral_condExp (ℱ.le 0)
    have hqv_fub : ∫ ω, fSq (D.traj 0 ω) * multiItoQuadVar H t₀ ω ∂P =
        ∫ t in (0 : ℝ)..T, ∫ ω, fSq (D.traj 0 ω) * D.chi G (D.traj t.toNNReal ω) ∂P := by
      have hae_int : (fun ω ↦ fSq (D.traj 0 ω) * multiItoQuadVar H t₀ ω) =ᵐ[P]
          fun ω ↦ ∫ t in (0 : ℝ)..T, D.chi G (D.traj t.toNNReal ω) * fSq (D.traj 0 ω) := by
        filter_upwards [hQV_ae] with ω hω
        rw [hω, ← intervalIntegral_toNNReal_eq_nnvolume (fun s ↦ D.chi G (D.traj s ω)) hT.le,
          mul_comm, ← intervalIntegral.integral_mul_const]
      rw [integral_congr_ae hae_int, (integrable_and_fubini_single_gk D hfSq_mem hchiG hT.le).2]
    have hsplit_t (t : ℝ) : ∫ ω, fSq (D.traj 0 ω) * D.chi G (D.traj t.toNNReal ω) ∂P =
        ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.chiBar G + r t := by
      have hpt (ω : Ω) : fSq (D.traj 0 ω) * D.chi G (D.traj t.toNNReal ω) =
          fSq (D.traj 0 ω) * D.chiBar G +
            fSq (D.traj 0 ω) * meanZeroProjFun μ (D.chi G) (D.traj t.toNNReal ω) := by
        rw [meanZeroProjFun_apply, ← D.chiBar_def]; ring
      simp_rw [hpt]
      have hfSq0_int : Integrable (fun ω ↦ fSq (D.traj 0 ω)) P :=
        ((D.hasLaw_traj 0).memLp_comp hfSq_mem).integrable one_le_two
      have hr_int : Integrable
          (fun ω ↦ fSq (D.traj 0 ω) * meanZeroProjFun μ (D.chi G) (D.traj t.toNNReal ω)) P :=
        ((D.hasLaw_traj 0).memLp_comp hfSq_mem).integrable_mul
          ((D.hasLaw_traj t.toNNReal).memLp_comp hPi.memLp)
      rw [integral_add (f := fun ω ↦ fSq (D.traj 0 ω) * D.chiBar G)
          (hfSq0_int.mul_const _) hr_int,
        integral_mul_const,
        integral_traj_comp_eq D 0 (hf'_meas.pow_const 2).aestronglyMeasurable, hnorm_f]
    have hr_int_I : IntervalIntegrable r volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have hsemi := (integrableOn_semigroup_Ioi D hdec hPi.toMeanZeroLp).mono_set
        (s := Set.Ioc 0 T) Set.Ioc_subset_Ioi_self
      refine ((innerSL ℝ (hfSq_mem.toLp fSq)).integrable_comp hsemi.integrable).congr
        (.of_forall fun t ↦ ?_)
      simp only [innerSL_apply_apply, hPi.coe_toMeanZeroLp]
      exact (corr_eq_inner_semigroup D hfSq_mem hPi.memLp t).symm
    rw [hsq_pull, hqv_fub]
    simp_rw [hsplit_t]
    rw [intervalIntegral.integral_add intervalIntegrable_const hr_int_I,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add,
      inv_mul_cancel_left₀ hT.ne', D.inner_poissonSol_eq_half_chiBar hdec hg]
    ring
  have hr_tend : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, r t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C_r : ℝ := L * ‖hfSq_mem.toLp fSq‖ * ‖hPi.memLp.toLp (meanZeroProjFun μ (D.chi G))‖
    have hneg : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.mul_const (C_r / lam))
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le), intervalIntegral.integral_of_le hT.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    have hexp_Ioi : IntegrableOn (fun t : ℝ ↦ C_r * Real.exp (-lam * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi hneg 0).const_mul C_r
    calc ‖∫ t in Set.Ioc (0 : ℝ) T, r t‖
        ≤ ∫ t in Set.Ioc (0 : ℝ) T, C_r * Real.exp (-lam * t) := by
            refine norm_integral_le_of_norm_le
              (hexp_Ioi.mono_set Set.Ioc_subset_Ioi_self).integrable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_eq_abs]
            dsimp only [r]
            rw [corr_eq_inner_semigroup D hfSq_mem hPi.memLp t]
            have hle := hdec.norm_semigroup_le t.toNNReal hPi.toMeanZeroLp
            rw [Real.coe_toNNReal t ht.1.le, hPi.coe_toMeanZeroLp] at hle
            exact (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by dsimp only [C_r]; ring))
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), C_r * Real.exp (-lam * t) :=
            setIntegral_mono_set hexp_Ioi
              (.of_forall fun _ ↦ mul_nonneg
                (mul_nonneg (mul_nonneg hdec.L_nonneg (norm_nonneg _)) (norm_nonneg _))
                (Real.exp_nonneg _))
              (.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht)
      _ = C_r / lam := by
            rw [integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero]
            have hlam_ne : lam ≠ 0 := hdec.lam_pos.ne'
            field_simp [hlam_ne]
  refine (show Tendsto (fun T : ℝ ↦
      2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg +
        T⁻¹ * ∫ t in (0 : ℝ)..T, r t) atTop
      (𝓝 (2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg)) by
    simpa using tendsto_const_nhds.add hr_tend).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (hB_eq hT).symm

/-- Asymptotic variance scaling of the standard $K$-replica Green–Kubo estimator:
under $L^2_0(\mu)$ exponential semigroup decay, $f \in L^4_0(\mu)$, $g \in L^2_0(\mu)$,
$G = -\mathcal{L}^{-1} g \in L^4(\mu)$, and $\chi_G \in L^2(\mu)$,
$\lim_{T \to +\infty} T^{-1} \mathrm{Var}(\widehat{\rho}^{\mathrm{GK}}_{K, T}) =
\frac{2 \lVert f \rVert_{L^2(\mu)}^2 \langle g, -\mathcal{L}^{-1} g \rangle_{L^2(\mu)}}{K}$. -/
theorem tendsto_inv_mul_variance_gkEstimator
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 2 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg)) 2 μ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * variance (gkEstimator X f g T) P_rep) atTop
      (𝓝 (2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg / (K : ℝ))) := by
  have := D.isProbabilityMeasure
  let G : ↥D.generatorDomain := D.poissonSol hdec hg
  let f' : 𝒳 → ℝ := (hf.to_two.memLp.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.memLp.toLp g : 𝒳 → ℝ)
  have hf'_meas : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hG_meas : Measurable ((G : Lp ℝ 2 μ) : 𝒳 → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hf'_L4 : MemLp f' 4 μ := hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm
  have hf0_L4 : MemLp (fun ω ↦ f' (D.traj 0 ω)) 4 P := (D.hasLaw_traj 0).memLp_comp hf'_L4
  obtain ⟨Y, hY_mod, hY_ito⟩ := D.exists_ito_modification G
  let H : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (D.diffGrad G k) (D.traj s ω)
  have hH_bi : ∀ k : κ, BrownianIntegrable ℱ P (H k) := hY_ito.brownianIntegrable_diff
  let M : ℝ≥0 → Ω → ℝ := indepMultiIto D.isFilteredIndepPreBrownian H
  let A : ℝ → Ω → ℝ := fun T ω ↦
    (Real.sqrt T)⁻¹ * (f' (D.traj 0 ω) *
      ((G : Lp ℝ 2 μ) (D.traj 0 ω) - (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω)))
  let B : ℝ → Ω → ℝ := fun T ω ↦ (Real.sqrt T)⁻¹ * (f' (D.traj 0 ω) * M T.toNNReal ω)
  let gk₁ : ℝ → Ω → ℝ := fun T ω ↦ ∫ t in (0 : ℝ)..T, g (D.traj t.toNNReal ω) * f (D.traj 0 ω)
  have hA_mem (T : ℝ) : MemLp (A T) 2 P :=
    (memLp_two_mul_of_memLp_four hf0_L4
      (((D.hasLaw_traj 0).memLp_comp hG_L4).sub
        ((D.hasLaw_traj T.toNNReal).memLp_comp hG_L4))).const_mul (Real.sqrt T)⁻¹
  have hB_mem (T : ℝ) : MemLp (B T) 2 P :=
    (memLp_two_mul_of_memLp_four hf0_L4
      (memLp_quadVar_and_fourth_moment_ito D G hchiG hH_bi T.toNNReal).2.2).const_mul
      (Real.sqrt T)⁻¹
  have hdecomp {T : ℝ} (hT : 0 < T) :
      (fun ω ↦ (Real.sqrt T)⁻¹ * gk₁ T ω) =ᵐ[P] A T + B T := by
    have hgen_ae : (fun x ↦ -(D.genApply G) x) =ᵐ[μ] g' := by
      have hneg := D.neg_genApply_poissonSol hdec hg
      filter_upwards [Lp.coeFn_neg (D.genApply G)] with x hx
      dsimp only [g', G] at hneg hx ⊢
      rw [← hneg]
      exact hx.symm
    filter_upwards [D.ae_eq_traj_of_ae_eq 0 hf.to_two.memLp.coeFn_toLp.symm,
      D.ae_ae_traj_eq_of_ae_eq hg.memLp.coeFn_toLp.symm,
      D.ae_ae_traj_eq_of_ae_eq hgen_ae,
      hY_mod T.toNNReal, hY_ito.ae_eq T.toNNReal] with ω hωf hωg hωgen hωY hωito
    have hint1 : gk₁ T ω = f' (D.traj 0 ω) *
        ∫ t in (0 : ℝ)..T, -(D.genApply G) (D.traj t.toNNReal ω) := by
      dsimp only [gk₁]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hωg, hωgen] with t htg htgen _
      dsimp only [f', g'] at hωf htg htgen ⊢
      rw [htg, ← htgen, hωf, mul_comm]
    rw [hint1, intervalIntegral.integral_neg,
      intervalIntegral_toNNReal_eq_nnvolume (fun s ↦ (D.genApply G) (D.traj s ω)) hT.le]
    have hito' : (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω) =
        (G : Lp ℝ 2 μ) (D.traj 0 ω) +
          (∫ s in Set.Ioc 0 T.toNNReal, (D.genApply G) (D.traj s ω) ∂nnvolume) +
          M T.toNNReal ω := by
      rw [← hωY, hωito]
      simp only [StationaryItoDiffusion.genApply_def, M, H, indepMultiIto_apply]
    dsimp only [Pi.add_apply, A, B]
    have hsub : -∫ s in Set.Ioc 0 T.toNNReal, (D.genApply G) (D.traj s ω) ∂nnvolume =
        ((G : Lp ℝ 2 μ) (D.traj 0 ω) - (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω)) +
          M T.toNNReal ω := by
      linarith [hito']
    rw [hsub, mul_add, mul_add]
  have hvarA : Tendsto (fun T : ℝ ↦ variance (A T) P) atTop (𝓝 0) := by
    let C_A : ℝ := ∫ x, (f' x) ^ 4 ∂μ + 16 * ∫ x, ((G : Lp ℝ 2 μ) x) ^ 4 ∂μ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.mul_const C_A)
      (.of_forall fun T ↦ variance_nonneg (A T) P) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    calc variance (A T) P
        ≤ ∫ ω, (A T ω) ^ 2 ∂P := variance_le_expectation_sq (hA_mem T).aestronglyMeasurable
      _ = T⁻¹ * ∫ ω, (f' (D.traj 0 ω) *
            ((G : Lp ℝ 2 μ) (D.traj 0 ω) - (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω))) ^ 2 ∂P := by
          have hsq : ∀ ω, (A T ω) ^ 2 = T⁻¹ * (f' (D.traj 0 ω) *
              ((G : Lp ℝ 2 μ) (D.traj 0 ω) - (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω))) ^ 2 :=
            fun _ ↦ by dsimp only [A]; rw [mul_pow, inv_pow, Real.sq_sqrt hT.le]
          simp_rw [hsq, integral_const_mul]
      _ ≤ T⁻¹ * C_A := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
          have hf4_P : Integrable (fun ω ↦ (f' (D.traj 0 ω)) ^ 4) P :=
            (D.hasLaw_traj 0).integrable_comp (integrable_pow_four_of_memLp_four hf'_L4)
          have hG0_P : Integrable (fun ω ↦ ((G : Lp ℝ 2 μ) (D.traj 0 ω)) ^ 4) P :=
            (D.hasLaw_traj 0).integrable_comp (integrable_pow_four_of_memLp_four hG_L4)
          have hGT_P : Integrable (fun ω ↦ ((G : Lp ℝ 2 μ) (D.traj T.toNNReal ω)) ^ 4) P :=
            (D.hasLaw_traj T.toNNReal).integrable_comp (integrable_pow_four_of_memLp_four hG_L4)
          have hprod_mem := memLp_two_mul_of_memLp_four hf0_L4
            (((D.hasLaw_traj 0).memLp_comp hG_L4).sub ((D.hasLaw_traj T.toNNReal).memLp_comp hG_L4))
          calc ∫ ω, (f' (D.traj 0 ω) *
                ((G : Lp ℝ 2 μ) (D.traj 0 ω) - (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω))) ^ 2 ∂P
              ≤ ∫ ω, (((f' (D.traj 0 ω)) ^ 4 + 8 * ((G : Lp ℝ 2 μ) (D.traj 0 ω)) ^ 4) +
                  8 * ((G : Lp ℝ 2 μ) (D.traj T.toNNReal ω)) ^ 4) ∂P := by
                refine integral_mono hprod_mem.integrable_sq
                  ((hf4_P.add (hG0_P.const_mul 8)).add (hGT_P.const_mul 8)) fun ω ↦ ?_
                dsimp only
                set x := f' (D.traj 0 ω)
                set a := (G : Lp ℝ 2 μ) (D.traj 0 ω)
                set b := (G : Lp ℝ 2 μ) (D.traj T.toNNReal ω)
                have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
                have h2 : (a - b) ^ 4 ≤ 4 * (a ^ 2 + b ^ 2) ^ 2 := by
                  have hsq := mul_self_le_mul_self (sq_nonneg (a - b)) h1
                  linarith [show (a - b) ^ 2 * (a - b) ^ 2 = (a - b) ^ 4 by ring,
                    show 2 * (a ^ 2 + b ^ 2) * (2 * (a ^ 2 + b ^ 2)) =
                      4 * (a ^ 2 + b ^ 2) ^ 2 by ring]
                nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (x ^ 2 - (a - b) ^ 2)]
            _ = C_A := by
                rw [integral_add (f := fun ω ↦ (f' (D.traj 0 ω)) ^ 4 +
                    8 * ((G : Lp ℝ 2 μ) (D.traj 0 ω)) ^ 4) (hf4_P.add (hG0_P.const_mul 8))
                    (hGT_P.const_mul 8),
                  integral_add (f := fun ω ↦ (f' (D.traj 0 ω)) ^ 4) hf4_P (hG0_P.const_mul 8),
                  integral_const_mul, integral_const_mul,
                  integral_traj_comp_eq D 0 (hf'_meas.pow_const 4).aestronglyMeasurable,
                  integral_traj_comp_eq D 0 (hG_meas.pow_const 4).aestronglyMeasurable,
                  integral_traj_comp_eq D T.toNNReal (hG_meas.pow_const 4).aestronglyMeasurable]
                dsimp only [C_A]; ring
  have hvarAB : Tendsto (fun T : ℝ ↦ variance (A T + B T) P) atTop
      (𝓝 (2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg)) :=
    tendsto_variance_add_of_tendsto_zero (.of_forall fun T ↦ ⟨hA_mem T, hB_mem T⟩) hvarA
      (tendsto_variance_martingale_gk D hdec hf hg hchiG hH_bi)
  refine (show Tendsto (fun T : ℝ ↦ (K : ℝ)⁻¹ * variance (A T + B T) P) atTop
      (𝓝 (2 * ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec hg hg / (K : ℝ))) by
    simpa [div_eq_inv_mul] using hvarAB.const_mul (K : ℝ)⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hsqrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hgk₁_mem : MemLp (gk₁ T) 2 P :=
    (((hA_mem T).add (hB_mem T)).const_mul (Real.sqrt T)).ae_eq ((hdecomp hT).mono fun ω hω ↦ by
      change Real.sqrt T * (A T + B T) ω = gk₁ T ω
      rw [← hω, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul])
  have hrep_var := hrep.variance_avg_eq
    (Ψ := fun Z ω ↦ ∫ t in (0 : ℝ)..T, g (Z t.toNNReal ω) * f (Z 0 ω))
    hgk₁_mem (fun π hX k ω ↦ by dsimp only [gk₁]; simp only [hX])
  rw [← gkEstimator_def] at hrep_var
  have hvar1 : T⁻¹ * variance (gk₁ T) P = variance (A T + B T) P := by
    rw [← variance_congr (hdecomp hT)]
    symm
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hT.le]
  rw [hrep_var, ← mul_assoc, mul_comm T⁻¹ (K : ℝ)⁻¹, mul_assoc, hvar1]

end GreenKuboVariance

end Papers.arxiv_2410_00278

end
end
