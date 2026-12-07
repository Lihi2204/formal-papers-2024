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

public import Papers.arxiv_2410_00278.ApplicationsLangevin
public import Papers.arxiv_2410_00278.HalfEinsteinBias

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # Control-Variate Green–Kubo Estimators, Static Averages, and PINN Variance Bounds
Formalization of Section 3 (`\label{table:summary_cv}`–`\label{corollary:gk_combined}`) and
Section 4.1 (`\eqref{eq:loss_continuous}`) of `arXiv:2410.00278v2` under standard Lean axioms. -/

public section
noncomputable section
namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Mean-zero centering, Poisson shifts, and control-variate splittings -/

omit [IsProbabilityMeasure μ] in
private lemma toLp_add_coe_lp {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) (u : Lp ℝ 2 μ)
    (hf' : MemLp (fun x ↦ f x + u x) 2 μ) : hf'.toLp (fun x ↦ f x + u x) = hf.toLp f + u :=
  Lp.ext_iff.mpr <| by filter_upwards [hf'.coeFn_toLp, Lp.coeFn_add (hf.toLp f) u,
    hf.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, Pi.add_apply, h3]

namespace StationaryItoDiffusion
variable (D : StationaryItoDiffusion μ ℱ W P)

/-- Mean-zero centering $\psi \mapsto \psi - (\int \psi\,\mathrm{d}\mu)\mathbf{1}$ in
$\mathcal{D}(\mathcal{L})$. -/
def subMeanConst_genDomain (ψ : ↥D.generatorDomain) : ↥D.generatorDomain :=
  ψ - (∫ x, (ψ : Lp ℝ 2 μ) x ∂μ) • ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩
lemma subMeanConst_genDomain_def (ψ : ↥D.generatorDomain) : D.subMeanConst_genDomain ψ =
    ψ - (∫ x, (ψ : Lp ℝ 2 μ) x ∂μ) • ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩ :=
  by rfl
@[simp] lemma coe_subMeanConst_genDomain (ψ : ↥D.generatorDomain) : (D.subMeanConst_genDomain ψ
    : Lp ℝ 2 μ) = (ψ : Lp ℝ 2 μ) - constLpTwo μ (∫ x, (ψ : Lp ℝ 2 μ) x ∂μ) := by
  rw [subMeanConst_genDomain_def, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    ← constLpTwo_smul]
/-- The centered generator-domain element belongs to $L^2_0(\mu)$. -/
theorem subMeanConst_genDomain_mem_meanZeroLp (ψ : ↥D.generatorDomain) :
    (D.subMeanConst_genDomain ψ : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ := by
  rw [coe_subMeanConst_genDomain, ← coe_meanZeroProjLp_eq_sub]; exact (meanZeroProjLp μ _).2

/-- Subtracting the mean leaves the generator image unchanged. -/
theorem genApply_subMeanConst_genDomain (ψ : ↥D.generatorDomain) : D.genApply
    (D.subMeanConst_genDomain ψ) = D.genApply ψ := by rw [subMeanConst_genDomain_def,
  D.genApply_sub, D.genApply_smul, D.genApply_constLpTwo_one, smul_zero, sub_zero]

/-- Subtracting the mean leaves the diffusion gradient unchanged. -/
theorem diffGrad_subMeanConst_genDomain (ψ : ↥D.generatorDomain) :
    D.diffGrad (D.subMeanConst_genDomain ψ) = D.diffGrad ψ := by
  ext k; rw [subMeanConst_genDomain_def, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    D.diffGrad_constLpTwo_one k, smul_zero, sub_zero]

/-- Subtracting the mean leaves $\chi_\psi$ unchanged. -/
theorem chi_subMeanConst_genDomain (ψ : ↥D.generatorDomain) :
    D.chi (D.subMeanConst_genDomain ψ) = D.chi ψ := by
  ext x; simp only [chi_apply, D.diffGrad_subMeanConst_genDomain]
lemma memLpZero_add_genApply {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) (ψg : ↥D.generatorDomain) :
    MemLpZero (fun x ↦ g x + D.genApply ψg x) 2 μ := hg.add one_le_two (D.memLpZero_genApply ψg)
lemma memLpZero_add_adjGenApply_self {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (ψf : ↥D.adjointDomain) :
    MemLpZero (fun x ↦ f x + D.adjGenApply ψf x) 2 μ :=
  hf.add one_le_two (D.memLpZero_adjGenApply ψf)
lemma memLpZero_four_add_adjGenApply {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    {ψf : ↥D.adjointDomain} (hLψf : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ) :
    MemLpZero (fun x ↦ f x + D.adjGenApply ψf x) 4 μ :=
  hf.add (by norm_num) (memLpZero_iff.mpr ⟨hLψf, D.integral_adjGenApply_eq_zero ψf⟩)
lemma toLp_add_genApply {g : 𝒳 → ℝ} (hg : MemLp g 2 μ) (ψg : ↥D.generatorDomain)
    (hg' : MemLp (fun x ↦ g x + D.genApply ψg x) 2 μ) : hg'.toLp (fun x ↦ g x +
      D.genApply ψg x) = hg.toLp g + D.genApply ψg := toLp_add_coe_lp hg (D.genApply ψg) hg'
lemma toLp_add_adjGenApply {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) (ψf : ↥D.adjointDomain)
    (hf' : MemLp (fun x ↦ f x + D.adjGenApply ψf x) 2 μ) : hf'.toLp (fun x ↦ f x +
      D.adjGenApply ψf x) = hf.toLp f + D.adjGenApply ψf := toLp_add_coe_lp hf _ hf'

section
variable {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)

/-- Forward Poisson shift $-\mathcal{L}^{-1}(g + \mathcal{L}\psi_g) = G - \psi_{g,0}$. -/
theorem poissonSol_add_genApply {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) (ψg : ↥D.generatorDomain) :
    D.poissonSol hdec (D.memLpZero_add_genApply hg ψg) =
      D.poissonSol hdec hg - D.subMeanConst_genDomain ψg := by
  let hg' := D.memLpZero_add_genApply hg ψg
  refine (D.eq_poissonSol_of_neg_genApply_eq hdec hg' ((meanZeroLp ℝ μ).sub_mem
    (D.poissonSol_mem_meanZeroLp hdec hg) (D.subMeanConst_genDomain_mem_meanZeroLp ψg)) ?_).symm
  rw [D.genApply_sub, D.genApply_subMeanConst_genDomain, neg_sub, sub_eq_add_neg,
    D.neg_genApply_poissonSol hdec hg, D.toLp_add_genApply hg.memLp ψg hg'.memLp, add_comm]

/-- $L^4(\mu)$ regularity of the shifted Poisson solution $-\mathcal{L}^{-1}(g + \mathcal{L}\psi_g)$
when $G, \psi_g \in L^4(\mu)$. -/
theorem memLp_four_poissonSol_add_genApply {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) {ψg : ↥D.generatorDomain}
    (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) :
    MemLp ((D.poissonSol hdec (D.memLpZero_add_genApply hg ψg) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ := by
  let c := ∫ x, (ψg : Lp ℝ 2 μ) x ∂μ
  rw [D.poissonSol_add_genApply hdec hg ψg, Submodule.coe_sub]
  refine (hG_L4.sub ((hψg_L4.sub (memLp_const c)).ae_eq ?_)).ae_eq (Lp.coeFn_sub _ _).symm
  rw [coe_subMeanConst_genDomain]; filter_upwards
    [Lp.coeFn_sub (ψg : Lp ℝ 2 μ) (constLpTwo μ c), coeFn_constLpTwo μ c] with x h1 h2
  exact (h1.trans (by simp [h2])).symm

/-- $L^p(\mu)$ regularity of $\chi_{-\mathcal{L}^{-1}(g + \mathcal{L}\psi_g)}$ from
$\chi_G, \chi_{\psi_g} \in L^p(\mu)$. -/
theorem memLp_chi_poissonSol_add_genApply {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ) {p : ℝ≥0∞}
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg)) p μ) {ψg : ↥D.generatorDomain}
    (hchiψg : MemLp (D.chi ψg) p μ) : MemLp (D.chi (D.poissonSol hdec
      (D.memLpZero_add_genApply hg ψg))) p μ := (D.poissonSol_add_genApply hdec hg ψg).symm ▸
  D.memLp_chi_sub hchiG (by rwa [D.chi_subMeanConst_genDomain])
/-- Forward control-variate splitting of the transport coefficient $\rho(f, g)$. -/
theorem transportCoeff_eq_forward_cv {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ)
    (ψg : ↥D.generatorDomain) : D.transportCoeff hdec hf hg = ⟪hf.memLp.toLp f, (ψg : Lp ℝ 2 μ)⟫_ℝ
      + D.transportCoeff hdec hf (D.memLpZero_add_genApply hg ψg) := by
  rw [D.transportCoeff_def hdec hf (D.memLpZero_add_genApply hg ψg), ← D.coe_poissonSol,
    D.poissonSol_add_genApply hdec hg ψg, Submodule.coe_sub, coe_subMeanConst_genDomain,
    hf.coe_toMeanZeroLp, inner_sub_right, inner_sub_right, show ⟪hf.memLp.toLp f, constLpTwo μ
      (∫ x, (ψg : Lp ℝ 2 μ) x ∂μ)⟫_ℝ = 0 by rw [constLpTwo_smul, inner_smul_right,
      inner_constLpTwo_one, integral_congr_ae hf.memLp.coeFn_toLp, hf.integral_eq_zero, mul_zero],
    sub_zero, D.coe_poissonSol, ← hf.coe_toMeanZeroLp, ← D.transportCoeff_def hdec hf hg]; ring
/-- Adjoint control-variate splitting of the transport coefficient $\rho(f, g)$. -/
theorem transportCoeff_eq_adjoint_cv {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ)
    (ψf : ↥D.adjointDomain) : D.transportCoeff hdec hf hg = ⟪(ψf : Lp ℝ 2 μ), hg.memLp.toLp g⟫_ℝ
      + D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf ψf) hg := by
  let hf' := D.memLpZero_add_adjGenApply_self hf ψf
  rw [D.transportCoeff_def hdec hf' hg, hf'.coe_toMeanZeroLp, D.toLp_add_adjGenApply hf.memLp ψf
    hf'.memLp, inner_add_left, ← hf.coe_toMeanZeroLp, ← D.transportCoeff_def hdec hf hg,
    ← D.coe_poissonSol, show ⟪D.adjGenApply ψf, (D.poissonSol hdec hg : Lp ℝ 2 μ)⟫_ℝ =
      -⟪(ψf : Lp ℝ 2 μ), hg.memLp.toLp g⟫_ℝ by rw [real_inner_comm,
      ← D.inner_genApply_eq_inner_adjGenApply, neg_eq_iff_eq_neg.mp
      (D.neg_genApply_poissonSol hdec hg), inner_neg_left, real_inner_comm]]; ring
/-- Combined control-variate splitting of the transport coefficient $\rho(f, g)$. -/
theorem transportCoeff_eq_combined_cv {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (hg : MemLpZero g 2 μ) (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) :
    D.transportCoeff hdec hf hg = ⟪(ψf : Lp ℝ 2 μ), hg.memLp.toLp g⟫_ℝ +
      ⟪hf.memLp.toLp f, (ψg : Lp ℝ 2 μ)⟫_ℝ + ⟪(ψf : Lp ℝ 2 μ), D.genApply ψg⟫_ℝ + D.transportCoeff
        hdec (D.memLpZero_add_adjGenApply_self hf ψf) (D.memLpZero_add_genApply hg ψg) := by
  let hf' := D.memLpZero_add_adjGenApply_self hf ψf
  rw [D.transportCoeff_eq_adjoint_cv hdec hf hg ψf, D.transportCoeff_eq_forward_cv hdec hf' hg ψg,
    D.toLp_add_adjGenApply hf.memLp ψf hf'.memLp, inner_add_left, show ⟪D.adjGenApply ψf,
      (ψg : Lp ℝ 2 μ)⟫_ℝ = ⟪(ψf : Lp ℝ 2 μ), D.genApply ψg⟫_ℝ by rw [real_inner_comm,
      ← D.inner_genApply_eq_inner_adjGenApply, real_inner_comm]]; ring
end
end StationaryItoDiffusion

/-! ### 2. Static trajectory-average estimator -/

section
variable (D : StationaryItoDiffusion μ ℱ W P)

private lemma integrable_traj_prod {φ : 𝒳 → ℝ} (hφ_m : Measurable φ) (hφ_int : Integrable φ μ)
    (T : ℝ) : Integrable (fun p : ℝ × Ω ↦ φ (D.traj p.1.toNNReal p.2))
      ((volume.restrict (Ioc 0 T)).prod P) := by
  have := D.isProbabilityMeasure; have hFm : Measurable fun p : ℝ × Ω ↦
      φ (D.traj p.1.toNNReal p.2) := hφ_m.comp (D.measurable_uncurry_traj.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hFm.aestronglyMeasurable, (lintegral_prod _ hFm.eNorm.aemeasurable).trans_lt ?_⟩
  simp_rw [fun t : ℝ ↦ (D.hasLaw_traj t.toNNReal).lintegral_comp hφ_m.eNorm.aemeasurable,
    lintegral_const]; exact ENNReal.mul_lt_top hφ_int.hasFiniteIntegral (measure_lt_top _ _)
private lemma integrable_and_fubini_single_static {φ : 𝒳 → ℝ} (hφ : Integrable φ μ) {T : ℝ}
    (hT : 0 ≤ T) : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..T, φ (D.traj t.toNNReal ω)) P ∧
      (∫ ω, (∫ t in (0 : ℝ)..T, φ (D.traj t.toNNReal ω)) ∂P) = T * ∫ x, φ x ∂μ := by
  have := D.isProbabilityMeasure; let φ' := hφ.aestronglyMeasurable.mk φ
  have hφ'_m := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ_ae := hφ.aestronglyMeasurable.ae_eq_mk; have hF := integrable_traj_prod D hφ'_m
    (hφ.congr hφ_ae) T; have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨by simp⟩
  have hae : (fun ω ↦ ∫ t in (0 : ℝ)..T, φ' (D.traj t.toNNReal ω)) =ᵐ[P] fun ω ↦
      ∫ t in (0 : ℝ)..T, φ (D.traj t.toNNReal ω) := (D.ae_ae_traj_eq_of_ae_eq hφ_ae).mono
    fun _ hω ↦ intervalIntegral.integral_congr_ae (hω.mono fun _ ht _ ↦ ht.symm)
  refine ⟨(by simpa only [intervalIntegral.integral_of_le hT] using
    hF.integral_prod_right : Integrable _ P).congr hae, ?_⟩
  rw [← integral_congr_ae hae]; simp_rw [intervalIntegral.integral_of_le hT]
  rw [(integral_prod_symm _ hF).symm.trans (integral_prod _ hF), setIntegral_congr_fun
    measurableSet_Ioc fun t _ ↦ ((D.hasLaw_traj t.toNNReal).integral_comp
      hφ'_m.aestronglyMeasurable).trans (integral_congr_ae hφ_ae.symm), setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT]
private lemma memLp_inv_mul_integral_traj {φ₀ : 𝒳 → ℝ} (hφ₀_m : Measurable φ₀)
    (hφ₀_mem2 : MemLp φ₀ 2 μ) {T : ℝ} (hT : 0 < T) :
    MemLp (fun ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ₀ (D.traj t.toNNReal ω)) 2 P := by
  have := D.isProbabilityMeasure; let H : ℝ × Ω → ℝ := fun p ↦ φ₀ (D.traj p.1.toNNReal p.2)
  have hH_sq := integrable_traj_prod D (hφ₀_m.pow_const 2) hφ₀_mem2.integrable_sq T
  have hI := (integrable_and_fubini_single_static D (hφ₀_mem2.integrable one_le_two) hT.le).1
  rw [memLp_two_iff_integrable_sq (hI.aestronglyMeasurable.const_mul T⁻¹)]
  refine (hH_sq.integral_prod_right.const_mul T⁻¹).mono'
    ((hI.aestronglyMeasurable.const_mul T⁻¹).pow 2) ?_
  filter_upwards [hH_sq.prod_left_ae] with ω hω_sq
  have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (μ := volume) (fun t ↦ H (t, ω)) (Ioc 0 T) (by simp [Real.volume_Ioc]) hω_sq
  rw [show volume.real (Ioc (0 : ℝ) T) = T by simp [Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal hT.le], ← intervalIntegral.integral_of_le hT.le] at hcs
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]; exact (mul_le_mul_of_nonneg_left hcs
    (sq_nonneg _)).trans_eq (by field_simp [hT.ne']; ring)
end

section
variable {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} {Ω_rep : Type*}
  [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}

/-- Integrability of the static trajectory-average estimator. -/
theorem integrable_staticEstimator (hrep : IsIIDReplicas D X P_rep) {h ψ : 𝒳 → ℝ}
    (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (staticEstimator X h ψ T) P_rep := by
  have hΨ₁ := (integrable_and_fubini_single_static D (hh.integrable_mul hψ) hT).1
  rw [isIIDReplicas_def] at hrep; obtain ⟨_, π, _, hlaw, hX⟩ := hrep
  rw [show staticEstimator X h ψ T = fun ω ↦ (T * (K : ℝ))⁻¹ * ∑ k : Fin K, (fun ω' ↦
      ∫ t in (0 : ℝ)..T, h (D.traj t.toNNReal ω') * ψ (D.traj t.toNNReal ω')) (π k ω) by
    ext ω; simp [staticEstimator_apply, hX]]
  exact (integrable_finsetSum Finset.univ fun k _ ↦ (hlaw k).integrable_comp hΨ₁).const_mul _

/-- Exact unbiasedness $\mathbf{E}[\widehat{\rho}^{\mathrm{static}}_{K, T}(h, \psi)] =
\langle h, \psi \rangle_{L^2(\mu)}$. -/
theorem integral_staticEstimator_eq [NeZero K] (hrep : IsIIDReplicas D X P_rep) {h ψ : 𝒳 → ℝ}
    (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ) {T : ℝ} (hT : 0 < T) :
    ∫ ω, staticEstimator X h ψ T ω ∂P_rep = ⟪hh.toLp h, hψ.toLp ψ⟫_ℝ := by
  obtain ⟨hΨ₁, hfub⟩ := integrable_and_fubini_single_static D (hh.integrable_mul hψ) hT.le
  rw [show staticEstimator X h ψ T = fun ω ↦ T⁻¹ * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T,
      h (X k t.toNNReal ω) * ψ (X k t.toNNReal ω)) by ext ω; rw [staticEstimator_apply,
      mul_inv_rev, mul_comm (K : ℝ)⁻¹ T⁻¹, mul_assoc], integral_const_mul, hrep.integral_avg_eq
    (Ψ := fun Y ω ↦ ∫ t in (0 : ℝ)..T, h (Y t.toNNReal ω) * ψ (Y t.toNNReal ω)) hΨ₁
    (fun _ hX _ _ ↦ by simp only [hX, Pi.mul_apply]), hfub, ← mul_assoc, inv_mul_cancel₀ hT.ne',
    one_mul, L2.inner_def]
  exact integral_congr_ae (by filter_upwards [hh.coeFn_toLp, hψ.coeFn_toLp] with x h1 h2; simp
    [h1, h2, mul_comm])

/-- Mean-square consistency of the static trajectory-average estimator. -/
theorem tendsto_integral_sq_staticEstimator_sub {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) [NeZero K] (hrep : IsIIDReplicas D X P_rep)
    {h ψ : 𝒳 → ℝ} (hmul : MemLp (fun x ↦ h x * ψ x) 2 μ) : Tendsto (fun T : ℝ ↦
      ∫ ω, (staticEstimator X h ψ T ω - ∫ x, h x * ψ x ∂μ) ^ 2 ∂P_rep) atTop (𝓝 0) := by
  have := D.isProbabilityMeasure; let c := ∫ x, h x * ψ x ∂μ
  let φ' : 𝒳 → ℝ := hmul.toLp (fun y ↦ h y * ψ y); let φ₀ : 𝒳 → ℝ := fun x ↦ φ' x - c
  have hφ'_mem : MemLp φ' 2 μ := Lp.memLp _; have hφ'_ae := hmul.coeFn_toLp.symm
  have hφ'_m : Measurable φ' := (Lp.stronglyMeasurable _).measurable
  have hφ₀_mem : MemLp φ₀ 2 μ := hφ'_mem.sub (memLp_const c)
  have hφ₀_0 : ∫ x, φ₀ x ∂μ = 0 := by rw [integral_sub (hφ'_mem.integrable one_le_two)
    (integrable_const c), ← integral_congr_ae hφ'_ae, integral_const, probReal_univ, one_smul,
    sub_self]
  have hlim := ((by simpa using (tendsto_inv_atTop_zero.const_mul 2).const_mul (K : ℝ)⁻¹ :
    Tendsto (fun T : ℝ ↦ (K : ℝ)⁻¹ * (2 * T⁻¹)) atTop (𝓝 0))).mul
      (tendsto_einstein_autocorrelation_eq_transportCoeff D hdec
        (memLpZero_iff.mpr ⟨hφ₀_mem, hφ₀_0⟩))
  rw [zero_mul] at hlim; refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  let Ψ₁ : Ω → ℝ := fun ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ₀ (D.traj t.toNNReal ω)
  have hΨ₁_0 : ∫ ω, Ψ₁ ω ∂P = 0 := by simp only [Ψ₁, integral_const_mul,
    (integrable_and_fubini_single_static D (hφ₀_mem.integrable one_le_two) hT.le).2, hφ₀_0,
    mul_zero]
  have hΨ₁_2 : MemLp Ψ₁ 2 P :=
    memLp_inv_mul_integral_traj D (hφ'_m.sub measurable_const) hφ₀_mem hT
  have hrep' := hrep; rw [isIIDReplicas_def] at hrep'; obtain ⟨_, π, _, hlaw, hX⟩ := hrep'
  let Ψ : (ℝ≥0 → Ω_rep → 𝒳) → Ω_rep → ℝ := fun Y ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ₀ (Y t.toNNReal ω)
  let avg : Ω_rep → ℝ := fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Ψ (X k) ω
  have hdiff : (fun ω ↦ staticEstimator X h ψ T ω - c) =ᵐ[P_rep] avg := by
    have hk (k : Fin K) : ∀ᵐ ω ∂P_rep, (∀ᵐ t : ℝ ∂volume, h (X k t.toNNReal ω) *
        ψ (X k t.toNNReal ω) = φ' (X k t.toNNReal ω)) ∧ IntervalIntegrable (fun t ↦
        φ' (X k t.toNNReal ω)) volume 0 T := by
      simp_rw [hX]; exact ae_of_ae_map (hlaw k).aemeasurable (by
        rw [(hlaw k).map_eq]; exact (D.ae_ae_traj_eq_of_ae_eq hφ'_ae).and ((integrable_traj_prod D
          hφ'_m (hφ'_mem.integrable one_le_two) T).prod_left_ae.mono fun _ hω ↦
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hω))
    filter_upwards [ae_all_iff.mpr hk] with ω hω
    have hc : (T * (K : ℝ))⁻¹ * ∑ _ : Fin K, ∫ _ in (0 : ℝ)..T, c = c := by
      simp [sub_zero]; field_simp [hT.ne', Nat.cast_ne_zero.mpr (NeZero.ne K)]
    rw [staticEstimator_apply, show (∑ k : Fin K, ∫ t in (0 : ℝ)..T, h (X k t.toNNReal ω) *
        ψ (X k t.toNNReal ω)) = ∑ k : Fin K, ∫ t in (0 : ℝ)..T, φ' (X k t.toNNReal ω) from
      Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr_ae ((hω k).1.mono fun _ ht
        _ ↦ ht), ← hc, ← mul_sub, ← Finset.sum_sub_distrib, mul_inv_rev, mul_assoc]
    dsimp only [avg, Ψ]; rw [← Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun k _ ↦
      (intervalIntegral.integral_sub (hω k).2 intervalIntegrable_const).symm
  have havg_i : Integrable avg P_rep := (integrable_finsetSum Finset.univ fun k _ ↦ by
    rw [show Ψ (X k) = Ψ₁ ∘ π k by ext ω; simp [Ψ, Ψ₁, hX]]
    exact (hlaw k).integrable_comp (hΨ₁_2.integrable one_le_two)).const_mul _
  have havg_0 : ∫ ω, avg ω ∂P_rep = 0 := by rw [hrep.integral_avg_eq (Ψ := Ψ)
    (hΨ₁_2.integrable one_le_two) (fun _ hXk _ _ ↦ by dsimp only [Ψ, Ψ₁]; simp only [hXk]), hΨ₁_0]
  have hsq : ∫ ω, (Ψ₁ ω) ^ 2 ∂P = (2 * T⁻¹) *
      ((2 * T)⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T, φ₀ (D.traj t.toNNReal ω)) ^ 2 ∂P) := by
    simp_rw [Ψ₁, mul_pow, integral_const_mul, ← mul_assoc]; congr 1; field_simp [hT.ne']
  dsimp only; rw [integral_congr_ae (hdiff.mono fun _ hω ↦ congrArg (· ^ 2) hω),
    ← variance_of_integral_eq_zero havg_i.aestronglyMeasurable.aemeasurable havg_0,
    hrep.variance_avg_eq (Ψ := Ψ) hΨ₁_2 (fun _ hXk _ _ ↦ by dsimp only [Ψ, Ψ₁]; simp only [hXk]),
    variance_of_integral_eq_zero hΨ₁_2.aestronglyMeasurable.aemeasurable hΨ₁_0, hsq, mul_assoc]
end

/-! ### 3. Full control-variate estimators and expectation limits -/

section ControlVariateBias
variable {K : ℕ} {Ω_rep : Type*} (D : StationaryItoDiffusion μ ℱ W P)
  (X : Fin K → ℝ≥0 → Ω_rep → 𝒳) (f g : 𝒳 → ℝ)

private lemma gkForwardCorrEstimator_eq (ψg : ↥D.generatorDomain) :
    gkForwardCorrEstimator D X f g ψg = gkEstimator X f (fun x ↦ g x + D.genApply ψg x) :=
  funext fun _ ↦ funext fun _ ↦ gkForwardCorrEstimator_apply ..
private lemma gkAdjointCorrEstimator_eq (ψf : ↥D.adjointDomain) :
    gkAdjointCorrEstimator D X f g ψf = gkEstimator X (fun x ↦ f x + D.adjGenApply ψf x) g :=
  funext fun _ ↦ funext fun _ ↦ gkAdjointCorrEstimator_apply ..
private lemma gkCombinedCorrEstimator_eq (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) :
    gkCombinedCorrEstimator D X f g ψf ψg = gkForwardCorrEstimator D X
      (fun x ↦ f x + D.adjGenApply ψf x) g ψg := funext fun _ ↦ funext fun _ ↦
  (gkCombinedCorrEstimator_apply ..).trans (gkForwardCorrEstimator_apply ..).symm

/-- Full forward control-variate Green–Kubo estimator. -/
def gkForwardFullEstimator (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω_rep) : ℝ :=
  staticEstimator X f (ψg : Lp ℝ 2 μ) T ω + gkForwardCorrEstimator D X f g ψg T ω
@[simp, grind =] lemma gkForwardFullEstimator_apply (ψg : ↥D.generatorDomain) (T : ℝ)
    (ω : Ω_rep) : gkForwardFullEstimator D X f g ψg T ω =
      staticEstimator X f (ψg : Lp ℝ 2 μ) T ω + gkForwardCorrEstimator D X f g ψg T ω := by rfl
/-- Full adjoint control-variate Green–Kubo estimator. -/
def gkAdjointFullEstimator (ψf : ↥D.adjointDomain) (T : ℝ) (ω : Ω_rep) : ℝ :=
  staticEstimator X g (ψf : Lp ℝ 2 μ) T ω + gkAdjointCorrEstimator D X f g ψf T ω
@[simp, grind =] lemma gkAdjointFullEstimator_apply (ψf : ↥D.adjointDomain) (T : ℝ)
    (ω : Ω_rep) : gkAdjointFullEstimator D X f g ψf T ω =
      staticEstimator X g (ψf : Lp ℝ 2 μ) T ω + gkAdjointCorrEstimator D X f g ψf T ω := by rfl
/-- Full combined control-variate Green–Kubo estimator. -/
def gkCombinedFullEstimator (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) (T : ℝ)
    (ω : Ω_rep) : ℝ := staticEstimator X (ψf : Lp ℝ 2 μ) g T ω +
  staticEstimator X f (ψg : Lp ℝ 2 μ) T ω +
  staticEstimator X (ψf : Lp ℝ 2 μ) (D.genApply ψg) T ω +
  gkCombinedCorrEstimator D X f g ψf ψg T ω
@[simp, grind =] lemma gkCombinedFullEstimator_apply (ψf : ↥D.adjointDomain)
    (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω_rep) : gkCombinedFullEstimator D X f g ψf ψg T ω =
      staticEstimator X (ψf : Lp ℝ 2 μ) g T ω + staticEstimator X f (ψg : Lp ℝ 2 μ) T ω +
        staticEstimator X (ψf : Lp ℝ 2 μ) (D.genApply ψg) T ω +
        gkCombinedCorrEstimator D X f g ψf ψg T ω := by rfl
end ControlVariateBias

private lemma tendsto_expect_gkEstimator {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep) {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    Tendsto (fun T : ℝ ↦ ∫ ω, gkEstimator X f g T ω ∂P_rep) atTop
      (𝓝 (D.transportCoeff hdec hf hg)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hT ↦ (Real.norm_eq_abs _).trans_le <|
      abs_expect_gkEstimator_sub_transportCoeff_le hdec hrep hf hg hT) ?_
  simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop hdec.lam_pos tendsto_id))).congr fun _ ↦ by simp).const_mul
      ((L / lam) * ‖hg.memLp.toLp g‖ * ‖hf.memLp.toLp f‖)

private lemma tendsto_integral_static_add {K : ℕ} [NeZero K] {D : StationaryItoDiffusion μ ℱ W P}
    {Ω_rep : Type*} [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep) {h ψ : 𝒳 → ℝ} (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ)
    {rest : ℝ → Ω_rep → ℝ} {a : ℝ} (hrest_int : ∀ {T : ℝ}, 0 ≤ T → Integrable (rest T) P_rep)
    (hrest_lim : Tendsto (fun T : ℝ ↦ ∫ ω, rest T ω ∂P_rep) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ ∫ ω, (staticEstimator X h ψ T ω + rest T ω) ∂P_rep) atTop
      (𝓝 (⟪hh.toLp h, hψ.toLp ψ⟫_ℝ + a)) :=
  (tendsto_const_nhds.add hrest_lim).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
    dsimp only; rw [integral_add (integrable_staticEstimator hrep hh hψ hT.le) (hrest_int hT.le),
      integral_staticEstimator_eq hrep hh hψ hT])

section ControlVariateBiasTheorems
variable {K : ℕ} {D : StationaryItoDiffusion μ ℱ W P} {Ω_rep : Type*} [MeasurableSpace Ω_rep]
  {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
  (hrep : IsIIDReplicas D X P_rep) {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ)
include hrep hf hg

/-- Integrability of the forward control-variate Green–Kubo correction estimator. -/
theorem integrable_gkForwardCorrEstimator (ψg : ↥D.generatorDomain) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (gkForwardCorrEstimator D X f g ψg T) P_rep := (gkForwardCorrEstimator_eq D X f g
  ψg).symm ▸ integrable_gkEstimator hrep hf (D.memLpZero_add_genApply hg ψg) hT

/-- Integrability of the adjoint control-variate Green–Kubo correction estimator. -/
theorem integrable_gkAdjointCorrEstimator (ψf : ↥D.adjointDomain) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (gkAdjointCorrEstimator D X f g ψf T) P_rep := (gkAdjointCorrEstimator_eq D X f g
  ψf).symm ▸ integrable_gkEstimator hrep (D.memLpZero_add_adjGenApply_self hf ψf) hg hT

/-- Integrability of the combined control-variate Green–Kubo correction estimator. -/
theorem integrable_gkCombinedCorrEstimator (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain)
    {T : ℝ} (hT : 0 ≤ T) : Integrable (gkCombinedCorrEstimator D X f g ψf ψg T) P_rep :=
  (gkCombinedCorrEstimator_eq D X f g ψf ψg).symm ▸ integrable_gkForwardCorrEstimator hrep
    (D.memLpZero_add_adjGenApply_self hf ψf) hg ψg hT

section
variable [NeZero K] {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)

/-- Asymptotic expectation of the forward control-variate Green–Kubo correction estimator. -/
theorem tendsto_expect_gkForwardCorrEstimator (ψg : ↥D.generatorDomain) : Tendsto (fun T : ℝ ↦
    ∫ ω, gkForwardCorrEstimator D X f g ψg T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec hf
      (D.memLpZero_add_genApply hg ψg))) := (gkForwardCorrEstimator_eq D X f g ψg).symm ▸
  tendsto_expect_gkEstimator hdec hrep hf (D.memLpZero_add_genApply hg ψg)

/-- Asymptotic expectation of the adjoint control-variate Green–Kubo correction estimator. -/
theorem tendsto_expect_gkAdjointCorrEstimator (ψf : ↥D.adjointDomain) : Tendsto (fun T : ℝ ↦
    ∫ ω, gkAdjointCorrEstimator D X f g ψf T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec
      (D.memLpZero_add_adjGenApply_self hf ψf) hg)) := (gkAdjointCorrEstimator_eq D X f g
  ψf).symm ▸ tendsto_expect_gkEstimator hdec hrep (D.memLpZero_add_adjGenApply_self hf ψf) hg

/-- Asymptotic expectation of the combined control-variate Green–Kubo correction estimator. -/
theorem tendsto_expect_gkCombinedCorrEstimator (ψf : ↥D.adjointDomain)
    (ψg : ↥D.generatorDomain) : Tendsto (fun T : ℝ ↦ ∫ ω, gkCombinedCorrEstimator D X f g ψf ψg
      T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf ψf)
      (D.memLpZero_add_genApply hg ψg))) := (gkCombinedCorrEstimator_eq D X f g ψf ψg).symm ▸
  tendsto_expect_gkForwardCorrEstimator hrep (D.memLpZero_add_adjGenApply_self hf ψf) hg hdec ψg

/-- Asymptotic expectation of the forward control-variate Half-Einstein correction estimator. -/
theorem tendsto_expect_heForwardCorrEstimator {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 1) (ψg : ↥D.generatorDomain) : Tendsto (fun T : ℝ ↦
      ∫ ω, heForwardCorrEstimator D X w f g ψg T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec hf
      (D.memLpZero_add_genApply hg ψg))) := by
  simpa only [heForwardCorrEstimator_apply] using
    tendsto_expect_heEstimator hdec hrep hw hw0 hf (D.memLpZero_add_genApply hg ψg)

/-- Asymptotic expectation of the adjoint control-variate Half-Einstein correction estimator. -/
theorem tendsto_expect_heAdjointCorrEstimator {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 1) (ψf : ↥D.adjointDomain) : Tendsto (fun T : ℝ ↦
      ∫ ω, heAdjointCorrEstimator D X w f g ψf T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec
      (D.memLpZero_add_adjGenApply_self hf ψf) hg)) := by
  simpa only [heAdjointCorrEstimator_apply] using
    tendsto_expect_heEstimator hdec hrep hw hw0 (D.memLpZero_add_adjGenApply_self hf ψf) hg

/-- Asymptotic expectation of the combined control-variate Half-Einstein correction estimator. -/
theorem tendsto_expect_heCombinedCorrEstimator {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 1) (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) : Tendsto (fun T : ℝ ↦
      ∫ ω, heCombinedCorrEstimator D X w f g ψf ψg T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec
      (D.memLpZero_add_adjGenApply_self hf ψf) (D.memLpZero_add_genApply hg ψg))) := by
  simpa only [heCombinedCorrEstimator_apply] using tendsto_expect_heEstimator hdec hrep hw hw0
    (D.memLpZero_add_adjGenApply_self hf ψf) (D.memLpZero_add_genApply hg ψg)

/-- Asymptotic unbiasedness of the full forward control-variate Green–Kubo estimator. -/
theorem tendsto_integral_gkForwardFullEstimator (ψg : ↥D.generatorDomain) : Tendsto
    (fun T : ℝ ↦ ∫ ω, gkForwardFullEstimator D X f g ψg T ω ∂P_rep) atTop
    (𝓝 (D.transportCoeff hdec hf hg)) := by
  rw [D.transportCoeff_eq_forward_cv hdec hf hg ψg, ← Lp.toLp_coeFn (ψg : Lp ℝ 2 μ)]
  exact tendsto_integral_static_add hrep hf.memLp (Lp.memLp _)
    (integrable_gkForwardCorrEstimator hrep hf hg ψg)
    (tendsto_expect_gkForwardCorrEstimator hrep hf hg hdec ψg)
/-- Asymptotic unbiasedness of the full adjoint control-variate Green–Kubo estimator. -/
theorem tendsto_integral_gkAdjointFullEstimator (ψf : ↥D.adjointDomain) : Tendsto
    (fun T : ℝ ↦ ∫ ω, gkAdjointFullEstimator D X f g ψf T ω ∂P_rep) atTop
    (𝓝 (D.transportCoeff hdec hf hg)) := by
  rw [D.transportCoeff_eq_adjoint_cv hdec hf hg ψf,
    real_inner_comm (hg.memLp.toLp g) (ψf : Lp ℝ 2 μ), ← Lp.toLp_coeFn (ψf : Lp ℝ 2 μ)]
  exact tendsto_integral_static_add hrep hg.memLp (Lp.memLp _)
    (integrable_gkAdjointCorrEstimator hrep hf hg ψf)
    (tendsto_expect_gkAdjointCorrEstimator hrep hf hg hdec ψf)
/-- Asymptotic unbiasedness of the full combined control-variate Green–Kubo estimator. -/
theorem tendsto_integral_gkCombinedFullEstimator (ψf : ↥D.adjointDomain)
    (ψg : ↥D.generatorDomain) : Tendsto (fun T : ℝ ↦ ∫ ω, gkCombinedFullEstimator D X f g ψf ψg
      T ω ∂P_rep) atTop (𝓝 (D.transportCoeff hdec hf hg)) := by
  have hi {h ψ : 𝒳 → ℝ} (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ) {T} (hT : 0 ≤ T) :=
    integrable_staticEstimator hrep hh hψ hT
  have h3 {T} (hT : 0 ≤ T) := integrable_gkCombinedCorrEstimator hrep hf hg ψf ψg hT
  rw [D.transportCoeff_eq_combined_cv hdec hf hg ψf ψg, add_assoc, add_assoc]
  simpa only [gkCombinedFullEstimator_apply, Pi.add_apply, add_assoc, Lp.toLp_coeFn] using
    tendsto_integral_static_add hrep (Lp.memLp (ψf : Lp ℝ 2 μ)) hg.memLp (fun hT ↦
      (hi hf.memLp (Lp.memLp _) hT).add ((hi (Lp.memLp _) (Lp.memLp _) hT).add (h3 hT)))
      (tendsto_integral_static_add hrep hf.memLp (Lp.memLp (ψg : Lp ℝ 2 μ))
        (fun hT ↦ (hi (Lp.memLp _) (Lp.memLp _) hT).add (h3 hT))
        (tendsto_integral_static_add hrep (Lp.memLp (ψf : Lp ℝ 2 μ)) (Lp.memLp (D.genApply ψg))
          h3 (tendsto_expect_gkCombinedCorrEstimator hrep hf hg hdec ψf ψg)))
end
end ControlVariateBiasTheorems

/-! ### 4. Asymptotic variance of Green–Kubo control-variate estimators -/

section ControlVariateGKVariance
variable {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
  (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
  [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
  (hrep : IsIIDReplicas D X P_rep) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
  (hg : MemLpZero g 2 μ) (hG_L4 : MemLp ((D.poissonSol hdec hg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
  (hchiG : MemLp (D.chi (D.poissonSol hdec hg)) 2 μ)
include hrep hG_L4 hchiG

/-- Asymptotic variance scaling of the forward control-variate Green–Kubo estimator. -/
theorem tendsto_inv_mul_variance_gkForwardCorrEstimator (ψg : ↥D.generatorDomain)
    (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 2 μ) : Tendsto
    (fun T : ℝ ↦ T⁻¹ * variance (gkForwardCorrEstimator D X f g ψg T) P_rep) atTop (𝓝 (2 *
      ‖hf.to_two.memLp.toLp f‖ ^ 2 * D.transportCoeff hdec (D.memLpZero_add_genApply hg ψg)
        (D.memLpZero_add_genApply hg ψg) / (K : ℝ))) :=
  (gkForwardCorrEstimator_eq D X f g ψg).symm ▸ tendsto_inv_mul_variance_gkEstimator hdec hrep hf
    (D.memLpZero_add_genApply hg ψg) (D.memLp_four_poissonSol_add_genApply hdec hg hG_L4 hψg_L4)
    (D.memLp_chi_poissonSol_add_genApply hdec hg hchiG hchiψg)
/-- Asymptotic variance scaling of the adjoint control-variate Green–Kubo estimator. -/
theorem tendsto_inv_mul_variance_gkAdjointCorrEstimator (ψf : ↥D.adjointDomain)
    (hLψf : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ) : Tendsto (fun T : ℝ ↦ T⁻¹ * variance
      (gkAdjointCorrEstimator D X f g ψf T) P_rep) atTop (𝓝 (2 * ‖hf.to_two.memLp.toLp f +
        D.adjGenApply ψf‖ ^ 2 * D.transportCoeff hdec hg hg / (K : ℝ))) := by
  let hf' := D.memLpZero_four_add_adjGenApply hf hLψf
  rw [gkAdjointCorrEstimator_eq, ← D.toLp_add_adjGenApply hf.to_two.memLp ψf hf'.to_two.memLp]
  exact tendsto_inv_mul_variance_gkEstimator hdec hrep hf' hg hG_L4 hchiG
/-- Asymptotic variance scaling of the combined control-variate Green–Kubo estimator. -/
theorem tendsto_inv_mul_variance_gkCombinedCorrEstimator (ψf : ↥D.adjointDomain)
    (hLψf : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ) (ψg : ↥D.generatorDomain)
    (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 2 μ) : Tendsto
    (fun T : ℝ ↦ T⁻¹ * variance (gkCombinedCorrEstimator D X f g ψf ψg T) P_rep) atTop (𝓝 (2 *
      ‖hf.to_two.memLp.toLp f + D.adjGenApply ψf‖ ^ 2 * D.transportCoeff hdec
        (D.memLpZero_add_genApply hg ψg) (D.memLpZero_add_genApply hg ψg) / (K : ℝ))) := by
  let hf' := D.memLpZero_four_add_adjGenApply hf hLψf
  rw [gkCombinedCorrEstimator_eq, ← D.toLp_add_adjGenApply hf.to_two.memLp ψf hf'.to_two.memLp]
  exact tendsto_inv_mul_variance_gkForwardCorrEstimator hdec hrep hf' hg hG_L4 hchiG ψg
    hψg_L4 hchiψg
end ControlVariateGKVariance

/-! ### 5. PINN residual loss bounds for control-variate variances -/

variable (D : StationaryItoDiffusion μ ℱ W P)

/-- Upper bound on the forward residual transport coefficient by the continuous PINN loss. -/
theorem transportCoeff_add_genApply_le_pinnContinuousLoss {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ)
    (ψg : ↥D.generatorDomain) : D.transportCoeff hdec (D.memLpZero_add_genApply hg ψg)
      (D.memLpZero_add_genApply hg ψg) ≤ (L / lam) * pinnContinuousLoss D g ψg := by
  refine (D.transportCoeff_self_le hdec (D.memLpZero_add_genApply hg ψg)).trans_eq ?_
  rw [D.toLp_add_genApply hg.memLp ψg _, add_comm, pinnContinuousLoss_eq_norm_sq D hg.memLp ψg]
/-- Identity equating the squared $L^2(\mu)$ adjoint residual norm to the adjoint PINN loss. -/
theorem norm_sq_add_adjGenApply_eq_pinnAdjointLoss {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (ψf : ↥D.adjointDomain) : ‖(D.memLpZero_add_adjGenApply_self hf ψf).memLp.toLp
      (fun x ↦ f x + D.adjGenApply ψf x)‖ ^ 2 = pinnAdjointLoss D f ψf := by
  rw [D.toLp_add_adjGenApply hf.memLp ψf _, add_comm, pinnAdjointLoss_eq_norm_sq D hf.memLp ψf]

end Papers.arxiv_2410_00278
end
end
