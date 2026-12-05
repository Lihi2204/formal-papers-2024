module

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2412_16831.Assumptions

/-!
# Reaction-Diffusion Pulse Persistence: Auxiliary Operator and Contraction Estimates

This module formalizes the auxiliary fixed-point problem, uniqueness of auxiliary solutions,
operator `t`, and the self-map and contraction estimates on closed Sobolev balls `B_ρ ⊂ H²(ℝᵈ)`
(`d = 2, 3`) from Sections 1 and 2 of Vitali Vougalter, *Persistence of pulses for certain
reaction-diffusion equations in dimensions two and three* (`arXiv:2412.16831`).

Given a background potential `σ₀`, unperturbed pulse `w₀`, and perturbation potential `σ₁`, the
nonlinear right-hand side of the perturbation equation
`L₀ u = a(1 - 3 w₀) v² - a v³ - ε σ₁ (w₀ + v)` splits into the remainder term
`pertRemainderRhs` (`a(1 - 3 w₀) v² - a v³ - ε σ₁ v`) and the leading linear forcing term
`-ε • leadingPertTerm` (`-ε σ₁ w₀`). Under `ker L₀ = {0}`, `L₀ u = pertRhs ... ε v` has a
unique solution `u = auxMap ... ε v := L₀⁻¹ (pertRhs ... ε v)`, whose fixed points are precisely
solutions of `SolvesPerturbationEq`. On `B_ρ`, `auxMap` satisfies explicit polynomial self-map
and Lipschitz contraction bounds `selfMapBound` and `contractionCoeff`, yielding `ContractingWith`
when `selfMapBound ... ≤ ρ` and `contractionCoeff ... < 1`.

## Main declarations

- **Perturbation forcing and remainder**: `Papers.arxiv_2412_16831.leadingPertTerm`,
  `Papers.arxiv_2412_16831.leadingPertTerm_ae`, `Papers.arxiv_2412_16831.norm_leadingPertTerm_le`,
  `Papers.arxiv_2412_16831.leadingPertTerm_ne_zero`, `Papers.arxiv_2412_16831.pertRemainderRhs`,
  `Papers.arxiv_2412_16831.pertRemainderRhs_ae`, `Papers.arxiv_2412_16831.norm_pertRemainderRhs_le`,
  `Papers.arxiv_2412_16831.pertRhs`, `Papers.arxiv_2412_16831.pertRhs_ae`,
  `Papers.arxiv_2412_16831.norm_pertRhs_le`, `Papers.arxiv_2412_16831.norm_pertRhs_sub_le`.
- **Auxiliary problem and operator `t`**: `Papers.arxiv_2412_16831.IsAuxSolution`,
  `Papers.arxiv_2412_16831.eq_of_isAuxSolution`, `Papers.arxiv_2412_16831.auxMap`,
  `isAuxSolution_auxMap`, `auxMap_eq_iff_isAuxSolution`,
  `eq_auxMap_iff_solvesPerturbationEq`, `auxMap_zero`,
  `Papers.arxiv_2412_16831.linearizedOpInv_leadingPertTerm_ne_zero`.
- **Self-map and contraction estimates**: `Papers.arxiv_2412_16831.selfMapBound`,
  `Papers.arxiv_2412_16831.contractionCoeff`, `Papers.arxiv_2412_16831.norm_auxMap_le`,
  `Papers.arxiv_2412_16831.norm_auxMap_le_of_mem_sobolevBall`,
  `auxMap_mem_sobolevBall`, `mapsTo_auxMap_sobolevBall`,
  `Papers.arxiv_2412_16831.norm_auxMap_sub_le`,
  `Papers.arxiv_2412_16831.norm_auxMap_sub_le_of_mem_sobolevBall`,
  `Papers.arxiv_2412_16831.contractingWith_auxMap_on_sobolevBall`.

## Source correspondence

Corresponds to Section 1 (`\label{aux}`, operator `t`) and Section 2 of
`main.tex` (`arXiv:2412.16831`):
- Eq. `\label{aux}` and uniqueness via `\label{hom}`: `Papers.arxiv_2412_16831.IsAuxSolution`,
  `Papers.arxiv_2412_16831.eq_of_isAuxSolution`, `Papers.arxiv_2412_16831.auxMap`,
  `Papers.arxiv_2412_16831.eq_auxMap_iff_solvesPerturbationEq`.
- Eq. `\label{ub1}`–`\label{ub5}`: `Papers.arxiv_2412_16831.pertRhs`,
  `Papers.arxiv_2412_16831.norm_pertRhs_le`, `Papers.arxiv_2412_16831.selfMapBound`,
  `norm_auxMap_le`, `norm_auxMap_le_of_mem_sobolevBall`,
  `auxMap_mem_sobolevBall`, `mapsTo_auxMap_sobolevBall`.
- Eq. `\label{aux1}`–`\label{u12n}` and `\label{ub6}`–`\label{ub9}`:
  `Papers.arxiv_2412_16831.norm_pertRhs_sub_le`, `Papers.arxiv_2412_16831.contractionCoeff`,
  `Papers.arxiv_2412_16831.norm_auxMap_sub_le`,
  `Papers.arxiv_2412_16831.norm_auxMap_sub_le_of_mem_sobolevBall`,
  `Papers.arxiv_2412_16831.contractingWith_auxMap_on_sobolevBall`.
- Eq. `\label{pert-}`, `\label{l}`, `\label{ln}`, `\label{rub}`–`\label{rem}`:
  `Papers.arxiv_2412_16831.leadingPertTerm`, `Papers.arxiv_2412_16831.norm_leadingPertTerm_le`,
  `Papers.arxiv_2412_16831.leadingPertTerm_ne_zero`, `Papers.arxiv_2412_16831.pertRemainderRhs`,
  `Papers.arxiv_2412_16831.norm_pertRemainderRhs_le`, `Papers.arxiv_2412_16831.auxMap_zero`,
  `Papers.arxiv_2412_16831.linearizedOpInv_leadingPertTerm_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16831

open MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction Topology

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem volume_restrict_top_eq (d : ℕ) :
    (volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d])) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem aeEq_of_aeEq_top {d : ℕ} {f g : ℝ^[d] → ℝ}
    (h : f =ᵐ[(volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))] g) :
    f =ᵐ[volume] g := by
  rwa [volume_restrict_top_eq] at h

/-! ### Leading Linear Forcing Term and Nonlinear Perturbation Right-Hand Side -/

section PerturbationRhs

variable {d : ℕ}

/-- The leading linear perturbation forcing term `σ₁ * w₀` in `L²(ℝᵈ)` for `d = 2, 3`. -/
def leadingPertTerm {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))) :=
  TauCeti.mulBoundedContLpCLM hσ₁.toZeroAtInfty.toBCF
    (TauCeti.LaplacianH2Space.toL2CLM (unperturbedPulseH2 hd hbg hw₀))

/-- Defining formula for `Papers.arxiv_2412_16831.leadingPertTerm`. -/
theorem leadingPertTerm_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    leadingPertTerm hd hbg hw₀ hσ₁ =
      TauCeti.mulBoundedContLpCLM hσ₁.toZeroAtInfty.toBCF
        (TauCeti.LaplacianH2Space.toL2CLM (unperturbedPulseH2 hd hbg hw₀)) := by rfl

/-- Almost everywhere on `ℝᵈ`, `leadingPertTerm` equals `x ↦ σ₁ x * w₀ x`. -/
theorem leadingPertTerm_ae {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    (leadingPertTerm hd hbg hw₀ hσ₁ : ℝ^[d] → ℝ) =ᵐ[volume] fun x ↦ σ₁ x * w₀ x := by
  rw [leadingPertTerm_def]
  have hmul := TauCeti.mulBoundedContLpCLM_ae hσ₁.toZeroAtInfty.toBCF
    (TauCeti.LaplacianH2Space.toL2CLM (unperturbedPulseH2 hd hbg hw₀))
  have hw := toL2CLM_unperturbedPulseH2_ae hd hbg hw₀
  filter_upwards [hmul, hw] with x hx hxw
  rw [hx, ZeroAtInftyContinuousMap.toBCF_apply, IsPerturbationPotential.toZeroAtInfty_apply, hxw]

/-- Uniform `L²` bound on `Papers.arxiv_2412_16831.leadingPertTerm`:
`‖σ₁ w₀‖_{L²} ≤ ‖σ₁‖_{∞} ‖w₀‖_{H²}`. -/
theorem norm_leadingPertTerm_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    ‖leadingPertTerm hd hbg hw₀ hσ₁‖ ≤
      ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
  rw [leadingPertTerm_def]
  calc
    ‖TauCeti.mulBoundedContLpCLM hσ₁.toZeroAtInfty.toBCF
        (TauCeti.LaplacianH2Space.toL2CLM (unperturbedPulseH2 hd hbg hw₀))‖
      ≤ ‖TauCeti.mulBoundedContLpCLM (E := ℝ^[d]) hσ₁.toZeroAtInfty.toBCF‖ *
          ‖TauCeti.LaplacianH2Space.toL2CLM (unperturbedPulseH2 hd hbg hw₀)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖hσ₁.toZeroAtInfty.toBCF‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ :=
        mul_le_mul (TauCeti.opNorm_mulBoundedContLpCLM_le hσ₁.toZeroAtInfty.toBCF)
          (TauCeti.LaplacianH2Space.norm_toL2CLM_le _) (norm_nonneg _) (norm_nonneg _)
    _ = ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
        rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]

/-- Since `σ₁ ≠ 0` is continuous and `w₀ > 0` everywhere, the leading linear forcing term
`Papers.arxiv_2412_16831.leadingPertTerm` is nonzero in `L²(ℝᵈ)`. -/
theorem leadingPertTerm_ne_zero {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    leadingPertTerm hd hbg hw₀ hσ₁ ≠ 0 := by
  intro hzero
  have hz : (leadingPertTerm hd hbg hw₀ hσ₁ : ℝ^[d] → ℝ) =ᵐ[volume] 0 := by
    rw [hzero]
    exact aeEq_of_aeEq_top (Lp.coeFn_zero ℝ 2 _)
  have hae : (fun x : ℝ^[d] ↦ σ₁ x * w₀ x) =ᵐ[volume] 0 :=
    (leadingPertTerm_ae hd hbg hw₀ hσ₁).symm.trans hz
  have hcont : Continuous fun x : ℝ^[d] ↦ σ₁ x * w₀ x :=
    hσ₁.contDiff.continuous.mul hw₀.contDiff.continuous
  have heq : (fun x : ℝ^[d] ↦ σ₁ x * w₀ x) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_zero).1 hae
  obtain ⟨x₀, hx₀⟩ := hσ₁.exists_ne_zero
  have hmul0 : σ₁ x₀ * w₀ x₀ = 0 := congrFun heq x₀
  exact hx₀ ((mul_eq_zero.mp hmul0).resolve_right (hw₀.pos x₀).ne')

private theorem norm_w0_toZeroAtInfty_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    ‖hw₀.toZeroAtInfty‖ ≤ sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
  rw [← sobolevEmbed_unperturbedPulseH2_eq hd hbg hw₀]
  exact norm_sobolevEmbed_le hd (unperturbedPulseH2 hd hbg hw₀)

/-- The remainder right-hand side `a(1 - 3 w₀) v² - a v³ - ε σ₁ v` in `L²(ℝᵈ)` for
`v ∈ H²(ℝᵈ)` (`d = 2, 3`). -/
def pertRemainderRhs {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))) :=
  TauCeti.mulBoundedContLpCLM
    (a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF) -
      a • ((sobolevEmbed hd v).toBCF ^ 2) -
      ε • hσ₁.toZeroAtInfty.toBCF)
    (TauCeti.LaplacianH2Space.toL2CLM v)

/-- Defining formula for `Papers.arxiv_2412_16831.pertRemainderRhs`. -/
theorem pertRemainderRhs_def {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    pertRemainderRhs hd hw₀ hσ₁ ε v =
      TauCeti.mulBoundedContLpCLM
        (a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF) -
          a • ((sobolevEmbed hd v).toBCF ^ 2) -
          ε • hσ₁.toZeroAtInfty.toBCF)
        (TauCeti.LaplacianH2Space.toL2CLM v) := by rfl

/-- Evaluating `Papers.arxiv_2412_16831.pertRemainderRhs` at `v = 0` gives `0`. -/
theorem pertRemainderRhs_zero {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) :
    pertRemainderRhs hd hw₀ hσ₁ ε 0 = 0 := by
  rw [pertRemainderRhs_def, map_zero (TauCeti.LaplacianH2Space.toL2CLM (E := ℝ^[d])), map_zero]

/-- Almost everywhere on `ℝᵈ`, `Papers.arxiv_2412_16831.pertRemainderRhs` equals
`x ↦ a * (1 - 3 * w₀ x) * (toL2CLM v x)² - a * (toL2CLM v x)³ - ε * σ₁ x * toL2CLM v x`. -/
theorem pertRemainderRhs_ae {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    (pertRemainderRhs hd hw₀ hσ₁ ε v : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ a * (1 - 3 * w₀ x) * (TauCeti.LaplacianH2Space.toL2CLM v x) ^ 2 -
        a * (TauCeti.LaplacianH2Space.toL2CLM v x) ^ 3 -
        ε * σ₁ x * TauCeti.LaplacianH2Space.toL2CLM v x := by
  rw [pertRemainderRhs_def]
  have hmul := TauCeti.mulBoundedContLpCLM_ae
    (a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF) -
      a • ((sobolevEmbed hd v).toBCF ^ 2) -
      ε • hσ₁.toZeroAtInfty.toBCF)
    (TauCeti.LaplacianH2Space.toL2CLM v)
  have hv := toL2CLM_ae_eq_sobolevEmbed hd v
  filter_upwards [hmul, hv] with x hx hxv
  rw [hx]
  simp only [sub_apply, smul_apply, mul_apply, one_apply, pow_apply,
    ZeroAtInftyContinuousMap.toBCF_apply, IsUnperturbedPulse.toZeroAtInfty_apply,
    IsPerturbationPotential.toZeroAtInfty_apply, smul_eq_mul, ← hxv]
  ring

/-- `L²` bound on the remainder right-hand side `Papers.arxiv_2412_16831.pertRemainderRhs` for
`v ∈ H²(ℝᵈ)`. -/
theorem norm_pertRemainderRhs_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    ‖pertRemainderRhs hd hw₀ hσ₁ ε v‖ ≤
      (a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * sobolevConst hd * ‖v‖ +
        a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 +
        |ε| * ‖hσ₁.toZeroAtInfty‖) * ‖v‖ := by
  have : Nonempty (ℝ^[d]) := ⟨0⟩
  let V : ℝ^[d] →ᵇ ℝ :=
    a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF) -
      a • ((sobolevEmbed hd v).toBCF ^ 2) -
      ε • hσ₁.toZeroAtInfty.toBCF
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  have h1w : ‖(1 : ℝ^[d] →ᵇ ℝ) - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖ ≤
      1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
    calc
      ‖(1 : ℝ^[d] →ᵇ ℝ) - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖
        ≤ ‖(1 : ℝ^[d] →ᵇ ℝ)‖ + ‖(3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖ := norm_sub_le _ _
      _ = 1 + 3 * ‖hw₀.toZeroAtInfty‖ := by
          rw [norm_one, norm_smul, Real.norm_of_nonneg (by norm_num),
            ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      _ ≤ 1 + 3 * (sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) := by
          gcongr
          exact norm_w0_toZeroAtInfty_le hd hbg hw₀
      _ = 1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖ := by ring
  have ht1 :
      ‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF)‖ ≤
        a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          sobolevConst hd * ‖v‖ := by
    calc
      ‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF)‖
        = a * ‖(1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ a * (‖(1 : ℝ^[d] →ᵇ ℝ) - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖ *
            ‖(sobolevEmbed hd v).toBCF‖) := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ a * ((1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (sobolevConst hd * ‖v‖)) := by
          gcongr
          rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact norm_sobolevEmbed_le hd v
      _ = a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            sobolevConst hd * ‖v‖ := by ring
  have ht2 : ‖a • ((sobolevEmbed hd v).toBCF ^ 2)‖ ≤ a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 := by
    calc
      ‖a • ((sobolevEmbed hd v).toBCF ^ 2)‖
        = a * ‖(sobolevEmbed hd v).toBCF ^ 2‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ a * ‖(sobolevEmbed hd v).toBCF‖ ^ 2 := by
          gcongr
          exact norm_pow_le _ 2
      _ ≤ a * (sobolevConst hd * ‖v‖) ^ 2 := by
          gcongr
          rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact norm_sobolevEmbed_le hd v
      _ = a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 := by ring
  have ht3 : ‖ε • hσ₁.toZeroAtInfty.toBCF‖ = |ε| * ‖hσ₁.toZeroAtInfty‖ := by
    rw [norm_smul, Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  have hV : ‖V‖ ≤
      a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * sobolevConst hd * ‖v‖ +
        a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 +
        |ε| * ‖hσ₁.toZeroAtInfty‖ := by
    calc
      ‖V‖ ≤ ‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF) -
              a • ((sobolevEmbed hd v).toBCF ^ 2)‖ + ‖ε • hσ₁.toZeroAtInfty.toBCF‖ :=
          norm_sub_le _ _
      _ ≤ (‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (sobolevEmbed hd v).toBCF)‖ +
            ‖a • ((sobolevEmbed hd v).toBCF ^ 2)‖) + ‖ε • hσ₁.toZeroAtInfty.toBCF‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ _ := by linarith [ht1, ht2, ht3]
  rw [pertRemainderRhs_def]
  calc
    ‖TauCeti.mulBoundedContLpCLM V (TauCeti.LaplacianH2Space.toL2CLM v)‖
      ≤ ‖TauCeti.mulBoundedContLpCLM (E := ℝ^[d]) V‖ *
          ‖TauCeti.LaplacianH2Space.toL2CLM v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖V‖ * ‖v‖ :=
        mul_le_mul (TauCeti.opNorm_mulBoundedContLpCLM_le V)
          (TauCeti.LaplacianH2Space.norm_toL2CLM_le v) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hV (norm_nonneg v)

/-- The full nonlinear perturbation right-hand side
`a(1 - 3 w₀) v² - a v³ - ε σ₁ (w₀ + v)` in `L²(ℝᵈ)` for `d = 2, 3`. -/
def pertRhs {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))) :=
  pertRemainderRhs hd hw₀ hσ₁ ε v - ε • leadingPertTerm hd hbg hw₀ hσ₁

/-- Defining formula for `Papers.arxiv_2412_16831.pertRhs`. -/
theorem pertRhs_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    pertRhs hd hbg hw₀ hσ₁ ε v =
      pertRemainderRhs hd hw₀ hσ₁ ε v - ε • leadingPertTerm hd hbg hw₀ hσ₁ := by rfl

/-- Evaluating `Papers.arxiv_2412_16831.pertRhs` at `v = 0` yields `-ε • leadingPertTerm`. -/
theorem pertRhs_zero {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ) :
    pertRhs hd hbg hw₀ hσ₁ ε 0 = -(ε • leadingPertTerm hd hbg hw₀ hσ₁) := by
  rw [pertRhs_def, pertRemainderRhs_zero, zero_sub]

/-- Subtracting two values of `Papers.arxiv_2412_16831.pertRhs` cancels the linear forcing term. -/
theorem pertRhs_sub {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v₁ v₂ : TauCeti.LaplacianH2Space (ℝ^[d])) :
    pertRhs hd hbg hw₀ hσ₁ ε v₁ - pertRhs hd hbg hw₀ hσ₁ ε v₂ =
      pertRemainderRhs hd hw₀ hσ₁ ε v₁ - pertRemainderRhs hd hw₀ hσ₁ ε v₂ := by
  rw [pertRhs_def, pertRhs_def, sub_sub_sub_cancel_right]

/-- Almost everywhere on `ℝᵈ`, `Papers.arxiv_2412_16831.pertRhs` equals
`x ↦ a * (1 - 3 * w₀ x) * (toL2CLM v x)² - a * (toL2CLM v x)³ - ε * σ₁ x * (w₀ x + toL2CLM v x)`. -/
theorem pertRhs_ae {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    (ε : ℝ) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    (pertRhs hd hbg hw₀ hσ₁ ε v : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ a * (1 - 3 * w₀ x) * (TauCeti.LaplacianH2Space.toL2CLM v x) ^ 2 -
        a * (TauCeti.LaplacianH2Space.toL2CLM v x) ^ 3 -
        ε * σ₁ x * (w₀ x + TauCeti.LaplacianH2Space.toL2CLM v x) := by
  rw [pertRhs_def]
  have hsub := aeEq_of_aeEq_top
    (Lp.coeFn_sub (pertRemainderRhs hd hw₀ hσ₁ ε v) (ε • leadingPertTerm hd hbg hw₀ hσ₁))
  have hsmul := aeEq_of_aeEq_top (Lp.coeFn_smul ε (leadingPertTerm hd hbg hw₀ hσ₁))
  filter_upwards [hsub, hsmul, pertRemainderRhs_ae hd hw₀ hσ₁ ε v,
    leadingPertTerm_ae hd hbg hw₀ hσ₁] with x hx1 hx2 hx3 hx4
  rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]
  ring

/-- `L²` bound on `Papers.arxiv_2412_16831.pertRhs` for `ε ≥ 0` and `v ∈ H²(ℝᵈ)`. -/
theorem norm_pertRhs_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    {ε : ℝ} (hε : 0 ≤ ε) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    ‖pertRhs hd hbg hw₀ hσ₁ ε v‖ ≤
      (a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * sobolevConst hd * ‖v‖ +
        a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 +
        ε * ‖hσ₁.toZeroAtInfty‖) * ‖v‖ +
      ε * ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
  rw [pertRhs_def]
  have h1 := norm_pertRemainderRhs_le hd hbg hw₀ hσ₁ ε v
  have h2 := norm_leadingPertTerm_le hd hbg hw₀ hσ₁
  rw [abs_of_nonneg hε] at h1
  calc
    ‖pertRemainderRhs hd hw₀ hσ₁ ε v - ε • leadingPertTerm hd hbg hw₀ hσ₁‖
      ≤ ‖pertRemainderRhs hd hw₀ hσ₁ ε v‖ + ‖ε • leadingPertTerm hd hbg hw₀ hσ₁‖ :=
        norm_sub_le _ _
    _ = ‖pertRemainderRhs hd hw₀ hσ₁ ε v‖ + ε * ‖leadingPertTerm hd hbg hw₀ hσ₁‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε]
    _ ≤ _ := by nlinarith

/-- Lipschitz-type `L²` difference estimate on `Papers.arxiv_2412_16831.pertRhs` for `ε ≥ 0` and
`v₁, v₂ ∈ H²(ℝᵈ)`. -/
theorem norm_pertRhs_sub_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    {ε : ℝ} (hε : 0 ≤ ε) (v₁ v₂ : TauCeti.LaplacianH2Space (ℝ^[d])) :
    ‖pertRhs hd hbg hw₀ hσ₁ ε v₁ - pertRhs hd hbg hw₀ hσ₁ ε v₂‖ ≤
      (a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          (‖v₁‖ + ‖v₂‖) +
        a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) +
        ε * ‖hσ₁.toZeroAtInfty‖) * ‖v₁ - v₂‖ := by
  have : Nonempty (ℝ^[d]) := ⟨0⟩
  let u₁ : ℝ^[d] →ᵇ ℝ := (sobolevEmbed hd v₁).toBCF
  let u₂ : ℝ^[d] →ᵇ ℝ := (sobolevEmbed hd v₂).toBCF
  let D : ℝ^[d] →ᵇ ℝ :=
    a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (u₁ + u₂)) -
      a • (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) -
      ε • hσ₁.toZeroAtInfty.toBCF
  have heq :
      pertRhs hd hbg hw₀ hσ₁ ε v₁ - pertRhs hd hbg hw₀ hσ₁ ε v₂ =
        TauCeti.mulBoundedContLpCLM D (TauCeti.LaplacianH2Space.toL2CLM (v₁ - v₂)) := by
    rw [pertRhs_sub]
    apply Lp.ext
    refine ae_restrict_of_ae ?_
    have hsub1 := aeEq_of_aeEq_top
      (Lp.coeFn_sub (pertRemainderRhs hd hw₀ hσ₁ ε v₁) (pertRemainderRhs hd hw₀ hσ₁ ε v₂))
    have hsub2 := aeEq_of_aeEq_top
      (Lp.coeFn_sub (TauCeti.LaplacianH2Space.toL2CLM v₁)
        (TauCeti.LaplacianH2Space.toL2CLM v₂))
    have hmul := TauCeti.mulBoundedContLpCLM_ae D (TauCeti.LaplacianH2Space.toL2CLM (v₁ - v₂))
    filter_upwards [hsub1, hsub2, hmul, pertRemainderRhs_ae hd hw₀ hσ₁ ε v₁,
      pertRemainderRhs_ae hd hw₀ hσ₁ ε v₂, toL2CLM_ae_eq_sobolevEmbed hd v₁,
      toL2CLM_ae_eq_sobolevEmbed hd v₂] with x hx1 hx2 hx3 hr1 hr2 hv1 hv2
    rw [hx1, Pi.sub_apply, hr1, hr2, hx3, map_sub, hx2, Pi.sub_apply, hv1, hv2]
    simp only [D, u₁, u₂, sub_apply, smul_apply, mul_apply, add_apply, one_apply, pow_apply,
      ZeroAtInftyContinuousMap.toBCF_apply, IsUnperturbedPulse.toZeroAtInfty_apply,
      IsPerturbationPotential.toZeroAtInfty_apply, smul_eq_mul]
    ring
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  have h1w : ‖(1 : ℝ^[d] →ᵇ ℝ) - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖ ≤
      1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
    calc
      ‖(1 : ℝ^[d] →ᵇ ℝ) - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖
        ≤ ‖(1 : ℝ^[d] →ᵇ ℝ)‖ + ‖(3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖ := norm_sub_le _ _
      _ = 1 + 3 * ‖hw₀.toZeroAtInfty‖ := by
          rw [norm_one, norm_smul, Real.norm_of_nonneg (by norm_num),
            ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      _ ≤ 1 + 3 * (sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) := by
          gcongr
          exact norm_w0_toZeroAtInfty_le hd hbg hw₀
      _ = 1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖ := by ring
  have hu1 : ‖u₁‖ ≤ sobolevConst hd * ‖v₁‖ := by
    change ‖(sobolevEmbed hd v₁).toBCF‖ ≤ _
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact norm_sobolevEmbed_le hd v₁
  have hu2 : ‖u₂‖ ≤ sobolevConst hd * ‖v₂‖ := by
    change ‖(sobolevEmbed hd v₂).toBCF‖ ≤ _
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact norm_sobolevEmbed_le hd v₂
  have ht1 :
      ‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (u₁ + u₂))‖ ≤
        a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          (‖v₁‖ + ‖v₂‖) := by
    calc
      ‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (u₁ + u₂))‖
        = a * ‖(1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (u₁ + u₂)‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ a * (‖(1 : ℝ^[d] →ᵇ ℝ) - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF‖ * ‖u₁ + u₂‖) := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ a * ((1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (‖u₁‖ + ‖u₂‖)) := by
          gcongr
          exact norm_add_le _ _
      _ ≤ a * ((1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (sobolevConst hd * ‖v₁‖ + sobolevConst hd * ‖v₂‖)) := by
          gcongr
      _ = a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (‖v₁‖ + ‖v₂‖) := by ring
  have ht2 :
      ‖a • (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖ ≤
        a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) := by
    have hpoly : ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ ≤ ‖u₁‖ ^ 2 + ‖u₁‖ * ‖u₂‖ + ‖u₂‖ ^ 2 := by
      calc
        ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖
          ≤ ‖u₁ ^ 2 + u₁ * u₂‖ + ‖u₂ ^ 2‖ := norm_add_le _ _
        _ ≤ (‖u₁ ^ 2‖ + ‖u₁ * u₂‖) + ‖u₂ ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (‖u₁‖ ^ 2 + ‖u₁‖ * ‖u₂‖) + ‖u₂‖ ^ 2 := by
            gcongr
            · exact norm_pow_le _ 2
            · exact norm_mul_le _ _
            · exact norm_pow_le _ 2
        _ = ‖u₁‖ ^ 2 + ‖u₁‖ * ‖u₂‖ + ‖u₂‖ ^ 2 := by ring
    calc
      ‖a • (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖
        = a * ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ := by rw [norm_smul, Real.norm_of_nonneg ha0]
      _ ≤ a * (‖u₁‖ ^ 2 + ‖u₁‖ * ‖u₂‖ + ‖u₂‖ ^ 2) := by gcongr
      _ ≤ a * ((sobolevConst hd * ‖v₁‖) ^ 2 +
            (sobolevConst hd * ‖v₁‖) * (sobolevConst hd * ‖v₂‖) +
            (sobolevConst hd * ‖v₂‖) ^ 2) := by gcongr
      _ = a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) := by ring
  have ht3 : ‖ε • hσ₁.toZeroAtInfty.toBCF‖ = ε * ‖hσ₁.toZeroAtInfty‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  have hD : ‖D‖ ≤
      a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          (‖v₁‖ + ‖v₂‖) +
        a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) +
        ε * ‖hσ₁.toZeroAtInfty‖ := by
    calc
      ‖D‖ ≤ ‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (u₁ + u₂)) -
              a • (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖ + ‖ε • hσ₁.toZeroAtInfty.toBCF‖ :=
          norm_sub_le _ _
      _ ≤ (‖a • ((1 - (3 : ℝ) • hw₀.toZeroAtInfty.toBCF) * (u₁ + u₂))‖ +
            ‖a • (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖) + ‖ε • hσ₁.toZeroAtInfty.toBCF‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ _ := by linarith [ht1, ht2, ht3]
  rw [heq]
  calc
    ‖TauCeti.mulBoundedContLpCLM D (TauCeti.LaplacianH2Space.toL2CLM (v₁ - v₂))‖
      ≤ ‖TauCeti.mulBoundedContLpCLM (E := ℝ^[d]) D‖ *
          ‖TauCeti.LaplacianH2Space.toL2CLM (v₁ - v₂)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖D‖ * ‖v₁ - v₂‖ :=
        mul_le_mul (TauCeti.opNorm_mulBoundedContLpCLM_le D)
          (TauCeti.LaplacianH2Space.norm_toL2CLM_le _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)

end PerturbationRhs

/-! ### Auxiliary Problem, Uniqueness, and Operator `t` -/

section AuxiliaryOperator

variable {d : ℕ}

/-- Auxiliary linear equation `L₀ u = pertRhs ... ε v` in `L²(ℝᵈ)` for a given
`v ∈ H²(ℝᵈ)` and unknown `u ∈ H²(ℝᵈ)`. -/
def IsAuxSolution {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v u : TauCeti.LaplacianH2Space (ℝ^[d])) : Prop :=
  linearizedOp hd hbg hw₀ u = pertRhs hd hbg hw₀ hσ₁ ε v

/-- Defining equivalence for `Papers.arxiv_2412_16831.IsAuxSolution`. -/
theorem isAuxSolution_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    IsAuxSolution hd hbg hw₀ hσ₁ ε v u ↔
      linearizedOp hd hbg hw₀ u = pertRhs hd hbg hw₀ hσ₁ ε v := Iff.rfl

/-- Pointwise almost-everywhere characterization of `Papers.arxiv_2412_16831.IsAuxSolution`. -/
theorem isAuxSolution_iff_ae {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    IsAuxSolution hd hbg hw₀ hσ₁ ε v u ↔
      ∀ᵐ x ∂volume,
        linearizedOp hd hbg hw₀ u x =
          a * (1 - 3 * w₀ x) * (TauCeti.LaplacianH2Space.toL2CLM v x) ^ 2 -
            a * (TauCeti.LaplacianH2Space.toL2CLM v x) ^ 3 -
            ε * σ₁ x * (w₀ x + TauCeti.LaplacianH2Space.toL2CLM v x) := by
  rw [isAuxSolution_def]
  constructor
  · intro h
    have hae : (linearizedOp hd hbg hw₀ u : ℝ^[d] → ℝ) =ᵐ[volume]
        (pertRhs hd hbg hw₀ hσ₁ ε v : ℝ^[d] → ℝ) := aeEq_of_aeEq_top (by rw [h])
    exact hae.trans (pertRhs_ae hd hbg hw₀ hσ₁ ε v)
  · intro h
    apply Lp.ext
    refine ae_restrict_of_ae ?_
    exact Filter.EventuallyEq.trans h (pertRhs_ae hd hbg hw₀ hσ₁ ε v).symm

/-- **Uniqueness of auxiliary solutions.** When `ker L₀ = {0}`, any two solutions `u₁, u₂` of
the auxiliary problem for the same `v ∈ H²(ℝᵈ)` coincide, because their difference `ξ = u₁ - u₂`
solves the homogeneous equation `L₀ ξ = 0`. -/
theorem eq_of_isAuxSolution {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε : ℝ}
    {v u₁ u₂ : TauCeti.LaplacianH2Space (ℝ^[d])}
    (hu₁ : IsAuxSolution hd hbg hw₀ hσ₁ ε v u₁)
    (hu₂ : IsAuxSolution hd hbg hw₀ hσ₁ ε v u₂) : u₁ = u₂ := by
  rw [isAuxSolution_def] at hu₁ hu₂
  have hhom : linearizedOp hd hbg hw₀ (u₁ - u₂) = 0 := by
    rw [map_sub, hu₁, hu₂, sub_self]
  have hmem : u₁ - u₂ ∈ LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap :=
    LinearMap.mem_ker.mpr hhom
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- The fixed-point operator `t : H²(ℝᵈ) → H²(ℝᵈ)` defined by `t(v) := L₀⁻¹ (pertRhs ... ε v)`
under the trivial-kernel assumption `ker L₀ = {0}`. -/
def auxMap {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v : TauCeti.LaplacianH2Space (ℝ^[d])) : TauCeti.LaplacianH2Space (ℝ^[d]) :=
  linearizedOpInv hd hbg hw₀ hker (pertRhs hd hbg hw₀ hσ₁ ε v)

/-- Defining formula for `Papers.arxiv_2412_16831.auxMap`. -/
theorem auxMap_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    auxMap hd hbg hw₀ hker hσ₁ ε v =
      linearizedOpInv hd hbg hw₀ hker (pertRhs hd hbg hw₀ hσ₁ ε v) := by rfl

/-- `Papers.arxiv_2412_16831.auxMap` solves the auxiliary problem for `v`. -/
theorem isAuxSolution_auxMap {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    IsAuxSolution hd hbg hw₀ hσ₁ ε v (auxMap hd hbg hw₀ hker hσ₁ ε v) := by
  rw [isAuxSolution_def, auxMap_def, linearizedOp_linearizedOpInv]

/-- `u = auxMap ... v` if and only if `u` solves the auxiliary problem for `v`. -/
theorem auxMap_eq_iff_isAuxSolution {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (v u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    auxMap hd hbg hw₀ hker hσ₁ ε v = u ↔ IsAuxSolution hd hbg hw₀ hσ₁ ε v u := by
  constructor
  · rintro rfl
    exact isAuxSolution_auxMap hd hbg hw₀ hker hσ₁ ε v
  · intro hu
    exact eq_of_isAuxSolution hd hbg hw₀ hker hσ₁
      (isAuxSolution_auxMap hd hbg hw₀ hker hσ₁ ε v) hu

/-- **Fixed-point equivalence**: `wp` is a fixed point of `Papers.arxiv_2412_16831.auxMap` if and
only if `wp` solves the perturbation equation `Papers.arxiv_2412_16831.SolvesPerturbationEq`. -/
theorem eq_auxMap_iff_solvesPerturbationEq {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ)
    (wp : TauCeti.LaplacianH2Space (ℝ^[d])) :
    auxMap hd hbg hw₀ hker hσ₁ ε wp = wp ↔ SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp := by
  rw [auxMap_eq_iff_isAuxSolution, isAuxSolution_iff_ae, solvesPerturbationEq_def]

/-- Evaluating `Papers.arxiv_2412_16831.auxMap` at `0` recovers `-ε • L₀⁻¹ (σ₁ w₀)`. -/
theorem auxMap_zero {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε : ℝ) :
    auxMap hd hbg hw₀ hker hσ₁ ε 0 =
      -ε • linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁) := by
  rw [auxMap_def, pertRhs_zero, map_neg, map_smul, neg_smul]

/-- The leading linear term `L₀⁻¹ (σ₁ w₀)` is nonzero in `H²(ℝᵈ)`. -/
theorem linearizedOpInv_leadingPertTerm_ne_zero {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁) ≠ 0 := by
  intro hzero
  have h := congrArg (linearizedOp hd hbg hw₀) hzero
  rw [linearizedOp_linearizedOpInv, map_zero] at h
  exact leadingPertTerm_ne_zero hd hbg hw₀ hσ₁ h

end AuxiliaryOperator

/-! ### Self-Map and Contraction Estimates on Closed Sobolev Balls -/

section ContractionEstimates

variable {d : ℕ}

/-- Quantitative self-map upper bound for `‖auxMap ... ε v‖` on the closed ball `B_ρ`:
`‖L₀⁻¹‖ * (a c_e (1 + 3 c_e ‖w₀‖) ρ² + a c_e² ρ³ + ε ‖σ₁‖ (ρ + ‖w₀‖))`. -/
def selfMapBound {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε ρ : ℝ) : ℝ :=
  ‖linearizedOpInv hd hbg hw₀ hker‖ *
    (a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * ρ ^ 2 +
      a * (sobolevConst hd) ^ 2 * ρ ^ 3 +
      ε * ‖hσ₁.toZeroAtInfty‖ * (ρ + ‖unperturbedPulseH2 hd hbg hw₀‖))

/-- Defining formula for `Papers.arxiv_2412_16831.selfMapBound`. -/
theorem selfMapBound_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε ρ : ℝ) :
    selfMapBound hd hbg hw₀ hker hσ₁ ε ρ =
      ‖linearizedOpInv hd hbg hw₀ hker‖ *
        (a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            ρ ^ 2 +
          a * (sobolevConst hd) ^ 2 * ρ ^ 3 +
          ε * ‖hσ₁.toZeroAtInfty‖ * (ρ + ‖unperturbedPulseH2 hd hbg hw₀‖)) := by rfl

/-- Nonnegativity of `Papers.arxiv_2412_16831.selfMapBound` when `0 ≤ ε` and `0 ≤ ρ`. -/
theorem selfMapBound_nonneg {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    0 ≤ selfMapBound hd hbg hw₀ hker hσ₁ ε ρ := by
  rw [selfMapBound_def]
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  positivity

/-- Lipschitz contraction factor for `Papers.arxiv_2412_16831.auxMap` on the closed ball `B_ρ`:
`‖L₀⁻¹‖ * (2 a c_e (1 + 3 c_e ‖w₀‖) ρ + 3 a c_e² ρ² + ε ‖σ₁‖)`. -/
def contractionCoeff {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε ρ : ℝ) : ℝ :=
  ‖linearizedOpInv hd hbg hw₀ hker‖ *
    (2 * a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * ρ +
      3 * a * (sobolevConst hd) ^ 2 * ρ ^ 2 +
      ε * ‖hσ₁.toZeroAtInfty‖)

/-- Defining formula for `Papers.arxiv_2412_16831.contractionCoeff`. -/
theorem contractionCoeff_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) (ε ρ : ℝ) :
    contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ =
      ‖linearizedOpInv hd hbg hw₀ hker‖ *
        (2 * a * sobolevConst hd *
            (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * ρ +
          3 * a * (sobolevConst hd) ^ 2 * ρ ^ 2 +
          ε * ‖hσ₁.toZeroAtInfty‖) := by rfl

/-- Nonnegativity of `Papers.arxiv_2412_16831.contractionCoeff` when `0 ≤ ε` and `0 ≤ ρ`. -/
theorem contractionCoeff_nonneg {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    0 ≤ contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ := by
  rw [contractionCoeff_def]
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  positivity

/-- General `H²` norm bound on `Papers.arxiv_2412_16831.auxMap hd hbg hw₀ hker hσ₁ ε v` for `ε ≥ 0`
and `v ∈ H²(ℝᵈ)`. -/
theorem norm_auxMap_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε : ℝ}
    (hε : 0 ≤ ε) (v : TauCeti.LaplacianH2Space (ℝ^[d])) :
    ‖auxMap hd hbg hw₀ hker hσ₁ ε v‖ ≤
      ‖linearizedOpInv hd hbg hw₀ hker‖ *
        ((a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            sobolevConst hd * ‖v‖ +
          a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 +
          ε * ‖hσ₁.toZeroAtInfty‖) * ‖v‖ +
         ε * ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖) := by
  rw [auxMap_def]
  calc
    ‖linearizedOpInv hd hbg hw₀ hker (pertRhs hd hbg hw₀ hσ₁ ε v)‖
      ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ * ‖pertRhs hd hbg hw₀ hσ₁ ε v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (norm_pertRhs_le hd hbg hw₀ hσ₁ hε v) (norm_nonneg _)

/-- Self-map norm bound on `B_ρ`: for `v ∈ sobolevBall ρ` and `ε ≥ 0`,
`‖auxMap ... ε v‖ ≤ selfMapBound ... ε ρ`. -/
theorem norm_auxMap_le_of_mem_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) {v : TauCeti.LaplacianH2Space (ℝ^[d])} (hv : v ∈ sobolevBall ρ) :
    ‖auxMap hd hbg hw₀ hker hσ₁ ε v‖ ≤ selfMapBound hd hbg hw₀ hker hσ₁ ε ρ := by
  have hv_le : ‖v‖ ≤ ρ := mem_sobolevBall_iff.mp hv
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  have hw0 : 0 ≤ ‖unperturbedPulseH2 hd hbg hw₀‖ := norm_nonneg _
  have hσ0 : 0 ≤ ‖hσ₁.toZeroAtInfty‖ := norm_nonneg _
  have hL0 : 0 ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ := norm_nonneg _
  have hnorm := norm_auxMap_le hd hbg hw₀ hker hσ₁ hε v
  have hinner :
      (a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          sobolevConst hd * ‖v‖ +
        a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 +
        ε * ‖hσ₁.toZeroAtInfty‖) * ‖v‖ +
       ε * ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ ≤
      a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          ρ ^ 2 +
        a * (sobolevConst hd) ^ 2 * ρ ^ 3 +
        ε * ‖hσ₁.toZeroAtInfty‖ * (ρ + ‖unperturbedPulseH2 hd hbg hw₀‖) := by
    have hsq : ‖v‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hv0 hv_le 2
    have hcub : ‖v‖ ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ hv0 hv_le 3
    have hrew1 :
        (a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            sobolevConst hd * ‖v‖ +
          a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 2 +
          ε * ‖hσ₁.toZeroAtInfty‖) * ‖v‖ +
         ε * ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ =
        a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            ‖v‖ ^ 2 +
          a * (sobolevConst hd) ^ 2 * ‖v‖ ^ 3 +
          ε * ‖hσ₁.toZeroAtInfty‖ * (‖v‖ + ‖unperturbedPulseH2 hd hbg hw₀‖) := by ring
    rw [hrew1]
    gcongr
  rw [selfMapBound_def]
  exact hnorm.trans (mul_le_mul_of_nonneg_left hinner hL0)

/-- Self-map membership: if `0 ≤ ε` and `selfMapBound ... ε ρ ≤ ρ`, then `auxMap` maps any
`v ∈ sobolevBall ρ` into `sobolevBall ρ`. -/
theorem auxMap_mem_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hbound : selfMapBound hd hbg hw₀ hker hσ₁ ε ρ ≤ ρ)
    {v : TauCeti.LaplacianH2Space (ℝ^[d])} (hv : v ∈ sobolevBall ρ) :
    auxMap hd hbg hw₀ hker hσ₁ ε v ∈ sobolevBall ρ := by
  rw [mem_sobolevBall_iff]
  exact (norm_auxMap_le_of_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε hv).trans hbound

/-- Forward invariance of `sobolevBall ρ` under `auxMap` whenever `0 ≤ ε` and
`selfMapBound ... ε ρ ≤ ρ`. -/
theorem mapsTo_auxMap_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hbound : selfMapBound hd hbg hw₀ hker hσ₁ ε ρ ≤ ρ) :
    Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ) :=
  fun _ hv ↦ auxMap_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε hbound hv

/-- General `H²` difference bound on `Papers.arxiv_2412_16831.auxMap` for `ε ≥ 0` and
`v₁, v₂ ∈ H²(ℝᵈ)`. -/
theorem norm_auxMap_sub_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε : ℝ}
    (hε : 0 ≤ ε) (v₁ v₂ : TauCeti.LaplacianH2Space (ℝ^[d])) :
    ‖auxMap hd hbg hw₀ hker hσ₁ ε v₁ - auxMap hd hbg hw₀ hker hσ₁ ε v₂‖ ≤
      ‖linearizedOpInv hd hbg hw₀ hker‖ *
        (a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (‖v₁‖ + ‖v₂‖) +
          a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) +
          ε * ‖hσ₁.toZeroAtInfty‖) * ‖v₁ - v₂‖ := by
  rw [auxMap_def, auxMap_def, ← map_sub]
  calc
    ‖linearizedOpInv hd hbg hw₀ hker
        (pertRhs hd hbg hw₀ hσ₁ ε v₁ - pertRhs hd hbg hw₀ hσ₁ ε v₂)‖
      ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ *
          ‖pertRhs hd hbg hw₀ hσ₁ ε v₁ - pertRhs hd hbg hw₀ hσ₁ ε v₂‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ *
          ((a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
              (‖v₁‖ + ‖v₂‖) +
            a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) +
            ε * ‖hσ₁.toZeroAtInfty‖) * ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left (norm_pertRhs_sub_le hd hbg hw₀ hσ₁ hε v₁ v₂) (norm_nonneg _)
    _ = _ := by ring

/-- Contraction estimate on `B_ρ`: for `ε ≥ 0` and `v₁, v₂ ∈ sobolevBall ρ`,
`‖auxMap ... ε v₁ - auxMap ... ε v₂‖ ≤ contractionCoeff ... ε ρ * ‖v₁ - v₂‖`. -/
theorem norm_auxMap_sub_le_of_mem_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) {v₁ v₂ : TauCeti.LaplacianH2Space (ℝ^[d])}
    (hv₁ : v₁ ∈ sobolevBall ρ) (hv₂ : v₂ ∈ sobolevBall ρ) :
    ‖auxMap hd hbg hw₀ hker hσ₁ ε v₁ - auxMap hd hbg hw₀ hker hσ₁ ε v₂‖ ≤
      contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ * ‖v₁ - v₂‖ := by
  have hv₁_le : ‖v₁‖ ≤ ρ := mem_sobolevBall_iff.mp hv₁
  have hv₂_le : ‖v₂‖ ≤ ρ := mem_sobolevBall_iff.mp hv₂
  have hv₁0 : 0 ≤ ‖v₁‖ := norm_nonneg v₁
  have hv₂0 : 0 ≤ ‖v₂‖ := norm_nonneg v₂
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  have hw0 : 0 ≤ ‖unperturbedPulseH2 hd hbg hw₀‖ := norm_nonneg _
  have hL0 : 0 ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ := norm_nonneg _
  have hdiff0 : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
  have hnorm := norm_auxMap_sub_le hd hbg hw₀ hker hσ₁ hε v₁ v₂
  have hsum : ‖v₁‖ + ‖v₂‖ ≤ 2 * ρ := by linarith
  have hquad : ‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2 ≤ 3 * ρ ^ 2 := by
    have h1 : ‖v₁‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hv₁0 hv₁_le 2
    have h2 : ‖v₁‖ * ‖v₂‖ ≤ ρ ^ 2 := by
      calc
        ‖v₁‖ * ‖v₂‖ ≤ ρ * ρ := mul_le_mul hv₁_le hv₂_le hv₂0 (hv₁0.trans hv₁_le)
        _ = ρ ^ 2 := (sq ρ).symm
    have h3 : ‖v₂‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hv₂0 hv₂_le 2
    linarith
  have hinner :
      a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
          (‖v₁‖ + ‖v₂‖) +
        a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) +
        ε * ‖hσ₁.toZeroAtInfty‖ ≤
      2 * a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * ρ +
        3 * a * (sobolevConst hd) ^ 2 * ρ ^ 2 +
        ε * ‖hσ₁.toZeroAtInfty‖ := by
    have hlin :
        a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (‖v₁‖ + ‖v₂‖) ≤
          2 * a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            ρ := by
      have hpos : 0 ≤ a * sobolevConst hd *
          (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) := by positivity
      calc
        a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            (‖v₁‖ + ‖v₂‖)
          ≤ a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
              (2 * ρ) := mul_le_mul_of_nonneg_left hsum hpos
        _ = 2 * a * sobolevConst hd *
              (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) * ρ := by ring
    have hq :
        a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) ≤
          3 * a * (sobolevConst hd) ^ 2 * ρ ^ 2 := by
      have hpos : 0 ≤ a * (sobolevConst hd) ^ 2 := by positivity
      calc
        a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2)
          ≤ a * (sobolevConst hd) ^ 2 * (3 * ρ ^ 2) := mul_le_mul_of_nonneg_left hquad hpos
        _ = 3 * a * (sobolevConst hd) ^ 2 * ρ ^ 2 := by ring
    linarith
  rw [contractionCoeff_def]
  calc
    ‖auxMap hd hbg hw₀ hker hσ₁ ε v₁ - auxMap hd hbg hw₀ hker hσ₁ ε v₂‖
      ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ *
          (a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
              (‖v₁‖ + ‖v₂‖) +
            a * (sobolevConst hd) ^ 2 * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) +
            ε * ‖hσ₁.toZeroAtInfty‖) * ‖v₁ - v₂‖ := hnorm
    _ ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ *
          (2 * a * sobolevConst hd * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
              ρ +
            3 * a * (sobolevConst hd) ^ 2 * ρ ^ 2 +
            ε * ‖hσ₁.toZeroAtInfty‖) * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hL0) hdiff0

/-- **Contraction property on `B_ρ`**: when `0 ≤ ε`, `0 ≤ ρ`, `auxMap` maps `sobolevBall ρ`
into `sobolevBall ρ`, and `contractionCoeff ... ε ρ < 1`, the restriction of `auxMap` to
`sobolevBall ρ` is `ContractingWith` constant `contractionCoeff ... ε ρ`. -/
theorem contractingWith_auxMap_on_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    ContractingWith
      ⟨contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ,
        contractionCoeff_nonneg hd hbg hw₀ hker hσ₁ hε hρ⟩
      (hmaps.restrict _ _ _) := by
  refine ⟨hk, lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ ?_⟩
  change dist (auxMap hd hbg hw₀ hker hσ₁ ε v₁.1) (auxMap hd hbg hw₀ hker hσ₁ ε v₂.1) ≤
    contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ * dist v₁.1 v₂.1
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_auxMap_sub_le_of_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε v₁.2 v₂.2

end ContractionEstimates

end Papers.arxiv_2412_16831

end
