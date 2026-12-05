module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00990.Defs
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder Regularity and Electric-Field Bounds

This module establishes the equivalence between weak formulations, weak maximum principle,
`H¹(0, 1)` energy estimate, electric-field regularity, and `C^{1/2}[0, 1]` and `C^{1, 1/2}[0, 1]`
Hölder regularity of interior subsonic steady-state solutions for the unipolar isothermal
semiconductor Euler–Poisson equations with sonic boundary conditions from Sections 1 and 2 of
Siying Li, Ming Mei, Kaijun Zhang, and Guojing Zhang, `arXiv:2409.00990v1`, proved in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.isTransformedWeakSolution`: equivalence
  from an interior subsonic weak solution `ρ` to a weak solution `w = F(ρ)` of the transformed
  stationary problem.
* `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.le_dopingUpper`,
  `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.transformedPotential_bounds`,
  `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.energy_estimate`: weak maximum principle
  `1 ≤ ρ ≤ b̄`, transformed potential bounds `1 / 2 ≤ w ≤ F(b̄)`, and `H¹₀(0, 1)` energy estimate.
* `Papers.«arxiv-2409.00990».existsUnique_sonicSubsonicPair_of_solution`,
  `Papers.«arxiv-2409.00990».electricFieldFun`,
  `Papers.«arxiv-2409.00990».contDiffOn_transformedPotential`,
  `Papers.«arxiv-2409.00990».holderOnWith_density`,
  `Papers.«arxiv-2409.00990».holderOnWith_derivWithin_transformedPotential`: unique electric field
  `E ∈ H¹(0, 1)` with Lipschitz representative on `[0, 1]`, `C¹[0, 1]` regularity of `w` and
  `(ρ - 1)²`, and `C^{1/2}[0, 1]` / `C^{1, 1/2}[0, 1]` Hölder regularity of `ρ` and `w`.

## Source correspondence

* Section 1 (`\label{def1}`, `\eqref{eq6}`–`\eqref{eq10}`):
  `existsUnique_transformedPotential_sobolev`,
  `IsInteriorSubsonicSolution.isTransformedWeakSolution`,
  `IsTransformedWeakSolution.isInteriorSubsonicSolution`,
  `IsSonicSubsonicPair.isInteriorSubsonicSolution`,
  `existsUnique_sonicSubsonicPair_of_solution`.
* Section 2, Step 1 (`\eqref{eq13}`–`\eqref{eq16}`):
  `IsInteriorSubsonicSolution.le_dopingUpper`,
  `IsInteriorSubsonicSolution.bounds`,
  `IsInteriorSubsonicSolution.transformedPotential_bounds`,
  `IsInteriorSubsonicSolution.energy_estimate`.
* Section 2, Step 2 (`\eqref{eq11}`, `\eqref{eq17}`):
  `electricFieldFun`, `electricFieldFun_sub_eq_integral`, `lipschitzOnWith_electricFieldFun`,
  `contDiffOn_transformedPotential`, `contDiffOn_sq_sub_one`, `density_sub_sq_le_abs_sq_sub_one`,
  `holderOnWith_density`, `exists_holderSpace_density`,
  `holderOnWith_derivWithin_transformedPotential`,
  `exists_holderSpace_derivWithin_transformedPotential`.
-/

public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2409_00990

/-! ### 1. Equivalence Between Weak Formulations -/

private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

local instance instIsFiniteMeasureIooHolder {a d : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private theorem nnnorm_deriv_potentialPsiExt_sub_half_le_one (t : ℝ) :
    ‖deriv (fun σ : ℝ ↦ potentialPsiExt σ - 1 / 2) t‖₊ ≤ 1 := by
  have hd : HasDerivAt (fun σ : ℝ ↦ potentialPsiExt σ - 1 / 2) (potentialPsiDerivExt t) t := by
    simpa using (hasDerivAt_potentialPsiExt t).sub_const (1 / 2)
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, hd.deriv, Real.norm_eq_abs,
    abs_of_pos (potentialPsiDerivExt_pos t)]
  exact potentialPsiDerivExt_le_one t

/-- If `S ∈ H¹₀(0, 1)` represents `(ρ - 1)²` on `[0, 1]` for a profile `ρ ≥ 1`, then there is a
unique `W ∈ H¹₀(0, 1)` representing `transformedPotential ρ - 1 / 2` on `[0, 1]`, and its weak
gradient equals `((ρ + 1) / (2 ρ³)) S_x` almost everywhere on `(0, 1)`. -/
theorem existsUnique_transformedPotential_sobolev {ρ : ℝ → ℝ}
    (hρ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x)
    {S : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hS0 : S ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hSrep : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩) :
    ∃! W : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      W ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
      (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
        transformedPotential ρ x - 1 / 2 =
          TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩) ∧
      (TauCeti.W1p.gradient W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x := by
  let F : ℝ → ℝ := fun σ ↦ potentialPsiExt σ - 1 / 2
  have hF_cd : ContDiff ℝ 1 F := contDiff_potentialPsiExt.sub contDiff_const
  have hF0 : F 0 = 0 := by simp [F]
  let W : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.contDiffComp two_ne_top hF_cd nnnorm_deriv_potentialPsiExt_sub_half_le_one hF0 S
  have hS_ae : (TauCeti.W1p.value S : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x - 1) ^ 2 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one S,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, projIcc_of_mem zero_le_one hxicc, ← hSrep x hxicc]
  have hW_val_ae : (TauCeti.W1p.value W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ transformedPotential ρ x - 1 / 2 := by
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top hF_cd
      nnnorm_deriv_potentialPsiExt_sub_half_le_one hF0 S, hS_ae,
      ae_restrict_mem measurableSet_Ioo] with x hval hSx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hval, hSx]
    dsimp [F]
    rw [potentialPsiExt_sq_sub_one (hρ1 x hxicc), transformedPotential_apply]
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := by
    let g : ℝ → ℝ := fun x ↦ 1 + Real.sqrt
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one S (projIcc 0 1 zero_le_one x))
    have hg : Continuous g :=
      continuous_const.add <| Real.continuous_sqrt.comp <|
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one S).continuous.comp continuous_projIcc
    refine hg.continuousOn.congr fun x hx ↦ ?_
    dsimp [g]
    rw [projIcc_of_mem zero_le_one hx, ← hSrep x hx, Real.sqrt_sq (sub_nonneg.2 (hρ1 x hx))]
    ring
  have hw_cont : ContinuousOn (fun x ↦ transformedPotential ρ x - 1 / 2) (Icc (0 : ℝ) 1) := by
    have hcomp : ContinuousOn (transformedPotential ρ) (Icc (0 : ℝ) 1) := by
      rw [transformedPotential_def]
      exact continuousOn_potentialF.comp hρ_cont fun x hx ↦ hρ1 x hx
    exact hcomp.sub continuousOn_const
  let wMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ transformedPotential ρ t.1 - 1 / 2,
    hw_cont.domRestrict⟩
  have hW_rep_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one W = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one W wMap).2
    filter_upwards [hW_val_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [projIcc_of_mem zero_le_one hxicc]
    exact hx
  have hWrep : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      transformedPotential ρ x - 1 / 2 =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩ := by
    intro x hx
    rw [hW_rep_eq]
    rfl
  have hStrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hS0
  rw [TauCeti.W1p.intervalTraceL_apply] at hStrace
  have hρ0_eq : ρ 0 = 1 := by
    have h0 : (ρ 0 - 1) ^ 2 = 0 := by
      rw [hSrep 0 (left_mem_Icc.2 zero_le_one)]
      exact congrArg Prod.fst hStrace
    nlinarith [sq_eq_zero_iff.mp h0]
  have hρ1_eq : ρ 1 = 1 := by
    have h1 : (ρ 1 - 1) ^ 2 = 0 := by
      rw [hSrep 1 (right_mem_Icc.2 zero_le_one)]
      exact congrArg Prod.snd hStrace
    nlinarith [sq_eq_zero_iff.mp h1]
  have hW0 : W ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero two_ne_top zero_lt_one]
    rw [TauCeti.W1p.intervalTraceL_apply]
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
    · rw [← hWrep 0 (left_mem_Icc.2 zero_le_one), transformedPotential_apply, hρ0_eq,
        potentialF_one, sub_self]
    · rw [← hWrep 1 (right_mem_Icc.2 zero_le_one), transformedPotential_apply, hρ1_eq,
        potentialF_one, sub_self]
  have hWgrad : (TauCeti.W1p.gradient W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae two_ne_top hF_cd
      nnnorm_deriv_potentialPsiExt_sub_half_le_one hF0 S, hS_ae,
      ae_restrict_mem measurableSet_Ioo] with x hg hSx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    have hd : deriv F ((ρ x - 1) ^ 2) = potentialPsiDerivExt ((ρ x - 1) ^ 2) := by
      exact ((hasDerivAt_potentialPsiExt _).sub_const (1 / 2)).deriv
    rw [hg, hSx, hd, potentialPsiDerivExt_sq_sub_one (hρ1 x hxicc), smul_eq_mul]
  refine ⟨W, ⟨hW0, hWrep, hWgrad⟩, ?_⟩
  rintro W' ⟨_, hW'rep, _⟩
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext ⟨x, hx⟩
  rw [← hW'rep x hx, ← hWrep x hx]

/-- Every interior subsonic weak solution `ρ` induces a weak solution `w = F(ρ)` of the transformed
stationary boundary value problem on `(0, 1)`. -/
theorem IsInteriorSubsonicSolution.isTransformedWeakSolution {τ : ℝ} {b ρ : ℝ → ℝ}
    (h : IsInteriorSubsonicSolution τ b ρ) :
    IsTransformedWeakSolution τ b (transformedPotential ρ) := by
  obtain ⟨hρ1, h0, h1, S, hS0, hSrep, hweak⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp h
  obtain ⟨W, ⟨hW0, hWrep, hWgrad⟩, -⟩ := existsUnique_transformedPotential_sobolev hρ1 hS0 hSrep
  rw [isTransformedWeakSolution_def]
  refine ⟨fun x hx ↦ by rw [transformedPotential_apply]; exact half_le_potentialF (hρ1 x hx),
    ?_, ?_, W, hW0, hWrep, ?_⟩
  · simp [h0]
  · simp [h1]
  · intro φ hφ
    have hinv_eq : ∀ x ∈ Icc (0 : ℝ) 1, potentialInv (transformedPotential ρ x) = ρ x := by
      intro x hx
      rw [transformedPotential_apply, potentialInv_potentialF (hρ1 x hx)]
    have hcongr1 : (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (transformedPotential ρ x))) *
          TauCeti.W1p.gradient φ x) =
        ∫ x in Ioo (0 : ℝ) 1,
          ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
            TauCeti.W1p.gradient φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hWgrad, ae_restrict_mem measurableSet_Ioo] with x hgx hmem
      rw [hgx, hinv_eq x (Ioo_subset_Icc_self hmem)]
    have hcongr2 : (∫ x in Ioo (0 : ℝ) 1,
        (potentialInv (transformedPotential ρ x) - b x) * TauCeti.W1p.value φ x) =
        ∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hmem
      rw [hinv_eq x (Ioo_subset_Icc_self hmem)]
    rw [hcongr1, hcongr2]
    exact hweak φ hφ

private def potentialInvSqShiftDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t then 2 * potentialInv (1 / 2 + t) ^ 3 / (potentialInv (1 / 2 + t) + 1) else 1

private theorem continuous_potentialInvSqShiftDeriv : Continuous potentialInvSqShiftDeriv := by
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id ?_
  · have hp : Continuous fun t : ℝ ↦ potentialInv (1 / 2 + t) :=
      continuous_potentialInv.comp (continuous_const.add continuous_id)
    refine (continuous_const.mul (hp.pow 3)).div (hp.add continuous_const) fun t ↦ ?_
    have : 1 ≤ potentialInv (1 / 2 + t) := one_le_potentialInv _
    positivity
  · intro t ht; subst ht; norm_num [potentialInv_half]

private def potentialInvSqShift (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, potentialInvSqShiftDeriv s

private theorem hasDerivAt_potentialInvSqShift (t : ℝ) :
    HasDerivAt potentialInvSqShift (potentialInvSqShiftDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_potentialInvSqShiftDeriv.intervalIntegrable _ _)
    (continuous_potentialInvSqShiftDeriv.stronglyMeasurableAtFilter _ _)
    continuous_potentialInvSqShiftDeriv.continuousAt

private theorem contDiff_potentialInvSqShift : ContDiff ℝ 1 potentialInvSqShift := by
  refine contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_potentialInvSqShift t).differentiableAt, ?_⟩
  simpa only [funext fun t ↦ (hasDerivAt_potentialInvSqShift t).deriv] using
    continuous_potentialInvSqShiftDeriv

private theorem potentialInvSqShift_eq_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    potentialInvSqShift t = (potentialInv (1 / 2 + t) - 1) ^ 2 := by
  have hF_deriv : ∀ s, 0 < s →
      HasDerivAt (fun u ↦ (potentialInv (1 / 2 + u) - 1) ^ 2)
        (2 * potentialInv (1 / 2 + s) ^ 3 / (potentialInv (1 / 2 + s) + 1)) s := by
    intro s hs
    have hgt : 1 / 2 < 1 / 2 + s := by linarith
    have hρgt : 1 < potentialInv (1 / 2 + s) := one_lt_potentialInv_iff.2 hgt
    have hinv_d : HasDerivAt (fun u ↦ potentialInv (1 / 2 + u) - 1)
        (potentialInv (1 / 2 + s) ^ 3 /
          ((potentialInv (1 / 2 + s) + 1) * (potentialInv (1 / 2 + s) - 1))) s := by
      simpa only [Function.comp_def, mul_one] using
        ((hasDerivAt_potentialInv hgt).comp s ((hasDerivAt_id s).const_add (1 / 2))).sub_const 1
    refine (hinv_d.pow 2).congr_deriv ?_
    set r := potentialInv (1 / 2 + s)
    have hne1 : r - 1 ≠ 0 := sub_ne_zero.2 hρgt.ne'
    have hne2 : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hcont_rhs : ContinuousOn (fun s ↦ (potentialInv (1 / 2 + s) - 1) ^ 2) (Icc 0 t) :=
    (((continuous_potentialInv.comp
      (continuous_const.add continuous_id)).sub continuous_const).pow 2).continuousOn
  have hcongr : ∫ s in (0 : ℝ)..t, potentialInvSqShiftDeriv s =
      ∫ s in (0 : ℝ)..t, 2 * potentialInv (1 / 2 + s) ^ 3 / (potentialInv (1 / 2 + s) + 1) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le ht0] at hs
    simp only [potentialInvSqShiftDeriv, hs.1.le, ↓reduceIte]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hcont_rhs
    (fun s hs ↦ (hF_deriv s hs.1).hasDerivWithinAt)
    ((continuous_potentialInvSqShiftDeriv.intervalIntegrable 0 t).congr fun s hs ↦ by
      rw [uIoc_of_le ht0] at hs
      simp only [potentialInvSqShiftDeriv, hs.1.le, ↓reduceIte])
  dsimp [potentialInvSqShift]
  rw [hcongr, hftc]
  simp

/-- Conversely, any transformed weak solution `w` induces an interior subsonic weak solution
`ρ(x) = f(w(x)) = potentialInv (w x)` of the stationary Euler–Poisson problem on `[0, 1]`. -/
theorem IsTransformedWeakSolution.isInteriorSubsonicSolution {τ : ℝ} {b w : ℝ → ℝ}
    (hw : IsTransformedWeakSolution τ b w) :
    IsInteriorSubsonicSolution τ b (fun x ↦ potentialInv (w x)) := by
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := hw.continuousOn
  obtain ⟨hw_half, hw0, hw1, W, hW0, hWrep, hweak⟩ := (isTransformedWeakSolution_def τ b w).mp hw
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  let L : ℝ := max 1 M - 1 / 2 + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [le_max_left (1 : ℝ) M]
  let G_cut : ℝ → ℝ := fun t ↦
    if t ≤ L then potentialInvSqShiftDeriv t else potentialInvSqShiftDeriv L
  have hG_cut_cont : Continuous G_cut :=
    Continuous.if_le continuous_potentialInvSqShiftDeriv continuous_const
      continuous_id continuous_const fun t ht ↦ by rw [ht]
  let F_cut : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, G_cut s
  have hF_cut_hasDeriv : ∀ t, HasDerivAt F_cut (G_cut t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hG_cut_cont.intervalIntegrable _ _)
      (hG_cut_cont.stronglyMeasurableAtFilter _ _) hG_cut_cont.continuousAt
  have hF_cut_eq : ∀ t, 0 ≤ t → t ≤ L → F_cut t = (potentialInv (1 / 2 + t) - 1) ^ 2 := by
    intro t ht0 htL
    rw [← potentialInvSqShift_eq_of_nonneg ht0]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le ht0] at hs
    simp only [G_cut, hs.2.trans htL, ↓reduceIte]
  have hF_cut_cd : ContDiff ℝ 1 F_cut := contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hF_cut_hasDeriv t).differentiableAt,
      by simpa only [funext fun t ↦ (hF_cut_hasDeriv t).deriv] using hG_cut_cont⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG_cut_cont.continuousOn (s := Icc 0 L))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hL_pos.le⟩)
  have hK : ∀ t, ‖deriv F_cut t‖₊ ≤ (max 1 C).toNNReal := by
    intro t
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
      (hF_cut_hasDeriv t).deriv]
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hnot0 : ¬ (0 : ℝ) ≤ t := not_le.2 ht0
      simp only [G_cut, potentialInvSqShiftDeriv, ht0.le.trans hL_pos.le, hnot0, ↓reduceIte,
        norm_one, le_max_iff, le_rfl, true_or]
    · rcases le_or_gt t L with htL | htL
      · exact (hC t ⟨ht0, htL⟩).trans (le_max_right 1 C)
      · have hval : G_cut t = G_cut L := by
          simp only [G_cut, not_le.2 htL, le_rfl, ↓reduceIte]
        rw [hval]
        exact (hC L ⟨hL_pos.le, le_rfl⟩).trans (le_max_right 1 C)
  have hF_cut_0 : F_cut 0 = 0 := intervalIntegral.integral_same
  let S : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.contDiffComp two_ne_top hF_cut_cd hK hF_cut_0 W
  let ρ : ℝ → ℝ := fun x ↦ potentialInv (w x)
  have hρ1 : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ ρ x := fun x _ ↦ one_le_potentialInv (w x)
  have hW_ae : (TauCeti.W1p.value W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ w x - 1 / 2 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one W,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem),
      ← hWrep x (Ioo_subset_Icc_self hmem)]
  have hw_le_L : ∀ x ∈ Icc (0 : ℝ) 1, w x - 1 / 2 ≤ L := fun x hx ↦ by
    have hxM : w x ≤ max 1 M :=
      ((le_abs_self (w x)).trans (Real.norm_eq_abs (w x) ▸ hM x hx)).trans (le_max_right 1 M)
    dsimp [L]; linarith
  have hS_val_ae : (TauCeti.W1p.value S : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x - 1) ^ 2 := by
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top hF_cut_cd hK hF_cut_0 W,
      hW_ae, ae_restrict_mem measurableSet_Ioo] with x hval hWx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hval, hWx, hF_cut_eq _ (sub_nonneg.2 (hw_half x hxicc)) (hw_le_L x hxicc), add_sub_cancel]
  let hρ_pow_cont : ContinuousOn (fun x ↦ (ρ x - 1) ^ 2) (Icc (0 : ℝ) 1) :=
    ((continuous_potentialInv.comp_continuousOn hw_cont).sub
      continuousOn_const).pow 2
  let sMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ (ρ t.1 - 1) ^ 2, hρ_pow_cont.domRestrict⟩
  have hS_rep_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one S = sMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one S sMap).2
    filter_upwards [hS_val_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    exact hx
  have hSrep : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩ := by
    intro x hx; rw [hS_rep_eq]; rfl
  have hρ0_eq : ρ 0 = 1 := by dsimp [ρ]; rw [hw0, potentialInv_half]
  have hρ1_eq : ρ 1 = 1 := by dsimp [ρ]; rw [hw1, potentialInv_half]
  have hS0 : S ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero two_ne_top zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply]
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
    · rw [← hSrep 0 (left_mem_Icc.2 zero_le_one), hρ0_eq, sub_self, zero_pow two_ne_zero]
    · rw [← hSrep 1 (right_mem_Icc.2 zero_le_one), hρ1_eq, sub_self, zero_pow two_ne_zero]
  have hS_grad_ae : (TauCeti.W1p.gradient S : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 2 * ρ x ^ 3 / (ρ x + 1) * TauCeti.W1p.gradient W x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae two_ne_top hF_cut_cd hK hF_cut_0 W,
      hW_ae, ae_restrict_mem measurableSet_Ioo] with x hg hWx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hg, hWx, (hF_cut_hasDeriv _).deriv]
    simp only [G_cut, potentialInvSqShiftDeriv, hw_le_L x hxicc, sub_nonneg.2 (hw_half x hxicc),
      ↓reduceIte, add_sub_cancel, smul_eq_mul, ρ]
  rw [isInteriorSubsonicSolution_def]
  refine ⟨hρ1, hρ0_eq, hρ1_eq, S, hS0, hSrep, fun φ hφ ↦ ?_⟩
  have hcongr1 : (∫ x in Ioo (0 : ℝ) 1,
      ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
        TauCeti.W1p.gradient φ x) =
      ∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (w x))) *
          TauCeti.W1p.gradient φ x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hS_grad_ae, ae_restrict_mem measurableSet_Ioo] with x hgx hmem
    have hρge1 : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hmem)
    have h1 : ρ x + 1 ≠ 0 := by positivity
    have h2 : 2 * ρ x ^ 3 ≠ 0 := by positivity
    rw [hgx, show (ρ x + 1) / (2 * ρ x ^ 3) * (2 * ρ x ^ 3 / (ρ x + 1) * TauCeti.W1p.gradient W x)
      = TauCeti.W1p.gradient W x by field_simp]
  rw [hcongr1]
  exact hweak φ hφ

/-! ### 2. Weak Maximum Principle and `H¹` Energy Estimate -/

/-- **Weak maximum principle**: for `τ > 0` and a subsonic doping profile `b ∈ L^∞(0, 1)` with
`1 < dopingLower b`, every interior subsonic weak solution `ρ` satisfies `ρ(x) ≤ dopingUpper b`
everywhere on `[0, 1]`. -/
theorem IsInteriorSubsonicSolution.le_dopingUpper {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ρ x ≤ dopingUpper b := by
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := hsol.continuousOn
  obtain ⟨hρ1, _, _, S, hS0, hSrep, hweak⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  set B := dopingUpper b
  have hB_gt1 : 1 < B := one_lt_dopingUpper hb hsub
  set k := (B - 1) ^ 2
  have hk_pos : 0 < k := sq_pos_of_pos (sub_pos.2 hB_gt1)
  let P : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.posPartAbove two_ne_top hk_pos.le S
  have hP0 : P ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.posPartAbove_mem_w1p0Submodule two_ne_top hk_pos.le hS0
  have hS_ae : (TauCeti.W1p.value S : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x - 1) ^ 2 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one S,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, projIcc_of_mem zero_le_one hxicc, ← hSrep x hxicc]
  have hP_val_ae : (TauCeti.W1p.value P : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ max ((ρ x - 1) ^ 2 - k) 0 := by
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae two_ne_top hk_pos.le S, hS_ae] with x hx hSx
    rw [hx, hSx]
  have hP_grad_ae : (TauCeti.W1p.gradient P : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ {y | k < (ρ y - 1) ^ 2}.indicator (TauCeti.W1p.gradient S) x := by
    filter_upwards [TauCeti.W1p.gradient_posPartAbove_ae two_ne_top hk_pos.le S, hS_ae]
      with x hx hSx
    rw [hx]
    by_cases hgt : k < TauCeti.W1p.value S x
    · have hgt' : x ∈ {y | k < (ρ y - 1) ^ 2} := by simpa only [mem_ofPred_eq, ← hSx] using hgt
      have hgt0 : x ∈ {y | k < TauCeti.W1p.value S y} := hgt
      rw [indicator_of_mem hgt0, indicator_of_mem hgt']
    · have hgt' : x ∉ {y | k < (ρ y - 1) ^ 2} := by simpa only [mem_ofPred_eq, ← hSx] using hgt
      have hgt0 : x ∉ {y | k < TauCeti.W1p.value S y} := hgt
      rw [indicator_of_notMem hgt0, indicator_of_notMem hgt']
  -- Primitive `ψ(u) = ∫_0^u 1 / (τ * (1 + √(k + max t 0))) dt` shows `∫ (1 / (τ ρ)) P_x = 0`.
  let g_int : ℝ → ℝ := fun t ↦ 1 / (τ * (1 + Real.sqrt (k + max t 0)))
  have hg_cont : Continuous g_int := by
    refine continuous_const.div ?_ ?_
    · exact continuous_const.mul (continuous_const.add
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.max continuous_const))))
    · intro t
      have : 0 ≤ Real.sqrt (k + max t 0) := Real.sqrt_nonneg _
      positivity
  let ψ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, g_int t
  have hψ_deriv : ∀ u, HasDerivAt ψ (g_int u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hψ_cd : ContDiff ℝ 1 ψ := by
    refine contDiff_one_iff_deriv.2 ⟨fun u ↦ (hψ_deriv u).differentiableAt, ?_⟩
    simpa only [funext fun u ↦ (hψ_deriv u).deriv] using hg_cont
  have hψ_bdd : ∀ u, ‖deriv ψ u‖₊ ≤ (1 / τ).toNNReal := by
    intro u
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
      (hψ_deriv u).deriv, Real.norm_eq_abs]
    have hg_pos : 0 < g_int u := by
      dsimp [g_int]
      have : 0 ≤ Real.sqrt (k + max u 0) := Real.sqrt_nonneg _
      positivity
    rw [abs_of_pos hg_pos]
    dsimp [g_int]
    have hden : τ ≤ τ * (1 + Real.sqrt (k + max u 0)) := by
      have : 0 ≤ Real.sqrt (k + max u 0) := Real.sqrt_nonneg _
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_one hτ hden
  have hψ0 : ψ 0 = 0 := intervalIntegral.integral_same
  let Q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.contDiffComp two_ne_top hψ_cd hψ_bdd hψ0 P
  have hQ_val_ae := TauCeti.W1p.value_contDiffComp_ae two_ne_top hψ_cd hψ_bdd hψ0 P
  have hQ_grad_ae := TauCeti.W1p.gradient_contDiffComp_ae two_ne_top hψ_cd hψ_bdd hψ0 P
  have hPtrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hP0
  rw [TauCeti.W1p.intervalTraceL_apply] at hPtrace
  have hP0_val : TauCeti.W1p.intervalRepresentativeL zero_lt_one P
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.fst hPtrace
  have hP1_val : TauCeti.W1p.intervalRepresentativeL zero_lt_one P
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.snd hPtrace
  let qMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ ψ (TauCeti.W1p.intervalRepresentativeL zero_lt_one P t),
      hψ_cd.continuous.comp (TauCeti.W1p.intervalRepresentativeL zero_lt_one P).continuous⟩
  have hQ_rep : TauCeti.W1p.intervalRepresentativeL zero_lt_one Q = qMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one Q qMap).2
    filter_upwards [hQ_val_ae, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one P]
      with x hQx hPx
    rw [hQx, hPx]
    rfl
  have hQ0 : Q ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero two_ne_top zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply, hQ_rep]
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero, qMap, ContinuousMap.coe_mk]
    · rw [hP0_val, hψ0]
    · rw [hP1_val, hψ0]
  have hdrift_zero : ∫ x in Ioo (0 : ℝ) 1, 1 / (τ * ρ x) * TauCeti.W1p.gradient P x = 0 := by
    have hQint := TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule
      zero_le_one hQ0
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hQint
    refine (MeasureTheory.integral_congr_ae ?_).trans hQint
    filter_upwards [hQ_grad_ae, hP_val_ae, hP_grad_ae, ae_restrict_mem measurableSet_Ioo]
      with x hQg hPv hPg hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hQg, hPv, (hψ_deriv _).deriv, smul_eq_mul]
    by_cases hgt : k < (ρ x - 1) ^ 2
    · have hsub_pos : 0 < (ρ x - 1) ^ 2 - k := sub_pos.2 hgt
      have hmax1 : max ((ρ x - 1) ^ 2 - k) 0 = (ρ x - 1) ^ 2 - k := max_eq_left hsub_pos.le
      dsimp [g_int]
      rw [hmax1, max_eq_left hsub_pos.le, add_sub_cancel,
        Real.sqrt_sq (sub_nonneg.2 (hρ1 x hxicc)), add_sub_cancel]
    · have hnot : x ∉ {y | k < (ρ y - 1) ^ 2} := hgt
      rw [hPg, indicator_of_notMem hnot, mul_zero, mul_zero]
  -- Test the weak equation with `φ = P`.
  have htest := hweak P hP0
  have h1_split : (∫ x in Ioo (0 : ℝ) 1,
      ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
        TauCeti.W1p.gradient P x) =
      (∫ x in Ioo (0 : ℝ) 1, (ρ x + 1) / (2 * ρ x ^ 3) * (TauCeti.W1p.gradient P x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, 1 / (τ * ρ x) * TauCeti.W1p.gradient P x) := by
    have hcoef_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |(ρ x + 1) / (2 * ρ x ^ 3)| ≤ 1 := by
      intro x hx
      have hge1 : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg (ρ x - 1)]
    have hint1 : Integrable (fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * (TauCeti.W1p.gradient P x) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine (((Lp.memLp (TauCeti.W1p.gradient P)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient P))).congr
        (Eventually.of_forall fun x ↦ (sq (TauCeti.W1p.gradient P x)).symm)).mono' ?_ ?_
      · have hc : ContinuousOn (fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3)) (Ioo (0 : ℝ) 1) := by
          refine ((hρ_cont.mono Ioo_subset_Icc_self).add continuousOn_const).div
            (continuousOn_const.mul ((hρ_cont.mono Ioo_subset_Icc_self).pow 3)) ?_
          intro x hx
          have : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
          positivity
        exact hc.aestronglyMeasurable measurableSet_Ioo |>.mul
          ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient P)).pow 2)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        calc |(ρ x + 1) / (2 * ρ x ^ 3)| * (TauCeti.W1p.gradient P x) ^ 2
            ≤ 1 * (TauCeti.W1p.gradient P x) ^ 2 :=
              mul_le_mul_of_nonneg_right (hcoef_bdd x hx) (sq_nonneg _)
          _ = (TauCeti.W1p.gradient P x) ^ 2 := one_mul _
    have hint2 : Integrable (fun x ↦ 1 / (τ * ρ x) * TauCeti.W1p.gradient P x)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hPgrad_int : Integrable (TauCeti.W1p.gradient P) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (Lp.memLp (TauCeti.W1p.gradient P)).integrable Fact.out
      refine (hPgrad_int.norm.const_mul (1 / τ)).mono' ?_ ?_
      · have hc : ContinuousOn (fun x ↦ 1 / (τ * ρ x)) (Ioo (0 : ℝ) 1) := by
          refine continuousOn_const.div (continuousOn_const.mul
            (hρ_cont.mono Ioo_subset_Icc_self)) ?_
          intro x hx
          have : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
          positivity
        exact (hc.aestronglyMeasurable measurableSet_Ioo).mul
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient P))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hge1 : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)
    rw [← integral_add hint1 hint2]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hP_grad_ae] with x hPg
    by_cases hgt : k < (ρ x - 1) ^ 2
    · have hmem : x ∈ {y | k < (ρ y - 1) ^ 2} := hgt
      rw [hPg, indicator_of_mem hmem]
      ring
    · have hnot : x ∉ {y | k < (ρ y - 1) ^ 2} := hgt
      rw [hPg, indicator_of_notMem hnot]
      ring
  rw [h1_split, hdrift_zero, add_zero] at htest
  have hgrad_int_nonneg :
      0 ≤ ∫ x in Ioo (0 : ℝ) 1, (ρ x + 1) / (2 * ρ x ^ 3) * (TauCeti.W1p.gradient P x) ^ 2 := by
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    have : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
    positivity
  have hreac_ae_nonneg : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ (ρ x - b x) * TauCeti.W1p.value P x := by
    filter_upwards [ae_le_dopingUpper hb, hP_val_ae, ae_restrict_mem measurableSet_Ioo]
      with x hbx hPv hmem
    rw [hPv]
    by_cases hgt : k < (ρ x - 1) ^ 2
    · have hρ_ge1 : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hmem)
      have hρ_gt_B : B < ρ x := by
        have h1 : B - 1 < ρ x - 1 := by
          nlinarith [sq_nonneg (B - 1), sq_nonneg (ρ x - 1), sub_pos.2 hB_gt1]
        linarith
      have hpos1 : 0 ≤ ρ x - b x := by linarith
      have hpos2 : 0 ≤ max ((ρ x - 1) ^ 2 - k) 0 := le_max_right _ _
      exact mul_nonneg hpos1 hpos2
    · rw [max_eq_right (sub_nonpos.2 (not_lt.mp hgt)), mul_zero]
  have hreac_int_le_zero :
      ∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value P x ≤ 0 := by
    linarith
  have hreac_int : Integrable (fun x ↦ (ρ x - b x) * TauCeti.W1p.value P x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ_cont
    set Mb := max (|dopingLower b|) (|dopingUpper b|)
    have hP_int : Integrable (TauCeti.W1p.value P) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.memLp (TauCeti.W1p.value P)).integrable Fact.out
    refine (hP_int.norm.const_mul (|Mρ| + Mb)).mono' ?_ ?_
    · exact (((hρ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).sub
        hb.aestronglyMeasurable).mul (Lp.aestronglyMeasurable (TauCeti.W1p.value P))
    · filter_upwards [ae_dopingLower_le hb, ae_le_dopingUpper hb,
        ae_restrict_mem measurableSet_Ioo] with x hbl hbu hx
      have h1 : |ρ x| ≤ |Mρ| :=
        (Real.norm_eq_abs (ρ x) ▸ hMρ x (Ioo_subset_Icc_self hx)).trans (le_abs_self Mρ)
      have h2 : |b x| ≤ Mb := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · linarith [neg_abs_le (dopingLower b),
            le_max_left (|dopingLower b|) (|dopingUpper b|)]
        · linarith [le_abs_self (dopingUpper b),
            le_max_right (|dopingLower b|) (|dopingUpper b|)]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |ρ x - b x| ≤ |ρ x| + |b x| := abs_sub _ _
        _ ≤ |Mρ| + Mb := add_le_add h1 h2
  have hreac_zero_ae :
      (fun x ↦ (ρ x - b x) * TauCeti.W1p.value P x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    exact (integral_eq_zero_iff_of_nonneg_ae hreac_ae_nonneg hreac_int).1
      (le_antisymm hreac_int_le_zero (integral_nonneg_of_ae hreac_ae_nonneg))
  have hρ_le_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), max (ρ x - B) 0 = 0 := by
    filter_upwards [hreac_zero_ae, ae_le_dopingUpper hb, hP_val_ae,
      ae_restrict_mem measurableSet_Ioo] with x hzero hbx hPv hmem
    dsimp at hzero
    rw [hPv] at hzero
    by_contra hne
    have hpos : 0 < max (ρ x - B) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
    have hρB : B < ρ x := by
      by_contra hle
      rw [max_eq_right (sub_nonpos.2 (not_lt.mp hle))] at hpos
      exact lt_irrefl 0 hpos
    have hk_lt : k < (ρ x - 1) ^ 2 := by
      dsimp [k]
      nlinarith [sub_pos.2 hB_gt1]
    have hmul_pos : 0 < (ρ x - b x) * max ((ρ x - 1) ^ 2 - k) 0 :=
      mul_pos (by linarith) (lt_of_lt_of_le (sub_pos.2 hk_lt) (le_max_left _ _))
    exact hmul_pos.ne' hzero
  have hmax_cont : ContinuousOn (fun x ↦ max (ρ x - B) 0) (Icc (0 : ℝ) 1) :=
    (hρ_cont.sub continuousOn_const).sup continuousOn_const
  rw [restrict_Ioo_eq_restrict_Icc] at hρ_le_ae
  have heq0 := Measure.eqOn_Icc_of_ae_eq volume zero_lt_one.ne hρ_le_ae
    hmax_cont continuousOn_const
  intro x hx
  have hx0 : max (ρ x - B) 0 = 0 := heq0 hx
  have hle : ρ x - B ≤ max (ρ x - B) 0 := le_max_left _ _
  linarith

/-- Pointwise two-sided density bounds `1 ≤ ρ(x) ≤ dopingUpper b` on `[0, 1]` for any interior
subsonic weak solution. -/
theorem IsInteriorSubsonicSolution.bounds {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x ∧ ρ x ≤ dopingUpper b := by
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  exact fun x hx ↦ ⟨hρ1 x hx, hsol.le_dopingUpper hτ hb hsub x hx⟩

/-- Pointwise bounds `1 / 2 ≤ w(x) ≤ F(dopingUpper b)` on `[0, 1]` for the transformed potential
`w = transformedPotential ρ` of an interior subsonic weak solution. -/
theorem IsInteriorSubsonicSolution.transformedPotential_bounds {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 / 2 ≤ transformedPotential ρ x ∧ transformedPotential ρ x ≤ potentialF (dopingUpper b) := by
  intro x hx
  obtain ⟨h1, hB⟩ := hsol.bounds hτ hb hsub x hx
  rw [transformedPotential_apply]
  exact ⟨half_le_potentialF h1,
    strictMonoOn_potentialF.monotoneOn h1 (one_lt_dopingUpper hb hsub).le hB⟩

/-- `H¹(0, 1)` energy estimate for the transformed potential class `W ∈ H¹₀(0, 1)` representing
`transformedPotential ρ - 1 / 2`:
`∫_0^1 |W_x|² dx ≤ 2 b̄ (F(b̄) - 1 / 2) + 1 / τ²`. -/
theorem IsInteriorSubsonicSolution.energy_estimate {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {W : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hWrep : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      transformedPotential ρ x - 1 / 2 =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient W x) ^ 2 ≤
      2 * dopingUpper b * (potentialF (dopingUpper b) - 1 / 2) + 1 / τ ^ 2 := by
  have htrans := hsol.isTransformedWeakSolution
  obtain ⟨_, _, _, W₀, hW₀0, hW₀rep, hweak⟩ :=
    (isTransformedWeakSolution_def τ b (transformedPotential ρ)).mp htrans
  have hWeq : W = W₀ := by
    apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
    ext ⟨x, hx⟩
    rw [← hWrep x hx, ← hW₀rep x hx]
  subst hWeq
  have htest := hweak W hW₀0
  set B := dopingUpper b
  have hB1 : 1 < B := one_lt_dopingUpper hb hsub
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hFB_sub_nonneg : 0 ≤ potentialF B - 1 / 2 := sub_nonneg.2 (half_le_potentialF hB1.le)
  have hb_low := ae_dopingLower_le hb
  have hb_upp := ae_le_dopingUpper hb
  have hW_val_ae : (TauCeti.W1p.value W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ transformedPotential ρ x - 1 / 2 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one W,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, projIcc_of_mem zero_le_one hxicc, ← hWrep x hxicc]
  have hint_sq : Integrable (fun x ↦ (TauCeti.W1p.gradient W x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Lp.memLp (TauCeti.W1p.gradient W)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient W))).congr
      (Eventually.of_forall fun x ↦ (sq (TauCeti.W1p.gradient W x)).symm)
  have hint_drift : Integrable
      (fun x ↦ 1 / (τ * potentialInv (transformedPotential ρ x)) * TauCeti.W1p.gradient W x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hgrad_int : Integrable (TauCeti.W1p.gradient W) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.memLp (TauCeti.W1p.gradient W)).integrable Fact.out
    refine (hgrad_int.norm.const_mul (1 / τ)).mono' ?_ ?_
    · have hc : ContinuousOn (fun x ↦ 1 / (τ * potentialInv (transformedPotential ρ x)))
          (Ioo (0 : ℝ) 1) := by
        refine continuousOn_const.div (continuousOn_const.mul
          (continuous_potentialInv.comp_continuousOn
            (htrans.continuousOn.mono Ioo_subset_Icc_self))) ?_
        intro x _
        have : 1 ≤ potentialInv (transformedPotential ρ x) := one_le_potentialInv _
        positivity
      exact (hc.aestronglyMeasurable measurableSet_Ioo).mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient W))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      have hge1 : 1 ≤ potentialInv (transformedPotential ρ x) := one_le_potentialInv _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)) (abs_nonneg _)
  have hsplit : (∫ x in Ioo (0 : ℝ) 1,
      (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (transformedPotential ρ x))) *
        TauCeti.W1p.gradient W x) =
      (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient W x) ^ 2) +
      (∫ x in Ioo (0 : ℝ) 1,
        1 / (τ * potentialInv (transformedPotential ρ x)) * TauCeti.W1p.gradient W x) := by
    rw [← integral_add hint_sq hint_drift]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsplit] at htest
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ B * (potentialF B - 1 / 2)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hreac_int : Integrable
      (fun x ↦ (potentialInv (transformedPotential ρ x) - b x) * TauCeti.W1p.value W x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hconst_int.mono' ?_ ?_
    · have hc : ContinuousOn (fun x ↦ potentialInv (transformedPotential ρ x)) (Ioo (0 : ℝ) 1) :=
        continuous_potentialInv.comp_continuousOn (htrans.continuousOn.mono Ioo_subset_Icc_self)
      exact ((hc.aestronglyMeasurable measurableSet_Ioo).sub hb.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value W))
    · filter_upwards [hb_low, hb_upp, hW_val_ae, ae_restrict_mem measurableSet_Ioo]
        with x hbl hbu hWv hmem
      have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
      obtain ⟨hρ1, hρB⟩ := hsol.bounds hτ hb hsub x hxicc
      obtain ⟨hw1, hwB⟩ := hsol.transformedPotential_bounds hτ hb hsub x hxicc
      have hinv : potentialInv (transformedPotential ρ x) = ρ x := by
        rw [transformedPotential_apply, potentialInv_potentialF hρ1]
      rw [Real.norm_eq_abs, abs_mul, hinv, hWv, abs_of_nonneg (sub_nonneg.2 hw1)]
      have habs_diff : |ρ x - b x| ≤ B := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs_diff (by linarith) (sub_nonneg.2 hw1) hB_pos.le
  have hreac_bound :
      -(∫ x in Ioo (0 : ℝ) 1,
        (potentialInv (transformedPotential ρ x) - b x) * TauCeti.W1p.value W x) ≤
      B * (potentialF B - 1 / 2) := by
    calc -(∫ x in Ioo (0 : ℝ) 1,
            (potentialInv (transformedPotential ρ x) - b x) * TauCeti.W1p.value W x)
        = ∫ x in Ioo (0 : ℝ) 1,
            -((potentialInv (transformedPotential ρ x) - b x) * TauCeti.W1p.value W x) :=
          (integral_neg _).symm
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, B * (potentialF B - 1 / 2) := by
          refine setIntegral_mono_ae_restrict hreac_int.neg hconst_int ?_
          filter_upwards [hb_low, hb_upp, hW_val_ae, ae_restrict_mem measurableSet_Ioo]
            with x hbl hbu hWv hmem
          have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
          obtain ⟨hρ1, hρB⟩ := hsol.bounds hτ hb hsub x hxicc
          obtain ⟨hw1, hwB⟩ := hsol.transformedPotential_bounds hτ hb hsub x hxicc
          have hinv : potentialInv (transformedPotential ρ x) = ρ x := by
            rw [transformedPotential_apply, potentialInv_potentialF hρ1]
          rw [hinv, hWv]
          have hdiff_le : b x - ρ x ≤ B := by linarith
          calc -((ρ x - b x) * (transformedPotential ρ x - 1 / 2))
              = (b x - ρ x) * (transformedPotential ρ x - 1 / 2) := by ring
            _ ≤ B * (potentialF B - 1 / 2) :=
                mul_le_mul hdiff_le (by linarith) (sub_nonneg.2 hw1) hB_pos.le
      _ = B * (potentialF B - 1 / 2) := by
          simp [Measure.real, Real.volume_Ioo]
  have hdr_bound :
      -(∫ x in Ioo (0 : ℝ) 1,
        1 / (τ * potentialInv (transformedPotential ρ x)) * TauCeti.W1p.gradient W x) ≤
      (1 / 2) * (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient W x) ^ 2) + 1 / (2 * τ ^ 2) := by
    have hconst_tau : IntegrableOn (fun _ : ℝ ↦ 1 / (2 * τ ^ 2)) (Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hint_rhs : Integrable
        (fun x ↦ (1 / 2 : ℝ) * (TauCeti.W1p.gradient W x) ^ 2 + 1 / (2 * τ ^ 2))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hint_sq.const_mul (1 / 2)).add hconst_tau
    calc -(∫ x in Ioo (0 : ℝ) 1,
            1 / (τ * potentialInv (transformedPotential ρ x)) * TauCeti.W1p.gradient W x)
        = ∫ x in Ioo (0 : ℝ) 1,
            -(1 / (τ * potentialInv (transformedPotential ρ x)) * TauCeti.W1p.gradient W x) :=
          (integral_neg _).symm
      _ ≤ ∫ x in Ioo (0 : ℝ) 1,
            ((1 / 2 : ℝ) * (TauCeti.W1p.gradient W x) ^ 2 + 1 / (2 * τ ^ 2)) := by
          refine setIntegral_mono_ae_restrict hint_drift.neg hint_rhs ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
          set g := TauCeti.W1p.gradient W x
          set r := potentialInv (transformedPotential ρ x)
          have hr1 : 1 ≤ r := one_le_potentialInv _
          have hr_pos : 0 < r := zero_lt_one.trans_le hr1
          have hyoung : -(1 / (τ * r) * g) ≤ (1 / 2) * g ^ 2 + (1 / (τ * r)) ^ 2 / 2 := by
            nlinarith [sq_nonneg (g + 1 / (τ * r))]
          have hr_sq : (1 / (τ * r)) ^ 2 / 2 ≤ 1 / (2 * τ ^ 2) := by
            have heq : (1 / (τ * r)) ^ 2 / 2 = 1 / (2 * (τ * r) ^ 2) := by ring
            rw [heq]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have : τ ^ 2 ≤ (τ * r) ^ 2 := by
              rw [mul_pow]
              exact le_mul_of_one_le_right (sq_nonneg τ) (one_le_pow₀ hr1)
            linarith
          linarith
      _ = (1 / 2) * (∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient W x) ^ 2) + 1 / (2 * τ ^ 2) := by
          rw [integral_add (hint_sq.const_mul (1 / 2)) hconst_tau, MeasureTheory.integral_const_mul]
          simp [Measure.real, Real.volume_Ioo]
  have hhalf_tau : 2 * (1 / (2 * τ ^ 2)) = 1 / τ ^ 2 := by ring
  linarith

/-! ### 3. Electric Field Regularity and `C^{1/2}[0, 1]` / `C^{1, 1/2}[0, 1]` Estimates -/

/-- Every sonic-subsonic pair `(ρ, E)` yields an interior subsonic weak solution `ρ`. -/
theorem IsSonicSubsonicPair.isInteriorSubsonicSolution {τ : ℝ} {b ρ : ℝ → ℝ}
    {E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (h : IsSonicSubsonicPair τ b ρ E) :
    IsInteriorSubsonicSolution τ b ρ := by
  obtain ⟨hρ1, h0, h1, hEgrad, S, hS0, hSrep, hEval⟩ := (isSonicSubsonicPair_def τ b ρ E).mp h
  rw [isInteriorSubsonicSolution_def]
  refine ⟨hρ1, h0, h1, S, hS0, hSrep, ?_⟩
  intro φ hφ
  have hcongr1 : (∫ x in Ioo (0 : ℝ) 1,
      ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
        TauCeti.W1p.gradient φ x) =
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one E (projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient φ x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hEval, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one E]
      with x hEx hErep
    rw [← hEx, hErep]
  have hcongr2 : (∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) =
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient E x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one x) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hEgrad, TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φ]
      with x hEgx hφrep
    rw [← hEgx, hφrep]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    zero_lt_one E φ
  have hφtrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hφ
  rw [hφtrace, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  rw [hcongr1, hcongr2, hibp, neg_add_cancel]

/-- Every interior subsonic weak solution `ρ` admits a unique electric field `E ∈ H¹(0, 1)`
forming a sonic-subsonic pair `(ρ, E)`. -/
theorem existsUnique_sonicSubsonicPair_of_solution {τ : ℝ} {b ρ : ℝ → ℝ}
    (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃! E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      IsSonicSubsonicPair τ b ρ E := by
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := hsol.continuousOn
  obtain ⟨hρ1, h0, h1, S, hS0, hSrep, hweak⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  obtain ⟨W, ⟨hW0, hWrep, hWgrad⟩, -⟩ := existsUnique_transformedPotential_sobolev hρ1 hS0 hSrep
  have hρ_memLp : MemLp ρ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hρ_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg_memLp : MemLp (fun x ↦ ρ x - b x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hρ_memLp.sub hb
  have hg_int : IntegrableOn (fun x ↦ ρ x - b x) (Ioo (0 : ℝ) 1) :=
    hg_memLp.integrable Fact.out
  let P_fun : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, (ρ s - b s)
  have hP_cont : ContinuousOn P_fun (Icc (0 : ℝ) 1) := by
    have hP_int : IntervalIntegrable (fun s ↦ ρ s - b s) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hg_int
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hP_int (left_mem_uIcc)
  have hP_memLp : MemLp P_fun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hP_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hdrift_cont : ContinuousOn (fun x ↦ 1 / (τ * ρ x)) (Icc (0 : ℝ) 1) := by
    by_cases hτ0 : τ = 0
    · subst hτ0; simp only [zero_mul, div_zero]; exact continuousOn_const
    · refine continuousOn_const.div (continuousOn_const.mul hρ_cont) fun x hx ↦ ?_
      exact mul_ne_zero hτ0 (zero_lt_one.trans_le (hρ1 x hx)).ne'
  have hdrift_memLp : MemLp (fun x ↦ 1 / (τ * ρ x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hdrift_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  -- By du Bois-Reymond, `W_x + 1 / (τ ρ) - P_fun` has zero weak derivative on `(0, 1)`.
  let u_diff : ℝ → ℝ := fun x ↦ TauCeti.W1p.gradient W x + 1 / (τ * ρ x) - P_fun x
  have hu_diff_memLp : MemLp u_diff 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Lp.memLp (TauCeti.W1p.gradient W)).add hdrift_memLp).sub hP_memLp
  have hu_diff_loc : LocallyIntegrableOn u_diff (Ioo (0 : ℝ) 1) volume := fun _ _ ↦
    ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hu_diff_memLp.integrable Fact.out⟩
  have hP_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      P_fun (fun x ↦ ρ x - b x) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int
  have hu_diff_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      u_diff 0 1 := by
    refine (TauCeti.hasWeakLineDerivOn_iff_testFunction).2
      ⟨inferInstance, hu_diff_loc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, MeasureTheory.integral_zero, neg_zero]
    let Φ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
      TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 φ
    have hΦ0 : Φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
    have hΦ_val : (TauCeti.W1p.value Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae φ
    have hΦ_grad : (TauCeti.W1p.gradient Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx]
      have hd := (φ.contDiff.differentiable (by simp)) x
      rw [hd.lineDeriv_eq_fderiv, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
        real_inner_comm]
      simp
    have hP_ibp := hP_weak.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← TauCeti.setIntegral_smul_eq_integral_smul] at hP_ibp
    simp only [TopologicalSpace.Opens.coe_mk, smul_eq_mul] at hP_ibp
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    simp only [TopologicalSpace.Opens.coe_mk, smul_eq_mul]
    have hloc_E : LocallyIntegrableOn
        (fun x ↦ TauCeti.W1p.gradient W x + 1 / (τ * ρ x)) (Ioo (0 : ℝ) 1) volume := fun _ _ ↦
      ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin,
        ((Lp.memLp (TauCeti.W1p.gradient W)).add hdrift_memLp).integrable Fact.out⟩
    have hint_E : Integrable
        (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (TauCeti.W1p.gradient W x + 1 / (τ * ρ x)))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc_E φ 1).integrableOn
    have hint_P : Integrable (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 * P_fun x)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hP_weak.locallyIntegrableOn
        φ 1).integrableOn
    have hsplit : (∫ x in Ioo (0 : ℝ) 1, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * u_diff x) =
        (∫ x in Ioo (0 : ℝ) 1,
          lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (TauCeti.W1p.gradient W x + 1 / (τ * ρ x))) -
        (∫ x in Ioo (0 : ℝ) 1, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * P_fun x) := by
      rw [← integral_sub hint_E hint_P]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [u_diff]; ring)
    have hE_eq : (∫ x in Ioo (0 : ℝ) 1,
        lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (TauCeti.W1p.gradient W x + 1 / (τ * ρ x))) =
        ∫ x in Ioo (0 : ℝ) 1,
          ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
            TauCeti.W1p.gradient Φ x := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hΦ_grad, hWgrad] with x hφg hWg
      rw [hφg, hWg]
      ring
    have hP_eq : (∫ x in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) x * (ρ x - b x)) =
        ∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value Φ x := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hΦ_val] with x hφv
      rw [← hφv, mul_comm]
    have hweak_Φ := hweak Φ hΦ0
    rw [hsplit, hE_eq, hP_ibp, hP_eq]
    linarith
  obtain ⟨E₀, hE₀_ae⟩ := hu_diff_weak.exists_ae_eq_const
  let E_cand : ℝ → ℝ := fun x ↦ E₀ + P_fun x
  have hE_cand_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      E_cand (fun x ↦ ρ x - b x) 1 := by
    have h1 := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (v := (1 : ℝ)) E₀).add hP_weak
    convert h1 using 1
    ext x
    simp
  have hE_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      E_cand (fun x ↦ InnerProductSpace.toDual ℝ ℝ (ρ x - b x)) := by
    refine (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall
      hE_cand_weak.locallyIntegrableOn fun _ ↦ ?_
    simpa using hE_cand_weak
  have hE_cand_memLp : MemLp E_cand 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_const E₀).add hP_memLp
  have hD_memLp : MemLp (fun x ↦ InnerProductSpace.toDual ℝ ℝ (ρ x - b x)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hg_memLp
  obtain ⟨E, hEval_ae, hEgrad_ae⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hE_cand_memLp hD_memLp hE_fderiv
  have hEgrad_eq : (TauCeti.W1p.gradient E : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ρ x - b x := by
    filter_upwards [hEgrad_ae] with x hx
    simpa using hx
  have hEval_formula : (TauCeti.W1p.value E : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x) := by
    filter_upwards [hEval_ae, hE₀_ae, hWgrad] with x hEv hE0x hWg
    rw [hEv]
    dsimp [E_cand, u_diff] at hE0x ⊢
    linarith
  refine ⟨E, (isSonicSubsonicPair_def τ b ρ E).2
    ⟨hρ1, h0, h1, hEgrad_eq, S, hS0, hSrep, hEval_formula⟩, ?_⟩
  intro E' hE'
  obtain ⟨_, _, _, _, S', _, hS'rep, hE'val⟩ := (isSonicSubsonicPair_def τ b ρ E').mp hE'
  have hSS' : S' = S := by
    apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
    ext ⟨x, hx⟩
    rw [← hS'rep x hx, ← hSrep x hx]
  subst hSS'
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  exact hE'val.trans hEval_formula.symm

/-- Continuous representative on `[0, 1]` of the electric field associated with `(τ, b, ρ)` when it
exists as a sonic-subsonic pair, and `0` otherwise. -/
def electricFieldFun (τ : ℝ) (b ρ : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      IsSonicSubsonicPair τ b ρ E then
    TauCeti.W1p.intervalRepresentativeL zero_lt_one h.choose (projIcc 0 1 zero_le_one x)
  else 0

/-- For any sonic-subsonic pair `(ρ, E)`, `electricFieldFun τ b ρ` agrees on `[0, 1]` with the
continuous interval representative of `E`. -/
theorem electricFieldFun_eq_intervalRepresentativeL {τ : ℝ} {b ρ : ℝ → ℝ}
    {E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hE : IsSonicSubsonicPair τ b ρ E) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    electricFieldFun τ b ρ x =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one E ⟨x, hx⟩ := by
  classical
  have hex : ∃ E' : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      IsSonicSubsonicPair τ b ρ E' := ⟨E, hE⟩
  have hchoose : IsSonicSubsonicPair τ b ρ hex.choose := hex.choose_spec
  have heq : hex.choose = E := by
    obtain ⟨_, _, _, _, S₁, _, hS₁rep, hE₁val⟩ :=
      (isSonicSubsonicPair_def τ b ρ hex.choose).mp hchoose
    obtain ⟨_, _, _, _, S₂, _, hS₂rep, hE₂val⟩ :=
      (isSonicSubsonicPair_def τ b ρ E).mp hE
    have hS : S₁ = S₂ := by
      apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
      ext ⟨t, ht⟩
      rw [← hS₁rep t ht, ← hS₂rep t ht]
    subst hS
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    exact hE₁val.trans hE₂val.symm
  simp only [electricFieldFun, hex, ↓reduceDIte, heq, projIcc_of_mem zero_le_one hx]

/-- Fundamental theorem of calculus for `electricFieldFun`: for `s, t ∈ [0, 1]`,
`E(t) - E(s) = ∫_s^t (ρ(r) - b(r)) dr`. -/
theorem electricFieldFun_sub_eq_integral {τ : ℝ} {b ρ : ℝ → ℝ}
    (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    electricFieldFun τ b ρ t - electricFieldFun τ b ρ s =
      ∫ r in s..t, (ρ r - b r) := by
  obtain ⟨E, hE, -⟩ := existsUnique_sonicSubsonicPair_of_solution hb hsol
  rw [electricFieldFun_eq_intervalRepresentativeL hE ht,
    electricFieldFun_eq_intervalRepresentativeL hE hs,
    ← TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one E ⟨s, hs⟩ ⟨t, ht⟩]
  obtain ⟨_, _, _, hEgrad, _⟩ := (isSonicSubsonicPair_def τ b ρ E).mp hE
  have hsub : uIoc s t ⊆ Ioo (0 : ℝ) 1 ∪ {0, 1} := by
    intro r hr
    have hricc : r ∈ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr
    rcases eq_or_lt_of_le hricc.1 with rfl | hr0
    · exact Or.inr (by simp)
    · rcases eq_or_lt_of_le hricc.2 with rfl | hr1
      · exact Or.inr (by simp)
      · exact Or.inl ⟨hr0, hr1⟩
  have hae_all : ∀ᵐ r ∂volume, r ∈ Ioo (0 : ℝ) 1 → TauCeti.W1p.gradient E r = ρ r - b r :=
    (ae_restrict_iff' measurableSet_Ioo).mp hEgrad
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae_all, volume.ae_ne 0, volume.ae_ne 1] with r hr hr0 hr1 hmem
  rcases hsub hmem with hioo | hend
  · exact hr hioo
  · simp only [mem_insert_iff, mem_singleton_iff] at hend
    rcases hend with rfl | rfl
    · exact (hr0 rfl).elim
    · exact (hr1 rfl).elim

/-- The electric field `electricFieldFun τ b ρ` is globally Lipschitz on `[0, 1]` with constant
`dopingUpper b`, corresponding to `E ∈ W^{1, ∞}(0, 1)`. -/
theorem lipschitzOnWith_electricFieldFun {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    LipschitzOnWith (dopingUpper b).toNNReal (electricFieldFun τ b ρ) (Set.Icc (0 : ℝ) 1) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hb.mono_exponent (by norm_num)
  set B := dopingUpper b
  have hB1 : 1 < B := one_lt_dopingUpper hb hsub
  have hB0 : 0 ≤ B := zero_le_one.trans hB1.le
  refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal B hB0, Real.dist_eq, Real.dist_eq,
    electricFieldFun_sub_eq_integral hb2 hsol hy hx]
  have hb_low := (ae_restrict_iff' measurableSet_Ioo).mp (ae_dopingLower_le hb)
  have hb_upp := (ae_restrict_iff' measurableSet_Ioo).mp (ae_le_dopingUpper hb)
  have hhy : y ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hhx : x ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hae_bdd : ∀ᵐ r ∂volume, r ∈ uIoc y x → ‖ρ r - b r‖ ≤ B := by
    filter_upwards [hb_low, hb_upp, volume.ae_ne 0, volume.ae_ne 1]
      with r hbl hbu hr0 hr1 hmem
    have hricc : r ∈ Icc (0 : ℝ) 1 := by
      have hsub' := uIoc_subset_uIcc.trans (uIcc_subset_Icc hhy hhx) hmem
      exact ⟨(min_eq_left (zero_le_one : (0 : ℝ) ≤ 1) ▸ hsub'.1),
        (max_eq_right (zero_le_one : (0 : ℝ) ≤ 1) ▸ hsub'.2)⟩
    have hrioo : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hricc.1 (Ne.symm hr0), lt_of_le_of_ne hricc.2 hr1⟩
    obtain ⟨hρ1, hρB⟩ := hsol.bounds hτ hb hsub r hricc
    have hbl' := hbl hrioo
    have hbu' := hbu hrioo
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bdd

/-- Classical derivative of `transformedPotential ρ` within `[0, 1]`:
`w_x(x) = E(x) - 1 / (τ ρ(x))` at every `x ∈ [0, 1]`, including both sonic endpoints `0` and `1`. -/
theorem hasDerivWithinAt_transformedPotential {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (transformedPotential ρ)
        (electricFieldFun τ b ρ x - 1 / (τ * ρ x)) (Set.Icc (0 : ℝ) 1) x := by
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := hsol.continuousOn
  obtain ⟨hρ1, _, _, S, hS0, hSrep, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  obtain ⟨W, ⟨_, hWrep, hWgrad⟩, -⟩ := existsUnique_transformedPotential_sobolev hρ1 hS0 hSrep
  obtain ⟨E, hE, -⟩ := existsUnique_sonicSubsonicPair_of_solution hb hsol
  obtain ⟨_, _, _, _, S', _, hS'rep, hEval⟩ := (isSonicSubsonicPair_def τ b ρ E).mp hE
  have hSS' : S' = S := by
    apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
    ext ⟨t, ht⟩
    rw [← hS'rep t ht, ← hSrep t ht]
  subst hSS'
  let g : ℝ → ℝ := fun x ↦ electricFieldFun τ b ρ x - 1 / (τ * ρ x)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have hE_cont : ContinuousOn (electricFieldFun τ b ρ) (Icc (0 : ℝ) 1) := by
      have hc : Continuous fun x : ℝ ↦
          TauCeti.W1p.intervalRepresentativeL zero_lt_one E (projIcc 0 1 zero_le_one x) :=
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one E).continuous.comp continuous_projIcc
      refine hc.continuousOn.congr fun x hx ↦ ?_
      dsimp
      rw [electricFieldFun_eq_intervalRepresentativeL hE hx, projIcc_of_mem zero_le_one hx]
    have hdr_cont : ContinuousOn (fun x ↦ 1 / (τ * ρ x)) (Icc (0 : ℝ) 1) := by
      refine continuousOn_const.div (continuousOn_const.mul hρ_cont) fun x hx ↦ ?_
      have : 1 ≤ ρ x := hρ1 x hx
      positivity
    exact hE_cont.sub hdr_cont
  have hW_grad_eq_g : (TauCeti.W1p.gradient W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    filter_upwards [hWgrad, hEval,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one E,
      ae_restrict_mem measurableSet_Ioo] with x hWg hEv hErep hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    dsimp [g]
    rw [electricFieldFun_eq_intervalRepresentativeL hE hxicc,
      ← projIcc_of_mem zero_le_one hxicc, ← hErep, hEv, hWg]
    ring
  have hw_eq_prim : ∀ x ∈ Icc (0 : ℝ) 1,
      transformedPotential ρ x = 1 / 2 + ∫ s in (0 : ℝ)..x, g s := by
    intro x hx
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one W
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
    have h0_val : transformedPotential ρ 0 = 1 / 2 := by
      rw [transformedPotential_apply, (isInteriorSubsonicSolution_def τ b ρ).mp hsol |>.2.1,
        potentialF_one]
    rw [← hWrep x hx, ← hWrep 0 (left_mem_Icc.2 zero_le_one), h0_val, sub_self,
      sub_zero] at hftc
    have hint_eq : ∫ s in (0 : ℝ)..x, TauCeti.W1p.gradient W s = ∫ s in (0 : ℝ)..x, g s := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hW_grad_eq_g] with s hs hs_sub
      exact hs ⟨hs_sub.1, hs_sub.2.trans_le hx.2⟩
    linarith
  let G_ext : ℝ → ℝ := fun x ↦ g (projIcc 0 1 zero_le_one x)
  have hG_cont : Continuous G_ext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (projIcc 0 1 zero_le_one x).2
  let W_ext : ℝ → ℝ := fun x ↦ 1 / 2 + ∫ s in (0 : ℝ)..x, G_ext s
  have hW_ext_deriv : ∀ x, HasDerivAt W_ext (G_ext x) x := fun x ↦ by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable _ _)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_add (1 / 2)
  intro x hx
  have hWx_deriv : HasDerivWithinAt W_ext (g x) (Icc (0 : ℝ) 1) x := by
    have hd := (hW_ext_deriv x).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    simpa only [G_ext, projIcc_of_mem zero_le_one hx] using hd
  refine hWx_deriv.congr (fun y hy ↦ ?_) ?_
  · rw [hw_eq_prim y hy]
    dsimp [W_ext]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hy.1] at hs
    have hsicc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hy.2⟩
    simp only [G_ext, projIcc_of_mem zero_le_one hsicc]
  · rw [hw_eq_prim x hx]
    dsimp [W_ext]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.1] at hs
    have hsicc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    simp only [G_ext, projIcc_of_mem zero_le_one hsicc]

/-- Formula for `derivWithin (transformedPotential ρ) (Set.Icc 0 1) x` on `[0, 1]`. -/
theorem derivWithin_transformedPotential {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) x =
      electricFieldFun τ b ρ x - 1 / (τ * ρ x) :=
  (hasDerivWithinAt_transformedPotential hτ hb hsol x hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Interior classical derivative of `transformedPotential ρ` at every `x ∈ (0, 1)`. -/
theorem hasDerivAt_transformedPotential_of_mem_Ioo {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (transformedPotential ρ) (electricFieldFun τ b ρ x - 1 / (τ * ρ x)) x :=
  (hasDerivWithinAt_transformedPotential hτ hb hsol x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- The transformed potential `w = F(ρ)` belongs to `C¹([0, 1])`. -/
theorem contDiffOn_transformedPotential {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ContDiffOn ℝ 1 (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) := by
  have hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) 1) := hsol.continuousOn
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  obtain ⟨E, hE, -⟩ := existsUnique_sonicSubsonicPair_of_solution hb hsol
  let g : ℝ → ℝ := fun x ↦ electricFieldFun τ b ρ x - 1 / (τ * ρ x)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have hE_cont : ContinuousOn (electricFieldFun τ b ρ) (Icc (0 : ℝ) 1) := by
      have hc : Continuous fun x : ℝ ↦
          TauCeti.W1p.intervalRepresentativeL zero_lt_one E (projIcc 0 1 zero_le_one x) :=
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one E).continuous.comp continuous_projIcc
      refine hc.continuousOn.congr fun x hx ↦ ?_
      dsimp
      rw [electricFieldFun_eq_intervalRepresentativeL hE hx, projIcc_of_mem zero_le_one hx]
    have hdr_cont : ContinuousOn (fun x ↦ 1 / (τ * ρ x)) (Icc (0 : ℝ) 1) := by
      refine continuousOn_const.div (continuousOn_const.mul hρ_cont) fun x hx ↦ ?_
      have : 1 ≤ ρ x := hρ1 x hx
      positivity
    exact hE_cont.sub hdr_cont
  let G_ext : ℝ → ℝ := fun x ↦ g (projIcc 0 1 zero_le_one x)
  have hG_cont : Continuous G_ext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (projIcc 0 1 zero_le_one x).2
  let W_ext : ℝ → ℝ := fun x ↦ 1 / 2 + ∫ s in (0 : ℝ)..x, G_ext s
  have hW_ext_deriv : ∀ x, HasDerivAt W_ext (G_ext x) x := fun x ↦ by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable _ _)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_add (1 / 2)
  have hW_cd : ContDiff ℝ 1 W_ext := by
    refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hW_ext_deriv x).differentiableAt, ?_⟩
    simpa only [funext fun x ↦ (hW_ext_deriv x).deriv] using hG_cont
  refine hW_cd.contDiffOn.congr fun x hx ↦ ?_
  have hdiff_cont : ContinuousOn (fun y ↦ transformedPotential ρ y - W_ext y) (Icc (0 : ℝ) 1) :=
    (hsol.isTransformedWeakSolution.continuousOn).sub hW_cd.continuous.continuousOn
  have hdiff_deriv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun z ↦ transformedPotential ρ z - W_ext z) 0 (Icc (0 : ℝ) 1) y := by
    intro y hy
    have hyicc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hd1 := hasDerivWithinAt_transformedPotential hτ hb hsol y hyicc
    have hd2 : HasDerivWithinAt W_ext (g y) (Icc (0 : ℝ) 1) y := by
      simpa only [G_ext, projIcc_of_mem zero_le_one hyicc] using
        (hW_ext_deriv y).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hd_sub := hd1.sub hd2
    refine hd_sub.congr_deriv ?_
    dsimp [g]
    ring
  have h0_val : transformedPotential ρ 0 - W_ext 0 = 0 := by
    have hρ0 := (isInteriorSubsonicSolution_def τ b ρ).mp hsol |>.2.1
    simp [W_ext, hρ0]
  have hftc_zero : ∀ y ∈ Icc (0 : ℝ) 1, transformedPotential ρ y - W_ext y = 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, h0_val]
    · have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope
        (fun z ↦ transformedPotential ρ z - W_ext z) (fun _ ↦ 0) hypos
        (hdiff_cont.mono (Icc_subset_Icc_right hy.2))
        (fun z hz ↦ (hdiff_deriv z ⟨hz.1, hz.2.trans_le hy.2⟩).hasDerivAt
          (Icc_mem_nhds hz.1 (hz.2.trans_le hy.2)))
      rw [h0_val, sub_zero, sub_zero] at hcd
      have hcd' : (transformedPotential ρ y - W_ext y) / y = 0 := hcd.symm
      exact (div_eq_zero_iff.1 hcd').resolve_right hypos.ne'
  exact sub_eq_zero.mp (hftc_zero x hx)

/-- Classical derivative of `(ρ - 1)²` within `[0, 1]`:
`((ρ - 1)²)_x = (2 ρ³ / (ρ + 1)) (E - 1 / (τ ρ))` on `[0, 1]`, showing `(ρ - 1)² ∈ C¹([0, 1])`. -/
theorem hasDerivWithinAt_sq_sub_one {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y ↦ (ρ y - 1) ^ 2)
        (2 * ρ x ^ 3 / (ρ x + 1) * (electricFieldFun τ b ρ x - 1 / (τ * ρ x)))
        (Set.Icc (0 : ℝ) 1) x := by
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  intro x hx
  have hw_sub : HasDerivWithinAt (fun y ↦ transformedPotential ρ y - 1 / 2)
      (electricFieldFun τ b ρ x - 1 / (τ * ρ x)) (Icc (0 : ℝ) 1) x :=
    (hasDerivWithinAt_transformedPotential hτ hb hsol x hx).sub_const (1 / 2)
  have hcomp := (hasDerivAt_potentialInvSqShift
    (transformedPotential ρ x - 1 / 2)).comp_hasDerivWithinAt x hw_sub
  have hnonneg : 0 ≤ transformedPotential ρ x - 1 / 2 :=
    sub_nonneg.2 (by rw [transformedPotential_apply]; exact half_le_potentialF (hρ1 x hx))
  have hG_x : potentialInvSqShiftDeriv (transformedPotential ρ x - 1 / 2) =
      2 * ρ x ^ 3 / (ρ x + 1) := by
    dsimp [potentialInvSqShiftDeriv]
    rw [ite_eq_left_iff.2 fun h ↦ (h hnonneg).elim, add_sub_cancel, transformedPotential_apply,
      potentialInv_potentialF (hρ1 x hx)]
  rw [hG_x] at hcomp
  refine hcomp.congr (fun y hy ↦ ?_) ?_
  · dsimp [Function.comp]
    have hy0 : 0 ≤ transformedPotential ρ y - 1 / 2 :=
      sub_nonneg.2 (by rw [transformedPotential_apply]; exact half_le_potentialF (hρ1 y hy))
    rw [potentialInvSqShift_eq_of_nonneg hy0, add_sub_cancel, transformedPotential_apply,
      potentialInv_potentialF (hρ1 y hy)]
  · dsimp [Function.comp]
    rw [potentialInvSqShift_eq_of_nonneg hnonneg, add_sub_cancel, transformedPotential_apply,
      potentialInv_potentialF (hρ1 x hx)]

/-- `(ρ - 1)²` belongs to `C¹([0, 1])`. -/
theorem contDiffOn_sq_sub_one {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ContDiffOn ℝ 1 (fun x ↦ (ρ x - 1) ^ 2) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hw_cd : ContDiffOn ℝ 1 (fun x ↦ transformedPotential ρ x - 1 / 2) (Icc (0 : ℝ) 1) :=
    (contDiffOn_transformedPotential hτ hb hsol).sub contDiffOn_const
  refine (contDiff_potentialInvSqShift.comp_contDiffOn hw_cd).congr fun x hx ↦ ?_
  dsimp [Function.comp]
  have hx0 : 0 ≤ transformedPotential ρ x - 1 / 2 :=
    sub_nonneg.2 (by rw [transformedPotential_apply]; exact half_le_potentialF (hρ1 x hx))
  rw [potentialInvSqShift_eq_of_nonneg hx0, add_sub_cancel, transformedPotential_apply,
    potentialInv_potentialF (hρ1 x hx)]

/-- Elementary algebraic inequality: for `a ≥ 1` and `c ≥ 1`,
`|a - c|² ≤ |(a - 1)² - (c - 1)²|`. -/
theorem density_sub_sq_le_abs_sq_sub_one {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (a - c) ^ 2 ≤ |(a - 1) ^ 2 - (c - 1) ^ 2| := by
  rcases le_total c a with hca | hac
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith

/-- **`C^{1/2}[0, 1]` Hölder regularity of the density `ρ`**: every interior subsonic weak solution
`ρ` is `1/2`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_density {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (_hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) ρ (Set.Icc (0 : ℝ) 1) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hb.mono_exponent (by norm_num)
  have hS_cd := contDiffOn_sq_sub_one hτ hb2 hsol
  have hderiv_cont : ContinuousOn
      (derivWithin (fun x ↦ (ρ x - 1) ^ 2) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hS_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (left_mem_Icc.2 zero_le_one))
  have hS_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(ρ x - 1) ^ 2 - (ρ y - 1) ^ 2| ≤ L * |x - y| := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_derivWithin_le
      (fun z hz ↦ (hasDerivWithinAt_sq_sub_one hτ hb2 hsol z hz).differentiableWithinAt)
      hL (convex_Icc 0 1) hy hx
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  refine ⟨(Real.sqrt L).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg L), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ← Real.sqrt_eq_rpow, Real.dist_eq, Real.dist_eq]
  have hsq : (ρ x - ρ y) ^ 2 ≤ L * |x - y| :=
    (density_sub_sq_le_abs_sq_sub_one (hρ1 x hx) (hρ1 y hy)).trans (hS_lip x hx y hy)
  calc |ρ x - ρ y|
      = Real.sqrt ((ρ x - ρ y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (L * |x - y|) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt L * Real.sqrt |x - y| := Real.sqrt_mul hL0 _

/-- Bundled `TauCeti.HolderSpace (1 / 2) (Set.Icc 0 1) ℝ` representative of the density `ρ`. -/
theorem exists_holderSpace_density {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃ R : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1, R t = ρ t.1 := by
  obtain ⟨K, hK⟩ := holderOnWith_density hτ hb hsub hsol
  let f_bcc : Icc (0 : ℝ) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ ρ t.1, hsol.continuousOn.domRestrict⟩
  have hmem : MemHolder (1 / 2 : ℝ≥0) (f_bcc : Icc (0 : ℝ) 1 → ℝ) :=
    ⟨K, fun s t ↦ hK s s.2 t t.2⟩
  exact ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction f_bcc hmem,
    fun t ↦ TauCeti.HolderSpace.ofBoundedContinuousFunction_apply f_bcc hmem t⟩

/-- **`C^{1, 1/2}[0, 1]` Hölder regularity of the transformed potential `w = F(ρ)`**: the first
derivative `w_x = derivWithin (transformedPotential ρ) (Set.Icc 0 1)` is `1/2`-Hölder continuous on
`[0, 1]`. -/
theorem holderOnWith_derivWithin_transformedPotential {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0)
      (derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hb.mono_exponent (by norm_num)
  obtain ⟨Kρ, hKρ⟩ := holderOnWith_density hτ hb hsub hsol
  have hE_lip := lipschitzOnWith_electricFieldFun hτ hb hsub hsol
  set B := dopingUpper b
  have hB1 : 1 < B := one_lt_dopingUpper hb hsub
  have hB0 : 0 ≤ B := zero_le_one.trans hB1.le
  set M_E : ℝ≥0 := (|electricFieldFun τ b ρ 0| + B).toNNReal
  have hE_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ‖electricFieldFun τ b ρ x‖ ≤ M_E := by
    intro x hx
    have hME_val : (M_E : ℝ) = |electricFieldFun τ b ρ 0| + B :=
      Real.coe_toNNReal _ (by positivity)
    rw [hME_val, Real.norm_eq_abs]
    have hd := hE_lip.dist_le_mul x hx 0 (left_mem_Icc.2 zero_le_one)
    rw [Real.coe_toNNReal B hB0, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg hx.1] at hd
    have hx1 : B * x ≤ B * 1 := mul_le_mul_of_nonneg_left hx.2 hB0
    linarith [abs_sub_abs_le_abs_sub (electricFieldFun τ b ρ x) (electricFieldFun τ b ρ 0)]
  have hE_hold : HolderOnWith ((dopingUpper b).toNNReal + 2 * M_E)
      (1 / 2 : ℝ≥0) (electricFieldFun τ b ρ) (Icc (0 : ℝ) 1) :=
    hE_lip.holderOnWith_of_norm_le hE_bdd (by norm_num)
  have hdr_hold : HolderOnWith ((1 / τ).toNNReal * Kρ) (1 / 2 : ℝ≥0)
      (fun x ↦ 1 / (τ * ρ x)) (Icc (0 : ℝ) 1) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    obtain ⟨hx1, _⟩ := hsol.bounds hτ hb hsub x hx
    obtain ⟨hy1, _⟩ := hsol.bounds hτ hb hsub y hy
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have hdiff : |1 / (τ * ρ x) - 1 / (τ * ρ y)| =
        |ρ y - ρ x| / (τ * ρ x * ρ y) := by
      have hx_pos : 0 < ρ x := zero_lt_one.trans_le hx1
      have hy_pos : 0 < ρ y := zero_lt_one.trans_le hy1
      have hsub_eq : 1 / (τ * ρ x) - 1 / (τ * ρ y) =
          (ρ y - ρ x) / (τ * ρ x * ρ y) := by
        field_simp
      have hden_pos : 0 < τ * ρ x * ρ y := by positivity
      rw [hsub_eq, abs_div, abs_of_pos hden_pos]
    have hden : τ ≤ τ * ρ x * ρ y := by
      have : 1 ≤ ρ x * ρ y := one_le_mul_of_one_le_of_one_le hx1 hy1
      nlinarith
    calc |1 / (τ * ρ x) - 1 / (τ * ρ y)|
        = |ρ y - ρ x| / (τ * ρ x * ρ y) := hdiff
      _ ≤ |ρ y - ρ x| / τ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hτ hden
      _ = 1 / τ * dist (ρ x) (ρ y) := by
          rw [Real.dist_eq, abs_sub_comm]
          ring
      _ ≤ 1 / τ * ((Kρ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hKρ.dist_le hx hy) (by positivity)
      _ = 1 / τ * (Kρ : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring
  have hsub_hold := hE_hold.sub hdr_hold
  refine ⟨(dopingUpper b).toNNReal + 2 * M_E + (1 / τ).toNNReal * Kρ,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [derivWithin_transformedPotential hτ hb2 hsol hx,
    derivWithin_transformedPotential hτ hb2 hsol hy]
  exact hsub_hold.dist_le hx hy

/-- Bundled `TauCeti.HolderSpace (1 / 2) (Set.Icc 0 1) ℝ` representative of `w_x`. -/
theorem exists_holderSpace_derivWithin_transformedPotential {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∃ Wx : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1,
        Wx t = derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) t.1 := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hb.mono_exponent (by norm_num)
  obtain ⟨K, hK⟩ := holderOnWith_derivWithin_transformedPotential hτ hb hsub hsol
  have hcont : ContinuousOn
      (derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (contDiffOn_transformedPotential hτ hb2 hsol).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let f_bcc : Icc (0 : ℝ) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t ↦
      derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) t.1, hcont.domRestrict⟩
  have hmem : MemHolder (1 / 2 : ℝ≥0) (f_bcc : Icc (0 : ℝ) 1 → ℝ) :=
    ⟨K, fun s t ↦ hK s s.2 t t.2⟩
  exact ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction f_bcc hmem,
    fun t ↦ TauCeti.HolderSpace.ofBoundedContinuousFunction_apply f_bcc hmem t⟩

end Papers.arxiv_2409_00990
