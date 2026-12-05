module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghdad Saeedian, Chengyi Tu, Fabio
   Menegazzo, Paolo D'Odorico, Sandro Azaele, Samir Suweis, "Modelling co-evolution of resource
   feedback and social network dynamics in human-environmental systems", arXiv:2403.10938 (v1),
   https://arxiv.org/abs/2403.10938v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10938.Defs
public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Microscopic Master Equation Reduction, Rate Equations, and Simplex Invariance

Formalizes the Kramers--Moyal tensor reduction (Appendix C), direct/indirect transition rates
(Figs. 6--8), exact `EBS` and `QBS` rate-equation derivations, conservation laws,
cooperator-density ODEs and `NS`/`QBS`/`EBS` comparisons (Section 3.3, Appendix H), and positive
invariance of the density simplex, all proved under standard Lean axioms from `Draft.tex`
(`arXiv:2403.10938v1`).
-/

namespace Papers.arxiv_2403_10938

noncomputable section

public section

/-! ### 1. Jump Vectors and Kramers--Moyal Tensor Reduction -/

/-- Unit basis jump vector `r_i^{±}` (`s = 1` or `-1`) in pair-connection space. -/
def unitJumpVec (i : PairType) (s : ℤ) : PairType → ℤ := fun j ↦ if j = i then s else 0

/-- Definitional unfolding of `unitJumpVec`. -/
theorem unitJumpVec_def (i : PairType) (s : ℤ) :
    unitJumpVec i s = fun j ↦ if j = i then s else 0 := by rfl

@[simp] theorem unitJumpVec_self (i : PairType) (s : ℤ) : unitJumpVec i s i = s := by
  rw [unitJumpVec_def]; simp

@[simp] theorem unitJumpVec_ne {i j : PairType} (h : j ≠ i) (s : ℤ) : unitJumpVec i s j = 0 := by
  rw [unitJumpVec_def]; simp [h]

/-- Intensive jump vector `ε_i^{±} = ε * r_i^{±}` for step size `ε = 1 / L`. -/
def intensiveJumpVec (ε : ℝ) (i : PairType) (s : ℤ) (j : PairType) : ℝ :=
  ε * (unitJumpVec i s j : ℝ)

/-- Definitional unfolding of `intensiveJumpVec`. -/
theorem intensiveJumpVec_def (ε : ℝ) (i : PairType) (s : ℤ) (j : PairType) :
    intensiveJumpVec ε i s j = ε * (unitJumpVec i s j : ℝ) := by rfl

@[simp] theorem intensiveJumpVec_self (ε : ℝ) (i : PairType) (s : ℤ) :
    intensiveJumpVec ε i s i = ε * (s : ℝ) := by rw [intensiveJumpVec_def, unitJumpVec_self]

@[simp] theorem intensiveJumpVec_ne (ε : ℝ) {i j : PairType} (h : j ≠ i) (s : ℤ) :
    intensiveJumpVec ε i s j = 0 := by
  rw [intensiveJumpVec_def, unitJumpVec_ne h, Int.cast_zero, mul_zero]

/-- Any product of components of `unitJumpVec i s` along a multi-index with two distinct entries
vanishes. -/
theorem unitJumpVec_prod_eq_zero_of_ne {m : ℕ} {α : Fin m → PairType}
    (h : ∃ k₁ k₂, α k₁ ≠ α k₂) (i : PairType) (s : ℤ) :
    ∏ k : Fin m, (unitJumpVec i s (α k) : ℝ) = 0 := by
  obtain ⟨k₁, k₂, hne⟩ := h
  by_cases h1 : α k₁ = i
  · have h2 : α k₂ ≠ i := fun hk2 ↦ hne (h1.trans hk2.symm)
    exact Finset.prod_eq_zero (Finset.mem_univ k₂) (by simp [h2])
  · exact Finset.prod_eq_zero (Finset.mem_univ k₁) (by simp [h1])

/-- **Kramers--Moyal tensor sum reduction**: for `m ≥ 1`, summing over all
multi-indices `α : Fin m → PairType` collapses to the diagonal `α = fun _ ↦ j`. -/
theorem kramersMoyal_sum_reduction {m : ℕ} (hm : 1 ≤ m) (D : (Fin m → PairType) → ℝ)
    (W : PairType → ℤ → ℝ) :
    ∑ α : Fin m → PairType, D α * (∑ i : PairType, ∑ s ∈ ({1, -1} : Finset ℤ),
        (∏ k : Fin m, (unitJumpVec i s (α k) : ℝ)) * W i s) =
      ∑ j : PairType, D (fun _ ↦ j) * (∑ s ∈ ({1, -1} : Finset ℤ), (s : ℝ) ^ m * W j s) := by
  let diag : PairType → (Fin m → PairType) := fun j _ ↦ j
  let F : (Fin m → PairType) → ℝ := fun α ↦ D α * (∑ i : PairType,
    ∑ s ∈ ({1, -1} : Finset ℤ), (∏ k : Fin m, (unitJumpVec i s (α k) : ℝ)) * W i s)
  have hsub : ∑ α, F α = ∑ α ∈ Finset.univ.image diag, F α := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hα ↦ ?_).symm
    have hdist : ∃ k₁ k₂, α k₁ ≠ α k₂ := by
      by_contra hconst; push Not at hconst; apply hα
      exact Finset.mem_image.mpr ⟨α ⟨0, hm⟩, Finset.mem_univ _, funext fun k ↦ hconst ⟨0, hm⟩ k⟩
    simp [F, unitJumpVec_prod_eq_zero_of_ne hdist]
  rw [hsub, Finset.sum_image (fun _ _ _ _ heq ↦ congrFun heq ⟨0, hm⟩)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F]; congr 1
  rw [Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun s _ ↦ by simp [diag]
  · exact fun i _ hij ↦ Finset.sum_eq_zero fun s _ ↦ by
      simp [diag, hij.symm, Nat.ne_zero_iff_zero_lt.mpr hm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Reduced `m`-th Kramers--Moyal jump moment `A_j^{(m)} = ψ⁺_j + (-1)^m ψ⁻_j`. -/
def kmMoment (m : ℕ) (ψPos ψNeg : PairType → ℝ) (j : PairType) : ℝ :=
  ψPos j + (-1 : ℝ) ^ m * ψNeg j

/-- Definitional unfolding of `kmMoment`. -/
theorem kmMoment_def (m : ℕ) (ψPos ψNeg : PairType → ℝ) (j : PairType) :
    kmMoment m ψPos ψNeg j = ψPos j + (-1 : ℝ) ^ m * ψNeg j := by rfl

/-- First-order Fokker--Planck drift `A_j^{(1)} = ψ⁺_j - ψ⁻_j`. -/
def fpDrift (ψPos ψNeg : PairType → ℝ) (j : PairType) : ℝ := ψPos j - ψNeg j

/-- Definitional unfolding of `fpDrift`. -/
theorem fpDrift_def (ψPos ψNeg : PairType → ℝ) (j : PairType) :
    fpDrift ψPos ψNeg j = ψPos j - ψNeg j := by rfl

/-- Second-order diagonal Fokker--Planck diffusion `A_j^{(2)} = ψ⁺_j + ψ⁻_j`. -/
def fpDiffusion (ψPos ψNeg : PairType → ℝ) (j : PairType) : ℝ := ψPos j + ψNeg j

/-- Definitional unfolding of `fpDiffusion`. -/
theorem fpDiffusion_def (ψPos ψNeg : PairType → ℝ) (j : PairType) :
    fpDiffusion ψPos ψNeg j = ψPos j + ψNeg j := by rfl

theorem kmMoment_one (ψPos ψNeg : PairType → ℝ) (j : PairType) :
    kmMoment 1 ψPos ψNeg j = fpDrift ψPos ψNeg j := by simp only [kmMoment_def, fpDrift_def]; ring

theorem kmMoment_two (ψPos ψNeg : PairType → ℝ) (j : PairType) :
    kmMoment 2 ψPos ψNeg j = fpDiffusion ψPos ψNeg j := by
  simp only [kmMoment_def, fpDiffusion_def]; ring

theorem kmMoment_eq_sum (m : ℕ) (ψPos ψNeg : PairType → ℝ) (j : PairType) :
    kmMoment m ψPos ψNeg j =
      ∑ s ∈ ({1, -1} : Finset ℤ), (s : ℝ) ^ m * (if s = 1 then ψPos j else ψNeg j) := by
  rw [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1} : Finset ℤ)),
    Finset.sum_singleton, kmMoment_def]; simp

/-- **Intensive Kramers--Moyal tensor reduction** (`\label{ME_KM}`,
`Draft.tex`, lines 693--712): scaling unit jump vectors by `ε = 1 / L` reduces the `m`-th
Kramers--Moyal operator `((-1)^m / m!) * ε⁻¹ * ∑_α D_α ∑_{i,±} (∏_k ε_{i,α_k}^±) W_{i,±}`
to `((-1)^m / m!) * ε^(m - 1) * ∑_j D_{j,…,j} ∑_{±} (±1)^m W_{j,±}`. -/
theorem kramersMoyal_intensive_reduction {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : ε ≠ 0)
    (D : (Fin m → PairType) → ℝ) (W : PairType → ℤ → ℝ) :
    ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ε⁻¹ * ∑ α : Fin m → PairType, D α *
        (∑ i : PairType, ∑ s ∈ ({1, -1} : Finset ℤ),
          (∏ k : Fin m, intensiveJumpVec ε i s (α k)) * W i s) =
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ε ^ (m - 1) * ∑ j : PairType, D (fun _ ↦ j) *
        (∑ s ∈ ({1, -1} : Finset ℤ), (s : ℝ) ^ m * W j s) := by
  have hprod : ∀ (α : Fin m → PairType) (i : PairType) (s : ℤ),
      ∏ k : Fin m, intensiveJumpVec ε i s (α k) =
        ε ^ m * ∏ k : Fin m, (unitJumpVec i s (α k) : ℝ) := fun α i s ↦ by
    simp only [intensiveJumpVec_def, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsum :
      ∑ α : Fin m → PairType, D α *
          (∑ i : PairType, ∑ s ∈ ({1, -1} : Finset ℤ),
            (∏ k : Fin m, intensiveJumpVec ε i s (α k)) * W i s) =
        ε ^ m * ∑ α : Fin m → PairType, D α *
          (∑ i : PairType, ∑ s ∈ ({1, -1} : Finset ℤ),
            (∏ k : Fin m, (unitJumpVec i s (α k) : ℝ)) * W i s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_assoc, mul_comm (ε ^ m) (D α), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hprod]
    ring
  have hpow : ε⁻¹ * ε ^ m = ε ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [← mul_assoc, inv_mul_cancel₀ hε, one_mul]
  rw [hsum, kramersMoyal_sum_reduction hm D W, ← mul_assoc, mul_assoc _ ε⁻¹ (ε ^ m), hpow]

/-- Specialization of `kramersMoyal_intensive_reduction` expressing the diagonal jump sum via
`kmMoment m ψPos ψNeg j`. -/
theorem kramersMoyal_intensive_reduction_kmMoment {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : ε ≠ 0)
    (D : (Fin m → PairType) → ℝ) (ψPos ψNeg : PairType → ℝ) :
    ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ε⁻¹ * ∑ α : Fin m → PairType, D α *
        (∑ i : PairType, ∑ s ∈ ({1, -1} : Finset ℤ),
          (∏ k : Fin m, intensiveJumpVec ε i s (α k)) *
            (if s = 1 then ψPos i else ψNeg i)) =
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ε ^ (m - 1) *
        ∑ j : PairType, D (fun _ ↦ j) * kmMoment m ψPos ψNeg j := by
  rw [kramersMoyal_intensive_reduction hm hε]
  simp only [kmMoment_eq_sum]

/-- In the thermodynamic limit `ε → 0`, the Fokker--Planck drift-plus-diffusion term converges
to the deterministic rate-equation drift `A_j^{(1)}`. -/
theorem tendsto_fp_drift_of_eps_zero (ψPos ψNeg diffTerm : PairType → ℝ) (j : PairType) :
    Filter.Tendsto (fun ε ↦ fpDrift ψPos ψNeg j + (ε / 2) * diffTerm j)
      (nhds 0) (nhds (fpDrift ψPos ψNeg j)) := by
  have hc : Continuous (fun ε : ℝ ↦ fpDrift ψPos ψNeg j + (ε / 2) * diffTerm j) :=
    continuous_const.add ((continuous_id.div_const 2).mul continuous_const)
  simpa using hc.tendsto 0

/-! ### 2. Direct and Indirect Microscopic Conversion Rates (`EBS` and `QBS`) -/

/-- Direct conversion rate `w_{src → dst}` in the `EBS` model (Fig. 2(C) and Fig. 6). -/
def ebsDirectRate (R' : ℝ) (ρ : PairType → ℝ) (src dst : PairType) : ℝ :=
  match src, dst with
  | .e, .f | .e, .b => ((1 - R') / 2) * ρ .e | .e, .d => R' * ρ .e
  | .a, .b => (1 - R') * ρ .a | .a, .f => R' * ρ .a
  | .c, .d => R' * ρ .c | .c, .f => (1 - R') * ρ .c | _, _ => 0

/-- Definitional unfolding of `ebsDirectRate`. -/
theorem ebsDirectRate_def (R' : ℝ) (ρ : PairType → ℝ) (src dst : PairType) :
    ebsDirectRate R' ρ src dst = match src, dst with
      | .e, .f | .e, .b => ((1 - R') / 2) * ρ .e | .e, .d => R' * ρ .e
      | .a, .b => (1 - R') * ρ .a | .a, .f => R' * ρ .a
      | .c, .d => R' * ρ .c | .c, .f => (1 - R') * ρ .c | _, _ => 0 := by rfl

/-- Indirect node-update conversion rate `w_{src → dst}^{inc → out}` in `EBS` (Figs. 7--8). -/
def ebsIndirectRate (μ R' : ℝ) (ρ : PairType → ℝ) (src dst inc out : PairType) : ℝ :=
  let c := match inc, out with
    | .a, .f => ρ .a / cooperatorDensity ρ | .b, .e => ρ .b / cooperatorDensity ρ
    | .e, .d => ρ .e / (2 * cooperatorDensity ρ) | .f, .c => ρ .f / (2 * cooperatorDensity ρ)
    | _, _ => 0
  let d := match inc, out with
    | .c, .f => ρ .c / defectorDensity ρ | .d, .e => ρ .d / defectorDensity ρ
    | .e, .b => ρ .e / (2 * defectorDensity ρ) | .f, .a => ρ .f / (2 * defectorDensity ρ)
    | _, _ => 0
  match src, dst with
  | .a, .f => (μ - 1) * R' * ρ .a * c | .e, .d => (μ - 1) * R' * ρ .e * c
  | .c, .f => (μ - 1) * (1 - R') * ρ .c * d | .e, .b => (μ - 1) * ((1 - R') / 2) * ρ .e * d
  | _, _ => 0

/-- Definitional unfolding of `ebsIndirectRate`. -/
theorem ebsIndirectRate_def (μ R' : ℝ) (ρ : PairType → ℝ) (src dst inc out : PairType) :
    ebsIndirectRate μ R' ρ src dst inc out =
      let c := match inc, out with
        | .a, .f => ρ .a / cooperatorDensity ρ | .b, .e => ρ .b / cooperatorDensity ρ
        | .e, .d => ρ .e / (2 * cooperatorDensity ρ) | .f, .c => ρ .f / (2 * cooperatorDensity ρ)
        | _, _ => 0
      let d := match inc, out with
        | .c, .f => ρ .c / defectorDensity ρ | .d, .e => ρ .d / defectorDensity ρ
        | .e, .b => ρ .e / (2 * defectorDensity ρ) | .f, .a => ρ .f / (2 * defectorDensity ρ)
        | _, _ => 0
      match src, dst with
      | .a, .f => (μ - 1) * R' * ρ .a * c | .e, .d => (μ - 1) * R' * ρ .e * c
      | .c, .f => (μ - 1) * (1 - R') * ρ .c * d | .e, .b => (μ - 1) * ((1 - R') / 2) * ρ .e * d
      | _, _ => 0 := by rfl

/-- Total incoming transition rate `ψ₀(ρ, ε_j^+)` for pair-connection `j` in `EBS`. -/
def ebsPsiPlus (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) : ℝ :=
  (∑ ν ∈ ({.a, .c, .e} : Finset PairType), ebsDirectRate R' ρ ν j) +
    ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
      ∑ i : PairType, ebsIndirectRate μ R' ρ ν ω i j

/-- Definitional unfolding of `ebsPsiPlus`. -/
theorem ebsPsiPlus_def (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) :
    ebsPsiPlus μ R' ρ j = (∑ ν ∈ ({.a, .c, .e} : Finset PairType), ebsDirectRate R' ρ ν j) +
      ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
        ∑ i : PairType, ebsIndirectRate μ R' ρ ν ω i j := by rfl

/-- Total outgoing transition rate `ψ₀(ρ, ε_j^-)` for pair-connection `j` in `EBS`. -/
def ebsPsiMinus (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) : ℝ :=
  (∑ ω ∈ ({.b, .d, .f} : Finset PairType), ebsDirectRate R' ρ j ω) +
    ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
      ∑ i : PairType, ebsIndirectRate μ R' ρ ν ω j i

/-- Definitional unfolding of `ebsPsiMinus`. -/
theorem ebsPsiMinus_def (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) :
    ebsPsiMinus μ R' ρ j = (∑ ω ∈ ({.b, .d, .f} : Finset PairType), ebsDirectRate R' ρ j ω) +
      ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
        ∑ i : PairType, ebsIndirectRate μ R' ρ ν ω j i := by rfl

private theorem sum_negPairTypes (f : PairType → ℝ) :
    ∑ ν ∈ ({.a, .c, .e} : Finset PairType), f ν = f .a + f .c + f .e := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private theorem sum_posPairTypes (f : PairType → ℝ) :
    ∑ ω ∈ ({.b, .d, .f} : Finset PairType), f ω = f .b + f .d + f .f := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Explicit expansion of `ψ₀(ρ, ε_e^+) - ψ₀(ρ, ε_e^-)` (`Draft.tex`, lines 776--777). -/
theorem ebsPsiPlus_sub_ebsPsiMinus_e_eq (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsPsiPlus μ R' ρ .e - ebsPsiMinus μ R' ρ .e =
      (ebsIndirectRate μ R' ρ .a .f .b .e + ebsIndirectRate μ R' ρ .c .f .d .e +
        ebsIndirectRate μ R' ρ .e .b .d .e + ebsIndirectRate μ R' ρ .e .d .b .e) -
      ((ebsDirectRate R' ρ .e .f + ebsDirectRate R' ρ .e .b + ebsDirectRate R' ρ .e .d) +
        (ebsIndirectRate μ R' ρ .a .f .e .d + ebsIndirectRate μ R' ρ .c .f .e .b +
          ebsIndirectRate μ R' ρ .e .b .e .b + ebsIndirectRate μ R' ρ .e .d .e .d)) := by
  simp only [ebsPsiPlus_def, ebsPsiMinus_def, sum_negPairTypes, sum_posPairTypes, sum_pairType,
    ebsDirectRate_def, ebsIndirectRate_def]; ring

/-- The net jump drift `ebsPsiPlus - ebsPsiMinus` equals the macroscopic `EBS` vector field
`ebsRateRHS`. -/
theorem ebsPsiPlus_sub_ebsPsiMinus_eq_ebsRateRHS (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) :
    ebsPsiPlus μ R' ρ j - ebsPsiMinus μ R' ρ j = ebsRateRHS μ R' ρ j := by
  cases j <;> simp only [ebsPsiPlus_def, ebsPsiMinus_def, sum_negPairTypes, sum_posPairTypes,
    sum_pairType, ebsDirectRate_def, ebsIndirectRate_def, ebsRateRHS_a, ebsRateRHS_b,
    ebsRateRHS_c, ebsRateRHS_d, ebsRateRHS_e, ebsRateRHS_f, div_eq_mul_inv, mul_inv] <;> ring

/-- Direct conversion rate `w_{src → dst}` in the `QBS` model (Fig. 2(B)). -/
def qbsDirectRate (R' : ℝ) (ρ : PairType → ℝ) (src dst : PairType) : ℝ :=
  match src, dst with
  | .a, .f => R' * ρ .a | .c, .f => (1 - R') * ρ .c
  | .e, .b => (1 - R') * ρ .e | .e, .d => R' * ρ .e | _, _ => 0

/-- Definitional unfolding of `qbsDirectRate`. -/
theorem qbsDirectRate_def (R' : ℝ) (ρ : PairType → ℝ) (src dst : PairType) :
    qbsDirectRate R' ρ src dst = match src, dst with
      | .a, .f => R' * ρ .a | .c, .f => (1 - R') * ρ .c
      | .e, .b => (1 - R') * ρ .e | .e, .d => R' * ρ .e | _, _ => 0 := by rfl

/-- Indirect node-update conversion rate `w_{src → dst}^{inc → out}` in `QBS`. -/
def qbsIndirectRate (μ R' : ℝ) (ρ : PairType → ℝ) (src dst inc out : PairType) : ℝ :=
  let c := match inc, out with
    | .a, .f => ρ .a / cooperatorDensity ρ | .b, .e => ρ .b / cooperatorDensity ρ
    | .e, .d => ρ .e / (2 * cooperatorDensity ρ) | .f, .c => ρ .f / (2 * cooperatorDensity ρ)
    | _, _ => 0
  let d := match inc, out with
    | .c, .f => ρ .c / defectorDensity ρ | .d, .e => ρ .d / defectorDensity ρ
    | .e, .b => ρ .e / (2 * defectorDensity ρ) | .f, .a => ρ .f / (2 * defectorDensity ρ)
    | _, _ => 0
  match src, dst with
  | .a, .f => (μ - 1) * R' * ρ .a * c | .e, .d => (μ - 1) * R' * ρ .e * c
  | .c, .f => (μ - 1) * (1 - R') * ρ .c * d | .e, .b => (μ - 1) * (1 - R') * ρ .e * d
  | _, _ => 0

/-- Definitional unfolding of `qbsIndirectRate`. -/
theorem qbsIndirectRate_def (μ R' : ℝ) (ρ : PairType → ℝ) (src dst inc out : PairType) :
    qbsIndirectRate μ R' ρ src dst inc out =
      let c := match inc, out with
        | .a, .f => ρ .a / cooperatorDensity ρ | .b, .e => ρ .b / cooperatorDensity ρ
        | .e, .d => ρ .e / (2 * cooperatorDensity ρ) | .f, .c => ρ .f / (2 * cooperatorDensity ρ)
        | _, _ => 0
      let d := match inc, out with
        | .c, .f => ρ .c / defectorDensity ρ | .d, .e => ρ .d / defectorDensity ρ
        | .e, .b => ρ .e / (2 * defectorDensity ρ) | .f, .a => ρ .f / (2 * defectorDensity ρ)
        | _, _ => 0
      match src, dst with
      | .a, .f => (μ - 1) * R' * ρ .a * c | .e, .d => (μ - 1) * R' * ρ .e * c
      | .c, .f => (μ - 1) * (1 - R') * ρ .c * d | .e, .b => (μ - 1) * (1 - R') * ρ .e * d
      | _, _ => 0 := by rfl

/-- Total incoming transition rate `ψ₀(ρ, ε_j^+)` for pair-connection `j` in `QBS`. -/
def qbsPsiPlus (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) : ℝ :=
  (∑ ν ∈ ({.a, .c, .e} : Finset PairType), qbsDirectRate R' ρ ν j) +
    ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
      ∑ i : PairType, qbsIndirectRate μ R' ρ ν ω i j

/-- Definitional unfolding of `qbsPsiPlus`. -/
theorem qbsPsiPlus_def (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) :
    qbsPsiPlus μ R' ρ j = (∑ ν ∈ ({.a, .c, .e} : Finset PairType), qbsDirectRate R' ρ ν j) +
      ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
        ∑ i : PairType, qbsIndirectRate μ R' ρ ν ω i j := by rfl

/-- Total outgoing transition rate `ψ₀(ρ, ε_j^-)` for pair-connection `j` in `QBS`. -/
def qbsPsiMinus (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) : ℝ :=
  (∑ ω ∈ ({.b, .d, .f} : Finset PairType), qbsDirectRate R' ρ j ω) +
    ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
      ∑ i : PairType, qbsIndirectRate μ R' ρ ν ω j i

/-- Definitional unfolding of `qbsPsiMinus`. -/
theorem qbsPsiMinus_def (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) :
    qbsPsiMinus μ R' ρ j = (∑ ω ∈ ({.b, .d, .f} : Finset PairType), qbsDirectRate R' ρ j ω) +
      ∑ ν ∈ ({.a, .c, .e} : Finset PairType), ∑ ω ∈ ({.b, .d, .f} : Finset PairType),
        ∑ i : PairType, qbsIndirectRate μ R' ρ ν ω j i := by rfl

/-- Explicit 4-in-minus-7-out expansion of `qbsPsiPlus μ R' ρ .e - qbsPsiMinus μ R' ρ .e`
analogous to `ebsPsiPlus_sub_ebsPsiMinus_e_eq`. -/
theorem qbsPsiPlus_sub_qbsPsiMinus_e_eq (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsPsiPlus μ R' ρ .e - qbsPsiMinus μ R' ρ .e =
      (qbsIndirectRate μ R' ρ .a .f .b .e + qbsIndirectRate μ R' ρ .c .f .d .e +
        qbsIndirectRate μ R' ρ .e .b .d .e + qbsIndirectRate μ R' ρ .e .d .b .e) -
      ((qbsDirectRate R' ρ .e .f + qbsDirectRate R' ρ .e .b + qbsDirectRate R' ρ .e .d) +
        (qbsIndirectRate μ R' ρ .a .f .e .d + qbsIndirectRate μ R' ρ .c .f .e .b +
          qbsIndirectRate μ R' ρ .e .b .e .b + qbsIndirectRate μ R' ρ .e .d .e .d)) := by
  simp only [qbsPsiPlus_def, qbsPsiMinus_def, sum_negPairTypes, sum_posPairTypes, sum_pairType,
    qbsDirectRate_def, qbsIndirectRate_def]; ring

/-- The net jump drift `qbsPsiPlus - qbsPsiMinus` equals the macroscopic `QBS` vector field
`qbsRateRHS`. -/
theorem qbsPsiPlus_sub_qbsPsiMinus_eq_qbsRateRHS (μ R' : ℝ) (ρ : PairType → ℝ) (j : PairType) :
    qbsPsiPlus μ R' ρ j - qbsPsiMinus μ R' ρ j = qbsRateRHS μ R' ρ j := by
  cases j <;> simp only [qbsPsiPlus_def, qbsPsiMinus_def, sum_negPairTypes, sum_posPairTypes,
    sum_pairType, qbsDirectRate_def, qbsIndirectRate_def, qbsRateRHS_a, qbsRateRHS_b,
    qbsRateRHS_c, qbsRateRHS_d, qbsRateRHS_e, qbsRateRHS_f, div_eq_mul_inv, mul_inv] <;> ring

/-! ### 3. Conservation Laws, Derivative Identities, and Absorbing States -/

/-- The `EBS` vector field preserves the total pair-connection density (`∑ i, ebsRateRHS = 0`). -/
theorem sum_ebsRateRHS_eq_zero (μ R' : ℝ) {ρ : PairType → ℝ}
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    ∑ i : PairType, ebsRateRHS μ R' ρ i = 0 := by
  simp only [sum_pairType, ebsRateRHS_a, ebsRateRHS_b, ebsRateRHS_c, ebsRateRHS_d,
    ebsRateRHS_e, ebsRateRHS_f]; field_simp; ring

/-- The `QBS` vector field preserves the total pair-connection density (`∑ i, qbsRateRHS = 0`). -/
theorem sum_qbsRateRHS_eq_zero (μ R' : ℝ) {ρ : PairType → ℝ}
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    ∑ i : PairType, qbsRateRHS μ R' ρ i = 0 := by
  simp only [sum_pairType, qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_c, qbsRateRHS_d,
    qbsRateRHS_e, qbsRateRHS_f]; field_simp; ring

/-- Reduced cooperator-density derivative identity for `EBS`. -/
theorem ebs_cooperatorDensity_deriv (μ R' : ℝ) {ρ : PairType → ℝ}
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    ebsRateRHS μ R' ρ .a + ebsRateRHS μ R' ρ .b +
        (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 =
      μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e / 2)) := by
  simp only [ebsRateRHS_a, ebsRateRHS_b, ebsRateRHS_e, ebsRateRHS_f]
  field_simp; simp only [cooperatorDensity_def, defectorDensity_def]; ring

/-- Reduced cooperator-density derivative identity for `QBS`. -/
theorem qbs_cooperatorDensity_deriv (μ R' : ℝ) {ρ : PairType → ℝ}
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    qbsRateRHS μ R' ρ .a + qbsRateRHS μ R' ρ .b +
        (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2 =
      μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e)) := by
  simp only [qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_e, qbsRateRHS_f]
  field_simp; simp only [cooperatorDensity_def, defectorDensity_def]; ring

/-- Every state with `ρ_a = ρ_c = ρ_e = 0` is an absorbing steady state of `EBS`. -/
theorem ebsRateRHS_eq_zero_of_absorbing (μ R' : ℝ) {ρ : PairType → ℝ}
    (habs : ρ .a = 0 ∧ ρ .c = 0 ∧ ρ .e = 0) (i : PairType) : ebsRateRHS μ R' ρ i = 0 := by
  cases i <;> simp [habs.1, habs.2.1, habs.2.2]

/-- Every state with `ρ_a = ρ_c = ρ_e = 0` is an absorbing steady state of `QBS`. -/
theorem qbsRateRHS_eq_zero_of_absorbing (μ R' : ℝ) {ρ : PairType → ℝ}
    (habs : ρ .a = 0 ∧ ρ .c = 0 ∧ ρ .e = 0) (i : PairType) : qbsRateRHS μ R' ρ i = 0 := by
  cases i <;> simp [habs.1, habs.2.1, habs.2.2]

private def genRateRHS (ca cc cba cbe cdc ke cfe μ R' : ℝ)
    (ρ : PairType → ℝ) : PairType → ℝ
  | .a => -ca * ρ .a + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .a +
      ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ke * ρ .e) * ρ .f)
  | .b => cba * ρ .a + cbe * ρ .e + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .b +
      ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ke * ρ .e) * ρ .e)
  | .c => -cc * ρ .c + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) * (ρ .a + ρ .e) * ρ .f -
      ((1 - R') / defectorDensity ρ) * (ρ .c + ke * ρ .e) * ρ .c)
  | .d => cdc * ρ .c + R' * ρ .e + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) *
      (ρ .a + ρ .e) * ρ .e - ((1 - R') / defectorDensity ρ) * (ρ .c + ke * ρ .e) * ρ .d)
  | .e => -ρ .e + (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .b - ρ .e / 2) +
      ((1 - R') / defectorDensity ρ) * (ρ .c + ke * ρ .e) * (ρ .d - ρ .e / 2))
  | .f => R' * ρ .a + (1 - R') * ρ .c + cfe * ρ .e + (μ - 1) *
      ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .a - ρ .f / 2) +
        ((1 - R') / defectorDensity ρ) * (ρ .c + ke * ρ .e) * (ρ .c - ρ .f / 2))

private theorem ebsRateRHS_eq_genRateRHS (μ R' : ℝ) (ρ : PairType → ℝ) (i : PairType) :
    ebsRateRHS μ R' ρ i =
      genRateRHS 1 1 (1 - R') ((1 - R') / 2) R' (1 / 2) ((1 - R') / 2) μ R' ρ i := by
  cases i <;> (simp only [ebsRateRHS_a, ebsRateRHS_b, ebsRateRHS_c, ebsRateRHS_d, ebsRateRHS_e,
    ebsRateRHS_f, genRateRHS]; ring)

private theorem qbsRateRHS_eq_genRateRHS (μ R' : ℝ) (ρ : PairType → ℝ) (i : PairType) :
    qbsRateRHS μ R' ρ i = genRateRHS R' (1 - R') 0 (1 - R') 0 1 0 μ R' ρ i := by
  cases i <;> (simp only [qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_c, qbsRateRHS_d, qbsRateRHS_e,
    qbsRateRHS_f, genRateRHS]; ring)

private theorem genRateRHS_nonneg_of_eq_zero {ca cc cba cbe cdc ke cfe μ R' : ℝ}
    {ρ : PairType → ℝ} {i : PairType} (hcba : 0 ≤ cba) (hcbe : 0 ≤ cbe) (hcdc : 0 ≤ cdc)
    (hke : 0 ≤ ke) (hcfe : 0 ≤ cfe) (hnn : ∀ j, 0 ≤ ρ j) (hx : 0 < cooperatorDensity ρ)
    (hφ : 0 < defectorDensity ρ) (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hμ : 1 ≤ μ) (hi : ρ i = 0) :
    0 ≤ genRateRHS ca cc cba cbe cdc ke cfe μ R' ρ i := by
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1; have hμ1 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
  have h_ae : 0 ≤ ρ .a + ρ .e := add_nonneg (hnn .a) (hnn .e)
  have h_ce : 0 ≤ ρ .c + ke * ρ .e := add_nonneg (hnn .c) (mul_nonneg hke (hnn .e))
  have ha := hnn .a; have hb := hnn .b; have hc := hnn .c; have hd := hnn .d
  have he := hnn .e; have hf := hnn .f; have hx0 := hx.le; have hφ0 := hφ.le
  cases i <;> simp only [genRateRHS, hi, neg_zero, mul_zero, zero_add, add_zero, zero_div,
    sub_zero] <;> positivity

/-- Inward-pointing boundary condition on the nonnegative orthant for `EBS`. -/
theorem ebsRateRHS_nonneg_of_eq_zero {μ R' : ℝ} {ρ : PairType → ℝ} {i : PairType}
    (hnn : ∀ j, 0 ≤ ρ j) (hx : 0 < cooperatorDensity ρ) (hφ : 0 < defectorDensity ρ)
    (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hμ : 1 ≤ μ) (hi : ρ i = 0) :
    0 ≤ ebsRateRHS μ R' ρ i :=
  ebsRateRHS_eq_genRateRHS μ R' ρ i ▸ genRateRHS_nonneg_of_eq_zero (by linarith) (by linarith)
    hR0 (by norm_num) (by linarith) hnn hx hφ hR0 hR1 hμ hi

/-- Inward-pointing boundary condition on the nonnegative orthant for `QBS`. -/
theorem qbsRateRHS_nonneg_of_eq_zero {μ R' : ℝ} {ρ : PairType → ℝ} {i : PairType}
    (hnn : ∀ j, 0 ≤ ρ j) (hx : 0 < cooperatorDensity ρ) (hφ : 0 < defectorDensity ρ)
    (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hμ : 1 ≤ μ) (hi : ρ i = 0) :
    0 ≤ qbsRateRHS μ R' ρ i :=
  qbsRateRHS_eq_genRateRHS μ R' ρ i ▸ genRateRHS_nonneg_of_eq_zero le_rfl (by linarith) le_rfl
    zero_le_one le_rfl hnn hx hφ hR0 hR1 hμ hi

/-! ### 4. Positive Invariance of the Density Simplex (`EBS` and `QBS`) -/

private theorem hasDerivAt_min_zero_sq (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[nhds u] (fun x : ℝ ↦ x ^ 2) := by
      filter_upwards [Iio_mem_nhds hu] with x hx; rw [min_eq_left hx.le]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    rw [min_eq_left hu.le]; exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.eventually_nhds_iff.mpr ⟨c, hc, fun h hh ↦ hh⟩] with h hh
    have hmin : |min h 0| ≤ |h| := by rcases le_total h 0 with h0 | h0 <;> simp [h0]
    have hh_lt : |h| ≤ c := by simpa [Real.dist_eq] using hh.le
    simpa [Real.norm_eq_abs, sq] using (mul_le_mul hmin hmin (abs_nonneg _)
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hh_lt (abs_nonneg _))
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[nhds u] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx; simp [hx.le]
    rw [min_eq_right hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private theorem neg_self_term_le {a c M W0 : ℝ} (hc : |c| ≤ M) (ha : (min a 0) ^ 2 ≤ W0) :
    2 * min a 0 * (c * a) ≤ 2 * M * W0 := by
  have hM0 : 0 ≤ M := (abs_nonneg c).trans hc
  have hma : min a 0 * a = (min a 0) ^ 2 := by rcases le_total a 0 with h | h <;> simp [h, sq]
  calc 2 * min a 0 * (c * a) = 2 * c * (min a 0) ^ 2 := by rw [← hma]; ring
    _ ≤ 2 * M * (min a 0) ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_abs_self c).trans hc) zero_le_two) (sq_nonneg _)
    _ ≤ 2 * M * W0 := mul_le_mul_of_nonneg_left ha (by positivity)

private theorem neg_lin_term_le {a b c M W0 : ℝ} (hc0 : 0 ≤ c) (hcM : c ≤ M)
    (ha : (min a 0) ^ 2 ≤ W0) (hb : (min b 0) ^ 2 ≤ W0) : 2 * min a 0 * (c * b) ≤ 2 * M * W0 := by
  have hM0 : 0 ≤ M := hc0.trans hcM; have hW0 : 0 ≤ W0 := (sq_nonneg _).trans ha
  rcases le_total b 0 with hb0 | hb0
  · have hb' : (min b 0) ^ 2 = b ^ 2 := by rw [min_eq_left hb0]
    have h2 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (min_le_right a 0)) hb0
    have h3 : 2 * min a 0 * b ≤ 2 * W0 := by nlinarith [sq_nonneg (min a 0 - b)]
    nlinarith [mul_le_mul hcM h3 h2 hM0]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (min_le_right a 0)) (mul_nonneg hc0 hb0), mul_nonneg hM0 hW0]

private theorem neg_quad_term_le {a u v c N B W0 : ℝ} (hc0 : 0 ≤ c) (hcN : c ≤ N)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (ha : (min a 0) ^ 2 ≤ W0)
    (hmu : (min u 0) ^ 2 ≤ W0) (hmv : (min v 0) ^ 2 ≤ W0) :
    2 * min a 0 * (c * (u * v)) ≤ 4 * N * B * W0 := by
  have hB0 : 0 ≤ B := (abs_nonneg u).trans hu; have hN0 : 0 ≤ N := hc0.trans hcN
  have hW0 : 0 ≤ W0 := (sq_nonneg _).trans ha; have hma : min a 0 ≤ 0 := min_le_right a 0
  have hnp : ∀ {x y : ℝ}, x ≤ 0 → 0 ≤ y → |y| ≤ B → (min x 0) ^ 2 ≤ W0 →
      2 * min a 0 * (c * (x * y)) ≤ 4 * N * B * W0 := fun {x y} hx0 hy0 hyB hmx ↦ by
    have hx' : (min x 0) ^ 2 = x ^ 2 := by rw [min_eq_left hx0]
    have h2 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two hma) hx0
    have h3 : 2 * min a 0 * x ≤ 2 * W0 := by nlinarith [sq_nonneg (min a 0 - x)]
    have h4 := mul_le_mul (mul_le_mul hcN ((le_abs_self y).trans hyB) hy0 hN0) h3 h2
      (mul_nonneg hN0 hB0)
    nlinarith [mul_nonneg (mul_nonneg hN0 hB0) hW0]
  rcases le_total u 0 with hu0 | hu0 <;> rcases le_total v 0 with hv0 | hv0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hma)
      (mul_nonneg hc0 (mul_nonneg_of_nonpos_of_nonpos hu0 hv0)),
      mul_nonneg (mul_nonneg hN0 hB0) hW0]
  · exact hnp hu0 hv0 hv hmu
  · simpa only [mul_comm u v] using hnp hv0 hu0 hu hmv
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hma)
      (mul_nonneg hc0 (mul_nonneg hu0 hv0)), mul_nonneg (mul_nonneg hN0 hB0) hW0]

private theorem simplex_nonneg_and_sum_one {v : ℝ → PairType → ℝ} {ρ : ℝ → PairType → ℝ}
    (hρ0 : ρ 0 ∈ densitySimplex) (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (v t) t)
    (hsum0 : ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : PairType, v t i = 0)
    (hbound : ∀ T : ℝ, 0 < T → ∃ K : ℝ, ∀ s ∈ Set.Ico 0 T,
      ∑ i : PairType, 2 * min (ρ s i) 0 * v s i ≤ K * ∑ i : PairType, (min (ρ s i) 0) ^ 2) :
    ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex := by
  intro t₀ ht₀; rw [mem_densitySimplex_iff]
  have hp : ∀ i s, s ∈ Set.Ici (0 : ℝ) → HasDerivAt (fun r ↦ ρ r i) (v s i) s := fun i s hs ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairType ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      s (hderiv s hs)
  have hsum_d : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r ↦ ∑ i : PairType, ρ r i) 0 s :=
    fun s hs ↦ hsum0 s hs ▸ HasDerivAt.fun_sum fun i _ ↦ hp i s hs
  have hS0 : ∑ i : PairType, ρ 0 i = 1 := ((mem_densitySimplex_iff (ρ 0)).mp hρ0).2
  have hS_le : ∑ i, ρ t₀ i ≤ 1 := sub_nonpos.mp <| ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (y := fun r ↦ ∑ i, ρ r i - 1) (y' := fun _ ↦ 0) (B := 0) (fun s hs ↦
      (hsum_d s hs).continuousAt.continuousWithinAt.sub continuousWithinAt_const)
    (fun s hs ↦ ((hsum_d s hs).sub_const 1).hasDerivWithinAt) (by simp [hS0])
    (fun _ _ _ ↦ le_rfl) t₀ ht₀
  have hS_ge : 1 ≤ ∑ i, ρ t₀ i := sub_nonpos.mp <| ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (y := fun r ↦ 1 - ∑ i, ρ r i) (y' := fun _ ↦ 0) (B := 0) (fun s hs ↦
      continuousWithinAt_const.sub (hsum_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by simpa using ((hsum_d s hs).const_sub 1).hasDerivWithinAt) (by simp [hS0])
    (fun _ _ _ ↦ le_rfl) t₀ ht₀
  refine ⟨fun i ↦ ?_, le_antisymm hS_le hS_ge⟩
  let W : ℝ → ℝ := fun r ↦ ∑ j : PairType, (min (ρ r j) 0) ^ 2
  let W' : ℝ → ℝ := fun r ↦ ∑ j : PairType, 2 * min (ρ r j) 0 * v r j
  have hW_d : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt W (W' s) s := fun s hs ↦
    HasDerivAt.fun_sum fun j _ ↦ by
      change HasDerivAt ((fun x : ℝ ↦ (min x 0) ^ 2) ∘ (fun r ↦ ρ r j)) _ s
      exact (hasDerivAt_min_zero_sq (ρ s j)).comp s (hp j s hs)
  obtain ⟨K, hK⟩ := hbound (t₀ + 1) (by linarith [show 0 ≤ t₀ from ht₀])
  let y : ℝ → ℝ := fun r ↦ W r * Real.exp (-K * r)
  have hy_d : ∀ s ∈ Set.Ico 0 (t₀ + 1),
      HasDerivAt y ((W' s - K * W s) * Real.exp (-K * s)) s := fun s hs ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -K * r) (-K) s := by
      simpa using (hasDerivAt_id s).const_mul (-K)
    exact ((hW_d s hs.1).mul hl.exp).congr_deriv (by ring)
  have hy0 : y 0 ≤ 0 := by
    have hW0 : W 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [min_eq_right (((mem_densitySimplex_iff (ρ 0)).mp hρ0).1 j), sq, mul_zero]
    simp [y, hW0]
  have hy_le : y t₀ ≤ 0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := y)
    (y' := fun s ↦ (W' s - K * W s) * Real.exp (-K * s)) (T := t₀ + 1) (B := 0)
    (fun s hs ↦ (hy_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hy_d s hs).hasDerivWithinAt) hy0
    (fun s hs _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hK s hs))
      (Real.exp_pos _).le) t₀ ⟨ht₀, by linarith⟩
  have hW_le : W t₀ ≤ 0 := by
    by_contra hgt; have : 0 < y t₀ := mul_pos (not_le.mp hgt) (Real.exp_pos _); linarith
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (le_antisymm hW_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) i (Finset.mem_univ i)))

private theorem exists_Icc_bounds_of_continuousOn {ρ : ℝ → PairType → ℝ} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn ρ (Set.Ici 0))
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), 0 < cooperatorDensity (ρ t))
    (hφ : ∀ t ∈ Set.Ici (0 : ℝ), 0 < defectorDensity (ρ t)) :
    ∃ cx cφ B : ℝ, 0 < cx ∧ 0 < cφ ∧ 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 T,
      cx ≤ cooperatorDensity (ρ s) ∧ cφ ≤ defectorDensity (ρ s) ∧ ∀ j, |ρ s j| ≤ B := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  have hpi : ∀ j, ContinuousOn (fun s ↦ ρ s j) (Set.Icc 0 T) := fun j ↦
    (continuous_apply j).comp_continuousOn (hcont.mono Set.Icc_subset_Ici_self)
  have hcx : ContinuousOn (fun s ↦ cooperatorDensity (ρ s)) (Set.Icc 0 T) := by
    simp only [cooperatorDensity_def]
    exact ((hpi .a).add (hpi .b)).add (((hpi .e).add (hpi .f)).div_const 2)
  have hcφ : ContinuousOn (fun s ↦ defectorDensity (ρ s)) (Set.Icc 0 T) := by
    simp only [defectorDensity_def]
    exact ((hpi .c).add (hpi .d)).add (((hpi .e).add (hpi .f)).div_const 2)
  have hB : ContinuousOn (fun s ↦ ∑ j, |ρ s j|) (Set.Icc 0 T) := by
    simp only [sum_pairType]
    exact (((((hpi .a).abs.add (hpi .b).abs).add (hpi .c).abs).add (hpi .d).abs).add
      (hpi .e).abs).add (hpi .f).abs
  obtain ⟨sx, hsx, hminx⟩ := isCompact_Icc.exists_isMinOn hne hcx
  obtain ⟨sφ, hsφ, hminφ⟩ := isCompact_Icc.exists_isMinOn hne hcφ
  obtain ⟨sB, _, hmaxB⟩ := isCompact_Icc.exists_isMaxOn hne hB
  exact ⟨_, _, _, hx sx hsx.1, hφ sφ hsφ.1, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun s hs ↦ ⟨hminx hs, hminφ hs, fun j ↦
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (hmaxB hs)⟩⟩

private def Coeffs01 (ca cc cba cbe cdc ke cfe : ℝ) : Prop :=
  (0 ≤ ca ∧ ca ≤ 1) ∧ (0 ≤ cc ∧ cc ≤ 1) ∧ (0 ≤ cba ∧ cba ≤ 1) ∧
  (0 ≤ cbe ∧ cbe ≤ 1) ∧ (0 ≤ cdc ∧ cdc ≤ 1) ∧ (0 ≤ ke ∧ ke ≤ 1) ∧ (0 ≤ cfe ∧ cfe ≤ 1)

private theorem genRateRHS_neg_deriv_bound {ca cc cba cbe cdc ke cfe μ R' cx cφ B : ℝ}
    {ρ : PairType → ℝ} (hc : Coeffs01 ca cc cba cbe cdc ke cfe) (hμ : 1 ≤ μ)
    (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hcx : 0 < cx) (hcφ : 0 < cφ)
    (hx : cx ≤ cooperatorDensity ρ) (hφ : cφ ≤ defectorDensity ρ) (hB : ∀ j, |ρ j| ≤ B) :
    let W0 := ∑ i : PairType, (min (ρ i) 0) ^ 2; let N0 := (μ - 1) * (1 / cx + 1 / cφ)
    let M := 1 + N0 * (2 * B + 1)
    ∑ i : PairType, 2 * min (ρ i) 0 * genRateRHS ca cc cba cbe cdc ke cfe μ R' ρ i ≤
      (30 * M + 64 * N0 * B) * W0 := by
  intro W0 N0 M; rcases hc with ⟨hca, hcc, hcba, hcbe, hcdc, hke, hcfe⟩
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1; have hμ1 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
  have hB0 : 0 ≤ B := (abs_nonneg (ρ .a)).trans (hB .a); have hN0 : 0 ≤ N0 := by positivity
  have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
  let rx := (μ - 1) * (R' / cooperatorDensity ρ)
  let rφ := (μ - 1) * ((1 - R') / defectorDensity ρ)
  have hrx : rx ≤ N0 := (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hR1 hcx hx) hμ1).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg zero_le_one hcφ.le)) hμ1)
  have hrφ : rφ ≤ N0 :=
    (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (by linarith) hcφ hφ) hμ1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg zero_le_one hcx.le)) hμ1)
  have hrx_nn : 0 ≤ rx := by have := hcx.trans_le hx; positivity
  have hrφ_nn : 0 ≤ rφ := by have := hcφ.trans_le hφ; positivity
  have hrx2_nn : 0 ≤ rx / 2 := div_nonneg hrx_nn zero_le_two
  have hrφ2_nn : 0 ≤ rφ / 2 := div_nonneg hrφ_nn zero_le_two
  have hrx2 : rx / 2 ≤ N0 := by linarith only [hrx, hrx_nn]
  have hrφ2 : rφ / 2 ≤ N0 := by linarith only [hrφ, hrφ_nn]
  have hkrφ : rφ * ke ≤ N0 := (mul_le_mul hrφ hke.2 hke.1 hN0).trans_eq (mul_one _)
  have hkrφ2 : (rφ / 2) * ke ≤ N0 := (mul_le_mul hrφ2 hke.2 hke.1 hN0).trans_eq (mul_one _)
  have hkrφ_nn : 0 ≤ rφ * ke := mul_nonneg hrφ_nn hke.1
  have hkrφ2_nn : 0 ≤ (rφ / 2) * ke := mul_nonneg hrφ2_nn hke.1
  have hsq : ∀ j, (min (ρ j) 0) ^ 2 ≤ W0 := fun j ↦
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (min (ρ k) 0)) (Finset.mem_univ j)
  have hae : |ρ .a + ρ .e| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [hB .a, hB .e])
  have hce : |ρ .c + ke * ρ .e| ≤ 2 * B := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_of_nonneg hke.1]; nlinarith [hB .c, hB .e, hke.2, abs_nonneg (ρ .e)]
  let d : PairType → ℝ := fun i ↦ 2 * min (ρ i) 0
  have hS : ∀ (c0 p q : ℝ), 0 ≤ c0 → c0 ≤ 1 → 0 ≤ p → 0 ≤ q → p + q ≤ N0 → ∀ j,
      d j * (-(c0 + p * (ρ .a + ρ .e) + q * (ρ .c + ke * ρ .e)) * ρ j) ≤ 2 * M * W0 :=
    fun c0 p q hc0 hc1 hp0 hq0 hpq j ↦ by
      refine neg_self_term_le ?_ (hsq j); rw [abs_neg]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      rw [abs_of_nonneg hc0, abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hq0]; dsimp only [M]
      nlinarith only [hc1, mul_le_mul_of_nonneg_left hae hp0, mul_le_mul_of_nonneg_left hce hq0,
        hpq, hB0, hN0]
  have hL : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ i j, d i * (c * ρ j) ≤ 2 * M * W0 :=
    fun hc0 hc1 i j ↦ neg_lin_term_le hc0 (hc1.trans hM1) (hsq i) (hsq j)
  have hQ : ∀ {c : ℝ}, 0 ≤ c → c ≤ N0 → ∀ i u v, d i * (c * (ρ u * ρ v)) ≤ 4 * N0 * B * W0 :=
    fun hc0 hcN i u v ↦ neg_quad_term_le hc0 hcN (hB u) (hB v) (hsq i) (hsq u) (hsq v)
  let g := genRateRHS ca cc cba cbe cdc ke cfe μ R' ρ
  have ha_bd : d .a * g .a ≤ (2 * M + 8 * N0 * B) * W0 := by
    have hsp : d .a * g .a = d .a * (-(ca + rx * (ρ .a + ρ .e) + 0 * (ρ .c + ke * ρ .e)) * ρ .a)
        + d .a * ((rφ / 2) * (ρ .c * ρ .f)) + d .a * (((rφ / 2) * ke) * (ρ .e * ρ .f)) := by
      simp only [g, genRateRHS, rx, rφ, div_eq_mul_inv]; ring
    linarith only [hsp, hS ca rx 0 hca.1 hca.2 hrx_nn le_rfl (by linarith only [hrx]) .a,
      hQ hrφ2_nn hrφ2 .a .c .f, hQ hkrφ2_nn hkrφ2 .a .e .f]
  have hb_bd : d .b * g .b ≤ (6 * M + 8 * N0 * B) * W0 := by
    have hsp : d .b * g .b = d .b * (-(0 + rx * (ρ .a + ρ .e) + 0 * (ρ .c + ke * ρ .e)) * ρ .b) +
        d .b * (cba * ρ .a) + d .b * (cbe * ρ .e) + d .b * ((rφ / 2) * (ρ .c * ρ .e)) +
        d .b * (((rφ / 2) * ke) * (ρ .e * ρ .e)) := by
      simp only [g, genRateRHS, rx, rφ, div_eq_mul_inv]; ring
    linarith only [hsp, hS 0 rx 0 le_rfl zero_le_one hrx_nn le_rfl (by linarith only [hrx]) .b,
      hL hcba.1 hcba.2 .b .a, hL hcbe.1 hcbe.2 .b .e, hQ hrφ2_nn hrφ2 .b .c .e,
      hQ hkrφ2_nn hkrφ2 .b .e .e]
  have hc_bd : d .c * g .c ≤ (2 * M + 8 * N0 * B) * W0 := by
    have hsp : d .c * g .c = d .c * (-(cc + 0 * (ρ .a + ρ .e) + rφ * (ρ .c + ke * ρ .e)) * ρ .c) +
        d .c * ((rx / 2) * (ρ .a * ρ .f)) + d .c * ((rx / 2) * (ρ .e * ρ .f)) := by
      simp only [g, genRateRHS, rφ, rx, div_eq_mul_inv]; ring
    linarith only [hsp, hS cc 0 rφ hcc.1 hcc.2 le_rfl hrφ_nn (by linarith only [hrφ]) .c,
      hQ hrx2_nn hrx2 .c .a .f, hQ hrx2_nn hrx2 .c .e .f]
  have hd_bd : d .d * g .d ≤ (6 * M + 8 * N0 * B) * W0 := by
    have hsp : d .d * g .d = d .d * (-(0 + 0 * (ρ .a + ρ .e) + rφ * (ρ .c + ke * ρ .e)) * ρ .d) +
        d .d * (cdc * ρ .c) + d .d * (R' * ρ .e) + d .d * ((rx / 2) * (ρ .a * ρ .e)) +
        d .d * ((rx / 2) * (ρ .e * ρ .e)) := by
      simp only [g, genRateRHS, rφ, rx, div_eq_mul_inv]; ring
    linarith only [hsp, hS 0 0 rφ le_rfl zero_le_one le_rfl hrφ_nn (by linarith only [hrφ]) .d,
      hL hcdc.1 hcdc.2 .d .c, hL hR0 hR1 .d .e, hQ hrx2_nn hrx2 .d .a .e,
      hQ hrx2_nn hrx2 .d .e .e]
  have he_bd : d .e * g .e ≤ (2 * M + 16 * N0 * B) * W0 := by
    have hsp : d .e * g .e =
        d .e * (-(1 + (rx / 2) * (ρ .a + ρ .e) + (rφ / 2) * (ρ .c + ke * ρ .e)) * ρ .e) +
        d .e * (rx * (ρ .a * ρ .b)) + d .e * (rx * (ρ .e * ρ .b)) +
        d .e * (rφ * (ρ .c * ρ .d)) + d .e * ((rφ * ke) * (ρ .e * ρ .d)) := by
      simp only [g, genRateRHS, rx, rφ, div_eq_mul_inv]; ring
    linarith only [hsp, hS 1 (rx / 2) (rφ / 2) zero_le_one le_rfl hrx2_nn hrφ2_nn
      (by linarith only [hrx, hrφ]) .e, hQ hrx_nn hrx .e .a .b, hQ hrx_nn hrx .e .e .b,
      hQ hrφ_nn hrφ .e .c .d, hQ hkrφ_nn hkrφ .e .e .d]
  have hf_bd : d .f * g .f ≤ (8 * M + 16 * N0 * B) * W0 := by
    have hsp : d .f * g .f =
        d .f * (-(0 + (rx / 2) * (ρ .a + ρ .e) + (rφ / 2) * (ρ .c + ke * ρ .e)) * ρ .f) +
        d .f * (R' * ρ .a) + d .f * ((1 - R') * ρ .c) + d .f * (cfe * ρ .e) +
        d .f * (rx * (ρ .a * ρ .a)) + d .f * (rx * (ρ .e * ρ .a)) +
        d .f * (rφ * (ρ .c * ρ .c)) + d .f * ((rφ * ke) * (ρ .e * ρ .c)) := by
      simp only [g, genRateRHS, rx, rφ, div_eq_mul_inv]; ring
    linarith only [hsp, hS 0 (rx / 2) (rφ / 2) le_rfl zero_le_one hrx2_nn hrφ2_nn
      (by linarith only [hrx, hrφ]) .f, hL hR0 hR1 .f .a, hL h1R (by linarith only [hR0]) .f .c,
      hL hcfe.1 hcfe.2 .f .e, hQ hrx_nn hrx .f .a .a, hQ hrx_nn hrx .f .e .a,
      hQ hrφ_nn hrφ .f .c .c, hQ hkrφ_nn hkrφ .f .e .c]
  have hW0_nn : 0 ≤ W0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; have hM0 : 0 ≤ M := by positivity
  simp only [sum_pairType] at ha_bd hb_bd hc_bd hd_bd he_bd hf_bd ⊢
  nlinarith only [ha_bd, hb_bd, hc_bd, hd_bd, he_bd, hf_bd, hW0_nn, hM0]

private theorem gen_simplex_invariant {ca cc cba cbe cdc ke cfe : ℝ → ℝ}
    {v : ℝ → PairType → ℝ} {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hc : ∀ t ∈ Set.Ici (0 : ℝ), Coeffs01 (ca t) (cc t) (cba t) (cbe t) (cdc t) (ke t) (cfe t))
    (hv : ∀ t i, v t i = genRateRHS (ca t) (cc t) (cba t) (cbe t) (cdc t) (ke t) (cfe t)
      μ (R' t) (ρ t) i)
    (hsum0 : ∀ t ∈ Set.Ici (0 : ℝ), ∑ i : PairType, v t i = 0)
    (hμ : 1 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), 0 < cooperatorDensity (ρ t))
    (hφ : ∀ t ∈ Set.Ici (0 : ℝ), 0 < defectorDensity (ρ t))
    (hρ0 : ρ 0 ∈ densitySimplex) (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (v t) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex := by
  refine simplex_nonneg_and_sum_one hρ0 hderiv hsum0 fun T hT ↦ ?_
  have hcont : ContinuousOn ρ (Set.Ici 0) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨cx, cφ, B, hcx, hcφ, _, hbd⟩ := exists_Icc_bounds_of_continuousOn hT hcont hx hφ
  let N0 := (μ - 1) * (1 / cx + 1 / cφ); let M := 1 + N0 * (2 * B + 1)
  refine ⟨30 * M + 64 * N0 * B, fun s hs ↦ ?_⟩
  obtain ⟨hxs, hφs, hBs⟩ := hbd s ⟨hs.1, hs.2.le⟩; simp only [hv s]
  exact genRateRHS_neg_deriv_bound (hc s hs.1) hμ (hR s hs.1).1 (hR s hs.1).2 hcx hcφ hxs hφs hBs

/-- **Positive invariance of `densitySimplex` for `EBS`** on `[0, ∞)` under
`0 ≤ R' t ≤ 1`, `1 ≤ μ`, and positive cooperator/defector densities. -/
theorem ebs_simplex_invariant {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hμ : 1 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), 0 < cooperatorDensity (ρ t))
    (hφ : ∀ t ∈ Set.Ici (0 : ℝ), 0 < defectorDensity (ρ t))
    (hρ0 : ρ 0 ∈ densitySimplex)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (ebsRateRHS μ (R' t) (ρ t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex :=
  gen_simplex_invariant (fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩,
    ⟨by linarith [(hR t ht).2], by linarith [(hR t ht).1]⟩,
    ⟨by linarith [(hR t ht).2], by linarith [(hR t ht).1]⟩, hR t ht, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith [(hR t ht).2], by linarith [(hR t ht).1]⟩⟩)
    (fun t ↦ ebsRateRHS_eq_genRateRHS μ (R' t) (ρ t))
    (fun t ht ↦ sum_ebsRateRHS_eq_zero μ (R' t) (hx t ht).ne' (hφ t ht).ne')
    hμ hR hx hφ hρ0 hderiv

/-- **Positive invariance of `densitySimplex` for `QBS`** on `[0, ∞)` under
`0 ≤ R' t ≤ 1`, `1 ≤ μ`, and positive cooperator/defector densities. -/
theorem qbs_simplex_invariant {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hμ : 1 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), 0 < cooperatorDensity (ρ t))
    (hφ : ∀ t ∈ Set.Ici (0 : ℝ), 0 < defectorDensity (ρ t))
    (hρ0 : ρ 0 ∈ densitySimplex)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (qbsRateRHS μ (R' t) (ρ t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex :=
  gen_simplex_invariant (fun t ht ↦ ⟨hR t ht,
    ⟨by linarith [(hR t ht).2], by linarith [(hR t ht).1]⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨by linarith [(hR t ht).2], by linarith [(hR t ht).1]⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)
    (fun t ↦ qbsRateRHS_eq_genRateRHS μ (R' t) (ρ t))
    (fun t ht ↦ sum_qbsRateRHS_eq_zero μ (R' t) (hx t ht).ne' (hφ t ht).ne')
    hμ hR hx hφ hρ0 hderiv

/-! ### 5. Cooperator-Density ODE and Model Comparison (Section 3.3 and Appendix H) -/

private theorem hasDerivAt_cooperatorDensity_of_hasDerivAt {v : PairType → ℝ}
    {ρ : ℝ → PairType → ℝ} {t : ℝ} (hderiv : HasDerivAt ρ v t) :
    HasDerivAt (fun s ↦ cooperatorDensity (ρ s)) (v .a + v .b + (v .e + v .f) / 2) t := by
  have hp : ∀ i, HasDerivAt (fun s ↦ ρ s i) (v i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairType ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hderiv
  simpa only [cooperatorDensity_def] using
    ((hp .a).fun_add (hp .b)).fun_add (((hp .e).fun_add (hp .f)).div_const 2)

private theorem hasDerivAt_defectorDensity_of_hasDerivAt {v : PairType → ℝ}
    {ρ : ℝ → PairType → ℝ} {t : ℝ} (hderiv : HasDerivAt ρ v t) :
    HasDerivAt (fun s ↦ defectorDensity (ρ s)) (v .c + v .d + (v .e + v .f) / 2) t := by
  have hp : ∀ i, HasDerivAt (fun s ↦ ρ s i) (v i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PairType ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hderiv
  simpa only [defectorDensity_def] using
    ((hp .c).fun_add (hp .d)).fun_add (((hp .e).fun_add (hp .f)).div_const 2)

private theorem exp_lower_bound_of_deriv_ge_neg_mul {f f' : ℝ → ℝ} {μ : ℝ}
    (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' s) s)
    (hge : ∀ s ∈ Set.Ici (0 : ℝ), -μ * f s ≤ f' s) :
    ∀ t ∈ Set.Ici (0 : ℝ), f 0 * Real.exp (-μ * t) ≤ f t := by
  intro t ht
  let y : ℝ → ℝ := fun s ↦ f 0 - f s * Real.exp (μ * s)
  have hyd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt y (-(f' s + μ * f s) * Real.exp (μ * s)) s := fun s hs ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ μ * r) μ s := by
      simpa using (hasDerivAt_id s).const_mul μ
    exact ((hd s hs).mul hl.exp).const_sub (f 0) |>.congr_deriv (by ring)
  have hy_le : y t ≤ 0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (y := y)
    (y' := fun s ↦ -(f' s + μ * f s) * Real.exp (μ * s)) (B := 0)
    (fun s hs ↦ (hyd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hyd s hs).hasDerivWithinAt) (by simp [y])
    (fun s hs _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hge s hs])
      (Real.exp_pos _).le) t ht
  have hy0 : f 0 ≤ f t * Real.exp (μ * t) := sub_nonpos.mp hy_le
  calc f 0 * Real.exp (-μ * t)
      ≤ (f t * Real.exp (μ * t)) * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_right hy0 (Real.exp_pos _).le
    _ = f t * (Real.exp (μ * t) * Real.exp (-μ * t)) := mul_assoc _ _ _
    _ = f t := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

private theorem eq_zero_of_cooperatorDensity_eq_zero {ρ : PairType → ℝ}
    (hnn : ∀ i, 0 ≤ ρ i) (hx0 : cooperatorDensity ρ = 0) :
    ρ .a = 0 ∧ ρ .b = 0 ∧ ρ .e = 0 ∧ ρ .f = 0 := by
  have ha := hnn .a; have hb := hnn .b; have he := hnn .e; have hf := hnn .f
  have hx := cooperatorDensity_def ρ
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem eq_zero_of_defectorDensity_eq_zero {ρ : PairType → ℝ}
    (hnn : ∀ i, 0 ≤ ρ i) (hφ0 : defectorDensity ρ = 0) :
    ρ .c = 0 ∧ ρ .d = 0 ∧ ρ .e = 0 ∧ ρ .f = 0 := by
  have hc := hnn .c; have hd := hnn .d; have he := hnn .e; have hf := hnn .f
  have hφ := defectorDensity_def ρ
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem neg_mul_le_neg_half_mul_add {μ c u x rem : ℝ}
    (hμ : 0 ≤ μ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) (hu : u ≤ 2 * x) (hrem : 0 ≤ rem) :
    -μ * x ≤ -(c / 2) * μ * u + rem := by
  have h0 : 0 ≤ (c / 2) * μ := by positivity
  have hle : (c / 2) * μ * u ≤ μ * x := by
    calc (c / 2) * μ * u ≤ (c / 2) * μ * (2 * x) := mul_le_mul_of_nonneg_left hu h0
      _ = c * (μ * x) := by ring
      _ ≤ 1 * (μ * x) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = μ * x := one_mul _
  linarith

private theorem ebs_cooperatorDensity_rate_ge_neg_mul {μ R' : ℝ} {ρ : PairType → ℝ}
    (hμ : 0 ≤ μ) (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hρ : ρ ∈ densitySimplex) :
    -μ * cooperatorDensity ρ ≤
      ebsRateRHS μ R' ρ .a + ebsRateRHS μ R' ρ .b +
        (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 := by
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1
  have hid :
      ebsRateRHS μ R' ρ .a + ebsRateRHS μ R' ρ .b +
          (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 =
        -(R' / 2) * μ * (ρ .a + ρ .e) +
          ((1 - R') / 2) * μ * (ρ .c + ρ .e / 2) := by
    by_cases hx0 : cooperatorDensity ρ = 0 <;> by_cases hφ0 : defectorDensity ρ = 0
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      obtain ⟨hc0, hd0, _, _⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [ebsRateRHS_a, ebsRateRHS_b, ebsRateRHS_e, ebsRateRHS_f,
        ha0, hb0, hc0, hd0, he0, hf0]
      ring
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      simp only [ebsRateRHS_a, ebsRateRHS_b, ebsRateRHS_e, ebsRateRHS_f, ha0, hb0, he0, hf0]
      ring_nf; field_simp; simp only [defectorDensity_def, he0, hf0]; ring
    · obtain ⟨hc0, hd0, he0, hf0⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [ebsRateRHS_a, ebsRateRHS_b, ebsRateRHS_e, ebsRateRHS_f, hc0, hd0, he0, hf0]
      ring_nf; field_simp; simp only [cooperatorDensity_def, he0, hf0]; ring
    · rw [ebs_cooperatorDensity_deriv μ R' hx0 hφ0]; ring
  rw [hid]
  have hxnn : 0 ≤ cooperatorDensity ρ := by
    rw [cooperatorDensity_def]; linarith [hnn .a, hnn .b, hnn .e, hnn .f]
  have hae_le : ρ .a + ρ .e ≤ 2 * cooperatorDensity ρ := by
    rw [cooperatorDensity_def]; linarith [hnn .a, hnn .b, hnn .f]
  exact neg_mul_le_neg_half_mul_add hμ hR0 hR1 hxnn hae_le
    (by have := hnn .c; have := hnn .e; positivity)

private theorem ebs_defectorDensity_rate_ge_neg_mul {μ R' : ℝ} {ρ : PairType → ℝ}
    (hμ : 0 ≤ μ) (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hρ : ρ ∈ densitySimplex) :
    -μ * defectorDensity ρ ≤
      ebsRateRHS μ R' ρ .c + ebsRateRHS μ R' ρ .d +
        (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 := by
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1
  have hid :
      ebsRateRHS μ R' ρ .c + ebsRateRHS μ R' ρ .d +
          (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 =
        -((1 - R') / 2) * μ * (ρ .c + ρ .e / 2) +
          (R' / 2) * μ * (ρ .a + ρ .e) := by
    by_cases hx0 : cooperatorDensity ρ = 0 <;> by_cases hφ0 : defectorDensity ρ = 0
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      obtain ⟨hc0, hd0, _, _⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [ebsRateRHS_c, ebsRateRHS_d, ebsRateRHS_e, ebsRateRHS_f,
        ha0, hb0, hc0, hd0, he0, hf0]
      ring
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      simp only [ebsRateRHS_c, ebsRateRHS_d, ebsRateRHS_e, ebsRateRHS_f, ha0, hb0, he0, hf0]
      ring_nf; field_simp; simp only [defectorDensity_def, he0, hf0]; ring
    · obtain ⟨hc0, hd0, he0, hf0⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [ebsRateRHS_c, ebsRateRHS_d, ebsRateRHS_e, ebsRateRHS_f, hc0, hd0, he0, hf0]
      ring_nf; field_simp; simp only [cooperatorDensity_def, he0, hf0]; ring
    · simp only [ebsRateRHS_c, ebsRateRHS_d, ebsRateRHS_e, ebsRateRHS_f]
      field_simp; simp only [cooperatorDensity_def, defectorDensity_def]; ring
  rw [hid]
  have hφnn : 0 ≤ defectorDensity ρ := by
    rw [defectorDensity_def]; linarith [hnn .c, hnn .d, hnn .e, hnn .f]
  have hce_le : ρ .c + ρ .e / 2 ≤ 2 * defectorDensity ρ := by
    rw [defectorDensity_def]; linarith [hnn .c, hnn .d, hnn .e, hnn .f]
  exact neg_mul_le_neg_half_mul_add hμ h1R (by linarith) hφnn hce_le
    (by have := hnn .a; have := hnn .e; positivity)

private theorem qbs_cooperatorDensity_rate_ge_neg_mul {μ R' : ℝ} {ρ : PairType → ℝ}
    (hμ : 0 ≤ μ) (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hρ : ρ ∈ densitySimplex) :
    -μ * cooperatorDensity ρ ≤
      qbsRateRHS μ R' ρ .a + qbsRateRHS μ R' ρ .b +
        (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2 := by
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1
  have hid :
      qbsRateRHS μ R' ρ .a + qbsRateRHS μ R' ρ .b +
          (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2 =
        -(R' / 2) * μ * (ρ .a + ρ .e) +
          ((1 - R') / 2) * μ * (ρ .c + ρ .e) := by
    by_cases hx0 : cooperatorDensity ρ = 0 <;> by_cases hφ0 : defectorDensity ρ = 0
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      obtain ⟨hc0, hd0, _, _⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_e, qbsRateRHS_f,
        ha0, hb0, hc0, hd0, he0, hf0]
      ring
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      simp only [qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_e, qbsRateRHS_f, ha0, hb0, he0, hf0]
      ring_nf; field_simp; simp only [defectorDensity_def, he0, hf0]; ring
    · obtain ⟨hc0, hd0, he0, hf0⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_e, qbsRateRHS_f, hc0, hd0, he0, hf0]
      ring_nf; field_simp; simp only [cooperatorDensity_def, he0, hf0]; ring
    · rw [qbs_cooperatorDensity_deriv μ R' hx0 hφ0]; ring
  rw [hid]
  have hxnn : 0 ≤ cooperatorDensity ρ := by
    rw [cooperatorDensity_def]; linarith [hnn .a, hnn .b, hnn .e, hnn .f]
  have hae_le : ρ .a + ρ .e ≤ 2 * cooperatorDensity ρ := by
    rw [cooperatorDensity_def]; linarith [hnn .a, hnn .b, hnn .f]
  exact neg_mul_le_neg_half_mul_add hμ hR0 hR1 hxnn hae_le
    (by have := hnn .c; have := hnn .e; positivity)

private theorem qbs_defectorDensity_rate_ge_neg_mul {μ R' : ℝ} {ρ : PairType → ℝ}
    (hμ : 0 ≤ μ) (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (hρ : ρ ∈ densitySimplex) :
    -μ * defectorDensity ρ ≤
      qbsRateRHS μ R' ρ .c + qbsRateRHS μ R' ρ .d +
        (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2 := by
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1
  have hid :
      qbsRateRHS μ R' ρ .c + qbsRateRHS μ R' ρ .d +
          (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2 =
        -((1 - R') / 2) * μ * (ρ .c + ρ .e) +
          (R' / 2) * μ * (ρ .a + ρ .e) := by
    by_cases hx0 : cooperatorDensity ρ = 0 <;> by_cases hφ0 : defectorDensity ρ = 0
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      obtain ⟨hc0, hd0, _, _⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [qbsRateRHS_c, qbsRateRHS_d, qbsRateRHS_e, qbsRateRHS_f,
        ha0, hb0, hc0, hd0, he0, hf0]
      ring
    · obtain ⟨ha0, hb0, he0, hf0⟩ := eq_zero_of_cooperatorDensity_eq_zero hnn hx0
      simp only [qbsRateRHS_c, qbsRateRHS_d, qbsRateRHS_e, qbsRateRHS_f, ha0, hb0, he0, hf0]
      ring_nf; field_simp; simp only [defectorDensity_def, he0, hf0]; ring
    · obtain ⟨hc0, hd0, he0, hf0⟩ := eq_zero_of_defectorDensity_eq_zero hnn hφ0
      simp only [qbsRateRHS_c, qbsRateRHS_d, qbsRateRHS_e, qbsRateRHS_f, hc0, hd0, he0, hf0]
      ring_nf; field_simp; simp only [cooperatorDensity_def, he0, hf0]; ring
    · simp only [qbsRateRHS_c, qbsRateRHS_d, qbsRateRHS_e, qbsRateRHS_f]
      field_simp; simp only [cooperatorDensity_def, defectorDensity_def]; ring
  rw [hid]
  have hφnn : 0 ≤ defectorDensity ρ := by
    rw [defectorDensity_def]; linarith [hnn .c, hnn .d, hnn .e, hnn .f]
  have hce_le : ρ .c + ρ .e ≤ 2 * defectorDensity ρ := by
    rw [defectorDensity_def]; linarith [hnn .c, hnn .d, hnn .f]
  exact neg_mul_le_neg_half_mul_add hμ h1R (by linarith) hφnn hce_le
    (by have := hnn .a; have := hnn .e; positivity)

/-- Exponential lower bound preserving interior cooperator density along `EBS` trajectories on
`densitySimplex`: `cooperatorDensity (ρ 0) * Real.exp (-μ * t) ≤ cooperatorDensity (ρ t)`. -/
theorem ebs_cooperatorDensity_lower_bound {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hμ : 0 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (ebsRateRHS μ (R' t) (ρ t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      cooperatorDensity (ρ 0) * Real.exp (-μ * t) ≤ cooperatorDensity (ρ t) :=
  exp_lower_bound_of_deriv_ge_neg_mul
    (fun s hs ↦ hasDerivAt_cooperatorDensity_of_hasDerivAt (hderiv s hs))
    (fun s hs ↦ ebs_cooperatorDensity_rate_ge_neg_mul hμ (hR s hs).1 (hR s hs).2 (hρ s hs))

/-- Exponential lower bound preserving interior defector density along `EBS` trajectories on
`densitySimplex`: `defectorDensity (ρ 0) * Real.exp (-μ * t) ≤ defectorDensity (ρ t)`. -/
theorem ebs_defectorDensity_lower_bound {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hμ : 0 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (ebsRateRHS μ (R' t) (ρ t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      defectorDensity (ρ 0) * Real.exp (-μ * t) ≤ defectorDensity (ρ t) :=
  exp_lower_bound_of_deriv_ge_neg_mul
    (fun s hs ↦ hasDerivAt_defectorDensity_of_hasDerivAt (hderiv s hs))
    (fun s hs ↦ ebs_defectorDensity_rate_ge_neg_mul hμ (hR s hs).1 (hR s hs).2 (hρ s hs))

/-- Exponential lower bound preserving interior cooperator density along `QBS` trajectories on
`densitySimplex`: `cooperatorDensity (ρ 0) * Real.exp (-μ * t) ≤ cooperatorDensity (ρ t)`. -/
theorem qbs_cooperatorDensity_lower_bound {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hμ : 0 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (qbsRateRHS μ (R' t) (ρ t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      cooperatorDensity (ρ 0) * Real.exp (-μ * t) ≤ cooperatorDensity (ρ t) :=
  exp_lower_bound_of_deriv_ge_neg_mul
    (fun s hs ↦ hasDerivAt_cooperatorDensity_of_hasDerivAt (hderiv s hs))
    (fun s hs ↦ qbs_cooperatorDensity_rate_ge_neg_mul hμ (hR s hs).1 (hR s hs).2 (hρ s hs))

/-- Exponential lower bound preserving interior defector density along `QBS` trajectories on
`densitySimplex`: `defectorDensity (ρ 0) * Real.exp (-μ * t) ≤ defectorDensity (ρ t)`. -/
theorem qbs_defectorDensity_lower_bound {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ}
    (hμ : 0 ≤ μ) (hR : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ R' t ∧ R' t ≤ 1)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ densitySimplex)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt ρ (qbsRateRHS μ (R' t) (ρ t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      defectorDensity (ρ 0) * Real.exp (-μ * t) ≤ defectorDensity (ρ t) :=
  exp_lower_bound_of_deriv_ge_neg_mul
    (fun s hs ↦ hasDerivAt_defectorDensity_of_hasDerivAt (hderiv s hs))
    (fun s hs ↦ qbs_defectorDensity_rate_ge_neg_mul hμ (hR s hs).1 (hR s hs).2 (hρ s hs))

/-- Along an `EBS` trajectory with positive densities, `cooperatorDensity (ρ t)` satisfies the
reduced ODE. -/
theorem hasDerivAt_cooperatorDensity_of_ebs {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ} {t : ℝ}
    (hx : cooperatorDensity (ρ t) ≠ 0) (hφ : defectorDensity (ρ t) ≠ 0)
    (hderiv : HasDerivAt ρ (ebsRateRHS μ (R' t) (ρ t)) t) :
    HasDerivAt (fun s ↦ cooperatorDensity (ρ s))
      (μ * (-(R' t / 2) * (ρ t .a + ρ t .e) + ((1 - R' t) / 2) * (ρ t .c + ρ t .e / 2))) t :=
  ebs_cooperatorDensity_deriv μ (R' t) hx hφ ▸ hasDerivAt_cooperatorDensity_of_hasDerivAt hderiv

/-- Along a `QBS` trajectory with positive densities, `cooperatorDensity (ρ t)` satisfies the
reduced ODE. -/
theorem hasDerivAt_cooperatorDensity_of_qbs {μ : ℝ} {R' : ℝ → ℝ} {ρ : ℝ → PairType → ℝ} {t : ℝ}
    (hx : cooperatorDensity (ρ t) ≠ 0) (hφ : defectorDensity (ρ t) ≠ 0)
    (hderiv : HasDerivAt ρ (qbsRateRHS μ (R' t) (ρ t)) t) :
    HasDerivAt (fun s ↦ cooperatorDensity (ρ s))
      (μ * (-(R' t / 2) * (ρ t .a + ρ t .e) + ((1 - R' t) / 2) * (ρ t .c + ρ t .e))) t :=
  qbs_cooperatorDensity_deriv μ (R' t) hx hφ ▸ hasDerivAt_cooperatorDensity_of_hasDerivAt hderiv

/-- **Comparison of `NS`, `QBS`, and `EBS` cooperator-density derivatives** (Sec. 3.3, App. H):
`QBS` minus `EBS` derivative equals `μ * (1 - R') / 4 * ρ .e ≥ 0`. -/
theorem cooperator_deriv_comparison (μ R' : ℝ) {ρ : PairType → ℝ}
    (hρ : ρ ∈ densitySimplex) (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0)
    (hμ : 0 ≤ μ) (hR1 : R' ≤ 1) :
    (qbsRateRHS μ R' ρ .a + qbsRateRHS μ R' ρ .b +
        (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2) -
      (ebsRateRHS μ R' ρ .a + ebsRateRHS μ R' ρ .b +
        (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2) = μ * (1 - R') / 4 * ρ .e ∧
    0 ≤ μ * (1 - R') / 4 * ρ .e ∧ (ρ .a + ρ .e) / 2 ≤ cooperatorDensity ρ ∧
    (ρ .c + ρ .e / 2) / 2 ≤ (ρ .c + ρ .e) / 2 ∧
    (ρ .c + ρ .e) / 2 ≤ 1 - cooperatorDensity ρ ∧
    nsCoopRHS R' (cooperatorDensity ρ) =
      -R' * (ρ .a + ρ .b + (ρ .e + ρ .f) / 2) +
        (1 - R') * (ρ .c + ρ .d + (ρ .e + ρ .f) / 2) := by
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have hsum1 := cooperatorDensity_add_defectorDensity_eq_one hρ
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1; have hre : 0 ≤ ρ .e := hnn .e
  refine ⟨(by rw [qbs_cooperatorDensity_deriv μ R' hx hφ,
    ebs_cooperatorDensity_deriv μ R' hx hφ]; ring), by positivity, ?_, ?_, ?_, ?_⟩
  · simp only [cooperatorDensity_def]; linarith [hnn .a, hnn .b, hnn .f]
  · linarith [hnn .e]
  · rw [← show defectorDensity ρ = 1 - cooperatorDensity ρ by linarith, defectorDensity_def]
    linarith [hnn .c, hnn .d, hnn .f]
  · rw [nsCoopRHS_def, show 1 - cooperatorDensity ρ = defectorDensity ρ by linarith,
      cooperatorDensity_def, defectorDensity_def]

end

end

end Papers.arxiv_2403_10938
