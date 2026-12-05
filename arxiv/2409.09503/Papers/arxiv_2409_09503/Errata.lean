module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "A class of exactly solvable
   Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry",
   arXiv:2409.09503 (v1), https://arxiv.org/abs/2409.09503v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2409_09503.RadialCDR
public import Papers.arxiv_2409_09503.RadialOscillator
public import Papers.arxiv_2409_09503.Similarity
public import Papers.arxiv_2409_09503.Supersymmetry

import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Disproofs for Literal Typographical Discrepancies

This module proves, strictly under standard Lean axioms, concrete counterexamples refuting the
literal compiled expressions for the four Case-1 typographical discrepancies in
`SUSY_similarCDR_arX.tex` (`arXiv:2409.09503v1`), while keeping
all hypotheses intact.

## Main declarations

* `Papers.arxiv_2409_09503.erratum_sec4_literal_convection`,
  `Papers.arxiv_2409_09503.erratum_sec4_literal_reaction`,
  `Papers.arxiv_2409_09503.erratum_sec4_literal_system`: disproofs of the Section 4
  (`SUSY_similarCDR_arX.tex`, lines 183--184) literal `C(x,t)` (missing `uₘ'`) and literal
  `R(x,t)` (exponent `-(α - 1)` instead of `-(α + 1)`), witnessed on 1D harmonic oscillator
  eigenpairs.
* `Papers.arxiv_2409_09503.erratum_sec5_2_literal_fig1`,
  `Papers.arxiv_2409_09503.erratum_sec5_2_literal_convection`,
  `Papers.arxiv_2409_09503.erratum_sec5_2_literal_reaction`: disproofs of the Section 5.2
  Eq. (`SUSY_similarCDR_arX.tex`, lines 274--275) literal `C(x,t)` and `R(x,t)`,
  witnessed directly on the Section 5.3 radial oscillator system and Fig. 1 benchmark.
* `Papers.arxiv_2409_09503.erratum_sec5_3_potential_schrodinger`: disproof of the Section 5.3
  (`SUSY_similarCDR_arX.tex`, line 290) literal centrifugal term `(ℓ + 1) / x²` at `ω = 1, ℓ = 2`.
* `Papers.arxiv_2409_09503.erratum_sec5_3_normConst_not_unit`: disproof showing the
  Section 5.3 (`SUSY_similarCDR_arX.tex`, lines 300--305) literal normalization exponent `-1`
  produces squared `L²((0, ∞))` norm `1 / 2 ≠ 1` at `ω = 1, ℓ = 3/2, n = 0`.
-/

public section

namespace Papers.arxiv_2409_09503

open Set MeasureTheory

/-! ### Section 1: Disproofs for Section 4 (`C(x,t)` and `R(x,t)`, Lines 183--184) -/

private def hermiteV (z : ℝ) : ℝ := z ^ 2

private noncomputable def hermiteU0 (z : ℝ) : ℝ := Real.exp (-(z ^ 2) / 2)

private noncomputable def hermiteU1 (z : ℝ) : ℝ := z * Real.exp (-(z ^ 2) / 2)

private noncomputable def hermiteU2 (z : ℝ) : ℝ := (2 * z ^ 2 - 1) * Real.exp (-(z ^ 2) / 2)

private lemma contDiffOn_exp_neg_sq_half :
    ContDiffOn ℝ 2 (fun z : ℝ ↦ Real.exp (-(z ^ 2) / 2)) univ :=
  (((contDiffOn_id.pow 2).neg).div_const 2).exp

private lemma hasDerivAt_exp_neg_sq_half (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) (-z * Real.exp (-(z ^ 2) / 2)) z := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-z) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id z).fun_pow 2
    exact (h1.neg.div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using hsq.exp

private lemma hermiteU0_sol : IsSchrodingerSolOn univ hermiteV 1 hermiteU0 := by
  refine ⟨contDiffOn_exp_neg_sq_half, fun z _ ↦ ?_⟩
  have hev : deriv hermiteU0 =ᶠ[nhds z] fun t ↦ -t * Real.exp (-(t ^ 2) / 2) :=
    Filter.Eventually.of_forall fun t ↦ (hasDerivAt_exp_neg_sq_half t).deriv
  have hd2 : HasDerivAt (fun t ↦ -t * Real.exp (-(t ^ 2) / 2))
      ((-1 : ℝ) * Real.exp (-(z ^ 2) / 2) + (-z) * (-z * Real.exp (-(z ^ 2) / 2))) z :=
    (hasDerivAt_id z).neg.fun_mul (hasDerivAt_exp_neg_sq_half z)
  rw [(hd2.congr_of_eventuallyEq hev).deriv]
  simp only [hermiteV, hermiteU0]
  ring

private lemma hermiteU1_sol : IsSchrodingerSolOn univ hermiteV 3 hermiteU1 := by
  refine ⟨contDiffOn_id.mul contDiffOn_exp_neg_sq_half, fun z _ ↦ ?_⟩
  have hev : deriv hermiteU1 =ᶠ[nhds z] fun t ↦ (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hd1 : HasDerivAt hermiteU1
        ((1 : ℝ) * Real.exp (-(t ^ 2) / 2) + t * (-t * Real.exp (-(t ^ 2) / 2))) t :=
      (hasDerivAt_id t).fun_mul (hasDerivAt_exp_neg_sq_half t)
    rw [hd1.deriv]
    ring
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id z).fun_pow 2
    exact (hsq.const_sub 1).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2))
      ((-2 * z) * Real.exp (-(z ^ 2) / 2) +
        (1 - z ^ 2) * (-z * Real.exp (-(z ^ 2) / 2))) z :=
    hpoly.fun_mul (hasDerivAt_exp_neg_sq_half z)
  rw [(hd2.congr_of_eventuallyEq hev).deriv]
  simp only [hermiteV, hermiteU1]
  ring

private lemma hermiteU2_sol : IsSchrodingerSolOn univ hermiteV 5 hermiteU2 := by
  have hpoly_c2 : ContDiffOn ℝ 2 (fun z : ℝ ↦ 2 * z ^ 2 - 1) univ :=
    (contDiffOn_const.mul (contDiffOn_id.pow 2)).sub contDiffOn_const
  refine ⟨hpoly_c2.mul contDiffOn_exp_neg_sq_half, fun z _ ↦ ?_⟩
  have hpoly1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 - 1) (4 * t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    exact ((hsq.const_mul 2).sub_const 1).congr_deriv (by ring)
  have hev : deriv hermiteU2 =ᶠ[nhds z] fun t ↦ (5 * t - 2 * t ^ 3) * Real.exp (-(t ^ 2) / 2) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hd1 : HasDerivAt hermiteU2
        (4 * t * Real.exp (-(t ^ 2) / 2) + (2 * t ^ 2 - 1) * (-t * Real.exp (-(t ^ 2) / 2))) t :=
      (hpoly1 t).fun_mul (hasDerivAt_exp_neg_sq_half t)
    rw [hd1.deriv]
    ring
  have hpoly2 : HasDerivAt (fun t : ℝ ↦ 5 * t - 2 * t ^ 3) (5 - 6 * z ^ 2) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 z := by
      simpa using (hasDerivAt_id z).const_mul (5 : ℝ)
    have hcub : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (6 * z ^ 2) z := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * z ^ 2) z := by
        simpa using (hasDerivAt_id z).fun_pow 3
      exact (hp.const_mul 2).congr_deriv (by ring)
    exact hlin.fun_sub hcub
  have hd2 := hpoly2.fun_mul (hasDerivAt_exp_neg_sq_half z)
  rw [(hd2.congr_of_eventuallyEq hev).deriv]
  simp only [hermiteV, hermiteU2]
  ring

private lemma erratum_sec4_hermite_convection_absurd {R : ℝ → ℝ → ℝ} (hR : R 0 1 = 0)
    (hCDR : SatisfiesCDROn univ
      (fun x t ↦ t ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 x t))
      (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * hermiteU1 (simVar 1 x t) + 1 * simVar 1 x t))
      (fun x t ↦ t ^ (2 * (1 : ℝ) - 1) * hermiteU1 (simVar 1 x t))
      R) : False := by
  have hRep := cdrEigenpair_satisfiesCDROn isOpen_univ isOpen_univ (1 : ℝ)
    hermiteU0_sol hermiteU1_sol (fun _ _ _ _ ↦ mem_univ _)
  obtain ⟨_, hdc_lit, _, _, hpde_lit⟩ := hCDR 0 (mem_univ 0) 1 (by norm_num)
  obtain ⟨_, hdc_rep, _, _, hpde_rep⟩ := hRep 0 (mem_univ 0) 1 (by norm_num)
  have hR_rep : -((1 : ℝ) ^ (-((1 : ℝ) + 1))) * (3 - 1) *
      hermiteU1 (simVar 1 0 1) * hermiteU0 (simVar 1 0 1) = 0 := by
    simp [simVar_apply, hermiteU1]
  have hdiff_eq : deriv (fun w ↦
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * deriv hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1)) -
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1))) 0 = 0 := by
    have hsub : deriv (fun w ↦
        ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * deriv hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
          ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1)) -
        ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
          ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1))) 0 =
        deriv (fun w ↦
          ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * deriv hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
            ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1))) 0 -
        deriv (fun w ↦
          ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
            ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1))) 0 :=
      deriv_fun_sub hdc_rep hdc_lit
    rw [hsub]
    linarith [hpde_rep, hpde_lit, hR, hR_rep]
  have hfun : (fun w : ℝ ↦
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * deriv hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1)) -
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * hermiteU1 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        ((1 : ℝ) ^ (-(1 : ℝ)) * hermiteU0 (simVar 1 w 1))) =
      fun w : ℝ ↦ 2 * ((1 - w - w ^ 2) * Real.exp (-(w ^ 2))) := by
    ext w
    have hd1 : deriv hermiteU1 w = (1 - w ^ 2) * Real.exp (-(w ^ 2) / 2) := by
      have h := (hasDerivAt_id' w).fun_mul (hasDerivAt_exp_neg_sq_half w)
      have heq : (fun s : ℝ ↦ s * Real.exp (-(s ^ 2) / 2)) = hermiteU1 := rfl
      rw [← heq, h.deriv]
      ring
    have hz : simVar 1 w 1 = w := by simp [simVar_apply]
    have hpow0 : (1 : ℝ) ^ ((1 : ℝ) - 1) = 1 := by norm_num
    have hpowm1 : (1 : ℝ) ^ (-(1 : ℝ)) = 1 := by norm_num
    rw [hz, hd1, hpow0, hpowm1]
    simp only [hermiteU1, hermiteU0]
    have hexp : Real.exp (-(w ^ 2) / 2) * Real.exp (-(w ^ 2) / 2) = Real.exp (-(w ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 1 * (2 * ((1 - w ^ 2) * Real.exp (-(w ^ 2) / 2)) + 1 * w) *
            (1 * Real.exp (-(w ^ 2) / 2)) -
          1 * (2 * (w * Real.exp (-(w ^ 2) / 2)) + 1 * w) * (1 * Real.exp (-(w ^ 2) / 2))
        = 2 * ((1 - w - w ^ 2) *
            (Real.exp (-(w ^ 2) / 2) * Real.exp (-(w ^ 2) / 2))) := by ring
      _ = _ := by rw [hexp]
  have hd_calc : HasDerivAt (fun w : ℝ ↦ 2 * ((1 - w - w ^ 2) * Real.exp (-(w ^ 2)))) (-2) 0 := by
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 - w - w ^ 2) (-1) 0 := by
      have h1 : HasDerivAt (fun w : ℝ ↦ (1 : ℝ) - w) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-(w ^ 2))) 0 0 := by
      have hsq : HasDerivAt (fun w : ℝ ↦ -(w ^ 2)) 0 0 :=
        ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).fun_neg.congr_deriv (by ring)
      simpa using hsq.exp
    have hm := (hlin.fun_mul hexp).const_mul 2
    refine hm.congr_deriv ?_
    simp
  rw [hfun, hd_calc.deriv] at hdiff_eq
  norm_num at hdiff_eq

/-- **Disproof of Section 4 literal convection (`SUSY_similarCDR_arX.tex`, line 183)**:
replacing `2 uₘ'(z)` by `2 uₘ(z)` in `C(x, t)` fails the CDR PDE even when `R(x, t)` has the
repaired exponent `-(α + 1)` and `(uₙ, uₘ)` are harmonic-oscillator eigenstates. -/
theorem erratum_sec4_literal_convection :
    ¬ ∀ (U I : Set ℝ), IsOpen U → IsOpen I →
      ∀ (α : ℝ) (V u_n u_m : ℝ → ℝ) (E_n E_m : ℝ),
        IsSchrodingerSolOn I V E_n u_n →
        IsSchrodingerSolOn I V E_m u_m →
        (∃ z ∈ I, u_n z ≠ 0) →
        (∃ z ∈ I, u_m z ≠ 0) →
        (∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) →
        SatisfiesCDROn U
          (fun x t ↦ t ^ (-α) * u_n (simVar α x t))
          (fun x t ↦ t ^ (α - 1) * (2 * u_m (simVar α x t) + α * simVar α x t))
          (fun x t ↦ t ^ (2 * α - 1) * u_m (simVar α x t))
          (fun x t ↦ -t ^ (-(α + 1)) * (E_m - E_n) * u_m (simVar α x t) *
            u_n (simVar α x t)) := by
  intro h
  have hCDR := h univ univ isOpen_univ isOpen_univ 1 hermiteV hermiteU0 hermiteU1 1 3
    hermiteU0_sol hermiteU1_sol
    ⟨0, mem_univ 0, by simp [hermiteU0]⟩
    ⟨1, mem_univ 1, by simp [hermiteU1, (Real.exp_pos _).ne']⟩
    (fun _ _ _ _ ↦ mem_univ _)
  exact erratum_sec4_hermite_convection_absurd (by simp [simVar_apply, hermiteU1]) hCDR

/-- **Disproof of Section 4 literal reaction exponent (`SUSY_similarCDR_arX.tex`, line 184)**:
using `t^(-(α - 1))` instead of `t^(-(α + 1))` in `R(x, t)` fails the CDR PDE even when `C(x, t)`
is repaired, witnessed on 1D harmonic-oscillator eigenpairs `(u₀, u₂)` at `(x, t) = (0, 2)`. -/
theorem erratum_sec4_literal_reaction :
    ¬ ∀ (U I : Set ℝ), IsOpen U → IsOpen I →
      ∀ (α : ℝ) (V u_n u_m : ℝ → ℝ) (E_n E_m : ℝ),
        IsSchrodingerSolOn I V E_n u_n →
        IsSchrodingerSolOn I V E_m u_m →
        (∃ z ∈ I, u_n z ≠ 0) →
        (∃ z ∈ I, u_m z ≠ 0) →
        (∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) →
        SatisfiesCDROn U
          (fun x t ↦ t ^ (-α) * u_n (simVar α x t))
          (fun x t ↦ t ^ (α - 1) * (2 * deriv u_m (simVar α x t) + α * simVar α x t))
          (fun x t ↦ t ^ (2 * α - 1) * u_m (simVar α x t))
          (fun x t ↦ -t ^ (-(α - 1)) * (E_m - E_n) * u_m (simVar α x t) *
            u_n (simVar α x t)) := by
  intro h
  have hLit := h univ univ isOpen_univ isOpen_univ 1 hermiteV hermiteU0 hermiteU2 1 5
    hermiteU0_sol hermiteU2_sol
    ⟨0, mem_univ 0, by simp [hermiteU0]⟩
    ⟨0, mem_univ 0, by simp [hermiteU2]⟩
    (fun _ _ _ _ ↦ mem_univ _)
  have hRep := cdrEigenpair_satisfiesCDROn isOpen_univ isOpen_univ (1 : ℝ)
    hermiteU0_sol hermiteU2_sol (fun _ _ _ _ ↦ mem_univ _)
  obtain ⟨_, _, _, _, hpde_lit⟩ := hLit 0 (mem_univ 0) 2 (by norm_num)
  obtain ⟨_, _, _, _, hpde_rep⟩ := hRep 0 (mem_univ 0) 2 (by norm_num)
  have hR_eq : -((2 : ℝ) ^ (-((1 : ℝ) - 1))) * (5 - 1) *
        hermiteU2 (simVar 1 0 2) * hermiteU0 (simVar 1 0 2) =
      -((2 : ℝ) ^ (-((1 : ℝ) + 1))) * (5 - 1) *
        hermiteU2 (simVar 1 0 2) * hermiteU0 (simVar 1 0 2) := by
    linarith
  simp only [simVar_apply, zero_mul, hermiteU2, hermiteU0] at hR_eq
  norm_num at hR_eq

/-- **Disproof of the literal Section 4 system (`SUSY_similarCDR_arX.tex`, lines 182--185)**:
the simultaneous literal formulas for `(P, C, D, R)` fail the 1D CDR PDE. -/
theorem erratum_sec4_literal_system :
    ¬ ∀ (U I : Set ℝ), IsOpen U → IsOpen I →
      ∀ (α : ℝ) (V u_n u_m : ℝ → ℝ) (E_n E_m : ℝ),
        IsSchrodingerSolOn I V E_n u_n →
        IsSchrodingerSolOn I V E_m u_m →
        (∃ z ∈ I, u_n z ≠ 0) →
        (∃ z ∈ I, u_m z ≠ 0) →
        (∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) →
        SatisfiesCDROn U
          (fun x t ↦ t ^ (-α) * u_n (simVar α x t))
          (fun x t ↦ t ^ (α - 1) * (2 * u_m (simVar α x t) + α * simVar α x t))
          (fun x t ↦ t ^ (2 * α - 1) * u_m (simVar α x t))
          (fun x t ↦ -t ^ (-(α - 1)) * (E_m - E_n) * u_m (simVar α x t) *
            u_n (simVar α x t)) := by
  intro h
  have hCDR := h univ univ isOpen_univ isOpen_univ 1 hermiteV hermiteU0 hermiteU1 1 3
    hermiteU0_sol hermiteU1_sol
    ⟨0, mem_univ 0, by simp [hermiteU0]⟩
    ⟨1, mem_univ 1, by simp [hermiteU1, (Real.exp_pos _).ne']⟩
    (fun _ _ _ _ ↦ mem_univ _)
  exact erratum_sec4_hermite_convection_absurd (by simp [simVar_apply, hermiteU1]) hCDR

/-! ### Section 2: Disproofs for Section 5.2 Eq. (, Lines 274--275) -/

/-- **Disproof of literal Eq. on the Section 5.3 Fig. 1 benchmark
(`SUSY_similarCDR_arX.tex`, lines 274--275)**: evaluating at `(x, t) = (1, 1)` and `(2, 2)`
(`z = 1`) eliminates the convection derivative term and forces `R_rep(1, 1) = 0`, contradicting
`radial_joint_nonvacuity`. -/
theorem erratum_sec5_2_literal_fig1 :
    let uL := radialWavefun 1 (1 + (1 : ℕ)) 3
    let uR := radialWavefun 1 (1 + (3 : ℕ)) 1
    let VL := fun z ↦ radialPotential 1 (1 + (1 : ℕ)) z + 2 * ((1 : ℕ) : ℝ) * 1
    let VR := fun z ↦ radialPotential 1 (1 + (3 : ℕ)) z + 2 * ((3 : ℕ) : ℝ) * 1
    ¬ SatisfiesCDROn (Ioi (0 : ℝ))
        (fun x t ↦ 1 * t ^ (-(1 : ℝ)) * uL (simVar 1 x t))
        (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 3 * uR (simVar 1 x t) + 1 * simVar 1 x t))
        (fun x t ↦ 3 * t ^ (2 * (1 : ℝ) - 1) * uR (simVar 1 x t))
        (fun x t ↦ 1 * 3 * t ^ (-((1 : ℝ) - 1)) * (VR (simVar 1 x t) - VL (simVar 1 x t)) *
          uR (simVar 1 x t) * uL (simVar 1 x t)) := by
  intro uL uR VL VR hLit
  have hRep := radial_benchmark_fig1_satisfiesCDROn
  let φ : ℝ → ℝ := fun z ↦ (2 * 3 * (uR z - deriv uR z)) * uL z
  have huL_diff : DifferentiableAt ℝ uL 1 :=
    ((radialWavefun_contDiffOn one_pos 3).differentiableOn (by norm_num) 1
      (by norm_num : (1 : ℝ) ∈ Ioi 0)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num))
  have huR_c3 : ContDiffOn ℝ 3 uR (Ioi (0 : ℝ)) := radialWavefun_contDiffOn one_pos 1
  have huR_diff : DifferentiableAt ℝ uR 1 :=
    (huR_c3.differentiableOn (by norm_num) 1
      (by norm_num : (1 : ℝ) ∈ Ioi 0)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num))
  have huR'_diff : DifferentiableAt ℝ (deriv uR) 1 :=
    (((huR_c3.deriv_of_isOpen isOpen_Ioi (by norm_num)).differentiableOn one_ne_zero 1
      (by norm_num : (1 : ℝ) ∈ Ioi 0))).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hφ_diff : DifferentiableAt ℝ φ 1 :=
    (((huR_diff.sub huR'_diff).const_mul (2 * 3)).mul huL_diff)
  have hstep : ∀ t : ℝ, 0 < t →
      deriv φ 1 / t ^ 2 =
        1 * 3 * t ^ (-((1 : ℝ) - 1)) * (VR 1 - VL 1) * uR 1 * uL 1 -
          1 * 3 * t ^ (-((1 : ℝ) + 1)) * (VR 1 - VL 1) * uR 1 * uL 1 := by
    intro t ht
    obtain ⟨_, hdc_lit, _, _, hpde_lit⟩ := hLit t ht t ht
    obtain ⟨_, hdc_rep, _, _, hpde_rep⟩ := hRep t ht t ht
    have hzw : ∀ w, simVar 1 w t = w * t ^ (-(1 : ℝ)) := fun _ ↦ rfl
    have hzt : simVar 1 t t = 1 := by
      rw [simVar_apply, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
    have hdiff_sub : deriv (fun w ↦
        (t ^ ((1 : ℝ) - 1) * (2 * 3 * uR (simVar 1 w t) + 1 * simVar 1 w t)) *
          (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t)) -
        (t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv uR (simVar 1 w t) + 1 * simVar 1 w t)) *
          (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t))) t =
        1 * 3 * t ^ (-((1 : ℝ) - 1)) * (VR 1 - VL 1) * uR 1 * uL 1 -
          1 * 3 * t ^ (-((1 : ℝ) + 1)) * (VR 1 - VL 1) * uR 1 * uL 1 := by
      have hsub : deriv (fun w ↦
          (t ^ ((1 : ℝ) - 1) * (2 * 3 * uR (simVar 1 w t) + 1 * simVar 1 w t)) *
            (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t)) -
          (t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv uR (simVar 1 w t) + 1 * simVar 1 w t)) *
            (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t))) t =
          deriv (fun w ↦
            (t ^ ((1 : ℝ) - 1) * (2 * 3 * uR (simVar 1 w t) + 1 * simVar 1 w t)) *
              (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t))) t -
          deriv (fun w ↦
            (t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv uR (simVar 1 w t) + 1 * simVar 1 w t)) *
              (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t))) t :=
        deriv_fun_sub hdc_lit hdc_rep
      have hRl : 1 * 3 * t ^ (-((1 : ℝ) - 1)) * (VR (simVar 1 t t) - VL (simVar 1 t t)) *
          uR (simVar 1 t t) * uL (simVar 1 t t) =
          1 * 3 * t ^ (-((1 : ℝ) - 1)) * (VR 1 - VL 1) * uR 1 * uL 1 := by
        rw [hzt]
      have hRr : 1 * 3 * t ^ (-((1 : ℝ) + 1)) * (VR (simVar 1 t t) - VL (simVar 1 t t)) *
          uR (simVar 1 t t) * uL (simVar 1 t t) =
          1 * 3 * t ^ (-((1 : ℝ) + 1)) * (VR 1 - VL 1) * uR 1 * uL 1 := by
        rw [hzt]
      rw [hsub]
      linarith [hpde_lit, hpde_rep, hRl, hRr]
    have hfun : (fun w : ℝ ↦
        (t ^ ((1 : ℝ) - 1) * (2 * 3 * uR (simVar 1 w t) + 1 * simVar 1 w t)) *
          (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t)) -
        (t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv uR (simVar 1 w t) + 1 * simVar 1 w t)) *
          (1 * t ^ (-(1 : ℝ)) * uL (simVar 1 w t))) =
        fun w : ℝ ↦ t ^ (-(1 : ℝ)) * φ (w * t ^ (-(1 : ℝ))) := by
      ext w
      have hpow0 : t ^ ((1 : ℝ) - 1) = 1 := by rw [sub_self, Real.rpow_zero]
      rw [hpow0]
      dsimp only [φ]
      rw [hzw]
      ring
    have hz_deriv : HasDerivAt (fun w : ℝ ↦ w * t ^ (-(1 : ℝ))) (t ^ (-(1 : ℝ))) t := by
      simpa using (hasDerivAt_id' t).mul_const (t ^ (-(1 : ℝ)))
    have hmul_t : t * t ^ (-(1 : ℝ)) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
    have hcomp : HasDerivAt (fun w : ℝ ↦ t ^ (-(1 : ℝ)) * φ (w * t ^ (-(1 : ℝ))))
        (t ^ (-(1 : ℝ)) * (deriv φ 1 * t ^ (-(1 : ℝ)))) t := by
      have hc : HasDerivAt φ (deriv φ 1) (t * t ^ (-(1 : ℝ))) := by
        rw [hmul_t]
        exact hφ_diff.hasDerivAt
      exact ((hc.comp t hz_deriv).const_mul (t ^ (-(1 : ℝ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hfun, hcomp.deriv] at hdiff_sub
    have hsq : t ^ (-(1 : ℝ)) * (deriv φ 1 * t ^ (-(1 : ℝ))) = deriv φ 1 / t ^ 2 := by
      rw [Real.rpow_neg_one]
      field_simp [ht.ne']
    rw [hsq] at hdiff_sub
    exact hdiff_sub
  have ht1 := hstep 1 one_pos
  have ht2 := hstep 2 (by norm_num)
  norm_num at ht1 ht2
  have hR1 : 1 * 3 * (1 : ℝ) ^ (-((1 : ℝ) + 1)) *
      (VR (simVar 1 1 1) - VL (simVar 1 1 1)) * uR (simVar 1 1 1) * uL (simVar 1 1 1) ≠ 0 :=
    radial_joint_nonvacuity.2.2.2.2.2.2.2
  simp only [simVar_apply, Real.rpow_neg_one, inv_one, mul_one, Real.one_rpow] at hR1
  have hzero : 1 * 3 * (VR 1 - VL 1) * uR 1 * uL 1 = 0 := by linarith
  exact hR1 (by linear_combination hzero)

/-- **Disproof of literal Eq. convection alone (`SUSY_similarCDR_arX.tex`,
line 274)**: even when `s = s' = 0` so `R(x, t) = 0`, omitting the derivative on `u₀^(0)` in
`C(x, t)` fails the CDR PDE on `(0, ∞)` for the radial oscillator ground state at `(x, t) = (2, 1)`.
-/
theorem erratum_sec5_2_literal_convection :
    let u0 := radialWavefun 1 1 0
    let V0 := radialPotential 1 1
    ¬ SatisfiesCDROn (Ioi (0 : ℝ))
        (fun x t ↦ 1 * t ^ (-(1 : ℝ)) * u0 (simVar 1 x t))
        (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 1 * u0 (simVar 1 x t) + 1 * simVar 1 x t))
        (fun x t ↦ 1 * t ^ (2 * (1 : ℝ) - 1) * u0 (simVar 1 x t))
        (fun x t ↦ 1 * 1 * t ^ (-((1 : ℝ) + 1)) * (V0 (simVar 1 x t) - V0 (simVar 1 x t)) *
          u0 (simVar 1 x t) * u0 (simVar 1 x t)) := by
  intro u0 V0 hLit
  have hRep0 := radial_cdr_satisfiesCDROn 1 one_pos one_pos 0 0 0 0 rfl 1 1
  simp only [Nat.cast_zero, add_zero, mul_zero, zero_mul] at hRep0
  have hRep : SatisfiesCDROn (Ioi (0 : ℝ))
      (fun x t ↦ 1 * t ^ (-(1 : ℝ)) * u0 (simVar 1 x t))
      (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 1 * deriv u0 (simVar 1 x t) + 1 * simVar 1 x t))
      (fun x t ↦ 1 * t ^ (2 * (1 : ℝ) - 1) * u0 (simVar 1 x t))
      (fun x t ↦ 1 * 1 * t ^ (-((1 : ℝ) + 1)) * (V0 (simVar 1 x t) - V0 (simVar 1 x t)) *
        u0 (simVar 1 x t) * u0 (simVar 1 x t)) := by
    simpa only [add_zero] using hRep0
  obtain ⟨_, hdc_rep, _, _, hpde_rep⟩ := hRep 2 (by norm_num) 1 (by norm_num)
  obtain ⟨_, hdc_lit, _, _, hpde_lit⟩ := hLit 2 (by norm_num) 1 (by norm_num)
  have hdiff_eq : deriv (fun w ↦
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * deriv u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1)) -
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1))) 2 = 0 := by
    have hsub : deriv (fun w ↦
        ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * deriv u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
          (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1)) -
        ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
          (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1))) 2 =
        deriv (fun w ↦
          ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * deriv u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
            (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1))) 2 -
        deriv (fun w ↦
          ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
            (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1))) 2 :=
      deriv_fun_sub hdc_rep hdc_lit
    rw [hsub]
    linarith [hpde_rep, hpde_lit]
  have hev : (fun w : ℝ ↦
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * deriv u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1)) -
      ((1 : ℝ) ^ ((1 : ℝ) - 1) * (2 * 1 * u0 (simVar 1 w 1) + 1 * simVar 1 w 1)) *
        (1 * (1 : ℝ) ^ (-(1 : ℝ)) * u0 (simVar 1 w 1))) =ᶠ[nhds 2]
      fun w : ℝ ↦ 2 * ((deriv u0 w - u0 w) * u0 w) := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    simp only [simVar_apply, Real.rpow_neg_one, inv_one, mul_one]
    have hpow0 : (1 : ℝ) ^ ((1 : ℝ) - 1) = 1 := by norm_num
    rw [hpow0]
    ring
  have hu0_c3 : ContDiffOn ℝ 3 u0 (Ioi (0 : ℝ)) := radialWavefun_contDiffOn one_pos 0
  have hu0_diff : DifferentiableAt ℝ u0 2 :=
    (hu0_c3.differentiableOn (by norm_num) 2 (by norm_num : (2 : ℝ) ∈ Ioi 0)).differentiableAt
      (isOpen_Ioi.mem_nhds (by norm_num))
  have hu0'_diff : DifferentiableAt ℝ (deriv u0) 2 :=
    ((hu0_c3.deriv_of_isOpen isOpen_Ioi (by norm_num)).differentiableOn one_ne_zero 2
      (by norm_num : (2 : ℝ) ∈ Ioi 0)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hd_u0_2 : deriv u0 2 = 0 := by
    have hev_u0 : u0 =ᶠ[nhds (2 : ℝ)]
        fun w ↦ radialNormConst 1 1 0 * (1 / 2 * w ^ 2 * Real.exp (-(1 / 4 * w ^ 2))) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) ∈ Ioi 0)] with w (hw : 0 < w)
      dsimp only [u0]
      rw [radialWavefun_apply, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
      have hpow1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
      rw [hpow1, Real.rpow_one]
      congr 1
      ring_nf
    have hpoly : HasDerivAt (fun w : ℝ ↦ 1 / 2 * w ^ 2) 2 2 := by
      have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2) 4 2 :=
        ((hasDerivAt_id' (2 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
      exact (hp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-(1 / 4 * w ^ 2))) (-Real.exp (-1)) 2 := by
      have hlin : HasDerivAt (fun w : ℝ ↦ -(1 / 4 * w ^ 2)) (-1) 2 := by
        have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2) 4 2 :=
          ((hasDerivAt_id' (2 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
        exact (hp.const_mul (1 / 4 : ℝ)).neg.congr_deriv (by ring)
      have he := hlin.exp
      have hval : -(1 / 4 * (2 : ℝ) ^ 2) = -1 := by norm_num
      rw [hval] at he
      exact he.congr_deriv (by ring)
    have hfull := (hpoly.fun_mul hexp).const_mul (radialNormConst 1 1 0)
    rw [(hfull.congr_of_eventuallyEq hev_u0).deriv]
    ring_nf
  have hdd_u0_2 : deriv (deriv u0) 2 = -u0 2 := by
    have hode := (radialWavefun_isSchrodingerSolOn (ℓ := 1) one_pos 0).2 2 (by norm_num)
    change -deriv (deriv u0) 2 + (V0 2 - radialEnergy 1 0) * u0 2 = 0 at hode
    have hV : V0 2 - radialEnergy 1 0 = -1 := by
      dsimp only [V0]
      simp only [radialPotential_apply, radialEnergy_apply]
      norm_num
    rw [hV] at hode
    linarith
  have hd_prod : HasDerivAt (fun w : ℝ ↦ 2 * ((deriv u0 w - u0 w) * u0 w))
      (2 * ((deriv (deriv u0) 2 - deriv u0 2) * u0 2 + (deriv u0 2 - u0 2) * deriv u0 2)) 2 :=
    ((hu0'_diff.hasDerivAt.sub hu0_diff.hasDerivAt).mul hu0_diff.hasDerivAt).const_mul 2
  rw [(hd_prod.congr_of_eventuallyEq hev).deriv, hd_u0_2, hdd_u0_2] at hdiff_eq
  have hsq : u0 2 ^ 2 = 0 := by linarith
  have hpos : 0 < u0 2 := radialWavefun_ground_pos one_pos one_pos (by norm_num)
  linarith [sq_pos_of_pos hpos]

/-- **Disproof of literal Eq. reaction exponent alone (`SUSY_similarCDR_arX.tex`,
line 275)**: using `t^(-(α - 1))` instead of `t^(-(α + 1))` fails on the Section 5.3 Fig. 1
benchmark at `(x, t) = (2, 2)` even when `C(x, t)` is repaired. -/
theorem erratum_sec5_2_literal_reaction :
    let uL := radialWavefun 1 (1 + (1 : ℕ)) 3
    let uR := radialWavefun 1 (1 + (3 : ℕ)) 1
    let VL := fun z ↦ radialPotential 1 (1 + (1 : ℕ)) z + 2 * ((1 : ℕ) : ℝ) * 1
    let VR := fun z ↦ radialPotential 1 (1 + (3 : ℕ)) z + 2 * ((3 : ℕ) : ℝ) * 1
    ¬ SatisfiesCDROn (Ioi (0 : ℝ))
        (fun x t ↦ 1 * t ^ (-(1 : ℝ)) * uL (simVar 1 x t))
        (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv uR (simVar 1 x t) + 1 * simVar 1 x t))
        (fun x t ↦ 3 * t ^ (2 * (1 : ℝ) - 1) * uR (simVar 1 x t))
        (fun x t ↦ 1 * 3 * t ^ (-((1 : ℝ) - 1)) * (VR (simVar 1 x t) - VL (simVar 1 x t)) *
          uR (simVar 1 x t) * uL (simVar 1 x t)) := by
  intro uL uR VL VR hLit
  have hRep := radial_benchmark_fig1_satisfiesCDROn
  obtain ⟨_, _, _, _, hpde_lit⟩ := hLit 2 (by norm_num) 2 (by norm_num)
  obtain ⟨_, _, _, _, hpde_rep⟩ := hRep 2 (by norm_num) 2 (by norm_num)
  have hR_eq : 1 * 3 * (2 : ℝ) ^ (-((1 : ℝ) - 1)) *
        (VR (simVar 1 2 2) - VL (simVar 1 2 2)) * uR (simVar 1 2 2) * uL (simVar 1 2 2) =
      1 * 3 * (2 : ℝ) ^ (-((1 : ℝ) + 1)) *
        (VR (simVar 1 2 2) - VL (simVar 1 2 2)) * uR (simVar 1 2 2) * uL (simVar 1 2 2) := by
    linarith
  have hz22 : simVar 1 2 2 = 1 := by
    rw [simVar_apply, Real.rpow_neg_one, mul_inv_cancel₀ (by norm_num)]
  rw [hz22] at hR_eq
  have hp0 : (2 : ℝ) ^ (-((1 : ℝ) - 1)) = 1 := by norm_num
  have hp2 : (2 : ℝ) ^ (-((1 : ℝ) + 1)) = 1 / 4 := by norm_num
  rw [hp0, hp2] at hR_eq
  have hR1 : 1 * 3 * (1 : ℝ) ^ (-((1 : ℝ) + 1)) *
      (VR (simVar 1 1 1) - VL (simVar 1 1 1)) * uR (simVar 1 1 1) * uL (simVar 1 1 1) ≠ 0 :=
    radial_joint_nonvacuity.2.2.2.2.2.2.2
  simp only [simVar_apply, Real.rpow_neg_one, inv_one, mul_one, Real.one_rpow] at hR1
  have hzero : 1 * 3 * (VR 1 - VL 1) * uR 1 * uL 1 = 0 := by linarith
  exact hR1 hzero

/-! ### Section 3: Disproofs for Section 5.3 Potential and Normalization (Lines 290, 300--305) -/

/-- **Disproof of Section 5.3 literal radial potential (`SUSY_similarCDR_arX.tex`, line 290)**:
the centrifugal term `(ℓ + 1) / x²` (missing factor `ℓ`) fails the ground-state Schroedinger
equation for `ω = 1, ℓ = 2` at `x = 1`. -/
theorem erratum_sec5_3_potential_schrodinger :
    ¬ IsSchrodingerSolOn (Ioi (0 : ℝ))
        (fun x ↦ 1 / 4 * (1 : ℝ) ^ 2 * x ^ 2 + (2 + 1) / x ^ 2 - 1 * (2 + 3 / 2))
        (radialEnergy 1 0) (radialWavefun 1 2 0) := by
  intro hLit
  have hRep := radialWavefun_isSchrodingerSolOn (ω := 1) (ℓ := 2) one_pos 0
  have h1 := hLit.2 1 (by norm_num)
  have h2 := hRep.2 1 (by norm_num)
  dsimp only at h1
  rw [radialPotential_apply] at h2
  have hmul : (-3 : ℝ) * radialWavefun 1 2 0 1 = 0 := by linarith
  exact (mul_ne_zero (by norm_num)
    (radialWavefun_ground_pos one_pos (by norm_num) one_pos).ne') hmul

/-- **Disproof of Section 5.3 literal normalization constant (`SUSY_similarCDR_arX.tex`,
lines 300--305)**: using exponent `-1` instead of `-1/2` gives `L²((0, ∞))` norm squared
`1 / 2 ≠ 1` at `ω = 1, ℓ = 3/2, n = 0`. -/
theorem erratum_sec5_3_normConst_not_unit :
    let Nlit : ℝ := (2 * (1 : ℝ)) ^ ((1 : ℝ) / 4) *
      (Ring.choose ((3 / 2 : ℝ) + 1 / 2 + (0 : ℕ)) 0 *
        Real.Gamma ((3 / 2 : ℝ) + 3 / 2)) ^ (-(1 : ℝ))
    let ulit : ℝ → ℝ := fun x ↦ Nlit *
      ((1 / 2 * 1 * x ^ 2) ^ (((3 / 2 : ℝ) + 1) / 2) * Real.exp (-(1 / 2 * 1 * x ^ 2) / 2) *
        (Polynomial.genLaguerre ℝ ((3 / 2 : ℝ) + 1 / 2) 0).eval (1 / 2 * 1 * x ^ 2))
    ∫ x in Ioi (0 : ℝ), ulit x * ulit x = 1 / 2 ∧
      ∫ x in Ioi (0 : ℝ), ulit x * ulit x ≠ 1 := by
  intro Nlit ulit
  have hgam : Real.Gamma ((3 / 2 : ℝ) + 3 / 2) = 2 := by
    have harg : (3 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [harg, Real.Gamma_nat_eq_factorial]
    norm_num
  have hc : Ring.choose ((3 / 2 : ℝ) + 1 / 2 + (0 : ℕ)) 0 = 1 := by
    rw [Ring.choose_zero_right]
  have hN_lit : Nlit = (2 : ℝ) ^ ((1 : ℝ) / 4) * 2⁻¹ := by
    dsimp only [Nlit]
    rw [hc, one_mul, hgam, mul_one, Real.rpow_neg_one]
  have hN_rep : radialNormConst 1 (3 / 2) 0 =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [radialNormConst_apply, hc, one_mul, hgam, mul_one]
  have hratio : Nlit / radialNormConst 1 (3 / 2) 0 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hN_lit, hN_rep]
    have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2m : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add (by norm_num), show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num,
        Real.rpow_neg_one]
    field_simp [h24, h2m]
    linarith [hsq]
  have hratio_sq : (Nlit / radialNormConst 1 (3 / 2) 0) ^ 2 = 1 / 2 := by
    rw [hratio, sq, ← Real.rpow_add (by norm_num),
      show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hrel : ∀ x : ℝ, ulit x * ulit x =
      (Nlit / radialNormConst 1 (3 / 2) 0) ^ 2 *
        (radialWavefun 1 (3 / 2) 0 x * radialWavefun 1 (3 / 2) 0 x) := by
    intro x
    have hN_ne : radialNormConst 1 (3 / 2) 0 ≠ 0 :=
      (radialNormConst_pos one_pos (by norm_num) 0).ne'
    dsimp only [ulit]
    rw [radialWavefun_apply]
    field_simp [hN_ne]
  have hint : ∫ x in Ioi (0 : ℝ), ulit x * ulit x = 1 / 2 := by
    simp_rw [hrel]
    rw [integral_const_mul, radialWavefun_orthonormal one_pos (by norm_num) 0 0,
      show (if (0 : ℕ) = 0 then (1 : ℝ) else 0) = 1 by simp, mul_one, hratio_sq]
  exact ⟨hint, by rw [hint]; norm_num⟩

end Papers.arxiv_2409_09503

end
