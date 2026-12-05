module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CircleReal.Basic
public import PaperLib.Analysis.Sobolev.CircleReal.Operators
public import PaperLib.Analysis.Sobolev.CircleReal.Nemytskii
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
# Errata Counterexamples and Repairs for `arXiv:2412.17733`

This module formalizes under standard Lean axioms explicit counterexamples on genuine periodic
Sobolev spaces (`TauCeti.CircleRealSobolev` and `WithLp 2` product Hilbert spaces) satisfying
all standing hypotheses of Faver, Hupkes, and Wright (`arXiv:2412.17733`), together with verified
repairs, for four discrepancies in the compiled preprint (`position.tex`; the fifth, concerning
the uniform-in-`r` amplitude bound in `thm: quant`, is formalized in `ErrataQuantitative.lean`):

1. **Critical-frequency bounds missing `|c|` (`thm: eigenvalues (iii)`,
   `\eqref{eqn: omegac-ineq}`)**: at `κ = 2`, `w = 1`, `c = -2 < -c_⋆`, there exists `ω_c > 0`
   solving `c ^ 2 * ω_c ^ 2 = λ_+(ω_c)`, whereas both printed bounds with `c` in the denominator
   are strictly negative (`criticalFreq_neg_speed_violates_printed_bounds`); replacing `c` with
   `|c|` restores the two-sided estimate (`criticalFreq_abs_bounds`).
2. **Vanishing printed normalization constant (`\eqref{eqn: Nu-c}`)**: at `κ = 1`, `w = 2`,
   `c = 4 / π > c_⋆`, the critical frequency is `ω_c = π / 2`, where the printed formula `Nu_c`
   evaluates to `0` (`printedNu_counterexample`), collapsing `ν₁^c` and `ν₂^c` to `0`; the true
   normalization `√2 * |μ_c|_2` stays strictly positive and yields orthonormal eigenvectors
   (`repairedNu_pos`, `repairedNu1_norm_sq`, `repairedNu2_norm_sq`, `repairedNu_ortho`).
3. **Mass-dimer symmetry parity (`lines 2166–2167`, `lem: nub-pm (i)`) and signed transversality
   (`lem: nub-pm (iii)`)**: for the genuine smooth mass dimer (`κ = 1`, `w = 2`, `m = 1 / 2`,
   `V₁(r) = V₂(r) = r^2 / 2 + r^3 / 3`, `c = 2 > c_⋆`), `S_M = -R` is a true dimer symmetry, yet
   `S_M ν₁^c = -ν₁^c ≠ ν₁^c`, so `ν_-^c = ν₁^c` satisfies `S_M ν_-^c = -ν_-^c ≠ ν_-^c`, and
   `ν_+^c = ν₂^c` satisfies `⟪L_c'[ω_c] ν_+^c, ν_+^c⟫ < 0` strictly (missing `|·|` in the infimum).
4. **Inconsistent abstract quantitative symmetry hypothesis (`thm: quant` Hypothesis `(viii)`)**:
   requiring `⟨Φ_ε(φ, ω), T_ε φ⟩ = 0` alongside `T_ε ν^ε = μ₁^ε` forces
   `⟨D²_{φω} Φ_ε(0, ω_ε) ν^ε, μ₁^ε⟩ = 0`, contradicting uniform transversality (`(iv)`) whenever
   `μ₂^ε ≠ 0` (`thmQuant_hyp_viii_inconsistent`); in the long-wave dimer setting, `∂_x ν₁^c = -ν₂^c`
   gives `T_ε ν^ε = -μ₂^ε ≠ μ₁^ε`.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Sobolev TauCeti Topology
open scoped InnerProductSpace Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Dispersion relation and critical-frequency bounds -/

/-- The auxiliary square-root term `ρ̃(K)` in the dimer dispersion relation. -/
noncomputable def dimerRho (κ w K : ℝ) : ℝ :=
  √((1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2))

theorem dimerRho_def (κ w K : ℝ) : dimerRho κ w K =
    √((1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2)) := rfl

/-- The upper dispersion branch `λ̃_+(K) = ((1 + κ)(1 + w) + ρ̃(K)) / 2`. -/
noncomputable def dimerLambdaPlus (κ w K : ℝ) : ℝ :=
  (1 + κ) * (1 + w) / 2 + dimerRho κ w K / 2

theorem dimerLambdaPlus_def (κ w K : ℝ) :
    dimerLambdaPlus κ w K = (1 + κ) * (1 + w) / 2 + dimerRho κ w K / 2 := rfl

/-- The lattice speed of sound `c_⋆ = √(4 κ w / ((1 + κ)(1 + w)))`. -/
noncomputable def dimerCStar (κ w : ℝ) : ℝ := √(4 * κ * w / ((1 + κ) * (1 + w)))

theorem dimerCStar_def (κ w : ℝ) : dimerCStar κ w = √(4 * κ * w / ((1 + κ) * (1 + w))) := rfl

/-- The printed lower bound on `ω_c` using `c` instead of `|c|`. -/
noncomputable def printedOmegaLower (κ w c : ℝ) : ℝ := √(dimerLambdaPlus κ w (Real.pi / 2)) / c

theorem printedOmegaLower_def (κ w c : ℝ) :
    printedOmegaLower κ w c = √(dimerLambdaPlus κ w (Real.pi / 2)) / c := rfl

/-- The printed upper bound on `ω_c` using `c` instead of `|c|`. -/
noncomputable def printedOmegaUpper (κ w c : ℝ) : ℝ := √((1 + κ) * (1 + w)) / c

theorem printedOmegaUpper_def (κ w c : ℝ) :
    printedOmegaUpper κ w c = √((1 + κ) * (1 + w)) / c := rfl

theorem dimerRho_nonneg (κ w K : ℝ) : 0 ≤ dimerRho κ w K := Real.sqrt_nonneg _

theorem dimerRho_le_mul {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w) (K : ℝ) :
    dimerRho κ w K ≤ (1 + κ) * (1 + w) := by
  rw [dimerRho]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcos : 4 * w * Real.cos K ^ 2 ≤ 4 * w * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_sq_le_one K) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 4 * κ)]

theorem dimerRho_pi_div_two_le {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w) (K : ℝ) :
    dimerRho κ w (Real.pi / 2) ≤ dimerRho κ w K := by
  rw [dimerRho, dimerRho, Real.cos_pi_div_two]; refine Real.sqrt_le_sqrt ?_
  have hpos : 0 ≤ 4 * κ * (4 * w * Real.cos K ^ 2) := by positivity
  norm_num; linarith

theorem dimerLambdaPlus_pi_div_two_le {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w) (K : ℝ) :
    dimerLambdaPlus κ w (Real.pi / 2) ≤ dimerLambdaPlus κ w K := by
  rw [dimerLambdaPlus, dimerLambdaPlus]; linarith [dimerRho_pi_div_two_le hκ hw K]

theorem dimerLambdaPlus_le_mul {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w) (K : ℝ) :
    dimerLambdaPlus κ w K ≤ (1 + κ) * (1 + w) := by
  rw [dimerLambdaPlus]; linarith [dimerRho_le_mul hκ hw K]

/-- Repaired two-sided critical-frequency estimate with `|c|` in the denominator, valid for
all positive material parameters `κ > 0`, `w > 0`, nonzero wave speed `c ≠ 0`, and any critical
frequency `ω_c > 0` satisfying `c ^ 2 * ω_c ^ 2 = λ̃_+(ω_c)`. -/
theorem criticalFreq_abs_bounds {κ w c ω_c : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hc : c ≠ 0)
    (hω : 0 < ω_c) (hdisp : c ^ 2 * ω_c ^ 2 = dimerLambdaPlus κ w ω_c) :
    √(dimerLambdaPlus κ w (Real.pi / 2)) / |c| ≤ ω_c ∧
      ω_c ≤ √((1 + κ) * (1 + w)) / |c| := by
  have hc_abs : 0 < |c| := abs_pos.2 hc
  have hsq : (|c| * ω_c) ^ 2 = dimerLambdaPlus κ w ω_c := by rw [mul_pow, sq_abs, hdisp]
  exact ⟨(div_le_iff₀ hc_abs).2 (mul_comm ω_c |c| ▸ (Real.sqrt_le_left
      (mul_nonneg hc_abs.le hω.le)).2 (hsq ▸ dimerLambdaPlus_pi_div_two_le hκ.le hw.le ω_c)),
    (le_div_iff₀ hc_abs).2 (mul_comm ω_c |c| ▸
      Real.le_sqrt_of_sq_le (hsq ▸ dimerLambdaPlus_le_mul hκ.le hw.le ω_c))⟩

/-- Existence of a positive critical frequency `ω_c > 0` at the admissible negative-speed
counterexample `κ = 2`, `w = 1`, `c = -2` (satisfying `κ > 1` and `|c| > c_⋆`). -/
theorem exists_criticalFreq_counterexample_neg_speed :
    (2 : ℝ) > 1 ∧ |(-2 : ℝ)| > dimerCStar 2 1 ∧
      ∃ ω_c > 0, (-2 : ℝ) ^ 2 * ω_c ^ 2 = dimerLambdaPlus 2 1 ω_c := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [dimerCStar, abs_neg, abs_of_pos two_pos, gt_iff_lt, Real.sqrt_lt' (by norm_num)]; norm_num
  · let f : ℝ → ℝ := fun K ↦ (-2 : ℝ) ^ 2 * K ^ 2 - dimerLambdaPlus 2 1 K
    have hf1 : f 1 ≤ 0 := by
      have hsq : (2 : ℝ) ≤ dimerRho 2 1 1 := by
        rw [dimerRho]; exact Real.le_sqrt_of_sq_le (by have := sq_nonneg (Real.cos 1); linarith)
      have hlam : dimerLambdaPlus 2 1 1 = 3 + dimerRho 2 1 1 / 2 := by rw [dimerLambdaPlus]; ring
      dsimp only [f]; rw [show (-2 : ℝ) ^ 2 * 1 ^ 2 = 4 by norm_num, hlam]; linarith
    have hf2 : 0 ≤ f 2 := by
      have hle := dimerLambdaPlus_le_mul (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) 2
      dsimp only [f]; linarith
    have hc : Continuous f := by dsimp only [f, dimerLambdaPlus, dimerRho]; fun_prop
    obtain ⟨ω_c, hm, hr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
      ⟨hf1, hf2⟩
    exact ⟨ω_c, by linarith [hm.1], by dsimp only [f] at hr; linarith⟩

/-- Disproof of the printed critical-frequency inequality without `|c|`: at `κ = 2`, `w = 1`,
`c = -2 < -c_⋆`, both printed bounds are strictly negative while every positive critical
frequency satisfies `ω_c > 0`, violating `ω_c ≤ printedOmegaUpper 2 1 (-2)`. -/
theorem criticalFreq_neg_speed_violates_printed_bounds {ω_c : ℝ} (hω : 0 < ω_c)
    (_hdisp : (-2 : ℝ) ^ 2 * ω_c ^ 2 = dimerLambdaPlus 2 1 ω_c) :
    printedOmegaLower 2 1 (-2) = -1 ∧ printedOmegaLower 2 1 (-2) < 0 ∧
      printedOmegaUpper 2 1 (-2) < 0 ∧ ¬ (ω_c ≤ printedOmegaUpper 2 1 (-2)) := by
  have hrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hpi2 : dimerLambdaPlus 2 1 (Real.pi / 2) = 4 := by
    rw [dimerLambdaPlus, dimerRho, Real.cos_pi_div_two]; norm_num [hrt4]
  have hlo : printedOmegaLower 2 1 (-2) = -1 := by rw [printedOmegaLower, hpi2, hrt4]; norm_num
  have hhi_neg : printedOmegaUpper 2 1 (-2) < 0 := by
    rw [printedOmegaUpper]
    linarith [div_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < (1 + 2) * (1 + 1)))
      (by norm_num : (-2 : ℝ) < 0)]
  exact ⟨hlo, by linarith, hhi_neg, by linarith⟩

/-! ### Vanishing printed normalization constant and repair -/

/-- Exact printed normalization constant `Nu_c` from the paper. -/
noncomputable def printedNu (κ w ω : ℝ) : ℝ :=
  √2 * √(((1 - κ) ^ 2 + 4 * κ * Real.cos ω) ^ 2 +
    (((1 + κ) * (1 - w) + dimerRho κ w ω) / 2) ^ 2)

theorem printedNu_def (κ w ω : ℝ) : printedNu κ w ω = √2 * √(((1 - κ) ^ 2 +
    4 * κ * Real.cos ω) ^ 2 + (((1 + κ) * (1 - w) + dimerRho κ w ω) / 2) ^ 2) := rfl

/-- Repaired normalization constant `√2 * |μ_c|_2`. -/
noncomputable def repairedNu (κ ω c : ℝ) : ℝ :=
  √2 * √((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + (1 + κ - c ^ 2 * ω ^ 2) ^ 2)

theorem repairedNu_def (κ ω c : ℝ) : repairedNu κ ω c =
    √2 * √((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + (1 + κ - c ^ 2 * ω ^ 2) ^ 2) := rfl

/-- Dispersion-side expression for the repaired normalization constant `√2 * |μ_c|_2`. -/
noncomputable def repairedNuDisp (κ w ω : ℝ) : ℝ :=
  √2 * √((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 +
    (((1 + κ) * (1 - w) - dimerRho κ w ω) / 2) ^ 2)

theorem repairedNuDisp_def (κ w ω : ℝ) : repairedNuDisp κ w ω =
    √2 * √((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 +
      (((1 + κ) * (1 - w) - dimerRho κ w ω) / 2) ^ 2) := rfl

theorem repairedNu_eq_repairedNuDisp {κ w ω c : ℝ}
    (hdisp : c ^ 2 * ω ^ 2 = dimerLambdaPlus κ w ω) :
    repairedNu κ ω c = repairedNuDisp κ w ω := by
  rw [repairedNu, repairedNuDisp, show 1 + κ - c ^ 2 * ω ^ 2 =
    ((1 + κ) * (1 - w) - dimerRho κ w ω) / 2 by rw [hdisp, dimerLambdaPlus]; ring]

/-- Algebraic lower bound `1 + κ - λ̃_+(ω) < 0` whenever `κ > 0`, `w > 0`, and `κ > 1 ∨ w > 1`,
showing that the second component of `μ_c` never vanishes. -/
theorem one_add_sub_dimerLambdaPlus_lt_zero {κ w ω : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hhet : 1 < κ ∨ 1 < w) : 1 + κ - dimerLambdaPlus κ w ω < 0 := by
  rw [show 1 + κ - dimerLambdaPlus κ w ω = ((1 + κ) * (1 - w) - dimerRho κ w ω) / 2 by
    rw [dimerLambdaPlus]; ring]
  have hr : 0 ≤ dimerRho κ w ω := dimerRho_nonneg κ w ω
  rcases hhet with hκ1 | hw1
  · have hlt : (1 + κ) * (1 - w) < dimerRho κ w ω := by
      have hid : (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos ω ^ 2) =
          ((1 + κ) * (1 - w)) ^ 2 + 4 * w * (1 - κ) ^ 2 + 16 * κ * w * Real.cos ω ^ 2 := by ring
      have hne : 1 - κ ≠ 0 := by linarith
      have hpos : 0 < 4 * w * (1 - κ) ^ 2 + 16 * κ * w * Real.cos ω ^ 2 := by
        have : 0 < 4 * w * (1 - κ) ^ 2 := by positivity
        linarith [show 0 ≤ 16 * κ * w * Real.cos ω ^ 2 by positivity]
      rcases le_or_gt ((1 + κ) * (1 - w)) 0 with hle0 | hgt0
      · by_cases hz : (1 + κ) * (1 - w) = 0
        · rw [hz, dimerRho, Real.sqrt_pos]; linarith [sq_nonneg ((1 + κ) * (1 - w))]
        · linarith [lt_of_le_of_ne hle0 hz]
      · rw [dimerRho, Real.lt_sqrt (by linarith)]; linarith
    linarith
  · linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 + κ) (by linarith : 1 - w < 0)]

theorem repairedNu_pos {κ w ω c : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hhet : 1 < κ ∨ 1 < w)
    (hdisp : c ^ 2 * ω ^ 2 = dimerLambdaPlus κ w ω) : 0 < repairedNu κ ω c := by
  have hneg : 1 + κ - c ^ 2 * ω ^ 2 < 0 := hdisp ▸ one_add_sub_dimerLambdaPlus_lt_zero hκ hw hhet
  rw [repairedNu]; refine mul_pos (Real.sqrt_pos.2 two_pos) (Real.sqrt_pos.2 ?_)
  have : 0 < (1 + κ - c ^ 2 * ω ^ 2) ^ 2 := sq_pos_of_neg hneg
  linarith [sq_nonneg (1 - κ), show 0 ≤ 4 * κ * Real.cos ω ^ 2 by positivity]

/-- Concrete trigonometric profile `ν₁(x)` in `WithLp 2 (CircleRealSobolev s × CircleRealSobolev s)`
from `e^{±ix} (e^{±iω} + κ e^{∓iω}, 1 + κ - c² ω²)` divided by `Nu`. -/
noncomputable def eigenVec1 (s : ℝ) (κ ω c Nu : ℝ) :
    WithLp 2 (CircleRealSobolev s × CircleRealSobolev s) :=
  WithLp.toLp 2 (CircleRealSobolev.cosMode 1 (2 * (1 + κ) * Real.cos ω / Nu) -
      CircleRealSobolev.sinMode 1 (2 * (1 - κ) * Real.sin ω / Nu),
    CircleRealSobolev.cosMode 1 (2 * (1 + κ - c ^ 2 * ω ^ 2) / Nu))

/-- Concrete trigonometric profile `ν₂(x)` in `WithLp 2 (CircleRealSobolev s × CircleRealSobolev s)`
from `S^{-π/2} ν₁`. -/
noncomputable def eigenVec2 (s : ℝ) (κ ω c Nu : ℝ) :
    WithLp 2 (CircleRealSobolev s × CircleRealSobolev s) :=
  WithLp.toLp 2 (CircleRealSobolev.cosMode 1 (2 * (1 - κ) * Real.sin ω / Nu) +
      CircleRealSobolev.sinMode 1 (2 * (1 + κ) * Real.cos ω / Nu),
    CircleRealSobolev.sinMode 1 (2 * (1 + κ - c ^ 2 * ω ^ 2) / Nu))

theorem eigenVec1_def (s κ ω c Nu : ℝ) : eigenVec1 s κ ω c Nu = WithLp.toLp 2
    (CircleRealSobolev.cosMode 1 (2 * (1 + κ) * Real.cos ω / Nu) -
       CircleRealSobolev.sinMode 1 (2 * (1 - κ) * Real.sin ω / Nu),
     CircleRealSobolev.cosMode 1 (2 * (1 + κ - c ^ 2 * ω ^ 2) / Nu)) := rfl

theorem eigenVec2_def (s κ ω c Nu : ℝ) : eigenVec2 s κ ω c Nu = WithLp.toLp 2
    (CircleRealSobolev.cosMode 1 (2 * (1 - κ) * Real.sin ω / Nu) +
       CircleRealSobolev.sinMode 1 (2 * (1 + κ) * Real.cos ω / Nu),
     CircleRealSobolev.sinMode 1 (2 * (1 + κ - c ^ 2 * ω ^ 2) / Nu)) := rfl

/-- First oscillatory eigenfunction `ν₁^c` normalized by the printed formula `printedNu`. -/
noncomputable def printedNu1 (s κ w ω c : ℝ) := eigenVec1 s κ ω c (printedNu κ w ω)

/-- Second oscillatory eigenfunction `ν₂^c` normalized by the printed formula `printedNu`. -/
noncomputable def printedNu2 (s κ w ω c : ℝ) := eigenVec2 s κ ω c (printedNu κ w ω)

/-- First oscillatory eigenfunction `ν₁^c` normalized by the repaired factor `repairedNu`. -/
noncomputable def repairedNu1 (s κ ω c : ℝ) := eigenVec1 s κ ω c (repairedNu κ ω c)

/-- Second oscillatory eigenfunction `ν₂^c` normalized by the repaired factor `repairedNu`. -/
noncomputable def repairedNu2 (s κ ω c : ℝ) := eigenVec2 s κ ω c (repairedNu κ ω c)

private theorem withLp_prod_eq_iff {E F : Type*} {x y : WithLp 2 (E × F)} :
    x = y ↔ (WithLp.ofLp x).1 = (WithLp.ofLp y).1 ∧ (WithLp.ofLp x).2 = (WithLp.ofLp y).2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ congrArg (WithLp.toLp 2) (Prod.ext h1 h2)⟩

/-- Disproof of the printed normalization formula: at the genuine mass-dimer parameters `κ = 1`,
`w = 2 > 1`, `c = 4 / π > c_⋆`, the critical frequency is `ω_c = π / 2`, where
`printedNu 1 2 (π / 2) = 0`, causing `printedNu1` and `printedNu2` to vanish identically. -/
theorem printedNu_counterexample :
    (2 : ℝ) > 1 ∧ (4 / Real.pi : ℝ) > dimerCStar 1 2 ∧
      (4 / Real.pi : ℝ) ^ 2 * (Real.pi / 2) ^ 2 = dimerLambdaPlus 1 2 (Real.pi / 2) ∧
      printedNu 1 2 (Real.pi / 2) = 0 ∧ printedNu1 0 1 2 (Real.pi / 2) (4 / Real.pi) = 0 ∧
      printedNu2 0 1 2 (Real.pi / 2) (4 / Real.pi) = 0 ∧
      ‖printedNu1 0 1 2 (Real.pi / 2) (4 / Real.pi)‖ ≠ 1 := by
  have hc_gt : dimerCStar 1 2 < 4 / Real.pi := by
    rw [dimerCStar]; have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    exact (Real.sqrt_lt' (by positivity)).2 (by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; norm_num; nlinarith)
  have hrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hdisp : (4 / Real.pi : ℝ) ^ 2 * (Real.pi / 2) ^ 2 = dimerLambdaPlus 1 2 (Real.pi / 2) := by
    rw [dimerLambdaPlus, dimerRho, Real.cos_pi_div_two,
      show (4 / Real.pi : ℝ) ^ 2 * (Real.pi / 2) ^ 2 = 4 by field_simp [Real.pi_ne_zero]; norm_num]
    norm_num [hrt4]
  have hnu0 : printedNu 1 2 (Real.pi / 2) = 0 := by
    rw [printedNu, dimerRho, Real.cos_pi_div_two]; norm_num [hrt4]
  have hvec1 : printedNu1 0 1 2 (Real.pi / 2) (4 / Real.pi) = 0 := by
    rw [printedNu1, eigenVec1, hnu0, withLp_prod_eq_iff]; constructor <;> simp
  have hvec2 : printedNu2 0 1 2 (Real.pi / 2) (4 / Real.pi) = 0 := by
    rw [printedNu2, eigenVec2, hnu0, withLp_prod_eq_iff]; constructor <;> simp
  exact ⟨by norm_num, hc_gt, hdisp, hnu0, hvec1, hvec2, by rw [hvec1, norm_zero]; norm_num⟩

private theorem norm_sq_eigenVec1_zero (κ ω c Nu : ℝ) : ‖eigenVec1 0 κ ω c Nu‖ ^ 2 =
    ((2 * (1 + κ) * Real.cos ω / Nu) ^ 2 + (2 * (1 - κ) * Real.sin ω / Nu) ^ 2 +
      (2 * (1 + κ - c ^ 2 * ω ^ 2) / Nu) ^ 2) / 2 := by
  rw [eigenVec1, WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_sub_sq_real, CircleRealSobolev.inner_cosMode_sinMode, mul_zero, sub_zero,
    CircleRealSobolev.norm_cosMode_sq (s := 0) one_ne_zero,
    CircleRealSobolev.norm_sinMode_sq (s := 0) one_ne_zero,
    CircleRealSobolev.norm_cosMode_sq (s := 0) one_ne_zero]
  simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul]; ring

private theorem norm_sq_eigenVec2_zero (κ ω c Nu : ℝ) : ‖eigenVec2 0 κ ω c Nu‖ ^ 2 =
    ((2 * (1 - κ) * Real.sin ω / Nu) ^ 2 + (2 * (1 + κ) * Real.cos ω / Nu) ^ 2 +
      (2 * (1 + κ - c ^ 2 * ω ^ 2) / Nu) ^ 2) / 2 := by
  rw [eigenVec2, WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_add_sq_real, CircleRealSobolev.inner_cosMode_sinMode, mul_zero, add_zero,
    CircleRealSobolev.norm_cosMode_sq (s := 0) one_ne_zero,
    CircleRealSobolev.norm_sinMode_sq (s := 0) one_ne_zero,
    CircleRealSobolev.norm_sinMode_sq (s := 0) one_ne_zero]
  simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul]; ring

/-- Unit `L²` norm of the repaired eigenfunction `ν₁^c` whenever `repairedNu κ ω c > 0`. -/
theorem repairedNu1_norm_sq {κ ω c : ℝ} (hNu : 0 < repairedNu κ ω c) :
    ‖repairedNu1 0 κ ω c‖ ^ 2 = 1 := by
  rw [repairedNu1, norm_sq_eigenVec1_zero]
  have hnu_sq : repairedNu κ ω c ^ 2 =
      2 * ((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + (1 + κ - c ^ 2 * ω ^ 2) ^ 2) := by
    rw [repairedNu, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt]
    have htrig : (1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 =
        (1 + κ) ^ 2 * Real.cos ω ^ 2 + (1 - κ) ^ 2 * Real.sin ω ^ 2 := by
      linear_combination (1 - κ) ^ 2 * (Real.sin_sq_add_cos_sq ω).symm
    nlinarith [sq_nonneg (1 + κ - c ^ 2 * ω ^ 2), sq_nonneg ((1 + κ) * Real.cos ω),
      sq_nonneg ((1 - κ) * Real.sin ω)]
  have hnum : ((2 * (1 + κ) * Real.cos ω) ^ 2 + (2 * (1 - κ) * Real.sin ω) ^ 2 +
      (2 * (1 + κ - c ^ 2 * ω ^ 2)) ^ 2) / 2 = repairedNu κ ω c ^ 2 := by
    rw [hnu_sq]; linear_combination 2 * ((1 - κ) ^ 2 * Real.sin_sq_add_cos_sq ω)
  calc ((2 * (1 + κ) * Real.cos ω / repairedNu κ ω c) ^ 2 +
        (2 * (1 - κ) * Real.sin ω / repairedNu κ ω c) ^ 2 +
        (2 * (1 + κ - c ^ 2 * ω ^ 2) / repairedNu κ ω c) ^ 2) / 2
      = (((2 * (1 + κ) * Real.cos ω) ^ 2 + (2 * (1 - κ) * Real.sin ω) ^ 2 +
          (2 * (1 + κ - c ^ 2 * ω ^ 2)) ^ 2) / 2) / repairedNu κ ω c ^ 2 := by ring
    _ = 1 := by rw [hnum, div_self (pow_ne_zero 2 hNu.ne')]

/-- Unit `L²` norm of the repaired eigenfunction `ν₂^c` whenever `repairedNu κ ω c > 0`. -/
theorem repairedNu2_norm_sq {κ ω c : ℝ} (hNu : 0 < repairedNu κ ω c) :
    ‖repairedNu2 0 κ ω c‖ ^ 2 = 1 := by
  rw [repairedNu2, norm_sq_eigenVec2_zero,
    show ((2 * (1 - κ) * Real.sin ω / repairedNu κ ω c) ^ 2 +
      (2 * (1 + κ) * Real.cos ω / repairedNu κ ω c) ^ 2 +
      (2 * (1 + κ - c ^ 2 * ω ^ 2) / repairedNu κ ω c) ^ 2) / 2 =
      ((2 * (1 + κ) * Real.cos ω / repairedNu κ ω c) ^ 2 +
      (2 * (1 - κ) * Real.sin ω / repairedNu κ ω c) ^ 2 +
      (2 * (1 + κ - c ^ 2 * ω ^ 2) / repairedNu κ ω c) ^ 2) / 2 by ring,
    ← norm_sq_eigenVec1_zero]
  exact repairedNu1_norm_sq hNu

/-- `L²` orthogonality of `eigenVec1` and `eigenVec2` for any normalization constant `Nu`. -/
theorem eigenVec_ortho (κ ω c Nu : ℝ) :
    inner ℝ (eigenVec1 0 κ ω c Nu) (eigenVec2 0 κ ω c Nu) = 0 := by
  rw [eigenVec1, eigenVec2, WithLp.prod_inner_apply]
  simp only [inner_sub_left, inner_add_right, CircleRealSobolev.inner_cosMode_sinMode,
    CircleRealSobolev.inner_cosMode_cosMode (s := 0) one_ne_zero,
    CircleRealSobolev.inner_sinMode_sinMode (s := 0) one_ne_zero]
  rw [show inner ℝ (CircleRealSobolev.sinMode (s := 0) 1 (2 * (1 - κ) * Real.sin ω / Nu))
      (CircleRealSobolev.cosMode (s := 0) 1 (2 * (1 - κ) * Real.sin ω / Nu)) = 0 by
    rw [real_inner_comm]; exact CircleRealSobolev.inner_cosMode_sinMode _ _ _ _]
  simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul]; ring

theorem repairedNu_ortho (κ ω c : ℝ) :
    inner ℝ (repairedNu1 0 κ ω c) (repairedNu2 0 κ ω c) = 0 :=
  eigenVec_ortho κ ω c (repairedNu κ ω c)

/-- Differentiation relations `∂_x ν₁^c = -ν₂^c` and `∂_x ν₂^c = ν₁^c` in `CircleRealSobolev`. -/
theorem derivative_eigenVec1 {s t : ℝ} (hst : s + 1 ≤ t) (κ ω c Nu : ℝ) :
    WithLp.toLp 2 (CircleRealSobolev.derivative hst (WithLp.ofLp (eigenVec1 t κ ω c Nu)).1,
      CircleRealSobolev.derivative hst (WithLp.ofLp (eigenVec1 t κ ω c Nu)).2) =
      -eigenVec2 s κ ω c Nu := by
  rw [eigenVec1, eigenVec2, withLp_prod_eq_iff]; constructor
  · refine CircleRealSobolev.ext_coeff fun n ↦ ?_
    simp [map_sub, CircleRealSobolev.derivative_cosMode, CircleRealSobolev.derivative_sinMode]; ring
  · refine CircleRealSobolev.ext_coeff fun n ↦ ?_; simp [CircleRealSobolev.derivative_cosMode]

theorem derivative_eigenVec2 {s t : ℝ} (hst : s + 1 ≤ t) (κ ω c Nu : ℝ) :
    WithLp.toLp 2 (CircleRealSobolev.derivative hst (WithLp.ofLp (eigenVec2 t κ ω c Nu)).1,
      CircleRealSobolev.derivative hst (WithLp.ofLp (eigenVec2 t κ ω c Nu)).2) =
      eigenVec1 s κ ω c Nu := by
  rw [eigenVec1, eigenVec2, withLp_prod_eq_iff]; constructor
  · refine CircleRealSobolev.ext_coeff fun n ↦ ?_
    simp [map_add, CircleRealSobolev.derivative_cosMode, CircleRealSobolev.derivative_sinMode]; ring
  · refine CircleRealSobolev.ext_coeff fun n ↦ ?_; simp [CircleRealSobolev.derivative_sinMode]

/-! ### Mass-dimer symmetry parity and signed transversality -/

/-- Genuine smooth polynomial spring potential `V(r) = r^2 / 2 + r^3 / 3` satisfying
`V ∈ C^∞(ℝ, ℝ)`, `V'(0) = 0`, and `V''(0) = 1`. -/
noncomputable def dimerSpringPotential (r : ℝ) : ℝ := r ^ 2 / 2 + r ^ 3 / 3

theorem dimerSpringPotential_def (r : ℝ) : dimerSpringPotential r = r ^ 2 / 2 + r ^ 3 / 3 := rfl

theorem contDiff_dimerSpringPotential : ContDiff ℝ (⊤ : ℕ∞) dimerSpringPotential := by
  unfold dimerSpringPotential; fun_prop

theorem hasDerivAt_dimerSpringPotential (r : ℝ) :
    HasDerivAt dimerSpringPotential (r + r ^ 2) r := by
  unfold dimerSpringPotential
  exact (((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)).add
    (((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by ring))

theorem deriv_dimerSpringPotential (r : ℝ) : deriv dimerSpringPotential r = r + r ^ 2 :=
  (hasDerivAt_dimerSpringPotential r).deriv

theorem deriv_dimerSpringPotential_zero : deriv dimerSpringPotential 0 = 0 := by
  rw [deriv_dimerSpringPotential]; norm_num

theorem deriv_deriv_dimerSpringPotential_zero : deriv (deriv dimerSpringPotential) 0 = 1 := by
  rw [show deriv dimerSpringPotential = fun x : ℝ ↦ x + x ^ 2 from
    funext deriv_dimerSpringPotential]
  have hd : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 + 2 * (0 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_pow 2 0)).congr_deriv (by simp)
  simp [hd.deriv]

theorem h02_le : (0 : ℝ) ≤ 2 := by norm_num
theorem h01_le : (0 : ℝ) + 1 ≤ 1 := by norm_num
theorem h12_le : (1 : ℝ) + 1 ≤ 2 := by norm_num
theorem hs2_gt : (1 / 2 : ℝ) < 2 := by norm_num

/-- Second derivative operator `H^2 →L[ℝ] H^0`. -/
noncomputable def deriv2CLM : CircleRealSobolev 2 →L[ℝ] CircleRealSobolev 0 :=
  (CircleRealSobolev.derivative h01_le).comp (CircleRealSobolev.derivative h12_le)

@[simp]
theorem deriv2CLM_apply (u : CircleRealSobolev 2) : deriv2CLM u =
    CircleRealSobolev.derivative h01_le (CircleRealSobolev.derivative h12_le u) := rfl

/-- Continuous linear embedding of `H⁰ × H⁰` into `WithLp 2 (H⁰ × H⁰)`. -/
noncomputable def h0ToLp :
    CircleRealSobolev 0 × CircleRealSobolev 0 →L[ℝ]
      WithLp 2 (CircleRealSobolev 0 × CircleRealSobolev 0) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap

/-- Continuous linear first-coordinate projection from `WithLp 2 (H² × H²)` to `H²`. -/
noncomputable def h2Fst :
    WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2) →L[ℝ] CircleRealSobolev 2 :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

/-- Continuous linear second-coordinate projection from `WithLp 2 (H² × H²)` to `H²`. -/
noncomputable def h2Snd :
    WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2) →L[ℝ] CircleRealSobolev 2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

@[simp]
theorem h0ToLp_apply (p : CircleRealSobolev 0 × CircleRealSobolev 0) :
    h0ToLp p = WithLp.toLp 2 p := rfl

@[simp]
theorem h2Fst_apply (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) :
    h2Fst φ = (WithLp.ofLp φ).1 := rfl

@[simp]
theorem h2Snd_apply (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) :
    h2Snd φ = (WithLp.ofLp φ).2 := rfl

/-- Genuine kinetic + potential energy functional `G_c = c^2 T + P` on `H^2 × H^2` for a dimer
FPUT lattice with potentials `V₁, V₂`, mass `m`, and wave speed `c`. -/
noncomputable def dimerEnergy (V₁ V₂ : ℝ → ℝ) (m c : ℝ)
    (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) (ω : ℝ) : ℝ :=
  let φ₁ := (WithLp.ofLp φ).1; let φ₂ := (WithLp.ofLp φ).2
  c ^ 2 * (ω ^ 2 / 2 * (inner ℝ (deriv2CLM φ₁) (CircleRealSobolev.inclusion h02_le φ₁) +
     m * inner ℝ (deriv2CLM φ₂) (CircleRealSobolev.inclusion h02_le φ₂))) +
    (inner ℝ (CircleRealSobolev.inclusion h02_le
        (CircleRealSobolev.nemytskii hs2_gt V₁ (CircleRealSobolev.shift ω φ₂ - φ₁)))
      (CircleRealSobolev.constMode 1) +
     inner ℝ (CircleRealSobolev.inclusion h02_le
        (CircleRealSobolev.nemytskii hs2_gt V₂ (φ₁ - CircleRealSobolev.shift (-ω) φ₂)))
      (CircleRealSobolev.constMode 1))

/-- Genuine nonlinear FPUT traveling-wave operator `Φ_c : (H^2 × H^2) × ℝ → H^0 × H^0`. -/
noncomputable def dimerPhi (V₁ V₂ : ℝ → ℝ) (m c : ℝ)
    (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) (ω : ℝ) :
    WithLp 2 (CircleRealSobolev 0 × CircleRealSobolev 0) :=
  let φ₁ := (WithLp.ofLp φ).1; let φ₂ := (WithLp.ofLp φ).2
  WithLp.toLp 2
    ((c ^ 2 * ω ^ 2) • deriv2CLM φ₁ + CircleRealSobolev.inclusion h02_le
       (CircleRealSobolev.nemytskii hs2_gt (deriv V₂) (φ₁ - CircleRealSobolev.shift (-ω) φ₂)) -
       CircleRealSobolev.inclusion h02_le (CircleRealSobolev.nemytskii hs2_gt (deriv V₁)
         (CircleRealSobolev.shift ω φ₂ - φ₁)),
     (m * c ^ 2 * ω ^ 2) • deriv2CLM φ₂ + CircleRealSobolev.inclusion h02_le
       (CircleRealSobolev.nemytskii hs2_gt (deriv V₁) (φ₂ - CircleRealSobolev.shift (-ω) φ₁)) -
       CircleRealSobolev.inclusion h02_le (CircleRealSobolev.nemytskii hs2_gt (deriv V₂)
         (CircleRealSobolev.shift ω φ₁ - φ₂)))

/-- Linearization `L_c[ω] : H^2 × H^2 →L[ℝ] H^0 × H^0` of `dimerPhi` at `φ = 0` when
`V₁''(0) = κ₁`, `V₂''(0) = κ₂`. -/
noncomputable def dimerLin (κ₁ κ₂ m c ω : ℝ) :
    WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2) →L[ℝ]
      WithLp 2 (CircleRealSobolev 0 × CircleRealSobolev 0) :=
  let comp1 := (c ^ 2 * ω ^ 2) • (deriv2CLM.comp h2Fst) +
    (κ₁ + κ₂) • ((CircleRealSobolev.inclusion h02_le).comp h2Fst) -
    κ₁ • ((CircleRealSobolev.shiftInclusionCLM h02_le ω).comp h2Snd) -
    κ₂ • ((CircleRealSobolev.shiftInclusionCLM h02_le (-ω)).comp h2Snd)
  let comp2 := (m * c ^ 2 * ω ^ 2) • (deriv2CLM.comp h2Snd) +
    (κ₁ + κ₂) • ((CircleRealSobolev.inclusion h02_le).comp h2Snd) -
    κ₂ • ((CircleRealSobolev.shiftInclusionCLM h02_le ω).comp h2Fst) -
    κ₁ • ((CircleRealSobolev.shiftInclusionCLM h02_le (-ω)).comp h2Fst)
  h0ToLp.comp (comp1.prod comp2)

/-- Frequency derivative `L_c'[ω] = D_{φω} Φ_c(0, ω) : H^2 × H^2 →L[ℝ] H^0 × H^0`. -/
noncomputable def dimerLinDeriv (κ₁ κ₂ m c ω : ℝ) :
    WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2) →L[ℝ]
      WithLp 2 (CircleRealSobolev 0 × CircleRealSobolev 0) :=
  let h12' : (0 : ℝ) + 1 ≤ 2 := by norm_num
  let comp1 := (2 * c ^ 2 * ω) • (deriv2CLM.comp h2Fst) -
    κ₁ • ((CircleRealSobolev.shiftDerivCLM h12' ω).comp h2Snd) +
    κ₂ • ((CircleRealSobolev.shiftDerivCLM h12' (-ω)).comp h2Snd)
  let comp2 := (2 * m * c ^ 2 * ω) • (deriv2CLM.comp h2Snd) -
    κ₂ • ((CircleRealSobolev.shiftDerivCLM h12' ω).comp h2Fst) +
    κ₁ • ((CircleRealSobolev.shiftDerivCLM h12' (-ω)).comp h2Fst)
  h0ToLp.comp (comp1.prod comp2)

theorem dimerLin_apply (κ₁ κ₂ m c ω : ℝ)
    (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) :
    dimerLin κ₁ κ₂ m c ω φ = WithLp.toLp 2
      ((c ^ 2 * ω ^ 2) • deriv2CLM (WithLp.ofLp φ).1 +
         (κ₁ + κ₂) • CircleRealSobolev.inclusion h02_le (WithLp.ofLp φ).1 -
         κ₁ • CircleRealSobolev.shiftInclusionCLM h02_le ω (WithLp.ofLp φ).2 -
         κ₂ • CircleRealSobolev.shiftInclusionCLM h02_le (-ω) (WithLp.ofLp φ).2,
       (m * c ^ 2 * ω ^ 2) • deriv2CLM (WithLp.ofLp φ).2 +
         (κ₁ + κ₂) • CircleRealSobolev.inclusion h02_le (WithLp.ofLp φ).2 -
         κ₂ • CircleRealSobolev.shiftInclusionCLM h02_le ω (WithLp.ofLp φ).1 -
         κ₁ • CircleRealSobolev.shiftInclusionCLM h02_le (-ω) (WithLp.ofLp φ).1) := rfl

theorem dimerLinDeriv_apply (κ₁ κ₂ m c ω : ℝ)
    (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) :
    dimerLinDeriv κ₁ κ₂ m c ω φ = WithLp.toLp 2
      ((2 * c ^ 2 * ω) • deriv2CLM (WithLp.ofLp φ).1 -
         κ₁ • CircleRealSobolev.shiftDerivCLM (by norm_num) ω (WithLp.ofLp φ).2 +
         κ₂ • CircleRealSobolev.shiftDerivCLM (by norm_num) (-ω) (WithLp.ofLp φ).2,
       (2 * m * c ^ 2 * ω) • deriv2CLM (WithLp.ofLp φ).2 -
         κ₂ • CircleRealSobolev.shiftDerivCLM (by norm_num) ω (WithLp.ofLp φ).1 +
         κ₁ • CircleRealSobolev.shiftDerivCLM (by norm_num) (-ω) (WithLp.ofLp φ).1) := rfl

private theorem mul_constMode_left {s : ℝ} (hs : 1 / 2 < s) (a : ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev.mul hs (CircleRealSobolev.constMode a) u = a • u := by
  conv_lhs => rw [← mul_one a, CircleRealSobolev.constMode_smul]
  rw [map_smul, smul_apply, CircleRealSobolev.one_mul hs u]

private theorem hasFDerivAt_nemytskii_deriv_zero {V : ℝ → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    HasFDerivAt (CircleRealSobolev.nemytskii hs2_gt (deriv V))
      (deriv (deriv V) 0 • ContinuousLinearMap.id ℝ (CircleRealSobolev 2)) 0 := by
  have hd := CircleRealSobolev.hasFDerivAt_nemytskii_of_contDiff_top (s := 2) le_rfl
    (contDiff_infty_iff_deriv.mp hV).2 0
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [CircleRealSobolev.nemytskiiFDeriv_apply, CircleRealSobolev.nemytskii_zero,
    mul_constMode_left hs2_gt, smul_apply, ContinuousLinearMap.id_apply]

/-- `dimerLin` is the exact Fréchet derivative `D_φ Φ_c(0, ω)` of `dimerPhi`. -/
theorem hasFDerivAt_dimerPhi_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m c ω : ℝ) :
    HasFDerivAt (fun φ ↦ dimerPhi V₁ V₂ m c φ ω)
      (dimerLin (deriv (deriv V₁) 0) (deriv (deriv V₂) 0) m c ω) 0 := by
  let incL := CircleRealSobolev.inclusion h02_le
  let shω := (CircleRealSobolev.shift (s := 2) ω).toLinearIsometry.toContinuousLinearMap
  let shNegω := (CircleRealSobolev.shift (s := 2) (-ω)).toLinearIsometry.toContinuousLinearMap
  let l12 := h2Fst - shNegω.comp h2Snd; let l21 := shω.comp h2Snd - h2Fst
  let m12 := h2Snd - shNegω.comp h2Fst; let m21 := shω.comp h2Fst - h2Snd
  have hc12 := incL.hasFDerivAt.comp 0
    ((by simpa using hasFDerivAt_nemytskii_deriv_zero hV₂ : HasFDerivAt _ _ (l12 0)).comp 0
      l12.hasFDerivAt)
  have hc21 := incL.hasFDerivAt.comp 0
    ((by simpa using hasFDerivAt_nemytskii_deriv_zero hV₁ : HasFDerivAt _ _ (l21 0)).comp 0
      l21.hasFDerivAt)
  have hm12 := incL.hasFDerivAt.comp 0
    ((by simpa using hasFDerivAt_nemytskii_deriv_zero hV₁ : HasFDerivAt _ _ (m12 0)).comp 0
      m12.hasFDerivAt)
  have hm21 := incL.hasFDerivAt.comp 0
    ((by simpa using hasFDerivAt_nemytskii_deriv_zero hV₂ : HasFDerivAt _ _ (m21 0)).comp 0
      m21.hasFDerivAt)
  have hd1 := (((c ^ 2 * ω ^ 2) • (deriv2CLM.comp h2Fst)).hasFDerivAt.add hc12).sub hc21
  have hd2 := (((m * c ^ 2 * ω ^ 2) • (deriv2CLM.comp h2Snd)).hasFDerivAt.add hm12).sub hm21
  refine (h0ToLp.hasFDerivAt.comp 0 (hd1.prodMk hd2)).congr_fderiv
    (ContinuousLinearMap.ext fun φ ↦ ?_)
  rw [withLp_prod_eq_iff]
  constructor <;> {
    refine CircleRealSobolev.ext_coeff fun k ↦ ?_
    dsimp only [incL, shω, shNegω, l12, l21, m12, m21]
    simp only [dimerLin_apply, h0ToLp_apply, h2Fst_apply, h2Snd_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_toLp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      CircleRealSobolev.shiftInclusionCLM_apply, map_sub, map_smul, Complex.ofReal_add,
      CircleRealSobolev.inclusion_shift, CircleRealSobolev.coeff_add,
      CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_smul, Complex.real_smul]; ring }

/-- `dimerLinDeriv` is the exact `ω`-derivative `D_{φω} Φ_c(0, ω)` of `dimerLin`. -/
theorem hasDerivAt_dimerLin (κ₁ κ₂ m c ω : ℝ) :
    HasDerivAt (dimerLin κ₁ κ₂ m c) (dimerLinDeriv κ₁ κ₂ m c ω) ω := by
  have hsh := CircleRealSobolev.hasDerivAt_shiftInclusionCLM (r := 0) (s := 2) (by norm_num) ω
  have hshNeg : HasDerivAt (fun θ ↦ CircleRealSobolev.shiftInclusionCLM h02_le (-θ))
      (-CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω)) ω :=
    ((CircleRealSobolev.hasDerivAt_shiftInclusionCLM (r := 0) (s := 2)
      (by norm_num) (-ω)).scomp ω (hasDerivAt_neg ω)).congr_deriv (by simp)
  have hsq : HasDerivAt (fun θ : ℝ ↦ c ^ 2 * θ ^ 2) (2 * c ^ 2 * ω) ω :=
    ((hasDerivAt_pow 2 ω).const_mul (c ^ 2)).congr_deriv (by ring)
  have hmsq : HasDerivAt (fun θ : ℝ ↦ m * c ^ 2 * θ ^ 2) (2 * m * c ^ 2 * ω) ω :=
    ((hasDerivAt_pow 2 ω).const_mul (m * c ^ 2)).congr_deriv (by ring)
  let H0 := CircleRealSobolev 0
  let H2Pair := WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)
  let postSnd := (ContinuousLinearMap.compL ℝ H2Pair _ H0).flip h2Snd
  let postFst := (ContinuousLinearMap.compL ℝ H2Pair _ H0).flip h2Fst
  have hc1 := hasDerivAt_const ω ((κ₁ + κ₂) • ((CircleRealSobolev.inclusion h02_le).comp h2Fst))
  have hc2 := hasDerivAt_const ω ((κ₁ + κ₂) • ((CircleRealSobolev.inclusion h02_le).comp h2Snd))
  have hd1 := ((hsq.smul_const (deriv2CLM.comp h2Fst)).add hc1).sub
      ((postSnd.hasFDerivAt.comp_hasDerivAt ω hsh).const_smul κ₁) |>.sub
      ((postSnd.hasFDerivAt.comp_hasDerivAt ω hshNeg).const_smul κ₂)
  have hd2 := ((hmsq.smul_const (deriv2CLM.comp h2Snd)).add hc2).sub
      ((postFst.hasFDerivAt.comp_hasDerivAt ω hsh).const_smul κ₂) |>.sub
      ((postFst.hasFDerivAt.comp_hasDerivAt ω hshNeg).const_smul κ₁)
  let L1 := ContinuousLinearMap.compL ℝ H2Pair H0 _ (h0ToLp.comp (ContinuousLinearMap.inl ℝ H0 H0))
  let L2 := ContinuousLinearMap.compL ℝ H2Pair H0 _ (h0ToLp.comp (ContinuousLinearMap.inr ℝ H0 H0))
  have htot := (L1.hasFDerivAt.comp_hasDerivAt ω hd1).add (L2.hasFDerivAt.comp_hasDerivAt ω hd2)
  have heq : dimerLin κ₁ κ₂ m c = fun θ ↦ L1 (
      (c ^ 2 * θ ^ 2) • (deriv2CLM.comp h2Fst) + (κ₁ + κ₂) •
        ((CircleRealSobolev.inclusion h02_le).comp h2Fst) -
      κ₁ • ((CircleRealSobolev.shiftInclusionCLM h02_le θ).comp h2Snd) -
      κ₂ • ((CircleRealSobolev.shiftInclusionCLM h02_le (-θ)).comp h2Snd)) + L2 (
      (m * c ^ 2 * θ ^ 2) • (deriv2CLM.comp h2Snd) + (κ₁ + κ₂) •
        ((CircleRealSobolev.inclusion h02_le).comp h2Snd) -
      κ₂ • ((CircleRealSobolev.shiftInclusionCLM h02_le θ).comp h2Fst) -
      κ₁ • ((CircleRealSobolev.shiftInclusionCLM h02_le (-θ)).comp h2Fst)) := by
    funext θ; ext φ; rw [withLp_prod_eq_iff]; simp [L1, L2, dimerLin]
  rw [heq]; refine htot.congr_deriv (ContinuousLinearMap.ext fun φ ↦ ?_)
  rw [dimerLinDeriv_apply, withLp_prod_eq_iff]; constructor <;> {
    refine CircleRealSobolev.ext_coeff fun k ↦ ?_
    dsimp only [H0, H2Pair, L1, L2, postSnd, postFst, deriv2CLM]
    simp [CircleRealSobolev.coeff_add, CircleRealSobolev.coeff_sub,
      CircleRealSobolev.coeff_smul, Complex.real_smul] }

/-- Mass-dimer reflection symmetry `S_M φ := -R φ` on `WithLp 2 (H^s × H^s)`. -/
noncomputable def massDimerSymmetry (s : ℝ) :
    WithLp 2 (CircleRealSobolev s × CircleRealSobolev s) →L[ℝ]
      WithLp 2 (CircleRealSobolev s × CircleRealSobolev s) :=
  let toL := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (CircleRealSobolev s) (CircleRealSobolev s)).symm.toContinuousLinearMap
  let ofL := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (CircleRealSobolev s) (CircleRealSobolev s)).toContinuousLinearMap
  let refL := -CircleRealSobolev.reflect.toLinearIsometry.toContinuousLinearMap
  toL.comp ((refL.prodMap refL).comp ofL)

@[simp]
theorem massDimerSymmetry_apply (s : ℝ)
    (φ : WithLp 2 (CircleRealSobolev s × CircleRealSobolev s)) :
    massDimerSymmetry s φ = WithLp.toLp 2 (-CircleRealSobolev.reflect (WithLp.ofLp φ).1,
      -CircleRealSobolev.reflect (WithLp.ofLp φ).2) := rfl

/-- Verification of all four dimer-symmetry axioms (`defn: S`) for `S_M = -R` on the genuine
mass-dimer energy `dimerEnergy V V m c`. -/
theorem massDimerSymmetry_isDimerSymmetry (V : ℝ → ℝ) (m c : ℝ) :
    (∀ (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)) (ω : ℝ),
        dimerEnergy V V m c (massDimerSymmetry 2 φ) ω = dimerEnergy V V m c φ ω) ∧
      (∀ (φ : WithLp 2 (CircleRealSobolev 0 × CircleRealSobolev 0)),
        massDimerSymmetry 0 (massDimerSymmetry 0 φ) = φ) ∧
      (∀ (φ η : WithLp 2 (CircleRealSobolev 0 × CircleRealSobolev 0)),
        inner ℝ (massDimerSymmetry 0 φ) η = inner ℝ φ (massDimerSymmetry 0 η)) ∧
      (∀ (φ : WithLp 2 (CircleRealSobolev 2 × CircleRealSobolev 2)),
        WithLp.toLp 2 (CircleRealSobolev.derivative (show (0 : ℝ) + 1 ≤ 2 by norm_num)
              (WithLp.ofLp (massDimerSymmetry 2 φ)).1,
            CircleRealSobolev.derivative (show (0 : ℝ) + 1 ≤ 2 by norm_num)
              (WithLp.ofLp (massDimerSymmetry 2 φ)).2) =
          -massDimerSymmetry 0 (WithLp.toLp 2
            (CircleRealSobolev.derivative (show (0 : ℝ) + 1 ≤ 2 by norm_num) (WithLp.ofLp φ).1,
             CircleRealSobolev.derivative (show (0 : ℝ) + 1 ≤ 2 by norm_num)
              (WithLp.ofLp φ).2))) := by
  refine ⟨fun φ ω ↦ ?_, fun φ ↦ ?_, fun φ η ↦ ?_, fun φ ↦ ?_⟩
  · dsimp only [dimerEnergy, massDimerSymmetry_apply]
    simp only [map_neg, deriv2CLM_apply, CircleRealSobolev.derivative_reflect,
      CircleRealSobolev.inclusion_reflect, inner_neg_left, inner_neg_right, neg_neg,
      CircleRealSobolev.inner_reflect]
    have hshift1 : -(CircleRealSobolev.shift ω (CircleRealSobolev.reflect (WithLp.ofLp φ).2)) -
        -(CircleRealSobolev.reflect (WithLp.ofLp φ).1) = CircleRealSobolev.reflect
          ((WithLp.ofLp φ).1 - CircleRealSobolev.shift (-ω) (WithLp.ofLp φ).2) := by
      rw [CircleRealSobolev.shift_reflect, map_sub]; abel
    have hshift2 : -(CircleRealSobolev.reflect (WithLp.ofLp φ).1) -
        -(CircleRealSobolev.shift (-ω) (CircleRealSobolev.reflect (WithLp.ofLp φ).2)) =
        CircleRealSobolev.reflect
          (CircleRealSobolev.shift ω (WithLp.ofLp φ).2 - (WithLp.ofLp φ).1) := by
      rw [CircleRealSobolev.shift_reflect, map_sub]; abel
    rw [hshift1, hshift2, ← CircleRealSobolev.reflect_nemytskii,
      ← CircleRealSobolev.reflect_nemytskii, CircleRealSobolev.inclusion_reflect,
      CircleRealSobolev.inclusion_reflect, CircleRealSobolev.inner_reflect_left,
      CircleRealSobolev.inner_reflect_left, CircleRealSobolev.reflect_constMode,
      add_comm (inner ℝ (CircleRealSobolev.inclusion h02_le _) _)]
  · rw [withLp_prod_eq_iff]; constructor <;> simp
  · simp only [massDimerSymmetry_apply, WithLp.prod_inner_apply, inner_neg_left, inner_neg_right,
      CircleRealSobolev.inner_reflect_left]
  · rw [withLp_prod_eq_iff]; constructor <;> simp

/-- Existence of a critical frequency `ω_c ∈ (0, π / 2)` for the concrete mass dimer `κ = 1`,
`w = 2`, `c = 2 > c_⋆`. -/
theorem exists_massDimer_criticalFreq :
    (2 : ℝ) > 1 ∧ |(-2 : ℝ)| > dimerCStar 1 2 ∧
      ∃ ω_c, 0 < ω_c ∧ ω_c < Real.pi / 2 ∧
        (2 : ℝ) ^ 2 * ω_c ^ 2 = dimerLambdaPlus 1 2 ω_c := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [dimerCStar, abs_neg, abs_of_pos two_pos, gt_iff_lt, Real.sqrt_lt' (by norm_num)]; norm_num
  · let f : ℝ → ℝ := fun K ↦ (2 : ℝ) ^ 2 * K ^ 2 - dimerLambdaPlus 1 2 K
    have hf_lo : f (√3 / 2) ≤ 0 := by
      have h1 : (2 : ℝ) ≤ dimerRho 1 2 (√3 / 2) := by
        rw [dimerRho]
        exact Real.le_sqrt_of_sq_le (by have := sq_nonneg (Real.cos (√3 / 2)); linarith)
      have hlam : dimerLambdaPlus 1 2 (√3 / 2) = 3 + dimerRho 1 2 (√3 / 2) / 2 := by
        rw [dimerLambdaPlus]; ring
      have hsq : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      dsimp only [f]; rw [hlam, hsq]; linarith
    have hf_hi : 0 ≤ f (√(3 / 2)) := by
      have hle := dimerLambdaPlus_le_mul (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
        (√(3 / 2))
      dsimp only [f]; rw [Real.sq_sqrt (by norm_num)]; linarith
    have h_le : √3 / 2 ≤ √(3 / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √3 / 2)]
      exact Real.sqrt_le_sqrt (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    obtain ⟨ω_c, hω_mem, hω_root⟩ := intermediate_value_Icc h_le
      (by dsimp only [f, dimerLambdaPlus, dimerRho]; fun_prop : Continuous f).continuousOn
      ⟨hf_lo, hf_hi⟩
    have hs_lt : √(3 / 2 : ℝ) < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact ⟨ω_c, lt_of_lt_of_le (by positivity) hω_mem.1,
      by linarith [hω_mem.2, Real.pi_gt_three], by dsimp only [f] at hω_root; linarith⟩

/-- Disproof of the mass-dimer parity claim and signed transversality: for the genuine smooth
mass dimer (`V₁ = V₂ = dimerSpringPotential`, `κ = 1`, `w = 2`, `m = 1 / 2`, `c = 2 > c_⋆`),
any critical frequency `ω_c > 0` satisfies `ω_c < π / 2`, and the true unit eigenvectors satisfy
`S_M ν₁^c = -ν₁^c ≠ ν₁^c`, `S_M ν₂^c = ν₂^c`, so `ν_+^c = ν₂^c`, `ν_-^c = ν₁^c`, giving
`S_M ν_-^c = -ν_-^c ≠ ν_-^c` and `⟪L_c'[ω_c] ν_+^c, ν_+^c⟫ < 0`. -/
theorem massDimer_errata_counterexample {ω_c : ℝ} (hω : 0 < ω_c)
    (hdisp : (2 : ℝ) ^ 2 * ω_c ^ 2 = dimerLambdaPlus 1 2 ω_c) :
    let ν₁ := repairedNu1 0 1 ω_c 2; let ν₂ := repairedNu2 0 1 ω_c 2
    let ν₂_H2 := repairedNu2 2 1 ω_c 2
    massDimerSymmetry 0 ν₁ = -ν₁ ∧ massDimerSymmetry 0 ν₁ ≠ ν₁ ∧
      massDimerSymmetry 0 ν₂ = ν₂ ∧
      inner ℝ (dimerLinDeriv 1 1 (1 / 2) 2 ω_c ν₂_H2) ν₂ < 0 := by
  have hω_lt : ω_c < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have h1 : 9 < (2 : ℝ) ^ 2 * ω_c ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith [dimerLambdaPlus_le_mul (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) ω_c]
  have hNu_pos := repairedNu_pos (by norm_num) (by norm_num) (Or.inr (by norm_num)) hdisp
  have hν₁_ne : repairedNu1 0 1 ω_c 2 ≠ 0 := fun h0 ↦ by
    have hn := repairedNu1_norm_sq hNu_pos; rw [h0, norm_zero, zero_pow two_ne_zero] at hn
    norm_num at hn
  have hsym1 : massDimerSymmetry 0 (repairedNu1 0 1 ω_c 2) = -(repairedNu1 0 1 ω_c 2) := by
    rw [repairedNu1, eigenVec1, massDimerSymmetry_apply, withLp_prod_eq_iff]; constructor <;> simp
  have hsym_ne : massDimerSymmetry 0 (repairedNu1 0 1 ω_c 2) ≠ repairedNu1 0 1 ω_c 2 := by
    rw [hsym1]; intro h; apply hν₁_ne
    have h2 : (2 : ℝ) • repairedNu1 0 1 ω_c 2 = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h.symm
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hsym2 : massDimerSymmetry 0 (repairedNu2 0 1 ω_c 2) = repairedNu2 0 1 ω_c 2 := by
    rw [repairedNu2, eigenVec2, massDimerSymmetry_apply, withLp_prod_eq_iff]; constructor <;> simp
  have htransv : inner ℝ (dimerLinDeriv 1 1 (1 / 2) 2 ω_c (repairedNu2 2 1 ω_c 2))
      (repairedNu2 0 1 ω_c 2) < 0 := by
    let Nu := repairedNu 1 ω_c 2; let α := 2 * (1 + 1) * Real.cos ω_c / Nu
    let β := 2 * (1 + 1 - 2 ^ 2 * ω_c ^ 2) / Nu
    have hν₂_H2 : repairedNu2 2 1 ω_c 2 = WithLp.toLp 2
        (CircleRealSobolev.sinMode 1 α, CircleRealSobolev.sinMode 1 β) := by
      rw [repairedNu2, eigenVec2]; simp [α, β, Nu]
    have hν₂_H0 : repairedNu2 0 1 ω_c 2 = WithLp.toLp 2
        (CircleRealSobolev.sinMode 1 α, CircleRealSobolev.sinMode 1 β) := by
      rw [repairedNu2, eigenVec2]; simp [α, β, Nu]
    have hshift_diff (γ : ℝ) : CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2)
        (-ω_c) (CircleRealSobolev.sinMode (s := 2) 1 γ) -
          CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω_c
            (CircleRealSobolev.sinMode (s := 2) 1 γ) =
          (2 * Real.sin ω_c) • CircleRealSobolev.sinMode (s := 0) 1 γ := by
      simp only [CircleRealSobolev.shiftDerivCLM_apply, CircleRealSobolev.derivative_sinMode,
        one_smul, CircleRealSobolev.shift_cosMode, Int.cast_one, one_mul, mul_neg,
        Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add]
      rw [two_mul (Real.sin ω_c)]; module
    have hderiv2_sin (γ : ℝ) : deriv2CLM (CircleRealSobolev.sinMode (s := 2) 1 γ) =
        -CircleRealSobolev.sinMode (s := 0) 1 γ := by
      simp [CircleRealSobolev.derivative_sinMode, CircleRealSobolev.derivative_cosMode]
    have hL'_eq : dimerLinDeriv 1 1 (1 / 2) 2 ω_c (repairedNu2 2 1 ω_c 2) = WithLp.toLp 2
        (-(2 * 2 ^ 2 * ω_c) • CircleRealSobolev.sinMode (s := 0) 1 α +
           (2 * Real.sin ω_c) • CircleRealSobolev.sinMode (s := 0) 1 β,
         -(2 * (1 / 2) * 2 ^ 2 * ω_c) • CircleRealSobolev.sinMode (s := 0) 1 β +
           (2 * Real.sin ω_c) • CircleRealSobolev.sinMode (s := 0) 1 α) := by
      rw [hν₂_H2, dimerLinDeriv_apply, withLp_prod_eq_iff]
      simp only [one_smul, hderiv2_sin, smul_neg]
      exact ⟨by rw [← hshift_diff β]; module, by rw [← hshift_diff α]; module⟩
    have h_inner_eq : inner ℝ (dimerLinDeriv 1 1 (1 / 2) 2 ω_c (repairedNu2 2 1 ω_c 2))
        (repairedNu2 0 1 ω_c 2) = -(2 ^ 2 * ω_c) * α ^ 2 + 2 * Real.sin ω_c * α * β -
        (1 / 2) * 2 ^ 2 * ω_c * β ^ 2 := by
      rw [hL'_eq, hν₂_H0, WithLp.prod_inner_apply]
      simp only [inner_add_left, real_inner_smul_left,
        CircleRealSobolev.inner_sinMode_sinMode (s := 0) one_ne_zero,
        mul_zero, CircleSobolev.weight_zero_left, one_mul]; ring
    have hcos_pos : 0 < Real.cos ω_c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hω_lt⟩
    have hsin_pos : 0 < Real.sin ω_c := Real.sin_pos_of_pos_of_lt_pi hω (by linarith [Real.pi_pos])
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hβ_neg : β < 0 := div_neg_of_neg_of_pos (by
      linarith [hdisp ▸ one_add_sub_dimerLambdaPlus_lt_zero one_pos (by norm_num)
        (Or.inr (by norm_num))]) hNu_pos
    rw [h_inner_eq]
    have ht1 : 0 < (2 : ℝ) ^ 2 * ω_c * α ^ 2 := by positivity
    have ht2 : 2 * Real.sin ω_c * α * β < 0 := mul_neg_of_pos_of_neg (by positivity) hβ_neg
    have ht3 : 0 < (1 / 2 : ℝ) * 2 ^ 2 * ω_c * β ^ 2 :=
      by have := sq_pos_of_neg hβ_neg; positivity
    linarith
  exact ⟨hsym1, hsym_ne, hsym2, htransv⟩

/-- Antisymmetric unit-candidate combination `ν_-` built from `(ν₁, ν₂)` and an involution `S`. -/
noncomputable def repairedNubMinus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E) (ν₁ ν₂ : E) : E := by
  classical
  exact if S ν₁ = ν₁ then ν₂ else if S ν₁ = -ν₁ then ν₁ else (‖ν₂ - S ν₂‖)⁻¹ • (ν₂ - S ν₂)

theorem repairedNubMinus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E) (ν₁ ν₂ : E) :
    repairedNubMinus S ν₁ ν₂ =
      @ite E (S ν₁ = ν₁) (Classical.propDecidable _) ν₂
        (@ite E (S ν₁ = -ν₁) (Classical.propDecidable _) ν₁
          ((‖ν₂ - S ν₂‖)⁻¹ • (ν₂ - S ν₂))) := by
  classical
  unfold repairedNubMinus
  rfl

/-- Repaired parity for `ν_-`: in any involution `S` satisfying `S ν₁ = ν₁ → S ν₂ = -ν₂`,
the antisymmetric eigenfunction `ν_-` in all three cases satisfies `S ν_- = -ν_-`. -/
theorem repaired_nub_minus_parity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E →L[ℝ] E) (hS2 : ∀ u, S (S u) = u) (ν₁ ν₂ : E)
    (hScal3_pos : S ν₁ = ν₁ → S ν₂ = -ν₂) :
    S (repairedNubMinus S ν₁ ν₂) = -repairedNubMinus S ν₁ ν₂ := by
  classical
  dsimp only [repairedNubMinus]
  split_ifs with h1 h2
  · exact hScal3_pos h1
  · exact h2
  · rw [map_smul, map_sub, hS2, ← neg_sub ν₂ (S ν₂), smul_neg]

/-! ### Mutual inconsistency of abstract quantitative symmetry hypothesis `(viii)` -/

/-- General impossibility theorem for the printed quantitative symmetry hypothesis:
if `Φ : Xρ → ℝ → X0` vanishes at `φ = 0` for all `ω`, is Fréchet differentiable at `φ = 0` with
`ω`-derivative `L'` at `ω₀`, and admits a linear map `T : Xρ →ₗ[ℝ] X0` satisfying
`⟪Φ φ ω, T φ⟫ = 0` for all `φ, ω` and `T ν = μ₁`, then `⟪L' ν, μ₁⟫ = 0`, contradicting uniform
transversality whenever `μ₂ ≠ 0`. -/
theorem thmQuant_hyp_viii_inconsistent {Xρ X0 : Type*}
    [NormedAddCommGroup Xρ] [NormedSpace ℝ Xρ] [NormedAddCommGroup X0] [InnerProductSpace ℝ X0]
    (Φ : Xρ → ℝ → X0) (L' : Xρ →L[ℝ] X0) (T : Xρ →ₗ[ℝ] X0) (ν : Xρ) (μ₁ : X0) (ω₀ : ℝ)
    (h_triv : ∀ ω : ℝ, Φ 0 ω = 0) (h_diff_φ : ∀ ω : ℝ, DifferentiableAt ℝ (fun φ ↦ Φ φ ω) 0)
    (h_diff_ω : HasDerivAt (fun ω : ℝ ↦ fderiv ℝ (fun φ ↦ Φ φ ω) 0) L' ω₀)
    (h_transv : inner ℝ (L' ν) μ₁ ≠ 0)
    (h_ortho : ∀ (φ : Xρ) (ω : ℝ), inner ℝ (Φ φ ω) (T φ) = 0) (h_Tν : T ν = μ₁) : False := by
  have h_lin_zero (ω : ℝ) : inner ℝ (fderiv ℝ (fun φ ↦ Φ φ ω) 0 ν) μ₁ = 0 := by
    let g : ℝ → ℝ := fun t ↦ inner ℝ (Φ (t • ν) ω) μ₁
    have hg_zero : ∀ t : ℝ, g t = 0 := fun t ↦ by
      by_cases ht : t = 0
      · subst ht; simp [g, h_triv ω]
      · have h0 := h_ortho (t • ν) ω; rw [map_smul, h_Tν, inner_smul_right] at h0
        exact (mul_eq_zero.1 h0).resolve_left ht
    have hline : HasDerivAt (fun t : ℝ ↦ t • ν) ν 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ν
    have hd_Φ : HasDerivAt (fun t : ℝ ↦ Φ (t • ν) ω) (fderiv ℝ (fun φ ↦ Φ φ ω) 0 ν) 0 := by
      have hf0 : HasFDerivAt (fun φ ↦ Φ φ ω) (fderiv ℝ (fun φ ↦ Φ φ ω) 0) ((0 : ℝ) • ν) := by
        simpa using (h_diff_φ ω).hasFDerivAt
      simpa [Function.comp_def] using hf0.comp_hasDerivAt 0 hline
    have hd_g : HasDerivAt g (inner ℝ (fderiv ℝ (fun φ ↦ Φ φ ω) 0 ν) μ₁) 0 := by
      simpa [g, Function.comp_def, real_inner_comm] using
        (InnerProductSpace.toDualMap ℝ X0 μ₁).hasFDerivAt.comp_hasDerivAt 0 hd_Φ
    exact hd_g.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hg_zero))
  let h : ℝ → ℝ := fun ω ↦ inner ℝ (fderiv ℝ (fun φ ↦ Φ φ ω) 0 ν) μ₁
  have hh_deriv : HasDerivAt h (inner ℝ (L' ν) μ₁) ω₀ := by
    simpa [h, Function.comp_def, real_inner_comm] using
      ((InnerProductSpace.toDualMap ℝ X0 μ₁).comp
        (ContinuousLinearMap.apply ℝ X0 ν)).hasFDerivAt.comp_hasDerivAt ω₀ h_diff_ω
  exact h_transv (hh_deriv.unique ((hasDerivAt_const ω₀ (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall h_lin_zero)))

/-- Concrete failure of the printed symmetry condition in the FPUT dimer setting:
`∂_x ν₁^c = -ν₂^c ≠ ν₁^c` (since `ν₁^c` and `ν₂^c` are orthonormal). -/
theorem dimerFPUT_violates_printed_hyp_viii {κ ω c : ℝ} (hNu : 0 < repairedNu κ ω c) :
    let ν₁_H2 := repairedNu1 2 κ ω c; let ν₁ := repairedNu1 0 κ ω c
    let ν₂ := repairedNu2 0 κ ω c
    let dν₁ := WithLp.toLp 2 (CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 ≤ 2)
      (WithLp.ofLp ν₁_H2).1, CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 ≤ 2)
      (WithLp.ofLp ν₁_H2).2)
    ‖ν₁‖ = 1 ∧ ‖ν₂‖ = 1 ∧ inner ℝ ν₁ ν₂ = 0 ∧ dν₁ = -ν₂ ∧ dν₁ ≠ ν₁ := by
  have h1 : ‖repairedNu1 0 κ ω c‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one
    two_ne_zero).1 (by simpa using repairedNu1_norm_sq hNu)
  have h2 : ‖repairedNu2 0 κ ω c‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one
    two_ne_zero).1 (by simpa using repairedNu2_norm_sq hNu)
  have hort := repairedNu_ortho κ ω c
  have hd : WithLp.toLp 2 (CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 ≤ 2)
      (WithLp.ofLp (repairedNu1 2 κ ω c)).1, CircleRealSobolev.derivative
      (by norm_num : (0 : ℝ) + 1 ≤ 2) (WithLp.ofLp (repairedNu1 2 κ ω c)).2) =
      -(repairedNu2 0 κ ω c) := derivative_eigenVec1 (by norm_num) κ ω c (repairedNu κ ω c)
  refine ⟨h1, h2, hort, hd, fun heq ↦ ?_⟩
  have hsq : inner ℝ (repairedNu1 0 κ ω c) (repairedNu1 0 κ ω c) = 0 := by
    calc inner ℝ (repairedNu1 0 κ ω c) (repairedNu1 0 κ ω c)
        = inner ℝ (repairedNu1 0 κ ω c) (-(repairedNu2 0 κ ω c)) := by rw [← hd, heq]
      _ = -inner ℝ (repairedNu1 0 κ ω c) (repairedNu2 0 κ ω c) := inner_neg_right _ _
      _ = 0 := by rw [hort, neg_zero]
  rw [real_inner_self_eq_norm_sq, h1] at hsq; norm_num at hsq

end Papers.arxiv_2412_17733
