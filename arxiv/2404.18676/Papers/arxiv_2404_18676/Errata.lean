module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP
public import PaperLib.NumericalAnalysis.SummationByParts.TensorSAT
public import Papers.arxiv_2404_18676.SchwingerKeldyshIBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Statement Discrepancies and Constant-Integrand Equivalence

Formalized counterexamples and repairs for nine compiled-source discrepancies in Rothkopf,
Horowitz, and Nordström (`arXiv:2404.18676`, `main.tex`, strictly
before `\end{document}` at line 1303). Every counterexample is stated on genuine canonical
carriers satisfying all standing assumptions of the paper:

1. **Geodesic potential coefficient (`eq:geodesicincl`, line 375)**: comparing the printed
   coefficient `V / (2 * m * c ^ 2)` against `2 * V / m` in `geodesicPointLagrangian`.
2. **Scalar wave boundary variation (`eq:stdWPaction` IBP, line 399)**: comparing the printed
   spatial boundary sign and omitted `c` prefactor against `hasDerivAt_stdWaveAction`.
3. **Potential sign flip (`eq:stdFTaction`, line 388 vs `eq:stdFTactionpconst`, line 411)**:
   comparing `-V(φ)` against `+V(φ)` on a constant scalar field.
4. **Monotonic integrand transformation (lines 492 and 499)**: proving critical-point equivalence
   under constant-integrand gauge (`critical_point_equiv_of_const_integrand`) alongside both a
   1D counterexample (`not_critical_point_equiv_nonconst_integrand`) and a direct `(1+1)`D
   counterexample comparing `novelSqrtBVPAction` and `novelSquaredBVPAction`
   (`novelSqrtBVPAction_not_equiv_novelSquaredBVPAction_witness`).
5. **Lagrange-multiplier connecting term and spatial labels (`eq:novelactionEIVPl1`, lines 587
   and 592–595)**: proving degeneracy of the printed `∂₀ X₂ - ∂₀ X₂` constraint and the swapped
   `sBCL`/`sBCR` field labels.
6. **Appendix A temporal boundary variation (`eq:tauBCEvarphiIVP`, line 1208)**: proving that the
   duplicated `φ₊` term misses the `φ₋` boundary flux when `∂₀ φ₁ = ∂₀ φ₂`.
7. **Fourth-order `SBP242` entry `(3, 2)` (`eq:SBP242`, line 674)**: proving that `-59 / 86`
   violates constant annihilation and the SBP identity `Q + Qᵀ = E_8`, unlike `-59 / 98`.
8. **Multidimensional SAT penalty (`eq:regSBP`, line 685 vs line 689)**: proving on a `2 × 2`
   `SBP121` grid (`Δ_τ = 1`, `Δ_σ = 1 / 2`, `σ₀ = 1`) that `H⁻¹ E₀⁰ ≠ S₀` (`8 ≠ 2` at `(0, 0)`)
   and that only `S₀` preserves SAT boundary cancellation.
9. **Missing `1 / T` factor in `(1+1)`D boundary variations (lines 826–827 and `eq:bndcnd1p1`,
   line 847)**: proving the temporal `δt` (`3 / 2 ≠ 2`) and spatial `δφ` (`1 / 2 ≠ 1`) boundary
   mismatches at `T = 2`.

## Main declarations

- **Discrepancy 1**: `printedGeodesicIntegrand`, `printedGeodesicIntegrand_def`,
  `printedGeodesicIntegrand_apply`, `hasDerivAt_printedGeodesicIntegrand_potential`,
  `hasDerivAt_geodesicPointLagrangian_potential`, `printedGeodesicIntegrand_discrepancy_witness`.
- **Discrepancy 2**: `printedStdWaveBoundaryTerm`, `printedStdWaveBoundaryTerm_def`,
  `printedStdWaveBoundaryTerm_discrepancy_witness`.
- **Discrepancy 3**: `printedStdFieldPlusConstLagrangian`,
  `printedStdFieldPlusConstLagrangian_def`, `printedStdFieldPlusConstAction`,
  `printedStdFieldPlusConstAction_def`, `printedStdFieldPlusConst_discrepancy_witness`.
- **Discrepancy 4**: `critical_point_equiv_of_const_integrand`,
  `not_critical_point_equiv_nonconst_integrand`,
  `novelSqrtBVPAction_not_equiv_novelSquaredBVPAction_witness`.
- **Discrepancy 5**: `printedNovelIBVPLagrangeAction`,
  `printedNovelIBVPLagrangeAction_gamTildeX_independent`,
  `printedNovelIBVPLagrangeAction_connecting_discrepancy_witness`,
  `printedNovelIBVPLagrangeAction_swapped_bc_discrepancy_witness`.
- **Discrepancy 6**: `actualKeldyshTemporalPhiBoundary`, `printedKeldyshTemporalPhiBoundary`,
  `printedKeldyshTemporalPhiBoundary_discrepancy_witness`.
- **Discrepancy 7**: `printedSbp242Diff8`, `printedSbp242Diff8_def`, `printedSbp242Diff8_apply`,
  `printedSbp242Diff8_discrepancy_witness`.
- **Discrepancy 8**: `printedRegSBP_discrepancy_witness`.
- **Discrepancy 9**: `printed1p1TemporalBndT`, `printed1p1SpatialBndPhi`,
  `printed1p1Boundary_discrepancy_witness`.

## Source correspondence

- `main.tex` (compiled body strictly before `\end{document}` at
  line 1303): `\label{eq:geodesicincl}` (line 375), `\label{eq:stdWPaction}` IBP (line 399),
  `\label{eq:stdFTaction}` vs `\label{eq:stdFTactionpconst}` (lines 388, 411), lines 492 and 499,
  `\label{eq:novelactionEIVPl1}` (lines 587, 592–595), `\label{eq:SBP242}` (line 674),
  `\label{eq:regSBP}` (lines 685, 689), lines 826–827 and `\label{eq:bndcnd1p1}` (line 847), and
  Appendix A `\label{eq:tauBCEvarphiIVP}` (line 1208).

## Formalization Notes

This module formalizes the compiled-source discrepancies documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix MeasureTheory Set Filter Topology NumericalAnalysis.SummationByParts
open scoped Matrix.Norms.Operator

/-! ### 0. Shared Unit-Cube Integration and Derivative Helpers -/

section Helpers

private lemma box01_eq_const_zero : (![0, 0] : Fin 2 → ℝ) = fun _ ↦ 0 := by
  ext i; fin_cases i <;> rfl

private lemma box01_eq_const_one : (![1, 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by
  ext i; fin_cases i <;> rfl

private lemma box01_succAbove_zero (n : Fin 2) :
    ((![0, 0] : Fin 2 → ℝ) ∘ n.succAbove) = fun _ : Fin 1 ↦ 0 := by
  ext i; fin_cases n <;> fin_cases i <;> rfl

private lemma box01_succAbove_one (n : Fin 2) :
    ((![1, 1] : Fin 2 → ℝ) ∘ n.succAbove) = fun _ : Fin 1 ↦ 1 := by
  ext i; fin_cases n <;> fin_cases i <;> rfl

private lemma volume_real_Icc_unit {n : ℕ} :
    (volume : Measure (Fin n → ℝ)).real (Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))) = 1 := by
  rw [Measure.real_def, ← Set.pi_univ_Icc, MeasureTheory.volume_pi_pi]; simp [Real.volume_Icc]

private lemma setIntegral_Icc_unit_const {n : ℕ} (c : ℝ) :
    ∫ _ in Icc (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)), c = c := by
  rw [MeasureTheory.setIntegral_const, volume_real_Icc_unit, one_smul]

private lemma setIntegral_Icc_box01_const (c : ℝ) :
    ∫ _ in Icc (![0, 0] : Fin 2 → ℝ) ![1, 1], c = c := by
  rw [box01_eq_const_zero, box01_eq_const_one]; exact setIntegral_Icc_unit_const c

private lemma setIntegral_Icc_fin1_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)), f (x 0) =
      ∫ t in (0 : ℝ)..1, f t := by
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc (0 : ℝ) 1 =
      Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_Icc]
    exact ⟨fun h ↦ ⟨fun i ↦ by fin_cases i; exact h.1, fun i ↦ by fin_cases i; exact h.2⟩,
      fun h ↦ ⟨h.1 0, h.2 0⟩⟩
  have hcomp := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f (Icc (0 : ℝ) 1)
  rw [hpre] at hcomp
  calc ∫ x in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)), f (x 0)
      = ∫ x in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)),
          f (MeasurableEquiv.funUnique (Fin 1) ℝ x) := rfl
    _ = ∫ y in Icc (0 : ℝ) 1, f y := hcomp
    _ = ∫ t in (0 : ℝ)..1, f t := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le zero_le_one]

private lemma setIntegral_Icc_box01_sep (f g : ℝ → ℝ) :
    ∫ ξ in Icc (![0, 0] : Fin 2 → ℝ) ![1, 1], f (ξ 0) * g (ξ 1) =
      (∫ t in (0 : ℝ)..1, f t) * (∫ s in (0 : ℝ)..1, g s) := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  have he_apply : ∀ ξ : Fin 2 → ℝ, e ξ = (ξ 0, fun _ : Fin 1 ↦ ξ 1) := fun ξ ↦ by
    apply Prod.ext; · rfl
    · ext i; fin_cases i; rfl
  have hpre : e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))) =
      Icc (![0, 0] : Fin 2 → ℝ) ![1, 1] := by
    ext ξ; simp only [mem_preimage, he_apply, mem_prod, mem_Icc]
    exact ⟨fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ ↦ ⟨fun i ↦ by fin_cases i; exacts [h0l, h1l 0],
      fun i ↦ by fin_cases i; exacts [h0u, h1u 0]⟩,
      fun ⟨hl, hu⟩ ↦ ⟨⟨hl 0, hu 0⟩, ⟨fun _ ↦ hl 1, fun _ ↦ hu 1⟩⟩⟩
  have hcomp := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × (Fin 1 → ℝ) ↦ f p.1 * g (p.2 0))
    (Icc (0 : ℝ) 1 ×ˢ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
  rw [hpre] at hcomp
  have hprod := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin 1 → ℝ))) f (fun y : Fin 1 → ℝ ↦ g (y 0))
    (Icc (0 : ℝ) 1) (Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)))
  calc ∫ ξ in Icc (![0, 0] : Fin 2 → ℝ) ![1, 1], f (ξ 0) * g (ξ 1)
      = ∫ ξ in Icc (![0, 0] : Fin 2 → ℝ) ![1, 1], f (e ξ).1 * g ((e ξ).2 0) :=
          setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ by rw [he_apply]
    _ = ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)),
          f p.1 * g (p.2 0) := hcomp
    _ = (∫ x in Icc (0 : ℝ) 1, f x) *
          (∫ y in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)), g (y 0)) := by
          rw [Measure.volume_eq_prod]; exact hprod
    _ = (∫ t in (0 : ℝ)..1, f t) * (∫ s in (0 : ℝ)..1, g s) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le zero_le_one,
            setIntegral_Icc_fin1_eq_intervalIntegral]

private lemma partialVec_coord {d : ℕ} (k : Fin (d + 1)) (X : Fin (d + 1) → ℝ) :
    partialVec (fun Y : Fin (d + 1) → ℝ ↦ Y k) X = Pi.single k 1 := by
  ext a
  have hf : HasFDerivAt (fun Y : Fin (d + 1) → ℝ ↦ Y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) k) X :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) k).hasFDerivAt
  rw [partialVec_apply, hf.fderiv]; simp [Pi.single_apply, eq_comm]

private lemma partialVec_const {d : ℕ} (c : ℝ) (X : Fin (d + 1) → ℝ) :
    partialVec (fun _ : Fin (d + 1) → ℝ ↦ c) X = 0 := by
  ext a; simp [partialVec_apply]

private lemma jacobianMatrix_id {d : ℕ} (ξ : Fin (d + 1) → ℝ) :
    jacobianMatrix (fun ζ : Fin (d + 1) → ℝ ↦ ζ) ξ = 1 := by
  ext μ a; simp [jacobianMatrix_apply, Matrix.one_apply, Pi.single_apply]

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma hasDerivAt_one_add_sq : HasDerivAt (fun ε : ℝ ↦ (1 + ε) ^ 2) 2 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  exact (hlin.pow 2).congr_deriv (by ring)

end Helpers

/-! ### 1. Discrepancy 1 (`eq:geodesicincl`, line 375): Geodesic Potential Factor -/

section Discrepancy1

/-- Literal printed geodesic integrand from `eq:geodesicincl` (line 375) in flat spacetime
`G = diag(c^2, -1, ..., -1)`, carrying `c ^ 2 + V / (2 * m * c ^ 2)` rather than the
dimensionally and expansion-consistent `c ^ 2 * (1 + 2 * V / (m * c ^ 2))`. -/
noncomputable def printedGeodesicIntegrand {d : ℕ} (m c V td : ℝ) (xd : Fin d → ℝ) : ℝ :=
  (-m * c) * Real.sqrt ((c ^ 2 + V / (2 * m * c ^ 2)) * td ^ 2 - xd ⬝ᵥ xd)

/-- Definitional unfolding lemma for `printedGeodesicIntegrand`. -/
lemma printedGeodesicIntegrand_def {d : ℕ} (m c V td : ℝ) (xd : Fin d → ℝ) :
    printedGeodesicIntegrand m c V td xd =
      (-m * c) * Real.sqrt ((c ^ 2 + V / (2 * m * c ^ 2)) * td ^ 2 - xd ⬝ᵥ xd) := rfl

/-- Evaluation lemma for `printedGeodesicIntegrand`. -/
@[simp, grind =]
lemma printedGeodesicIntegrand_apply {d : ℕ} (m c V td : ℝ) (xd : Fin d → ℝ) :
    printedGeodesicIntegrand m c V td xd =
      (-m * c) * Real.sqrt ((c ^ 2 + V / (2 * m * c ^ 2)) * td ^ 2 - xd ⬝ᵥ xd) := rfl

/-- First derivative of the literal printed `eq:geodesicincl` integrand with respect to the
potential `V` at `V = 0`, `td = 1`, `xd = 0`: it evaluates to `-1 / (4 * c ^ 2)` instead of
`-1`. -/
theorem hasDerivAt_printedGeodesicIntegrand_potential {d : ℕ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) :
    HasDerivAt (fun V : ℝ ↦ printedGeodesicIntegrand m c V 1 (0 : Fin d → ℝ))
      (-(1 / (4 * c ^ 2))) 0 := by
  have hfun : (fun V : ℝ ↦ printedGeodesicIntegrand m c V 1 (0 : Fin d → ℝ)) =
      fun V : ℝ ↦ (-m * c) * Real.sqrt (c ^ 2 + V / (2 * m * c ^ 2)) := by
    ext V; simp [printedGeodesicIntegrand_apply]
  rw [hfun]
  have hinner : HasDerivAt (fun V : ℝ ↦ c ^ 2 + V / (2 * m * c ^ 2)) (1 / (2 * m * c ^ 2)) 0 :=
    ((hasDerivAt_const (0 : ℝ) (c ^ 2)).fun_add
      ((hasDerivAt_id (0 : ℝ)).div_const (2 * m * c ^ 2))).congr_deriv (by ring)
  have hne : c ^ 2 + (0 : ℝ) / (2 * m * c ^ 2) ≠ 0 := by simp [pow_ne_zero 2 hc.ne']
  refine ((hinner.sqrt hne).const_mul (-m * c)).congr_deriv ?_
  simp only [zero_div, add_zero, Real.sqrt_sq hc.le]
  have hmne : m ≠ 0 := hm.ne'
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hmne, hcne]; ring

/-- First derivative of the repaired `geodesicPointLagrangian` with respect to the potential `V`
at `V = 0`, `td = 1`, `xd = 0` matches `-1`, agreeing with `-m c² + L_nr`. -/
theorem hasDerivAt_geodesicPointLagrangian_potential {d : ℕ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (x : Fin d → ℝ) :
    HasDerivAt (fun V : ℝ ↦ geodesicPointLagrangian m c (fun _ ↦ V) x 1 0) (-1) 0 := by
  have hfun : (fun V : ℝ ↦ geodesicPointLagrangian m c (fun _ ↦ V) x 1 0) =
      fun V : ℝ ↦ (-m * c) * Real.sqrt (c ^ 2 + (2 / m) * V) := by
    ext V; rw [geodesicPointLagrangian_apply]; congr 2
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    simp only [dotProduct_zero, sub_zero, one_pow, mul_one]; field_simp [hm.ne', hc2]
  rw [hfun]
  have hinner : HasDerivAt (fun V : ℝ ↦ c ^ 2 + (2 / m) * V) (2 / m) 0 :=
    ((hasDerivAt_const (0 : ℝ) (c ^ 2)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 / m))).congr_deriv (by ring)
  have hne : c ^ 2 + (2 / m) * (0 : ℝ) ≠ 0 := by simp [pow_ne_zero 2 hc.ne']
  refine ((hinner.sqrt hne).const_mul (-m * c)).congr_deriv ?_
  simp only [mul_zero, add_zero, Real.sqrt_sq hc.le]
  have hmne : m ≠ 0 := hm.ne'
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hmne, hcne]

/-- **Discrepancy 1 counterexample (`eq:geodesicincl`, line 375)**: in `(3+1)`D flat spacetime at
`m = 1`, `c = 2`, `td = 1`, `xd = 0`, the potential derivative at `V = 0` of the printed geodesic
integrand is `-1 / 16`, whereas both `-m c² + nonRelPointLagrangian` and the repaired
`geodesicPointLagrangian` have potential derivative `-1` (`-1 / 16 ≠ -1`). -/
theorem printedGeodesicIntegrand_discrepancy_witness :
    HasDerivAt (fun V : ℝ ↦ printedGeodesicIntegrand 1 2 V 1 (0 : Fin 3 → ℝ)) (-1 / 16) 0 ∧
      HasDerivAt (fun V : ℝ ↦ -(1 : ℝ) * 2 ^ 2 +
        nonRelPointLagrangian 1 (fun _ ↦ V) (0 : Fin 3 → ℝ) 0) (-1) 0 ∧
      HasDerivAt (fun V : ℝ ↦ geodesicPointLagrangian 1 2 (fun _ ↦ V) (0 : Fin 3 → ℝ) 1 0)
        (-1) 0 ∧
      (-1 / 16 : ℝ) ≠ -1 := by
  refine ⟨(hasDerivAt_printedGeodesicIntegrand_potential (d := 3) (m := 1) (c := 2)
    zero_lt_one (by norm_num)).congr_deriv (by norm_num), ?_,
    hasDerivAt_geodesicPointLagrangian_potential zero_lt_one (by norm_num) 0, by norm_num⟩
  have hnr : (fun V : ℝ ↦ -(1 : ℝ) * 2 ^ 2 +
      nonRelPointLagrangian 1 (fun _ ↦ V) (0 : Fin 3 → ℝ) 0) = fun V : ℝ ↦ -4 - V := by
    ext V; rw [nonRelPointLagrangian_apply]; simp; ring
  rw [hnr]
  exact ((hasDerivAt_const (0 : ℝ) (-4 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)

end Discrepancy1

/-! ### 2. Discrepancy 2 (`eq:stdWPaction` variation, line 399): Scalar Wave Boundary Terms -/

section Discrepancy2

/-- Literal printed boundary term from the IBP variation of `eq:stdWPaction` (line 399),
retaining the omitted `c` prefactor and the `+` spatial boundary sign while integrating over each
codimension-`1` face via `TauCeti.boxBoundarySum`. -/
noncomputable def printedStdWaveBoundaryTerm {d : ℕ} (c : ℝ) (a b : Fin (d + 1) → ℝ)
    (φ δφ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  TauCeti.boxBoundarySum a b
    (fun n X ↦ (if n = 0 then (c ^ 2)⁻¹ else 1) * partialVec φ X n * δφ X)

/-- Definitional unfolding lemma for `printedStdWaveBoundaryTerm`. -/
lemma printedStdWaveBoundaryTerm_def {d : ℕ} (c : ℝ) (a b : Fin (d + 1) → ℝ)
    (φ δφ : (Fin (d + 1) → ℝ) → ℝ) :
    printedStdWaveBoundaryTerm c a b φ δφ =
      TauCeti.boxBoundarySum a b
        (fun n X ↦ (if n = 0 then (c ^ 2)⁻¹ else 1) * partialVec φ X n * δφ X) := rfl

/-- **Discrepancy 2 counterexample (`eq:stdWPaction` variation, line 399)**: on `[0, 1] × [0, 1]`
with `d = 1`, `c = 2`, `φ(t, x) = x`, and `δφ(t, x) = x`, the bulk wave operator vanishes
identically, the exact first variation of `stdWaveAction` is `-2` (from `hasDerivAt_stdWaveAction`),
while the printed boundary expression evaluates to `+1` (`-2 ≠ 1`). -/
theorem printedStdWaveBoundaryTerm_discrepancy_witness :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let φ : (Fin 2 → ℝ) → ℝ := fun X ↦ X 1
    let δφ : (Fin 2 → ℝ) → ℝ := fun X ↦ X 1
    (∀ X : Fin 2 → ℝ, stdWaveOperator 2 φ X = 0) ∧
      HasDerivAt (fun ε : ℝ ↦ stdWaveAction 2 a b (fun X ↦ φ X + ε • δφ X)) (-2) 0 ∧
      printedStdWaveBoundaryTerm 2 a b φ δφ = 1 ∧
      (-2 : ℝ) ≠ 1 := by
  intro a b φ δφ
  have hpart : ∀ X : Fin 2 → ℝ, partialVec φ X = Pi.single 1 1 := partialVec_coord 1
  have hbulk : ∀ X : Fin 2 → ℝ, stdWaveOperator 2 φ X = 0 := fun X ↦ by
    rw [stdWaveOperator_def, Fin.sum_univ_one]
    have hp0 : (fun Y : Fin 2 → ℝ ↦ partialVec φ Y 0) = fun _ ↦ 0 :=
      funext fun Y ↦ by rw [hpart]; simp
    have hp1 : (fun Y : Fin 2 → ℝ ↦ partialVec φ Y (0 : Fin 1).succ) = fun _ ↦ 1 :=
      funext fun Y ↦ by rw [hpart]; simp
    rw [hp0, hp1]; simp
  have hle : a ≤ b := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hvar := hasDerivAt_stdWaveAction (d := 1) (c := 2) (a := a) (b := b)
    (by norm_num) (by norm_num) ⟨0, rfl⟩ hle isOpen_univ (subset_univ _)
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
  have hbulk_int : (∫ X in Icc a b, stdWaveOperator 2 φ X * δφ X) = 0 := by
    simp_rw [hbulk, zero_mul, integral_zero]
  have htrue_bnd : TauCeti.boxBoundarySum a b
      (fun n X ↦ 2 * ((if n = 0 then ((2 : ℝ) ^ 2)⁻¹ else -1) * partialVec φ X n) * δφ X) =
      -2 := by
    rw [TauCeti.boxBoundarySum_def, Fin.sum_univ_two]
    simp only [hpart, Pi.single_eq_same, Pi.single_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_zero, zero_mul, integral_zero, sub_zero, zero_add, δφ,
      Fin.insertNth_apply_same]
    have hb1 : b 1 = 1 := rfl; have ha1 : a 1 = 0 := rfl
    rw [hb1, ha1, show a ∘ Fin.succAbove 1 = fun _ : Fin 1 ↦ 0 from box01_succAbove_zero 1,
      show b ∘ Fin.succAbove 1 = fun _ : Fin 1 ↦ 1 from box01_succAbove_one 1]
    norm_num; exact volume_real_Icc_unit
  have hprinted : printedStdWaveBoundaryTerm 2 a b φ δφ = 1 := by
    rw [printedStdWaveBoundaryTerm_def, TauCeti.boxBoundarySum_def, Fin.sum_univ_two]
    simp only [hpart, Pi.single_eq_same, Pi.single_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_zero, zero_mul, integral_zero, sub_zero, zero_add, δφ,
      Fin.insertNth_apply_same]
    have hb1 : b 1 = 1 := rfl; have ha1 : a 1 = 0 := rfl
    rw [hb1, ha1, show a ∘ Fin.succAbove 1 = fun _ : Fin 1 ↦ 0 from box01_succAbove_zero 1,
      show b ∘ Fin.succAbove 1 = fun _ : Fin 1 ↦ 1 from box01_succAbove_one 1]
    norm_num; exact volume_real_Icc_unit
  refine ⟨hbulk, ?_, hprinted, by norm_num⟩
  rw [hbulk_int, htrue_bnd, zero_add] at hvar; exact hvar

end Discrepancy2

/-! ### 3. Discrepancy 3 (`eq:stdFTaction` vs `eq:stdFTactionpconst`): Potential Sign Flip -/

section Discrepancy3

/-- Literal printed Lagrangian density from `eq:stdFTactionpconst` (line 411), carrying `+ V φ`
in contrast to `- V φ` in `eq:stdFTaction` (`stdFieldLagrangian`, line 388). -/
noncomputable def printedStdFieldPlusConstLagrangian {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ) (φ : ℝ)
    (dφ : Fin (d + 1) → ℝ) : ℝ :=
  Real.sqrt (-G.det) * (-T + (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ))

/-- Definitional unfolding lemma for `printedStdFieldPlusConstLagrangian`. -/
lemma printedStdFieldPlusConstLagrangian_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ) (φ : ℝ)
    (dφ : Fin (d + 1) → ℝ) :
    printedStdFieldPlusConstLagrangian G T V φ dφ =
      Real.sqrt (-G.det) * (-T + (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)) := rfl

/-- Action functional associated with `printedStdFieldPlusConstLagrangian` over `[a, b]`. -/
noncomputable def printedStdFieldPlusConstAction {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ X in Icc a b, printedStdFieldPlusConstLagrangian G T V (φ X) (partialVec φ X)

/-- Definitional unfolding lemma for `printedStdFieldPlusConstAction`. -/
lemma printedStdFieldPlusConstAction_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ) :
    printedStdFieldPlusConstAction G T V a b φ =
      ∫ X in Icc a b, printedStdFieldPlusConstLagrangian G T V (φ X) (partialVec φ X) := rfl

/-- **Discrepancy 3 counterexample (`eq:stdFTaction` line 388 vs `eq:stdFTactionpconst` line 411)**:
on `[0, 1] × [0, 1]` with `G = minkowskiMetric 1 1`, `V(φ) = φ^2`, constant field `φ ≡ 1`, and
constant variation `δφ ≡ 1`, subtracting the constant offset `-T √(-det G)` from line 411 leaves a
Lagrangian difference of `+1 ≠ 0`, and the first variations have opposite signs (`-1` vs `+1`). -/
theorem printedStdFieldPlusConst_discrepancy_witness (T : ℝ) :
    let G := minkowskiMetric 1 1
    let V : ℝ → ℝ := fun y ↦ y ^ 2
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let φ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let δφ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    (printedStdFieldPlusConstLagrangian G T V 1 0 - (-T) * Real.sqrt (-G.det)) -
        stdFieldLagrangian G V 1 0 = 1 ∧
      HasDerivAt (fun ε : ℝ ↦ stdFieldAction G V a b (fun X ↦ φ X + ε • δφ X)) (-1) 0 ∧
      HasDerivAt (fun ε : ℝ ↦ printedStdFieldPlusConstAction G T V a b (fun X ↦ φ X + ε • δφ X))
        1 0 ∧
      (-1 : ℝ) ≠ 1 := by
  intro G V a b φ δφ
  have hsqrt : Real.sqrt (-G.det) = 1 := by rw [minkowskiMetric_det_one]; norm_num
  have hlag_diff : (printedStdFieldPlusConstLagrangian G T V 1 0 - (-T) * Real.sqrt (-G.det)) -
      stdFieldLagrangian G V 1 0 = 1 := by
    rw [printedStdFieldPlusConstLagrangian_def, stdFieldLagrangian_def, hsqrt]; simp [V]; ring
  have hstd_eq : (fun ε : ℝ ↦ stdFieldAction G V a b (fun X ↦ φ X + ε • δφ X)) =
      fun ε : ℝ ↦ -(1 / 2) * (1 + ε) ^ 2 := by
    ext ε; rw [stdFieldAction_def]
    have hpt : ∀ X : Fin 2 → ℝ,
        stdFieldLagrangian G V (φ X + ε • δφ X) (partialVec (fun Y ↦ φ Y + ε • δφ Y) X) =
          -(1 / 2) * (1 + ε) ^ 2 := fun X ↦ by
      have hp : partialVec (fun Y : Fin 2 → ℝ ↦ φ Y + ε • δφ Y) X = 0 := by
        simpa [φ, δφ] using partialVec_const (d := 1) (1 + ε) X
      rw [stdFieldLagrangian_def, hp, hsqrt]; simp [φ, δφ, V]
    simp_rw [hpt]; exact setIntegral_Icc_box01_const _
  have hplus_eq : (fun ε : ℝ ↦ printedStdFieldPlusConstAction G T V a b (fun X ↦ φ X + ε • δφ X)) =
      fun ε : ℝ ↦ -T + (1 / 2) * (1 + ε) ^ 2 := by
    ext ε; rw [printedStdFieldPlusConstAction_def]
    have hpt : ∀ X : Fin 2 → ℝ,
        printedStdFieldPlusConstLagrangian G T V (φ X + ε • δφ X)
            (partialVec (fun Y ↦ φ Y + ε • δφ Y) X) =
          -T + (1 / 2) * (1 + ε) ^ 2 := fun X ↦ by
      have hp : partialVec (fun Y : Fin 2 → ℝ ↦ φ Y + ε • δφ Y) X = 0 := by
        simpa [φ, δφ] using partialVec_const (d := 1) (1 + ε) X
      rw [printedStdFieldPlusConstLagrangian_def, hp, hsqrt]; simp [φ, δφ, V]
    simp_rw [hpt]; exact setIntegral_Icc_box01_const _
  refine ⟨hlag_diff, ?_, ?_, by norm_num⟩
  · rw [hstd_eq]; exact (hasDerivAt_one_add_sq.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  · rw [hplus_eq]
    exact ((hasDerivAt_const (0 : ℝ) (-T)).fun_add
      (hasDerivAt_one_add_sq.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)

end Discrepancy3

/-! ### 4. Discrepancy 4 (lines 492 & 499): Monotonic Integrand Transformation & Constant Gauge -/

section Discrepancy4

private lemma exists_ball_pos_of_const_on_Icc {n : ℕ} {a b : Fin n → ℝ} {u : Set ℝ}
    (hu : IsOpen u) (h0 : (0 : ℝ) ∈ u) {F : ℝ → (Fin n → ℝ) → ℝ}
    (hFc : ContinuousOn F.uncurry (u ×ˢ Icc a b)) {C : ℝ} (hC : 0 < C)
    (hconst : ∀ ξ ∈ Icc a b, F 0 ξ = C) :
    ∃ δ > 0, Metric.ball (0 : ℝ) δ ⊆ u ∧
      ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ ξ ∈ Icc a b, C / 2 < F s ξ := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hu 0 h0
  have hpt : ∀ ξ ∈ Icc a b, ∃ r > 0,
      ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ ζ ∈ Metric.ball ξ r ∩ Icc a b, C / 2 < F s ζ := by
    intro ξ hξ
    have hcont : ContinuousWithinAt F.uncurry (u ×ˢ Icc a b) (0, ξ) := hFc (0, ξ) ⟨h0, hξ⟩
    have hmem : Ioi (C / 2) ∈ 𝓝 (F.uncurry (0, ξ)) :=
      isOpen_Ioi.mem_nhds (by change C / 2 < F 0 ξ; rw [hconst ξ hξ]; linarith)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont hmem)
    refine ⟨min ρ r₀, lt_min hρ hr₀, fun s hs ζ ⟨hζb, hζI⟩ ↦ ?_⟩
    have hsρ : dist s 0 < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _)
    have hsr₀ : s ∈ u := hball₀ (Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _)))
    have hζρ : dist ζ ξ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hζb) (min_le_left _ _)
    have hmem_p : (s, ζ) ∈ Metric.ball ((0 : ℝ), ξ) ρ ∩ (u ×ˢ Icc a b) :=
      ⟨Metric.mem_ball.mpr (max_lt hsρ hζρ), hsr₀, hζI⟩
    exact hρ_sub hmem_p
  choose r hr_pos hr_prop using hpt
  by_cases hempty : (Icc a b).Nonempty
  · obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      (isCompact_Icc (a := a) (b := b)).elim_finite_subcover_image (b := Icc a b)
        (c := fun ξ : Fin n → ℝ ↦ if h : ξ ∈ Icc a b then Metric.ball ξ (r ξ h) else ∅)
        (fun ξ hξ ↦ by simp only [hξ, ↓reduceDIte]; exact Metric.isOpen_ball)
        (fun ξ hξ ↦ mem_biUnion hξ (by
          simp only [hξ, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos ξ hξ)))
    let tf : Finset (Fin n → ℝ) := ht_fin.toFinset
    have htf_sub : ∀ ζ ∈ tf, ζ ∈ Icc a b := fun ζ hζ ↦ ht_sub (ht_fin.mem_toFinset.mp hζ)
    have htf_ne : tf.Nonempty := by
      obtain ⟨ξ₀, hξ₀⟩ := hempty; obtain ⟨ζ, hζt, _⟩ := mem_iUnion₂.mp (ht_cov hξ₀)
      exact ⟨ζ, ht_fin.mem_toFinset.mpr hζt⟩
    let δ : ℝ := min r₀ (tf.inf' htf_ne fun ζ ↦ if h : ζ ∈ Icc a b then r ζ h else r₀)
    have hδ_pos : 0 < δ := lt_min hr₀ ((Finset.lt_inf'_iff htf_ne).mpr fun ζ hζ ↦ by
      simp only [htf_sub ζ hζ, ↓reduceDIte]; exact hr_pos ζ (htf_sub ζ hζ))
    refine ⟨δ, hδ_pos, (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀, fun s hs ξ hξ ↦ ?_⟩
    obtain ⟨ζ, hζt, hξ_ball⟩ := mem_iUnion₂.mp (ht_cov hξ)
    have hζI : ζ ∈ Icc a b := ht_sub hζt
    simp only [hζI, ↓reduceDIte] at hξ_ball
    have hδ_le : δ ≤ r ζ hζI := by
      have h1 : δ ≤ tf.inf' htf_ne (fun x ↦ if h : x ∈ Icc a b then r x h else r₀) :=
        min_le_right _ _
      have h2 := Finset.inf'_le (f := fun x ↦ if h : x ∈ Icc a b then r x h else r₀)
        (ht_fin.mem_toFinset.mpr hζt)
      simp only [hζI, ↓reduceDIte] at h2; exact h1.trans h2
    exact hr_prop ζ hζI s (Metric.ball_subset_ball hδ_le hs) ξ ⟨hξ_ball, hξ⟩
  · exact ⟨r₀, hr₀, hball₀, fun _ _ ξ hξ ↦ False.elim (hempty ⟨ξ, hξ⟩)⟩

/-- **Positive repair for Discrepancy 4 (lines 492 and 499 — constant-integrand equivalence)**:
along any `C^1` family `F s ξ` on `u ×ˢ Icc a b` whose base integrand is a positive constant
`F 0 ξ = C > 0` on `Icc a b`, the directional derivative of `∫ (-T) * √(F s ξ)` equals
`(-T / √C)` times the directional derivative of `∫ (1 / 2) * F s ξ`. Hence for `T ≠ 0` their
stationarity conditions coincide. -/
theorem critical_point_equiv_of_const_integrand {n : ℕ} {a b : Fin n → ℝ} {u : Set ℝ}
    (hu : IsOpen u) (h0 : (0 : ℝ) ∈ u) {F F' : ℝ → (Fin n → ℝ) → ℝ}
    (hFc : ContinuousOn F.uncurry (u ×ˢ Icc a b))
    (hF'c : ContinuousOn F'.uncurry (u ×ˢ Icc a b))
    (hderiv : ∀ s ∈ u, ∀ ξ ∈ Icc a b, HasDerivAt (F · ξ) (F' s ξ) s)
    {C : ℝ} (hC : 0 < C) (hconst : ∀ ξ ∈ Icc a b, F 0 ξ = C) (T : ℝ) :
    HasDerivAt (fun s ↦ ∫ ξ in Icc a b, (-T) * Real.sqrt (F s ξ))
        ((-T / Real.sqrt C) * (∫ ξ in Icc a b, (1 / 2) * F' 0 ξ)) 0 ∧
      HasDerivAt (fun s ↦ ∫ ξ in Icc a b, (1 / 2) * F s ξ)
        (∫ ξ in Icc a b, (1 / 2) * F' 0 ξ) 0 ∧
      (T ≠ 0 →
        (deriv (fun s ↦ ∫ ξ in Icc a b, (-T) * Real.sqrt (F s ξ)) 0 = 0 ↔
          deriv (fun s ↦ ∫ ξ in Icc a b, (1 / 2) * F s ξ) 0 = 0)) := by
  obtain ⟨δ, hδ_pos, hball_sub, hF_pos⟩ := exists_ball_pos_of_const_on_Icc hu h0 hFc hC hconst
  let v : Set ℝ := Metric.ball (0 : ℝ) δ
  have hsub_prod : v ×ˢ Icc a b ⊆ u ×ˢ Icc a b := prod_mono_left hball_sub
  let G : ℝ → (Fin n → ℝ) → ℝ := fun s ξ ↦ (-T) * Real.sqrt (F s ξ)
  let G' : ℝ → (Fin n → ℝ) → ℝ := fun s ξ ↦ (-T) * (F' s ξ / (2 * Real.sqrt (F s ξ)))
  have hGc : ContinuousOn G.uncurry (v ×ˢ Icc a b) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (hFc.mono hsub_prod))
  have hG'c : ContinuousOn G'.uncurry (v ×ˢ Icc a b) := by
    refine continuousOn_const.mul ((hF'c.mono hsub_prod).div
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (hFc.mono hsub_prod)))
      fun p hp ↦ ?_)
    have hpos : 0 < F p.1 p.2 := lt_trans (half_pos hC) (hF_pos p.1 hp.1 p.2 hp.2)
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hGderiv : ∀ s ∈ v, ∀ ξ ∈ Icc a b, HasDerivAt (G · ξ) (G' s ξ) s := fun s hs ξ hξ ↦ by
    have hpos : 0 < F s ξ := lt_trans (half_pos hC) (hF_pos s hs ξ hξ)
    exact ((hderiv s (hball_sub hs) ξ hξ).sqrt hpos.ne').const_mul (-T)
  have hsqrt_int := hasDerivAt_setIntegral_Icc_of_continuousOn Metric.isOpen_ball
    (Metric.mem_ball_self hδ_pos) hGc hG'c hGderiv
  have hG0_eq : (∫ ξ in Icc a b, G' 0 ξ) =
      (-T / Real.sqrt C) * (∫ ξ in Icc a b, (1 / 2) * F' 0 ξ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
    dsimp only [G']; rw [hconst ξ hξ]; ring
  rw [hG0_eq] at hsqrt_int
  let H : ℝ → (Fin n → ℝ) → ℝ := fun s ξ ↦ (1 / 2) * F s ξ
  let H' : ℝ → (Fin n → ℝ) → ℝ := fun s ξ ↦ (1 / 2) * F' s ξ
  have hsq_int := hasDerivAt_setIntegral_Icc_of_continuousOn hu h0
    (F := H) (F' := H') (continuousOn_const.mul hFc) (continuousOn_const.mul hF'c)
    (fun s hs ξ hξ ↦ (hderiv s hs ξ hξ).const_mul (1 / 2))
  refine ⟨hsqrt_int, hsq_int, fun hT ↦ ?_⟩
  rw [hsqrt_int.deriv, hsq_int.deriv]
  exact mul_eq_zero_iff_left (div_ne_zero (neg_ne_zero.mpr hT) (Real.sqrt_pos.mpr hC).ne')

/-- **Discrepancy 4 counterexample (lines 492 and 499 — 1D non-constant integrand)**: for the
smooth positive integrand `f(x) = (1 + x)^2` and smooth boundary-vanishing perturbation
`g(x) = x(1 - x)(2x - 1)` on `[0, 1]`, the first variation of `∫ (1/2) (f + s g)` vanishes at
`s = 0` whereas the first variation of `∫ √(f + s g)` is strictly negative (`≠ 0`), refuting
unconditional critical-point equivalence under a monotonic transformation of the integrand. -/
theorem not_critical_point_equiv_nonconst_integrand :
    let f : ℝ → ℝ := fun x ↦ (1 + x) ^ 2
    let g : ℝ → ℝ := fun x ↦ x * (1 - x) * (2 * x - 1)
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) ∧ g 0 = 0 ∧ g 1 = 0 ∧
      HasDerivAt (fun s : ℝ ↦ ∫ x in Icc (0 : ℝ) 1, (1 / 2) * (f x + s * g x)) 0 0 ∧
      deriv (fun s : ℝ ↦ ∫ x in Icc (0 : ℝ) 1, Real.sqrt (f x + s * g x)) 0 < 0 := by
  intro f g
  have hf_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x := fun x hx ↦ sq_pos_of_pos (by linarith [hx.1])
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_int_Icc : ∫ x in Icc (0 : ℝ) 1, g x = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsym := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsym
    have hodd : ∀ x : ℝ, g (1 - x) = -g x := fun x ↦ by dsimp only [g]; ring
    simp_rw [hodd, intervalIntegral.integral_neg] at hsym; linarith
  have hhalf_deriv :
      HasDerivAt (fun s : ℝ ↦ ∫ x in Icc (0 : ℝ) 1, (1 / 2) * (f x + s * g x)) 0 0 := by
    have hfun : (fun s : ℝ ↦ ∫ x in Icc (0 : ℝ) 1, (1 / 2) * (f x + s * g x)) =
        fun _ : ℝ ↦ (1 / 2) * ∫ x in Icc (0 : ℝ) 1, f x := by
      ext s
      have hf_i : IntegrableOn f (Icc (0 : ℝ) 1) :=
        ((continuous_const.add continuous_id).pow 2).continuousOn.integrableOn_Icc
      have hg_i : IntegrableOn g (Icc (0 : ℝ) 1) := hg_cont.continuousOn.integrableOn_Icc
      have hre : (fun x ↦ (1 / 2) * (f x + s * g x)) =
          fun x ↦ (1 / 2) * f x + (s / 2) * g x := funext fun x ↦ by ring
      rw [hre, MeasureTheory.integral_add (hf_i.const_mul _) (hg_i.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hg_int_Icc,
        mul_zero, add_zero]
    rw [hfun]; exact hasDerivAt_const 0 _
  have hsqrt_deriv :
      HasDerivAt (fun s : ℝ ↦ ∫ x in Icc (0 : ℝ) 1, Real.sqrt (f x + s * g x))
        (∫ x in Icc (0 : ℝ) 1, g x / (2 * (1 + x))) 0 := by
    let F : ℝ → (Fin 1 → ℝ) → ℝ := fun s ξ ↦ f (ξ 0) + s * g (ξ 0)
    let F' : ℝ → (Fin 1 → ℝ) → ℝ := fun _ ξ ↦ g (ξ 0)
    let v : Set ℝ := Metric.ball (0 : ℝ) 1
    have hF_pos : ∀ s ∈ v, ∀ ξ ∈ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1), 0 < F s ξ := by
      intro s hs ξ hξ
      have hx0 : 0 ≤ ξ 0 := hξ.1 0; have hx1 : ξ 0 ≤ 1 := hξ.2 0
      have hs1 : |s| < 1 := by simpa [v, Metric.mem_ball, Real.dist_eq] using hs
      have hgx : |g (ξ 0)| ≤ 1 / 4 := by
        have h1 : 0 ≤ ξ 0 * (1 - ξ 0) := mul_nonneg hx0 (by linarith)
        have h2 : ξ 0 * (1 - ξ 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ 0 - 1 / 2)]
        have h3 : |2 * ξ 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |g (ξ 0)| = (ξ 0 * (1 - ξ 0)) * |2 * ξ 0 - 1| := by
              rw [show g (ξ 0) = (ξ 0 * (1 - ξ 0)) * (2 * ξ 0 - 1) from rfl, abs_mul,
                abs_of_nonneg h1]
          _ ≤ (1 / 4) * 1 := mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
          _ = 1 / 4 := mul_one _
      have hsg : |s * g (ξ 0)| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |s| * |g (ξ 0)| ≤ 1 * (1 / 4) := mul_le_mul hs1.le hgx (abs_nonneg _) zero_le_one
          _ = 1 / 4 := one_mul _
      have hlo : -(1 / 4) ≤ s * g (ξ 0) := by linarith [(abs_le.mp hsg).1]
      dsimp only [F, f]; nlinarith
    have hFc : ContinuousOn F.uncurry (v ×ˢ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
      (show Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.2 0) + p.1 * g (p.2 0)) by
        dsimp only [f, g]; fun_prop).continuousOn
    have hF'c : ContinuousOn F'.uncurry (v ×ˢ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
      (show Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ g (p.2 0)) by
        dsimp only [g]; fun_prop).continuousOn
    have hG := hasDerivAt_setIntegral_Icc_of_continuousOn Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
      (F := fun s ξ ↦ Real.sqrt (F s ξ)) (F' := fun s ξ ↦ F' s ξ / (2 * Real.sqrt (F s ξ)))
      (Real.continuous_sqrt.comp_continuousOn hFc)
      (hF'c.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hFc))
        fun p hp ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hF_pos p.1 hp.1 p.2 hp.2)).ne')
      (fun s hs ξ hξ ↦ (((hasDerivAt_const s (f (ξ 0))).fun_add
        ((hasDerivAt_id s).mul_const (g (ξ 0)))).congr_deriv (by simp [F'])).sqrt
        (hF_pos s hs ξ hξ).ne')
    have hrew1 : (fun s : ℝ ↦ ∫ ξ in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1),
        Real.sqrt (F s ξ)) = fun s : ℝ ↦ ∫ x in Icc (0 : ℝ) 1, Real.sqrt (f x + s * g x) := by
      ext s
      rw [setIntegral_Icc_fin1_eq_intervalIntegral (fun x ↦ Real.sqrt (f x + s * g x)),
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hrew2 : (∫ ξ in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1),
        F' 0 ξ / (2 * Real.sqrt (F 0 ξ))) = ∫ x in Icc (0 : ℝ) 1, g x / (2 * (1 + x)) := by
      have hcongr : ∀ ξ ∈ Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1),
          F' 0 ξ / (2 * Real.sqrt (F 0 ξ)) = g (ξ 0) / (2 * (1 + ξ 0)) := fun ξ hξ ↦ by
        dsimp only [F, F', f]; rw [zero_mul, add_zero, Real.sqrt_sq (by linarith [hξ.1 0])]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_Icc_fin1_eq_intervalIntegral (fun x ↦ g x / (2 * (1 + x))),
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hrew1, hrew2] at hG; exact hG
  have hneg : ∫ x in Icc (0 : ℝ) 1, g x / (2 * (1 + x)) < 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let h : ℝ → ℝ := fun x ↦ g x / (2 * (1 + x))
    have hsym := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsym
    have hh_cont : ContinuousOn h (Icc 0 1) :=
      hg_cont.continuousOn.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
        fun x hx ↦ mul_ne_zero two_ne_zero (by linarith [hx.1])
    have hh_sym_cont : ContinuousOn (fun x ↦ h (1 - x)) (Icc 0 1) :=
      hh_cont.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : 2 * (∫ x in (0 : ℝ)..1, h x) = ∫ x in (0 : ℝ)..1, (h x + h (1 - x)) := by
      rw [two_mul, intervalIntegral.integral_add (hh_cont.intervalIntegrable_of_Icc zero_le_one)
        (hh_sym_cont.intervalIntegrable_of_Icc zero_le_one), hsym]
    have hpos_neg : 0 < ∫ x in (0 : ℝ)..1, -(h x + h (1 - x)) := by
      refine intervalIntegral.integral_pos zero_lt_one (hh_cont.add hh_sym_cont).neg ?_ ?_
      · intro x hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have h2x : 0 < 2 - x := by linarith [hx.2]
        have heq : -(h x + h (1 - x)) =
            x * (1 - x) * (1 - 2 * x) ^ 2 / (2 * (1 + x) * (2 - x)) := by
          dsimp only [h, g]
          have h1n : (1 + x) ≠ 0 := h1x.ne'
          have h2n : (1 + (1 - x)) ≠ 0 := by linarith [hx.2]
          field_simp [h1n, h2n]; ring
        rw [heq]
        exact div_nonneg (mul_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) (sq_nonneg _))
          (by positivity)
      · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by dsimp only [h, g]; norm_num⟩
    rw [intervalIntegral.integral_neg] at hpos_neg; linarith
  refine ⟨hf_pos, by dsimp [g]; ring, by dsimp [g]; ring, hhalf_deriv, ?_⟩
  rw [hsqrt_deriv.deriv]; exact hneg

/-- **Discrepancy 4 direct `(1+1)`D action counterexample (line 499)**: on `[0, 1] × [0, 1]` with
`G = minkowskiMetric 1 1`, `T = 1`, `V = 0`, `φ ≡ 0`, and the smooth orientation-preserving
coordinate map `X(τ, σ) = (τ + τ² / 2, σ)` (`det J = 1 + τ ∈ [1, 2]`), the smooth
boundary-vanishing variation `δX(τ, σ) = (τ(1 - τ)σ(1 - σ), 0)` yields first variation `0` for
`novelSqrtBVPAction` (`𝒮_BVP`) but `-1 / 36 ≠ 0` for `novelSquaredBVPAction` (`ℰ_BVP`). -/
theorem novelSqrtBVPAction_not_equiv_novelSquaredBVPAction_witness :
    let G := minkowskiMetric 1 1
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ 0 + ξ 0 ^ 2 / 2, ξ 1]
    let δX : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ 0 * (1 - ξ 0) * ξ 1 * (1 - ξ 1), 0]
    let φ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    (∀ ξ ∈ Icc a b, 0 < (jacobianMatrix X ξ).det) ∧
      (∀ ξ : Fin 2 → ℝ, ξ 0 = 0 ∨ ξ 0 = 1 ∨ ξ 1 = 0 ∨ ξ 1 = 1 → δX ξ = 0) ∧
      HasDerivAt (fun ε : ℝ ↦ novelSqrtBVPAction G 1 (fun _ ↦ 0) a b
        (fun ξ ↦ X ξ + ε • δX ξ) φ) 0 0 ∧
      HasDerivAt (fun ε : ℝ ↦ novelSquaredBVPAction G 1 (fun _ ↦ 0) a b
        (fun ξ ↦ X ξ + ε • δX ξ) φ) (-1 / 36) 0 ∧
      (-1 / 36 : ℝ) ≠ 0 := by
  intro G a b X δX φ
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hJ_pert : ∀ (ε : ℝ) (ξ : Fin 2 → ℝ),
      jacobianMatrix (fun ζ ↦ X ζ + ε • δX ζ) ξ =
        mat2 (1 + ξ 0 + ε * (1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1))
          (ε * ξ 0 * (1 - ξ 0) * (1 - 2 * ξ 1)) 0 1 := fun ε ξ ↦ by
    have hX0 : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ 0 + ζ 0 ^ 2 / 2) ((1 + ξ 0) • p0) ξ := by
      have hsq : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ 0 ^ 2 / 2) (ξ 0 • p0) ξ :=
        ((p0.hasFDerivAt.mul p0.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun ζ ↦ by simp [p0]; ring) |>.congr_fderiv
          (by ext v; simp [p0]; ring)
      exact (p0.hasFDerivAt.add hsq).congr_fderiv (by ext v; simp [p0]; ring)
    have hδ0 : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ 0 * (1 - ζ 0) * ζ 1 * (1 - ζ 1))
        (((1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1)) • p0 +
          (ξ 0 * (1 - ξ 0) * (1 - 2 * ξ 1)) • p1) ξ := by
      have ht : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ 0 * (1 - ζ 0)) ((1 - 2 * ξ 0) • p0) ξ :=
        (p0.hasFDerivAt.mul ((hasFDerivAt_const (1 : ℝ) ξ).sub p0.hasFDerivAt)).congr_fderiv
          (by ext v; simp [p0]; ring)
      have hs : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ 1 * (1 - ζ 1)) ((1 - 2 * ξ 1) • p1) ξ :=
        (p1.hasFDerivAt.mul ((hasFDerivAt_const (1 : ℝ) ξ).sub p1.hasFDerivAt)).congr_fderiv
          (by ext v; simp [p1]; ring)
      refine ((ht.mul hs).congr_of_eventuallyEq
        (Eventually.of_forall fun ζ ↦ by simp only [Pi.mul_apply]; ring)).congr_fderiv ?_
      ext v; simp [p0, p1]; ring
    have h0 : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ (X ζ + ε • δX ζ) 0)
        ((1 + ξ 0 + ε * (1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1)) • p0 +
          (ε * ξ 0 * (1 - ξ 0) * (1 - 2 * ξ 1)) • p1) ξ := by
      refine ((hX0.add (hδ0.const_mul ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun ζ ↦ by simp [X, δX])).congr_fderiv ?_
      ext v; simp [p0, p1]; ring
    have h1 : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ (X ζ + ε • δX ζ) 1) p1 ξ :=
      p1.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by simp [X, δX, p1])
    have hfull : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ X ζ + ε • δX ζ)
        (ContinuousLinearMap.pi fun μ : Fin 2 ↦
          match μ with
          | 0 => (1 + ξ 0 + ε * (1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1)) • p0 +
              (ε * ξ 0 * (1 - ξ 0) * (1 - 2 * ξ 1)) • p1
          | 1 => p1) ξ := by
      rw [hasFDerivAt_pi]; intro μ; fin_cases μ; exacts [h0, h1]
    ext μ k; rw [jacobianMatrix_apply, hfull.fderiv]; fin_cases μ <;> fin_cases k <;> simp [p0, p1]
  have hdetX : ∀ ξ ∈ Icc a b, 0 < (jacobianMatrix X ξ).det := fun ξ hξ ↦ by
    have h0 := hJ_pert 0 ξ
    simp only [zero_smul, add_zero, zero_mul] at h0
    rw [h0, Matrix.det_fin_two]
    simp only [mat2_00, mat2_01, mat2_10, mat2_11, mul_one, mul_zero, sub_zero]
    have hx0 : 0 ≤ ξ 0 := hξ.1 0
    linarith
  have hδX_bnd : ∀ ξ : Fin 2 → ℝ, ξ 0 = 0 ∨ ξ 0 = 1 ∨ ξ 1 = 0 ∨ ξ 1 = 1 → δX ξ = 0 := by
    intro ξ h; ext i; fin_cases i
    · rcases h with h | h | h | h <;> simp [δX, h]
    · simp [δX]
  have hsqrt_const : (fun ε : ℝ ↦ novelSqrtBVPAction G 1 (fun _ ↦ 0) a b
      (fun ξ ↦ X ξ + ε • δX ξ) φ) =ᶠ[𝓝 0] fun _ : ℝ ↦ -(3 / 2 : ℝ) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun ε hε ↦ ?_
    dsimp only
    have hε1 : |ε| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    rw [novelSqrtBVPAction_def]
    have hpt : ∀ ξ ∈ Icc a b,
        novelSqrtBVPLagrangian G 1 (fun _ ↦ 0) (jacobianMatrix (fun ζ ↦ X ζ + ε • δX ζ) ξ)
            (φ ξ) (partialVec φ ξ) =
          -(1 + ξ 0) - ε * ((1 - 2 * ξ 0) * (ξ 1 * (1 - ξ 1))) := fun ξ hξ ↦ by
      have hp0 : partialVec φ ξ = ![0, 0] := by ext i; rw [partialVec_const]; fin_cases i <;> rfl
      rw [hJ_pert ε ξ, hp0, novelSqrtBVPLagrangian_1p1_wave]
      have htd_pos : 0 ≤ 1 + ξ 0 + ε * (1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1) := by
        have hx0 : 0 ≤ ξ 0 := hξ.1 0; have hx1 : ξ 0 ≤ 1 := hξ.2 0
        have hy0 : 0 ≤ ξ 1 := hξ.1 1; have hy1 : ξ 1 ≤ 1 := hξ.2 1
        have hb1 : |1 - 2 * ξ 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb2 : 0 ≤ ξ 1 * (1 - ξ 1) := mul_nonneg hy0 (by linarith)
        have hb3 : ξ 1 * (1 - ξ 1) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ 1 - 1 / 2)]
        have habs : |ε * (1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1)| ≤ 1 / 4 := by
          rw [show ε * (1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1) =
              ε * ((1 - 2 * ξ 0) * (ξ 1 * (1 - ξ 1))) by ring, abs_mul, abs_mul, abs_of_nonneg hb2]
          have hmul : |1 - 2 * ξ 0| * (ξ 1 * (1 - ξ 1)) ≤ 1 * (1 / 4) :=
            mul_le_mul hb1 hb3 hb2 zero_le_one
          calc |ε| * (|1 - 2 * ξ 0| * (ξ 1 * (1 - ξ 1)))
              ≤ 1 * (1 / 4) := mul_le_mul hε1.le (by linarith) (mul_nonneg (abs_nonneg _) hb2)
                zero_le_one
            _ = 1 / 4 := one_mul _
        linarith [(abs_le.mp habs).1]
      simp only [one_pow, one_mul, mul_one, zero_pow two_ne_zero, zero_mul, mul_zero, sub_zero,
        add_zero, Real.sqrt_sq htd_pos]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hpt]
    have hi1 : IntegrableOn (fun ξ : Fin 2 → ℝ ↦ -(1 + ξ 0)) (Icc a b) :=
      (continuousOn_const.add (continuous_apply 0).continuousOn).neg.integrableOn_Icc
    have hi2 : IntegrableOn (fun ξ : Fin 2 → ℝ ↦ ε * ((1 - 2 * ξ 0) * (ξ 1 * (1 - ξ 1))))
        (Icc a b) :=
      (show Continuous (fun ξ : Fin 2 → ℝ ↦ ε * ((1 - 2 * ξ 0) * (ξ 1 * (1 - ξ 1)))) by
        fun_prop).continuousOn.integrableOn_Icc
    rw [MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul]
    have hsep1 : (∫ ξ in Icc a b, -(1 + ξ 0)) =
        (∫ t in (0 : ℝ)..1, -(1 + t)) * (∫ _ in (0 : ℝ)..1, (1 : ℝ)) := by
      simpa using setIntegral_Icc_box01_sep (fun t ↦ -(1 + t)) (fun _ ↦ 1)
    have hsep2 := setIntegral_Icc_box01_sep (fun t ↦ 1 - 2 * t) (fun s ↦ s * (1 - s))
    have hi_a : ∫ t in (0 : ℝ)..1, -(1 + t) = -(3 / 2 : ℝ) := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -(t + t ^ 2 / 2)) (-(1 + x)) x := fun x _ ↦
        (((hasDerivAt_id x).fun_add ((hasDerivAt_pow 2 x).div_const 2)).fun_neg).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((show Continuous (fun x : ℝ ↦ -(1 + x)) by fun_prop).intervalIntegrable _ _)]; norm_num
    have hi_b : ∫ t in (0 : ℝ)..1, (1 - 2 * t) = 0 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x :=
        fun x _ ↦ ((hasDerivAt_id x).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((show Continuous (fun x : ℝ ↦ 1 - 2 * x) by fun_prop).intervalIntegrable _ _)]; norm_num
    rw [hsep1, hsep2, hi_a, hi_b]; simp
  have hsq_poly : ∃ A B : ℝ, (fun ε : ℝ ↦ novelSquaredBVPAction G 1 (fun _ ↦ 0) a b
      (fun ξ ↦ X ξ + ε • δX ξ) φ) = fun ε : ℝ ↦ A + (-1 / 36) * ε + B * ε ^ 2 := by
    let f₀ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ (1 / 2) * (1 + ξ 0) ^ 2
    let f₁ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ((1 + ξ 0) * (1 - 2 * ξ 0)) * (ξ 1 * (1 - ξ 1))
    let f₂ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ (1 / 2) * ((1 - 2 * ξ 0) * ξ 1 * (1 - ξ 1)) ^ 2
    refine ⟨∫ ξ in Icc a b, f₀ ξ, ∫ ξ in Icc a b, f₂ ξ, ?_⟩
    ext ε; rw [novelSquaredBVPAction_def]
    have hpt : ∀ ξ : Fin 2 → ℝ,
        novelSquaredBVPLagrangian G 1 (fun _ ↦ 0) (jacobianMatrix (fun ζ ↦ X ζ + ε • δX ζ) ξ)
            (φ ξ) (partialVec φ ξ) =
          f₀ ξ + ε * f₁ ξ + ε ^ 2 * f₂ ξ := fun ξ ↦ by
      have hp0 : partialVec φ ξ = ![0, 0] := by ext i; rw [partialVec_const]; fin_cases i <;> rfl
      rw [hJ_pert ε ξ, hp0, novelSquaredBVPLagrangian_1p1_wave_trivialX]
      dsimp only [f₀, f₁, f₂]; ring
    simp_rw [hpt]
    have hi0 : IntegrableOn f₀ (Icc a b) :=
      (show Continuous f₀ by dsimp only [f₀]; fun_prop).continuousOn.integrableOn_Icc
    have hi1 : IntegrableOn f₁ (Icc a b) :=
      (show Continuous f₁ by dsimp only [f₁]; fun_prop).continuousOn.integrableOn_Icc
    have hi2 : IntegrableOn f₂ (Icc a b) :=
      (show Continuous f₂ by dsimp only [f₂]; fun_prop).continuousOn.integrableOn_Icc
    have hi01 : IntegrableOn (fun ξ : Fin 2 → ℝ ↦ f₀ ξ + ε * f₁ ξ) (Icc a b) :=
      hi0.add (hi1.const_mul ε)
    have hpull2 : (∫ ξ in Icc a b, ε ^ 2 * f₂ ξ) = ε ^ 2 * ∫ ξ in Icc a b, f₂ ξ :=
      MeasureTheory.integral_const_mul _ _
    have hpull1 : (∫ ξ in Icc a b, ε * f₁ ξ) = ε * ∫ ξ in Icc a b, f₁ ξ :=
      MeasureTheory.integral_const_mul _ _
    rw [MeasureTheory.integral_add hi01 (hi2.const_mul (ε ^ 2)),
      MeasureTheory.integral_add hi0 (hi1.const_mul ε), hpull1, hpull2]
    have hf1_val : ∫ ξ in Icc a b, f₁ ξ = -1 / 36 := by
      rw [setIntegral_Icc_box01_sep (fun t ↦ (1 + t) * (1 - 2 * t)) (fun s ↦ s * (1 - s))]
      have ht : ∫ t in (0 : ℝ)..1, (1 + t) * (1 - 2 * t) = -1 / 6 := by
        have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2 - 2 * t ^ 3 / 3) ((1 + x) * (1 - 2 * x)) x :=
          fun x _ ↦ (((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_sub
            (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((show Continuous (fun x : ℝ ↦ (1 + x) * (1 - 2 * x)) by
            fun_prop).intervalIntegrable _ _)]
        norm_num
      have hs : ∫ s in (0 : ℝ)..1, s * (1 - s) = 1 / 6 := by
        have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) (x * (1 - x)) x := fun x _ ↦
          (((hasDerivAt_pow 2 x).div_const 2).fun_sub
            ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((show Continuous (fun x : ℝ ↦ x * (1 - x)) by fun_prop).intervalIntegrable _ _)]
        norm_num
      rw [ht, hs]; norm_num
    rw [hf1_val]; ring
  obtain ⟨A, B, hsq_eq⟩ := hsq_poly
  refine ⟨hdetX, hδX_bnd, (hasDerivAt_const (0 : ℝ) (-(3 / 2 : ℝ))).congr_of_eventuallyEq
    hsqrt_const, ?_, by norm_num⟩
  rw [hsq_eq]
  exact (((hasDerivAt_const (0 : ℝ) A).fun_add
    ((hasDerivAt_id (0 : ℝ)).const_mul (-1 / 36))).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul B)).congr_deriv (by ring)

end Discrepancy4

/-! ### 5. Discrepancy 5 (`eq:novelactionEIVPl1`, lines 587 & 592–595): Connecting & Spatial BCs -/

section Discrepancy5

/-- Literal printed Lagrange-multiplier IBVP action from `eq:novelactionEIVPl1` (lines 583–595),
carrying `∂₀ X₂^μ - ∂₀ X₂^μ` on line 587 and the swapped `φsBCR` / `φsBCL` spatial boundary
labels on lines 592–595. -/
noncomputable def printedNovelIBVPLagrangeAction {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ) : ℝ :=
  novelIBVPAction G T V a b X₁ X₂ φ₁ φ₂ +
    (∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
      (∑ μ, lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
        lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
        ∑ μ, lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
        lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
        ∑ μ, gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
        gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
        ∑ μ, gamTildeX σ μ *
          (jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0 - jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
        gamTildeφ σ *
          (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0))) +
    ∑ j : Fin d,
      (∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (∑ μ, kapX j ζ μ * (X₁ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
          ∑ μ, xiX j ζ μ * (X₂ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
          ∑ μ, kapTildeX j ζ μ * (X₁ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
          ∑ μ, xiTildeX j ζ μ * (X₂ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
          kapφ j ζ * (φ₁ (j.succ.insertNth (a j.succ) ζ) - φsBCR j ζ) +
          xiφ j ζ * (φ₂ (j.succ.insertNth (a j.succ) ζ) - φsBCR j ζ) +
          kapTildeφ j ζ * (φ₁ (j.succ.insertNth (b j.succ) ζ) - φsBCL j ζ) +
          xiTildeφ j ζ * (φ₂ (j.succ.insertNth (b j.succ) ζ) - φsBCL j ζ)))

/-- Because line 587 prints `∂₀ X₂^μ - ∂₀ X₂^μ`, `printedNovelIBVPLagrangeAction` is completely
independent of the derivative-connecting multiplier `gamTildeX`. -/
theorem printedNovelIBVPLagrangeAction_gamTildeX_independent {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX₁ gamTildeX₂ : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ) :
    printedNovelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX₁ lamφ lamTildeφ gamφ gamTildeφ
        kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ =
      printedNovelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX₂ lamφ lamTildeφ gamφ gamTildeφ
        kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ := by
  simp only [printedNovelIBVPLagrangeAction, sub_self, mul_zero, Finset.sum_const_zero]

/-- **Discrepancy 5a counterexample (`eq:novelactionEIVPl1`, line 587)**: for smooth invertible
maps `X₁(τ, σ) = (2τ, σ)` and `X₂(τ, σ) = (τ, σ)` (`∂₀ X₁^0 = 2 ≠ 1 = ∂₀ X₂^0`), varying the
connecting multiplier `gamTildeX` produces derivative `0` in `printedNovelIBVPLagrangeAction`
versus `1` in the repaired `novelIBVPLagrangeAction` (`0 ≠ 1`). -/
theorem printedNovelIBVPLagrangeAction_connecting_discrepancy_witness :
    let G := minkowskiMetric 1 1
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let X₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![2 * ξ 0, ξ 1]
    let X₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ξ
    let φ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    (∀ σ : Fin 1 → ℝ, jacobianMatrix X₁ (Fin.cons 1 σ) 0 0 ≠
        jacobianMatrix X₂ (Fin.cons 1 σ) 0 0) ∧
      HasDerivAt (fun ε : ℝ ↦ printedNovelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
          0 0 0 0 0 0 0 0 X₁ X₂ φ φ 0 0 0 (fun _ ↦ ε • ![1, 0]) 0 0 0 0 0 0 0 0 0 0 0 0)
        0 0 ∧
      HasDerivAt (fun ε : ℝ ↦ novelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
          0 0 0 0 0 0 0 0 X₁ X₂ φ φ 0 0 0 (fun _ ↦ ε • ![1, 0]) 0 0 0 0 0 0 0 0 0 0 0 0)
        1 0 ∧
      (0 : ℝ) ≠ 1 := by
  intro G a b X₁ X₂ φ
  have hJX₁ : ∀ ξ : Fin 2 → ℝ, jacobianMatrix X₁ ξ = mat2 2 0 0 1 := fun ξ ↦ by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
    have hfull : HasFDerivAt X₁
        (ContinuousLinearMap.pi fun μ : Fin 2 ↦ match μ with | 0 => (2 : ℝ) • p0 | 1 => p1) ξ := by
      rw [hasFDerivAt_pi]; intro μ; fin_cases μ
      · exact (p0.hasFDerivAt.const_mul 2).congr_of_eventuallyEq
          (Eventually.of_forall fun ζ ↦ by simp [p0])
      · exact p1.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by simp [p1])
    ext μ k; rw [jacobianMatrix_apply, hfull.fderiv]; fin_cases μ <;> fin_cases k <;> simp [p0, p1]
  have hJX₂ : ∀ ξ : Fin 2 → ℝ, jacobianMatrix X₂ ξ = 1 := jacobianMatrix_id
  have hneq : ∀ σ : Fin 1 → ℝ,
      jacobianMatrix X₁ (Fin.cons 1 σ) 0 0 ≠ jacobianMatrix X₂ (Fin.cons 1 σ) 0 0 := fun σ ↦ by
    rw [hJX₁, hJX₂]; norm_num
  have hpr_const : (fun ε : ℝ ↦ printedNovelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
      0 0 0 0 0 0 0 0 X₁ X₂ φ φ 0 0 0 (fun _ ↦ ε • ![1, 0]) 0 0 0 0 0 0 0 0 0 0 0 0) =
      fun _ ↦ printedNovelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
        0 0 0 0 0 0 0 0 X₁ X₂ φ φ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 :=
    funext fun ε ↦ printedNovelIBVPLagrangeAction_gamTildeX_independent G 1 (fun _ ↦ 0) a b
      0 0 0 0 0 0 0 0 X₁ X₂ φ φ 0 0 0 _ 0 0 0 0 0 0 0 0 0 0 0 0 0
  have hrep_lin : (fun ε : ℝ ↦ novelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
      0 0 0 0 0 0 0 0 X₁ X₂ φ φ 0 0 0 (fun _ ↦ ε • ![1, 0]) 0 0 0 0 0 0 0 0 0 0 0 0) =
      fun ε : ℝ ↦ novelIBVPAction G 1 (fun _ ↦ 0) a b X₁ X₂ φ φ + ε := by
    ext ε; rw [novelIBVPLagrangeAction_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, integral_zero]
    have hsum : ∀ σ : Fin 1 → ℝ,
        ∑ μ : Fin 2, (ε • (![1, 0] : Fin 2 → ℝ)) μ *
          (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
            jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) = ε := fun σ ↦ by
      rw [Fin.sum_univ_two, hJX₁, hJX₂]; simp; ring
    simp_rw [hsum]
    have ha1 : (fun i : Fin 1 ↦ a i.succ) = fun _ ↦ 0 := by ext i; fin_cases i; rfl
    have hb1 : (fun i : Fin 1 ↦ b i.succ) = fun _ ↦ 1 := by ext i; fin_cases i; rfl
    rw [ha1, hb1, setIntegral_Icc_unit_const]
  refine ⟨hneq, ?_, ?_, by norm_num⟩
  · rw [hpr_const]; exact hasDerivAt_const 0 _
  · rw [hrep_lin]
    exact ((hasDerivAt_const (0 : ℝ) _).fun_add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)

/-- **Discrepancy 5b counterexample (`eq:novelactionEIVPl1`, lines 592–595)**: on `[0, 1] × [0, 1]`
with `φsBCL = 0`, `φsBCR = 1`, and `φ₁(τ, σ) = φ₂(τ, σ) = σ` satisfying the left/right Dirichlet
data (`φ(τ, 0) = 0 = φsBCL`, `φ(τ, 1) = 1 = φsBCR`), varying `kapφ` produces derivative `0` in the
repaired `novelIBVPLagrangeAction` versus `-1 ≠ 0` in `printedNovelIBVPLagrangeAction`. -/
theorem printedNovelIBVPLagrangeAction_swapped_bc_discrepancy_witness :
    let G := minkowskiMetric 1 1
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ξ
    let φ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 1
    let φsBCL : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let φsBCR : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    HasDerivAt (fun ε : ℝ ↦ novelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
        0 0 0 0 0 0 φsBCL φsBCR X X φ φ 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ ↦ ε) 0 0 0) 0 0 ∧
      HasDerivAt (fun ε : ℝ ↦ printedNovelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
        0 0 0 0 0 0 φsBCL φsBCR X X φ φ 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ ↦ ε) 0 0 0) (-1) 0 ∧
      (0 : ℝ) ≠ -1 := by
  intro G a b X φ φsBCL φsBCR
  have hrep : (fun ε : ℝ ↦ novelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
      0 0 0 0 0 0 φsBCL φsBCR X X φ φ 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ ↦ ε) 0 0 0) =
      fun _ : ℝ ↦ novelIBVPAction G 1 (fun _ ↦ 0) a b X X φ φ := by
    ext ε; rw [novelIBVPLagrangeAction_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, integral_zero,
      Fin.sum_univ_one]
    have h0 : ∀ ζ : Fin 1 → ℝ,
        ε * (φ ((0 : Fin 1).succ.insertNth (a (0 : Fin 1).succ) ζ) - φsBCL 0 ζ) = 0 := fun ζ ↦ by
      simp [φ, φsBCL, a]
    simp_rw [h0, integral_zero, add_zero]
  have hpr : (fun ε : ℝ ↦ printedNovelIBVPLagrangeAction G 1 (fun _ ↦ 0) a b
      0 0 0 0 0 0 φsBCL φsBCR X X φ φ 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ ↦ ε) 0 0 0) =
      fun ε : ℝ ↦ novelIBVPAction G 1 (fun _ ↦ 0) a b X X φ φ + (-ε) := by
    ext ε; dsimp only [printedNovelIBVPLagrangeAction]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, integral_zero,
      Fin.sum_univ_one]
    have h1 : ∀ ζ : Fin 1 → ℝ,
        ε * (φ ((0 : Fin 1).succ.insertNth (a (0 : Fin 1).succ) ζ) - φsBCR 0 ζ) = -ε := fun ζ ↦ by
      simp [φ, φsBCR, a]
    simp_rw [h1]; rw [box01_succAbove_zero, box01_succAbove_one, setIntegral_Icc_unit_const]
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hrep]; exact hasDerivAt_const 0 _
  · rw [hpr]
    exact ((hasDerivAt_const (0 : ℝ) _).fun_add (hasDerivAt_id (0 : ℝ)).fun_neg).congr_deriv
      (by ring)

end Discrepancy5

/-! ### 6. Discrepancy 6 (Appendix A `eq:tauBCEvarphiIVP`, line 1208): Duplicated `φ₊` Term -/

section Discrepancy6

/-- Exact temporal boundary variation in `φ₊` and `φ₋` from `hasDerivAt_novelIBVPAction_keldysh`
for the doubled-field Schwinger–Keldysh IBVP action. -/
noncomputable def actualKeldyshTemporalPhiBoundary {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (a b : Fin (d + 1) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ δφP δφM : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  (∫ σ in Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      ((bvpMomentumφ G T X₁ φ₁ (Fin.cons (b 0) σ) 0 -
          bvpMomentumφ G T X₂ φ₂ (Fin.cons (b 0) σ) 0) * δφP (Fin.cons (b 0) σ) +
        ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ (Fin.cons (b 0) σ) 0 +
          bvpMomentumφ G T X₂ φ₂ (Fin.cons (b 0) σ) 0)) * δφM (Fin.cons (b 0) σ))) -
    (∫ σ in Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      ((bvpMomentumφ G T X₁ φ₁ (Fin.cons (a 0) σ) 0 -
          bvpMomentumφ G T X₂ φ₂ (Fin.cons (a 0) σ) 0) * δφP (Fin.cons (a 0) σ) +
        ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ (Fin.cons (a 0) σ) 0 +
          bvpMomentumφ G T X₂ φ₂ (Fin.cons (a 0) σ) 0)) * δφM (Fin.cons (a 0) σ)))

/-- Literal printed temporal `φ` boundary expression from Appendix A `eq:tauBCEvarphiIVP`
(line 1208), which duplicates the `φ₊` term and omits the `φ₋` term. -/
noncomputable def printedKeldyshTemporalPhiBoundary {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (a b : Fin (d + 1) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ δφP : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  (∫ σ in Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      2 * (bvpMomentumφ G T X₁ φ₁ (Fin.cons (b 0) σ) 0 -
        bvpMomentumφ G T X₂ φ₂ (Fin.cons (b 0) σ) 0) * δφP (Fin.cons (b 0) σ)) -
    (∫ σ in Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      2 * (bvpMomentumφ G T X₁ φ₁ (Fin.cons (a 0) σ) 0 -
        bvpMomentumφ G T X₂ φ₂ (Fin.cons (a 0) σ) 0) * δφP (Fin.cons (a 0) σ))

/-- **Discrepancy 6 counterexample (Appendix A `eq:tauBCEvarphiIVP`, line 1208)**: on
`[0, 1] × [0, 1]` with `G = minkowskiMetric 1 1`, `T = 1`, `V = 0`, `X₁ = X₂ = id`,
`φ₁(τ, σ) = φ₂(τ, σ) = τ`, and variations `δφ₁(τ, σ) = τ`, `δφ₂(τ, σ) = 0` (vanishing at `τ = 0`
per line 1211 and evaluating to `δφ₁ = 1, δφ₂ = 0` at `τ = 1`), the true IBVP variation and
`actualKeldyshTemporalPhiBoundary` both equal `-1`, whereas `printedKeldyshTemporalPhiBoundary`
vanishes identically (`-1 ≠ 0`). -/
theorem printedKeldyshTemporalPhiBoundary_discrepancy_witness :
    let G := minkowskiMetric 1 1
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ξ
    let φ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 0
    let δφ₁ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 0
    let δφ₂ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    HasDerivAt (fun ε : ℝ ↦ novelIBVPAction G 1 (fun _ ↦ 0) a b X X
        (fun ξ ↦ φ ξ + ε • δφ₁ ξ) (fun ξ ↦ φ ξ + ε • δφ₂ ξ)) (-1) 0 ∧
      actualKeldyshTemporalPhiBoundary G 1 a b X X φ φ
        (keldyshPlus δφ₁ δφ₂) (keldyshMinus δφ₁ δφ₂) = -1 ∧
      printedKeldyshTemporalPhiBoundary G 1 a b X X φ φ (keldyshPlus δφ₁ δφ₂) = 0 ∧
      (-1 : ℝ) ≠ 0 := by
  intro G a b X φ δφ₁ δφ₂
  have hmom : ∀ ξ : Fin 2 → ℝ, bvpMomentumφ G 1 X φ ξ 0 = -1 := fun ξ ↦ by
    rw [bvpMomentumφ_apply, novelSquaredBVPdφDeriv_apply_of_isSymm (minkowskiMetric_isSymm 1 1),
      jacobianMatrix_id, partialVec_coord 0, mat2_one, inducedMetric_1p1_adjugate]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hact_eq : (fun ε : ℝ ↦ novelIBVPAction G 1 (fun _ ↦ 0) a b X X
      (fun ξ ↦ φ ξ + ε • δφ₁ ξ) (fun ξ ↦ φ ξ + ε • δφ₂ ξ)) =
      fun ε : ℝ ↦ (1 / 2) * (1 - (1 + ε) ^ 2) := by
    ext ε; rw [novelIBVPAction_def, novelSquaredBVPAction_def, novelSquaredBVPAction_def]
    have h1 : ∀ ξ : Fin 2 → ℝ,
        novelSquaredBVPLagrangian G 1 (fun _ ↦ 0) (jacobianMatrix X ξ)
            (φ ξ + ε • δφ₁ ξ) (partialVec (fun ζ ↦ φ ζ + ε • δφ₁ ζ) ξ) =
          (1 / 2) * (1 - (1 + ε) ^ 2) := fun ξ ↦ by
      have hJ : jacobianMatrix X ξ = mat2 1 0 0 1 := by rw [jacobianMatrix_id, mat2_one]
      have hp : partialVec (fun ζ : Fin 2 → ℝ ↦ φ ζ + ε • δφ₁ ζ) ξ = ![1 + ε, 0] := by
        have hlin : (fun ζ : Fin 2 → ℝ ↦ φ ζ + ε • δφ₁ ζ) = (1 + ε) • φ := by
          ext ζ; simp [φ, δφ₁]; ring
        have hdiff : DifferentiableAt ℝ φ ξ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
        rw [hlin, partialVec_smul (1 + ε) hdiff, partialVec_coord 0]
        ext k; fin_cases k <;> simp
      rw [hJ, hp, novelSquaredBVPLagrangian_1p1_wave_trivialX]; ring
    have h2 : ∀ ξ : Fin 2 → ℝ,
        novelSquaredBVPLagrangian G 1 (fun _ ↦ 0) (jacobianMatrix X ξ)
            (φ ξ + ε • δφ₂ ξ) (partialVec (fun ζ ↦ φ ζ + ε • δφ₂ ζ) ξ) = 0 := fun ξ ↦ by
      have hJ : jacobianMatrix X ξ = mat2 1 0 0 1 := by rw [jacobianMatrix_id, mat2_one]
      have hp : partialVec (fun ζ : Fin 2 → ℝ ↦ φ ζ + ε • δφ₂ ζ) ξ = ![1, 0] := by
        have hlin : (fun ζ : Fin 2 → ℝ ↦ φ ζ + ε • δφ₂ ζ) = φ := by ext ζ; simp [φ, δφ₂]
        rw [hlin, partialVec_coord 0]; ext k; fin_cases k <;> simp
      rw [hJ, hp, novelSquaredBVPLagrangian_1p1_wave_trivialX]; ring
    simp_rw [h1, h2]; rw [setIntegral_Icc_box01_const, setIntegral_Icc_box01_const, sub_zero]
  have hact_deriv : HasDerivAt (fun ε : ℝ ↦ novelIBVPAction G 1 (fun _ ↦ 0) a b X X
      (fun ξ ↦ φ ξ + ε • δφ₁ ξ) (fun ξ ↦ φ ξ + ε • δφ₂ ξ)) (-1) 0 := by
    rw [hact_eq]
    exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hasDerivAt_one_add_sq).const_mul
      (1 / 2)).congr_deriv (by ring)
  have hactual : actualKeldyshTemporalPhiBoundary G 1 a b X X φ φ
      (keldyshPlus δφ₁ δφ₂) (keldyshMinus δφ₁ δφ₂) = -1 := by
    dsimp only [actualKeldyshTemporalPhiBoundary]
    rw [box01_succAbove_zero, box01_succAbove_one]
    have htop : ∀ σ : Fin 1 → ℝ,
        ((bvpMomentumφ G 1 X φ (Fin.cons (b 0) σ) 0 -
            bvpMomentumφ G 1 X φ (Fin.cons (b 0) σ) 0) *
            keldyshPlus δφ₁ δφ₂ (Fin.cons (b 0) σ) +
          ((2⁻¹ : ℝ) * (bvpMomentumφ G 1 X φ (Fin.cons (b 0) σ) 0 +
            bvpMomentumφ G 1 X φ (Fin.cons (b 0) σ) 0)) *
            keldyshMinus δφ₁ δφ₂ (Fin.cons (b 0) σ)) = -1 := fun σ ↦ by
      rw [hmom]
      have hM : keldyshMinus δφ₁ δφ₂ (Fin.cons (b 0) σ) = 1 := by
        change δφ₁ (Fin.cons (b 0) σ) - δφ₂ (Fin.cons (b 0) σ) = 1; simp [δφ₁, δφ₂, b]
      rw [hM]; ring
    have hbot : ∀ σ : Fin 1 → ℝ,
        ((bvpMomentumφ G 1 X φ (Fin.cons (a 0) σ) 0 -
            bvpMomentumφ G 1 X φ (Fin.cons (a 0) σ) 0) *
            keldyshPlus δφ₁ δφ₂ (Fin.cons (a 0) σ) +
          ((2⁻¹ : ℝ) * (bvpMomentumφ G 1 X φ (Fin.cons (a 0) σ) 0 +
            bvpMomentumφ G 1 X φ (Fin.cons (a 0) σ) 0)) *
            keldyshMinus δφ₁ δφ₂ (Fin.cons (a 0) σ)) = 0 := fun σ ↦ by
      rw [hmom]
      have hM : keldyshMinus δφ₁ δφ₂ (Fin.cons (a 0) σ) = 0 := by
        change δφ₁ (Fin.cons (a 0) σ) - δφ₂ (Fin.cons (a 0) σ) = 0; simp [δφ₁, δφ₂, a]
      rw [hM]; ring
    simp_rw [htop, hbot]; rw [setIntegral_Icc_unit_const, integral_zero, sub_zero]
  have hprinted : printedKeldyshTemporalPhiBoundary G 1 a b X X φ φ (keldyshPlus δφ₁ δφ₂) = 0 := by
    simp [printedKeldyshTemporalPhiBoundary]
  exact ⟨hact_deriv, hactual, hprinted, by norm_num⟩

end Discrepancy6

/-! ### 7. Discrepancy 7 (`eq:SBP242`, line 674): Matrix Entry `(3, 2) = -59/86` vs `-59/98` -/

section Discrepancy7

/-- Eight-node `SBP242` matrix (`Δ = 1`) with entry `(3, 2)` set to `-59 / 86` as printed in
`eq:SBP242` (line 674), rather than the consistent Strand/Mattsson entry `-59 / 98`. -/
noncomputable def printedSbp242Diff8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 3 ∧ j.1 = 2 then -59 / 86 else sbp242Diff 1 8 i j

/-- Definitional unfolding lemma for `printedSbp242Diff8`. -/
lemma printedSbp242Diff8_def :
    printedSbp242Diff8 =
      Matrix.of fun i j ↦ if i.1 = 3 ∧ j.1 = 2 then -59 / 86 else sbp242Diff 1 8 i j := rfl

/-- Entrywise evaluation of `printedSbp242Diff8`. -/
@[simp, grind =]
lemma printedSbp242Diff8_apply (i j : Fin 8) :
    printedSbp242Diff8 i j = if i.1 = 3 ∧ j.1 = 2 then -59 / 86 else sbp242Diff 1 8 i j := rfl

/-- **Discrepancy 7 counterexample (`eq:SBP242`, line 674)**: replacing entry `(3, 2)` of
`sbp242Diff 1 8` with `-59 / 86` breaks both constant annihilation (row `3` evaluates to
`59 / 98 - 59 / 86 ≠ 0`) and the SBP identity `Q + Qᵀ = E_8` (entry `(3, 2)` evaluates to
`-59 / 688 ≠ 0`), whereas `sbp242Diff 1 8` (with `-59 / 98`) satisfies both. -/
theorem printedSbp242Diff8_discrepancy_witness :
    (printedSbp242Diff8 *ᵥ (fun _ ↦ 1)) ⟨3, by decide⟩ = 59 / 98 - 59 / 86 ∧
      (printedSbp242Diff8 *ᵥ (fun _ ↦ 1)) ⟨3, by decide⟩ ≠ 0 ∧
      (stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8 +
          (stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8)ᵀ)
          ⟨3, by decide⟩ ⟨2, by decide⟩ = -59 / 688 ∧
      stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8 +
          (stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8)ᵀ ≠ sbpBoundaryOp 8 ∧
      sbp242Diff 1 8 *ᵥ (fun _ ↦ 1) = 0 ∧
      stiffnessMatrix (sbp242Weights 1 8) (sbp242Diff 1 8) +
          (stiffnessMatrix (sbp242Weights 1 8) (sbp242Diff 1 8))ᵀ = sbpBoundaryOp 8 := by
  have hrow3 : (printedSbp242Diff8 *ᵥ (fun _ ↦ 1)) ⟨3, by decide⟩ = 59 / 98 - 59 / 86 := by
    have hdiff : (printedSbp242Diff8 *ᵥ (fun _ ↦ 1)) ⟨3, by decide⟩ -
        (sbp242Diff 1 8 *ᵥ (fun _ ↦ 1)) ⟨3, by decide⟩ = 59 / 98 - 59 / 86 := by
      simp only [Matrix.mulVec, dotProduct, mul_one, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨2, by decide⟩]
      · simp [printedSbp242Diff8_apply, sbp242Diff_apply, sbp242LeftEntry_def]; ring
      · intro j _ hj; have hj2 : j.1 ≠ 2 := fun h ↦ hj (Fin.ext h)
        simp [printedSbp242Diff8_apply, hj2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hzero : (sbp242Diff 1 8 *ᵥ (fun _ ↦ 1)) ⟨3, by decide⟩ = 0 := by
      rw [sbp242Diff_mulVec_one 1 le_rfl]; rfl
    linarith
  have hq32 : (stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8 +
      (stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8)ᵀ)
      ⟨3, by decide⟩ ⟨2, by decide⟩ = -59 / 688 := by
    rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
      sbp242Weights_apply, sbp242Weights_apply, printedSbp242Diff8_apply, printedSbp242Diff8_apply]
    simp only [sbp242Diff_apply, sbp242LeftEntry_def]; norm_num
  have hsbp_ne : stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8 +
      (stiffnessMatrix (sbp242Weights 1 8) printedSbp242Diff8)ᵀ ≠ sbpBoundaryOp 8 := by
    intro heq
    have h32 := congrFun (congrFun heq ⟨3, by decide⟩) ⟨2, by decide⟩
    rw [hq32, sbpBoundaryOp_apply_of_ne (by omega) (by decide)] at h32; norm_num at h32
  exact ⟨hrow3, by rw [hrow3]; norm_num, hq32, hsbp_ne, sbp242Diff_mulVec_one 1 le_rfl,
    sbp242_sbp_eq 1 le_rfl one_ne_zero⟩

end Discrepancy7

/-! ### 8. Discrepancy 8 (`eq:regSBP`, line 685 vs line 689): `σ₀ H⁻¹ E_a^0` vs `S_a` -/

section Discrepancy8

/-- **Discrepancy 8 counterexample (`eq:regSBP`, line 685 vs line 689)**: on a `2 × 2` `SBP121`
grid (`Δ_τ = 1`, `Δ_σ = 1 / 2`, `σ₀ = 1`), the literal global-quadrature penalty `H⁻¹ E₀⁰`
evaluates to `8` at `(0, 0)` whereas the Kronecker-factored SAT operator `S₀ = axisSatPenalty 1 p 0`
evaluates to `2` (`8 ≠ 2`, so `H⁻¹ E₀⁰ ≠ S₀`). Moreover, `axisSatDiffLinear 1 p 0` satisfies the
multidimensional SAT boundary-cancellation identity while `D₀ + H⁻¹ E₀⁰` violates it (`7/4 ≠ 1/4`
at `(0, 0)`). -/
theorem printedRegSBP_discrepancy_witness :
    let N : Fin 2 → ℕ := ![2, 2]
    let p : ∀ a : Fin 2, Fin (N a) → ℝ := fun a ↦
      match a with
      | 0 => sbp121Weights 1 2
      | 1 => sbp121Weights (1 / 2) 2
    let D₀ : Matrix (Fin (N 0)) (Fin (N 0)) ℝ := sbp121Diff 1 (N 0)
    let M_printed :=
      axisDiffMatrix N 0 D₀ + (multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩
    ((multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = 8 ∧
      axisSatPenalty 1 p 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 ∧
      (multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩ ≠ axisSatPenalty 1 p 0 ∧
      (M_printedᵀ * multiQuadMatrix p + multiQuadMatrix p * M_printed)
          ⟨0, by decide⟩ ⟨0, by decide⟩ = 7 / 4 ∧
      ((axisSatDiffLinear 1 p 0 D₀)ᵀ * multiQuadMatrix p +
          multiQuadMatrix p * axisSatDiffLinear 1 p 0 D₀)
          ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 4 ∧
      (7 / 4 : ℝ) ≠ 1 / 4 := by
  intro N p D₀ M_printed
  have hp : ∀ a i, p a i ≠ 0 := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> simp [p, N, sbp121Weights_apply]
  have hlex0 : (Matrix.lexMultiIndexEquiv N).symm ⟨0, by decide⟩ =
      fun a : Fin 2 ↦ ⟨0, by fin_cases a <;> decide⟩ := by
    apply (Matrix.lexMultiIndexEquiv N).symm_apply_eq.mpr
    ext; simp [Matrix.lexMultiIndexEquiv_val]
  have hw0 : multiQuadWeights p ⟨0, by decide⟩ = 1 / 8 := by
    rw [multiQuadWeights_apply, Fin.prod_univ_two, hlex0]
    simp [p, N, sbp121Weights_apply]; norm_num
  have hwu : multiQuadWeights (Function.update p 0 (fun _ ↦ 1)) ⟨0, by decide⟩ = 1 / 4 := by
    rw [multiQuadWeights_apply, Fin.prod_univ_two, hlex0]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [p, N, sbp121Weights_apply]; norm_num
  have hpr00 : ((multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩)
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 8 := by
    rw [multiQuadMatrix_inv hp, Matrix.diagonal_mul, axisBoundaryAt_apply, hw0]; simp [hlex0]
  have hsat00 : axisSatPenalty 1 p 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 := by
    rw [axisSatPenalty_apply]; simp only [hlex0, ↓reduceIte, true_and]
    simp [p, N, sbp121Weights_apply]
  have hne : (multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩ ≠ axisSatPenalty 1 p 0 := by
    intro heq
    have h00 := congrFun (congrFun heq ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [hpr00, hsat00] at h00; norm_num at h00
  have hinv_mul : (multiQuadMatrix p)⁻¹ * multiQuadMatrix p = 1 := by
    rw [multiQuadMatrix_inv hp, multiQuadMatrix_def, Matrix.diagonal_mul_diagonal]
    ext r c; by_cases h : r = c
    · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (multiQuadWeights_ne_zero hp r)
    · simp [h]
  have hH_mul_pr : multiQuadMatrix p * ((multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩) =
      axisBoundaryAt N 0 ⟨0, by decide⟩ := by
    rw [← Matrix.mul_assoc, multiQuadMatrix_mul_inv hp, Matrix.one_mul]
  have hprT_mul_H : ((multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩)ᵀ *
      multiQuadMatrix p = axisBoundaryAt N 0 ⟨0, by decide⟩ := by
    rw [Matrix.transpose_mul, axisBoundaryAt_transpose, multiQuadMatrix_inv hp,
      Matrix.diagonal_transpose, ← multiQuadMatrix_inv hp, Matrix.mul_assoc, hinv_mul,
      Matrix.mul_one]
  have hD_ibp := transpose_axisDiffMatrix_mul_multiQuadMatrix_add (N := N) (p := p) 0
    (D := D₀) le_rfl (sbp121_sbp_eq 1 le_rfl one_ne_zero)
  have hM_pr00 : (M_printedᵀ * multiQuadMatrix p + multiQuadMatrix p * M_printed)
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 7 / 4 := by
    have hsum : M_printedᵀ * multiQuadMatrix p + multiQuadMatrix p * M_printed =
        ((axisDiffMatrix N 0 D₀)ᵀ * multiQuadMatrix p +
          multiQuadMatrix p * axisDiffMatrix N 0 D₀) +
        (2 : ℝ) • axisBoundaryAt N 0 ⟨0, by decide⟩ := by
      dsimp only [M_printed]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hprT_mul_H, hH_mul_pr, two_smul]
      abel
    rw [hsum, hD_ibp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, multiQuadMatrix_def,
      Matrix.diagonal_mul, Matrix.sub_apply, axisBoundaryAt_apply, axisBoundaryAt_apply, hwu]
    simp only [hlex0, true_and, ↓reduceIte, N, Matrix.cons_val_zero]; norm_num
  have hM_sat00 : ((axisSatDiffLinear 1 p 0 D₀)ᵀ * multiQuadMatrix p +
      multiQuadMatrix p * axisSatDiffLinear 1 p 0 D₀) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 4 := by
    rw [transpose_axisSatDiffLinear_mul_multiQuadMatrix (N := N) (p := p) 0 (D := D₀) le_rfl
      (hp 0) (sbp121_sbp_eq 1 le_rfl one_ne_zero), multiQuadMatrix_def, Matrix.diagonal_mul,
      Matrix.add_apply, axisBoundaryAt_apply, axisBoundaryAt_apply, hwu]
    simp only [hlex0, true_and, ↓reduceIte, N, Matrix.cons_val_zero]; norm_num
  exact ⟨hpr00, hsat00, hne, hM_pr00, hM_sat00, by norm_num⟩

end Discrepancy8

/-! ### 9. Discrepancy 9 (lines 826–827 & `eq:bndcnd1p1`, line 847): Missing `1 / T` Factor -/

section Discrepancy9

/-- Literal printed temporal `δt` boundary variation from line 826, omitting the `1 / T` factor
on the field-coupled term `(φ')² ṫ - φ̇ φ' t'`. -/
noncomputable def printed1p1TemporalBndT (a b : Fin 2 → ℝ) (t φ δt : (Fin 2 → ℝ) → ℝ) : ℝ :=
  (∫ σ in Icc (fun _ : Fin 1 ↦ a 1) (fun _ ↦ b 1),
      let ξ : Fin 2 → ℝ := ![b 0, σ 0]
      (partialVec t ξ 0 + (partialVec φ ξ 1 ^ 2 * partialVec t ξ 0 -
        partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 1)) * δt ξ) -
    (∫ σ in Icc (fun _ : Fin 1 ↦ a 1) (fun _ ↦ b 1),
      let ξ : Fin 2 → ℝ := ![a 0, σ 0]
      (partialVec t ξ 0 + (partialVec φ ξ 1 ^ 2 * partialVec t ξ 0 -
        partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 1)) * δt ξ)

/-- Literal printed spatial `δφ` boundary variation from line 827 and `eq:bndcnd1p1` (line 847),
omitting the overall `1 / T` factor. -/
noncomputable def printed1p1SpatialBndPhi (a b : Fin 2 → ℝ) (t φ δφ : (Fin 2 → ℝ) → ℝ) : ℝ :=
  (∫ τ in Icc (fun _ : Fin 1 ↦ a 0) (fun _ ↦ b 0),
      let ξ : Fin 2 → ℝ := ![τ 0, b 1]
      (partialVec φ ξ 1 * partialVec t ξ 0 ^ 2 -
        partialVec φ ξ 0 * partialVec t ξ 0 * partialVec t ξ 1) * δφ ξ) -
    (∫ τ in Icc (fun _ : Fin 1 ↦ a 0) (fun _ ↦ b 0),
      let ξ : Fin 2 → ℝ := ![τ 0, a 1]
      (partialVec φ ξ 1 * partialVec t ξ 0 ^ 2 -
        partialVec φ ξ 0 * partialVec t ξ 0 * partialVec t ξ 1) * δφ ξ)

/-- **Discrepancy 9 counterexample (lines 826–827 and `eq:bndcnd1p1`, line 847)**: on
`[0, 1] × [0, 1]` at `T = 2`, `X(τ, σ) = (τ, σ)`, `φ(τ, σ) = σ`, both bulk Euler–Lagrange
operators vanish identically; yet:
1. For `δt(τ, σ) = τ`, `δφ = 0`, the exact first variation of `ℰ_BVP` is `3 / 2`, whereas the
   printed temporal boundary term on line 826 evaluates to `2` (`3 / 2 ≠ 2`).
2. For `δt = 0`, `δφ(τ, σ) = σ`, the exact first variation of `ℰ_BVP` is `1 / 2`, whereas the
   printed spatial boundary term on lines 827 and 847 evaluates to `1` (`1 / 2 ≠ 1`). -/
theorem printed1p1Boundary_discrepancy_witness :
    let G := minkowskiMetric 1 1
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ξ
    let t : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 0
    let φ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 1
    let δX : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ 0, 0]
    let δφ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 1
    (∀ ξ : Fin 2 → ℝ,
        (∀ μ : Fin 2, elOperatorX G 2 (fun _ ↦ 0) X φ ξ μ = 0) ∧
          elOperatorφ G 2 (fun _ ↦ 0) X φ ξ = 0) ∧
      HasDerivAt (fun ε : ℝ ↦ novelSquaredBVPAction G 2 (fun _ ↦ 0) a b
        (fun ξ ↦ X ξ + ε • δX ξ) φ) (3 / 2) 0 ∧
      printed1p1TemporalBndT a b t φ t = 2 ∧
      (3 / 2 : ℝ) ≠ 2 ∧
      HasDerivAt (fun ε : ℝ ↦ novelSquaredBVPAction G 2 (fun _ ↦ 0) a b
        X (fun ξ ↦ φ ξ + ε • δφ ξ)) (1 / 2) 0 ∧
      printed1p1SpatialBndPhi a b t φ δφ = 1 ∧
      (1 / 2 : ℝ) ≠ 1 := by
  intro G a b X t φ δX δφ
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hbulk : ∀ ξ : Fin 2 → ℝ,
      (∀ μ : Fin 2, elOperatorX G 2 (fun _ ↦ 0) X φ ξ μ = 0) ∧
        elOperatorφ G 2 (fun _ ↦ 0) X φ ξ = 0 := fun ξ ↦ by
    have hconstX : ∀ μ k, (fun ζ : Fin 2 → ℝ ↦ bvpMomentumX G 2 (fun _ ↦ 0) X φ ζ μ k) =
        fun _ ↦ bvpMomentumX G 2 (fun _ ↦ 0) X φ 0 μ k := fun μ k ↦
      funext fun ζ ↦ by
        dsimp only [X, φ]
        simp only [bvpMomentumX_apply, novelSquaredBVPJDeriv_apply, jacobianMatrix_id,
          partialVec_coord 1]
    have hconstφ : ∀ k, (fun ζ : Fin 2 → ℝ ↦ bvpMomentumφ G 2 X φ ζ k) =
        fun _ ↦ bvpMomentumφ G 2 X φ 0 k := fun k ↦
      funext fun ζ ↦ by
        dsimp only [X, φ]
        simp only [bvpMomentumφ_apply, jacobianMatrix_id, partialVec_coord 1]
    constructor
    · intro μ
      rw [elOperatorX_def]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [hconstX μ k, (hasFDerivAt_const _ ξ).fderiv]; rfl
    · rw [elOperatorφ_def, bvpForceφ_apply]
      have hsum : ∑ k : Fin 2, fderiv ℝ (fun ζ : Fin 2 → ℝ ↦ bvpMomentumφ G 2 X φ ζ k) ξ
          (Pi.single k 1) = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rw [hconstφ k, (hasFDerivAt_const _ ξ).fderiv]; rfl
      rw [hsum]; simp
  have ht_act : (fun ε : ℝ ↦ novelSquaredBVPAction G 2 (fun _ ↦ 0) a b
      (fun ξ ↦ X ξ + ε • δX ξ) φ) = fun ε : ℝ ↦ (3 / 4) * (1 + ε) ^ 2 := by
    ext ε; rw [novelSquaredBVPAction_def]
    have hJ : ∀ ξ : Fin 2 → ℝ, jacobianMatrix (fun ζ ↦ X ζ + ε • δX ζ) ξ =
        mat2 (1 + ε) 0 0 1 := fun ξ ↦ by
      have hfull : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ X ζ + ε • δX ζ)
          (ContinuousLinearMap.pi fun μ : Fin 2 ↦
            match μ with | 0 => (1 + ε) • p0 | 1 => p1) ξ := by
        rw [hasFDerivAt_pi]; intro μ; fin_cases μ
        · exact (p0.hasFDerivAt.const_mul (1 + ε)).congr_of_eventuallyEq
            (Eventually.of_forall fun ζ ↦ by simp [X, δX, p0]; ring)
        · exact p1.hasFDerivAt.congr_of_eventuallyEq
            (Eventually.of_forall fun ζ ↦ by simp [X, δX, p1])
      ext μ k; rw [jacobianMatrix_apply, hfull.fderiv]
      fin_cases μ <;> fin_cases k <;> simp [p0, p1]
    have hpt : ∀ ξ : Fin 2 → ℝ,
        novelSquaredBVPLagrangian G 2 (fun _ ↦ 0) (jacobianMatrix (fun ζ ↦ X ζ + ε • δX ζ) ξ)
            (φ ξ) (partialVec φ ξ) = (3 / 4) * (1 + ε) ^ 2 := fun ξ ↦ by
      have hp : partialVec φ ξ = ![0, 1] := by rw [partialVec_coord 1]; ext k; fin_cases k <;> simp
      rw [hJ ξ, hp, novelSquaredBVPLagrangian_1p1_wave_trivialX]; ring
    simp_rw [hpt]; exact setIntegral_Icc_box01_const _
  have hφ_act : (fun ε : ℝ ↦ novelSquaredBVPAction G 2 (fun _ ↦ 0) a b
      X (fun ξ ↦ φ ξ + ε • δφ ξ)) = fun ε : ℝ ↦ 1 / 2 + (1 / 4) * (1 + ε) ^ 2 := by
    ext ε; rw [novelSquaredBVPAction_def]
    have hpt : ∀ ξ : Fin 2 → ℝ,
        novelSquaredBVPLagrangian G 2 (fun _ ↦ 0) (jacobianMatrix X ξ)
            (φ ξ + ε • δφ ξ) (partialVec (fun ζ ↦ φ ζ + ε • δφ ζ) ξ) =
          1 / 2 + (1 / 4) * (1 + ε) ^ 2 := fun ξ ↦ by
      have hJ : jacobianMatrix X ξ = mat2 1 0 0 1 := by rw [jacobianMatrix_id, mat2_one]
      have hp : partialVec (fun ζ : Fin 2 → ℝ ↦ φ ζ + ε • δφ ζ) ξ = ![0, 1 + ε] := by
        have hlin : (fun ζ : Fin 2 → ℝ ↦ φ ζ + ε • δφ ζ) = (1 + ε) • φ := by
          ext ζ; simp [φ, δφ]; ring
        have hdiff : DifferentiableAt ℝ φ ξ := p1.differentiableAt
        rw [hlin, partialVec_smul (1 + ε) hdiff, partialVec_coord 1]; ext k; fin_cases k <;> simp
      rw [hJ, hp, novelSquaredBVPLagrangian_1p1_wave_trivialX]; ring
    simp_rw [hpt]; exact setIntegral_Icc_box01_const _
  have hpr_t : printed1p1TemporalBndT a b t φ t = 2 := by
    dsimp only [printed1p1TemporalBndT]
    have ht0 : ∀ ξ : Fin 2 → ℝ, partialVec t ξ = Pi.single 0 1 := partialVec_coord 0
    have hφ0 : ∀ ξ : Fin 2 → ℝ, partialVec φ ξ = Pi.single 1 1 := partialVec_coord 1
    simp_rw [ht0, hφ0]
    simp only [Pi.single_eq_same, Pi.single_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, t, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; exact volume_real_Icc_unit
  have hpr_φ : printed1p1SpatialBndPhi a b t φ δφ = 1 := by
    dsimp only [printed1p1SpatialBndPhi]
    have ht0 : ∀ ξ : Fin 2 → ℝ, partialVec t ξ = Pi.single 0 1 := partialVec_coord 0
    have hφ0 : ∀ ξ : Fin 2 → ℝ, partialVec φ ξ = Pi.single 1 1 := partialVec_coord 1
    simp_rw [ht0, hφ0]
    simp only [Pi.single_eq_same, Pi.single_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, δφ, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; exact volume_real_Icc_unit
  refine ⟨hbulk, ?_, hpr_t, by norm_num, ?_, hpr_φ, by norm_num⟩
  · rw [ht_act]; exact (hasDerivAt_one_add_sq.const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
  · rw [hφ_act]
    exact ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
      (hasDerivAt_one_add_sq.const_mul (1 / 4 : ℝ))).congr_deriv (by ring)

end Discrepancy9

end Papers.arxiv_2404_18676
