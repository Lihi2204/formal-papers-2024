module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.AnalyticBigOExt
public import Papers.arxiv_2401_14689.CubicBeta2
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.EntanglementFormulas
public import Papers.arxiv_2401_14689.InstabilityCriteria
public import Papers.arxiv_2401_14689.KatoReduction
public import Papers.arxiv_2401_14689.KatoSymmetries
public import Papers.arxiv_2401_14689.QuadraticAndCubicCoeffs
public import Papers.arxiv_2401_14689.ReducedOperatorExpansion

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2401_14689.BivariateTaylor
import Papers.arxiv_2401_14689.InstabilityIsola
import Papers.arxiv_2401_14689.QuarticBeta3
import Papers.arxiv_2401_14689.QuarticBeta3EvalHelpers
import Papers.arxiv_2401_14689.QuarticBeta3EvalPart1
import Papers.arxiv_2401_14689.QuarticBeta3EvalPart2
import Papers.arxiv_2401_14689.UnperturbedSpectrum

/-!
# Reduced Matrix-Entry Expansions (`expbT`), Assumption H Instance, and Theorem 1.4

Section 5 and Section 1 (`\label{expbT}`, `\label{abc}`, `\label{TCabc}`, `\label{thm:expansion}`,
`\label{final.mat}`, `PD7.tex` L703–720, L1862–1946) of Berti–Maspero–Ventura
(*"First isola of modulational instability of Stokes waves in deep water"*, `arXiv:2401.14689`):

1. Exact quartic off-diagonal coefficient `β₃ = -39 √3 / 512` (`beta3Val`).
2. Proposition 5.1 (`prop_expbT`, `\label{expbT}`): bivariate Taylor expansions of `α(1/4 + δ, ε)`,
   `β(1/4 + δ, ε)`, and `γ(1/4 + δ, ε)` around `(1/4, 0)`, vanishing of all eight odd-`ε`
   coefficients (`\label{zerocoeff}`), and exact values of `α₁, γ₁, α₂, β₁, β₂, β₃, γ₂`.
3. Concrete `InstabilityAssumptionH` package `stokesAssumptionH` for any `StokesWaveFamily`
   satisfying `HasStokesExpansion`, together with order-`ε⁴` refinements for `μ₀(ε)` and
   `S(μ₀(ε), ε)` resulting from odd-`ε` jet vanishing.
4. **Theorem 1.4 (`thm_expansion`, `\label{thm:expansion}`)**: explicit `2 × 2` matrix
   representation `\label{final.mat}` of `L_{μ,ε}|_{V_{μ,ε}}` with sharp remainders
   `r₁(ε³, δ ε², δ²)`, `r₂(ε⁵, δ ε⁴, δ² ε², δ⁴ ε)`, and `r₃(ε³, δ ε², δ²)`.

## Formalization notes

* Erratum 3 (`PD7.tex` L1913–1915, `\label{TCabc}` in Proposition 5.1): the right-hand sides of
  `i β₂ δ ε² := (𝔅_{1,2} f₀⁻, f₂⁺) = -(1 / (2 √3)) δ ε²` and
  `i β₃ ε⁴ := (𝔅_{0,4} f₀⁻, f₂⁺) = -(39 √3 / 512) ε⁴` omit the imaginary unit `i`
  (whereas `PD7.tex` L2195 and L2543 correctly obtain `-i / (2 √3) δ ε²` and
  `-(39 √3 / 512) i ε⁴`, so the real coefficients are `β₂ = -1 / (2 √3)` and
  `β₃ = -39 √3 / 512`). Both the sharp evaluations and machine-checked refutations of the literal
  real-RHS equalities are proved below (`sesqForm_kBJetOp_one_two_ne_real_rhs`,
  `sesqForm_kBJetOp_zero_four_ne_real_rhs`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set Topology
open scoped Topology ComplexConjugate

/-! ### 1. Quartic off-diagonal coefficient `β₃ = -39 √3 / 512` and Erratum 3 refutations -/

/-- Exact quartic off-diagonal matrix-entry coefficient `β₃ = -39 √3 / 512` (`PD7.tex` L1915). -/
def beta3Val : ℝ := -39 * Real.sqrt 3 / 512

theorem beta3Val_def : beta3Val = -39 * Real.sqrt 3 / 512 := by rfl

theorem sesqForm_kBJetOp_zero_four_offdiag {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 4 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) = I * (beta3Val : ℂ) := by
  rw [sesqForm_kBJetOp_zero_four_offdiag_eq hr, beta3Part1Sum_val hr, beta3Part2Sum_eq hr,
    beta3Val_def]
  push_cast
  ring

theorem sesqForm_kBJetOp_zero_four_offdiag_re {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    (-I * sesqForm (kBJetOp 2 r 0 4 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4)))).re = beta3Val := by
  rw [sesqForm_kBJetOp_zero_four_offdiag hr]
  have h1 : -I * (I * (beta3Val : ℂ)) = (beta3Val : ℂ) := by
    rw [← mul_assoc]; simp
  rw [h1, Complex.ofReal_re]

theorem kBJetOp_r0Default_zero_four :
    sesqForm (kBJetOp 2 r0Default 0 4 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = I * (beta3Val : ℂ) ∧
    (-I * sesqForm (kBJetOp 2 r0Default 0 4 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4)))).re = beta3Val :=
  ⟨sesqForm_kBJetOp_zero_four_offdiag isSeparatingRadius_r0Default,
    sesqForm_kBJetOp_zero_four_offdiag_re isSeparatingRadius_r0Default⟩

/-- Refutation of the literal real-valued RHS in `PD7.tex` L1913 (`Erratum 3`):
`(𝔅_{1,2} f₀⁻, f₂⁺)` equals `-i / (2 √3)`, not the nonzero real number `-1 / (2 √3)`. -/
theorem sesqForm_kBJetOp_one_two_ne_real_rhs {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 1 2 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) ≠ ((-1 / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
  rw [sesqForm_kBJetOp_one_two_offdiag hr, beta2Val_def]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.ofReal_im,
    sub_zero, Complex.ofReal_re] at hre
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hne : (-1 / (2 * Real.sqrt 3) : ℝ) ≠ 0 := div_ne_zero (by norm_num) (by positivity)
  exact hne hre.symm

/-- Refutation of the literal real-valued RHS in `PD7.tex` L1914–1915 (`Erratum 3`):
`(𝔅_{0,4} f₀⁻, f₂⁺)` equals `-(39 √3 / 512) i`, not the nonzero real number `-39 √3 / 512`. -/
theorem sesqForm_kBJetOp_zero_four_ne_real_rhs {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    sesqForm (kBJetOp 2 r 0 4 (inclYX (fEig 0 .neg (1 / 4))))
      (inclYX (fEig 2 .pos (1 / 4))) ≠ ((-39 * Real.sqrt 3 / 512 : ℝ) : ℂ) := by
  rw [sesqForm_kBJetOp_zero_four_offdiag hr, beta3Val_def]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.ofReal_im,
    sub_zero, Complex.ofReal_re] at hre
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hne : (-39 * Real.sqrt 3 / 512 : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hs3.ne') (by norm_num)
  exact hne hre.symm

/-! ### 2. Bivariate Taylor extraction for `tAlpha`, `tBeta`, and `tGamma` -/

private def diagReCLM (u : XSpace) : (XSpace →L[ℂ] XSpace) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((sesqFormBL.flip u).comp ((ContinuousLinearMap.apply ℂ XSpace u).restrictScalars ℝ))

@[simp] private theorem diagReCLM_apply (u : XSpace) (T : XSpace →L[ℂ] XSpace) :
    diagReCLM u T = (sesqForm (T u) u).re := by
  simp [diagReCLM]

private def offdiagReCLM (u v : XSpace) : (XSpace →L[ℂ] XSpace) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((ContinuousLinearMap.mul ℂ ℂ (-I)).restrictScalars ℝ).comp
      ((sesqFormBL.flip v).comp ((ContinuousLinearMap.apply ℂ XSpace u).restrictScalars ℝ)))

@[simp] private theorem offdiagReCLM_apply (u v : XSpace) (T : XSpace →L[ℂ] XSpace) :
    offdiagReCLM u v T = (-I * sesqForm (T u) v).re := by
  simp [offdiagReCLM]

private def alphaJetCoeff (i n : ℕ) : ℝ :=
  diagReCLM (inclYX (fEig 2 .pos (1 / 4))) (kBJetOp 2 r0Default i n)

private def betaJetCoeff (i n : ℕ) : ℝ :=
  offdiagReCLM (inclYX (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4)))
    (kBJetOp 2 r0Default i n)

private def gammaJetCoeff (i n : ℕ) : ℝ :=
  diagReCLM (inclYX (fEig 0 .neg (1 / 4))) (kBJetOp 2 r0Default i n)

private theorem alphaJetCoeff_odd (i : ℕ) {n : ℕ} (hn : Odd n) : alphaJetCoeff i n = 0 := by
  simp only [alphaJetCoeff, diagReCLM_apply]
  rw [sesqForm_kBJetOp_eq_zero_of_odd isSeparatingRadius_r0Default i hn (by decide) (by decide)
    .pos .pos, Complex.zero_re]

private theorem betaJetCoeff_odd (i : ℕ) {n : ℕ} (hn : Odd n) : betaJetCoeff i n = 0 := by
  simp only [betaJetCoeff, offdiagReCLM_apply]
  rw [sesqForm_kBJetOp_eq_zero_of_odd isSeparatingRadius_r0Default i hn (by decide) (by decide)
    .neg .pos, mul_zero, Complex.zero_re]

private theorem gammaJetCoeff_odd (i : ℕ) {n : ℕ} (hn : Odd n) : gammaJetCoeff i n = 0 := by
  simp only [gammaJetCoeff, diagReCLM_apply]
  rw [sesqForm_kBJetOp_eq_zero_of_odd isSeparatingRadius_r0Default i hn (by decide) (by decide)
    .neg .neg, Complex.zero_re]

private theorem alphaJetCoeff_vals :
    alphaJetCoeff 1 0 = alpha1Val ∧ alphaJetCoeff 0 2 = alpha2Val := by
  refine ⟨?_, ?_⟩
  · simp only [alphaJetCoeff, diagReCLM_apply]
    rw [sesqForm_kBJetOp_one_zero_pos isSeparatingRadius_r0Default, Complex.ofReal_re]
  · simp only [alphaJetCoeff, diagReCLM_apply]
    rw [sesqForm_kBJetOp_zero_two_pos isSeparatingRadius_r0Default, Complex.ofReal_re]

private theorem betaJetCoeff_vals :
    betaJetCoeff 1 0 = 0 ∧ betaJetCoeff 0 2 = beta1Val ∧
      betaJetCoeff 1 2 = beta2Val ∧ betaJetCoeff 0 4 = beta3Val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [betaJetCoeff, offdiagReCLM_apply]
    rw [sesqForm_kBJetOp_one_zero_offdiag isSeparatingRadius_r0Default, mul_zero, Complex.zero_re]
  · simp only [betaJetCoeff, offdiagReCLM_apply]
    exact sesqForm_kBJetOp_zero_two_offdiag_re isSeparatingRadius_r0Default
  · simp only [betaJetCoeff, offdiagReCLM_apply]
    exact sesqForm_kBJetOp_one_two_offdiag_re isSeparatingRadius_r0Default
  · simp only [betaJetCoeff, offdiagReCLM_apply]
    exact sesqForm_kBJetOp_zero_four_offdiag_re isSeparatingRadius_r0Default

private theorem gammaJetCoeff_vals :
    gammaJetCoeff 1 0 = gamma1Val ∧ gammaJetCoeff 0 2 = gamma2Val := by
  refine ⟨?_, ?_⟩
  · simp only [gammaJetCoeff, diagReCLM_apply]
    rw [sesqForm_kBJetOp_one_zero_neg isSeparatingRadius_r0Default, Complex.ofReal_re]
  · simp only [gammaJetCoeff, diagReCLM_apply]
    rw [sesqForm_kBJetOp_zero_two_neg isSeparatingRadius_r0Default, Complex.ofReal_re]

private theorem kB2_sub_sum_of_le (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    {N : ℕ} (hN : N ≤ 5) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ kB2 S q - ∑ k ∈ Finset.range N, kBDegOp 2 r0Default k q.1 q.2)
      (Finset.antidiagonal N).toList := by
  have hmain := (kB2_sub_sum_kBDegOp_isAnalyticBigO S hS).mono_deg fun mn hmn ↦
    hN.trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge
  have htail : IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.Ico N 5, kBDegOp 2 r0Default k q.1 q.2)
      (Finset.antidiagonal N).toList := by
    refine IsAnalyticBigO.sum (Finset.Ico N 5) fun k hk ↦ ?_
    have hkN : N ≤ k := (Finset.mem_Ico.1 hk).1
    have hdeg : IsAnalyticBigO (fun q : ℝ × ℝ ↦ kBDegOp 2 r0Default k q.1 q.2)
        (Finset.antidiagonal k).toList := by
      have hfn : (fun q : ℝ × ℝ ↦ kBDegOp 2 r0Default k q.1 q.2) =
          fun q ↦ ∑ ij ∈ Finset.antidiagonal k,
            ((q.1 ^ ij.1 * q.2 ^ ij.2 : ℝ) : ℂ) • kBJetOp 2 r0Default ij.1 ij.2 := by
        funext q; exact kBDegOp_def 2 r0Default k q.1 q.2
      rw [hfn]
      refine IsAnalyticBigO.sum (Finset.antidiagonal k) fun ij hij ↦ ?_
      refine ((IsAnalyticBigO.monomial_smul ij.1 ij.2
        (kBJetOp 2 r0Default ij.1 ij.2)).congr
        (.of_forall fun q ↦ by dsimp only; rw [Complex.coe_smul])).mono_deg fun mn hmn ↦ ?_
      rw [List.mem_singleton.1 hmn]
      exact (Finset.mem_antidiagonal.1 hij).ge
    exact hdeg.mono_deg fun mn hmn ↦
      hkN.trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge
  refine (hmain.add htail).congr (.of_forall fun q ↦ ?_)
  dsimp only
  have hsplit : Finset.range 5 = Finset.range N ∪ Finset.Ico N 5 := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hN]
  rw [hsplit, Finset.sum_union
    (by simpa [Nat.Ico_zero_eq_range] using Finset.Ico_disjoint_Ico_consecutive 0 N 5)]
  abel

private theorem kIdx_two' : kIdx 2 = 0 := by rw [kIdx_def]; decide

private theorem kPrimeIdx_two' : kPrimeIdx 2 = 2 := by rw [kPrimeIdx_def, kIdx_def]; decide

private theorem tAlpha_taylor_of_le (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    {N : ℕ} (hN : N ≤ 5) :
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tAlpha S 2 r0Default (1 / 4 + p.1) p.2 -
        ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
          p.1 ^ ij.1 * p.2 ^ ij.2 * alphaJetCoeff ij.1 ij.2)
      (Finset.antidiagonal N).toList := by
  let L := diagReCLM (inclYX (fEig 2 .pos (1 / 4)))
  refine ((kB2_sub_sum_of_le S hS hN).clm_apply L).congr ?_
  filter_upwards [kB2_eventuallyEq_kB S] with p hp
  have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
  rw [map_sub, map_sum]
  have hL0 : L (kB2 S p) = tAlpha S 2 r0Default (1 / 4 + p.1) p.2 := by
    dsimp only [L]; rw [diagReCLM_apply, hp, tAlpha_def, kPrimeIdx_two', hm2]
  rw [hL0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kBDegOp_def, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Complex.coe_smul, L.map_smul, smul_eq_mul]
  rfl

private theorem tBeta_taylor_of_le (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    {N : ℕ} (hN : N ≤ 5) :
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tBeta S 2 r0Default (1 / 4 + p.1) p.2 -
        ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
          p.1 ^ ij.1 * p.2 ^ ij.2 * betaJetCoeff ij.1 ij.2)
      (Finset.antidiagonal N).toList := by
  let L := offdiagReCLM (inclYX (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4)))
  refine ((kB2_sub_sum_of_le S hS hN).clm_apply L).congr ?_
  filter_upwards [kB2_eventuallyEq_kB S] with p hp
  have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
  rw [map_sub, map_sum]
  have hL0 : L (kB2 S p) = tBeta S 2 r0Default (1 / 4 + p.1) p.2 := by
    dsimp only [L]; rw [offdiagReCLM_apply, hp, tBeta_def, kIdx_two', kPrimeIdx_two', hm2]
  rw [hL0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kBDegOp_def, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Complex.coe_smul, L.map_smul, smul_eq_mul]
  rfl

private theorem tGamma_taylor_of_le (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    {N : ℕ} (hN : N ≤ 5) :
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tGamma S 2 r0Default (1 / 4 + p.1) p.2 -
        ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
          p.1 ^ ij.1 * p.2 ^ ij.2 * gammaJetCoeff ij.1 ij.2)
      (Finset.antidiagonal N).toList := by
  let L := diagReCLM (inclYX (fEig 0 .neg (1 / 4)))
  refine ((kB2_sub_sum_of_le S hS hN).clm_apply L).congr ?_
  filter_upwards [kB2_eventuallyEq_kB S] with p hp
  have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
  rw [map_sub, map_sum]
  have hL0 : L (kB2 S p) = tGamma S 2 r0Default (1 / 4 + p.1) p.2 := by
    dsimp only [L]; rw [diagReCLM_apply, hp, tGamma_def, kIdx_two', hm2]
  rw [hL0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kBDegOp_def, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Complex.coe_smul, L.map_smul, smul_eq_mul]
  rfl

private theorem analyticAt_tEntries_quarter (S : StokesWaveFamily) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tAlpha S 2 r0Default p.1 p.2) (1 / 4, 0) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tBeta S 2 r0Default p.1 p.2) (1 / 4, 0) ∧
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tGamma S 2 r0Default p.1 p.2) (1 / 4, 0) := by
  obtain ⟨_, _, haα, haβ, haγ, _, _, _, _⟩ :=
    katoReduction_analytic_even S (p := 2) (by decide) (by decide) isSpectralGapRadius_r0Default
  have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
  rw [hm2] at haα haβ haγ
  exact ⟨haα, haβ, haγ⟩

private theorem tBeta_sharp_expansion (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tBeta S 2 r0Default (1 / 4 + p.1) p.2 -
        (beta2Val * p.1 * p.2 ^ 2 + beta3Val * p.2 ^ 4))
      [(0, 5), (1, 4), (2, 2), (4, 1)] := by
  have hf_exp := tBeta_taylor_of_le S hS (N := 5) (by decide)
  obtain ⟨δb, hδb, hb0⟩ := bmuzero S (p := 2) (by decide) isSpectralGapRadius_r0Default
  have hf0 : ∀ᶠ δ : ℝ in 𝓝 0, tBeta S 2 r0Default (1 / 4 + δ) 0 = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδb] with δ hδ
    have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
    refine (hb0 (1 / 4 + δ) ?_).1
    rw [hm2, add_sub_cancel_left]
    simpa [Real.dist_eq] using hδ
  have hsum_fst (δ : ℝ) : ∑ k ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal k,
      δ ^ ij.1 * (0 : ℝ) ^ ij.2 * betaJetCoeff ij.1 ij.2 =
      ∑ k ∈ Finset.range 5, δ ^ k * betaJetCoeff k 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ δ ^ i * (0 : ℝ) ^ j * betaJetCoeff i j), Finset.sum_range_succ]
    have hz : ∑ i ∈ Finset.range k, δ ^ i * (0 : ℝ) ^ (k - i) * betaJetCoeff i (k - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hik : i < k := Finset.mem_range.1 hi
        rw [zero_pow (by omega), mul_zero, zero_mul]
    simp [hz]
  have h01 : IsAnalyticBigO1
      (fun δ : ℝ ↦ ∑ k ∈ Finset.range 5, δ ^ k • (-betaJetCoeff k 0)) 5 := by
    have hfst := hf_exp.comp_fst_zero (m := 5) fun mn hmn _hnz ↦ by
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn); omega
    refine hfst.congr ?_
    filter_upwards [hf0] with δ hδ
    simp only [hδ, zero_sub, hsum_fst, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  have hck0 : ∀ k < 5, betaJetCoeff k 0 = 0 := by
    intro k hk
    let poly : ℝ → ℝ := fun δ ↦ ∑ j ∈ Finset.range 5, δ ^ j * (-betaJetCoeff j 0)
    have h01' : IsAnalyticBigO1 poly 5 :=
      h01.congr (.of_forall fun δ ↦ by dsimp only [poly]; simp only [smul_eq_mul])
    have hiter := h01'.iteratedDeriv_eq_zero hk
    have hexp := IsAnalyticBigO1.of_analyticAt_sub_sum
      (by dsimp [poly]; fun_prop : AnalyticAt ℝ poly 0) 5
    have hdiff_p : IsAnalyticBigO
        (fun p : ℝ × ℝ ↦ ∑ j ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal j,
          (p.1 ^ ij.1 * p.2 ^ ij.2) •
            (if ij.2 = 0 then (-betaJetCoeff ij.1 0) -
              iteratedDeriv ij.1 poly 0 / (ij.1.factorial : ℝ) else 0))
        (Finset.antidiagonal 5).toList := by
      have h1d := (IsAnalyticBigO.of_isAnalyticBigO1_fst hexp).mono_monomial (M₂ :=
        (Finset.antidiagonal 5).toList) fun mn hmn ↦ by
          rw [List.mem_singleton.1 hmn]
          exact ⟨(5, 0), Finset.mem_toList.2 (Finset.mem_antidiagonal.2 rfl), le_rfl, le_rfl⟩
      refine h1d.congr (.of_forall fun p ↦ ?_)
      change (∑ j ∈ Finset.range 5, p.1 ^ j * (-betaJetCoeff j 0)) -
          (∑ j ∈ Finset.range 5, p.1 ^ j / (j.factorial : ℝ) * iteratedDeriv j poly 0) =
        ∑ j ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal j,
          (p.1 ^ ij.1 * p.2 ^ ij.2) •
            (if ij.2 = 0 then (-betaJetCoeff ij.1 0) -
              iteratedDeriv ij.1 poly 0 / (ij.1.factorial : ℝ) else 0)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (j, 0)]
      · simp only [pow_zero, mul_one, ↓reduceIte, smul_eq_mul]
        ring
      · intro ij hij hne
        have hij2 : ij.2 ≠ 0 := by
          have := Finset.mem_antidiagonal.1 hij
          intro h0; apply hne; ext <;> omega
        simp [hij2]
      · intro h
        exact (h (Finset.mem_antidiagonal.2 (Nat.add_zero j))).elim
    have hz0 := IsAnalyticBigO.poly_coeff_eq_zero 5
      (fun a b ↦ if b = 0 then -betaJetCoeff a 0 -
        iteratedDeriv a poly 0 / (a.factorial : ℝ) else 0)
      (fun mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge) hdiff_p k 0
      (by omega)
    simp only [↓reduceIte, sub_eq_zero] at hz0
    rw [hiter, zero_div] at hz0
    exact neg_eq_zero.1 hz0
  obtain ⟨_, hb02, hb12, hb04⟩ := betaJetCoeff_vals
  rw [beta1Val_def] at hb02
  have hpoly (p : ℝ × ℝ) : ∑ k ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal k,
      p.1 ^ ij.1 * p.2 ^ ij.2 * betaJetCoeff ij.1 ij.2 =
      (beta2Val * p.1 * p.2 ^ 2 + beta3Val * p.2 ^ 4) +
        betaJetCoeff 2 2 * p.1 ^ 2 * p.2 ^ 2 := by
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    have h4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4]
    simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (0, 1) ∉ {(1, 0)}),
      Finset.sum_insert (by decide : (0, 2) ∉ {(1, 1), (2, 0)}),
      Finset.sum_insert (by decide : (1, 1) ∉ {(2, 0)}),
      Finset.sum_insert (by decide : (0, 3) ∉ {(1, 2), (2, 1), (3, 0)}),
      Finset.sum_insert (by decide : (1, 2) ∉ {(2, 1), (3, 0)}),
      Finset.sum_insert (by decide : (2, 1) ∉ {(3, 0)}),
      Finset.sum_insert (by decide : (0, 4) ∉ {(1, 3), (2, 2), (3, 1), (4, 0)}),
      Finset.sum_insert (by decide : (1, 3) ∉ {(2, 2), (3, 1), (4, 0)}),
      Finset.sum_insert (by decide : (2, 2) ∉ {(3, 1), (4, 0)}),
      Finset.sum_insert (by decide : (3, 1) ∉ {(4, 0)})]
    rw [hck0 0 (by decide), hck0 1 (by decide), hck0 2 (by decide), hck0 3 (by decide),
      hck0 4 (by decide), betaJetCoeff_odd 0 (n := 1) (by decide),
      betaJetCoeff_odd 1 (n := 1) (by decide), betaJetCoeff_odd 2 (n := 1) (by decide),
      betaJetCoeff_odd 3 (n := 1) (by decide), betaJetCoeff_odd 0 (n := 3) (by decide),
      betaJetCoeff_odd 1 (n := 3) (by decide), hb02, hb12, hb04]
    ring
  let R' : ℝ × ℝ → ℝ := fun p ↦ tBeta S 2 r0Default (1 / 4 + p.1) p.2 -
    ((beta2Val * p.1 * p.2 ^ 2 + beta3Val * p.2 ^ 4) + betaJetCoeff 2 2 * p.1 ^ 2 * p.2 ^ 2)
  have hR'5 : IsAnalyticBigO R' (Finset.antidiagonal 5).toList :=
    hf_exp.congr (.of_forall fun p ↦ by simp only [R']; rw [hpoly p])
  have hR'0 : ∀ᶠ δ : ℝ in 𝓝 0, R' (δ, 0) = 0 := by
    filter_upwards [hf0] with δ hδ; dsimp only [R']; rw [hδ]; ring
  have hR'pr : IsAnalyticBigO R' [(0, 5), (1, 4), (2, 2), (4, 1)] :=
    (hR'5.prune_snd_zero (by decide) hR'0).mono_monomial fun mn hmn ↦ by
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hmn
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hab)
      rcases (by omega : ab.1 = 0 ∨ ab.1 = 1 ∨ ab.1 = 2 ∨ ab.1 = 3 ∨ ab.1 = 4) with
        h | h | h | h | h
      · exact ⟨(0, 5), by simp, by omega, by omega⟩
      · exact ⟨(1, 4), by simp, by omega, by omega⟩
      · exact ⟨(2, 2), by simp, by omega, by omega⟩
      · exact ⟨(2, 2), by simp, by omega, by omega⟩
      · exact ⟨(4, 1), by simp, by omega, by omega⟩
  have h22 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ betaJetCoeff 2 2 * p.1 ^ 2 * p.2 ^ 2)
      [(0, 5), (1, 4), (2, 2), (4, 1)] :=
    ((IsAnalyticBigO.monomial_smul 2 2 (betaJetCoeff 2 2)).congr
      (.of_forall fun p ↦ by simp [smul_eq_mul]; ring)).mono_monomial fun mn hmn ↦ by
        rw [List.mem_singleton.1 hmn]; exact ⟨(2, 2), by simp, le_rfl, le_rfl⟩
  exact (hR'pr.add h22).congr (.of_forall fun p ↦ by dsimp [R']; ring)

/-- **Proposition 5.1 (`\label{expbT}`, `\label{abc}`, `\label{TCabc}`, `PD7.tex` L1862–1925)**:
Expansion of the entries `α(1/4 + δ, ε), β(1/4 + δ, ε), γ(1/4 + δ, ε)` of the `2 × 2` Hermitian
matrix `B̃(μ, ε)` at `(1/4 + δ, ε)`, together with unperturbed `ε = 0` values, vanishing of all
eight odd-`ε` coefficients (`\label{zerocoeff}`), and the repaired values of `\label{TCabc}`. -/
theorem prop_expbT (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tAlpha S 2 r0Default (1 / 4 + p.1) p.2 -
        (tAlpha S 2 r0Default (1 / 4 + p.1) 0 + alpha2Val * p.2 ^ 2))
      [(0, 3), (1, 2), (2, 1)] ∧
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tBeta S 2 r0Default (1 / 4 + p.1) p.2 -
        (beta2Val * p.1 * p.2 ^ 2 + beta3Val * p.2 ^ 4))
      [(0, 5), (1, 3), (2, 2), (3, 1)] ∧
    IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tGamma S 2 r0Default (1 / 4 + p.1) p.2 -
        (tGamma S 2 r0Default (1 / 4 + p.1) 0 + gamma2Val * p.2 ^ 2))
      [(0, 3), (1, 2), (2, 1)] ∧
    (∃ δ₀ > (0 : ℝ), ∀ μ : ℝ, |μ - 1 / 4| < δ₀ →
      tBeta S 2 r0Default μ 0 = 0 ∧
      tAlpha S 2 r0Default μ 0 = -omegaVal 2 .pos μ ∧
      tGamma S 2 r0Default μ 0 = omegaVal 0 .neg μ) ∧
    (sesqForm (kBJetOp 2 r0Default 0 1 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 1 1 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 0 1 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 1 1 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 2 1 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 0 3 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 0 1 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 1 1 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) = 0) ∧
    (sesqForm (kBJetOp 2 r0Default 0 2 (inclYX (fEig 2 .pos (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = (9 / 8 : ℂ) ∧
      sesqForm (kBJetOp 2 r0Default 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 0 .neg (1 / 4))) = (1 / 16 : ℂ) ∧
      sesqForm (kBJetOp 2 r0Default 0 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = 0 ∧
      sesqForm (kBJetOp 2 r0Default 1 2 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = I * (-1 / (2 * (Real.sqrt 3 : ℂ))) ∧
      sesqForm (kBJetOp 2 r0Default 0 4 (inclYX (fEig 0 .neg (1 / 4))))
        (inclYX (fEig 2 .pos (1 / 4))) = I * (-39 * (Real.sqrt 3 : ℂ) / 512)) := by
  obtain ⟨haα0, _, haγ0⟩ := analyticAt_tEntries_quarter S
  have hsh : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (1 / 4 + p.1, p.2)) 0 :=
    (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have haα : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tAlpha S 2 r0Default (1 / 4 + p.1) p.2) 0 :=
    haα0.comp_of_eq hsh (by simp)
  have haγ : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tGamma S 2 r0Default (1 / 4 + p.1) p.2) 0 :=
    haγ0.comp_of_eq hsh (by simp)
  have hexpa := IsAnalyticBigO.expac_prune haα alphaJetCoeff
    (tAlpha_taylor_of_le S hS (N := 3) (by decide))
    (alphaJetCoeff_odd 0 (by decide)) (alphaJetCoeff_odd 1 (by decide))
  have hexpc := IsAnalyticBigO.expac_prune haγ gammaJetCoeff
    (tGamma_taylor_of_le S hS (N := 3) (by decide))
    (gammaJetCoeff_odd 0 (by decide)) (gammaJetCoeff_odd 1 (by decide))
  rw [alphaJetCoeff_vals.2] at hexpa
  rw [gammaJetCoeff_vals.2] at hexpc
  have hexpb : IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ tBeta S 2 r0Default (1 / 4 + p.1) p.2 -
        (beta2Val * p.1 * p.2 ^ 2 + beta3Val * p.2 ^ 4))
      [(0, 5), (1, 3), (2, 2), (3, 1)] :=
    (tBeta_sharp_expansion S hS).mono_monomial fun mn hmn ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
      rcases hmn with rfl | rfl | rfl | rfl
      · exact ⟨(0, 5), by simp, le_rfl, le_rfl⟩
      · exact ⟨(1, 3), by simp, le_rfl, by decide⟩
      · exact ⟨(2, 2), by simp, le_rfl, le_rfl⟩
      · exact ⟨(3, 1), by simp, by decide, le_rfl⟩
  obtain ⟨δ₀, hδ₀, hb0⟩ := bmuzero S (p := 2) (by decide) isSpectralGapRadius_r0Default
  have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
  rw [hm2, kPrimeIdx_two', kIdx_two'] at hb0
  refine ⟨hexpa, hexpb, hexpc, ⟨δ₀, hδ₀, hb0⟩, kBJetOp_zerocoeff isSeparatingRadius_r0Default,
    ?_, ?_, sesqForm_kBJetOp_zero_two_offdiag isSeparatingRadius_r0Default, ?_, ?_⟩
  · rw [sesqForm_kBJetOp_zero_two_pos isSeparatingRadius_r0Default, alpha2Val_def]; norm_num
  · rw [sesqForm_kBJetOp_zero_two_neg isSeparatingRadius_r0Default, gamma2Val_def]; norm_num
  · rw [sesqForm_kBJetOp_one_two_offdiag isSeparatingRadius_r0Default, beta2Val_def]; push_cast; rfl
  · rw [sesqForm_kBJetOp_zero_four_offdiag isSeparatingRadius_r0Default, beta3Val_def]
    push_cast; rfl

/-! ### 3. `stokesAssumptionH` and order-`ε⁴` refinements for `μ₀` and `S(μ₀(ε), ε)` -/

/-- Analytic dispersion branch `α₀(δ) = 9/4 + δ - √(9/4 + δ)` matching `ω₂⁺(1/4 + δ)` near `0`. -/
def alpha0Stokes (δ : ℝ) : ℝ := (9 / 4 + δ) - Real.sqrt (9 / 4 + δ)

theorem alpha0Stokes_def (δ : ℝ) : alpha0Stokes δ = (9 / 4 + δ) - Real.sqrt (9 / 4 + δ) := by rfl

/-- Analytic dispersion branch `γ₀(δ) = 1/4 + δ + √(1/4 + δ)` matching `ω₀⁻(1/4 + δ)` near `0`. -/
def gamma0Stokes (δ : ℝ) : ℝ := (1 / 4 + δ) + Real.sqrt (1 / 4 + δ)

theorem gamma0Stokes_def (δ : ℝ) : gamma0Stokes δ = (1 / 4 + δ) + Real.sqrt (1 / 4 + δ) := by rfl

theorem analyticAt_alpha0Stokes : AnalyticAt ℝ alpha0Stokes 0 := by
  have hlin : AnalyticAt ℝ (fun δ : ℝ ↦ 9 / 4 + δ) 0 := analyticAt_const.add analyticAt_id
  have hsq : AnalyticAt ℝ (fun δ : ℝ ↦ Real.sqrt (9 / 4 + δ)) 0 :=
    (analyticAt_sqrt_of_pos (by norm_num : (0 : ℝ) < 9 / 4)).comp_of_eq hlin (by norm_num)
  exact hlin.sub hsq

theorem analyticAt_gamma0Stokes : AnalyticAt ℝ gamma0Stokes 0 := by
  have hlin : AnalyticAt ℝ (fun δ : ℝ ↦ 1 / 4 + δ) 0 := analyticAt_const.add analyticAt_id
  have hsq : AnalyticAt ℝ (fun δ : ℝ ↦ Real.sqrt (1 / 4 + δ)) 0 :=
    (analyticAt_sqrt_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).comp_of_eq hlin (by norm_num)
  exact hlin.add hsq

theorem alpha0Stokes_exp :
    IsAnalyticBigO1 (fun δ ↦ alpha0Stokes δ - (3 / 4 - alpha1Val * δ)) 2 := by
  have h := IsAnalyticBigO1.of_analyticAt_sub_sum analyticAt_alpha0Stokes 2
  have hd : HasDerivAt alpha0Stokes (1 - 1 / (2 * Real.sqrt (9 / 4 + 0))) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ (9 / 4 : ℝ) + δ) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (9 / 4)
    have h2 : HasDerivAt (fun δ : ℝ ↦ Real.sqrt (9 / 4 + δ))
        (1 / (2 * Real.sqrt (9 / 4 + 0))) 0 :=
      HasDerivAt.sqrt h1 (by norm_num)
    exact h1.sub h2
  have hsqrt : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine h.congr (.of_forall fun δ ↦ ?_)
  dsimp only
  have hR2 : Finset.range 2 = {0, 1} := by decide
  rw [hR2, Finset.sum_pair (by decide), iteratedDeriv_zero, iteratedDeriv_one, hd.deriv]
  dsimp only [alpha0Stokes]
  rw [add_zero, hsqrt, alpha1Val_def]
  norm_num; ring

theorem gamma0Stokes_exp :
    IsAnalyticBigO1 (fun δ ↦ gamma0Stokes δ - (3 / 4 + gamma1Val * δ)) 2 := by
  have h := IsAnalyticBigO1.of_analyticAt_sub_sum analyticAt_gamma0Stokes 2
  have hd : HasDerivAt gamma0Stokes (1 + 1 / (2 * Real.sqrt (1 / 4 + 0))) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ (1 / 4 : ℝ) + δ) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (1 / 4)
    have h2 : HasDerivAt (fun δ : ℝ ↦ Real.sqrt (1 / 4 + δ))
        (1 / (2 * Real.sqrt (1 / 4 + 0))) 0 :=
      HasDerivAt.sqrt h1 (by norm_num)
    exact h1.add h2
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine h.congr (.of_forall fun δ ↦ ?_)
  dsimp only
  have hR2 : Finset.range 2 = {0, 1} := by decide
  rw [hR2, Finset.sum_pair (by decide), iteratedDeriv_zero, iteratedDeriv_one, hd.deriv]
  dsimp only [gamma0Stokes]
  rw [add_zero, hsqrt, gamma1Val_def]
  norm_num; ring

/-- Concrete `InstabilityAssumptionH` instance (`\label{H}`) for any deep-water Stokes wave family
`S` satisfying `HasStokesExpansion S`. -/
def stokesAssumptionH (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    InstabilityAssumptionH where
  α p := tAlpha S 2 r0Default p.1 p.2
  β p := tBeta S 2 r0Default p.1 p.2
  γ p := tGamma S 2 r0Default p.1 p.2
  muStar := 1 / 4
  omegaStar := 3 / 4
  α₁ := alpha1Val
  γ₁ := gamma1Val
  α₂ := alpha2Val
  β₁ := beta1Val
  β₂ := beta2Val
  β₃ := beta3Val
  γ₂ := gamma2Val
  α₀ := alpha0Stokes
  γ₀ := gamma0Stokes
  analytic_α := (analyticAt_tEntries_quarter S).1
  analytic_β := (analyticAt_tEntries_quarter S).2.1
  analytic_γ := (analyticAt_tEntries_quarter S).2.2
  analytic_α₀ := analyticAt_alpha0Stokes
  analytic_γ₀ := analyticAt_gamma0Stokes
  α₀_exp := alpha0Stokes_exp
  γ₀_exp := gamma0Stokes_exp
  expa := by
    obtain ⟨hexpa, _, _, ⟨δ₀, hδ₀, hb0⟩, _, _⟩ := prop_expbT S hS
    refine hexpa.congr ?_
    have hmin : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ‖p.1‖ < min δ₀ 1 :=
      continuous_fst.continuousAt.norm.eventually_lt continuousAt_const
        (by rw [Prod.fst_zero, norm_zero]; exact hmin)
    filter_upwards [h1] with p hp
    rw [Real.norm_eq_abs, lt_min_iff] at hp
    have hα0 := (hb0 (1 / 4 + p.1) (by rw [add_sub_cancel_left]; exact hp.1)).2.1
    have hpos : 0 ≤ (2 : ℝ) + (1 / 4 + p.1) := by linarith [abs_lt.1 hp.2]
    have hω : omegaVal 2 .pos (1 / 4 + p.1) = alpha0Stokes p.1 := by
      rw [omegaVal_def, OmegaVal_def, Sign.toReal_pos, one_mul, alpha0Stokes_def]
      push_cast
      rw [abs_of_nonneg hpos, show (2 : ℝ) + (1 / 4 + p.1) = 9 / 4 + p.1 by ring]
    rw [hα0, hω]
  expb := by
    obtain ⟨_, hexpb, _, _, _, _⟩ := prop_expbT S hS
    simpa [beta1Val_def] using hexpb
  expc := by
    obtain ⟨_, _, hexpc, ⟨δ₀, hδ₀, hb0⟩, _, _⟩ := prop_expbT S hS
    refine hexpc.congr ?_
    have hmin : 0 < min δ₀ (1 / 8) := lt_min hδ₀ (by norm_num)
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ‖p.1‖ < min δ₀ (1 / 8) :=
      continuous_fst.continuousAt.norm.eventually_lt continuousAt_const
        (by rw [Prod.fst_zero, norm_zero]; exact hmin)
    filter_upwards [h1] with p hp
    rw [Real.norm_eq_abs, lt_min_iff] at hp
    have hγ0 := (hb0 (1 / 4 + p.1) (by rw [add_sub_cancel_left]; exact hp.1)).2.2
    have hpos : 0 ≤ 1 / 4 + p.1 := by linarith [abs_lt.1 hp.2]
    have hω : omegaVal 0 .neg (1 / 4 + p.1) = gamma0Stokes p.1 := by
      rw [omegaVal_def, OmegaVal_def, Sign.toReal_neg, neg_one_mul, sub_neg_eq_add,
        gamma0Stokes_def]
      push_cast
      rw [zero_add, abs_of_nonneg hpos]
    rw [hγ0, hω]
  pos_T₁ := by rw [alpha1Val_def, gamma1Val_def]; norm_num

@[simp] theorem stokesAssumptionH_α (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    (p : ℝ × ℝ) :
    (stokesAssumptionH S hS).α p = tAlpha S 2 r0Default p.1 p.2 := by rfl

@[simp] theorem stokesAssumptionH_β (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    (p : ℝ × ℝ) :
    (stokesAssumptionH S hS).β p = tBeta S 2 r0Default p.1 p.2 := by rfl

@[simp] theorem stokesAssumptionH_γ (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    (p : ℝ × ℝ) :
    (stokesAssumptionH S hS).γ p = tGamma S 2 r0Default p.1 p.2 := by rfl

@[simp] theorem stokesAssumptionH_muStar (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).muStar = 1 / 4 := by rfl

@[simp] theorem stokesAssumptionH_omegaStar (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).omegaStar = 3 / 4 := by rfl

@[simp] theorem stokesAssumptionH_α₁ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).α₁ = alpha1Val := by rfl

@[simp] theorem stokesAssumptionH_γ₁ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).γ₁ = gamma1Val := by rfl

@[simp] theorem stokesAssumptionH_α₂ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).α₂ = alpha2Val := by rfl

@[simp] theorem stokesAssumptionH_β₁ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).β₁ = beta1Val := by rfl

@[simp] theorem stokesAssumptionH_β₂ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).β₂ = beta2Val := by rfl

@[simp] theorem stokesAssumptionH_β₃ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).β₃ = beta3Val := by rfl

@[simp] theorem stokesAssumptionH_γ₂ (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    (stokesAssumptionH S hS).γ₂ = gamma2Val := by rfl

@[simp] theorem T₁_stokesAssumptionH (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    T₁ (stokesAssumptionH S hS) = 4 / 3 := by
  rw [T₁_def, stokesAssumptionH_α₁, stokesAssumptionH_γ₁, alpha1Val_def, gamma1Val_def]
  norm_num

@[simp] theorem T₂_stokesAssumptionH (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    T₂ (stokesAssumptionH S hS) = 19 / 16 := by
  rw [T₂_def, stokesAssumptionH_α₂, stokesAssumptionH_γ₂, alpha2Val_def, gamma2Val_def]
  norm_num

@[simp] theorem matL_stokesAssumptionH (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    (μ ε : ℝ) :
    matL (stokesAssumptionH S hS) μ ε = tL S 2 r0Default μ ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matL_def, tL_eq]

theorem stokes_kappa_val (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    let H := stokesAssumptionH S hS
    H.β₃ - H.β₂ * (T₂ H / T₁ H) = 37 * Real.sqrt 3 / 512 := by
  intro H
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  dsimp [H, stokesAssumptionH]
  rw [T₁_def, T₂_def]
  dsimp [stokesAssumptionH]
  rw [alpha1Val_def, gamma1Val_def, alpha2Val_def, gamma2Val_def, beta2Val_def, beta3Val_def]
  field_simp [hs3]
  rw [hsq]
  norm_num

theorem stokes_kappa_pos (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    let H := stokesAssumptionH S hS
    0 < H.β₃ - H.β₂ * (T₂ H / T₁ H) := by
  dsimp only
  rw [stokes_kappa_val S hS]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-- Order-`ε⁴` expansion of `μ₀(ε)` and `S(μ₀(ε), ε)` for `stokesAssumptionH S hS`, deduced from
the vanishing of the odd-`ε` Taylor jets `(0, 1)`, `(1, 1)`, `(2, 1)`, and `(0, 3)`. -/
theorem stokes_mu0_and_sumS_exp_four (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    let H := stokesAssumptionH S hS
    IsAnalyticBigO1 (fun ε ↦ mu0Fun H ε - (1 / 4 - (57 / 64) * ε ^ 2)) 4 ∧
    IsAnalyticBigO1 (fun ε ↦ sumS H (mu0Fun H ε) ε - (3 / 2 - (55 / 16) * ε ^ 2)) 4 := by
  intro H
  let φ : ℝ → ℝ := fun ε ↦ mu0Fun H ε - 1 / 4
  have hφ2 : IsAnalyticBigO1 φ 2 := by
    have h1 := mu0Fun_exp H
    have h2 : IsAnalyticBigO1 (fun ε : ℝ ↦ -((T₂ H / T₁ H) * ε ^ 2)) 2 :=
      ((pow_bigO1 2).const_mul (T₂ H / T₁ H)).neg
    refine (h1.mono (by decide : 2 ≤ 3) |>.add h2).congr (.of_forall fun ε ↦ ?_)
    dsimp only [φ]
    have hm : H.muStar = 1 / 4 := stokesAssumptionH_muStar S hS
    rw [hm]
    ring
  have hexp_α4 := tAlpha_taylor_of_le S hS (N := 4) (by decide)
  have hexp_γ4 := tGamma_taylor_of_le S hS (N := 4) (by decide)
  have hpoly_eval (c : ℕ → ℕ → ℝ) (hc01 : c 0 1 = 0) (hc11 : c 1 1 = 0)
      (hc21 : c 2 1 = 0) (hc03 : c 0 3 = 0) (p : ℝ × ℝ) :
      ∑ k ∈ Finset.range 4, ∑ ij ∈ Finset.antidiagonal k,
        p.1 ^ ij.1 * p.2 ^ ij.2 * c ij.1 ij.2 =
      c 0 0 + c 1 0 * p.1 + c 0 2 * p.2 ^ 2 +
        (c 2 0 * p.1 ^ 2 + c 1 2 * p.1 * p.2 ^ 2 + c 3 0 * p.1 ^ 3) := by
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2, h3]
    simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (0, 1) ∉ {(1, 0)}),
      Finset.sum_insert (by decide : (0, 2) ∉ {(1, 1), (2, 0)}),
      Finset.sum_insert (by decide : (1, 1) ∉ {(2, 0)}),
      Finset.sum_insert (by decide : (0, 3) ∉ {(1, 2), (2, 1), (3, 0)}),
      Finset.sum_insert (by decide : (1, 2) ∉ {(2, 1), (3, 0)}),
      Finset.sum_insert (by decide : (2, 1) ∉ {(3, 0)})]
    rw [hc01, hc11, hc21, hc03]; ring
  have hc00 : alphaJetCoeff 0 0 = -3 / 4 ∧ gammaJetCoeff 0 0 = 3 / 4 := by
    obtain ⟨δ₀, hδ₀, hb0⟩ := bmuzero S (p := 2) (by decide) isSpectralGapRadius_r0Default
    have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
    obtain ⟨_, hα0, hγ0⟩ := hb0 (1 / 4) (by rw [hm2]; simpa using hδ₀)
    have hωα : omegaVal (kPrimeIdx 2) .pos (1 / 4) = 3 / 4 := by
      have h := omegaVal_kPrimeIdx_pos (p := 2) (by decide)
      rw [hm2, omegaStar_def] at h; norm_num at h; exact h
    have hωγ : omegaVal (kIdx 2) .neg (1 / 4) = 3 / 4 := by
      have h := omegaVal_kIdx_neg (p := 2) (by decide)
      rw [hm2, omegaStar_def] at h; norm_num at h; exact h
    have heα := (IsAnalyticBigO_def _ _).1 (tAlpha_taylor_of_le S hS (N := 1) (by decide))
    have heγ := (IsAnalyticBigO_def _ _).1 (tGamma_taylor_of_le S hS (N := 1) (by decide))
    rcases heα with ⟨_, Cα, _, hbdα⟩
    rcases heγ with ⟨_, Cγ, _, hbdγ⟩
    have h0α := hbdα.self_of_nhds
    have h0γ := hbdγ.self_of_nhds
    have hS0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    have hS1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    simp only [Finset.range_one, Finset.sum_singleton, hS0,
      Prod.fst_zero, Prod.snd_zero, pow_zero, one_mul, add_zero] at h0α h0γ
    have hM0 : (((Finset.antidiagonal 1).toList.map
        fun mn ↦ |(0 : ℝ)| ^ mn.1 * |(0 : ℝ)| ^ mn.2).sum) = 0 := by
      rw [hS1]; simp [Finset.toList]
    rw [hM0, mul_zero, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero, hα0, hωα] at h0α
    rw [hM0, mul_zero, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero, hγ0, hωγ] at h0γ
    exact ⟨by linarith [h0α], h0γ.symm⟩
  have hcurve_α : IsAnalyticBigO1
      (fun ε ↦ tAlpha S 2 r0Default (mu0Fun H ε) ε -
        (-3 / 4 + alpha1Val * φ ε + alpha2Val * ε ^ 2)) 4 := by
    have h1 := hexp_α4.comp_curve (d := 2) (m := 4) (by decide) hφ2 fun mn hmn ↦ by
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn); omega
    have hφ_sq : IsAnalyticBigO1 (fun ε ↦ alphaJetCoeff 2 0 * (φ ε * φ ε)) 4 :=
      (hφ2.mul hφ2).const_mul (alphaJetCoeff 2 0)
    have hφ_e2 : IsAnalyticBigO1 (fun ε ↦ alphaJetCoeff 1 2 * (φ ε * ε ^ 2)) 4 :=
      (hφ2.mul (pow_bigO1 2)).const_mul (alphaJetCoeff 1 2)
    have hφ_cb : IsAnalyticBigO1 (fun ε ↦ alphaJetCoeff 3 0 * (φ ε * φ ε * φ ε)) 4 :=
      (((hφ2.mul hφ2).mul hφ2).const_mul (alphaJetCoeff 3 0)).mono (by decide : 4 ≤ 6)
    refine (((h1.add hφ_sq).add hφ_e2).add hφ_cb).congr (.of_forall fun ε ↦ ?_)
    dsimp only
    rw [hpoly_eval alphaJetCoeff (alphaJetCoeff_odd 0 (by decide))
      (alphaJetCoeff_odd 1 (by decide)) (alphaJetCoeff_odd 2 (by decide))
      (alphaJetCoeff_odd 0 (by decide)) (φ ε, ε),
      hc00.1, alphaJetCoeff_vals.1, alphaJetCoeff_vals.2]
    have hmu : 1 / 4 + φ ε = mu0Fun H ε := by dsimp [φ]; ring
    rw [hmu]; ring
  have hcurve_γ : IsAnalyticBigO1
      (fun ε ↦ tGamma S 2 r0Default (mu0Fun H ε) ε -
        (3 / 4 + gamma1Val * φ ε + gamma2Val * ε ^ 2)) 4 := by
    have h1 := hexp_γ4.comp_curve (d := 2) (m := 4) (by decide) hφ2 fun mn hmn ↦ by
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn); omega
    have hφ_sq : IsAnalyticBigO1 (fun ε ↦ gammaJetCoeff 2 0 * (φ ε * φ ε)) 4 :=
      (hφ2.mul hφ2).const_mul (gammaJetCoeff 2 0)
    have hφ_e2 : IsAnalyticBigO1 (fun ε ↦ gammaJetCoeff 1 2 * (φ ε * ε ^ 2)) 4 :=
      (hφ2.mul (pow_bigO1 2)).const_mul (gammaJetCoeff 1 2)
    have hφ_cb : IsAnalyticBigO1 (fun ε ↦ gammaJetCoeff 3 0 * (φ ε * φ ε * φ ε)) 4 :=
      (((hφ2.mul hφ2).mul hφ2).const_mul (gammaJetCoeff 3 0)).mono (by decide : 4 ≤ 6)
    refine (((h1.add hφ_sq).add hφ_e2).add hφ_cb).congr (.of_forall fun ε ↦ ?_)
    dsimp only
    rw [hpoly_eval gammaJetCoeff (gammaJetCoeff_odd 0 (by decide))
      (gammaJetCoeff_odd 1 (by decide)) (gammaJetCoeff_odd 2 (by decide))
      (gammaJetCoeff_odd 0 (by decide)) (φ ε, ε),
      hc00.2, gammaJetCoeff_vals.1, gammaJetCoeff_vals.2]
    have hmu : 1 / 4 + φ ε = mu0Fun H ε := by dsimp [φ]; ring
    rw [hmu]; ring
  have hmu0_4 : IsAnalyticBigO1 (fun ε ↦ mu0Fun H ε - (1 / 4 - (57 / 64) * ε ^ 2)) 4 := by
    have hsum := ((hcurve_α.add hcurve_γ).const_mul (-3 / 4))
    refine hsum.congr ?_
    filter_upwards [eventually_traceT_mu0Fun H] with ε htr
    rw [traceT_def] at htr
    have htr' : tAlpha S 2 r0Default (mu0Fun H ε) ε +
        tGamma S 2 r0Default (mu0Fun H ε) ε = 0 := htr
    dsimp only [φ]
    rw [alpha1Val_def, gamma1Val_def, alpha2Val_def, gamma2Val_def]
    linear_combination (-3 / 4) * htr'
  have hsumS_4 : IsAnalyticBigO1
      (fun ε ↦ sumS H (mu0Fun H ε) ε - (3 / 2 - (55 / 16) * ε ^ 2)) 4 := by
    have hdiff := (hcurve_γ.sub hcurve_α).add (hmu0_4.const_mul (8 / 3))
    refine hdiff.congr (.of_forall fun ε ↦ ?_)
    dsimp only [φ]
    rw [sumS_def]
    have hα_eq : H.α (mu0Fun H ε, ε) = tAlpha S 2 r0Default (mu0Fun H ε) ε := rfl
    have hγ_eq : H.γ (mu0Fun H ε, ε) = tGamma S 2 r0Default (mu0Fun H ε) ε := rfl
    rw [hα_eq, hγ_eq, alpha1Val_def, gamma1Val_def, alpha2Val_def, gamma2Val_def]
    ring
  exact ⟨hmu0_4, hsumS_4⟩

/-! ### 4. Theorem 1.4 (`\label{thm:expansion}`, `\label{final.mat}`) -/

/-- **Theorem 1.4 (`\label{thm:expansion}`, `\label{final.mat}`, `PD7.tex` L703–720)**:
For any Stokes wave family `S` satisfying `HasStokesExpansion S`, there exist `ε₀, δ₀ > 0` and
real-analytic remainder functions `r₁, r₂, r₃` around `(0, 0)` with
`r₁ = O(ε³, δ ε², δ²)`, `r₂ = O(ε⁵, δ ε⁴, δ² ε², δ⁴ ε)`, and `r₃ = O(ε³, δ ε², δ²)` such that for
every `(μ, ε) = (1/4 + δ, ε)` with `|δ| < δ₀` and `|ε| < ε₀`:
1. The spectral gap condition `KatoSpectralAt S 2 r0Default μ ε` holds, so `V_{μ,ε}` has complex
   dimension `2`, is `L_{μ,ε}`-invariant, and carries the spectrum of `L_{μ,ε}` inside the disk
   `ball (i · 3/4) (1/8)`.
2. In the symplectic reversible basis `ℱ = basisFSubspace`, `L_{μ,ε}|_{V_{μ,ε}}` is represented by
   the `2 × 2` matrix `\label{final.mat}` with identical real off-diagonal entries
   `-(√3 / 6) δ ε² - (39 √3 / 512) ε⁴ + r₂(δ, ε)` and purely imaginary diagonal entries
   `i (3/4 + (2/3) δ - (9/8) ε² + r₁(δ, ε))` and `i (3/4 + 2 δ + (1/16) ε² + r₃(δ, ε))`. -/
theorem thm_expansion (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ r₁ r₂ r₃ : ℝ × ℝ → ℝ,
      IsAnalyticBigO r₁ [(0, 3), (1, 2), (2, 0)] ∧
      IsAnalyticBigO r₂ [(0, 5), (1, 4), (2, 2), (4, 1)] ∧
      IsAnalyticBigO r₃ [(0, 3), (1, 2), (2, 0)] ∧
      ∀ (δ ε : ℝ) (hδ : |δ| < δ₀) (hε : |ε| < ε₀),
        ∃ hspec : KatoSpectralAt S 2 r0Default (1 / 4 + δ) ε,
          (LUnbounded S (1 / 4 + δ) ε).spectrum ∩ Metric.ball (I * (3 / 4 : ℂ)) r0Default =
            _root_.spectrum ℂ (LinearPMap.spectralPartOnRange hspec.isSpectralCycle) ∧
          LinearMap.toMatrix (basisFSubspace S (by decide) hspec)
            (basisFSubspace S (by decide) hspec) (restrictedLOp S hspec) =
            !![(I * ((3 / 4 + (2 / 3) * δ - (9 / 8) * ε ^ 2 + r₁ (δ, ε) : ℝ) : ℂ)),
               ((-(Real.sqrt 3 / 6) * δ * ε ^ 2 -
                 (39 * Real.sqrt 3 / 512) * ε ^ 4 + r₂ (δ, ε) : ℝ) : ℂ);
               ((-(Real.sqrt 3 / 6) * δ * ε ^ 2 -
                 (39 * Real.sqrt 3 / 512) * ε ^ 4 + r₂ (δ, ε) : ℝ) : ℂ),
               (I * ((3 / 4 + 2 * δ + (1 / 16) * ε ^ 2 + r₃ (δ, ε) : ℝ) : ℂ))] := by
  let H := stokesAssumptionH S hS
  let r₁ : ℝ × ℝ → ℝ := fun p ↦
    -tAlpha S 2 r0Default (1 / 4 + p.1) p.2 - (3 / 4 + (2 / 3) * p.1 - (9 / 8) * p.2 ^ 2)
  let r₂ : ℝ × ℝ → ℝ := fun p ↦
    tBeta S 2 r0Default (1 / 4 + p.1) p.2 -
      (-(Real.sqrt 3 / 6) * p.1 * p.2 ^ 2 - (39 * Real.sqrt 3 / 512) * p.2 ^ 4)
  let r₃ : ℝ × ℝ → ℝ := fun p ↦
    tGamma S 2 r0Default (1 / 4 + p.1) p.2 - (3 / 4 + 2 * p.1 + (1 / 16) * p.2 ^ 2)
  have hr₁ : IsAnalyticBigO r₁ [(0, 3), (1, 2), (2, 0)] := by
    have h1 : IsAnalyticBigO (fun p : ℝ × ℝ ↦
        tAlpha S 2 r0Default (1 / 4 + p.1) p.2 - (-alpha0Stokes p.1 + alpha2Val * p.2 ^ 2))
        [(0, 3), (1, 2), (2, 0)] :=
      H.expa.mono_monomial fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        rcases hmn with rfl | rfl | rfl
        · exact ⟨(0, 3), by simp, le_rfl, le_rfl⟩
        · exact ⟨(1, 2), by simp, le_rfl, le_rfl⟩
        · exact ⟨(2, 0), by simp, le_rfl, by decide⟩
    have h2 : IsAnalyticBigO
        (fun p : ℝ × ℝ ↦ alpha0Stokes p.1 - (3 / 4 - alpha1Val * p.1))
        [(0, 3), (1, 2), (2, 0)] :=
      (IsAnalyticBigO.of_isAnalyticBigO1_fst alpha0Stokes_exp).mono_monomial fun mn hmn ↦ by
        rw [List.mem_singleton.1 hmn]; exact ⟨(2, 0), by simp, le_rfl, le_rfl⟩
    refine (h1.neg.add h2).congr (.of_forall fun p ↦ ?_)
    dsimp [r₁]
    rw [alpha1Val_def, alpha2Val_def]; ring
  have hr₂ : IsAnalyticBigO r₂ [(0, 5), (1, 4), (2, 2), (4, 1)] := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hb2 : beta2Val = -(Real.sqrt 3 / 6) := by
      rw [beta2Val_def]; field_simp [hs3]; rw [hsq]; norm_num
    refine (tBeta_sharp_expansion S hS).congr (.of_forall fun p ↦ ?_)
    dsimp [r₂]
    rw [hb2, beta3Val_def]; ring
  have hr₃ : IsAnalyticBigO r₃ [(0, 3), (1, 2), (2, 0)] := by
    have h1 : IsAnalyticBigO (fun p : ℝ × ℝ ↦
        tGamma S 2 r0Default (1 / 4 + p.1) p.2 - (gamma0Stokes p.1 + gamma2Val * p.2 ^ 2))
        [(0, 3), (1, 2), (2, 0)] :=
      H.expc.mono_monomial fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        rcases hmn with rfl | rfl | rfl
        · exact ⟨(0, 3), by simp, le_rfl, le_rfl⟩
        · exact ⟨(1, 2), by simp, le_rfl, le_rfl⟩
        · exact ⟨(2, 0), by simp, le_rfl, by decide⟩
    have h2 : IsAnalyticBigO
        (fun p : ℝ × ℝ ↦ gamma0Stokes p.1 - (3 / 4 + gamma1Val * p.1))
        [(0, 3), (1, 2), (2, 0)] :=
      (IsAnalyticBigO.of_isAnalyticBigO1_fst gamma0Stokes_exp).mono_monomial fun mn hmn ↦ by
        rw [List.mem_singleton.1 hmn]; exact ⟨(2, 0), by simp, le_rfl, le_rfl⟩
    refine (h1.add h2).congr (.of_forall fun p ↦ ?_)
    dsimp [r₃]
    rw [gamma1Val_def, gamma2Val_def]; ring
  obtain ⟨δ₀, hδ₀, _, _, _, _, _, _, hspec_box⟩ :=
    katoReduction_analytic_even S (p := 2) (by decide) (by decide) isSpectralGapRadius_r0Default
  refine ⟨δ₀, hδ₀, δ₀, hδ₀, r₁, r₂, r₃, hr₁, hr₂, hr₃, fun δ ε hδ hε ↦ ?_⟩
  have hm2 : muBar 2 = 1 / 4 := by simp [muBar_def]
  have hω2 : (omegaStar 2 : ℂ) = (3 / 4 : ℂ) := by rw [omegaStar_def]; norm_num
  have hspec : KatoSpectralAt S 2 r0Default (1 / 4 + δ) ε :=
    hspec_box (1 / 4 + δ) ε (by rw [hm2, add_sub_cancel_left]; exact hδ) hε
  refine ⟨hspec, ?_, ?_⟩
  · rw [← hω2, hspec.spectrum_spectralPartOnRange]
  · rw [matrix_rep_LOp S (by decide) hspec, tL_eq]
    have eα : -(I * (tAlpha S 2 r0Default (1 / 4 + δ) ε : ℂ)) =
        I * ((3 / 4 + (2 / 3) * δ - (9 / 8) * ε ^ 2 + r₁ (δ, ε) : ℝ) : ℂ) := by
      have hr : -tAlpha S 2 r0Default (1 / 4 + δ) ε =
          3 / 4 + (2 / 3) * δ - (9 / 8) * ε ^ 2 + r₁ (δ, ε) := by dsimp [r₁]; ring
      rw [← mul_neg, ← Complex.ofReal_neg, hr]
    have eβ : (tBeta S 2 r0Default (1 / 4 + δ) ε : ℂ) =
        ((-(Real.sqrt 3 / 6) * δ * ε ^ 2 -
          (39 * Real.sqrt 3 / 512) * ε ^ 4 + r₂ (δ, ε) : ℝ) : ℂ) := by
      congr 1; dsimp [r₂]; ring
    have eγ : (tGamma S 2 r0Default (1 / 4 + δ) ε : ℂ) =
        ((3 / 4 + 2 * δ + (1 / 16) * ε ^ 2 + r₃ (δ, ε) : ℝ) : ℂ) := by
      congr 1; dsimp [r₃]; ring
    rw [eα, eβ, eγ]

end Papers.arxiv_2401_14689

end
