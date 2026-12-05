module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Papers.arxiv_2407_03660.MainTheorem
public import Papers.arxiv_2407_03660.QuadraticFields
public import Papers.arxiv_2407_03660.RationalRamanujan

import PaperLib.NumberTheory.LFunctions.KlingenSiegel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Transformation Formulae for Totally Real Number Fields

This module formalizes Subsection 2.1 ("Transformation formulae for totally real number fields")
of Bansal–Maji (`main.tex`, `arXiv:2407.03660`, lines 374–512 and
1108–1180). Every analytic identity, repaired statement, counterexample, and witness is proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); only the
rationality companion `exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul_of_isTotallyReal` for
Corollary 2.6 invokes the external Klingen–Siegel megatheorem
(`NumberField.exists_rat_pos_dedekindZeta_two_mul`):

1. **Theorem 2.3 (`\label{k>0 and real number field}`)**: explicit evaluations of
   `resTermZero`, `resTermOne`, `resTermNegOdd`, and `transformedSeriesPos` for any totally real
   number field `K`, yielding `dedekindSteenSeries_pos_modular_relation_of_isTotallyReal`.
2. **Corollary 2.4 (`\label{k>0 and quadratic real field}`) and source erratum**: simplification of
   `resTermNegOdd` to a first-derivative limit, repaired general real quadratic identity, exact
   $m \equiv 2, 3 \pmod 4$ and $m \equiv 1 \pmod 4$ specializations on
   `QuadraticAlgebra ℚ (m : ℚ) 0`, the $z / 4$ rescaling bridge, and the compiling counterexample
   `cor_2_4_false_quadraticAlgebra_five` showing that the literal $D = 4m$ identity fails on
   $\mathbb{Q}(\sqrt{5})$ for every $k \ge 1$.
3. **Theorem 2.5 (`\label{k<0 and totally real fields}`) and Remark 2**: negative-index
   transformation formula for totally real fields, recovery of `grosswald_identity_of_lt_neg_one`
   for `K = ℚ` and `1 < k`, bridge from `transformedSeriesNeg ℚ (-1)` to `EisensteinSeries.E2`,
   and direct deduction of `eisensteinE2_S_transform` from Theorem 2.5.
4. **Corollary 2.6 (`\label{Evaluation at z=i}`) and Remark 3**: evaluation of
   `dedekindSteenSeries K (1 - 2 * k) Complex.I` for odd `nrRealPlaces K` and odd `k`, explicit
   class-number identity, Klingen–Siegel rationality companion, and Glaisher–Ramanujan identity.
5. **Corollary 2.7 (`\label{Transformation formula for quadratic fields}`) and source erratum**:
   `realQuadEisenstein`, nonvanishing of $\zeta_K'(0)\,\zeta_K(1 - 2k)$ under standard Lean axioms,
   repaired transformation law $(i z)^{2k} G_{K, 2k}(z) = G_{K, 2k}(-1 / z)$, $m \equiv 2, 3
   \pmod 4$ and $m \equiv 1 \pmod 4$ specializations, and compiling counterexample
   `cor_2_7_false_quadraticAlgebra_five` on $\mathbb{Q}(\sqrt{5})$.
6. **Intended-domain non-vacuity witness**: `quadraticAlgebra_two_witness` instantiating
   Theorems 2.3 and 2.5 and repaired Corollaries 2.4 and 2.7 on $\mathbb{Q}(\sqrt{2})$ (`k = 1`,
   `z = I`), together with Corollary 2.6 on $\mathbb{Q}$ (`k = 3`).

## Main declarations

* `resTermZero_of_isTotallyReal`, `resTermOne_of_isTotallyReal`, `resTermNegOdd_of_isTotallyReal`,
  `transformedSeriesPos_of_isTotallyReal`,
  `dedekindSteenSeries_pos_modular_relation_of_isTotallyReal`: Theorem 2.3.
* `resTermNegOdd_of_isTotallyReal_of_finrank_eq_two`,
  `dedekindSteenSeries_pos_modular_relation_of_isTotallyReal_of_finrank_eq_two`,
  `cor_2_4_of_mod_four_ne_one`, `cor_2_4_of_mod_four_eq_one`,
  `cor_2_4_paper_series_eq_transformedSeriesPos_div_four`,
  `cor_2_4_false_quadraticAlgebra_five`: Corollary 2.4 and counterexample.
* `dedekindSteenSeries_neg_modular_relation_of_isTotallyReal`,
  `dedekindSteenSeries_neg_rat_eq_grosswald`,
  `eisensteinE2_eq_neg_24_mul_transformedSeriesNeg`,
  `eisensteinE2_S_transform`: Theorem 2.5 and Remark 2.
* `dedekindSteenSeries_I_of_isTotallyReal_of_odd`,
  `dedekindSteenSeries_I_classNumber_of_isTotallyReal_of_odd`,
  `exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul_of_isTotallyReal`,
  `glaisher_ramanujan_I_rat`: Corollary 2.6 and Remark 3.
* `realQuadEisenstein`, `realQuadEisensteinPaper`, `realQuadEisenstein_denom_ne_zero`,
  `realQuadEisenstein_modular_relation`, `cor_2_7_of_mod_four_ne_one`,
  `cor_2_7_of_mod_four_eq_one`,
  `cor_2_7_false_quadraticAlgebra_five`: Corollary 2.7 and counterexample.
* `quadraticAlgebra_two_witness`: joint intended-domain witness.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`), Subsection 2.1 (lines 374–512)
  and Section 4 proofs (lines 1108–1180):
  * Theorem 2.3 (`\label{k>0 and real number field}`), Corollary 2.4
    (`\label{k>0 and quadratic real field}`), Theorem 2.5 (`\label{k<0 and totally real fields}`),
    Remark 2, Corollary 2.6 (`\label{Evaluation at z=i}`), Remark 3, and Corollary 2.7
    (`\label{Transformation formula for quadratic fields}`).

## Formalization notes

* In Corollaries 2.4 and 2.7 of `arXiv:2407.03660`, the absolute discriminant of
  $\mathbb{Q}(\sqrt{m})$ for squarefree $m > 1$ is specialized as $4m$ unconditionally, whereas
  $|D_{\mathbb{Q}(\sqrt{m})}| = m$ when $m \equiv 1 \pmod 4$. Disproved for $m = 5$ in
  `cor_2_4_false_quadraticAlgebra_five` and `cor_2_7_false_quadraticAlgebra_five`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti.LFunctions
open scoped BigOperators Topology

/-! ### Theorem 2.3: Transformation formula for totally real fields (`k > 0`) -/

private lemma neg_I_mul_ne_zero' {z : ℂ} (hz : 0 < z.im) : -Complex.I * z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma not_int_of_ball_half' (m : ℤ) {s : ℂ}
    (hball : s ∈ Metric.ball (m : ℂ) (1 / 2)) (hne : s ≠ (m : ℂ)) (n : ℤ) : s ≠ (n : ℂ) := by
  rintro rfl
  have hmn : n ≠ m := fun h ↦ hne (by simp [h])
  rw [Metric.mem_ball, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hball
  push_cast at hball
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  linarith

private lemma analyticAt_cpow_neg_const' {u : ℂ} (hu : u ≠ 0) (s₀ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ u ^ (-w)) s₀ := by
  have heq : (fun w : ℂ ↦ u ^ (-w)) = fun w : ℂ ↦ Complex.exp (-Complex.log u * w) := by
    ext w
    rw [Complex.cpow_def_of_ne_zero hu]
    congr 1
    ring
  rw [heq]
  exact (Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)).analyticAt s₀

private lemma im_neg_one_div_pos' {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im,
    show -(-z.im / Complex.normSq z) = z.im / Complex.normSq z by ring]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

/-- For a totally real number field `K`, integer `1 ≤ k`, and `0 < z.im`, the residual term
`resTermZero K (k : ℤ) z` equals `C_K * ζ_K(2k + 1)`. -/
theorem resTermZero_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    resTermZero K (k : ℤ) z =
      (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) := by
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  rw [resTermZero_eq_residue K hk_pos hz]
  set d := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hr₂ : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr₁ : nrRealPlaces K = d := (NumberField.IsTotallyReal.finrank K).symm
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  set B : ℝ := (2 * Real.pi) ^ d / ((NumberField.discr K).natAbs : ℝ)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero' hz
  have h2k1_ne : (2 * (k : ℂ) + 1) ≠ 1 := by
    intro h
    have hre : 2 * (k : ℝ) + 1 = 1 := by simpa using congrArg Complex.re h
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hAn : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      AnalyticAt ℂ (fun w ↦ lambdaProd K (k : ℤ) w * (-Complex.I * z) ^ (-w)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    exact (analyticAt_lambdaProd_of_not_int K (k : ℤ)
      (not_int_of_ball_half' 0 (by simpa using hball) (by simpa using hne))).mul
      (analyticAt_cpow_neg_const' hu s)
  have hlim_G : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1) ^ d) (𝓝[≠] 0) (𝓝 1) := by
    have hG1 : AnalyticAt ℂ Complex.Gamma ((0 : ℂ) + 1) := Complex.analyticAt_Gamma fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hGs : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1)) 0 :=
      AnalyticAt.comp (g := Complex.Gamma) (f := fun s : ℂ ↦ s + 1) hG1
        (analyticAt_id.add analyticAt_const)
    have hc : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 1) ^ d) 0 := hGs.continuousAt.pow d
    simpa [Complex.Gamma_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ζ0 : Tendsto (fun s : ℂ ↦ dedekindZetaC K s / s ^ (d - 1)) (𝓝[≠] 0)
      (𝓝 (zetaZeroLeadCoeff K : ℂ)) := by
    simpa [hr₁, hr₂] using tendsto_dedekindZetaC_div_pow_zero K
  have hlim_ζk : Tendsto (fun s : ℂ ↦ dedekindZetaC K (s + 2 * (k : ℂ) + 1)) (𝓝[≠] 0)
      (𝓝 (dedekindZetaC K (2 * (k : ℂ) + 1))) := by
    have hc : ContinuousAt (fun s : ℂ ↦ dedekindZetaC K (s + 2 * (k : ℂ) + 1)) 0 := by
      refine ContinuousAt.comp (g := dedekindZetaC K)
        (f := fun s : ℂ ↦ s + 2 * (k : ℂ) + 1) ?_
        ((continuousAt_id.add continuousAt_const).add continuousAt_const)
      simpa using (analyticOnNhd_dedekindZetaC_compl_one _ h2k1_ne).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_B : Tendsto (fun s : ℂ ↦ (B : ℂ) ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_cpow_neg_const' (Complex.ofReal_ne_zero.mpr hB_pos.ne') 0
      ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_u : Tendsto (fun s : ℂ ↦ (-Complex.I * z) ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_cpow_neg_const' hu 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (((hlim_G.mul hlim_ζ0).mul hlim_ζk).mul hlim_B).mul hlim_u
  have hlim : Tendsto
      (fun s : ℂ ↦ (s - 0) * (lambdaProd K (k : ℤ) s * (-Complex.I * z) ^ (-s)))
      (𝓝[≠] 0) (𝓝 ((zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1))) := by
    rw [show (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) =
        1 * (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) * 1 * 1 by ring]
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hs0
    have hnotint := not_int_of_ball_half' 0 (by simpa using hball) (by simpa using hs0)
    have hs1 : s ≠ 1 := by simpa using hnotint 1
    have hs2 : s + 2 * ((k : ℤ) : ℂ) + 1 ≠ 1 :=
      fun h ↦ hnotint (-2 * (k : ℤ)) (by push_cast; linear_combination h)
    rw [sub_zero, lambdaProd_eq_of_ne_poles K (k : ℤ) hs1 hs2 (fun m ↦ by simpa using hnotint (-m)),
      Complex.Gamma_add_one s hs0, mul_pow,
      show s ^ d = s * s ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd_pos]]
    dsimp [B, d]
    have hsd : s ^ (Module.finrank ℚ K - 1) ≠ 0 := pow_ne_zero _ hs0
    simp only [Int.cast_natCast]
    field_simp [hsd]
  exact residue_eq_of_tendsto_mul_sub hAn hlim

/-- For a totally real number field `K`, `resTermOne K k z` writes the degree exponent as
`nrRealPlaces K`. -/
theorem resTermOne_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (k : ℤ) (z : ℂ) :
    resTermOne K k z =
      (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
        (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
          ((2 * (Real.pi : ℂ)) ^ nrRealPlaces K * z)) := by
  rw [resTermOne_def, NumberField.IsTotallyReal.finrank K]

/-- For a totally real number field `K`, `resTermNegOdd K k j z` simplifies to the punctured
iterated-derivative limit of order `nrRealPlaces K - 1`. -/
theorem resTermNegOdd_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegOdd K k j z =
      ((nrRealPlaces K - 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
          iteratedDeriv (nrRealPlaces K - 1)
            (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ nrRealPlaces K *
              (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by
  rw [resTermNegOdd_def, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, add_zero]

/-- Explicit expansion of `transformedSeriesPos K (k : ℤ) z` for a totally real number field `K`,
`1 ≤ k`, and `0 < z.im`. -/
theorem transformedSeriesPos_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    transformedSeriesPos K (k : ℤ) z =
      dedekindSteenSeries K (2 * (k : ℂ) + 1) z -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
            ((2 * (Real.pi : ℂ)) ^ nrRealPlaces K * z)) := by
  rw [transformedSeriesPos_def, resTermZero_of_isTotallyReal K hk hz,
    resTermOne_of_isTotallyReal K (k : ℤ) z]
  simp only [Int.cast_natCast]

/-- **Theorem 2.3 (`\label{k>0 and real number field}`)**: modular-type transformation formula for
`S_{K, 2k + 1}(z)` over any totally real number field `K` of degree `r₁ = nrRealPlaces K`,
`1 ≤ k`, and `0 < z.im`. -/
theorem dedekindSteenSeries_pos_modular_relation_of_isTotallyReal (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) :
    let S : ℂ → ℂ := fun w ↦
      dedekindSteenSeries K (2 * (k : ℂ) + 1) w -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
            ((2 * (Real.pi : ℂ)) ^ nrRealPlaces K * w))
    S z = (-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) * z ^ (2 * k) * S (-1 / z) +
      ∑ j ∈ Finset.Icc 1 k, resTermNegOdd K (k : ℤ) j z := by
  intro S
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos' hz
  have hmod := transformedSeriesPos_modular_relation_nat K hk hz
  have heven : ∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven K (k : ℤ) j z = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      resTermNegEven_of_nrComplexPlaces_eq_zero K
        (NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K) (k : ℤ) j z
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, add_zero, heven, add_zero,
    transformedSeriesPos_of_isTotallyReal K hk hz,
    transformedSeriesPos_of_isTotallyReal K hk hz_inv] at hmod
  exact hmod

/-! ### Corollary 2.4: Real quadratic fields (`k > 0`) and `ℚ(√5)` counterexample -/

/-- For a totally real quadratic number field `K`, `resTermNegOdd K k j z` simplifies to the
punctured first-derivative limit at `s = -(2j - 1)`. -/
theorem resTermNegOdd_of_isTotallyReal_of_finrank_eq_two (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegOdd K k j z =
      limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
        deriv (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ 2 *
          (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by
  rw [resTermNegOdd_of_isTotallyReal, nrRealPlaces_eq_two_of_isTotallyReal K hd]
  simp

private lemma neg_one_pow_three_mul (k : ℕ) : (-1 : ℂ) ^ (k * 3) = (-1 : ℂ) ^ k := by
  rw [mul_comm, pow_mul]
  norm_num

/-- **Repaired Corollary 2.4 (general real quadratic field)**: transformation formula for any
totally real quadratic field `K` (`Module.finrank ℚ K = 2`), `1 ≤ k`, and `0 < z.im`, expressed
with `4π ((n + 1) z / |D_K|)^(1/2) e^{-iπ/4}`, `ζ_K'(0) ζ_K(2k + 1)`, and
`H_K ζ_K(2k + 2) i |D_K| / (4π² z)`. -/
theorem dedekindSteenSeries_pos_modular_relation_of_isTotallyReal_of_finrank_eq_two
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let S : ℂ → ℂ := fun w ↦
      2 * ∑' n : ℕ, generalizedDivisor K (-(2 * (k : ℂ) + 1)) (n + 1) *
        Complex.besselK 0 (4 * (Real.pi : ℂ) *
          (((n + 1 : ℕ) : ℂ) * w / ((NumberField.discr K).natAbs : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4)) -
        deriv (dedekindZetaC K) 0 * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr K).natAbs : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * w))
    S z = (-1 : ℂ) ^ k * z ^ (2 * k) * S (-1 / z) +
      ∑ j ∈ Finset.Icc 1 k, limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
        deriv (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ 2 *
          (lambdaProd K (k : ℤ) w * (-Complex.I * z) ^ (-w))) s) := by
  intro S
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos' hz
  have hr2 : nrRealPlaces K = 2 := nrRealPlaces_eq_two_of_isTotallyReal K hd
  have hS : ∀ {w : ℂ}, 0 < w.im →
      S w = dedekindSteenSeries K (2 * (k : ℂ) + 1) w -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
            ((2 * (Real.pi : ℂ)) ^ nrRealPlaces K * w)) := fun {w} hw ↦ by
    dsimp [S]
    rw [dedekindSteenSeries_of_finrank_eq_two K hd (2 * (k : ℂ) + 1) hw,
      zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two K hd, hr2]
    congr 1; congr 1; ring
  have hthm := dedekindSteenSeries_pos_modular_relation_of_isTotallyReal K hk hz
  dsimp only at hthm
  have hsign : (-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) = (-1 : ℂ) ^ k := by
    rw [hr2, show 2 + 1 = 3 by rfl, neg_one_pow_three_mul]
  rw [hsign] at hthm
  rw [hS hz, hS hz_inv]
  simp_rw [← resTermNegOdd_of_isTotallyReal_of_finrank_eq_two K hd]
  exact hthm

/-- **Repaired Corollary 2.4 (`m % 4 ≠ 1` case)**: for squarefree `m > 1` with
`m % 4 = 2 ∨ m % 4 = 3`, `|discr ℚ(√m)| = 4m`, so the exact paper formula holds. -/
theorem cor_2_4_of_mod_four_ne_one (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) (hm4 : m % 4 = 2 ∨ m % 4 = 3)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let K := QuadraticAlgebra ℚ (m : ℚ) 0
    let S : ℂ → ℂ := fun w ↦
      2 * ∑' n : ℕ, generalizedDivisor K (-(2 * (k : ℂ) + 1)) (n + 1) *
        Complex.besselK 0 (2 * (Real.pi : ℂ) *
          (((n + 1 : ℕ) : ℂ) * w / (m : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4)) -
        deriv (dedekindZetaC K) 0 * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * w))
    S z = (-1 : ℂ) ^ k * z ^ (2 * k) * S (-1 / z) +
      ∑ j ∈ Finset.Icc 1 k, limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
        deriv (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ 2 *
          (lambdaProd K (k : ℤ) w * (-Complex.I * z) ^ (-w))) s) := by
  open scoped Papers.arxiv_2407_03660 in
  intro K S
  have hD : (NumberField.discr K).natAbs = 4 * m :=
    natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_two_or_three m hsf hm4
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra (m : ℚ) 0
  have hr2 : nrRealPlaces K = 2 := nrRealPlaces_eq_two_of_isTotallyReal K hd
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos' hz
  have hS : ∀ {w : ℂ}, 0 < w.im →
      S w = dedekindSteenSeries K (2 * (k : ℂ) + 1) w -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
            ((2 * (Real.pi : ℂ)) ^ nrRealPlaces K * w)) := fun {w} hw ↦ by
    dsimp [S]
    rw [dedekindSteenSeries_of_finrank_eq_two_of_discr_eq_four_mul K hd hD (2 * (k : ℂ) + 1) hw,
      zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two K hd, hr2, hD]
    push_cast
    congr 1
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    field_simp [h4]
    ring
  have hthm := dedekindSteenSeries_pos_modular_relation_of_isTotallyReal K hk hz
  dsimp only at hthm
  have hsign : (-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) = (-1 : ℂ) ^ k := by
    rw [hr2, show 2 + 1 = 3 by rfl, neg_one_pow_three_mul]
  rw [hsign] at hthm
  rw [hS hz, hS hz_inv]
  simp_rw [← resTermNegOdd_of_isTotallyReal_of_finrank_eq_two K hd]
  exact hthm

/-- **Repaired Corollary 2.4 (`m % 4 = 1` case)**: for squarefree `m > 1` with `m % 4 = 1`,
`|discr ℚ(√m)| = m`, so the kernel carries `4π √(nz / m)` and the polar term carries
`4π² z`. -/
theorem cor_2_4_of_mod_four_eq_one (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) (hm4 : m % 4 = 1)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let K := QuadraticAlgebra ℚ (m : ℚ) 0
    let S : ℂ → ℂ := fun w ↦
      2 * ∑' n : ℕ, generalizedDivisor K (-(2 * (k : ℂ) + 1)) (n + 1) *
        Complex.besselK 0 (4 * (Real.pi : ℂ) *
          (((n + 1 : ℕ) : ℂ) * w / (m : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4)) -
        deriv (dedekindZetaC K) 0 * dedekindZetaC K (2 * (k : ℂ) + 1) -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * (m : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * w))
    S z = (-1 : ℂ) ^ k * z ^ (2 * k) * S (-1 / z) +
      ∑ j ∈ Finset.Icc 1 k, limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
        deriv (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ 2 *
          (lambdaProd K (k : ℤ) w * (-Complex.I * z) ^ (-w))) s) := by
  open scoped Papers.arxiv_2407_03660 in
  intro K S
  have hD : (NumberField.discr K).natAbs = m :=
    natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_one m hsf hm4
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra (m : ℚ) 0
  have h := dedekindSteenSeries_pos_modular_relation_of_isTotallyReal_of_finrank_eq_two K hd hk hz
  simpa only [S, hD] using h

/-- **Rescaled `z / 4` bridge for `m % 4 = 1`**: when squarefree `m` satisfies `m % 4 = 1`, the
literal `2π √(nz / m)` series of Corollary 2.4 equals `transformedSeriesPos K (k : ℤ) (z / 4)`. -/
theorem cor_2_4_paper_series_eq_transformedSeriesPos_div_four (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) (hm4 : m % 4 = 1) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let K := QuadraticAlgebra ℚ (m : ℚ) 0
    2 * ∑' n : ℕ, generalizedDivisor K (-(2 * (k : ℂ) + 1)) (n + 1) *
      Complex.besselK 0 (2 * (Real.pi : ℂ) *
        (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * Real.pi / 4)) -
      deriv (dedekindZetaC K) 0 * dedekindZetaC K (2 * (k : ℂ) + 1) -
      (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
        (Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * z)) =
      transformedSeriesPos K (k : ℤ) (z / 4) := by
  open scoped Papers.arxiv_2407_03660 in
  intro K
  have hD : (NumberField.discr K).natAbs = m :=
    natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_one m hsf hm4
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra (m : ℚ) 0
  have hz4 : 0 < (z / 4).im := by
    rw [show z / 4 = ((1 / 4 : ℝ) : ℂ) * z by push_cast; ring, Complex.im_ofReal_mul]
    positivity
  rw [transformedSeriesPos_of_isTotallyReal K hk hz4,
    ← dedekindSteenSeries_div_four_of_finrank_eq_two_of_discr_eq K hd hD (2 * (k : ℂ) + 1) hz,
    ← zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two K hd,
    nrRealPlaces_eq_two_of_isTotallyReal K hd, hD]
  congr 1
  congr 1
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  field_simp [h4]
  ring

private lemma clog_I_mul_inv_of_pos {y : ℝ} (hy : 0 < y) :
    Complex.log (Complex.I * ((1 / y : ℝ) : ℂ)) =
      -(Real.log y : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
  have hy_inv : 0 < y⁻¹ := inv_pos.mpr hy
  have hmul : Complex.I * ((1 / y : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg : (((y⁻¹ : ℝ) : ℂ) * Complex.I).arg = Real.pi / 2 := by
    rw [Complex.arg_real_mul _ hy_inv, Complex.arg_I]
  have hnorm : ‖((y⁻¹ : ℝ) : ℂ) * Complex.I‖ = y⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_inv.le, Complex.norm_I, mul_one]
  rw [hmul]
  apply Complex.ext
  · rw [Complex.log_re, hnorm, Real.log_inv]
    simp
  · rw [Complex.log_im, harg]
    simp

private lemma tendsto_ofReal_comp {f : ℝ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) :
    Tendsto (fun t : ℝ ↦ (f t : ℂ)) atTop (𝓝 (l : ℂ)) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).congr fun _ ↦ rfl

private lemma tendsto_transformedSeriesPos_mul_I_atTop (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun y : ℝ ↦ transformedSeriesPos K (k : ℤ) (Complex.I * (y : ℂ))) atTop
      (𝓝 (-((zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1)))) := by
  have h1 : Tendsto (fun y : ℝ ↦ dedekindSteenSeries K (2 * (k : ℂ) + 1) (Complex.I * (y : ℂ)))
      atTop (𝓝 0) :=
    tendsto_dedekindSteenSeries_mul_I_atTop K (2 * (k : ℂ) + 1)
  set c : ℂ := (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
    (Complex.I * ((NumberField.discr K).natAbs : ℂ) / (2 * (Real.pi : ℂ)) ^ nrRealPlaces K)
  have hinv : Tendsto (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using tendsto_ofReal_comp tendsto_inv_atTop_zero
  have h3 : Tendsto (fun y : ℝ ↦ c / (Complex.I * (y : ℂ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ (c / Complex.I) * ((y⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c / Complex.I)).mul hinv
    refine hlim.congr fun y ↦ ?_
    rw [Complex.ofReal_inv]
    ring
  have hlim : Tendsto (fun y : ℝ ↦
      dedekindSteenSeries K (2 * (k : ℂ) + 1) (Complex.I * (y : ℂ)) -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) -
        c / (Complex.I * (y : ℂ))) atTop
      (𝓝 (0 - (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 1) - 0)) :=
    (h1.sub tendsto_const_nhds).sub h3
  rw [zero_sub, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  rw [transformedSeriesPos_of_isTotallyReal K hk hy_im]
  dsimp only [c]
  ring

private lemma tendsto_coe_div_log_mul_inv_pow {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) * (1 / ((a * t : ℝ) : ℂ) ^ (2 * k))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h2 : Tendsto (fun t : ℝ ↦ (t ^ (2 * k - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : 2 * k - 1 ≠ 0))
  have hreal : Tendsto (fun t : ℝ ↦ a⁻¹ ^ (2 * k) * ((Real.log t)⁻¹ * (t ^ (2 * k - 1))⁻¹))
      atTop (𝓝 0) := by
    simpa using (h1.mul h2).const_mul (a⁻¹ ^ (2 * k))
  have hc := tendsto_ofReal_comp hreal
  rw [Complex.ofReal_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hre : a⁻¹ ^ (2 * k) * ((Real.log t)⁻¹ * (t ^ (2 * k - 1))⁻¹) =
      (t / Real.log t) * (1 / (a * t) ^ (2 * k)) := by
    have ht0 : t ≠ 0 := by linarith
    have hpow_t : t ^ (2 * k) = t ^ (2 * k - 1) * t := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    rw [one_div, mul_pow, hpow_t, mul_inv, mul_inv, inv_pow, div_eq_mul_inv]
    calc (a ^ (2 * k))⁻¹ * ((Real.log t)⁻¹ * (t ^ (2 * k - 1))⁻¹)
        = (t * t⁻¹) * ((a ^ (2 * k))⁻¹ * ((Real.log t)⁻¹ * (t ^ (2 * k - 1))⁻¹)) := by
          rw [mul_inv_cancel₀ ht0, one_mul]
      _ = _ := by ring
  rw [hre]
  push_cast
  rfl

private lemma tendsto_scale_resTermNegOdd_one_pair (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun t : ℝ ↦
        ((t : ℂ) / (Real.log t : ℂ)) *
          resTermNegOdd K (k : ℤ) 1 (Complex.I * ((1 / t : ℝ) : ℂ))) atTop
        (𝓝 (-Complex.I * c)) ∧
      Tendsto (fun t : ℝ ↦
        ((t : ℂ) / (Real.log t : ℂ)) *
          resTermNegOdd K (k : ℤ) 1 (Complex.I * ((1 / (4 * t) : ℝ) : ℂ))) atTop
        (𝓝 (-(Complex.I / 4) * c)) := by
  obtain ⟨g, hg_ne, hg_deg, hg_eval⟩ :=
    exists_poly_log_resTermNegOdd K (k := (k : ℤ)) (j := 1) le_rfl (by exact_mod_cast hk)
  have hg_deg1 : g.natDegree = 1 := by
    rw [hg_deg, nrRealPlaces_eq_two_of_isTotallyReal K hd,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K]
  set c : ℂ := g.coeff 1
  set b : ℂ := g.coeff 0
  have hc_ne : c ≠ 0 := by
    simpa only [c, Polynomial.leadingCoeff, hg_deg1] using Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hg_formula : ∀ w : ℂ, g.eval w = c * w + b := fun w ↦ by
    rw [Polynomial.eval_eq_sum_range, hg_deg1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one, c, b]
    ring
  have hlog_inv : Tendsto (fun t : ℝ ↦ ((Real.log t)⁻¹ : ℂ)) atTop (𝓝 0) := by
    simpa [Complex.ofReal_inv] using
      tendsto_ofReal_comp (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have haux : ∀ {a : ℝ}, 0 < a →
      Tendsto (fun t : ℝ ↦
        ((t : ℂ) / (Real.log t : ℂ)) *
          resTermNegOdd K (k : ℤ) 1 (Complex.I * ((1 / (a * t) : ℝ) : ℂ))) atTop
        (𝓝 (-(Complex.I / (a : ℂ)) * c)) := fun {a} ha ↦ by
    have hratio : Tendsto (fun t : ℝ ↦ (Real.log (a * t) / Real.log t : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ (Real.log a : ℂ) * ((Real.log t)⁻¹ : ℂ) + 1) atTop
          (𝓝 ((Real.log a : ℂ) * 0 + 1)) :=
        ((tendsto_const_nhds (x := (Real.log a : ℂ))).mul hlog_inv).add
          (tendsto_const_nhds (x := (1 : ℂ)))
      rw [mul_zero, zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_ne : (Real.log t : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos ht).ne'
      rw [Real.log_mul ha.ne' (by linarith)]
      push_cast
      field_simp [hlog_ne]
    set p₁ : ℂ := (Real.pi / 2 : ℂ) * Complex.I
    have hlim : Tendsto (fun t : ℝ ↦
        (Complex.I / (a : ℂ)) *
          (c * (-((Real.log (a * t) / Real.log t : ℂ)) + p₁ * ((Real.log t)⁻¹ : ℂ)) +
            b * ((Real.log t)⁻¹ : ℂ))) atTop
        (𝓝 ((Complex.I / (a : ℂ)) * (c * (-1 + p₁ * 0) + b * 0))) :=
      (tendsto_const_nhds (x := Complex.I / (a : ℂ))).mul
        (((tendsto_const_nhds (x := c)).mul
          (hratio.neg.add ((tendsto_const_nhds (x := p₁)).mul hlog_inv))).add
          ((tendsto_const_nhds (x := b)).mul hlog_inv))
    have hlim' : Tendsto (fun t : ℝ ↦
        (Complex.I / (a : ℂ)) *
          (c * (-((Real.log (a * t) / Real.log t : ℂ)) + p₁ * ((Real.log t)⁻¹ : ℂ)) +
            b * ((Real.log t)⁻¹ : ℂ))) atTop
        (𝓝 (-(Complex.I / (a : ℂ)) * c)) := by
      convert hlim using 2
      ring
    refine hlim'.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hat : 0 < a * t := mul_pos ha (by linarith)
    have hy_im : 0 < (Complex.I * ((1 / (a * t) : ℝ) : ℂ)).im := by
      simpa using one_div_pos.mpr hat
    rw [hg_eval _ hy_im, pow_one, hg_formula, clog_I_mul_inv_of_pos hat]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hlog_ne : (Real.log t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos ht).ne'
    dsimp only [p₁]
    push_cast
    field_simp [ha_ne, ht_ne, hlog_ne]
  refine ⟨c, hc_ne, ?_, ?_⟩
  · simpa using haux one_pos
  · simpa using haux (by norm_num : (0 : ℝ) < 4)

private lemma tendsto_scale_resTermNegOdd_ge_two (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) {k j : ℕ} (hj : 2 ≤ j)
    (hjk : j ≤ k) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) *
        resTermNegOdd K (k : ℤ) j (Complex.I * ((1 / (a * t) : ℝ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨g, _, hg_deg, hg_eval⟩ :=
    exists_poly_log_resTermNegOdd K (k := (k : ℤ)) (j := j) (by omega) (by exact_mod_cast hjk)
  have hg_deg1 : g.natDegree = 1 := by
    rw [hg_deg, nrRealPlaces_eq_two_of_isTotallyReal K hd,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K]
  set c₁ : ℂ := g.coeff 1
  set c₀ : ℂ := g.coeff 0
  have hg_formula : ∀ w : ℂ, g.eval w = c₁ * w + c₀ := fun w ↦ by
    rw [Polynomial.eval_eq_sum_range, hg_deg1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one, c₁, c₀]
    ring
  have hlog_o : (fun t : ℝ ↦ Real.log (a * t)) =o[atTop] fun t : ℝ ↦ t ^ (1 : ℝ) := by
    have h0 := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).comp_tendsto
      (tendsto_id.const_mul_atTop ha)
    have hrhs : (fun x : ℝ ↦ (a * x) ^ (1 : ℝ)) =O[atTop] fun t : ℝ ↦ t ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound a ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg ht.le]
    exact h0.trans_isBigO hrhs
  have hterm_log : Tendsto (fun t : ℝ ↦ (Real.log (a * t) : ℂ) / (t : ℂ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log (a * t) / t) atTop (𝓝 0) := by
      simpa using hlog_o.tendsto_div_nhds_zero
    simpa [Complex.ofReal_div] using tendsto_ofReal_comp hdiv
  have hinv_t : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using tendsto_ofReal_comp tendsto_inv_atTop_zero
  have hinv_log : Tendsto (fun t : ℝ ↦ ((Real.log t)⁻¹ : ℂ)) atTop (𝓝 0) := by
    simpa using tendsto_ofReal_comp (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hinv_pow : Tendsto (fun t : ℝ ↦ ((t ^ (2 * j - 3) : ℝ)⁻¹ : ℂ)) atTop
      (𝓝 ((if 2 * j - 3 = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
    by_cases h0 : 2 * j - 3 = 0
    · simp [h0]
    · simpa [h0] using tendsto_ofReal_comp
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop h0))
  set k₀ : ℂ := Complex.I ^ (2 * j - 1) / (a : ℂ) ^ (2 * j - 1)
  set p₁ : ℂ := (Real.pi / 2 : ℂ) * Complex.I
  set L₀ : ℂ := ((if 2 * j - 3 = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)
  have hfactor : Tendsto (fun t : ℝ ↦
      k₀ * ((Real.log t)⁻¹ : ℂ) * ((t ^ (2 * j - 3) : ℝ)⁻¹ : ℂ) *
        (c₁ * (-((Real.log (a * t) : ℂ) / (t : ℂ)) + p₁ * ((t⁻¹ : ℝ) : ℂ)) +
          c₀ * ((t⁻¹ : ℝ) : ℂ))) atTop
      (𝓝 (k₀ * 0 * L₀ * (c₁ * (-0 + p₁ * 0) + c₀ * 0))) :=
    (((tendsto_const_nhds (x := k₀)).mul hinv_log).mul hinv_pow).mul
      (((tendsto_const_nhds (x := c₁)).mul
        (hterm_log.neg.add ((tendsto_const_nhds (x := p₁)).mul hinv_t))).add
        ((tendsto_const_nhds (x := c₀)).mul hinv_t))
  have hfactor0 : Tendsto (fun t : ℝ ↦
      k₀ * ((Real.log t)⁻¹ : ℂ) * ((t ^ (2 * j - 3) : ℝ)⁻¹ : ℂ) *
        (c₁ * (-((Real.log (a * t) : ℂ) / (t : ℂ)) + p₁ * ((t⁻¹ : ℝ) : ℂ)) +
          c₀ * ((t⁻¹ : ℝ) : ℂ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, neg_zero, add_zero] using hfactor
  have hpow_ge3 : 2 * j - 1 = (2 * j - 3) + 2 := by omega
  refine hfactor0.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hat : 0 < a * t := mul_pos ha (by linarith)
  have hy_im : 0 < (Complex.I * ((1 / (a * t) : ℝ) : ℂ)).im := by
    simpa using one_div_pos.mpr hat
  rw [hg_eval _ hy_im, hg_formula, clog_I_mul_inv_of_pos hat, mul_pow]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hlog_ne : (Real.log t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos ht).ne'
  have hpow_split : (t : ℂ) ^ (2 * j - 1) = (t : ℂ) ^ (2 * j - 3) * (t : ℂ) ^ 2 := by
    rw [hpow_ge3, pow_add]
  dsimp only [k₀, p₁]
  push_cast
  rw [div_pow, one_pow, mul_pow, hpow_split]
  field_simp [ha_ne, ht_ne, hlog_ne]

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma neg_one_div_I_mul_inv {r : ℝ} (hr : r ≠ 0) :
    -1 / (Complex.I * ((1 / r : ℝ) : ℂ)) = Complex.I * (r : ℂ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  push_cast
  field_simp [Complex.I_ne_zero, hr_ne]
  rw [Complex.I_sq]

private lemma neg_one_pow_mul_I_mul_inv_pow (k : ℕ) (r : ℝ) :
    (-1 : ℂ) ^ k * (Complex.I * ((1 / r : ℝ) : ℂ)) ^ (2 * k) = 1 / (r : ℂ) ^ (2 * k) := by
  rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq, ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]
  push_cast
  rw [div_pow, one_pow]

/-- **Counterexample to literal Corollary 2.4 on `ℚ(√5)`**: for `F = QuadraticAlgebra ℚ 5 0`
(`m = 5`) and every `1 ≤ k`, the literal `D = 4 * 5` formula of Corollary 2.4 fails. -/
theorem cor_2_4_false_quadraticAlgebra_five {k : ℕ} (hk : 1 ≤ k) :
    ¬ (∀ z : ℂ, 0 < z.im →
      let F := QuadraticAlgebra ℚ 5 0
      let S : ℂ → ℂ := fun w ↦
        2 * ∑' n : ℕ, generalizedDivisor F (-(2 * (k : ℂ) + 1)) (n + 1) *
          Complex.besselK 0 (2 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * w / (5 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
          deriv (dedekindZetaC F) 0 * dedekindZetaC F (2 * (k : ℂ) + 1) -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (5 : ℂ) / ((Real.pi : ℂ) ^ 2 * w))
      S z = (-1 : ℂ) ^ k * z ^ (2 * k) * S (-1 / z) +
        ∑ j ∈ Finset.Icc 1 k, limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
          deriv (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ 2 *
            (lambdaProd F (k : ℤ) w * (-Complex.I * z) ^ (-w))) s)) := by
  open scoped Papers.arxiv_2407_03660 in
  intro hfalse
  set F := QuadraticAlgebra ℚ 5 0
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra 5 0
  have hsf : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hm4 : (5 : ℕ) % 4 = 1 := by decide
  let _ : Fact (¬ IsSquare ((5 : ℕ) : ℚ)) := fact_not_isSquare_natCast_rat (by decide) hsf
  have h_eq : ∀ t : ℝ, 0 < t →
      (1 / ((4 * t : ℝ) : ℂ) ^ (2 * k)) *
          transformedSeriesPos F (k : ℤ) (Complex.I * ((4 * t : ℝ) : ℂ)) +
        ∑ j ∈ Finset.Icc 1 k,
          resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / (4 * t) : ℝ) : ℂ)) =
      (1 / (t : ℂ) ^ (2 * k)) *
          transformedSeriesPos F (k : ℤ) (Complex.I * ((t / 4 : ℝ) : ℂ)) +
        ∑ j ∈ Finset.Icc 1 k,
          resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / t : ℝ) : ℂ)) := fun t ht ↦ by
    have hz_im : 0 < (Complex.I * ((1 / t : ℝ) : ℂ)).im := by simpa using one_div_pos.mpr ht
    have hw_im : 0 < (Complex.I * ((1 / (4 * t) : ℝ) : ℂ)).im := by
      simpa using one_div_pos.mpr (by positivity : 0 < 4 * t)
    have hf := hfalse (Complex.I * ((1 / t : ℝ) : ℂ)) hz_im
    dsimp only at hf
    simp_rw [← resTermNegOdd_of_isTotallyReal_of_finrank_eq_two (QuadraticAlgebra ℚ 5 0) hd] at hf
    have hdiv4_1 : Complex.I * ((1 / t : ℝ) : ℂ) / 4 = Complex.I * ((1 / (4 * t) : ℝ) : ℂ) := by
      push_cast; ring
    have hdiv4_2 : (-1 / (Complex.I * ((1 / t : ℝ) : ℂ))) / 4 =
        Complex.I * ((t / 4 : ℝ) : ℂ) := by
      rw [neg_one_div_I_mul_inv ht.ne']; push_cast; ring
    have hS_eq : ∀ {w : ℂ}, 0 < w.im →
        2 * ∑' n : ℕ, generalizedDivisor F (-(2 * (k : ℂ) + 1)) (n + 1) *
          Complex.besselK 0 (2 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * w / (5 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
          deriv (dedekindZetaC F) 0 * dedekindZetaC F (2 * (k : ℂ) + 1) -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (5 : ℂ) / ((Real.pi : ℂ) ^ 2 * w)) =
        transformedSeriesPos F (k : ℤ) (w / 4) := fun {w} hw ↦ by
      have h := cor_2_4_paper_series_eq_transformedSeriesPos_div_four 5 hsf hm4 hk hw
      dsimp only at h
      rw [show ((5 : ℕ) : ℂ) = 5 by norm_num] at h
      exact h
    have hS1 := hS_eq hz_im
    have hS2 := hS_eq (im_neg_one_div_pos' hz_im)
    rw [hdiv4_1] at hS1
    rw [hdiv4_2] at hS2
    rw [hS1, hS2, neg_one_pow_mul_I_mul_inv_pow] at hf
    have htrue := transformedSeriesPos_modular_relation_nat F hk hw_im
    have heven : ∑ j ∈ Finset.Icc 1 (k - 1),
        resTermNegEven F (k : ℤ) j (Complex.I * ((1 / (4 * t) : ℝ) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        resTermNegEven_of_nrComplexPlaces_eq_zero F
          (NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F) _ _ _
    rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F, add_zero, heven, add_zero,
      nrRealPlaces_eq_two_of_isTotallyReal F hd, show 2 + 1 = 3 by rfl,
      neg_one_pow_three_mul, neg_one_div_I_mul_inv (by positivity : 4 * t ≠ 0),
      neg_one_pow_mul_I_mul_inv_pow] at htrue
    exact htrue.symm.trans (by simpa [Complex.ofReal_mul] using hf)
  obtain ⟨c, hc_ne, hc_lim1, hc_lim4⟩ := tendsto_scale_resTermNegOdd_one_pair F hd hk
  set L : ℂ := -((zetaZeroLeadCoeff F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 1))
  have hS_lim4 : Tendsto (fun t : ℝ ↦
      transformedSeriesPos F (k : ℤ) (Complex.I * ((4 * t : ℝ) : ℂ))) atTop (𝓝 L) :=
    (tendsto_transformedSeriesPos_mul_I_atTop F hk).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hS_limq : Tendsto (fun t : ℝ ↦
      transformedSeriesPos F (k : ℤ) (Complex.I * ((t / 4 : ℝ) : ℂ))) atTop (𝓝 L) := by
    have hdiv4 : Tendsto (fun t : ℝ ↦ t / 4) atTop atTop := by
      simpa [div_eq_mul_inv] using
        tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
    exact (tendsto_transformedSeriesPos_mul_I_atTop F hk).comp hdiv4
  have htermS4 : Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) * ((1 / ((4 * t : ℝ) : ℂ) ^ (2 * k)) *
        transformedSeriesPos F (k : ℤ) (Complex.I * ((4 * t : ℝ) : ℂ)))) atTop (𝓝 0) := by
    have h0 := (tendsto_coe_div_log_mul_inv_pow hk 4).mul hS_lim4
    simpa [mul_assoc] using h0
  have htermS1 : Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) * ((1 / ((1 * t : ℝ) : ℂ) ^ (2 * k)) *
        transformedSeriesPos F (k : ℤ) (Complex.I * ((t / 4 : ℝ) : ℂ)))) atTop (𝓝 0) := by
    have h0 := (tendsto_coe_div_log_mul_inv_pow hk 1).mul hS_limq
    simpa [mul_assoc] using h0
  have hsum_ge2_4 : Tendsto (fun t : ℝ ↦ ∑ j ∈ (Finset.Icc 1 k).erase 1,
      ((t : ℂ) / (Real.log t : ℂ)) *
        resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / (4 * t) : ℝ) : ℂ))) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' ((Finset.Icc 1 k).erase 1) fun j hj ↦
      tendsto_scale_resTermNegOdd_ge_two F hd
        (by have := Finset.mem_erase.mp hj; have := Finset.mem_Icc.mp this.2; omega)
        (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2 (by norm_num : (0 : ℝ) < 4)
  have hsum_ge2_1 : Tendsto (fun t : ℝ ↦ ∑ j ∈ (Finset.Icc 1 k).erase 1,
      ((t : ℂ) / (Real.log t : ℂ)) *
        resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / (1 * t) : ℝ) : ℂ))) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' ((Finset.Icc 1 k).erase 1) fun j hj ↦
      tendsto_scale_resTermNegOdd_ge_two F hd
        (by have := Finset.mem_erase.mp hj; have := Finset.mem_Icc.mp this.2; omega)
        (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2 one_pos
  have hLHS : Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) *
        ((1 / ((4 * t : ℝ) : ℂ) ^ (2 * k)) *
          transformedSeriesPos F (k : ℤ) (Complex.I * ((4 * t : ℝ) : ℂ)) +
          ∑ j ∈ Finset.Icc 1 k,
            resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / (4 * t) : ℝ) : ℂ)))) atTop
      (𝓝 (-(Complex.I / 4) * c)) := by
    have hlim := (htermS4.add (hc_lim4.add hsum_ge2_4))
    rw [zero_add, add_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [mul_add, Finset.mul_sum,
      ← Finset.add_sum_erase (Finset.Icc 1 k) _ (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)]
  have hRHS : Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) *
        ((1 / (t : ℂ) ^ (2 * k)) *
          transformedSeriesPos F (k : ℤ) (Complex.I * ((t / 4 : ℝ) : ℂ)) +
          ∑ j ∈ Finset.Icc 1 k,
            resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / t : ℝ) : ℂ)))) atTop
      (𝓝 (-Complex.I * c)) := by
    have hlim := (htermS1.add (hc_lim1.add hsum_ge2_1))
    rw [zero_add, add_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [mul_add, Finset.mul_sum,
      ← Finset.add_sum_erase (Finset.Icc 1 k) _ (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)]
    simp [one_mul]
  have heq_fn : Tendsto (fun t : ℝ ↦
      ((t : ℂ) / (Real.log t : ℂ)) *
        ((1 / (t : ℂ) ^ (2 * k)) *
          transformedSeriesPos F (k : ℤ) (Complex.I * ((t / 4 : ℝ) : ℂ)) +
          ∑ j ∈ Finset.Icc 1 k,
            resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / t : ℝ) : ℂ)))) atTop
      (𝓝 (-(Complex.I / 4) * c)) :=
    hLHS.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [h_eq t ht])
  have hcontra : -(Complex.I / 4) * c = -Complex.I * c := tendsto_nhds_unique heq_fn hRHS
  have h0 : (3 / 4 : ℂ) * Complex.I * c = 0 := by linear_combination hcontra
  exact hc_ne ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-! ### Theorem 2.5 & Remark 2: Negative-index transformation, Grosswald, and `E2` -/

/-- **Theorem 2.5 (`\label{k<0 and totally real fields}`)**: modular-type transformation formula
for `dedekindSteenSeries K (1 - 2 * k)` over any totally real number field `K` of degree
`r₁ = nrRealPlaces K`, integer `1 ≤ k`, and `0 < z.im`. -/
theorem dedekindSteenSeries_neg_modular_relation_of_isTotallyReal (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) :
    z ^ (2 * k) *
        (dedekindSteenSeries K (1 - 2 * (k : ℂ)) z -
          (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ))) =
      (-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) *
          (dedekindSteenSeries K (1 - 2 * (k : ℂ)) (-1 / z) -
            (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ))) +
        if k = 1 ∧ nrRealPlaces K = 1 then
          z ^ (2 * k) / (4 * (Real.pi : ℂ) * z * Complex.I)
        else 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hr₂ : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hmod := transformedSeriesNeg_modular_relation K (k := -(k : ℤ)) (by omega) hz
  have hT (w : ℂ) : transformedSeriesNeg K (-(k : ℤ)) w =
      dedekindSteenSeries K (1 - 2 * (k : ℂ)) w -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ)) := by
    rw [transformedSeriesNeg_def, hr₂, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Int.cast_neg, Int.cast_natCast, show 2 * -(k : ℂ) + 1 = 1 - 2 * (k : ℂ) by ring]
  have hsign : (-1 : ℂ) ^ (-(k : ℤ) * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) =
      (-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) := by
    rw [hr₂, Nat.cast_zero, add_zero, neg_mul, zpow_neg,
      show ((k : ℤ) * ((nrRealPlaces K : ℤ) + 1)) = ((k * (nrRealPlaces K + 1) : ℕ) : ℤ) by
        push_cast; ring,
      zpow_natCast]
    rcases neg_one_pow_eq_or ℂ (k * (nrRealPlaces K + 1)) with h | h <;> rw [h] <;> norm_num
  have hpow : z ^ (2 * k) * z ^ (2 * -(k : ℤ)) = 1 := by
    rw [mul_neg, zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
  have hres : z ^ (2 * k) * resTermNegCase K (-(k : ℤ)) z =
      if k = 1 ∧ nrRealPlaces K = 1 then
        z ^ (2 * k) / (4 * (Real.pi : ℂ) * z * Complex.I)
      else 0 := by
    rw [resTermNegCase_def, hr₂]
    by_cases hc : k = 1 ∧ nrRealPlaces K = 1
    · have hcond : -(k : ℤ) = -1 ∧ nrRealPlaces K = 1 ∧ (0 : ℕ) = 0 := ⟨by omega, hc.2, rfl⟩
      rw [ite_eq_left hc, ite_eq_left hcond]
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hz0]
      rw [Complex.I_sq]
      ring
    · have hcond1 : ¬ (-(k : ℤ) = -1 ∧ nrRealPlaces K = 1 ∧ (0 : ℕ) = 0) := by omega
      have hcond2 : ¬ (-(k : ℤ) = -1 ∧ nrRealPlaces K = 0 ∧ (0 : ℕ) = 1) := by omega
      rw [ite_eq_right hc, ite_eq_right hcond1, ite_eq_right hcond2, mul_zero]
  rw [hT z, hT (-1 / z), hsign] at hmod
  have hmul := congrArg (z ^ (2 * k) * ·) hmod
  rw [mul_add, hres] at hmul
  calc
    z ^ (2 * k) * (dedekindSteenSeries K (1 - 2 * (k : ℂ)) z -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ)))
      = (z ^ (2 * k) * z ^ (2 * -(k : ℤ))) * ((-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) *
          (dedekindSteenSeries K (1 - 2 * (k : ℂ)) (-1 / z) -
            (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ)))) +
        if k = 1 ∧ nrRealPlaces K = 1 then
          z ^ (2 * k) / (4 * (Real.pi : ℂ) * z * Complex.I)
        else 0 := by linear_combination hmul
    _ = _ := by rw [hpow, one_mul]

/-- **Remark 2 (Grosswald's identity for `k > 1`)**: specializing Theorem 2.5 to `K = ℚ` with
`1 < k` recovers `grosswald_identity_of_lt_neg_one` at `-(k : ℤ)`. -/
theorem dedekindSteenSeries_neg_rat_eq_grosswald {k : ℕ} (hk : 1 < k) {z : ℂ} (hz : 0 < z.im) :
    grosswaldSeries (1 - 2 * (k : ℂ)) z -
        z ^ (-(2 * (k : ℤ))) * grosswaldSeries (1 - 2 * (k : ℂ)) (-1 / z) =
      1 / 2 * riemannZeta (1 - 2 * (k : ℂ)) * (z ^ (-(2 * (k : ℤ))) - 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos' hz
  have hmod := dedekindSteenSeries_neg_modular_relation_of_isTotallyReal ℚ (by omega : 1 ≤ k) hz
  have hr₁ : nrRealPlaces ℚ = 1 :=
    (NumberField.IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)
  have hne : ¬ (k = 1 ∧ nrRealPlaces ℚ = 1) := by omega
  have h12k_ne : (1 - 2 * (k : ℂ)) ≠ 1 := by
    intro h
    have hre : 1 - 2 * (k : ℝ) = 1 := by simpa using congrArg Complex.re h
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [ite_eq_right hne, add_zero, hr₁, show k * (1 + 1) = 2 * k by ring,
    pow_mul (-1 : ℂ) 2 k, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul,
    dedekindSteenSeries_rat _ hz, dedekindSteenSeries_rat _ hz_inv,
    zetaZeroLeadCoeff_rat, dedekindZetaC_rat_eq_riemannZeta h12k_ne] at hmod
  have hpow_ne : z ^ (2 * k) ≠ 0 := pow_ne_zero _ hz0
  have hzpow_neg : z ^ (-(2 * (k : ℤ))) = (z ^ (2 * k))⁻¹ := by
    rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [hzpow_neg]
  have hmul := congrArg ((z ^ (2 * k))⁻¹ * ·) hmod
  push_cast at hmul
  field_simp [hpow_ne] at hmul ⊢
  linear_combination hmul

/-- **Remark 2 (`E2` bridge)**: over `ℚ` with `k = 1`, `EisensteinSeries.E2 τ` equals
`-24 * transformedSeriesNeg ℚ (-1) (τ : ℂ)`. -/
theorem eisensteinE2_eq_neg_24_mul_transformedSeriesNeg (τ : UpperHalfPlane) :
    EisensteinSeries.E2 τ = -24 * transformedSeriesNeg ℚ (-1) (τ : ℂ) := by
  have hτ_im : 0 < (τ : ℂ).im := τ.im_pos
  have hr₂ : nrComplexPlaces ℚ = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero ℚ
  have hζ_neg1 : riemannZeta (-1 : ℂ) = -1 / 12 := by
    have h := riemannZeta_neg_nat_eq_bernoulli 1
    rw [bernoulli_two] at h
    push_cast at h
    rw [h]
    norm_num
  rw [EisensteinSeries.E2_eq_tsum_cexp, transformedSeriesNeg_def, hr₂, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, zetaZeroLeadCoeff_rat,
    show 2 * ((-1 : ℤ) : ℂ) + 1 = -1 by norm_num,
    dedekindZetaC_rat_eq_riemannZeta (by norm_num), hζ_neg1, dedekindSteenSeries_rat (-1) hτ_im,
    grosswaldSeries_def, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
      (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) ^ n)]
  have htsum :
      (∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(-1 : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * (τ : ℂ))) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) ^ (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
    simp only [neg_neg, cpow_one, pow_one, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [htsum]
  push_cast
  ring

/-- **Remark 2 (`E2` modular transformation)**: the weight-`2` transformation formula for
`EisensteinSeries.E2` under `ModularGroup.S` deduced directly from Theorem 2.5 (`K = ℚ, k = 1`).
-/
theorem eisensteinE2_S_transform (τ : UpperHalfPlane) :
    EisensteinSeries.E2 (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (EisensteinSeries.E2 τ + 6 / (Real.pi * Complex.I * (τ : ℂ))) := by
  have hτ_im : 0 < (τ : ℂ).im := τ.im_pos
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hr₁ : nrRealPlaces ℚ = 1 :=
    (NumberField.IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)
  have hr₂ : nrComplexPlaces ℚ = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero ℚ
  have hS_coe : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    ring
  have hthm := dedekindSteenSeries_neg_modular_relation_of_isTotallyReal ℚ (k := 1) le_rfl hτ_im
  have hT : ∀ w : ℂ, dedekindSteenSeries ℚ (1 - 2 * ((1 : ℕ) : ℂ)) w -
      (zetaZeroLeadCoeff ℚ : ℂ) * dedekindZetaC ℚ (1 - 2 * ((1 : ℕ) : ℂ)) =
      transformedSeriesNeg ℚ (-1) w := fun w ↦ by
    rw [transformedSeriesNeg_def, hr₂, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    simp only [mul_one, Int.cast_neg]
    congr 2 <;> norm_num
  rw [hT (τ : ℂ), hT (-1 / (τ : ℂ)), hr₁, ite_eq_left ⟨rfl, rfl⟩,
    show 1 * (1 + 1) = 2 by rfl, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul] at hthm
  rw [eisensteinE2_eq_neg_24_mul_transformedSeriesNeg τ,
    eisensteinE2_eq_neg_24_mul_transformedSeriesNeg (ModularGroup.S • τ), hS_coe]
  have hmul := congrArg (-24 * ·) hthm
  field_simp [hτ_ne, Real.pi_ne_zero, Complex.I_ne_zero] at hmul ⊢
  linear_combination -6 * hmul

/-! ### Corollary 2.6 & Remark 3: Evaluation at `z = i`, rationality, and Glaisher–Ramanujan -/

/-- **Corollary 2.6 (`\label{Evaluation at z=i}`)**: for a totally real number field `K` with
`Odd (nrRealPlaces K)`, `1 ≤ k`, `Odd k`, and `¬ (k = 1 ∧ nrRealPlaces K = 1)`,
`dedekindSteenSeries K (1 - 2 * k) Complex.I = C_K * ζ_K(1 - 2k)`. -/
theorem dedekindSteenSeries_I_of_isTotallyReal_of_odd (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hr₁ : Odd (nrRealPlaces K)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_odd : Odd k) (hne : ¬ (k = 1 ∧ nrRealPlaces K = 1)) :
    dedekindSteenSeries K (1 - 2 * (k : ℂ)) Complex.I =
      (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ)) := by
  have hI : 0 < Complex.I.im := by simp
  have hthm := dedekindSteenSeries_neg_modular_relation_of_isTotallyReal K hk1 hI
  have hneg_inv : (-1 : ℂ) / Complex.I = Complex.I := by
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
  have hI_pow : Complex.I ^ (2 * k) = -1 := by
    rw [pow_mul, Complex.I_sq, hk_odd.neg_one_pow]
  have hsign : (-1 : ℂ) ^ (k * (nrRealPlaces K + 1)) = 1 := by
    have hev : Even (k * (nrRealPlaces K + 1)) :=
      (hr₁.add_odd odd_one).mul_left k
    exact hev.neg_one_pow
  rw [hneg_inv, hI_pow, hsign, one_mul, ite_eq_right hne, add_zero] at hthm
  have hdiff : dedekindSteenSeries K (1 - 2 * (k : ℂ)) Complex.I -
      (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ)) = 0 := by
    have h2 : (2 : ℂ) * (dedekindSteenSeries K (1 - 2 * (k : ℂ)) Complex.I -
        (zetaZeroLeadCoeff K : ℂ) * dedekindZetaC K (1 - 2 * (k : ℂ))) = 0 := by
      linear_combination -hthm
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact sub_eq_zero.mp hdiff

/-- **Corollary 2.6 (class-number form, `\eqref{Exact evaluation_totally real_at i}`)**: for a
totally real number field `K` with `Odd (nrRealPlaces K)`, `3 ≤ k`, and `Odd k`, the series
at `z = i` equals `-h_K * R_K * ζ_K(1 - 2k) / w_K` under standard Lean axioms. -/
theorem dedekindSteenSeries_I_classNumber_of_isTotallyReal_of_odd (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] (hr₁ : Odd (nrRealPlaces K))
    {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k) :
    ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
      steenZero (nrRealPlaces K)
        (((2 * Real.pi) ^ nrRealPlaces K * ((n + 1 : ℕ) : ℝ) /
          ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) =
      -((NumberField.classNumber K : ℂ) * (NumberField.Units.regulator K : ℂ) *
        dedekindZetaC K (1 - 2 * (k : ℂ)) / (NumberField.Units.torsionOrder K : ℂ)) := by
  have hval := dedekindSteenSeries_I_of_isTotallyReal_of_odd K hr₁ (by omega) hk_odd (by omega)
  rw [dedekindSteenSeries_def, NumberField.IsTotallyReal.finrank K] at hval
  have htsum :
      (∑' n : ℕ, generalizedDivisor K (-(1 - 2 * (k : ℂ))) (n + 1) *
        steenZero (nrRealPlaces K) (dedekindSteenArg K (n + 1) Complex.I)) =
      ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
        steenZero (nrRealPlaces K)
          (((2 * Real.pi) ^ nrRealPlaces K * ((n + 1 : ℕ) : ℝ) /
            ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) := by
    refine tsum_congr fun n ↦ ?_
    have harg : dedekindSteenArg K (n + 1) Complex.I =
        (((2 * Real.pi) ^ nrRealPlaces K * ((n + 1 : ℕ) : ℝ) /
          ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) := by
      have h := dedekindSteenArg_mul_I K (n + 1) 1
      rw [Complex.ofReal_one, mul_one, mul_one, NumberField.IsTotallyReal.finrank K] at h
      exact h
    rw [show -(1 - 2 * (k : ℂ)) = 2 * (k : ℂ) - 1 by ring, harg]
  rw [htsum, zetaZeroLeadCoeff_def] at hval
  rw [hval]
  push_cast
  ring

/-- **Corollary 2.6 Klingen–Siegel rationality companion**: for every totally real number field
`K` and `1 ≤ k`, `dedekindZetaC K (1 - 2 * k)` is a nonzero rational number. -/
theorem exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul_of_isTotallyReal (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℚ, r ≠ 0 ∧ dedekindZetaC K (1 - 2 * (k : ℂ)) = (r : ℂ) :=
  NumberField.exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul K hk

/-- **Remark 3 (Glaisher–Ramanujan identity)**: for odd `k ≥ 3`,
`∑_{n=1}^∞ σ_{2k-1}(n) e^{-2π n} = -ζ(1 - 2k) / 2 = B_{2k} / (4k)`. -/
theorem glaisher_ramanujan_I_rat {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k) :
    (∑' n : ℕ, (ArithmeticFunction.sigma (2 * k - 1) (n + 1) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) =
      -riemannZeta (1 - 2 * (k : ℂ)) / 2) ∧
    (-riemannZeta (1 - 2 * (k : ℂ)) / 2 = (bernoulli (2 * k) : ℂ) / (4 * (k : ℂ))) := by
  have hr₁ : nrRealPlaces ℚ = 1 :=
    (NumberField.IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)
  have h12k_ne : (1 - 2 * (k : ℂ)) ≠ 1 := by
    intro h
    have hre : 1 - 2 * (k : ℝ) = 1 := by simpa using congrArg Complex.re h
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    linarith
  have hval := dedekindSteenSeries_I_of_isTotallyReal_of_odd ℚ (by rw [hr₁]; exact odd_one)
    (by omega) hk_odd (by omega)
  rw [dedekindSteenSeries_rat _ (by simp : (0 : ℝ) < Complex.I.im), grosswaldSeries_def,
    zetaZeroLeadCoeff_rat, dedekindZetaC_rat_eq_riemannZeta h12k_ne] at hval
  have htsum :
      (∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-(1 - 2 * (k : ℂ)))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * Complex.I)) =
      ∑' n : ℕ, (ArithmeticFunction.sigma (2 * k - 1) (n + 1) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
    refine tsum_congr fun n ↦ ?_
    rw [ArithmeticFunction.sigma_apply, Nat.cast_sum,
      show -(1 - 2 * (k : ℂ)) = ((2 * k - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring]
    simp only [Complex.cpow_natCast]
    congr 1
    · refine Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl
    · congr 1
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * Complex.I
          = 2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) := by rw [Complex.I_mul_I]; ring
  have h1 : (∑' n : ℕ, (ArithmeticFunction.sigma (2 * k - 1) (n + 1) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ))) =
      -riemannZeta (1 - 2 * (k : ℂ)) / 2 := by
    rw [← htsum, hval]
    push_cast
    ring
  have h2 : -riemannZeta (1 - 2 * (k : ℂ)) / 2 = (bernoulli (2 * k) : ℂ) / (4 * (k : ℂ)) := by
    have hneg : (1 - 2 * (k : ℂ)) = -((2 * k - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
    have hbern := riemannZeta_neg_nat_eq_bernoulli (2 * k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega,
      show (-1 : ℂ) ^ (2 * k - 1) = -1 by
        exact Odd.neg_one_pow (⟨k - 1, by omega⟩ : Odd (2 * k - 1))] at hbern
    rw [hneg, hbern, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk0]
    ring
  exact ⟨h1, h2⟩

/-! ### Corollary 2.7: Quadratic Eisenstein-type series (`k > 0`) and `ℚ(√5)` counterexample -/

/-- Repaired quadratic Eisenstein-type series `G_{K, 2k}(z)` attached to a real quadratic number
field `K`, defined with the canonical discriminant argument `4π √((n + 1) z / |discr K|)`. -/
def realQuadEisenstein (K : Type*) [Field K] [NumberField K] (k : ℕ) (z : ℂ) : ℂ :=
  1 - 2 / (deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ))) *
    ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
      Complex.besselK 0 (4 * (Real.pi : ℂ) *
        (((n + 1 : ℕ) : ℂ) * z / ((NumberField.discr K).natAbs : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * Real.pi / 4))

/-- Definitional unfolding of `realQuadEisenstein`. -/
theorem realQuadEisenstein_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (z : ℂ) :
    realQuadEisenstein K k z =
      1 - 2 / (deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ))) *
        ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (4 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * z / ((NumberField.discr K).natAbs : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) := by
  rfl

/-- The literal `2π √((n + 1) z / m)` formula written in Corollary 2.7 of Bansal–Maji, valid
when `|discr K| = 4 * m` (i.e. `m % 4 ≠ 1`) and shifted to `z / 4` when `|discr K| = m`. -/
def realQuadEisensteinPaper (K : Type*) [Field K] [NumberField K] (m k : ℕ) (z : ℂ) : ℂ :=
  1 - 2 / (deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ))) *
    ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
      Complex.besselK 0 (2 * (Real.pi : ℂ) *
        (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * Real.pi / 4))

/-- Definitional unfolding of `realQuadEisensteinPaper`. -/
theorem realQuadEisensteinPaper_def (K : Type*) [Field K] [NumberField K] (m k : ℕ) (z : ℂ) :
    realQuadEisensteinPaper K m k z =
      1 - 2 / (deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ))) *
        ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (2 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) := by
  rfl

/-- Nonvanishing of the normalizing denominator `ζ_K'(0) * ζ_K(1 - 2k)` for every totally real
quadratic number field `K` and `1 ≤ k`, proved under standard Lean axioms. -/
theorem realQuadEisenstein_denom_ne_zero (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 1 ≤ k) :
    deriv (dedekindZetaC K) 0 ≠ 0 ∧ dedekindZetaC K (1 - 2 * (k : ℂ)) ≠ 0 := by
  refine ⟨?_, dedekindZetaC_one_sub_two_mul_ne_zero K hk⟩
  rw [← zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two K hd]
  exact Complex.ofReal_ne_zero.mpr (zetaZeroLeadCoeff_neg K).ne

/-- Bridge expressing `realQuadEisenstein K k z` via `dedekindSteenSeries K (1 - 2 * k) z`. -/
theorem realQuadEisenstein_eq_one_sub_dedekindSteenSeries (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    realQuadEisenstein K k z =
      1 - dedekindSteenSeries K (1 - 2 * (k : ℂ)) z /
        (deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ))) := by
  rw [realQuadEisenstein_def, dedekindSteenSeries_of_finrank_eq_two K hd (1 - 2 * (k : ℂ)) hz,
    show -(1 - 2 * (k : ℂ)) = 2 * (k : ℂ) - 1 by ring]
  ring

/-- **Repaired Corollary 2.7 (general real quadratic field)**: for any totally real quadratic
number field `K`, `1 ≤ k`, and `0 < z.im`, `(I * z) ^ (2 * k) * G_{K, 2k}(z) = G_{K, 2k}(-1 / z)`.
-/
theorem realQuadEisenstein_modular_relation (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hz : 0 < z.im) :
    (Complex.I * z) ^ (2 * k) * realQuadEisenstein K k z = realQuadEisenstein K k (-1 / z) := by
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos' hz
  obtain ⟨hd_ne, hζ_ne⟩ := realQuadEisenstein_denom_ne_zero K hd hk
  have hden_ne : deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ)) ≠ 0 :=
    mul_ne_zero hd_ne hζ_ne
  have hthm := dedekindSteenSeries_neg_modular_relation_of_isTotallyReal K hk hz
  have hr2 : nrRealPlaces K = 2 := nrRealPlaces_eq_two_of_isTotallyReal K hd
  rw [hr2, show (2 : ℕ) + 1 = 3 by rfl, neg_one_pow_three_mul,
    ite_eq_right (by omega : ¬ (k = 1 ∧ 2 = 1)), add_zero,
    zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two K hd] at hthm
  rw [realQuadEisenstein_eq_one_sub_dedekindSteenSeries K hd k hz,
    realQuadEisenstein_eq_one_sub_dedekindSteenSeries K hd k hz_inv]
  have hIz : (Complex.I * z) ^ (2 * k) = (-1 : ℂ) ^ k * z ^ (2 * k) := by
    rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
  rw [hIz]
  have hthm' := congrArg ((-1 : ℂ) ^ k * ·) hthm
  have hneg1_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow]
  rw [← mul_assoc ((-1 : ℂ) ^ k) ((-1 : ℂ) ^ k), hneg1_sq, one_mul] at hthm'
  field_simp [hden_ne]
  rw [← neg_div]
  linear_combination -hthm'

/-- **Repaired Corollary 2.7 (`m % 4 ≠ 1` case)**: for squarefree `m` with
`m % 4 = 2 ∨ m % 4 = 3`, `realQuadEisensteinPaper` satisfies `(I * z) ^ (2 * k) * G z = G (-1/z)`.
-/
theorem cor_2_7_of_mod_four_ne_one (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) (hm4 : m % 4 = 2 ∨ m % 4 = 3)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let K := QuadraticAlgebra ℚ (m : ℚ) 0
    (Complex.I * z) ^ (2 * k) * realQuadEisensteinPaper K m k z =
      realQuadEisensteinPaper K m k (-1 / z) := by
  open scoped Papers.arxiv_2407_03660 in
  intro K
  have hD : (NumberField.discr K).natAbs = 4 * m :=
    natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_two_or_three m hsf hm4
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra (m : ℚ) 0
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos' hz
  have hG : ∀ {w : ℂ}, 0 < w.im → realQuadEisensteinPaper K m k w = realQuadEisenstein K k w :=
    fun {w} hw ↦ by
      rw [realQuadEisensteinPaper_def, realQuadEisenstein_eq_one_sub_dedekindSteenSeries K hd k hw,
        dedekindSteenSeries_of_finrank_eq_two_of_discr_eq_four_mul K hd hD (1 - 2 * (k : ℂ)) hw,
        show -(1 - 2 * (k : ℂ)) = 2 * (k : ℂ) - 1 by ring]
      ring
  rw [hG hz, hG hz_inv]
  exact realQuadEisenstein_modular_relation K hd hk hz

/-- **Repaired Corollary 2.7 (`m % 4 = 1` case)**: for squarefree `m` with `m % 4 = 1`,
`|discr ℚ(√m)| = m`, so the `4π √(nz / m)` series satisfies `(I * z) ^ (2 * k) * G z = G (-1/z)`.
-/
theorem cor_2_7_of_mod_four_eq_one (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) (hm4 : m % 4 = 1)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let K := QuadraticAlgebra ℚ (m : ℚ) 0
    let G : ℂ → ℂ := fun w ↦
      1 - 2 / (deriv (dedekindZetaC K) 0 * dedekindZetaC K (1 - 2 * (k : ℂ))) *
        ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (4 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * w / (m : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4))
    (Complex.I * z) ^ (2 * k) * G z = G (-1 / z) := by
  open scoped Papers.arxiv_2407_03660 in
  intro K G
  have hD : (NumberField.discr K).natAbs = m :=
    natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_one m hsf hm4
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra (m : ℚ) 0
  have hG : G = realQuadEisenstein K k := by
    ext w; dsimp [G]; rw [realQuadEisenstein_def, hD]
  rw [hG]
  exact realQuadEisenstein_modular_relation K hd hk hz

/-- Rescaling identity when `m % 4 = 1`: `realQuadEisensteinPaper` equals `realQuadEisenstein`
evaluated at `z / 4`. -/
theorem realQuadEisensteinPaper_eq_realQuadEisenstein_div_four (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) (hm4 : m % 4 = 1) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    let K := QuadraticAlgebra ℚ (m : ℚ) 0
    realQuadEisensteinPaper K m k z = realQuadEisenstein K k (z / 4) := by
  open scoped Papers.arxiv_2407_03660 in
  intro K
  have hD : (NumberField.discr K).natAbs = m :=
    natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_one m hsf hm4
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra (m : ℚ) 0
  have hz4 : 0 < (z / 4).im := by
    rw [show z / 4 = ((1 / 4 : ℝ) : ℂ) * z by push_cast; ring, Complex.im_ofReal_mul]
    positivity
  rw [realQuadEisensteinPaper_def, realQuadEisenstein_eq_one_sub_dedekindSteenSeries K hd k hz4,
    ← dedekindSteenSeries_div_four_of_finrank_eq_two_of_discr_eq K hd hD (1 - 2 * (k : ℂ)) hz,
    show -(1 - 2 * (k : ℂ)) = 2 * (k : ℂ) - 1 by ring]
  ring

/-- **Counterexample to literal Corollary 2.7 on `ℚ(√5)`**: for `F = QuadraticAlgebra ℚ 5 0`
(`m = 5`) and every `1 ≤ k`, the literal `D = 4 * 5` transformation formula for `G_{F, 2k}` fails.
-/
theorem cor_2_7_false_quadraticAlgebra_five {k : ℕ} (hk : 1 ≤ k) :
    ¬ (∀ z : ℂ, 0 < z.im →
      let F := QuadraticAlgebra ℚ 5 0
      (Complex.I * z) ^ (2 * k) * realQuadEisensteinPaper F 5 k z =
        realQuadEisensteinPaper F 5 k (-1 / z)) := by
  open scoped Papers.arxiv_2407_03660 in
  intro hfalse
  set F := QuadraticAlgebra ℚ 5 0
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra 5 0
  have hsf : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hm4 : (5 : ℕ) % 4 = 1 := by decide
  let _ : Fact (¬ IsSquare ((5 : ℕ) : ℚ)) := fact_not_isSquare_natCast_rat (by decide) hsf
  have hsc_fn : ∀ {w : ℂ}, 0 < w.im →
      realQuadEisensteinPaper F 5 k w = realQuadEisenstein F k (w / 4) := fun {w} hw ↦
    realQuadEisensteinPaper_eq_realQuadEisenstein_div_four 5 hsf hm4 k hw
  have hG_lim :
      Tendsto (fun y : ℝ ↦ realQuadEisenstein F k (Complex.I * (y : ℂ))) atTop (𝓝 1) := by
    have h1 := tendsto_dedekindSteenSeries_mul_I_atTop F (1 - 2 * (k : ℂ))
    have h0 : Tendsto (fun y : ℝ ↦
        1 - dedekindSteenSeries F (1 - 2 * (k : ℂ)) (Complex.I * (y : ℂ)) /
          (deriv (dedekindZetaC F) 0 * dedekindZetaC F (1 - 2 * (k : ℂ)))) atTop
        (𝓝 (1 - 0 / (deriv (dedekindZetaC F) 0 * dedekindZetaC F (1 - 2 * (k : ℂ))))) :=
      tendsto_const_nhds.sub (h1.div_const _)
    rw [zero_div, sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (realQuadEisenstein_eq_one_sub_dedekindSteenSeries F hd k (by simpa using hy)).symm
  have hLHS_lim : Tendsto (fun y : ℝ ↦ realQuadEisensteinPaper F 5 k (Complex.I * (y : ℂ)))
      atTop (𝓝 1) := by
    have hdiv4 : Tendsto (fun y : ℝ ↦ y / 4) atTop atTop := by
      simpa [div_eq_mul_inv] using
        tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
    refine (hG_lim.comp hdiv4).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
    dsimp only [Function.comp_def]
    rw [hsc_fn hy_im, show Complex.I * (y : ℂ) / 4 = Complex.I * ((y / 4 : ℝ) : ℂ) by
      push_cast; ring]
  have hRHS_lim : Tendsto (fun y : ℝ ↦ realQuadEisensteinPaper F 5 k (Complex.I * (y : ℂ)))
      atTop (𝓝 ((16 : ℂ) ^ k)) := by
    have hlim16 := (hG_lim.comp (tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 4))).const_mul ((16 : ℂ) ^ k)
    rw [mul_one] at hlim16
    refine hlim16.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
    have hy_inv_im : 0 < (-1 / (Complex.I * (y : ℂ))).im := im_neg_one_div_pos' hy_im
    have hw_im : 0 < (Complex.I * ((1 / (4 * y) : ℝ) : ℂ)).im := by
      simpa using one_div_pos.mpr (by positivity : 0 < 4 * y)
    have hf := hfalse (Complex.I * (y : ℂ)) hy_im
    dsimp only at hf
    have hsc := hsc_fn hy_inv_im
    have hinv_div4 : (-1 / (Complex.I * (y : ℂ))) / 4 =
        Complex.I * ((1 / (4 * y) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.I_ne_zero, hy_ne]; rw [Complex.I_sq]
    rw [hinv_div4] at hsc
    have htrue := realQuadEisenstein_modular_relation F hd hk hw_im
    have hEv : Even (2 * k) := ⟨k, by omega⟩
    have hpow_w : (Complex.I * (Complex.I * ((1 / (4 * y) : ℝ) : ℂ))) ^ (2 * k) =
        ((4 * (y : ℂ)) ^ (2 * k))⁻¹ := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_pow, hEv.neg_one_pow, one_mul]
      push_cast; rw [div_pow, one_pow, one_div]
    have hpow_lhs : (Complex.I * (Complex.I * (y : ℂ))) ^ (2 * k) = (y : ℂ) ^ (2 * k) := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_pow, hEv.neg_one_pow, one_mul]
    rw [neg_one_div_I_mul_inv (by positivity : 4 * y ≠ 0), hpow_w] at htrue
    rw [hsc, hpow_lhs] at hf
    rw [← hf] at htrue
    have h4y_pow : (4 * (y : ℂ)) ^ (2 * k) = (16 : ℂ) ^ k * (y : ℂ) ^ (2 * k) := by
      rw [mul_pow, pow_mul (4 : ℂ) 2 k, show (4 : ℂ) ^ 2 = 16 by norm_num]
    have hyp_ne : (y : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hy_ne
    have h16_ne : (16 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    dsimp only [Function.comp_def, id_eq]
    rw [← htrue, h4y_pow]
    field_simp [hyp_ne, h16_ne]
    ring
  have h16_eq : (1 : ℂ) = (16 : ℂ) ^ k := tendsto_nhds_unique hLHS_lim hRHS_lim
  have h16_nat : (1 : ℕ) = 16 ^ k := by
    exact_mod_cast (by simpa using h16_eq : ((1 : ℕ) : ℂ) = ((16 ^ k : ℕ) : ℂ))
  have h16_gt : 1 < 16 ^ k := one_lt_pow₀ (by decide : 1 < 16) (by omega)
  omega

/-! ### Intended-domain non-vacuity witness: `ℚ(√2)` (`k = 1`, `z = i`) and `ℚ` (`k = 3`) -/

/-- **Intended-domain witness**: jointly instantiates Theorem 2.3, repaired Corollary 2.4
(`m = 2`), Theorem 2.5, and repaired Corollary 2.7 on the real quadratic field `ℚ(√2)`
(`QuadraticAlgebra ℚ 2 0`, `k = 1`, `z = Complex.I`), together with Corollary 2.6 and Remark 3
on `ℚ` (`k = 3`). -/
theorem quadraticAlgebra_two_witness :
    (NumberField.discr (QuadraticAlgebra ℚ 2 0)).natAbs = 4 * 2 ∧
    (transformedSeriesPos (QuadraticAlgebra ℚ 2 0) 1 Complex.I =
      (-1 : ℂ) ^ (1 * (nrRealPlaces (QuadraticAlgebra ℚ 2 0) + 1)) * Complex.I ^ 2 *
        transformedSeriesPos (QuadraticAlgebra ℚ 2 0) 1 (-1 / Complex.I) +
        resTermNegOdd (QuadraticAlgebra ℚ 2 0) 1 1 Complex.I) ∧
    (let K := QuadraticAlgebra ℚ 2 0
     let S : ℂ → ℂ := fun w ↦
       2 * ∑' n : ℕ, generalizedDivisor K (-3) (n + 1) *
         Complex.besselK 0 (2 * (Real.pi : ℂ) *
           (((n + 1 : ℕ) : ℂ) * w / (2 : ℂ)) ^ (1 / 2 : ℂ) *
           Complex.exp (-Complex.I * Real.pi / 4)) -
         deriv (dedekindZetaC K) 0 * dedekindZetaC K 3 -
         (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 4 *
           (Complex.I * (2 : ℂ) / ((Real.pi : ℂ) ^ 2 * w))
     S Complex.I = (-1 : ℂ) * Complex.I ^ 2 * S (-1 / Complex.I) +
       limUnder (𝓝[≠] (-1 : ℂ)) (fun s ↦ deriv (fun w ↦ (w + 1) ^ 2 *
         (lambdaProd K 1 w * (-Complex.I * Complex.I) ^ (-w))) s)) ∧
    (Complex.I ^ 2 *
        (dedekindSteenSeries (QuadraticAlgebra ℚ 2 0) (-1) Complex.I -
          (zetaZeroLeadCoeff (QuadraticAlgebra ℚ 2 0) : ℂ) *
            dedekindZetaC (QuadraticAlgebra ℚ 2 0) (-1)) =
      (-1 : ℂ) ^ (1 * (nrRealPlaces (QuadraticAlgebra ℚ 2 0) + 1)) *
        (dedekindSteenSeries (QuadraticAlgebra ℚ 2 0) (-1) (-1 / Complex.I) -
          (zetaZeroLeadCoeff (QuadraticAlgebra ℚ 2 0) : ℂ) *
            dedekindZetaC (QuadraticAlgebra ℚ 2 0) (-1))) ∧
    (deriv (dedekindZetaC (QuadraticAlgebra ℚ 2 0)) 0 *
        dedekindZetaC (QuadraticAlgebra ℚ 2 0) (-1) ≠ 0 ∧
      (Complex.I * Complex.I) ^ 2 *
        realQuadEisensteinPaper (QuadraticAlgebra ℚ 2 0) 2 1 Complex.I =
        realQuadEisensteinPaper (QuadraticAlgebra ℚ 2 0) 2 1 (-1 / Complex.I)) ∧
    (dedekindSteenSeries ℚ (-5) Complex.I =
      (zetaZeroLeadCoeff ℚ : ℂ) * dedekindZetaC ℚ (-5) ∧
      ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) =
        (bernoulli 6 : ℂ) / 12) := by
  open scoped Papers.arxiv_2407_03660 in
  set K := QuadraticAlgebra ℚ 2 0
  have hI : 0 < Complex.I.im := by simp
  have hsf : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
  have hm4 : (2 : ℕ) % 4 = 2 ∨ (2 : ℕ) % 4 = 3 := Or.inl (by decide)
  have hd : Module.finrank ℚ K = 2 := finrank_quadraticAlgebra 2 0
  let _ : Fact (¬ IsSquare ((2 : ℕ) : ℚ)) := fact_not_isSquare_natCast_rat (by decide) hsf
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · have h := transformedSeriesPos_modular_relation_nat K (k := 1) le_rfl hI
    have heven : ∑ j ∈ Finset.Icc 1 (1 - 1), resTermNegEven K ((1 : ℕ) : ℤ) j Complex.I = 0 := by
      simp
    rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, add_zero, heven, add_zero,
      Finset.Icc_self, Finset.sum_singleton] at h
    simpa using h
  · have h : let S : ℂ → ℂ := fun w ↦
        2 * ∑' n : ℕ, generalizedDivisor K (-(2 * ((1 : ℕ) : ℂ) + 1)) (n + 1) *
          Complex.besselK 0 (2 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * w / ((2 : ℕ) : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
          deriv (dedekindZetaC K) 0 * dedekindZetaC K (2 * ((1 : ℕ) : ℂ) + 1) -
          (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * ((1 : ℕ) : ℂ) + 2) *
            (Complex.I * ((2 : ℕ) : ℂ) / ((Real.pi : ℂ) ^ 2 * w))
      S Complex.I = (-1 : ℂ) ^ 1 * Complex.I ^ (2 * 1) * S (-1 / Complex.I) +
        ∑ j ∈ Finset.Icc (1 : ℕ) 1, limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
          deriv (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ 2 *
            (lambdaProd K ((1 : ℕ) : ℤ) w * (-Complex.I * Complex.I) ^ (-w))) s) :=
      cor_2_4_of_mod_four_ne_one 2 hsf hm4 (k := 1) le_rfl hI
    dsimp only at h
    rw [Finset.Icc_self, Finset.sum_singleton, show ((2 : ℕ) : ℂ) = 2 by norm_num,
      show -(2 * ((1 : ℕ) : ℂ) + 1) = -3 by norm_num,
      show 2 * ((1 : ℕ) : ℂ) + 1 = 3 by norm_num, show 2 * ((1 : ℕ) : ℂ) + 2 = 4 by norm_num,
      pow_one, show (2 : ℕ) * 1 = 2 by rfl, show -(2 * ((1 : ℕ) : ℂ) - 1) = -1 by norm_num,
      show ((1 : ℕ) : ℤ) = 1 by rfl] at h
    have hfun : (fun w : ℂ ↦ (w + 2 * ((1 : ℕ) : ℂ) - 1) ^ 2 *
        (lambdaProd K 1 w * (-Complex.I * Complex.I) ^ (-w))) =
        fun w : ℂ ↦ (w + 1) ^ 2 * (lambdaProd K 1 w * (-Complex.I * Complex.I) ^ (-w)) := by
      ext w; push_cast; ring
    rw [hfun] at h
    exact h
  · have hthm := dedekindSteenSeries_neg_modular_relation_of_isTotallyReal K (k := 1) le_rfl hI
    have hne : ¬ (1 = 1 ∧ nrRealPlaces K = 1) := by
      rw [nrRealPlaces_eq_two_of_isTotallyReal K hd]; omega
    rw [ite_eq_right hne, add_zero, show (2 : ℕ) * 1 = 2 by rfl,
      show 1 - 2 * ((1 : ℕ) : ℂ) = -1 by norm_num] at hthm
    exact hthm
  · obtain ⟨hd0, hζ0⟩ := realQuadEisenstein_denom_ne_zero K hd (k := 1) le_rfl
    have hcor : (Complex.I * Complex.I) ^ (2 * 1) * realQuadEisensteinPaper K 2 1 Complex.I =
        realQuadEisensteinPaper K 2 1 (-1 / Complex.I) :=
      cor_2_7_of_mod_four_ne_one 2 hsf hm4 (k := 1) le_rfl hI
    rw [show (2 : ℕ) * 1 = 2 by rfl] at hcor
    rw [show 1 - 2 * ((1 : ℕ) : ℂ) = -1 by norm_num] at hζ0
    exact ⟨mul_ne_zero hd0 hζ0, hcor⟩
  · have hr₁ : nrRealPlaces ℚ = 1 :=
      (NumberField.IsTotallyReal.finrank ℚ).symm.trans (Module.finrank_self ℚ)
    have hc26 := dedekindSteenSeries_I_of_isTotallyReal_of_odd ℚ (by rw [hr₁]; exact odd_one)
      (k := 3) (by omega) (by decide) (by omega)
    have hgr := glaisher_ramanujan_I_rat (k := 3) le_rfl (by decide)
    have hgr' := hgr.1.trans hgr.2
    rw [show 1 - 2 * ((3 : ℕ) : ℂ) = -5 by norm_num] at hc26
    rw [show 2 * 3 - 1 = 5 by rfl, show 2 * 3 = 6 by rfl,
      show (4 * ((3 : ℕ) : ℂ)) = 12 by norm_num] at hgr'
    exact ⟨hc26, hgr'⟩

end Papers.arxiv_2407_03660

end
