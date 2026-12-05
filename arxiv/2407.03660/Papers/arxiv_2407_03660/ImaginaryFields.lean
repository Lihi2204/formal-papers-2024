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

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Papers.arxiv_2407_03660.MainTheorem
public import Papers.arxiv_2407_03660.QuadraticFields
public import Papers.arxiv_2407_03660.RationalRamanujan
public import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Transformation Formulae for Imaginary Number Fields

This module formalizes Subsection 2.2 ("Transformation formulae for imaginary number fields") of
Bansal–Maji (`main.tex`, `arXiv:2407.03660`, lines 518–623 and
1183–1238), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 2.8 (`\label{k>0 and imaginary field}`)**: specialization of the modular
   transformation of $\mathfrak{F}_{K, 2k+1}(z)$ to totally complex number fields $K$ ($r_1 = 0$,
   $d = 2r_2$) for both $k > 0$ and $k < 0$.
2. **Closed-form quadratic imaginary residues and repaired Corollary 2.9**: explicit evaluations of
   $\mathfrak{R}_0(z)$, $\mathfrak{R}_{-(2j-1)}(z)$, and $\mathfrak{R}_{-2j}(z)$ for totally
   complex quadratic fields, the repaired Corollary 2.9 in general and for
   $\mathbb{Q}(\sqrt{-m})$ ($m \not\equiv 3 \pmod 4$ vs $m \equiv 3 \pmod 4$), together with
   disproofs of the literal second-derivative formula on $\mathbb{Q}(i)$ and the literal $D = 4m$
   formula on $\mathbb{Q}(\sqrt{-3})$.
3. **Repaired Corollary 2.10 (`k = -1`, $r_2 = 1$)**: modular transformation and $z = i$ evaluation
   for imaginary quadratic fields ($|D_F|$ general, $m \not\equiv 3 \pmod 4$, and
   $m \equiv 3 \pmod 4$), plus disproofs of the literal $D = 4m$ formulas on
   $\mathbb{Q}(\sqrt{-3})$.
4. **Corollary 2.11 and repaired Remark 4**: sum-free modular relation for $(k, r_2) \neq (1, 1)$,
   exact $z = i$ evaluation for odd $r_2$, imaginary quadratic specializations ($k \ge 2$), and
   disproof of the literal $D = 4m$ evaluation on $\mathbb{Q}(\sqrt{-3})$.
5. **Non-vacuity witness**: joint instantiation of Theorems 2.8, Corollary 2.9, Corollary 2.10,
   Corollary 2.11, and Remark 4 on $\mathbb{Q}(i)$ (`QuadraticAlgebra ℚ (-1) 0`).

## Source correspondence

* `main.tex` (`arXiv:2407.03660`):
  * Theorem 2.8 (`\label{k>0 and imaginary field}`, lines 521–555, proof lines 1183–1185):
    `transformedSeriesPos_of_isTotallyComplex`,
    `dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex`,
    `transformedSeriesNeg_of_isTotallyComplex`, `resTermNegCase_of_isTotallyComplex`,
    `dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex`.
  * Corollary 2.9 (`\label{k>0 and quadratic imaginary field}`, lines 559–577, proof lines
    1187–1211): `resTermZero_of_isTotallyComplex_of_finrank_eq_two`,
    `resTermNegOdd_of_isTotallyComplex_of_finrank_eq_two`,
    `resTermNegEven_of_isTotallyComplex_of_finrank_eq_two`, repaired Corollary 2.9 variants,
    `cor_2_9_false_deriv2_quadraticAlgebra_neg_one`, and
    `cor_2_9_false_discr_quadraticAlgebra_neg_three`.
  * Corollary 2.10 (`\label{For k=-1,  r_2=1}`, lines 581–595, proof lines 1213–1233): repaired
    Corollary 2.10 variants, `cor_2_10_false_at_I_quadraticAlgebra_neg_three`, and
    `cor_2_10_false_modular_quadraticAlgebra_neg_three`.
  * Corollary 2.11 (`\label{k<0 and imaginary field}`, lines 597–607, proof lines 1236–1238) and
    Remark 4 (`\label{when r_2=1}`, lines 608–622):
    `dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex_of_ne`,
    `dedekindSteenSeries_I_of_isTotallyComplex_of_odd`, repaired Remark 4 variants, and
    `remark_4_false_quadraticAlgebra_neg_three`.

## Formalization notes

* In Corollary 2.9 of `arXiv:2407.03660` (lines 571, 1199), $\mathfrak{R}_0(z)$ is written with
  $\frac{\mathrm{d}^2}{\mathrm{d}s^2}\bigl(s^2 \Lambda_{\mathbb{F}, k}(s) (-iz)^{-s}\bigr)$
  instead of the first derivative $\frac{\mathrm{d}}{\mathrm{d}s}$ (`r₂ = 1`).
* In Corollaries 2.9, 2.10, and Remark 4 of `arXiv:2407.03660`, $|D_{\mathbb{Q}(\sqrt{-m})}|$ is
  specialized unconditionally as $4m$, whereas $|D_{\mathbb{Q}(\sqrt{-m})}| = m$ when
  $m \equiv 3 \pmod 4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti.LFunctions
open scoped BigOperators Topology

/-! ### Theorem 2.8: Transformation formulae for totally complex number fields -/

/-- For a totally complex number field `K`, `resTermOne K k z` uses `2 * nrComplexPlaces K` in the
power of `2 * π`. -/
theorem resTermOne_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (k : ℤ) (z : ℂ) :
    resTermOne K k z =
      (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
        (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
          ((2 * (Real.pi : ℂ)) ^ (2 * nrComplexPlaces K) * z)) := by
  rw [resTermOne_def, NumberField.IsTotallyComplex.finrank]

/-- For a totally complex number field `K`, `resTermNegOdd K k j z` reduces to the
`(nrComplexPlaces K - 1)`-st iterated derivative limit of order `nrComplexPlaces K`. -/
theorem resTermNegOdd_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegOdd K k j z =
      ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
          iteratedDeriv (nrComplexPlaces K - 1)
            (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ nrComplexPlaces K *
              (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by
  rw [resTermNegOdd_def, NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]

/-- For a totally complex number field `K`, `1 ≤ nrComplexPlaces K`, so `resTermNegEven K k j z`
unfolds directly to the `(nrComplexPlaces K - 1)`-st iterated derivative limit. -/
theorem resTermNegEven_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegEven K k j z =
      ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (-2 * (j : ℂ))) (fun s ↦
          iteratedDeriv (nrComplexPlaces K - 1)
            (fun w ↦ (w + 2 * (j : ℂ)) ^ nrComplexPlaces K *
              (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by
  refine resTermNegEven_of_pos K ?_ k j z
  have := NumberField.IsTotallyComplex.finrank (K := K)
  have : 0 < Module.finrank ℚ K := Module.finrank_pos; omega

/-- **Theorem 2.8 (`k > 0`, `transformedSeriesPos` form)**: for a totally complex number field `K`,
`1 ≤ k`, and `0 < z.im`,
$\mathfrak{S}_{K, 2k+1}(z) = (-1)^{k + r_2} z^{2k} \mathfrak{S}_{K, 2k+1}(-1/z) +
\sum_{j=1}^k \mathfrak{R}_{-(2j-1)}(z) + \sum_{j=1}^{k-1} \mathfrak{R}_{-2j}(z)$. -/
theorem transformedSeriesPos_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    transformedSeriesPos K (k : ℤ) z =
      (-1 : ℂ) ^ (k + nrComplexPlaces K) * z ^ (2 * k) *
        transformedSeriesPos K (k : ℤ) (-1 / z) +
      (∑ j ∈ Finset.Icc 1 k, resTermNegOdd K (k : ℤ) j z) +
      (∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven K (k : ℤ) j z) := by
  have h := transformedSeriesPos_modular_relation_nat K hk hz
  rwa [NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, zero_add, mul_one] at h

/-- **Theorem 2.8 (`k > 0`, expanded form)**: for a totally complex number field `K`, `1 ≤ k`,
and `0 < z.im`, full expansion of the `k > 0` modular relation with `r₁ = 0` and `d = 2 r₂`. -/
theorem dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyComplex K] {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) :
    dedekindSteenSeries K (2 * (k : ℂ) + 1) z - resTermZero K (k : ℤ) z -
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
            ((2 * (Real.pi : ℂ)) ^ (2 * nrComplexPlaces K) * z)) =
      (-1 : ℂ) ^ (k + nrComplexPlaces K) * z ^ (2 * k) *
        (dedekindSteenSeries K (2 * (k : ℂ) + 1) (-1 / z) - resTermZero K (k : ℤ) (-1 / z) -
          (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
            (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
              ((2 * (Real.pi : ℂ)) ^ (2 * nrComplexPlaces K) * (-1 / z)))) +
      (∑ j ∈ Finset.Icc 1 k,
        ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
          limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
            iteratedDeriv (nrComplexPlaces K - 1)
              (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ nrComplexPlaces K *
                (lambdaProd K (k : ℤ) w * (-Complex.I * z) ^ (-w))) s)) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
          limUnder (𝓝[≠] (-2 * (j : ℂ))) (fun s ↦
            iteratedDeriv (nrComplexPlaces K - 1)
              (fun w ↦ (w + 2 * (j : ℂ)) ^ nrComplexPlaces K *
                (lambdaProd K (k : ℤ) w * (-Complex.I * z) ^ (-w))) s)) := by
  have h := transformedSeriesPos_of_isTotallyComplex K hk hz
  simp only [transformedSeriesPos_def, resTermOne_of_isTotallyComplex,
    resTermNegOdd_of_isTotallyComplex, resTermNegEven_of_isTotallyComplex] at h
  exact h

/-- **Theorem 2.8 (`k < 0`, `transformedSeriesNeg` form)**: for a totally complex number field `K`,
`k < 0`, and `0 < z.im`,
$\mathfrak{U}_{K, 2k+1}(z) = (-1)^{k + r_2} z^{2k} \mathfrak{U}_{K, 2k+1}(-1/z) +
\mathfrak{R}(z)$. -/
theorem transformedSeriesNeg_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] {k : ℤ} (hk : k < 0) {z : ℂ} (hz : 0 < z.im) :
    transformedSeriesNeg K k z =
      (-1 : ℂ) ^ (k + (nrComplexPlaces K : ℤ)) * z ^ (2 * k) *
        transformedSeriesNeg K k (-1 / z) +
      resTermNegCase K k z := by
  have h := transformedSeriesNeg_modular_relation K hk hz
  rwa [NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, Nat.cast_zero, zero_add, mul_one] at h

/-- For a totally complex number field `K`, `resTermNegCase K k z` reduces to the single
`(k, r₂) = (-1, 1)` branch. -/
theorem resTermNegCase_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (k : ℤ) (z : ℂ) :
    resTermNegCase K k z =
      if k = -1 ∧ nrComplexPlaces K = 1 then
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 0 *
          ((NumberField.discr K).natAbs : ℂ) * Complex.I / ((2 * (Real.pi : ℂ)) ^ 2 * z)
      else 0 := by
  rw [resTermNegCase_def, NumberField.IsTotallyComplex.nrRealPlaces_eq_zero]
  have h01 : ¬ (k = -1 ∧ (0 : ℕ) = 1 ∧ nrComplexPlaces K = 0) := by omega
  rw [ite_eq_right h01]
  simp only [true_and]

/-- **Theorem 2.8 (`k < 0`, expanded form)**: for a totally complex number field `K`, `k < 0`,
and `0 < z.im`, explicit modular relation for
$\mathfrak{F}_{K, 2k+1}(z) - C_K \zeta_K^{(r_2)}(2k+1)/r_2!$. -/
theorem dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyComplex K] {k : ℤ} (hk : k < 0) {z : ℂ}
    (hz : 0 < z.im) :
    dedekindSteenSeries K (2 * (k : ℂ) + 1) z -
        (zetaZeroLeadCoeff K : ℂ) *
          iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (2 * (k : ℂ) + 1) /
          ((nrComplexPlaces K).factorial : ℂ) =
      (-1 : ℂ) ^ (k + (nrComplexPlaces K : ℤ)) * z ^ (2 * k) *
        (dedekindSteenSeries K (2 * (k : ℂ) + 1) (-1 / z) -
          (zetaZeroLeadCoeff K : ℂ) *
            iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (2 * (k : ℂ) + 1) /
            ((nrComplexPlaces K).factorial : ℂ)) +
      (if k = -1 ∧ nrComplexPlaces K = 1 then
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 0 *
          ((NumberField.discr K).natAbs : ℂ) * Complex.I / ((2 * (Real.pi : ℂ)) ^ 2 * z)
      else 0) := by
  have h := transformedSeriesNeg_of_isTotallyComplex K hk hz
  rwa [transformedSeriesNeg_def, transformedSeriesNeg_def,
    resTermNegCase_of_isTotallyComplex] at h

/-! ### Closed-form quadratic imaginary residues and repaired Corollary 2.9 -/

/-- For a totally complex quadratic field `F`, `resTermZero F k z` simplifies to the punctured
first-derivative limit at `s = 0` of `w ^ 2 * lambdaProd F k w * (-I * z) ^ (-w)`. -/
theorem resTermZero_of_isTotallyComplex_of_finrank_eq_two (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] (hd : Module.finrank ℚ F = 2) (k : ℤ) (z : ℂ) :
    resTermZero F k z =
      limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
        deriv (fun w ↦ w ^ 2 * (lambdaProd F k w * (-Complex.I * z) ^ (-w))) s) := by
  rw [resTermZero_def, nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]

private lemma not_int_of_ball_half_im (m : ℤ) {s : ℂ}
    (hball : s ∈ Metric.ball (m : ℂ) (1 / 2)) (hne : s ≠ (m : ℂ)) (n : ℤ) : s ≠ (n : ℂ) := by
  rintro rfl
  rw [Metric.mem_ball, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hball
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (by simp [h]))
  push_cast at hball; linarith

private lemma analyticAt_cpow_neg_const_im {u : ℂ} (hu : u ≠ 0) (s₀ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ u ^ (-w)) s₀ := by
  have heq : (fun w : ℂ ↦ u ^ (-w)) = fun w : ℂ ↦ Complex.exp (-Complex.log u * w) :=
    funext fun w ↦ by rw [Complex.cpow_def_of_ne_zero hu]; congr 1; ring
  rw [heq]; exact (Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)).analyticAt s₀

private lemma tendsto_sub_neg_nat_mul_Gamma_im (m : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - (-(m : ℂ))) * Complex.Gamma s) (𝓝[≠] (-(m : ℂ)))
      (𝓝 (((-1 : ℂ) ^ m * (m.factorial : ℂ))⁻¹)) := by
  have hcont : ContinuousAt (fun s : ℂ ↦ s - (-(m : ℂ))) (-(m : ℂ)) :=
    continuousAt_id.sub continuousAt_const
  have hmap : Tendsto (fun s : ℂ ↦ s - (-(m : ℂ))) (𝓝[≠] (-(m : ℂ))) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hs ↦ sub_ne_zero.mpr hs⟩
  have hslope : Tendsto (fun s : ℂ ↦ (s - (-(m : ℂ)))⁻¹ * (Complex.Gamma s)⁻¹)
      (𝓝[≠] (-(m : ℂ))) (𝓝 ((-1 : ℂ) ^ m * (m.factorial : ℂ))) := by
    refine ((Complex.hasDerivAt_inv_Gamma_neg_nat m).tendsto_slope_zero.comp hmap).congr'
      (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    dsimp [Function.comp]
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero, sub_zero, show -(m : ℂ) + (s - -(m : ℂ)) = s by
      ring]
  refine (hslope.inv₀ (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero))).congr'
    (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  dsimp; rw [mul_inv, inv_inv, inv_inv]

private lemma residue_lambdaProd_neg_nat_of_finrank_eq_two (F : Type*) [Field F] [NumberField F]
    (hd : Module.finrank ℚ F = 2) (k : ℤ) {m : ℕ}
    (hs2 : -(m : ℂ) + 2 * (k : ℂ) + 1 ≠ 1) (hζ0 : dedekindZetaC F (-(m : ℂ)) = 0)
    {z : ℂ} (hz : 0 < z.im) :
    TauCeti.Contour.residue
        (fun s ↦ lambdaProd F k s * (-Complex.I * z) ^ (-s)) (-(m : ℂ)) =
      deriv (dedekindZetaC F) (-(m : ℂ)) / ((m.factorial : ℂ) ^ 2) *
        dedekindZetaC F (-(m : ℂ) + 2 * (k : ℂ) + 1) *
        (-4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) ^ m := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hu : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
  have hD_pos : (0 : ℝ) < ((NumberField.discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
  set B : ℝ := (2 * Real.pi) ^ 2 / ((NumberField.discr F).natAbs : ℝ)
  have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < B).ne'
  have hm_ne_one : -(m : ℂ) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re, one_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hAn : ∀ᶠ s in 𝓝[≠] (-(m : ℂ)),
      AnalyticAt ℂ (fun w ↦ lambdaProd F k w * (-Complex.I * z) ^ (-w)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (-(m : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    exact (analyticAt_lambdaProd_of_not_int F k
      (not_int_of_ball_half_im (-(m : ℤ)) (by simpa using hball) (by simpa using hne))).mul
      (analyticAt_cpow_neg_const_im hu s)
  have hlim_G : Tendsto (fun s : ℂ ↦ ((s - (-(m : ℂ))) * Complex.Gamma s) ^ 2)
      (𝓝[≠] (-(m : ℂ))) (𝓝 (((m.factorial : ℂ) ^ 2)⁻¹)) := by
    have hpow := (tendsto_sub_neg_nat_mul_Gamma_im m).pow 2
    have hval : (((-1 : ℂ) ^ m * (m.factorial : ℂ))⁻¹) ^ 2 = ((m.factorial : ℂ) ^ 2)⁻¹ := by
      rw [inv_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rwa [hval] at hpow
  have hlim_ζ1 : Tendsto (fun s : ℂ ↦ (s - (-(m : ℂ)))⁻¹ * dedekindZetaC F s)
      (𝓝[≠] (-(m : ℂ))) (𝓝 (deriv (dedekindZetaC F) (-(m : ℂ)))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp (analyticOnNhd_dedekindZetaC_compl_one (K := F)
      (-(m : ℂ)) hm_ne_one).differentiableAt.hasDerivAt).congr'
      (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    simp only [slope_def_field, hζ0, sub_zero, div_eq_inv_mul]
  have hlim_ζ2 : Tendsto (fun s : ℂ ↦ dedekindZetaC F (s + 2 * (k : ℂ) + 1))
      (𝓝[≠] (-(m : ℂ))) (𝓝 (dedekindZetaC F (-(m : ℂ) + 2 * (k : ℂ) + 1))) :=
    (ContinuousAt.comp (g := dedekindZetaC F) (f := fun s : ℂ ↦ s + 2 * (k : ℂ) + 1)
      (analyticOnNhd_dedekindZetaC_compl_one (K := F) _ hs2).continuousAt
      ((continuousAt_id.add continuousAt_const).add continuousAt_const)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_B : Tendsto (fun s : ℂ ↦ (B : ℂ) ^ (-s)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((B : ℂ) ^ (m : ℂ))) := by
    simpa [neg_neg] using (analyticAt_cpow_neg_const_im hB_ne
      (-(m : ℂ))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_u : Tendsto (fun s : ℂ ↦ (-Complex.I * z) ^ (-s)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-Complex.I * z) ^ (m : ℂ))) := by
    simpa [neg_neg] using (analyticAt_cpow_neg_const_im hu
      (-(m : ℂ))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (((hlim_G.mul hlim_ζ1).mul hlim_ζ2).mul hlim_B).mul hlim_u
  refine (residue_eq_of_tendsto_mul_sub hAn (hprod.congr' ?_)).trans ?_
  · filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (-(m : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    have hnotint := not_int_of_ball_half_im (-(m : ℤ)) (by simpa using hball) (by simpa using hne)
    rw [lambdaProd_eq_of_ne_poles F k (by simpa using hnotint 1)
      (fun h ↦ hnotint (-2 * k) (by push_cast; linear_combination h))
      (fun r ↦ by simpa using hnotint (-r)), hd]
    dsimp [B]
    rw [show (((2 * Real.pi) ^ 2 / ((NumberField.discr F).natAbs : ℝ) : ℝ) : ℂ) = (B : ℂ) from rfl]
    field_simp [sub_ne_zero.mpr hne]
  · have hB_eq : (B : ℂ) = 4 * (Real.pi : ℂ) ^ 2 / ((NumberField.discr F).natAbs : ℂ) := by
      dsimp [B]; push_cast; ring
    have hmul : (4 * (Real.pi : ℂ) ^ 2 / ((NumberField.discr F).natAbs : ℂ)) ^ m *
        (-Complex.I * z) ^ m =
        (-4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) ^ m := by
      rw [← mul_pow]; congr 1; ring
    rw [Complex.cpow_natCast, Complex.cpow_natCast, hB_eq,
      mul_assoc _ ((4 * (Real.pi : ℂ) ^ 2 / ((NumberField.discr F).natAbs : ℂ)) ^ m), hmul]; ring

/-- Explicit evaluation of `resTermNegOdd F k j z` for a totally complex quadratic field `F`
(`1 ≤ j`, `(j : ℤ) ≤ k`, `0 < z.im`). -/
theorem resTermNegOdd_of_isTotallyComplex_of_finrank_eq_two (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] (hd : Module.finrank ℚ F = 2) {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) {z : ℂ} (hz : 0 < z.im) :
    resTermNegOdd F k j z =
      -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
        dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) ^
          (2 * j - 1) := by
  set m : ℕ := 2 * j - 1
  have hm_cast : (m : ℂ) = 2 * (j : ℂ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
  have hneg_m : -(m : ℂ) = 1 - 2 * (j : ℂ) := by rw [hm_cast]; ring
  have hs2 : -(m : ℂ) + 2 * (k : ℂ) + 1 ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; rw [hneg_m] at hre
    simp only [sub_re, add_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
      mul_zero, sub_zero, intCast_re] at hre
    have : 2 * (k : ℤ) - 2 * (j : ℤ) + 2 = 1 :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  have hζ0 : dedekindZetaC F (-(m : ℂ)) = 0 := by
    simpa [iteratedDeriv_zero, hm_cast] using iteratedDeriv_dedekindZetaC_neg_odd_eq_zero F hj1
      (m := 0) (by rw [nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd]; omega)
  rw [resTermNegOdd_eq_residue F hj1 hjk hz, show -(2 * (j : ℂ) - 1) = -(m : ℂ) by rw [hm_cast],
    residue_lambdaProd_neg_nat_of_finrank_eq_two F hd k hs2 hζ0 hz, hneg_m,
    show -4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ) =
      (-1 : ℂ) * (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) by
      ring, mul_pow, show (-1 : ℂ) ^ m = -1 by
      rw [show m = 2 * (j - 1) + 1 by dsimp [m]; omega, pow_add, pow_mul]; norm_num,
    show 1 - 2 * (j : ℂ) + 2 * (k : ℂ) + 1 = 2 * (k : ℂ) - 2 * (j : ℂ) + 2 by ring]
  ring

/-- Explicit evaluation of `resTermNegEven F k j z` for a totally complex quadratic field `F`
(`1 ≤ j`, `(j : ℤ) ≤ k - 1`, `0 < z.im`). -/
theorem resTermNegEven_of_isTotallyComplex_of_finrank_eq_two (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] (hd : Module.finrank ℚ F = 2) {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1) {z : ℂ} (hz : 0 < z.im) :
    resTermNegEven F k j z =
      deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
        dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) ^
          (2 * j) := by
  set m : ℕ := 2 * j
  have hm_cast : -(m : ℂ) = -2 * (j : ℂ) := by dsimp [m]; push_cast; ring
  have hs2 : -(m : ℂ) + 2 * (k : ℂ) + 1 ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; rw [hm_cast] at hre
    simp only [add_re, mul_re, neg_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero, intCast_re, one_re] at hre
    have : 2 * (k : ℤ) - 2 * (j : ℤ) + 1 = 1 :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  have hζ0 : dedekindZetaC F (-(m : ℂ)) = 0 := by
    simpa [iteratedDeriv_zero, ← hm_cast] using iteratedDeriv_dedekindZetaC_neg_even_eq_zero F hj1
      (m := 0) (by rw [nrRealPlaces_eq_zero_of_isTotallyComplex F,
        nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd]; omega)
  rw [resTermNegEven_eq_residue F hj1 hjk hz, show -2 * (j : ℂ) = -(m : ℂ) from hm_cast.symm,
    residue_lambdaProd_neg_nat_of_finrank_eq_two F hd k hs2 hζ0 hz, hm_cast,
    show -4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ) =
      (-1 : ℂ) * (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) by
      ring, mul_pow, show (-1 : ℂ) ^ m = 1 by dsimp [m]; rw [pow_mul, neg_one_sq, one_pow],
    one_mul, show -2 * (j : ℂ) + 2 * (k : ℂ) + 1 = 2 * (k : ℂ) - 2 * (j : ℂ) + 1 by ring]

private lemma im_neg_one_div_pos_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im,
    show -(-z.im / Complex.normSq z) = z.im / Complex.normSq z by ring]
  exact div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)

/-- **Repaired Corollary 2.9 (general totally complex quadratic fields)**: for
`[IsTotallyComplex F]`, `Module.finrank ℚ F = 2`, `1 ≤ k`, and `0 < z.im`, exact `K_0`-series
modular relation using `|D_F|` and the first-derivative limit `resTermZero F k z`. -/
theorem dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (hd : Module.finrank ℚ F = 2) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (4 * Real.pi *
            (((n + 1 : ℕ) : ℂ) * z / ((NumberField.discr F).natAbs : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
        resTermZero F (k : ℤ) z -
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
          (Complex.I * ((NumberField.discr F).natAbs : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * z))) =
      (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) *
        (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
            Complex.besselK 0 (4 * Real.pi *
              (((n + 1 : ℕ) : ℂ) * (-1 / z) / ((NumberField.discr F).natAbs : ℂ)) ^
                (1 / 2 : ℂ) *
              Complex.exp (-Complex.I * Real.pi / 4)) -
          resTermZero F (k : ℤ) (-1 / z) -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * ((NumberField.discr F).natAbs : ℂ) /
              (4 * (Real.pi : ℂ) ^ 2 * (-1 / z)))) +
      (∑ j ∈ Finset.Icc 1 k,
        -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
          (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) ^
            (2 * j - 1)) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
          (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / ((NumberField.discr F).natAbs : ℂ)) ^
            (2 * j)) := by
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos_im hz
  have hmod := transformedSeriesPos_of_isTotallyComplex F hk hz
  rw [nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd, transformedSeriesPos_def,
    transformedSeriesPos_def, resTermOne_def, resTermOne_def, hd] at hmod
  simp only [Int.cast_natCast] at hmod
  rw [dedekindSteenSeries_of_finrank_eq_two F hd (2 * (k : ℂ) + 1) hz,
    dedekindSteenSeries_of_finrank_eq_two F hd (2 * (k : ℂ) + 1) hz_inv,
    show -(2 * (k : ℂ) + 1) = -2 * (k : ℂ) - 1 by ring,
    show (2 * (Real.pi : ℂ)) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 by ring] at hmod
  refine hmod.trans (congrArg₂ (· + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_))
    (Finset.sum_congr rfl fun j hj ↦ ?_))
  · rw [resTermNegOdd_of_isTotallyComplex_of_finrank_eq_two F hd (Finset.mem_Icc.mp hj).1
      (by exact_mod_cast (Finset.mem_Icc.mp hj).2) hz]; simp only [Int.cast_natCast]
  · rw [resTermNegEven_of_isTotallyComplex_of_finrank_eq_two F hd (Finset.mem_Icc.mp hj).1
      (by have := (Finset.mem_Icc.mp hj).2; omega) hz]; simp only [Int.cast_natCast]

private lemma dedekindSteenSeries_pos_modular_of_discr_eq_four_mul (F : Type*) [Field F]
    [NumberField F] [NumberField.IsTotallyComplex F] (hd : Module.finrank ℚ F = 2) {m : ℕ}
    (hD : (NumberField.discr F).natAbs = 4 * m) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) :
    (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (2 * Real.pi *
            (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
        resTermZero F (k : ℤ) z -
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
          (Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * z))) =
      (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) *
        (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
            Complex.besselK 0 (2 * Real.pi *
              (((n + 1 : ℕ) : ℂ) * (-1 / z) / (m : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-Complex.I * Real.pi / 4)) -
          resTermZero F (k : ℤ) (-1 / z) -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * (-1 / z)))) +
      (∑ j ∈ Finset.Icc 1 k,
        -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
          ((Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ)) ^ (2 * j - 1)) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
          ((Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ)) ^ (2 * j)) := by
  have hbes (w : ℂ) (hw : 0 < w.im) :=
    (dedekindSteenSeries_of_finrank_eq_two F hd (2 * (k : ℂ) + 1) hw).symm.trans
      (dedekindSteenSeries_of_finrank_eq_two_of_discr_eq_four_mul F hd hD (2 * (k : ℂ) + 1) hw)
  rw [show -(2 * (k : ℂ) + 1) = -2 * (k : ℂ) - 1 by ring] at hbes
  have hmod := dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    F hd hk hz
  rw [hbes z hz, hbes (-1 / z) (im_neg_one_div_pos_im hz), hD, Nat.cast_mul,
    Nat.cast_ofNat] at hmod
  have hr1 (w : ℂ) : Complex.I * (4 * (m : ℂ)) / (4 * (Real.pi : ℂ) ^ 2 * w) =
      Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * w) := by ring_nf
  simpa only [hr1, show 4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / (4 * (m : ℂ)) =
    (Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ) by ring_nf] using hmod

private lemma neg_one_pow_succ_mul_I_mul_pow (k : ℕ) (y : ℂ) :
    (-1 : ℂ) ^ (k + 1) * (Complex.I * y) ^ (2 * k) = -(y ^ (2 * k)) := by
  rw [pow_add, pow_one, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq, ← mul_assoc,
    mul_right_comm _ (-1 : ℂ), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]; ring

private lemma log_I_mul_ofReal {r : ℝ} (hr : 0 < r) :
    Complex.log (Complex.I * (r : ℂ)) = (Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
  rw [mul_comm, Complex.log_ofReal_mul hr Complex.I_ne_zero, Complex.log_I]

private lemma tendsto_ofReal_pow_inv_atTop {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) ^ n)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn))

private lemma tendsto_const_mul_inv_pow (C : ℂ) {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun y : ℝ ↦ C * ((y : ℂ) ^ p)⁻¹) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.mul (tendsto_ofReal_pow_inv_atTop hp)

private lemma tendsto_finset_sum_zero_im {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun y ↦ ∑ i ∈ s, f i y) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Repaired Corollary 2.10 (`k = -1`, general imaginary quadratic fields) -/

/-- **Repaired Corollary 2.10 (`k = -1`, general totally complex quadratic field)**: for
`[IsTotallyComplex F]`, `Module.finrank ℚ F = 2`, and `0 < z.im`,
`z ^ 2 * U_{F, -1}(z) = U_{F, -1}(-1 / z) + H_F * ζ_F(0) * i * z * |D_F| / (4 * π ^ 2)`. -/
theorem dedekindSteenSeries_neg_one_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (hd : Module.finrank ℚ F = 2) {z : ℂ} (hz : 0 < z.im) :
    z ^ 2 *
        (dedekindSteenSeries F (-1) z - dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1)) =
      (dedekindSteenSeries F (-1) (-1 / z) -
          dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1)) +
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * Complex.I * z *
          ((NumberField.discr F).natAbs : ℂ) / (4 * (Real.pi : ℂ) ^ 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hmod := dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex F (k := -1)
    (by omega) hz
  rw [nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd, iteratedDeriv_one,
    Nat.factorial_one, Nat.cast_one, div_one,
    zetaZeroLeadCoeff_eq_eval_zero_of_isTotallyComplex_of_finrank_eq_two F hd,
    ite_eq_left ⟨rfl, rfl⟩] at hmod
  simp only [Int.cast_neg, Int.cast_one, Nat.cast_one] at hmod
  have hmul := congrArg (z ^ 2 * ·) hmod
  rw [show 2 * (-1 : ℂ) + 1 = -1 by ring, show (-1 : ℂ) ^ (-1 + (1 : ℤ)) = 1 by norm_num,
    one_mul, mul_add, ← mul_assoc, show z ^ 2 * z ^ (2 * (-1 : ℤ)) = 1 by
      rw [show (2 : ℤ) * (-1 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero 2 hz0)],
    one_mul, show (2 * (Real.pi : ℂ)) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 by ring] at hmul
  field_simp [hz0, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at hmul ⊢
  linear_combination hmul

/-- **Repaired Corollary 2.10 (`k = -1`, `z = i`, general totally complex quadratic field)**:
`2 * ∑_{n=1}^∞ σ_{F, 1}(n) K_0(4π √(n / |D_F|)) = ζ_F(0) ζ_F'(-1) + H_F ζ_F(0) |D_F| / (8π²)`.
-/
theorem dedekindSteenSeries_neg_one_I_of_isTotallyComplex_of_finrank_eq_two
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (hd : Module.finrank ℚ F = 2) :
    ((2 * ∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
      Real.besselK 0 (4 * Real.pi *
        Real.sqrt (((n + 1 : ℕ) : ℝ) / ((NumberField.discr F).natAbs : ℝ))) : ℝ) : ℂ) =
      dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) +
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 *
          ((NumberField.discr F).natAbs : ℂ) / (8 * (Real.pi : ℂ) ^ 2) := by
  have hmod := dedekindSteenSeries_neg_one_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    F hd (by simp : (0 : ℝ) < Complex.I.im)
  rw [show (-1 : ℂ) / Complex.I = Complex.I by field_simp [Complex.I_ne_zero]; rw [Complex.I_sq],
    Complex.I_sq, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I] at hmod
  have hbes := dedekindSteenSeries_I_of_finrank_eq_two F hd (-1)
  rw [show ((-1 : ℝ) : ℂ) = -1 by push_cast; rfl, neg_neg] at hbes
  rw [← hbes]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at hmod ⊢
  linear_combination -hmod

/-! ### Corollary 2.11 and general Remark 4 (`k < 0`, `(k, r₂) ≠ (1, 1)`) -/

/-- **Corollary 2.11 (`\label{k<0 and imaginary field}`)**: for a totally complex number field
`K`, `1 ≤ k`, `(k, nrComplexPlaces K) ≠ (1, 1)`, and `0 < z.im`, the sum-free modular relation
`z ^ (2k) * U_{K, 1-2k}(z) = (-1) ^ (k + r₂) * U_{K, 1-2k}(-1 / z)`. -/
theorem dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex_of_ne
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    {k : ℕ} (hk : 1 ≤ k) (hne : ¬ (k = 1 ∧ nrComplexPlaces K = 1)) {z : ℂ} (hz : 0 < z.im) :
    z ^ (2 * k) *
        (dedekindSteenSeries K (1 - 2 * (k : ℂ)) z -
          (zetaZeroLeadCoeff K : ℂ) *
            iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (1 - 2 * (k : ℂ)) /
            ((nrComplexPlaces K).factorial : ℂ)) =
      (-1 : ℂ) ^ (k + nrComplexPlaces K) *
        (dedekindSteenSeries K (1 - 2 * (k : ℂ)) (-1 / z) -
          (zetaZeroLeadCoeff K : ℂ) *
            iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (1 - 2 * (k : ℂ)) /
            ((nrComplexPlaces K).factorial : ℂ)) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hmod := dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex K (k := -(k : ℤ))
    (by omega) hz
  have hsign : (-1 : ℂ) ^ (-(k : ℤ) + (nrComplexPlaces K : ℤ)) =
      (-1 : ℂ) ^ (k + nrComplexPlaces K) := by
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast, pow_add]
    congr 1; rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h] <;> norm_num
  have hpow : z ^ (2 * k) * z ^ (2 * -(k : ℤ)) = 1 := by
    rw [mul_neg, zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
  rw [ite_eq_right (by omega : ¬ (-(k : ℤ) = -1 ∧ nrComplexPlaces K = 1)), add_zero,
    show 2 * ((-(k : ℤ) : ℤ) : ℂ) + 1 = 1 - 2 * (k : ℂ) by push_cast; ring, hsign] at hmod
  have hmul := congrArg (z ^ (2 * k) * ·) hmod
  rwa [mul_comm ((-1 : ℂ) ^ (k + nrComplexPlaces K)), mul_assoc _ ((-1 : ℂ) ^ _),
    ← mul_assoc (z ^ (2 * k)), hpow, one_mul] at hmul

/-- **Remark 4 (`\label{when r_2=1}`, `z = i` evaluation for odd `r₂`)**: for a totally complex
number field `K` with `Odd (nrComplexPlaces K)`, `1 ≤ k`, and `(k, nrComplexPlaces K) ≠ (1, 1)`,
`dedekindSteenSeries K (1 - 2 * k) I = -(h_K * R_K * ζ_K^{(r₂)}(1 - 2k) / (w_K * r₂!))`. -/
theorem dedekindSteenSeries_I_of_isTotallyComplex_of_odd (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (hr₂ : Odd (nrComplexPlaces K)) {k : ℕ} (hk : 1 ≤ k)
    (hne : ¬ (k = 1 ∧ nrComplexPlaces K = 1)) :
    dedekindSteenSeries K (1 - 2 * (k : ℂ)) Complex.I =
      -((NumberField.classNumber K : ℂ) * (NumberField.Units.regulator K : ℂ) *
        iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (1 - 2 * (k : ℂ)) /
        ((NumberField.Units.torsionOrder K : ℂ) * ((nrComplexPlaces K).factorial : ℂ))) := by
  have hmod := dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex_of_ne K hk hne
    (by simp : (0 : ℝ) < Complex.I.im)
  rw [show (-1 : ℂ) / Complex.I = Complex.I by field_simp [Complex.I_ne_zero]; rw [Complex.I_sq],
    pow_mul Complex.I 2 k, Complex.I_sq, pow_add, hr₂.neg_one_pow] at hmod
  set T := (zetaZeroLeadCoeff K : ℂ) *
    iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (1 - 2 * (k : ℂ)) /
    ((nrComplexPlaces K).factorial : ℂ)
  have h2U : (2 : ℂ) * (dedekindSteenSeries K (1 - 2 * (k : ℂ)) Complex.I - T) = 0 := by
    have hmul := congrArg ((-1 : ℂ) ^ k * ·) hmod
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow]
    linear_combination hmul - 2 * (dedekindSteenSeries K (1 - 2 * (k : ℂ)) Complex.I - T) * hsq
  rw [sub_eq_zero.mp ((mul_eq_zero.mp h2U).resolve_left two_ne_zero)]
  dsimp [T]; rw [zetaZeroLeadCoeff_def]; push_cast; ring

/-- **Remark 4 (`\eqref{Exact evaluation for purely imag field}`)**: explicit Voronoï–Steen series
evaluation at `z = i` for totally complex number fields `K` with odd `nrComplexPlaces K`, `1 ≤ k`,
and `(k, nrComplexPlaces K) ≠ (1, 1)`. -/
theorem dedekindSteenSeries_I_classNumber_of_isTotallyComplex_of_odd (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyComplex K] (hr₂ : Odd (nrComplexPlaces K))
    {k : ℕ} (hk : 1 ≤ k) (hne : ¬ (k = 1 ∧ nrComplexPlaces K = 1)) :
    ∑' n : ℕ, generalizedDivisor K (2 * (k : ℂ) - 1) (n + 1) *
      steenZero (2 * nrComplexPlaces K)
        (((2 * Real.pi) ^ (2 * nrComplexPlaces K) * ((n + 1 : ℕ) : ℝ) /
          ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) =
      -((NumberField.classNumber K : ℂ) * (NumberField.Units.regulator K : ℂ) *
        iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (1 - 2 * (k : ℂ)) /
        ((NumberField.Units.torsionOrder K : ℂ) * ((nrComplexPlaces K).factorial : ℂ))) := by
  have hval := dedekindSteenSeries_I_of_isTotallyComplex_of_odd K hr₂ hk hne
  rw [dedekindSteenSeries_def, NumberField.IsTotallyComplex.finrank K] at hval
  refine (tsum_congr fun n ↦ ?_).symm.trans hval
  have harg := dedekindSteenArg_mul_I K (n + 1) 1
  rw [Complex.ofReal_one, mul_one, mul_one, NumberField.IsTotallyComplex.finrank K] at harg
  rw [show -(1 - 2 * (k : ℂ)) = 2 * (k : ℂ) - 1 by ring, harg]

/-- **Repaired Remark 4 (`z = i`, general imaginary quadratic field)**: for `[IsTotallyComplex F]`,
`Module.finrank ℚ F = 2`, and `2 ≤ k`,
`2 * ∑_{n=1}^∞ σ_{F, 2k - 1}(n) K_0(4π √(n / |D_F|)) = ζ_F(0) ζ_F'(1 - 2k)`. -/
theorem remark_4_I_of_isTotallyComplex_of_finrank_eq_two (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] (hd : Module.finrank ℚ F = 2) {k : ℕ} (hk : 2 ≤ k) :
    ((2 * ∑' n : ℕ, (generalizedDivisor F (2 * (k : ℂ) - 1) (n + 1)).re *
      Real.besselK 0 (4 * Real.pi *
        Real.sqrt (((n + 1 : ℕ) : ℝ) / ((NumberField.discr F).natAbs : ℝ))) : ℝ) : ℂ) =
      dedekindZetaC F 0 * deriv (dedekindZetaC F) (1 - 2 * (k : ℂ)) := by
  have hr₂ : nrComplexPlaces F = 1 :=
    nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd
  have hval := dedekindSteenSeries_I_of_isTotallyComplex_of_odd F (hr₂ ▸ odd_one)
    (by omega : 1 ≤ k) (by omega : ¬ (k = 1 ∧ nrComplexPlaces F = 1))
  have hC : -(NumberField.classNumber F : ℂ) * (NumberField.Units.regulator F : ℂ) /
      (NumberField.Units.torsionOrder F : ℂ) = dedekindZetaC F 0 := by
    rw [← zetaZeroLeadCoeff_eq_eval_zero_of_isTotallyComplex_of_finrank_eq_two F hd,
      zetaZeroLeadCoeff_def]; push_cast; ring
  conv_lhs at hval =>
    rw [show 1 - 2 * (k : ℂ) = ((1 - 2 * (k : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  rw [hr₂, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, mul_one,
    dedekindSteenSeries_I_of_finrank_eq_two F hd (1 - 2 * (k : ℝ)),
    show -((1 - 2 * (k : ℝ) : ℝ) : ℂ) = 2 * (k : ℂ) - 1 by push_cast; ring] at hval
  rw [hval, ← hC]; ring

section QuadraticSpecializations
open scoped Papers.arxiv_2407_03660

/-- **Repaired Corollary 2.9 (`m % 4 ≠ 3`)**: for squarefree `m` with `m % 4 = 1 ∨ m % 4 = 2`
(`|D| = 4m`), `F = QuadraticAlgebra ℚ (-(m : ℚ)) 0`, `1 ≤ k`, and `0 < z.im`, exact paper Bessel
series and `π² i z / m` modular relation with `resTermZero F k z`. -/
theorem dedekindSteenSeries_pos_modular_relation_quadraticAlgebra_neg_of_mod_four_ne_three
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (hm4 : m % 4 = 1 ∨ m % 4 = 2)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (2 * Real.pi *
            (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
        resTermZero F (k : ℤ) z -
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
          (Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * z))) =
      (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) *
        (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
            Complex.besselK 0 (2 * Real.pi *
              (((n + 1 : ℕ) : ℂ) * (-1 / z) / (m : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-Complex.I * Real.pi / 4)) -
          resTermZero F (k : ℤ) (-1 / z) -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (m : ℂ) / ((Real.pi : ℂ) ^ 2 * (-1 / z)))) +
      (∑ j ∈ Finset.Icc 1 k,
        -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
          ((Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ)) ^ (2 * j - 1)) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
          ((Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ)) ^ (2 * j)) :=
  dedekindSteenSeries_pos_modular_of_discr_eq_four_mul (QuadraticAlgebra ℚ (-(m : ℚ)) 0)
    (finrank_quadraticAlgebra (-(m : ℚ)) 0)
    (natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_one_or_two hsf hm4) hk hz

/-- **Repaired Corollary 2.9 (`m % 4 = 3`)**: for squarefree `m` with `m % 4 = 3` (`|D| = m`),
`F = QuadraticAlgebra ℚ (-(m : ℚ)) 0`, `1 ≤ k`, and `0 < z.im`, exact `4π √(nz/m)`, `m/(4π² z)`,
and `4π² i z / m` modular relation with `resTermZero F k z`. -/
theorem dedekindSteenSeries_pos_modular_relation_quadraticAlgebra_neg_of_mod_four_eq_three
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (hm4 : m % 4 = 3)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (4 * Real.pi *
            (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
        resTermZero F (k : ℤ) z -
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
          (Complex.I * (m : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * z))) =
      (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) *
        (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
            Complex.besselK 0 (4 * Real.pi *
              (((n + 1 : ℕ) : ℂ) * (-1 / z) / (m : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-Complex.I * Real.pi / 4)) -
          resTermZero F (k : ℤ) (-1 / z) -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (m : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (-1 / z)))) +
      (∑ j ∈ Finset.Icc 1 k,
        -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
          (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ)) ^ (2 * j - 1)) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
          dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
          (4 * (Real.pi : ℂ) ^ 2 * Complex.I * z / (m : ℂ)) ^ (2 * j)) := by
  have h := dedekindSteenSeries_pos_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    (QuadraticAlgebra ℚ (-(m : ℚ)) 0) (finrank_quadraticAlgebra (-(m : ℚ)) 0) hk hz
  rwa [natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_three hsf hm4] at h

/-- **Counterexample 1 (Corollary 2.9, `d²/ds²` erratum on `ℚ(i)`)**: for every `1 ≤ k`, the
literal Corollary 2.9 identity with `iteratedDeriv 2` in place of `deriv` at `s = 0` fails on
`F = QuadraticAlgebra ℚ (-1) 0` (`m = 1`, where `|D_F| = 4 * 1` holds). -/
theorem cor_2_9_false_deriv2_quadraticAlgebra_neg_one {k : ℕ} (hk : 1 ≤ k)
    (hfalse : ∀ z : ℂ, 0 < z.im →
      let F := QuadraticAlgebra ℚ (-1) 0
      let R₀ := fun w : ℂ ↦ limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
        iteratedDeriv 2 (fun u ↦ u ^ 2 * (lambdaProd F (k : ℤ) u * (-Complex.I * w) ^ (-u))) s)
      (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
            Complex.besselK 0 (2 * Real.pi *
              (((n + 1 : ℕ) : ℂ) * z / (1 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-Complex.I * Real.pi / 4)) -
          R₀ z -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (1 : ℂ) / ((Real.pi : ℂ) ^ 2 * z))) =
        (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) *
          (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
              Complex.besselK 0 (2 * Real.pi *
                (((n + 1 : ℕ) : ℂ) * (-1 / z) / (1 : ℂ)) ^ (1 / 2 : ℂ) *
                Complex.exp (-Complex.I * Real.pi / 4)) -
            R₀ (-1 / z) -
            (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
              (Complex.I * (1 : ℂ) / ((Real.pi : ℂ) ^ 2 * (-1 / z)))) +
        (∑ j ∈ Finset.Icc 1 k,
          -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
            dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
            ((Real.pi : ℂ) ^ 2 * Complex.I * z / (1 : ℂ)) ^ (2 * j - 1)) +
        (∑ j ∈ Finset.Icc 1 (k - 1),
          deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
            dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
            ((Real.pi : ℂ) ^ 2 * Complex.I * z / (1 : ℂ)) ^ (2 * j))) :
    False := by
  set F := QuadraticAlgebra ℚ (-1) 0
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra (-1) 0
  have hr₂ : nrComplexPlaces F = 1 :=
    nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd
  have hord : meromorphicOrderAt (lambdaProd F (k : ℤ)) 0 = (-2 : ℤ) := by
    have h := meromorphicOrderAt_lambdaProd_int F (k : ℤ) 0
    rw [Int.cast_zero] at h; rw [h]; congr 1
    simp only [le_refl, zero_ne_one, show (0 : ℤ) + 2 * (k : ℤ) + 1 ≠ 1 by omega,
      show (0 : ℤ) + 2 * (k : ℤ) + 1 ≠ 0 by omega,
      show ¬ ((0 : ℤ) + 2 * (k : ℤ) + 1 < 0) by omega, ↓reduceIte,
      nrRealPlaces_eq_zero_of_isTotallyComplex F, hr₂, hd]; omega
  obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (meromorphicOrderAt_eq_int_iff
    (meromorphicNFOn_lambdaProd F (k : ℤ) (Set.mem_univ 0)).meromorphicAt).mp hord
  have heq_φ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ^ 2 * lambdaProd F (k : ℤ) w = φ w := by
    filter_upwards [hφ_eq, self_mem_nhdsWithin] with w hw hne
    rw [hw, sub_zero, smul_eq_mul, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hne)]
  let R₀ : ℂ → ℂ := fun w ↦ limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
    iteratedDeriv 2 (fun u ↦ u ^ 2 * (lambdaProd F (k : ℤ) u * (-Complex.I * w) ^ (-u))) s)
  have hR₀_eval : ∀ w : ℂ, 0 < w.im → R₀ w = iteratedDeriv 2 φ 0 -
      2 * iteratedDeriv 1 φ 0 * Complex.log (-Complex.I * w) +
      φ 0 * (Complex.log (-Complex.I * w)) ^ 2 := fun w hw ↦ by
    have hu : -Complex.I * w ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (fun h ↦ by simp [h] at hw)
    let e : ℂ → ℂ := fun u ↦ Complex.exp (-Complex.log (-Complex.I * w) * u)
    have he_an : AnalyticAt ℂ e 0 := (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).analyticAt 0
    have hprod_eq :
        (fun u ↦ u ^ 2 * (lambdaProd F (k : ℤ) u * (-Complex.I * w) ^ (-u))) =ᶠ[𝓝[≠] 0] φ * e :=
      heq_φ.mono fun u hu' ↦ by
        have heu : (-Complex.I * w) ^ (-u) = e u := by
          dsimp [e]; rw [Complex.cpow_def_of_ne_zero hu]; congr 1; ring
        simp only [Pi.mul_apply, heu]; linear_combination hu' * e u
    have hlim : Tendsto (fun s ↦
        iteratedDeriv 2 (fun u ↦ u ^ 2 * (lambdaProd F (k : ℤ) u * (-Complex.I * w) ^ (-u))) s)
        (𝓝[≠] (0 : ℂ)) (𝓝 (iteratedDeriv 2 (φ * e) 0)) := by
      have hc : ContinuousAt (iteratedDeriv 2 (φ * e)) 0 := by
        rw [show iteratedDeriv 2 (φ * e) = deriv (deriv (φ * e)) from
          funext fun u ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (hφ_an.mul he_an).deriv.deriv.continuousAt
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (eventually_nhdsWithin_iff.mp hprod_eq).eventually_nhds,
        self_mem_nhdsWithin] with s hs hs0
      exact (Filter.EventuallyEq.iteratedDeriv_eq 2
        (by filter_upwards [hs, isOpen_ne.mem_nhds hs0] with u hu' hne' using hu' hne')).symm
    have hexp_d : ∀ j : ℕ, iteratedDeriv j e 0 = (-Complex.log (-Complex.I * w)) ^ j := fun j ↦ by
      have hexp : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := fun n ↦ by
        induction n <;> simp [iteratedDeriv_succ, *]
      simpa [e, hexp j] using congrFun (iteratedDeriv_comp_const_mul (n := j)
        Complex.contDiff_exp (-Complex.log (-Complex.I * w))) 0
    dsimp [R₀]
    rw [hlim.limUnder_eq, iteratedDeriv_mul hφ_an.contDiffAt he_an.contDiffAt,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl,
      Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, hexp_d, pow_zero, pow_one, mul_one]
    ring
  have hres0_eval : ∀ w : ℂ, 0 < w.im → resTermZero F (k : ℤ) w =
      iteratedDeriv 1 φ 0 - φ 0 * Complex.log (-Complex.I * w) := fun w hw ↦ by
    rw [resTermZero_eq_residue F (Nat.cast_pos.mpr hk) hw, residue_lambdaProd_mul_cpow_eq_sum F
      (k : ℤ) (m := 2) (by norm_num) hφ_an (by simpa using heq_φ) hw]
    simp only [Nat.cast_one, neg_zero, Complex.cpow_zero, mul_one, Finset.sum_range_succ,
      Nat.sub_zero, Nat.choose_zero_right, pow_zero, Nat.sub_self, Nat.choose_self,
      iteratedDeriv_zero, pow_one]; ring
  set c₀ : ℂ := iteratedDeriv 2 φ 0 - iteratedDeriv 1 φ 0
  set c₁ : ℂ := φ 0 - 2 * iteratedDeriv 1 φ 0
  have hcontra : ∀ y : ℝ, 0 < y →
      c₀ + c₁ * (Real.log y : ℂ) + φ 0 * (Real.log y : ℂ) ^ 2 =
      -((y : ℂ) ^ (2 * k)) * (c₀ - c₁ * (Real.log y : ℂ) + φ 0 * (Real.log y : ℂ) ^ 2) :=
    fun y hy ↦ by
      have hinv : -1 / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hy.ne']
        simp [Complex.I_sq]
      have hlog : ∀ r : ℝ, 0 < r → Complex.log (-Complex.I * (Complex.I * (r : ℂ))) =
          (Real.log r : ℂ) := fun r hr ↦ by
        rw [show -Complex.I * (Complex.I * (r : ℂ)) = (r : ℂ) by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul], ← Complex.ofReal_log hr.le]
      have htrue := dedekindSteenSeries_pos_modular_of_discr_eq_four_mul F hd
        (by simp [F] : (NumberField.discr F).natAbs = 4 * 1) hk
        (by simpa using hy : 0 < (Complex.I * (y : ℂ)).im)
      simp only [Nat.cast_one] at htrue
      have hfl := hfalse (Complex.I * (y : ℂ)) (by simpa using hy); dsimp only [F] at hfl
      have hd_y : R₀ (Complex.I * (y : ℂ)) - resTermZero F (k : ℤ) (Complex.I * (y : ℂ)) =
          (-1 : ℂ) ^ (k + 1) * (Complex.I * (y : ℂ)) ^ (2 * k) *
            (R₀ (-1 / (Complex.I * (y : ℂ))) -
              resTermZero F (k : ℤ) (-1 / (Complex.I * (y : ℂ)))) := by
        linear_combination htrue - hfl
      rw [hinv, hR₀_eval _ (by simpa using hy), hres0_eval _ (by simpa using hy),
        hR₀_eval _ (by simpa using one_div_pos.mpr hy),
        hres0_eval _ (by simpa using one_div_pos.mpr hy),
        hlog y hy, hlog (1 / y) (one_div_pos.mpr hy), one_div, Real.log_inv, Complex.ofReal_neg,
        neg_one_pow_succ_mul_I_mul_pow] at hd_y
      dsimp [c₀, c₁]; linear_combination hd_y
  have hlog_inv : Tendsto (fun y : ℝ ↦ (Real.log y : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hyk_inv := tendsto_ofReal_pow_inv_atTop (by omega : 2 * k ≠ 0)
  let g : ℝ → ℂ := fun y ↦ c₀ * (((Real.log y : ℂ) ^ 2)⁻¹ * ((y : ℂ) ^ (2 * k))⁻¹) +
    c₁ * ((Real.log y : ℂ)⁻¹ * ((y : ℂ) ^ (2 * k))⁻¹) + φ 0 * ((y : ℂ) ^ (2 * k))⁻¹
  let h : ℝ → ℂ := fun y ↦ -(c₀ * ((Real.log y : ℂ)⁻¹) ^ 2 - c₁ * (Real.log y : ℂ)⁻¹ + φ 0)
  have hLHS : Tendsto g atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun y : ℝ ↦ ((Real.log y : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow (by norm_num : 2 ≠ 0)] using hlog_inv.pow 2
    simpa only [mul_zero, add_zero] using
      (((tendsto_const_nhds (x := c₀)).mul (hpow2.mul hyk_inv)).add
        ((tendsto_const_nhds (x := c₁)).mul (hlog_inv.mul hyk_inv))).add
        ((tendsto_const_nhds (x := φ 0)).mul hyk_inv)
  have hRHS : Tendsto h atTop (𝓝 (-φ 0)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add] using
      ((((tendsto_const_nhds (x := c₀)).mul (hlog_inv.pow 2)).sub
        ((tendsto_const_nhds (x := c₁)).mul hlog_inv)).add (tendsto_const_nhds (x := φ 0))).neg
  have hdiv : ∀ᶠ y : ℝ in atTop, g y = h y := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy
    dsimp [g, h]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.log_pos hy).ne',
      pow_ne_zero (2 * k) (Complex.ofReal_ne_zero.mpr hy0.ne')]
    linear_combination hcontra y hy0
  exact hφ0 (neg_eq_zero.mp (tendsto_nhds_unique (hLHS.congr' hdiv) hRHS).symm)

private lemma poly_eval_eq_of_natDegree_eq_one (P : Polynomial ℂ) (hdeg : P.natDegree = 1)
    (w : ℂ) : P.eval w = P.coeff 0 + P.coeff 1 * w := by
  have h : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i + 2)]
  rw [h]; simp

private lemma tendsto_resTermZero_div_pow_atTop (F : Type*) [Field F] [NumberField F]
    {k : ℕ} (hk : 1 ≤ k) (hr₂ : nrComplexPlaces F = 1) :
    Tendsto (fun y : ℝ ↦ resTermZero F (k : ℤ) (Complex.I * (y : ℂ)) / (y : ℂ) ^ (2 * k))
      atTop (𝓝 0) := by
  obtain ⟨P, _, hP_deg, hP_eval⟩ := exists_poly_log_resTermZero F (Nat.cast_pos.mpr hk)
  rw [hr₂] at hP_deg
  have hlog_div : Tendsto (fun y : ℝ ↦ (Real.log y : ℂ) / (y : ℂ) ^ (2 * k)) atTop (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp (by simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_atTop (r := ((2 * k : ℕ) : ℝ))
        (by positivity)).tendsto_div_nhds_zero)).congr fun y ↦ by simp
  have hlim := ((tendsto_const_mul_inv_pow (P.coeff 0 + P.coeff 1 *
    ((Real.pi / 2 : ℂ) * Complex.I)) (by omega : 2 * k ≠ 0)).add
    ((tendsto_const_nhds (x := P.coeff 1)).mul hlog_div))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
  dsimp only; rw [hP_eval _ (by simpa using hy), poly_eval_eq_of_natDegree_eq_one P hP_deg,
    log_I_mul_ofReal hy]; ring

private lemma tendsto_resTermOne_div_pow_atTop (F : Type*) [Field F] [NumberField F]
    (k : ℕ) (c : ℝ) :
    Tendsto (fun y : ℝ ↦ resTermOne F (k : ℤ) (Complex.I * ((c * y : ℝ) : ℂ)) / (y : ℂ) ^ (2 * k))
      atTop (𝓝 0) := by
  refine (tendsto_const_mul_inv_pow ((NumberField.dedekindZeta_residue F : ℂ) *
    dedekindZetaC F (2 * (k : ℂ) + 2) * (Complex.I * ((NumberField.discr F).natAbs : ℂ) /
      ((2 * (Real.pi : ℂ)) ^ Module.finrank ℚ F * (Complex.I * (c : ℂ)))))
    (by omega : 2 * k + 1 ≠ 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _; rw [resTermOne_def, pow_succ]; push_cast
  ring

private lemma tendsto_const_mul_pow_div_pow (C : ℂ) {m n : ℕ} (h : m < n) :
    Tendsto (fun y : ℝ ↦ C * (y : ℂ) ^ m / (y : ℂ) ^ n) atTop (𝓝 0) := by
  refine (tendsto_const_mul_inv_pow C (by omega : n - m ≠ 0)).congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  dsimp only
  rw [show (y : ℂ) ^ n = (y : ℂ) ^ m * (y : ℂ) ^ (n - m) by rw [← pow_add]; congr 1; omega]
  field_simp [pow_ne_zero m hy0, pow_ne_zero (n - m) hy0]

private lemma tendsto_const_mul_pow_I_cases {f : ℂ → ℂ} (C : ℂ) {m k : ℕ} (hm : 1 ≤ m)
    (hmk : m < 2 * k) (hf : ∀ w : ℂ, 0 < w.im → f w = C * w ^ m) :
    Tendsto (fun y : ℝ ↦ f (Complex.I * ((1 / (4 * y) : ℝ) : ℂ))) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ f (Complex.I * (y : ℂ) / 4) / (y : ℂ) ^ (2 * k)) atTop (𝓝 0) := by
  refine ⟨(tendsto_const_mul_inv_pow (C * (Complex.I / 4) ^ m) (p := m) (by omega)).congr' ?_,
    (tendsto_const_mul_pow_div_pow (C * (Complex.I / 4) ^ m) hmk).congr' ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hf _ (by simpa using one_div_pos.mpr (by positivity : 0 < 4 * y)),
      show Complex.I * ((1 / (4 * y) : ℝ) : ℂ) = (Complex.I / 4) * (y : ℂ)⁻¹ by push_cast; ring,
      mul_pow, inv_pow]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy4 : 0 < (Complex.I * (y : ℂ) / 4).im := by
      rw [show Complex.I * (y : ℂ) / 4 = Complex.I * ((y / 4 : ℝ) : ℂ) by push_cast; ring]
      simpa using div_pos hy (by norm_num : (0 : ℝ) < 4)
    rw [hf _ hy4, show Complex.I * (y : ℂ) / 4 = (Complex.I / 4) * (y : ℂ) by ring, mul_pow]
    ring

/-- **Counterexample 2 (Corollary 2.9, `D = 4m` erratum on `ℚ(√(-3))`)**: even with the corrected
first-derivative residue `resTermZero`, the literal `D = 4 * 3` Corollary 2.9 equation fails on
`F = QuadraticAlgebra ℚ (-3) 0` (`m = 3`) for every `1 ≤ k`. -/
theorem cor_2_9_false_discr_quadraticAlgebra_neg_three {k : ℕ} (hk : 1 ≤ k)
    (hfalse : ∀ z : ℂ, 0 < z.im →
      let F := QuadraticAlgebra ℚ (-3) 0
      (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
            Complex.besselK 0 (2 * Real.pi *
              (((n + 1 : ℕ) : ℂ) * z / (3 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-Complex.I * Real.pi / 4)) -
          resTermZero F (k : ℤ) z -
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
            (Complex.I * (3 : ℂ) / ((Real.pi : ℂ) ^ 2 * z))) =
        (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) *
          (2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
              Complex.besselK 0 (2 * Real.pi *
                (((n + 1 : ℕ) : ℂ) * (-1 / z) / (3 : ℂ)) ^ (1 / 2 : ℂ) *
                Complex.exp (-Complex.I * Real.pi / 4)) -
            resTermZero F (k : ℤ) (-1 / z) -
            (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
              (Complex.I * (3 : ℂ) / ((Real.pi : ℂ) ^ 2 * (-1 / z)))) +
        (∑ j ∈ Finset.Icc 1 k,
          -deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
            dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
            ((Real.pi : ℂ) ^ 2 * Complex.I * z / (3 : ℂ)) ^ (2 * j - 1)) +
        (∑ j ∈ Finset.Icc 1 (k - 1),
          deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
            dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
            ((Real.pi : ℂ) ^ 2 * Complex.I * z / (3 : ℂ)) ^ (2 * j))) :
    False := by
  set F := QuadraticAlgebra ℚ (-3) 0
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra (-3) 0
  have hr₂ : nrComplexPlaces F = 1 :=
    nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two F hd
  have hD : (NumberField.discr F).natAbs = 3 := natAbs_discr_quadraticAlgebra_neg_three
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := exists_poly_log_resTermZero F (Nat.cast_pos.mpr hk)
  rw [hr₂] at hP_deg
  have ha_ne : P.coeff 1 ≠ 0 := by rw [← hP_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  set a : ℂ := P.coeff 1
  let Sfalse : ℂ → ℂ := fun w ↦
    dedekindSteenSeries F (2 * (k : ℂ) + 1) (w / 4) - resTermZero F (k : ℤ) w -
      resTermOne F (k : ℤ) (w / 4)
  let sumOdd : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.Icc 1 k, resTermNegOdd F (k : ℤ) j w
  let sumEven : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven F (k : ℤ) j w
  have hSfalse_eq : ∀ w : ℂ, 0 < w.im →
      Sfalse w = 2 * ∑' n : ℕ, generalizedDivisor F (-2 * (k : ℂ) - 1) (n + 1) *
          Complex.besselK 0 (2 * Real.pi *
            (((n + 1 : ℕ) : ℂ) * w / (3 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
        resTermZero F (k : ℤ) w -
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F (2 * (k : ℂ) + 2) *
          (Complex.I * (3 : ℂ) / ((Real.pi : ℂ) ^ 2 * w)) := fun w hw ↦ by
    have hbes := dedekindSteenSeries_div_four_of_finrank_eq_two_of_discr_eq F hd hD
      (2 * (k : ℂ) + 1) hw
    rw [show -(2 * (k : ℂ) + 1) = -2 * (k : ℂ) - 1 by ring] at hbes
    simp only [Nat.cast_ofNat] at hbes
    have hres1 : resTermOne F (k : ℤ) (w / 4) = (NumberField.dedekindZeta_residue F : ℂ) *
        dedekindZetaC F (2 * (k : ℂ) + 2) * (Complex.I * (3 : ℂ) / ((Real.pi : ℂ) ^ 2 * w)) := by
      rw [resTermOne_def, hd, hD]; simp only [Int.cast_natCast]; push_cast
      field_simp [show w ≠ 0 from fun h ↦ by simp [h] at hw, Real.pi_ne_zero]; ring
    dsimp [Sfalse]; rw [← hbes, hres1]
  have hfalse_S : ∀ z : ℂ, 0 < z.im →
      Sfalse z = (-1 : ℂ) ^ (k + 1) * z ^ (2 * k) * Sfalse (-1 / z) +
        sumOdd (z / 4) + sumEven (z / 4) := fun z hz ↦ by
    have hz4 : 0 < (z / 4).im := by
      rw [show z / 4 = ((1 / 4 : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]; positivity
    have hfl := hfalse z hz; dsimp only [F] at hfl
    rw [← hSfalse_eq z hz, ← hSfalse_eq (-1 / z) (im_neg_one_div_pos_im hz)] at hfl
    have hmul4 : 4 * (Real.pi : ℂ) ^ 2 * Complex.I * (z / 4) / (3 : ℂ) =
        (Real.pi : ℂ) ^ 2 * Complex.I * z / (3 : ℂ) := by ring
    refine hfl.trans (congrArg₂ (· + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_))
      (Finset.sum_congr rfl fun j hj ↦ ?_))
    · rw [resTermNegOdd_of_isTotallyComplex_of_finrank_eq_two F hd (Finset.mem_Icc.mp hj).1
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2) hz4, hD]
      simp only [Int.cast_natCast]; push_cast; rw [hmul4]
    · rw [resTermNegEven_of_isTotallyComplex_of_finrank_eq_two F hd (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega) hz4, hD]
      simp only [Int.cast_natCast]; push_cast; rw [hmul4]
  have hodd_lim : ∀ j ∈ Finset.Icc 1 k,
      Tendsto (fun y : ℝ ↦ resTermNegOdd F (k : ℤ) j (Complex.I * ((1 / (4 * y) : ℝ) : ℂ)))
        atTop (𝓝 0) ∧ Tendsto (fun y : ℝ ↦
          resTermNegOdd F (k : ℤ) j (Complex.I * (y : ℂ) / 4) / (y : ℂ) ^ (2 * k))
          atTop (𝓝 0) := fun j hj ↦ by
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    refine tendsto_const_mul_pow_I_cases (m := 2 * j - 1) (k := k)
      (-deriv (dedekindZetaC F) (1 - 2 * (j : ℂ)) / (((2 * j - 1).factorial : ℂ) ^ 2) *
        dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 2) *
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I / ((NumberField.discr F).natAbs : ℂ)) ^ (2 * j - 1))
      (by omega) (by omega) fun w hw ↦ ?_
    rw [resTermNegOdd_of_isTotallyComplex_of_finrank_eq_two F hd hj1 (by exact_mod_cast hjk) hw,
      show 4 * (Real.pi : ℂ) ^ 2 * Complex.I * w / ((NumberField.discr F).natAbs : ℂ) =
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I / ((NumberField.discr F).natAbs : ℂ)) * w by ring,
      mul_pow]; simp only [Int.cast_natCast]; ring
  have heven_lim : ∀ j ∈ Finset.Icc 1 (k - 1),
      Tendsto (fun y : ℝ ↦ resTermNegEven F (k : ℤ) j (Complex.I * ((1 / (4 * y) : ℝ) : ℂ)))
        atTop (𝓝 0) ∧ Tendsto (fun y : ℝ ↦
          resTermNegEven F (k : ℤ) j (Complex.I * (y : ℂ) / 4) / (y : ℂ) ^ (2 * k))
          atTop (𝓝 0) := fun j hj ↦ by
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    refine tendsto_const_mul_pow_I_cases (m := 2 * j) (k := k)
      (deriv (dedekindZetaC F) (-2 * (j : ℂ)) / (((2 * j).factorial : ℂ) ^ 2) *
        dedekindZetaC F (2 * (k : ℂ) - 2 * (j : ℂ) + 1) *
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I / ((NumberField.discr F).natAbs : ℂ)) ^ (2 * j))
      (by omega) (by omega) fun w hw ↦ ?_
    rw [resTermNegEven_of_isTotallyComplex_of_finrank_eq_two F hd hj1 (by omega) hw,
      show 4 * (Real.pi : ℂ) ^ 2 * Complex.I * w / ((NumberField.discr F).natAbs : ℂ) =
        (4 * (Real.pi : ℂ) ^ 2 * Complex.I / ((NumberField.discr F).natAbs : ℂ)) * w by ring,
      mul_pow]; simp only [Int.cast_natCast]; ring
  have hyk_inv := tendsto_ofReal_pow_inv_atTop (by omega : 2 * k ≠ 0)
  have hS_true_at_top : Tendsto (fun y : ℝ ↦
      transformedSeriesPos F (k : ℤ) (Complex.I * (y : ℂ)) / (y : ℂ) ^ (2 * k)) atTop (𝓝 0) := by
    have h := (((tendsto_dedekindSteenSeries_mul_I_atTop F (2 * (k : ℂ) + 1)).mul hyk_inv).sub
      (tendsto_resTermZero_div_pow_atTop F hk hr₂)).sub (tendsto_resTermOne_div_pow_atTop F k 1)
    rw [zero_mul, sub_zero, sub_zero] at h
    exact h.congr fun y ↦ by
      rw [transformedSeriesPos_def]; simp only [Int.cast_natCast, one_mul]; ring
  have hS_true_inv : Tendsto (fun y : ℝ ↦
      transformedSeriesPos F (k : ℤ) (Complex.I * ((1 / (4 * y) : ℝ) : ℂ))) atTop (𝓝 0) := by
    have h0 := (hS_true_at_top.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).neg
    rw [neg_zero] at h0
    have h0' : Tendsto (fun y : ℝ ↦ (-1 : ℂ) ^ (k + 1) *
        (Complex.I * ((1 / (4 * y) : ℝ) : ℂ)) ^ (2 * k) *
          transformedSeriesPos F (k : ℤ) (Complex.I * ((4 * y : ℝ) : ℂ))) atTop (𝓝 0) := by
      refine h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      have h4y0 : (4 * (y : ℂ)) ^ (2 * k) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hy.ne'))
      dsimp only [Function.comp_def, id_eq]
      rw [neg_one_pow_succ_mul_I_mul_pow]; push_cast; rw [div_pow, one_pow]; field_simp [h4y0]
    have hsum := (h0'.add (tendsto_finset_sum_zero_im _ _ fun j hj ↦ (hodd_lim j hj).1)).add
      (tendsto_finset_sum_zero_im _ _ fun j hj ↦ (heven_lim j hj).1)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    have htr := transformedSeriesPos_of_isTotallyComplex F hk
      (z := Complex.I * ((1 / (4 * y) : ℝ) : ℂ))
      (by simpa using one_div_pos.mpr (by positivity : 0 < 4 * y))
    rw [hr₂, show -1 / (Complex.I * ((1 / (4 * y) : ℝ) : ℂ)) = Complex.I * ((4 * y : ℝ) : ℂ) by
      push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hy.ne']
      simp [Complex.I_sq]] at htr; exact htr.symm
  have hLHS_lim : Tendsto (fun y : ℝ ↦ Sfalse (Complex.I * (y : ℂ)) / (y : ℂ) ^ (2 * k))
      atTop (𝓝 0) := by
    have h := (((tendsto_dedekindSteenSeries_mul_I_atTop F (2 * (k : ℂ) + 1)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))).mul hyk_inv).sub
      (tendsto_resTermZero_div_pow_atTop F hk hr₂) |>.sub
      (tendsto_resTermOne_div_pow_atTop F k (1 / 4))
    rw [zero_mul, sub_zero, sub_zero] at h
    refine h.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y _ ↦ ?_)
    dsimp [Sfalse, Function.comp_def, id_eq]
    rw [show Complex.I * (y : ℂ) / 4 = Complex.I * ((1 / 4 * y : ℝ) : ℂ) by push_cast; ring]; ring
  have hmain : Tendsto (fun y : ℝ ↦ ((-1 : ℂ) ^ (k + 1) * (Complex.I * (y : ℂ)) ^ (2 * k) *
      Sfalse (-1 / (Complex.I * (y : ℂ)))) / (y : ℂ) ^ (2 * k))
      atTop (𝓝 (a * (Real.log 4 : ℂ))) := by
    have h := hS_true_inv.neg.add (tendsto_const_nhds (x := a * (Real.log 4 : ℂ)))
    rw [neg_zero, zero_add] at h
    refine h.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hdiff_R0 : resTermZero F (k : ℤ) (Complex.I * ((1 / (4 * y) : ℝ) : ℂ)) -
        resTermZero F (k : ℤ) (Complex.I * ((1 / y : ℝ) : ℂ)) = -a * (Real.log 4 : ℂ) := by
      rw [hP_eval _ (by simpa using one_div_pos.mpr (by positivity : 0 < 4 * y)),
        hP_eval _ (by simpa using one_div_pos.mpr hy),
        poly_eval_eq_of_natDegree_eq_one P hP_deg, poly_eval_eq_of_natDegree_eq_one P hP_deg,
        log_I_mul_ofReal (one_div_pos.mpr (by positivity)),
        log_I_mul_ofReal (one_div_pos.mpr hy),
        show (1 / (4 * y) : ℝ) = (4 : ℝ)⁻¹ * (1 / y) by ring,
        Real.log_mul (by norm_num) (one_div_pos.mpr hy).ne', Real.log_inv]; push_cast; ring
    dsimp only; rw [neg_one_pow_succ_mul_I_mul_pow,
      show -((y : ℂ) ^ (2 * k)) * Sfalse (-1 / (Complex.I * (y : ℂ))) / (y : ℂ) ^ (2 * k) =
        -Sfalse (-1 / (Complex.I * (y : ℂ))) by field_simp [pow_ne_zero _ hy0],
      show -1 / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) by
        push_cast; field_simp [Complex.I_ne_zero, hy0]; simp [Complex.I_sq]]
    dsimp [Sfalse]; rw [show Complex.I * ((1 / y : ℝ) : ℂ) / 4 =
      Complex.I * ((1 / (4 * y) : ℝ) : ℂ) by push_cast; ring, transformedSeriesPos_def]
    simp only [Int.cast_natCast]; linear_combination hdiff_R0
  have hRHS_lim : Tendsto (fun y : ℝ ↦ Sfalse (Complex.I * (y : ℂ)) / (y : ℂ) ^ (2 * k))
      atTop (𝓝 (a * (Real.log 4 : ℂ))) := by
    have hodd : Tendsto (fun y : ℝ ↦ sumOdd (Complex.I * (y : ℂ) / 4) / (y : ℂ) ^ (2 * k))
        atTop (𝓝 0) := by
      simp_rw [sumOdd, Finset.sum_div]
      exact tendsto_finset_sum_zero_im _ _ fun j hj ↦ (hodd_lim j hj).2
    have heven : Tendsto (fun y : ℝ ↦ sumEven (Complex.I * (y : ℂ) / 4) / (y : ℂ) ^ (2 * k))
        atTop (𝓝 0) := by
      simp_rw [sumEven, Finset.sum_div]
      exact tendsto_finset_sum_zero_im _ _ fun j hj ↦ (heven_lim j hj).2
    have hcomb := (hmain.add hodd).add heven; rw [add_zero, add_zero] at hcomb
    refine hcomb.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    dsimp only; rw [hfalse_S (Complex.I * (y : ℂ)) (by simpa using hy)]; simp only [add_div]
  exact mul_ne_zero ha_ne (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne')
    (tendsto_nhds_unique hLHS_lim hRHS_lim).symm

/-! ### Repaired Corollary 2.10 (`k = -1`, quadratic imaginary specializations) -/

/-- **Repaired Corollary 2.10 (`m % 4 ≠ 3`, modular relation)**: for squarefree `m` with
`m % 4 = 1 ∨ m % 4 = 2` (`|D| = 4m`), `F = QuadraticAlgebra ℚ (-(m : ℚ)) 0`, and `0 < z.im`,
exact `\eqref{U at k=-1}` transformation formula. -/
theorem cor_2_10_modular_quadraticAlgebra_neg_of_mod_four_ne_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 1 ∨ m % 4 = 2) {z : ℂ} (hz : 0 < z.im) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    let U : ℂ → ℂ := fun w ↦
      2 * ∑' n : ℕ, generalizedDivisor F 1 (n + 1) *
        Complex.besselK 0 (2 * (Real.pi : ℂ) *
          (((n + 1 : ℕ) : ℂ) * w / (m : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4)) -
        dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1)
    z ^ 2 * U z = U (-1 / z) +
      (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * Complex.I * z * (m : ℂ) /
        (Real.pi : ℂ) ^ 2 := by
  intro F U
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra (-(m : ℚ)) 0
  have hD : (NumberField.discr F).natAbs = 4 * m :=
    natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_one_or_two hsf hm4
  have hU : ∀ {w : ℂ}, 0 < w.im → U w =
      dedekindSteenSeries F (-1) w - dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) :=
    fun {w} hw ↦ by
      dsimp [U]; rw [dedekindSteenSeries_of_finrank_eq_two_of_discr_eq_four_mul F hd hD (-1) hw,
        neg_neg]
  have hmod := dedekindSteenSeries_neg_one_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    F hd hz
  rw [← hU hz, ← hU (im_neg_one_div_pos_im hz), hD, Nat.cast_mul, Nat.cast_ofNat] at hmod
  rw [hmod]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma sqrt_div_four_mul_im (n m : ℕ) :
    Real.sqrt (((n + 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  rw [Nat.cast_mul, Nat.cast_ofNat,
    show ((n + 1 : ℕ) : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) by
      ring, Real.sqrt_mul (by norm_num),
    show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- **Repaired Corollary 2.10 (`m % 4 ≠ 3`, `z = i` evaluation)**: exact
`\eqref{Exact evaluation at z=i}` for squarefree `m` with `m % 4 = 1 ∨ m % 4 = 2`. -/
theorem cor_2_10_I_quadraticAlgebra_neg_of_mod_four_ne_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 1 ∨ m % 4 = 2) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    ((∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
      Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) =
      1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) +
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * (m : ℂ) /
          (4 * (Real.pi : ℂ) ^ 2) := by
  intro F
  have hI := dedekindSteenSeries_neg_one_I_of_isTotallyComplex_of_finrank_eq_two F
    (finrank_quadraticAlgebra (-(m : ℚ)) 0)
  rw [natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_one_or_two hsf hm4] at hI
  simp_rw [show ∀ n : ℕ, Real.besselK 0 (4 * Real.pi *
      Real.sqrt (((n + 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ))) =
    Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) from
    fun n ↦ by rw [sqrt_div_four_mul_im n m]; ring_nf] at hI
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hI
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at hI ⊢; linear_combination hI / 2

/-- **Repaired Corollary 2.10 (`m % 4 = 3`, modular relation)**: for squarefree `m` with
`m % 4 = 3` (`|D| = m`), `F = QuadraticAlgebra ℚ (-(m : ℚ)) 0`, and `0 < z.im`, the `4π √(nz/m)`
and `m / (4π²)` transformation formula. -/
theorem cor_2_10_modular_quadraticAlgebra_neg_of_mod_four_eq_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 3) {z : ℂ} (hz : 0 < z.im) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    let U : ℂ → ℂ := fun w ↦
      2 * ∑' n : ℕ, generalizedDivisor F 1 (n + 1) *
        Complex.besselK 0 (4 * (Real.pi : ℂ) *
          (((n + 1 : ℕ) : ℂ) * w / (m : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4)) -
        dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1)
    z ^ 2 * U z = U (-1 / z) +
      (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * Complex.I * z * (m : ℂ) /
        (4 * (Real.pi : ℂ) ^ 2) := by
  intro F U
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra (-(m : ℚ)) 0
  have hD : (NumberField.discr F).natAbs = m :=
    natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_three hsf hm4
  have hU : ∀ {w : ℂ}, 0 < w.im → U w =
      dedekindSteenSeries F (-1) w - dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) :=
    fun {w} hw ↦ by
      dsimp [U]; rw [dedekindSteenSeries_of_finrank_eq_two F hd (-1) hw, hD, neg_neg]
  have hmod := dedekindSteenSeries_neg_one_modular_relation_of_isTotallyComplex_of_finrank_eq_two
    F hd hz
  rwa [← hU hz, ← hU (im_neg_one_div_pos_im hz), hD] at hmod

/-- **Repaired Corollary 2.10 (`m % 4 = 3`, `z = i` evaluation)**: for squarefree `m` with
`m % 4 = 3` (`|D| = m`), `2 * ∑_{n=1}^∞ σ_{F, 1}(n) K_0(4π √(n / m)) = ζ_F(0) ζ_F'(-1) +
H_F ζ_F(0) m / (8π²)`. -/
theorem cor_2_10_I_quadraticAlgebra_neg_of_mod_four_eq_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 3) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    ((2 * ∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
      Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) =
      dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) +
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * (m : ℂ) /
          (8 * (Real.pi : ℂ) ^ 2) := by
  intro F
  have h := dedekindSteenSeries_neg_one_I_of_isTotallyComplex_of_finrank_eq_two F
    (finrank_quadraticAlgebra (-(m : ℚ)) 0)
  rwa [natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_three hsf hm4] at h

/-- **Counterexample (Corollary 2.10 `z = i` evaluation on `ℚ(√(-3))`)**: the literal
`\eqref{Exact evaluation at z=i}` identity with `2π √(n / 3)` and `3 / (4π²)` fails on
`F = QuadraticAlgebra ℚ (-3) 0` (`m = 3`). -/
theorem cor_2_10_false_at_I_quadraticAlgebra_neg_three
    (hfalse :
      let F := QuadraticAlgebra ℚ (-3) 0
      ((∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ))) : ℝ) : ℂ) =
        1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) +
          (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * (3 : ℂ) /
            (4 * (Real.pi : ℂ) ^ 2)) :
    False := by
  set F := QuadraticAlgebra ℚ (-3) 0
  have hd : Module.finrank ℚ F = 2 := finrank_quadraticAlgebra (-3) 0
  have htrue := dedekindSteenSeries_neg_one_I_of_isTotallyComplex_of_finrank_eq_two F hd
  rw [natAbs_discr_quadraticAlgebra_neg_three] at htrue
  have hdiff_C :
      (((∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
          Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ)))) -
        (∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
          Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ)))) : ℝ) : ℂ) =
      ((NumberField.dedekindZeta_residue F * zetaZeroLeadCoeff F *
          (9 / (16 * Real.pi ^ 2)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Nat.cast_ofNat] at htrue ⊢
    dsimp only [F] at hfalse htrue ⊢
    rw [zetaZeroLeadCoeff_eq_eval_zero_of_isTotallyComplex_of_finrank_eq_two F hd]
    have hcomb := congrArg₂ (· - · / 2) hfalse htrue
    simp only [div_eq_mul_inv, mul_inv] at hcomb ⊢; linear_combination hcomb
  have hlhs : 0 <
      (∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
          Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ)))) -
        (∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
          Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ)))) :=
    sub_pos.mpr (by simpa using tsum_besselK_zero_lt_quadraticAlgebra_neg_three (-1))
  have hrhs : NumberField.dedekindZeta_residue F * zetaZeroLeadCoeff F *
      (9 / (16 * Real.pi ^ 2)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (NumberField.dedekindZeta_residue_pos F)
      (zetaZeroLeadCoeff_neg F)) (by positivity)
  linarith [Complex.ofReal_injective hdiff_C]

/-- **Counterexample (Corollary 2.10 modular relation on `ℚ(√(-3))`)**: the literal
`\eqref{U at k=-1}` identity with `2π √(nz / 3)` and `3 / π²` fails on
`F = QuadraticAlgebra ℚ (-3) 0` (`m = 3`). -/
theorem cor_2_10_false_modular_quadraticAlgebra_neg_three
    (hfalse : ∀ z : ℂ, 0 < z.im →
      let F := QuadraticAlgebra ℚ (-3) 0
      let U : ℂ → ℂ := fun w ↦
        2 * ∑' n : ℕ, generalizedDivisor F 1 (n + 1) *
          Complex.besselK 0 (2 * (Real.pi : ℂ) *
            (((n + 1 : ℕ) : ℂ) * w / (3 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Complex.I * Real.pi / 4)) -
          dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1)
      z ^ 2 * U z = U (-1 / z) +
        (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * Complex.I * z * (3 : ℂ) /
          (Real.pi : ℂ) ^ 2) :
    False := by
  set F := QuadraticAlgebra ℚ (-3) 0
  have hI := hfalse Complex.I (by simp)
  dsimp only [F] at hI
  have htsum_eq :
      (∑' n : ℕ, generalizedDivisor F 1 (n + 1) *
        Complex.besselK 0 (2 * (Real.pi : ℂ) *
          (((n + 1 : ℕ) : ℂ) * Complex.I / (3 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4))) =
      ((∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    rw [show ((n + 1 : ℕ) : ℂ) * Complex.I / (3 : ℂ) =
        ((((n + 1 : ℕ) : ℝ) / (3 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      besselK_zero_mul_I_cpow_half (by positivity), Complex.ofReal_mul]
    congr 1; simpa using generalizedDivisor_ofReal_eq_re F 1 (n + 1)
  rw [show (-1 : ℂ) / Complex.I = Complex.I by field_simp [Complex.I_ne_zero]; rw [Complex.I_sq],
    htsum_eq, Complex.I_sq, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I] at hI
  dsimp only [F] at hI
  refine cor_2_10_false_at_I_quadraticAlgebra_neg_three ?_
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at hI ⊢; linear_combination -2 * hI

/-! ### Repaired Remark 4 (`z = i`, quadratic imaginary specializations and counterexample) -/

/-- **Repaired Remark 4 (`m % 4 ≠ 3`, `z = i`)**: exact `\eqref{Exact evaluation_quad_imag_i}`
for squarefree `m` with `m % 4 = 1 ∨ m % 4 = 2` and `2 ≤ k` (hence for all `k ≥ 3`). -/
theorem remark_4_I_quadraticAlgebra_neg_of_mod_four_ne_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 1 ∨ m % 4 = 2) {k : ℕ} (hk : 2 ≤ k) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    ((∑' n : ℕ, (generalizedDivisor F (2 * (k : ℂ) - 1) (n + 1)).re *
      Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) =
      1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (1 - 2 * (k : ℂ)) := by
  intro F
  have hval := remark_4_I_of_isTotallyComplex_of_finrank_eq_two F
    (finrank_quadraticAlgebra (-(m : ℚ)) 0) hk
  rw [natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_one_or_two hsf hm4] at hval
  simp_rw [show ∀ n : ℕ, Real.besselK 0 (4 * Real.pi *
      Real.sqrt (((n + 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ))) =
    Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) from
    fun n ↦ by rw [sqrt_div_four_mul_im n m]; ring_nf] at hval
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hval; linear_combination hval / 2

/-- **Repaired Remark 4 (`m % 4 = 3`, `z = i`)**: for squarefree `m` with `m % 4 = 3`
(`|D| = m`) and `2 ≤ k`, `2π √(n / m)` is replaced by `4π √(n / m)`. -/
theorem remark_4_I_quadraticAlgebra_neg_of_mod_four_eq_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 3) {k : ℕ} (hk : 2 ≤ k) :
    let F := QuadraticAlgebra ℚ (-(m : ℚ)) 0
    ((∑' n : ℕ, (generalizedDivisor F (2 * (k : ℂ) - 1) (n + 1)).re *
      Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) =
      1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (1 - 2 * (k : ℂ)) := by
  intro F
  have hval := remark_4_I_of_isTotallyComplex_of_finrank_eq_two F
    (finrank_quadraticAlgebra (-(m : ℚ)) 0) hk
  rw [natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_three hsf hm4,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hval; linear_combination hval / 2

/-- **Counterexample (Remark 4 on `ℚ(√(-3))`)**: for every `2 ≤ k` (including `k ≥ 3`), literal
`\eqref{Exact evaluation_quad_imag_i}` with `2π √(n / 3)` fails on `F = QuadraticAlgebra ℚ (-3) 0`
(`m = 3`). -/
theorem remark_4_false_quadraticAlgebra_neg_three {k : ℕ} (hk : 2 ≤ k)
    (hfalse :
      let F := QuadraticAlgebra ℚ (-3) 0
      ((∑' n : ℕ, (generalizedDivisor F (2 * (k : ℂ) - 1) (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (3 : ℝ))) : ℝ) : ℂ) =
        1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (1 - 2 * (k : ℂ))) :
    False := by
  have htrue := remark_4_I_quadraticAlgebra_neg_of_mod_four_eq_three (m := 3)
    Nat.prime_three.squarefree (by decide) hk
  have heq := Complex.ofReal_injective (htrue.trans hfalse.symm)
  have hlt := tsum_besselK_zero_lt_quadraticAlgebra_neg_three (1 - 2 * (k : ℝ))
  rw [show -((1 - 2 * (k : ℝ) : ℝ) : ℂ) = 2 * (k : ℂ) - 1 by push_cast; ring] at hlt
  exact hlt.ne (by simpa using heq)

/-! ### Intended-domain non-vacuity witness: `ℚ(i)` (`m = 1`, `z = i`) -/

/-- **Intended-domain witness**: jointly instantiates Theorem 2.8 (`k = 1`, `k = -1`), repaired
Corollary 2.9 (`k = 1`), repaired Corollary 2.10 (modular relation and `z = i` evaluation),
Corollary 2.11 (`k = 2`), and repaired Remark 4 (`k = 3`) on `ℚ(i)` (`QuadraticAlgebra ℚ (-1) 0`,
`m = 1`, `z = Complex.I`). -/
theorem quadraticAlgebra_neg_one_witness :
    (NumberField.discr (QuadraticAlgebra ℚ (-1) 0)).natAbs = 4 * 1 ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     transformedSeriesPos F 1 Complex.I =
       (-1 : ℂ) ^ (1 + nrComplexPlaces F) * Complex.I ^ 2 *
         transformedSeriesPos F 1 (-1 / Complex.I) + resTermNegOdd F 1 1 Complex.I) ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     transformedSeriesNeg F (-1) Complex.I =
       (-1 : ℂ) ^ ((-1 : ℤ) + (nrComplexPlaces F : ℤ)) * Complex.I ^ (-2 : ℤ) *
         transformedSeriesNeg F (-1) (-1 / Complex.I) + resTermNegCase F (-1) Complex.I) ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     let S : ℂ → ℂ := fun w ↦
       2 * ∑' n : ℕ, generalizedDivisor F (-3) (n + 1) *
         Complex.besselK 0 (2 * Real.pi *
           (((n + 1 : ℕ) : ℂ) * w / (1 : ℂ)) ^ (1 / 2 : ℂ) *
           Complex.exp (-Complex.I * Real.pi / 4)) -
         resTermZero F 1 w -
         (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 4 *
           (Complex.I * (1 : ℂ) / ((Real.pi : ℂ) ^ 2 * w))
     S Complex.I = (-1 : ℂ) ^ 2 * Complex.I ^ 2 * S (-1 / Complex.I) +
       -deriv (dedekindZetaC F) (-1) / (1 : ℂ) ^ 2 * dedekindZetaC F 2 *
         ((Real.pi : ℂ) ^ 2 * Complex.I * Complex.I / (1 : ℂ)) ^ 1) ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     let U : ℂ → ℂ := fun w ↦
       2 * ∑' n : ℕ, generalizedDivisor F 1 (n + 1) *
         Complex.besselK 0 (2 * (Real.pi : ℂ) *
           (((n + 1 : ℕ) : ℂ) * w / (1 : ℂ)) ^ (1 / 2 : ℂ) *
           Complex.exp (-Complex.I * Real.pi / 4)) -
         dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1)
     Complex.I ^ 2 * U Complex.I = U (-1 / Complex.I) +
       (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * Complex.I * Complex.I *
         (1 : ℂ) / (Real.pi : ℂ) ^ 2) ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     ((∑' n : ℕ, (generalizedDivisor F 1 (n + 1)).re *
       Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (1 : ℝ))) : ℝ) : ℂ) =
       1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (-1) +
         (NumberField.dedekindZeta_residue F : ℂ) * dedekindZetaC F 0 * (1 : ℂ) /
           (4 * (Real.pi : ℂ) ^ 2)) ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     Complex.I ^ 4 *
       (dedekindSteenSeries F (-3) Complex.I -
         (zetaZeroLeadCoeff F : ℂ) *
           iteratedDeriv (nrComplexPlaces F) (dedekindZetaC F) (-3) /
           ((nrComplexPlaces F).factorial : ℂ)) =
       (-1 : ℂ) ^ (2 + nrComplexPlaces F) *
         (dedekindSteenSeries F (-3) (-1 / Complex.I) -
           (zetaZeroLeadCoeff F : ℂ) *
             iteratedDeriv (nrComplexPlaces F) (dedekindZetaC F) (-3) /
             ((nrComplexPlaces F).factorial : ℂ))) ∧
    (let F := QuadraticAlgebra ℚ (-1) 0
     ((∑' n : ℕ, (generalizedDivisor F 5 (n + 1)).re *
       Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (1 : ℝ))) : ℝ) : ℂ) =
       1 / 2 * dedekindZetaC F 0 * deriv (dedekindZetaC F) (-5)) := by
  set F := QuadraticAlgebra ℚ (-1) 0
  have hI : 0 < Complex.I.im := by simp
  have hsf : Squarefree (1 : ℕ) := _root_.squarefree_one
  have hm4 : (1 : ℕ) % 4 = 1 ∨ (1 : ℕ) % 4 = 2 := Or.inl (by decide)
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using transformedSeriesPos_of_isTotallyComplex F (k := 1) le_rfl hI
  · simpa using transformedSeriesNeg_of_isTotallyComplex F (k := -1) (by omega) hI
  · have h := dedekindSteenSeries_pos_modular_relation_quadraticAlgebra_neg_of_mod_four_ne_three
      hsf hm4 (k := 1) le_rfl hI
    dsimp only at h
    simp only [Nat.cast_one, mul_one, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, add_zero] at h
    rw [show (-2 - 1 : ℂ) = -3 by norm_num, show (2 + 2 : ℂ) = 4 by norm_num,
      show (1 - 2 : ℂ) = -1 by norm_num, show (2 - 2 + 2 : ℂ) = 2 by norm_num] at h
    simpa [F] using h
  · simpa [F] using cor_2_10_modular_quadraticAlgebra_neg_of_mod_four_ne_three hsf hm4 hI
  · simpa [F] using cor_2_10_I_quadraticAlgebra_neg_of_mod_four_ne_three hsf hm4
  · have h := dedekindSteenSeries_neg_modular_relation_of_isTotallyComplex_of_ne F (k := 2)
      (by omega) (by omega) hI
    rw [show 1 - 2 * ((2 : ℕ) : ℂ) = -3 by norm_num] at h; simpa [F] using h
  · have h := remark_4_I_quadraticAlgebra_neg_of_mod_four_ne_three hsf hm4 (k := 3) (by omega)
    dsimp only at h
    rw [show 2 * ((3 : ℕ) : ℂ) - 1 = 5 by norm_num,
      show 1 - 2 * ((3 : ℕ) : ℂ) = -5 by norm_num] at h; simpa [F] using h

end QuadraticSpecializations

end Papers.arxiv_2407_03660

end
