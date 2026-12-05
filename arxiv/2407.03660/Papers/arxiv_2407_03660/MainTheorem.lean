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

public import Papers.arxiv_2407_03660.ContourShift
public import Papers.arxiv_2407_03660.DedekindZetaTools
public import Papers.arxiv_2407_03660.SteenSeries

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Main Transformation Formula for Generalized Dedekind–Steen Series

This module formalizes the main modular-type transformation formula for the generalized
Dedekind–Steen series $\mathfrak{F}_{K, 2k+1}(z)$ over an arbitrary number field $K$ for nonzero
integers $k$, proved under standard Lean axioms:

1. **Residual terms and transformed series**: definitions of $\mathfrak{R}_0(z)$,
   $\mathfrak{R}_1(z)$, $\mathfrak{R}_{-(2j-1)}(z)$, $\mathfrak{R}_{-2j}(z)$, and
   $\mathfrak{S}_{K, 2k+1}(z)$ for $k > 0$, together with $\mathfrak{U}_{K, 2k+1}(z)$ and
   $\mathfrak{R}(z)$ for $k < 0$.
2. **Residue identifications, Leibniz logarithmic expansion, and holomorphy**: identification of
   each residual term with the contour residue of $\Lambda_{K, k}(s) (-i z)^{-s}$, finite
   Leibniz expansion in powers of $-\log(-i z)$, and analyticity on the upper half-plane
   $\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$.
3. **Rectangular contour shift, functional-equation reflection, and analytic continuation**:
   vertical contour shift on the positive imaginary axis $z = i y$ ($y > 0$), reflection via the
   functional equation of $\Lambda_{K, k}(s)$, residue pairing between $(0, -2k)$ and
   $(1, -2k-1)$, and analytic continuation from $i (0, \infty)$ to the full upper half-plane.

## Main declarations

* `Papers.arxiv_2407_03660.resTermZero`, `Papers.arxiv_2407_03660.resTermOne`,
  `Papers.arxiv_2407_03660.resTermNegOdd`, `Papers.arxiv_2407_03660.resTermNegEven`,
  `Papers.arxiv_2407_03660.transformedSeriesPos`
* `Papers.arxiv_2407_03660.transformedSeriesNeg`, `Papers.arxiv_2407_03660.resTermNegCase`
* `Papers.arxiv_2407_03660.residue_lambdaProd_mul_cpow_eq_sum`,
  `Papers.arxiv_2407_03660.residue_lambdaProd_mul_cpow_zero_of_neg`
* `Papers.arxiv_2407_03660.dedekindSteenSeries_mul_I_eq_reflect_add_sum_residue`
* `Papers.arxiv_2407_03660.transformedSeriesPos_modular_relation_nat`,
  `Papers.arxiv_2407_03660.transformedSeriesPos_modular_relation`,
  `Papers.arxiv_2407_03660.transformedSeriesNeg_modular_relation`

## Source correspondence

* `main.tex` (`arXiv:2407.03660`):
  * Theorem 2.1 (`\label{DB}`, `\label{Lamda_F_k}`, `\label{for k<0}`,
    `\label{Residue at 1 for k negative}`, lines 285–356): `resTermZero`, `resTermOne`,
    `resTermNegOdd`, `resTermNegEven`, `transformedSeriesPos`, `transformedSeriesNeg`,
    `resTermNegCase`, `transformedSeriesPos_modular_relation_nat`,
    `transformedSeriesPos_modular_relation`, `transformedSeriesNeg_modular_relation`.
  * Proof of Theorem 2.1 (`\label{1st_Integral}`–`\label{R_1^1}`, lines 843–1079):
    `residue_lambdaProd_mul_cpow_eq_sum`, `resTermZero_eq_residue`, `resTermOne_eq_residue`,
    `resTermNegOdd_eq_residue`, `resTermNegEven_eq_residue`, `resTermNegCase_eq_residue`,
    `residue_lambdaProd_mul_cpow_zero_of_neg`,
    `dedekindSteenSeries_mul_I_eq_reflect_add_sum_residue`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set MeasureTheory NumberField NumberField.InfinitePlace TauCeti.LFunctions
open scoped BigOperators Topology

/-! ### Residual terms and transformed series definitions -/

/-- The residual term at `s = 0` associated with `lambdaProd K k s * (-I * z) ^ (-s)`, defined by
the punctured iterated-derivative limit of order `nrComplexPlaces K`. -/
def resTermZero (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) : ℂ :=
  ((nrComplexPlaces K).factorial : ℂ)⁻¹ *
    limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
      iteratedDeriv (nrComplexPlaces K)
        (fun w ↦ w ^ (nrComplexPlaces K + 1) *
          (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s)

/-- Definitional unfolding of `resTermZero`. -/
theorem resTermZero_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) :
    resTermZero K k z =
      ((nrComplexPlaces K).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (0 : ℂ)) (fun s ↦
          iteratedDeriv (nrComplexPlaces K)
            (fun w ↦ w ^ (nrComplexPlaces K + 1) *
              (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by rfl

/-- The simple-pole residual term at `s = 1` associated with
`lambdaProd K k s * (-I * z) ^ (-s)`. -/
def resTermOne (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) : ℂ :=
  (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
    (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
      ((2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * z))

/-- Definitional unfolding of `resTermOne`. -/
theorem resTermOne_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) :
    resTermOne K k z =
      (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
        (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
          ((2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * z)) := by rfl

/-- The residual term at the negative odd integer `s = -(2j - 1)` associated with
`lambdaProd K k s * (-I * z) ^ (-s)`, defined via the punctured iterated-derivative limit of
order `nrRealPlaces K + nrComplexPlaces K - 1`. -/
def resTermNegOdd (K : Type*) [Field K] [NumberField K] (k : ℤ) (j : ℕ) (z : ℂ) : ℂ :=
  ((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
    limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
      iteratedDeriv (nrRealPlaces K + nrComplexPlaces K - 1)
        (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ (nrRealPlaces K + nrComplexPlaces K) *
          (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s)

/-- Definitional unfolding of `resTermNegOdd`. -/
theorem resTermNegOdd_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegOdd K k j z =
      ((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (-(2 * (j : ℂ) - 1))) (fun s ↦
          iteratedDeriv (nrRealPlaces K + nrComplexPlaces K - 1)
            (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ (nrRealPlaces K + nrComplexPlaces K) *
              (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by rfl

/-- The residual term at the negative even integer `s = -2j` associated with
`lambdaProd K k s * (-I * z) ^ (-s)`. When `nrComplexPlaces K = 0` (totally real fields),
`lambdaProd K k` is holomorphic at `-2j` for `1 ≤ j ≤ k - 1`, so the residue vanishes. -/
def resTermNegEven (K : Type*) [Field K] [NumberField K] (k : ℤ) (j : ℕ) (z : ℂ) : ℂ :=
  if nrComplexPlaces K = 0 then 0
  else
    ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
      limUnder (𝓝[≠] (-2 * (j : ℂ))) (fun s ↦
        iteratedDeriv (nrComplexPlaces K - 1)
          (fun w ↦ (w + 2 * (j : ℂ)) ^ nrComplexPlaces K *
            (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s)

/-- Definitional unfolding of `resTermNegEven`. -/
theorem resTermNegEven_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegEven K k j z =
      if nrComplexPlaces K = 0 then 0
      else
        ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
          limUnder (𝓝[≠] (-2 * (j : ℂ))) (fun s ↦
            iteratedDeriv (nrComplexPlaces K - 1)
              (fun w ↦ (w + 2 * (j : ℂ)) ^ nrComplexPlaces K *
                (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by rfl

/-- When `nrComplexPlaces K = 0`, the negative-even residual term `resTermNegEven` is zero. -/
@[simp]
theorem resTermNegEven_of_nrComplexPlaces_eq_zero (K : Type*) [Field K] [NumberField K]
    (hr₂ : nrComplexPlaces K = 0) (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegEven K k j z = 0 := by
  rw [resTermNegEven_def, ite_eq_left hr₂]

/-- When `1 ≤ nrComplexPlaces K`, `resTermNegEven` unfolds to the punctured iterated-derivative
limit of order `nrComplexPlaces K - 1` at `s = -2j`. -/
theorem resTermNegEven_of_pos (K : Type*) [Field K] [NumberField K]
    (hr₂ : 1 ≤ nrComplexPlaces K) (k : ℤ) (j : ℕ) (z : ℂ) :
    resTermNegEven K k j z =
      ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
        limUnder (𝓝[≠] (-2 * (j : ℂ))) (fun s ↦
          iteratedDeriv (nrComplexPlaces K - 1)
            (fun w ↦ (w + 2 * (j : ℂ)) ^ nrComplexPlaces K *
              (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s) := by
  rw [resTermNegEven_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- The residue-corrected Dedekind–Steen series for positive `k`, obtained by subtracting the
residual contributions at `s = 0` and `s = 1`. -/
def transformedSeriesPos (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) : ℂ :=
  dedekindSteenSeries K (2 * (k : ℂ) + 1) z - resTermZero K k z - resTermOne K k z

/-- Definitional unfolding of `transformedSeriesPos`. -/
theorem transformedSeriesPos_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) :
    transformedSeriesPos K k z =
      dedekindSteenSeries K (2 * (k : ℂ) + 1) z - resTermZero K k z - resTermOne K k z := by rfl

/-- The constant-corrected Dedekind–Steen series for negative `k`, obtained by subtracting the
simple-pole residue at `s = 0`. -/
def transformedSeriesNeg (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) : ℂ :=
  dedekindSteenSeries K (2 * (k : ℂ) + 1) z -
    (zetaZeroLeadCoeff K : ℂ) *
      iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (2 * (k : ℂ) + 1) /
      ((nrComplexPlaces K).factorial : ℂ)

/-- Definitional unfolding of `transformedSeriesNeg`. -/
theorem transformedSeriesNeg_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) :
    transformedSeriesNeg K k z =
      dedekindSteenSeries K (2 * (k : ℂ) + 1) z -
        (zetaZeroLeadCoeff K : ℂ) *
          iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (2 * (k : ℂ) + 1) /
          ((nrComplexPlaces K).factorial : ℂ) := by rfl

/-- The residual term at `s = 1` in the transformation formula for negative `k`, which is nonzero
only when `k = -1` and `K` has degree `1` (`(r₁, r₂) = (1, 0)`) or imaginary quadratic signature
(`(r₁, r₂) = (0, 1)`). -/
def resTermNegCase (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) : ℂ :=
  if k = -1 ∧ nrRealPlaces K = 1 ∧ nrComplexPlaces K = 0 then
    -Complex.I / (4 * (Real.pi : ℂ) * z)
  else if k = -1 ∧ nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 then
    (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 0 *
      ((NumberField.discr K).natAbs : ℂ) * Complex.I / ((2 * (Real.pi : ℂ)) ^ 2 * z)
  else 0

/-- Definitional unfolding of `resTermNegCase`. -/
theorem resTermNegCase_def (K : Type*) [Field K] [NumberField K] (k : ℤ) (z : ℂ) :
    resTermNegCase K k z =
      if k = -1 ∧ nrRealPlaces K = 1 ∧ nrComplexPlaces K = 0 then
        -Complex.I / (4 * (Real.pi : ℂ) * z)
      else if k = -1 ∧ nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 then
        (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K 0 *
          ((NumberField.discr K).natAbs : ℂ) * Complex.I / ((2 * (Real.pi : ℂ)) ^ 2 * z)
      else 0 := by rfl

/-! ### Local Leibniz expansion, residue evaluations, and upper-half-plane holomorphy -/

private lemma nrReal_add_two_nrComplex_eq (K : Type*) [Field K] [NumberField K] :
    nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K := by
  simpa [nrRealPlaces, nrComplexPlaces, Nat.card_eq_fintype_card] using
    card_add_two_mul_card_eq_rank K

private lemma one_le_nrReal_add_nrComplex_of_nf (K : Type*) [Field K] [NumberField K] :
    1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  have := nrReal_add_two_nrComplex_eq K
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.im) :
    -Complex.I * z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hz]))

private lemma neg_I_mul_ne_zero {z : ℂ} (hz : 0 < z.im) : -Complex.I * z ≠ 0 :=
  Complex.slitPlane_ne_zero (neg_I_mul_mem_slitPlane hz)

private lemma iteratedDeriv_exp_const_mul (c : ℂ) (j : ℕ) (s₀ : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ Complex.exp (c * w)) s₀ = c ^ j * Complex.exp (c * s₀) := by
  have hexp : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := fun n ↦ by
    induction n with
    | zero => ext w; simp
    | succ n ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  have := congrFun (iteratedDeriv_comp_const_mul (n := j) Complex.contDiff_exp c) s₀
  simpa only [hexp j] using this

private lemma analyticAt_cpow_neg {u : ℂ} (hu : u ≠ 0) (s₀ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ u ^ (-w)) s₀ := by
  have heq : (fun w : ℂ ↦ u ^ (-w)) = fun w : ℂ ↦ Complex.exp (-Complex.log u * w) := by
    ext w; rw [Complex.cpow_def_of_ne_zero hu]; congr 1; ring
  rw [heq]
  exact (Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)).analyticAt s₀

private lemma meromorphicOrderAt_lambdaProd_mul_cpow (K : Type*) [Field K] [NumberField K]
    (k : ℤ) {u : ℂ} (hu : u ≠ 0) (s₀ : ℂ) :
    meromorphicOrderAt (fun s : ℂ ↦ lambdaProd K k s * u ^ (-s)) s₀ =
      meromorphicOrderAt (lambdaProd K k) s₀ := by
  have hcomm : (fun s : ℂ ↦ lambdaProd K k s * u ^ (-s)) =
      (fun s : ℂ ↦ u ^ (-s)) * lambdaProd K k := by
    ext s; simp [mul_comm]
  rw [hcomm]
  exact meromorphicOrderAt_mul_of_ne_zero (analyticAt_cpow_neg hu s₀)
    (cpow_ne_zero_iff.mpr (Or.inl hu))

/-- Finite Leibniz expansion for the contour residue of `lambdaProd K k s * (-I * z) ^ (-s)` at a
pole `s₀` of order at most `m`: if `(s - s₀) ^ m * lambdaProd K k s` agrees on a punctured
neighborhood of `s₀` with an analytic function `φ`, then the residue expands as a polynomial of
degree at most `m - 1` in `-log (-I * z)` multiplied by `(-I * z) ^ (-s₀)`. -/
theorem residue_lambdaProd_mul_cpow_eq_sum (K : Type*) [Field K] [NumberField K] (k : ℤ)
    {s₀ : ℂ} {m : ℕ} {φ : ℂ → ℂ} (hm : 1 ≤ m) (hφ : AnalyticAt ℂ φ s₀)
    (heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ m * lambdaProd K k s = φ s) {z : ℂ} (hz : 0 < z.im) :
    TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ =
      ((m - 1).factorial : ℂ)⁻¹ * (-Complex.I * z) ^ (-s₀) *
        ∑ j ∈ Finset.range m,
          ((m - 1).choose j : ℂ) * iteratedDeriv (m - 1 - j) φ s₀ *
            (-Complex.log (-Complex.I * z)) ^ j := by
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  let e : ℂ → ℂ := fun w ↦ (-Complex.I * z) ^ (-w)
  have he_an : AnalyticAt ℂ e s₀ := analyticAt_cpow_neg hu s₀
  have he_eq : e = fun w ↦ Complex.exp (-Complex.log (-Complex.I * z) * w) := by
    ext w; dsimp [e]; rw [Complex.cpow_def_of_ne_zero hu]; congr 1; ring
  have hψ_an : AnalyticAt ℂ (e * φ) s₀ := he_an.mul hφ
  have hψ_eq : ∀ᶠ s in 𝓝[≠] s₀,
      (s - s₀) ^ m * (lambdaProd K k s * (-Complex.I * z) ^ (-s)) = (e * φ) s := by
    filter_upwards [heq] with s hs
    simp only [Pi.mul_apply, e]
    linear_combination hs * (-Complex.I * z) ^ (-s)
  rw [residue_eq_of_pow_mul_eventuallyEq_analyticAt hm hψ_an hψ_eq,
    iteratedDeriv_mul he_an.contDiffAt hφ.contDiffAt,
    show m - 1 + 1 = m by omega]
  have hsum : (∑ j ∈ Finset.range m,
      ((m - 1).choose j : ℂ) * iteratedDeriv j e s₀ * iteratedDeriv (m - 1 - j) φ s₀) =
      (-Complex.I * z) ^ (-s₀) *
        ∑ j ∈ Finset.range m,
          ((m - 1).choose j : ℂ) * iteratedDeriv (m - 1 - j) φ s₀ *
            (-Complex.log (-Complex.I * z)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he_eq, iteratedDeriv_exp_const_mul,
      show Complex.exp (-Complex.log (-Complex.I * z) * s₀) = (-Complex.I * z) ^ (-s₀) by
        rw [Complex.cpow_def_of_ne_zero hu]; congr 1; ring]
    ring
  rw [hsum, mul_assoc]

private lemma analyticOnNhd_residue_lambdaProd_mul_cpow (K : Type*) [Field K] [NumberField K]
    (k : ℤ) {s₀ : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (lambdaProd K k) s₀) :
    AnalyticOnNhd ℂ
      (fun z ↦ TauCeti.Contour.residue
        (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀)
      {z : ℂ | 0 < z.im} := by
  have hmero : MeromorphicAt (lambdaProd K k) s₀ :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ s₀)).meromorphicAt
  obtain ⟨φ, hφ, hfg⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hmero hord
  have heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ m * lambdaProd K k s = φ s := by
    filter_upwards [hfg, self_mem_nhdsWithin] with s hs hne
    rw [hs, smul_eq_mul, zpow_neg, zpow_natCast,
      mul_inv_cancel_left₀ (pow_ne_zero m (sub_ne_zero.mpr hne))]
  let F : ℂ → ℂ := fun z ↦
    ((m - 1).factorial : ℂ)⁻¹ * (-Complex.I * z) ^ (-s₀) *
      ∑ j ∈ Finset.range m,
        ((m - 1).choose j : ℂ) * iteratedDeriv (m - 1 - j) φ s₀ *
          (-Complex.log (-Complex.I * z)) ^ j
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have hslit : -Complex.I * z ∈ Complex.slitPlane := neg_I_mul_mem_slitPlane hz
    have hmul : AnalyticAt ℂ (fun w : ℂ ↦ -Complex.I * w) z := analyticAt_const.mul analyticAt_id
    have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (-Complex.I * w) ^ (-s₀)) z :=
      hmul.cpow analyticAt_const hslit
    have hlog_at : AnalyticAt ℂ Complex.log (-Complex.I * z) :=
      DifferentiableOn.analyticAt
        (fun u hu ↦ (Complex.differentiableAt_log hu).differentiableWithinAt)
        (Complex.isOpen_slitPlane.mem_nhds hslit)
    have hlog : AnalyticAt ℂ (fun w : ℂ ↦ -Complex.log (-Complex.I * w)) z :=
      (hlog_at.comp hmul).neg
    refine (analyticAt_const.mul hcpow).mul ?_
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (hlog.fun_pow j)
  refine hF.congr (isOpen_lt continuous_const Complex.continuous_im) fun z hz ↦ ?_
  exact (residue_lambdaProd_mul_cpow_eq_sum K k hm hφ heq hz).symm

private lemma meromorphicOrderAt_lambdaProd_zero_ge_of_pos (K : Type*) [Field K] [NumberField K]
    {k : ℤ} (hk : 0 < k) :
    ((-(nrComplexPlaces K + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (lambdaProd K k) 0 := by
  have h := meromorphicOrderAt_lambdaProd_ge_neg K k 0
  rw [Int.cast_zero] at h
  simpa only [↓reduceIte, hk] using h

/-- For `0 < k` and `0 < z.im`, `resTermZero K k z` equals the contour residue of
`s ↦ lambdaProd K k s * (-I * z) ^ (-s)` at `s = 0`. -/
theorem resTermZero_eq_residue (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : 0 < k)
    {z : ℂ} (hz : 0 < z.im) :
    resTermZero K k z =
      TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 0 := by
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hmero : MeromorphicAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 0 :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ 0)).meromorphicAt.mul
      (analyticAt_cpow_neg hu 0).meromorphicAt
  have hord : ((-(nrComplexPlaces K + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 0 := by
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hu 0]
    exact meromorphicOrderAt_lambdaProd_zero_ge_of_pos K hk
  have hres := residue_eq_limUnder_iteratedDeriv_pow_mul (Nat.succ_pos (nrComplexPlaces K))
    hmero hord
  simpa [resTermZero_def] using hres.symm

/-- For `0 < k` and `0 < z.im`, the punctured iterated-derivative quotient at `s = 0` converges to
`resTermZero K k z`. -/
theorem tendsto_resTermZero (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : 0 < k)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun s ↦ ((nrComplexPlaces K).factorial : ℂ)⁻¹ *
        iteratedDeriv (nrComplexPlaces K)
          (fun w ↦ w ^ (nrComplexPlaces K + 1) *
            (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (resTermZero K k z)) := by
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hmero : MeromorphicAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 0 :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ 0)).meromorphicAt.mul
      (analyticAt_cpow_neg hu 0).meromorphicAt
  have hord : ((-(nrComplexPlaces K + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 0 := by
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hu 0]
    exact meromorphicOrderAt_lambdaProd_zero_ge_of_pos K hk
  rw [resTermZero_eq_residue K hk hz]
  simpa using tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt
    (Nat.succ_pos (nrComplexPlaces K)) hmero hord

/-- For `0 < k`, `resTermZero K k` is holomorphic on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_resTermZero (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : 0 < k) :
    AnalyticOnNhd ℂ (resTermZero K k) {z : ℂ | 0 < z.im} :=
  (analyticOnNhd_residue_lambdaProd_mul_cpow K k (Nat.succ_pos (nrComplexPlaces K))
    (meromorphicOrderAt_lambdaProd_zero_ge_of_pos K hk)).congr
    (isOpen_lt continuous_const Complex.continuous_im) fun _ hz ↦
      (resTermZero_eq_residue K hk hz).symm

private lemma meromorphicOrderAt_lambdaProd_negOdd_ge (K : Type*) [Field K] [NumberField K]
    {k : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) :
    (-((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (lambdaProd K k) (-(2 * (j : ℂ) - 1)) := by
  set n : ℤ := -(2 * (j : ℤ) - 1)
  have hcast : (-(2 * (j : ℂ) - 1)) = (n : ℂ) := by simp [n]
  rw [hcast]
  have h := meromorphicOrderAt_lambdaProd_ge_neg K k n
  have hn0 : n ≠ 0 := by omega
  have hn2k : n ≠ -2 * k := by omega
  have hn1 : ¬ (n = 1 ∨ n = -2 * k - 1) := by omega
  have hrange : -2 * k < n ∧ n < 0 := by omega
  have hodd : ¬ Even (-n).toNat := by
    rintro ⟨t, ht⟩
    have : (-n).toNat = 2 * j - 1 := by omega
    omega
  simp only [hn0, hn2k, hn1, hrange, and_self, hodd, ↓reduceIte] at h
  exact h

/-- For `1 ≤ j`, `(j : ℤ) ≤ k`, and `0 < z.im`, `resTermNegOdd K k j z` equals the contour residue
of `s ↦ lambdaProd K k s * (-I * z) ^ (-s)` at `s = -(2j - 1)`. -/
theorem resTermNegOdd_eq_residue (K : Type*) [Field K] [NumberField K] {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) {z : ℂ} (hz : 0 < z.im) :
    resTermNegOdd K k j z =
      TauCeti.Contour.residue
        (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) (-(2 * (j : ℂ) - 1)) := by
  set s₀ : ℂ := -(2 * (j : ℂ) - 1)
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hm : 1 ≤ nrRealPlaces K + nrComplexPlaces K := one_le_nrReal_add_nrComplex_of_nf K
  have hmero : MeromorphicAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ s₀)).meromorphicAt.mul
      (analyticAt_cpow_neg hu s₀).meromorphicAt
  have hord : (-((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ := by
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hu s₀]
    exact meromorphicOrderAt_lambdaProd_negOdd_ge K hj1 hjk
  have hres := residue_eq_limUnder_iteratedDeriv_pow_mul hm hmero hord
  have hsub : ∀ w : ℂ, w - s₀ = w + 2 * (j : ℂ) - 1 := fun w ↦ by dsimp [s₀]; ring
  simpa only [resTermNegOdd_def, hsub] using hres.symm

/-- For `1 ≤ j`, `(j : ℤ) ≤ k`, and `0 < z.im`, the punctured iterated-derivative quotient at
`s = -(2j - 1)` converges to `resTermNegOdd K k j z`. -/
theorem tendsto_resTermNegOdd (K : Type*) [Field K] [NumberField K] {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun s ↦ ((nrRealPlaces K + nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (nrRealPlaces K + nrComplexPlaces K - 1)
          (fun w ↦ (w + 2 * (j : ℂ) - 1) ^ (nrRealPlaces K + nrComplexPlaces K) *
            (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s)
      (𝓝[≠] (-(2 * (j : ℂ) - 1))) (𝓝 (resTermNegOdd K k j z)) := by
  set s₀ : ℂ := -(2 * (j : ℂ) - 1)
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hm : 1 ≤ nrRealPlaces K + nrComplexPlaces K := one_le_nrReal_add_nrComplex_of_nf K
  have hmero : MeromorphicAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ s₀)).meromorphicAt.mul
      (analyticAt_cpow_neg hu s₀).meromorphicAt
  have hord : (-((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ := by
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hu s₀]
    exact meromorphicOrderAt_lambdaProd_negOdd_ge K hj1 hjk
  have hsub : ∀ w : ℂ, w - s₀ = w + 2 * (j : ℂ) - 1 := fun w ↦ by dsimp [s₀]; ring
  rw [resTermNegOdd_eq_residue K hj1 hjk hz]
  simpa only [hsub] using tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt hm hmero hord

/-- For `1 ≤ j` and `(j : ℤ) ≤ k`, `resTermNegOdd K k j` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_resTermNegOdd (K : Type*) [Field K] [NumberField K] {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k) :
    AnalyticOnNhd ℂ (resTermNegOdd K k j) {z : ℂ | 0 < z.im} :=
  (analyticOnNhd_residue_lambdaProd_mul_cpow K k (one_le_nrReal_add_nrComplex_of_nf K)
    (meromorphicOrderAt_lambdaProd_negOdd_ge K hj1 hjk)).congr
    (isOpen_lt continuous_const Complex.continuous_im) fun _ hz ↦
      (resTermNegOdd_eq_residue K hj1 hjk hz).symm

private lemma meromorphicOrderAt_lambdaProd_negEven_ge (K : Type*) [Field K] [NumberField K]
    {k : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1) :
    (-((nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (lambdaProd K k) (-2 * (j : ℂ)) := by
  set n : ℤ := -2 * (j : ℤ)
  have hcast : (-2 * (j : ℂ)) = (n : ℂ) := by simp [n]
  rw [hcast]
  have h := meromorphicOrderAt_lambdaProd_ge_neg K k n
  have hn0 : n ≠ 0 := by omega
  have hn2k : n ≠ -2 * k := by omega
  have hn1 : ¬ (n = 1 ∨ n = -2 * k - 1) := by omega
  have hrange : -2 * k < n ∧ n < 0 := by omega
  have hev : Even (-n).toNat := ⟨j, by omega⟩
  simp only [hn0, hn2k, hn1, hrange, and_self, hev, ↓reduceIte] at h
  exact h

/-- For `1 ≤ j`, `(j : ℤ) ≤ k - 1`, and `0 < z.im`, `resTermNegEven K k j z` equals the contour
residue of `s ↦ lambdaProd K k s * (-I * z) ^ (-s)` at `s = -2j` across all number fields `K`
(including totally real fields where both sides vanish). -/
theorem resTermNegEven_eq_residue (K : Type*) [Field K] [NumberField K] {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1) {z : ℂ} (hz : 0 < z.im) :
    resTermNegEven K k j z =
      TauCeti.Contour.residue
        (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) (-2 * (j : ℂ)) := by
  set s₀ : ℂ := -2 * (j : ℂ)
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hord : (-((nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ := by
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hu s₀]
    exact meromorphicOrderAt_lambdaProd_negEven_ge K hj1 hjk
  rcases Nat.eq_zero_or_pos (nrComplexPlaces K) with hr₂ | hr₂
  · rw [resTermNegEven_of_nrComplexPlaces_eq_zero K hr₂]
    have hnonneg : (0 : WithTop ℤ) ≤
        meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ := by
      simpa [hr₂] using hord
    exact (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hnonneg).symm
  · rw [resTermNegEven_of_pos K hr₂]
    have hmero : MeromorphicAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ :=
      (meromorphicNFOn_lambdaProd K k (Set.mem_univ s₀)).meromorphicAt.mul
        (analyticAt_cpow_neg hu s₀).meromorphicAt
    have hres := residue_eq_limUnder_iteratedDeriv_pow_mul hr₂ hmero hord
    have hsub : ∀ w : ℂ, w - s₀ = w + 2 * (j : ℂ) := fun w ↦ by dsimp [s₀]; ring
    simpa only [hsub] using hres.symm

/-- When `1 ≤ nrComplexPlaces K`, `1 ≤ j`, `(j : ℤ) ≤ k - 1`, and `0 < z.im`, the punctured
iterated-derivative quotient at `s = -2j` converges to `resTermNegEven K k j z`. -/
theorem tendsto_resTermNegEven (K : Type*) [Field K] [NumberField K]
    (hr₂ : 1 ≤ nrComplexPlaces K) {k : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun s ↦ ((nrComplexPlaces K - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (nrComplexPlaces K - 1)
          (fun w ↦ (w + 2 * (j : ℂ)) ^ nrComplexPlaces K *
            (lambdaProd K k w * (-Complex.I * z) ^ (-w))) s)
      (𝓝[≠] (-2 * (j : ℂ))) (𝓝 (resTermNegEven K k j z)) := by
  set s₀ : ℂ := -2 * (j : ℂ)
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hmero : MeromorphicAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ :=
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ s₀)).meromorphicAt.mul
      (analyticAt_cpow_neg hu s₀).meromorphicAt
  have hord : (-((nrComplexPlaces K : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) s₀ := by
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hu s₀]
    exact meromorphicOrderAt_lambdaProd_negEven_ge K hj1 hjk
  have hsub : ∀ w : ℂ, w - s₀ = w + 2 * (j : ℂ) := fun w ↦ by dsimp [s₀]; ring
  rw [resTermNegEven_eq_residue K hj1 hjk hz]
  simpa only [hsub] using tendsto_iteratedDeriv_pow_mul_residue_of_meromorphicAt hr₂ hmero hord

/-- For `1 ≤ j` and `(j : ℤ) ≤ k - 1`, `resTermNegEven K k j` is holomorphic on
`{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_resTermNegEven (K : Type*) [Field K] [NumberField K] {k : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : (j : ℤ) ≤ k - 1) :
    AnalyticOnNhd ℂ (resTermNegEven K k j) {z : ℂ | 0 < z.im} := by
  rcases Nat.eq_zero_or_pos (nrComplexPlaces K) with hr₂ | hr₂
  · have hzero : resTermNegEven K k j = fun _ ↦ 0 := by ext z; simp [hr₂]
    rw [hzero]
    exact analyticOnNhd_const
  · exact (analyticOnNhd_residue_lambdaProd_mul_cpow K k hr₂
      (meromorphicOrderAt_lambdaProd_negEven_ge K hj1 hjk)).congr
      (isOpen_lt continuous_const Complex.continuous_im) fun _ hz ↦
        (resTermNegEven_eq_residue K hj1 hjk hz).symm

private lemma not_int_of_mem_punctured_ball (m : ℤ) {s : ℂ}
    (hball : s ∈ Metric.ball (m : ℂ) (1 / 2)) (hne : s ≠ (m : ℂ)) (n : ℤ) : s ≠ (n : ℂ) := by
  rintro rfl
  have hmn : n ≠ m := fun h ↦ hne (by simp [h])
  rw [Metric.mem_ball, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hball
  push_cast at hball
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  linarith

/-- For every integer `k` and `0 < z.im`, `resTermOne K k z` equals the simple-pole contour residue
of `s ↦ lambdaProd K k s * (-I * z) ^ (-s)` at `s = 1`. -/
theorem resTermOne_eq_residue (K : Type*) [Field K] [NumberField K] (k : ℤ) {z : ℂ}
    (hz : 0 < z.im) :
    resTermOne K k z =
      TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 1 := by
  set d := Module.finrank ℚ K
  set B : ℝ := (2 * Real.pi) ^ d / ((NumberField.discr K).natAbs : ℝ)
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hu : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hAn : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      AnalyticAt ℂ (fun w ↦ lambdaProd K k w * (-Complex.I * z) ^ (-w)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    exact (analyticAt_lambdaProd_of_not_int K k
      (not_int_of_mem_punctured_ball 1 (by simpa using hball) (by simpa using hne))).mul
      (analyticAt_cpow_neg hu s)
  have h2k2_ne : (2 * (k : ℂ) + 2) ≠ 1 := by
    intro h
    have hre : (2 * (k : ℝ) + 2) = 1 := by simpa using congrArg Complex.re h
    have : 2 * k = -1 := by exact_mod_cast (show (2 * (k : ℝ)) = -1 by linarith)
    omega
  have hlim_G : Tendsto (fun s : ℂ ↦ Complex.Gamma s ^ d) (𝓝[≠] 1) (𝓝 1) := by
    have hG1 : AnalyticAt ℂ Complex.Gamma 1 := Complex.analyticAt_Gamma fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc : ContinuousAt (fun s : ℂ ↦ Complex.Gamma s ^ d) 1 := hG1.continuousAt.pow d
    simpa [Complex.Gamma_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ζ2 : Tendsto (fun s : ℂ ↦ dedekindZetaC K (s + 2 * (k : ℂ) + 1)) (𝓝[≠] 1)
      (𝓝 (dedekindZetaC K (2 * (k : ℂ) + 2))) := by
    have hc : ContinuousAt (fun s : ℂ ↦ dedekindZetaC K (s + 2 * (k : ℂ) + 1)) 1 := by
      refine ContinuousAt.comp (g := dedekindZetaC K)
        (f := fun s : ℂ ↦ s + 2 * (k : ℂ) + 1) ?_
        ((continuousAt_id.add continuousAt_const).add continuousAt_const)
      rw [show (1 : ℂ) + 2 * (k : ℂ) + 1 = 2 * (k : ℂ) + 2 by ring]
      exact (analyticOnNhd_dedekindZetaC_compl_one _ h2k2_ne).continuousAt
    simpa [show (1 : ℂ) + 2 * (k : ℂ) + 1 = 2 * (k : ℂ) + 2 by ring] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_B : Tendsto (fun s : ℂ ↦ (B : ℂ) ^ (-s)) (𝓝[≠] 1) (𝓝 ((B : ℂ)⁻¹)) := by
    have hc := (analyticAt_cpow_neg (Complex.ofReal_ne_zero.mpr hB_pos.ne') 1).continuousAt
    simpa [cpow_neg_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_u : Tendsto (fun s : ℂ ↦ (-Complex.I * z) ^ (-s)) (𝓝[≠] 1)
      (𝓝 ((-Complex.I * z)⁻¹)) := by
    have hc := (analyticAt_cpow_neg hu 1).continuousAt
    simpa [cpow_neg_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := ((((tendsto_sub_one_mul_dedekindZetaC K).mul hlim_G).mul hlim_ζ2).mul hlim_B).mul
    hlim_u
  have hlim : Tendsto
      (fun s : ℂ ↦ (s - 1) * (lambdaProd K k s * (-Complex.I * z) ^ (-s)))
      (𝓝[≠] 1) (𝓝 (resTermOne K k z)) := by
    have hval : (NumberField.dedekindZeta_residue K : ℂ) * 1 *
        dedekindZetaC K (2 * (k : ℂ) + 2) * (B : ℂ)⁻¹ * (-Complex.I * z)⁻¹ =
        resTermOne K k z := by
      rw [resTermOne_def]
      have h2pi_ne : (2 * (Real.pi : ℂ)) ^ d ≠ 0 :=
        pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hD_ne : ((NumberField.discr K).natAbs : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hD_pos.ne'
      have hB_cast : (B : ℂ) = (2 * (Real.pi : ℂ)) ^ d / ((NumberField.discr K).natAbs : ℂ) := by
        dsimp [B]; push_cast; rfl
      rw [hB_cast, inv_div]
      field_simp [h2pi_ne, hD_ne, hz_ne, hu, Complex.I_ne_zero]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← hval]
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    have hnotint := not_int_of_mem_punctured_ball 1 (by simpa using hball) (by simpa using hne)
    rw [lambdaProd_eq_of_ne_poles K k hne
      (fun h ↦ hnotint (-2 * k) (by push_cast; linear_combination h))
      (fun m ↦ by simpa using hnotint (-m))]
    dsimp [B, d]
    ring
  exact (residue_eq_of_tendsto_mul_sub hAn hlim).symm

/-- For every integer `k`, `resTermOne K k` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_resTermOne (K : Type*) [Field K] [NumberField K] (k : ℤ) :
    AnalyticOnNhd ℂ (resTermOne K k) {z : ℂ | 0 < z.im} := fun z hz ↦ by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  change AnalyticAt ℂ (fun w ↦
    (NumberField.dedekindZeta_residue K : ℂ) * dedekindZetaC K (2 * (k : ℂ) + 2) *
      (Complex.I * ((NumberField.discr K).natAbs : ℂ) /
        ((2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * w))) z
  exact analyticAt_const.mul
    (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero h2pi_ne hz_ne))

private lemma finrank_one_invariants (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) :
    (NumberField.discr K).natAbs = 1 ∧
      NumberField.dedekindZeta_residue K = 1 ∧
      dedekindZetaC K 0 = (-1 / 2 : ℂ) := by
  let f : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
  have hsurj : Function.Surjective f := by
    change Function.Surjective f.toLinearMap
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj f.injective, Module.finrank_self, hd]
  let e : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  have hdiscr : NumberField.discr K = 1 := by
    rw [NumberField.discr_eq_discr_of_algEquiv K e.symm, Rat.numberField_discr]
  have hζ_eq : dedekindZetaC K = dedekindZetaC ℚ :=
    TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane
      (meromorphicNFOn_dedekindZetaC (K := K)) (meromorphicNFOn_dedekindZetaC (K := ℚ))
      (σ := 1) fun s hs ↦ by
        rw [dedekindZetaC_eq_dedekindZeta hs, dedekindZetaC_eq_dedekindZeta hs,
          TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
          TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
        congr 1; funext n
        simpa [TauCeti.IdealArithmeticFunction.map_one] using
          @TauCeti.normCoeff_map ℚ _ _ K _ _ e.toRingEquiv 1 n
  have hres : NumberField.dedekindZeta_residue K = 1 := by
    have h1 := tendsto_sub_one_mul_dedekindZetaC K
    rw [hζ_eq] at h1
    have h2 := tendsto_nhds_unique h1 (tendsto_sub_one_mul_dedekindZetaC ℚ)
    rw [dedekindZeta_residue_rat] at h2
    exact_mod_cast h2
  have hζ0 : dedekindZetaC K 0 = (-1 / 2 : ℂ) := by
    rw [hζ_eq, dedekindZetaC_rat_eq_riemannZeta zero_ne_one, riemannZeta_zero]
  exact ⟨by simp [hdiscr], hres, hζ0⟩

/-- For `k < 0`, the explicit case-split expression `resTermNegCase K k z` coincides identically
with `resTermOne K k z`. -/
theorem resTermNegCase_eq_resTermOne (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : k < 0)
    (z : ℂ) :
    resTermNegCase K k z = resTermOne K k z := by
  rw [resTermNegCase_def, resTermOne_def]
  have hd_eq := nrReal_add_two_nrComplex_eq K
  have h1_le := one_le_nrReal_add_nrComplex_of_nf K
  by_cases hk1 : k = -1
  · subst hk1
    have harg : (2 * ((-1 : ℤ) : ℂ) + 2) = 0 := by norm_num
    rw [harg]
    by_cases hc1 : nrRealPlaces K = 1 ∧ nrComplexPlaces K = 0
    · rw [ite_eq_left ⟨rfl, hc1⟩]
      have hd1 : Module.finrank ℚ K = 1 := by omega
      obtain ⟨hD, hH, hζ0⟩ := finrank_one_invariants K hd1
      rw [hd1, hD, hH, hζ0]
      push_cast
      ring
    · rw [ite_eq_right fun h ↦ hc1 h.2]
      by_cases hc2 : nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1
      · rw [ite_eq_left ⟨rfl, hc2⟩]
        have hd2 : Module.finrank ℚ K = 2 := by omega
        rw [hd2]
        ring
      · rw [ite_eq_right fun h ↦ hc2 h.2]
        have hr_pos : 0 < nrRealPlaces K + nrComplexPlaces K - 1 := by omega
        have hζ0 : dedekindZetaC K 0 = 0 := by
          simpa using iteratedDeriv_dedekindZetaC_zero_eq_zero K hr_pos
        rw [hζ0]; simp
  · rw [ite_eq_right fun h ↦ hk1 h.1, ite_eq_right fun h ↦ hk1 h.1]
    set j : ℕ := (-k - 1).toNat
    have hj1 : 1 ≤ j := by omega
    have harg : (2 * (k : ℂ) + 2) = -2 * (j : ℂ) := by
      have : 2 * k + 2 = -2 * (j : ℤ) := by omega
      exact_mod_cast this
    have hζ0 : dedekindZetaC K (-2 * (j : ℂ)) = 0 := by
      simpa using iteratedDeriv_dedekindZetaC_neg_even_eq_zero K hj1
        (m := 0) (by omega : 0 < nrRealPlaces K + nrComplexPlaces K)
    rw [harg, hζ0]; simp

/-- For `k < 0` and `0 < z.im`, `resTermNegCase K k z` equals the simple-pole contour residue of
`s ↦ lambdaProd K k s * (-I * z) ^ (-s)` at `s = 1`. -/
theorem resTermNegCase_eq_residue (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : k < 0)
    {z : ℂ} (hz : 0 < z.im) :
    resTermNegCase K k z =
      TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (-Complex.I * z) ^ (-s)) 1 := by
  rw [resTermNegCase_eq_resTermOne K hk z, resTermOne_eq_residue K k hz]

/-- For every integer `k`, `resTermNegCase K k` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_resTermNegCase (K : Type*) [Field K] [NumberField K] (k : ℤ) :
    AnalyticOnNhd ℂ (resTermNegCase K k) {z : ℂ | 0 < z.im} := fun z hz ↦ by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [funext (resTermNegCase_def K k)]
  by_cases hc1 : k = -1 ∧ nrRealPlaces K = 1 ∧ nrComplexPlaces K = 0
  · simp only [ite_eq_left hc1]
    exact analyticAt_const.div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hz_ne)
  · simp only [ite_eq_right hc1]
    by_cases hc2 : k = -1 ∧ nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1
    · simp only [ite_eq_left hc2]
      exact analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero hpi_ne)) hz_ne)
    · simp only [ite_eq_right hc2]
      exact analyticAt_const

/-- For `0 < k`, `transformedSeriesPos K k` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_transformedSeriesPos (K : Type*) [Field K] [NumberField K] {k : ℤ}
    (hk : 0 < k) :
    AnalyticOnNhd ℂ (transformedSeriesPos K k) {z : ℂ | 0 < z.im} :=
  ((analyticOnNhd_dedekindSteenSeries K (2 * (k : ℂ) + 1)).sub
    (analyticOnNhd_resTermZero K hk)).sub (analyticOnNhd_resTermOne K k)

/-- For every integer `k`, `transformedSeriesNeg K k` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_transformedSeriesNeg (K : Type*) [Field K] [NumberField K] (k : ℤ) :
    AnalyticOnNhd ℂ (transformedSeriesNeg K k) {z : ℂ | 0 < z.im} :=
  (analyticOnNhd_dedekindSteenSeries K (2 * (k : ℂ) + 1)).sub analyticOnNhd_const

/-- For `k < 0` and any nonzero `w : ℂ`, `s ↦ lambdaProd K k s * w ^ (-s)` has at most a simple
pole at `s = 0` with residue `C_K * ζ_K^{(r₂)}(2k + 1) / r₂!`, independent of `w`. -/
theorem residue_lambdaProd_mul_cpow_zero_of_neg (K : Type*) [Field K] [NumberField K]
    {k : ℤ} (hk : k < 0) {w : ℂ} (hw : w ≠ 0) :
    TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * w ^ (-s)) 0 =
      (zetaZeroLeadCoeff K : ℂ) *
        iteratedDeriv (nrComplexPlaces K) (dedekindZetaC K) (2 * (k : ℂ) + 1) /
        ((nrComplexPlaces K).factorial : ℂ) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  set r := r₁ + r₂ - 1
  set d := Module.finrank ℚ K
  set B : ℝ := (2 * Real.pi) ^ d / ((NumberField.discr K).natAbs : ℝ)
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hd_sum : r + r₂ + 1 = d := by
    have := nrReal_add_two_nrComplex_eq K
    have := one_le_nrReal_add_nrComplex_of_nf K
    omega
  have hAn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (fun z ↦ lambdaProd K k z * w ^ (-z)) s := by
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hne
    exact (analyticAt_lambdaProd_of_not_int K k
      (not_int_of_mem_punctured_ball 0 (by simpa using hball) (by simpa using hne))).mul
      (analyticAt_cpow_neg hw s)
  set s₁ : ℂ := 2 * (k : ℂ) + 1
  have hs₁_ne : s₁ ≠ 1 := by
    intro h
    have hre : 2 * (k : ℝ) + 1 = 1 := by simpa [s₁] using congrArg Complex.re h
    have : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
    omega
  let f : ℂ → ℂ := fun s ↦ dedekindZetaC K (s + s₁)
  have hf_an : AnalyticAt ℂ f 0 := by
    refine AnalyticAt.comp (g := dedekindZetaC K) (f := fun s : ℂ ↦ s + s₁) ?_
      (analyticAt_id.add analyticAt_const)
    simpa using analyticOnNhd_dedekindZetaC_compl_one s₁ hs₁_ne
  have hf_ord : (r₂ : ℕ∞) ≤ analyticOrderAt f 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_an]
    intro m hm
    set j : ℕ := (-k).toNat
    have hj1 : 1 ≤ j := by omega
    have hs₁_eq : s₁ = -(2 * (j : ℂ) - 1) := by
      have : 2 * k + 1 = -(2 * (j : ℤ) - 1) := by omega
      dsimp [s₁]; exact_mod_cast this
    have hcomp := congrFun (iteratedDeriv_comp_add_const (n := m) (f := dedekindZetaC K)
      (s := s₁)) 0
    dsimp [f]
    rw [hcomp, zero_add, hs₁_eq]
    exact iteratedDeriv_dedekindZetaC_neg_odd_eq_zero K hj1 hm
  obtain ⟨g, hg_an, hfg⟩ := (natCast_le_analyticOrderAt hf_an).mp hf_ord
  have hg0 : g 0 = iteratedDeriv r₂ (dedekindZetaC K) s₁ / (r₂.factorial : ℂ) := by
    have hit := Filter.EventuallyEq.iteratedDeriv_eq r₂ hfg
    rw [TauCeti.iteratedDeriv_pow_sub_smul_self hg_an.contDiffAt, nsmul_eq_mul] at hit
    have hcomp := congrFun (iteratedDeriv_comp_add_const (n := r₂) (f := dedekindZetaC K)
      (s := s₁)) 0
    dsimp [f] at hit
    rw [hcomp, zero_add] at hit
    rw [hit, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr r₂.factorial_ne_zero)]
  have hlim_f : Tendsto (fun s : ℂ ↦ f s / s ^ r₂) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv r₂ (dedekindZetaC K) s₁ / (r₂.factorial : ℂ))) := by
    rw [← hg0]
    refine (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with s hs hs0
    simp only [sub_zero, smul_eq_mul] at hs
    rw [hs, mul_div_cancel_left₀ _ (pow_ne_zero r₂ hs0)]
  have hlim_G : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1) ^ d) (𝓝[≠] 0) (𝓝 1) := by
    have hG1 : AnalyticAt ℂ Complex.Gamma ((0 : ℂ) + 1) := Complex.analyticAt_Gamma fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hGs : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1)) 0 :=
      AnalyticAt.comp (g := Complex.Gamma) (f := fun s : ℂ ↦ s + 1) hG1
        (analyticAt_id.add analyticAt_const)
    have hc : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 1) ^ d) 0 := hGs.continuousAt.pow d
    simpa [Complex.Gamma_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_B : Tendsto (fun s : ℂ ↦ (B : ℂ) ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_cpow_neg (Complex.ofReal_ne_zero.mpr hB_pos.ne') 0
      ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_w : Tendsto (fun s : ℂ ↦ w ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_cpow_neg hw 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := ((((hlim_G.mul (tendsto_dedekindZetaC_div_pow_zero K)).mul hlim_f).mul hlim_B).mul
    hlim_w)
  have hlim : Tendsto (fun s : ℂ ↦ (s - 0) * (lambdaProd K k s * w ^ (-s))) (𝓝[≠] 0)
      (𝓝 ((zetaZeroLeadCoeff K : ℂ) * iteratedDeriv r₂ (dedekindZetaC K) s₁ /
        (r₂.factorial : ℂ))) := by
    rw [show (zetaZeroLeadCoeff K : ℂ) * iteratedDeriv r₂ (dedekindZetaC K) s₁ /
        (r₂.factorial : ℂ) =
      1 * (zetaZeroLeadCoeff K : ℂ) *
        (iteratedDeriv r₂ (dedekindZetaC K) s₁ / (r₂.factorial : ℂ)) * 1 * 1 by ring]
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hball hs0
    have hnotint := not_int_of_mem_punctured_ball 0 (by simpa using hball) (by simpa using hs0)
    rw [sub_zero, lambdaProd_eq_of_ne_poles K k (by simpa using hnotint 1)
      (fun h ↦ hnotint (-2 * k) (by push_cast; linear_combination h))
      (fun m ↦ by simpa using hnotint (-m)),
      Complex.Gamma_add_one s hs0, mul_pow, ← hd_sum, pow_add, pow_add, pow_one, hd_sum]
    dsimp [f, s₁, B, d, r, r₁, r₂]
    have hsr : s ^ (nrRealPlaces K + nrComplexPlaces K - 1) ≠ 0 := pow_ne_zero _ hs0
    have hsr2 : s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ hs0
    rw [← add_assoc s (2 * (k : ℂ)) 1]
    field_simp [hsr, hsr2]
  exact residue_eq_of_tendsto_mul_sub hAn hlim

/-! ### Mellin–Barnes contour shift, functional-equation reflection, and main theorem -/

private lemma ofReal_mul_cpow_all {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.ofReal_log (mul_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' hb.ne', Complex.ofReal_add, add_mul,
    Complex.exp_add]

private lemma ofReal_one_div_cpow_neg {y : ℝ} (hy : 0 < y) (w : ℂ) :
    ((1 / y : ℝ) : ℂ) ^ (-w) = (y : ℂ) ^ w := by
  rw [one_div, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hy).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log (inv_pos.mpr hy).le, ← Complex.ofReal_log hy.le, Real.log_inv,
    Complex.ofReal_neg, neg_mul_neg]

private lemma lambdaProd_mul_ofReal_cpow_functional_eq (K : Type*) [Field K] [NumberField K]
    (k : ℤ) {y : ℝ} (hy : 0 < y) (s : ℂ) :
    lambdaProd K k s * (y : ℂ) ^ (-s) =
      ((-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k)) *
        (lambdaProd K k (-s - 2 * (k : ℂ)) * ((1 / y : ℝ) : ℂ) ^ (-(-s - 2 * (k : ℂ)))) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hyp : (y : ℂ) ^ (-s) =
      (y : ℂ) ^ (2 * k) * ((1 / y : ℝ) : ℂ) ^ (-(-s - 2 * (k : ℂ))) := by
    rw [ofReal_one_div_cpow_neg hy (-s - 2 * (k : ℂ)), ← Complex.cpow_intCast,
      ← Complex.cpow_add _ _ hy_ne]
    congr 1; push_cast; ring
  rw [lambdaProd_functional_equation K k s, hyp]
  ring

private lemma vertical_integral_lambdaProd_eq_dedekindSteenSeries (K : Type*) [Field K]
    [NumberField K] (k : ℤ) {σ y : ℝ} (hσ : max 1 (-2 * (k : ℝ)) < σ) (hy : 0 < y) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ t : ℝ, lambdaProd K k ((σ : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
      dedekindSteenSeries K (2 * (k : ℂ) + 1) (Complex.I * (y : ℂ)) := by
  have hc : max 1 (1 - (2 * (k : ℂ) + 1).re) < σ := by
    simpa [show 1 - (2 * (k : ℝ) + 1) = -2 * (k : ℝ) by ring] using hσ
  rw [dedekindSteenSeries_mul_I_eq_vertical_integral K (2 * (k : ℂ) + 1) hc hy]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  obtain ⟨hσ1, hσ2⟩ := max_lt_iff.mp hσ
  have hs_re : 1 < s.re := by simpa [s] using hσ1
  have hs2_re : 1 < (s + 2 * (k : ℂ) + 1).re := by simp [s]; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re
  have hs2 : s + 2 * (k : ℂ) + 1 ≠ 1 := fun h ↦ by simp [h] at hs2_re
  have hΓ : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hB_pos : 0 < (2 * Real.pi) ^ Module.finrank ℚ K / ((NumberField.discr K).natAbs : ℝ) := by
    positivity
  change lambdaProd K k s * (y : ℂ) ^ (-s) =
    Complex.Gamma s ^ Module.finrank ℚ K * NumberField.dedekindZeta K s *
      NumberField.dedekindZeta K (s + (2 * (k : ℂ) + 1)) *
      (((2 * Real.pi) ^ Module.finrank ℚ K * y /
        ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) ^ (-s)
  rw [lambdaProd_eq_of_ne_poles K k hs1 hs2 hΓ, dedekindZetaC_eq_dedekindZeta hs_re,
    dedekindZetaC_eq_dedekindZeta hs2_re, mul_assoc _ _ ((y : ℂ) ^ (-s)),
    ← ofReal_mul_cpow_all hB_pos hy (-s), div_mul_eq_mul_div, add_assoc]

/-- Rectangular contour-shift and functional-equation reflection identity on the positive
imaginary axis: for every number field `K`, integer `k`, and `y > 0`, `dedekindSteenSeries` at
`I * y` equals its reflected value at `I / y` plus the sum of residues of
`s ↦ lambdaProd K k s * y ^ (-s)` across the integer strip `Icc (min 0 (-2k - 1)) (max 1 (-2k))`. -/
theorem dedekindSteenSeries_mul_I_eq_reflect_add_sum_residue (K : Type*) [Field K] [NumberField K]
    (k : ℤ) {y : ℝ} (hy : 0 < y) :
    dedekindSteenSeries K (2 * (k : ℂ) + 1) (Complex.I * (y : ℂ)) =
      (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k) *
        dedekindSteenSeries K (2 * (k : ℂ) + 1) (Complex.I * ((1 / y : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Icc (min 0 (-2 * k - 1)) (max 1 (-2 * k)),
        TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) (n : ℂ) := by
  set N : ℤ := min 0 (-2 * k - 1)
  set M : ℤ := max 1 (-2 * k)
  set α : ℝ := (N : ℝ) - 1 / 2
  set α₁ : ℝ := (N : ℝ) - 3 / 4
  set c : ℝ := (M : ℝ) + 1 / 2
  set c₁ : ℝ := (M : ℝ) + 3 / 4
  have hNM : N < M :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hNM_real : (N : ℝ) < (M : ℝ) := by exact_mod_cast hNM
  have hα₁ : α₁ < α := by dsimp [α₁, α]; linarith
  have hαc : α < c := by dsimp [α, c]; linarith
  have hc₁ : c < c₁ := by dsimp [c, c₁]; linarith
  let g : ℂ → ℂ := fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)
  let S : Finset ℂ := (Finset.Icc N M).image (fun n : ℤ ↦ (n : ℂ))
  have hS : ∀ p ∈ S, α < p.re ∧ p.re < c := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hn1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn.2
    simp only [intCast_re, α, c]
    exact ⟨by linarith, by linarith⟩
  have hDiff : DifferentiableOn ℂ g ({s : ℂ | α₁ < s.re ∧ s.re < c₁} \ (S : Set ℂ)) := by
    intro s ⟨⟨hlo, hhi⟩, hsS⟩
    have hnotint : ∀ n : ℤ, s ≠ (n : ℂ) := by
      intro n hsn
      apply hsS
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨n, Finset.mem_Icc.mpr ?_, hsn.symm⟩
      rw [hsn, intCast_re] at hlo hhi
      have h1 : (N : ℝ) - 1 < (n : ℝ) := by dsimp [α₁] at hlo; linarith
      have h2 : (n : ℝ) < (M : ℝ) + 1 := by dsimp [c₁] at hhi; linarith
      have h1z : N - 1 < n := by exact_mod_cast h1
      have h2z : n < M + 1 := by exact_mod_cast h2
      omega
    exact ((analyticAt_lambdaProd_of_not_int K k hnotint).mul
      (analyticAt_cpow_neg (Complex.ofReal_ne_zero.mpr hy.ne') s)
      ).differentiableAt.differentiableWithinAt
  have hMero : ∀ p ∈ S, MeromorphicAt g p := fun p _ ↦
    (meromorphicNFOn_lambdaProd K k (Set.mem_univ p)).meromorphicAt.mul
      (analyticAt_cpow_neg (Complex.ofReal_ne_zero.mpr hy.ne') p).meromorphicAt
  have hDecay : ∃ M₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ),
      ∀ σ ∈ Set.Icc α c, ∀ t : ℝ, T₀ ≤ |t| →
        ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₀ * Real.exp (-η * |t|) := by
    set θ₀ : ℝ := (Module.finrank ℚ K : ℝ) * Real.pi / 4
    have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hθ_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
    have hθ_lt : θ₀ < (Module.finrank ℚ K : ℝ) * Real.pi / 2 := by
      dsimp [θ₀]; nlinarith [Real.pi_pos]
    obtain ⟨M₁, hM₁, hbd⟩ := exists_norm_lambdaProd_le_exp_strip K k hαc.le hθ_lt
    set My : ℝ := max (y ^ (-c)) (y ^ (-α))
    have hMy_pos : 0 < My := lt_max_of_lt_left (Real.rpow_pos_of_pos hy _)
    refine ⟨M₁ * My, mul_pos hM₁ hMy_pos, θ₀, hθ_pos, 1, le_rfl, fun σ hσ t ht ↦ ?_⟩
    have hy_bd : ‖(y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ My := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy,
        show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp]
      rcases le_or_gt 1 y with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 (neg_le_neg hσ.1)).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le (neg_le_neg hσ.2)).trans
          (le_max_left _ _)
    dsimp [g]
    rw [norm_mul, show M₁ * My * Real.exp (-θ₀ * |t|) = (M₁ * Real.exp (-θ₀ * |t|)) * My by ring]
    exact mul_le_mul (hbd σ hσ t ht) hy_bd (norm_nonneg _) (by positivity)
  have hshift := (vertical_contour_shift_open_strip hα₁ hαc hc₁ hS hDiff hMero hDecay).2.2
  have hc_gt : max 1 (-2 * (k : ℝ)) < c := by
    have hM_eq : (M : ℝ) = max 1 (-2 * (k : ℝ)) := by
      dsimp [M]; push_cast; rfl
    dsimp [c]; linarith
  have hβ_gt : max 1 (-2 * (k : ℝ)) < -α - 2 * (k : ℝ) := by
    have hN1 : (N : ℝ) ≤ 0 := by exact_mod_cast min_le_left 0 (-2 * k - 1)
    have hN2 : (N : ℝ) ≤ -2 * (k : ℝ) - 1 := by
      exact_mod_cast min_le_right 0 (-2 * k - 1)
    dsimp [α]
    exact max_lt (by linarith) (by linarith)
  have hrefl := integral_vertical_of_eq_on_re (α := α) (b := 2 * (k : ℝ))
    (a := (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k))
    (f := g) (h := fun w ↦ lambdaProd K k w * ((1 / y : ℝ) : ℂ) ^ (-w))
    fun s _ ↦ by
      simpa [g] using lambdaProd_mul_ofReal_cpow_functional_eq K k hy s
  rw [← vertical_integral_lambdaProd_eq_dedekindSteenSeries K k hc_gt hy, hshift, hrefl,
    ← mul_assoc, mul_comm ((2 * Real.pi : ℂ)⁻¹), mul_assoc,
    vertical_integral_lambdaProd_eq_dedekindSteenSeries K k hβ_gt (one_div_pos.mpr hy)]
  congr 1
  exact Finset.sum_image fun _ _ _ _ h ↦ Int.cast_injective h

private lemma sum_Icc_pos_partition (R : ℤ → ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.Icc (-2 * (k : ℤ) - 1) 1, R n =
        R 0 + R 1 + R (-2 * (k : ℤ)) + R (-2 * (k : ℤ) - 1) +
          (∑ j ∈ Finset.Icc 1 k, R (-(2 * (j : ℤ) - 1))) +
          (∑ j ∈ Finset.Icc 1 (k - 1), R (-2 * (j : ℤ)))
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    have h1 : Finset.Icc (-3 : ℤ) 1 = {-3, -2, -1, 0, 1} := by decide
    have h2 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
    have h3 : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    norm_num [h1, h2, h3]
    ring
  | k + 2, _ => by
    have ih := sum_Icc_pos_partition R (k + 1) (by omega)
    set m : ℤ := ((k + 1 : ℕ) : ℤ)
    have hcast : ((k + 2 : ℕ) : ℤ) = m + 1 := by dsimp [m]; omega
    have hIcc : Finset.Icc (-2 * (m + 1) - 1) 1 =
        insert (-2 * m - 3) (insert (-2 * m - 2) (Finset.Icc (-2 * m - 1) 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : (-2 * m - 3) ∉ insert (-2 * m - 2) (Finset.Icc (-2 * m - 1) 1) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : (-2 * m - 2) ∉ Finset.Icc (-2 * m - 1) 1 := by
      simp only [Finset.mem_Icc]; omega
    rw [hcast, hIcc, Finset.sum_insert hm1, Finset.sum_insert hm2, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2),
      show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      hcast, show ((k + 1 : ℕ) : ℤ) = m from rfl,
      show -2 * (m + 1) - 1 = -2 * m - 3 by ring,
      show -2 * (m + 1) = -2 * m - 2 by ring,
      show -(2 * (m + 1) - 1) = -2 * m - 1 by ring]
    ring

private lemma sum_Icc_neg_residues (K : Type*) [Field K] [NumberField K] {k : ℤ} (hk : k < 0)
    {y : ℝ} (hy : 0 < y) :
    (∑ n ∈ Finset.Icc (0 : ℤ) (-2 * k),
      TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) (n : ℂ)) =
      TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) 0 +
        TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) 1 +
        TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) (-2 * (k : ℂ)) := by
  let R : ℤ → ℂ := fun n ↦
    TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) (n : ℂ)
  let T : Finset ℤ := {0, 1, -2 * k}
  have hsub : T ⊆ Finset.Icc 0 (-2 * k) := fun n hn ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_Icc]; omega
  have hzero : ∀ n ∈ Finset.Icc 0 (-2 * k), n ∉ T → R n = 0 := fun n hn hnT ↦ by
    rw [Finset.mem_Icc] at hn
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnT
    have hn_ge2 : 2 ≤ n := by omega
    have hn_lt : n < -2 * k := by omega
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    dsimp [R]
    apply TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_lambdaProd_mul_cpow K k hy_ne (n : ℂ),
      meromorphicOrderAt_lambdaProd_int K k n,
      show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
    have hle0 : ¬ (n ≤ 0) := by omega
    have hn1 : n ≠ 1 := by omega
    have hn0 : n ≠ 0 := by omega
    have hnlt0 : ¬ (n < 0) := by omega
    have h2k1 : n + 2 * k + 1 ≠ 1 := by omega
    simp only [hle0, hn1, hn0, hnlt0, h2k1, ↓reduceIte, neg_zero, zero_add]
    split_ifs <;> positivity
  rw [← Finset.sum_subset hsub hzero]
  have h0_not : (0 : ℤ) ∉ ({1, -2 * k} : Finset ℤ) := by simp; omega
  have h1_not : (1 : ℤ) ∉ ({-2 * k} : Finset ℤ) := by simp; omega
  dsimp [T, R]
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring

private lemma residue_pair_at_neg_two_mul_k (K : Type*) [Field K] [NumberField K] (k : ℤ)
    {y : ℝ} (hy : 0 < y) :
    TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) (-2 * (k : ℂ)) =
      -((-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k)) *
        TauCeti.Contour.residue
          (fun s ↦ lambdaProd K k s * ((1 / y : ℝ) : ℂ) ^ (-s)) 0 := by
  have h := residue_eq_of_eventuallyEq_const_mul_comp_neg_sub
    (f := fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s))
    (g := fun s ↦ lambdaProd K k s * ((1 / y : ℝ) : ℂ) ^ (-s))
    (a := (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k))
    (b := 2 * (k : ℂ)) (s₀ := -2 * (k : ℂ))
    (Filter.Eventually.of_forall fun s ↦ lambdaProd_mul_ofReal_cpow_functional_eq K k hy s)
  simpa [show -(-2 * (k : ℂ)) - 2 * (k : ℂ) = 0 by ring] using h

private lemma residue_pair_at_neg_two_mul_k_sub_one (K : Type*) [Field K] [NumberField K] (k : ℤ)
    {y : ℝ} (hy : 0 < y) :
    TauCeti.Contour.residue (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) (-2 * (k : ℂ) - 1) =
      -((-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k)) *
        TauCeti.Contour.residue
          (fun s ↦ lambdaProd K k s * ((1 / y : ℝ) : ℂ) ^ (-s)) 1 := by
  have h := residue_eq_of_eventuallyEq_const_mul_comp_neg_sub
    (f := fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s))
    (g := fun s ↦ lambdaProd K k s * ((1 / y : ℝ) : ℂ) ^ (-s))
    (a := (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k))
    (b := 2 * (k : ℂ)) (s₀ := -2 * (k : ℂ) - 1)
    (Filter.Eventually.of_forall fun s ↦ lambdaProd_mul_ofReal_cpow_functional_eq K k hy s)
  simpa [show -(-2 * (k : ℂ) - 1) - 2 * (k : ℂ) = 1 by ring] using h

private lemma sign_mul_I_zpow_two_mul (K : Type*) [Field K] [NumberField K] (k : ℤ) (y : ℝ) :
    (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * k) =
      (-1 : ℂ) ^ (k * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) *
        (Complex.I * (y : ℂ)) ^ (2 * k) := by
  have hIy : (Complex.I * (y : ℂ)) ^ (2 * k) = (-1 : ℂ) ^ k * (y : ℂ) ^ (2 * k) := by
    rw [mul_zpow, zpow_mul Complex.I 2 k, show Complex.I ^ (2 : ℤ) = -1 by norm_num]
  have hsign : (-1 : ℂ) ^ (k * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) *
      (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show k * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ) + k =
        (k * (nrRealPlaces K : ℤ) + nrComplexPlaces K) + 2 * k by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1 : ℂ) 2 k]
    norm_num
  rw [hIy, ← mul_assoc, hsign]

private lemma neg_one_div_mul_I {y : ℝ} (hy : 0 < y) :
    (-1 : ℂ) / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  push_cast
  field_simp [Complex.I_ne_zero, hy_ne]
  rw [Complex.I_sq]

private lemma im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im,
    show -(-z.im / Complex.normSq z) = z.im / Complex.normSq z by ring]
  exact div_pos hz (Complex.normSq_pos.mpr hz_ne)

private lemma analyticOnNhd_comp_neg_one_div {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H {z : ℂ | 0 < z.im}) :
    AnalyticOnNhd ℂ (fun z ↦ H (-1 / z)) {z : ℂ | 0 < z.im} := fun z hz ↦ by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  exact AnalyticAt.comp (hH (-1 / z) (im_neg_one_div_pos hz))
    (analyticAt_const.div analyticAt_id hz_ne)

private lemma analyticAt_zpow_of_ne_zero {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ m) z := by
  rcases m with n | n
  · have heq : (fun w : ℂ ↦ w ^ (Int.ofNat n)) = fun w : ℂ ↦ w ^ n := by ext w; simp
    rw [heq]
    exact analyticAt_id.fun_pow n
  · have heq : (fun w : ℂ ↦ w ^ (Int.negSucc n)) = fun w : ℂ ↦ (w ^ (n + 1))⁻¹ := by
      ext w; simp [zpow_negSucc]
    rw [heq]
    exact (analyticAt_id.fun_pow (n + 1)).inv (pow_ne_zero (n + 1) hz)

private lemma eqOn_upperHalfPlane_of_mul_I_pos {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im})
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.im})
    (hpos : ∀ y : ℝ, 0 < y → F (Complex.I * (y : ℂ)) = G (Complex.I * (y : ℂ)))
    {z : ℂ} (hz : 0 < z.im) : F z = G z := by
  have hf : AnalyticOnNhd ℂ (fun w : ℂ ↦ F (Complex.I * w)) {w : ℂ | 0 < w.re} := fun w hw ↦
    AnalyticAt.comp (hF (Complex.I * w) (by simpa using hw))
      (analyticAt_const.mul analyticAt_id)
  have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ G (Complex.I * w)) {w : ℂ | 0 < w.re} := fun w hw ↦
    AnalyticAt.comp (hG (Complex.I * w) (by simpa using hw))
      (analyticAt_const.mul analyticAt_id)
  have heq := eqOn_rightHalfPlane_of_eqOn_pos hf hg hpos (x := -Complex.I * z) (by simpa using hz)
  have hIz : Complex.I * (-Complex.I * z) = z := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  simpa only [hIz] using heq

/-- Modular-type transformation formula for the residue-corrected Dedekind–Steen series
`transformedSeriesPos K (k : ℤ)` for positive natural numbers `1 ≤ k` and `z` in the upper
half-plane `{z : ℂ | 0 < z.im}`. -/
theorem transformedSeriesPos_modular_relation_nat (K : Type*) [Field K] [NumberField K]
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    transformedSeriesPos K (k : ℤ) z =
      (-1 : ℂ) ^ (k * (nrRealPlaces K + 1) + nrComplexPlaces K) * z ^ (2 * k) *
        transformedSeriesPos K (k : ℤ) (-1 / z) +
      (∑ j ∈ Finset.Icc 1 k, resTermNegOdd K (k : ℤ) j z) +
      (∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven K (k : ℤ) j z) := by
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have hLHS : AnalyticOnNhd ℂ (transformedSeriesPos K (k : ℤ)) {w : ℂ | 0 < w.im} :=
    analyticOnNhd_transformedSeriesPos K hk_pos
  have hRHS : AnalyticOnNhd ℂ
      (fun w : ℂ ↦
        (-1 : ℂ) ^ (k * (nrRealPlaces K + 1) + nrComplexPlaces K) * w ^ (2 * k) *
          transformedSeriesPos K (k : ℤ) (-1 / w) +
        (∑ j ∈ Finset.Icc 1 k, resTermNegOdd K (k : ℤ) j w) +
        (∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven K (k : ℤ) j w))
      {w : ℂ | 0 < w.im} := fun w hw ↦ by
    have hmain : AnalyticAt ℂ
        (fun u : ℂ ↦ (-1 : ℂ) ^ (k * (nrRealPlaces K + 1) + nrComplexPlaces K) * u ^ (2 * k) *
          transformedSeriesPos K (k : ℤ) (-1 / u)) w :=
      (analyticAt_const.mul (analyticAt_id.fun_pow (2 * k))).mul
        (analyticOnNhd_comp_neg_one_div hLHS w hw)
    have hodd : AnalyticAt ℂ (fun u : ℂ ↦ ∑ j ∈ Finset.Icc 1 k, resTermNegOdd K (k : ℤ) j u) w :=
      Finset.analyticAt_fun_sum _ fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact analyticOnNhd_resTermNegOdd K hj.1 (by exact_mod_cast hj.2) w hw
    have heven : AnalyticAt ℂ
        (fun u : ℂ ↦ ∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven K (k : ℤ) j u) w :=
      Finset.analyticAt_fun_sum _ fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact analyticOnNhd_resTermNegEven K hj.1 (by omega) w hw
    exact (hmain.add hodd).add heven
  refine eqOn_upperHalfPlane_of_mul_I_pos hLHS hRHS (fun y hy ↦ ?_) hz
  have hIy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  have hIy_inv_im : 0 < (Complex.I * ((1 / y : ℝ) : ℂ)).im := by simpa using one_div_pos.mpr hy
  have hnegI_y : -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hnegI_inv : -Complex.I * (Complex.I * ((1 / y : ℝ) : ℂ)) = ((1 / y : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hshift := dedekindSteenSeries_mul_I_eq_reflect_add_sum_residue K (k : ℤ) hy
  have hmin : min (0 : ℤ) (-2 * (k : ℤ) - 1) = -2 * (k : ℤ) - 1 := min_eq_right (by omega)
  have hmax : max (1 : ℤ) (-2 * (k : ℤ)) = 1 := max_eq_left (by omega)
  rw [hmin, hmax, sum_Icc_pos_partition _ k hk] at hshift
  simp only [Int.cast_zero, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
    Int.cast_sub, Int.cast_natCast] at hshift
  have hp_even : TauCeti.Contour.residue
      (fun s ↦ lambdaProd K (k : ℤ) s * (y : ℂ) ^ (-s)) (-2 * (k : ℂ)) =
      -((-1 : ℂ) ^ ((k : ℤ) * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * (k : ℤ))) *
        resTermZero K (k : ℤ) (Complex.I * ((1 / y : ℝ) : ℂ)) := by
    have h := residue_pair_at_neg_two_mul_k K (k : ℤ) hy
    rw [Int.cast_natCast] at h
    rw [h, resTermZero_eq_residue K hk_pos hIy_inv_im, hnegI_inv]
  have hp_odd : TauCeti.Contour.residue
      (fun s ↦ lambdaProd K (k : ℤ) s * (y : ℂ) ^ (-s)) (-2 * (k : ℂ) - 1) =
      -((-1 : ℂ) ^ ((k : ℤ) * (nrRealPlaces K : ℤ) + nrComplexPlaces K) * (y : ℂ) ^ (2 * (k : ℤ))) *
        resTermOne K (k : ℤ) (Complex.I * ((1 / y : ℝ) : ℂ)) := by
    have h := residue_pair_at_neg_two_mul_k_sub_one K (k : ℤ) hy
    rw [Int.cast_natCast] at h
    rw [h, resTermOne_eq_residue K (k : ℤ) hIy_inv_im, hnegI_inv]
  have hr0 : TauCeti.Contour.residue
      (fun s ↦ lambdaProd K (k : ℤ) s * (y : ℂ) ^ (-s)) 0 =
      resTermZero K (k : ℤ) (Complex.I * (y : ℂ)) := by
    rw [resTermZero_eq_residue K hk_pos hIy_im, hnegI_y]
  have hr1 : TauCeti.Contour.residue
      (fun s ↦ lambdaProd K (k : ℤ) s * (y : ℂ) ^ (-s)) 1 =
      resTermOne K (k : ℤ) (Complex.I * (y : ℂ)) := by
    rw [resTermOne_eq_residue K (k : ℤ) hIy_im, hnegI_y]
  have hsum_odd :
      (∑ j ∈ Finset.Icc 1 k,
        TauCeti.Contour.residue
          (fun s ↦ lambdaProd K (k : ℤ) s * (y : ℂ) ^ (-s)) (-(2 * (j : ℂ) - 1))) =
      ∑ j ∈ Finset.Icc 1 k, resTermNegOdd K (k : ℤ) j (Complex.I * (y : ℂ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [resTermNegOdd_eq_residue K hj.1 (by exact_mod_cast hj.2) hIy_im, hnegI_y]
  have hsum_even :
      (∑ j ∈ Finset.Icc 1 (k - 1),
        TauCeti.Contour.residue
          (fun s ↦ lambdaProd K (k : ℤ) s * (y : ℂ) ^ (-s)) (-2 * (j : ℂ))) =
      ∑ j ∈ Finset.Icc 1 (k - 1), resTermNegEven K (k : ℤ) j (Complex.I * (y : ℂ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [resTermNegEven_eq_residue K hj.1 (by omega) hIy_im, hnegI_y]
  rw [hr0, hr1, hp_even, hp_odd, hsum_odd, hsum_even] at hshift
  have hsign := sign_mul_I_zpow_two_mul K (k : ℤ) y
  have hsign_nat :
      (-1 : ℂ) ^ ((k : ℤ) * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) *
        (Complex.I * (y : ℂ)) ^ (2 * (k : ℤ)) =
      (-1 : ℂ) ^ (k * (nrRealPlaces K + 1) + nrComplexPlaces K) *
        (Complex.I * (y : ℂ)) ^ (2 * k) := by
    rw [show (k : ℤ) * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ) =
        ((k * (nrRealPlaces K + 1) + nrComplexPlaces K : ℕ) : ℤ) by push_cast; ring,
      show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast]
  rw [hsign_nat] at hsign
  rw [hsign] at hshift
  rw [transformedSeriesPos_def, neg_one_div_mul_I hy, transformedSeriesPos_def]
  linear_combination hshift

/-- Integer-indexed modular-type transformation formula for `transformedSeriesPos K k` for
`0 < k` and `0 < z.im`. -/
theorem transformedSeriesPos_modular_relation (K : Type*) [Field K] [NumberField K]
    {k : ℤ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.im) :
    transformedSeriesPos K k z =
      (-1 : ℂ) ^ (k * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) * z ^ (2 * k) *
        transformedSeriesPos K k (-1 / z) +
      (∑ j ∈ Finset.Icc 1 k.toNat, resTermNegOdd K k j z) +
      (∑ j ∈ Finset.Icc 1 (k.toNat - 1), resTermNegEven K k j z) := by
  set m : ℕ := k.toNat
  have hm : 1 ≤ m := by omega
  have hmk : (m : ℤ) = k := Int.toNat_of_nonneg hk.le
  have h := transformedSeriesPos_modular_relation_nat K hm hz
  rw [← hmk, show (m : ℤ) * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ) =
      ((m * (nrRealPlaces K + 1) + nrComplexPlaces K : ℕ) : ℤ) by push_cast; ring,
    show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_natCast]
  exact h

/-- Modular-type transformation formula for the constant-corrected Dedekind–Steen series
`transformedSeriesNeg K k` for negative integers `k < 0` and `z` in the upper half-plane
`{z : ℂ | 0 < z.im}`. -/
theorem transformedSeriesNeg_modular_relation (K : Type*) [Field K] [NumberField K]
    {k : ℤ} (hk : k < 0) {z : ℂ} (hz : 0 < z.im) :
    transformedSeriesNeg K k z =
      (-1 : ℂ) ^ (k * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) * z ^ (2 * k) *
        transformedSeriesNeg K k (-1 / z) +
      resTermNegCase K k z := by
  have hLHS : AnalyticOnNhd ℂ (transformedSeriesNeg K k) {w : ℂ | 0 < w.im} :=
    analyticOnNhd_transformedSeriesNeg K k
  have hRHS : AnalyticOnNhd ℂ
      (fun w : ℂ ↦
        (-1 : ℂ) ^ (k * ((nrRealPlaces K : ℤ) + 1) + (nrComplexPlaces K : ℤ)) * w ^ (2 * k) *
          transformedSeriesNeg K k (-1 / w) +
        resTermNegCase K k w)
      {w : ℂ | 0 < w.im} := fun w hw ↦ by
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
    exact ((analyticAt_const.mul (analyticAt_zpow_of_ne_zero hw_ne (2 * k))).mul
      (analyticOnNhd_comp_neg_one_div hLHS w hw)).add (analyticOnNhd_resTermNegCase K k w hw)
  refine eqOn_upperHalfPlane_of_mul_I_pos hLHS hRHS (fun y hy ↦ ?_) hz
  have hIy_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hinv_ne : ((1 / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hy).ne'
  have hnegI_y : -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hr1 : TauCeti.Contour.residue
      (fun s ↦ lambdaProd K k s * (y : ℂ) ^ (-s)) 1 =
      resTermNegCase K k (Complex.I * (y : ℂ)) := by
    rw [resTermNegCase_eq_residue K hk hIy_im, hnegI_y]
  have hshift := dedekindSteenSeries_mul_I_eq_reflect_add_sum_residue K k hy
  have hmin : min (0 : ℤ) (-2 * k - 1) = 0 := min_eq_left (by omega)
  have hmax : max (1 : ℤ) (-2 * k) = -2 * k := max_eq_right (by omega)
  rw [hmin, hmax, sum_Icc_neg_residues K hk hy,
    residue_pair_at_neg_two_mul_k K k hy,
    residue_lambdaProd_mul_cpow_zero_of_neg K hk hy_ne,
    residue_lambdaProd_mul_cpow_zero_of_neg K hk hinv_ne,
    hr1] at hshift
  have hsign := sign_mul_I_zpow_two_mul K k y
  rw [hsign] at hshift
  rw [transformedSeriesNeg_def, neg_one_div_mul_I hy, transformedSeriesNeg_def]
  linear_combination hshift

end Papers.arxiv_2407_03660

end
