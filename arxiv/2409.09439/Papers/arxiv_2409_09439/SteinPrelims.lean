module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.FourthMoment
public import PaperLib.Probability.Malliavin.Rademacher.SteinDecomposition
public import PaperLib.Probability.PointProcess.MalliavinStein
public import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
public import PaperLib.Probability.SteinMethod.NormalEquation.LipschitzRemainder
import PaperLib.Probability.GaussianTail.MillsRatio

/-!
# Stein Preliminaries, Uniform Malliavin–Stein Bounds, and Polynomial Cutoff Estimates

Formalization of Sections 2.1, 2.2 (uniform baseline theorems), and Section 3 (cutoff comparison and
Stein indicator `L²` fragment bounds) of Butzek and Eichelsbacher (`arXiv:2409.09439`):

* **Section 2.1 (`stein_lemma`, `stein_indicator_left_deriv`, `stein_indicator_ode_and_bounds`)**:
  Stein's lemma `(2.1)`, closed-form left-branch derivative `(2.3)`, exact Stein indicator equation
  `f_z'(w) - w f_z(w) = 1_{w ≤ z} - Φ(z)`, global supremum bounds `|f_z'(w)| ≤ 1` and
  `|w f_z(w)| ≤ 1`, and expectation identity
  `∫ (f_z'(F) - F f_z(F)) ∂P = P(F ≤ z) - Φ(z)`.
* **Section 2.2 Uniform Baselines**:
  * `theorem_2_1_wasserstein_and_kolmogorov`, `theorem_2_1_ennreal`, `theorem_2_1_sobolev_four`,
    `fourth_moment_kolmogorov`, `exists_theorem_2_1_witness`: Theorem 2.1 and the
    Nourdin–Peccati fourth-moment bound (`main.tex:259-279`).
  * `theorem_2_4`, `exists_theorem_2_4_witness`: Theorem 2.4 (`\label{T2}`, `main.tex:364-377`),
    uniform Poisson Berry–Esseen bound of Lachièze-Rey, Peccati, and Yang (with `F f_z(F) ∈ D^{1,2}`
    discharged unconditionally).
  * `theorem_2_7`, `exists_theorem_2_7_witness`: Theorem 2.7 (`\label{T3}`, `main.tex:480-499`),
    uniform Rademacher Berry–Esseen bound of Eichelsbacher, Rednoß, Thäle, and Zheng (proved
    without the redundant indicator Sobolev hypothesis `F f_z(F) + 1_{F > z} ∈ D^{1,2}`).
* **Section 3 (`lemma_3_1`, `lemma_3_1_explicit`, `stein_fragments_3_3_to_3_5`)**: Lemma 3.1
  (`\label{lemma}`, `\eqref{minimum}`) and the moment-to-polynomial `L²` Stein fragment estimates
  `(3.3)–(3.5)` (`main.tex:619-682`).

## Implementation Notes

* In Theorem 2.1 (`main.tex:264-268`), smooth approximation of `1_{(-∞, z]}` proves the Kolmogorov
  bound unconditionally for all centered `F ∈ D^{1,2}` without assuming absolute continuity of the
  law of `F`.
* In Theorem 2.4 (`main.tex:371`) and Theorem 2.7 (`main.tex:485`), the auxiliary Sobolev membership
  hypotheses `F f_z(F) ∈ D^{1,2}` and `F f_z(F) + 1_{F > z} ∈ D^{1,2}` are discharged automatically
  via Lipschitz stability and monotone ramp approximation (`InPoissonSobolev.mul_steinIndicatorSol`
  and `abs_measureReal_le_sub_cdf_le_rademacher_stein_decomp`).
* In Lemma 3.1 (`main.tex:534-540`), the inequality `min(1, C₁ / |z|^{2k}) ≤ C₂ / (1 + |z|)^{2k}`
  holds unconditionally for all `z ∈ ℝ` with `C₂ = 2^{2k} max(1, C₁)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09439

/-! ### Section 2.1: Normal Stein Equation for Half-Line Indicators -/

/-- **Stein's Lemma (`main.tex:180-188`)**:
a probability measure `μ` on `ℝ` equals `gaussianReal 0 1` if and only if `id` is `μ`-integrable
and `∫ x, (f' x - x * f x) ∂μ = 0` for every continuously differentiable function `f : ℝ → ℝ` with
bounded value and bounded derivative. -/
theorem stein_lemma (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ = gaussianReal 0 1 ↔
      Integrable id μ ∧
        ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |deriv f x| ≤ B) →
          ∫ x, normalSteinOp f x ∂μ = 0 :=
  eq_gaussianReal_zero_one_iff_integral_normalSteinOp_eq_zero

/-- **Closed-Form Left-Branch Derivative of the Stein Indicator Solution (`(2.3)`,
`main.tex:206-208`)**:
for `w ≤ z`, `f_z'(w) = (1 - Φ(z)) * (1 + √(2π) w exp(w² / 2) Φ(w))`. -/
theorem stein_indicator_left_deriv {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorDeriv z w =
      (1 - cdf (gaussianReal 0 1) z) *
        (1 + Real.sqrt (2 * Real.pi) * w * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) := by
  rw [steinIndicatorDeriv_of_le hw, millsRatio_def, gaussianQ_eq_cdf_neg, neg_neg,
    TauCeti.Probability.gaussianPDFReal_zero_one, neg_sq, Real.exp_neg, div_eq_mul_inv, mul_inv,
    inv_inv, inv_inv]
  ring

/-- **Section 2.1 Stein Indicator Equation and Global Bounds (`main.tex:189-214`, `(2.3)`)**:
for every threshold `z : ℝ`, `(steinIndicatorSol z, steinIndicatorDeriv z)` satisfies the pointwise
Stein equation `f_z'(w) - w f_z(w) = 1_{(-∞, z]}(w) - Φ(z)` on `ℝ`, the uniform bounds
`|f_z'(w)| ≤ 1` and `|w f_z(w)| ≤ 1`, and for any `P`-a.e. measurable random variable `F` on a
probability space `(Ω, P)`,
`P.real {ω | F ω ≤ z} - Φ(z) = (∫ ω, f_z'(F ω) ∂P) - ∫ ω, F ω * f_z(F ω) ∂P`. -/
theorem stein_indicator_ode_and_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : AEMeasurable F P) (z : ℝ) :
    (∀ w : ℝ, steinIndicatorDeriv z w - w * steinIndicatorSol z w =
      (Set.Iic z).indicator (1 : ℝ → ℝ) w - cdf (gaussianReal 0 1) z) ∧
    (∀ w : ℝ, |steinIndicatorDeriv z w| ≤ 1 ∧ |w * steinIndicatorSol z w| ≤ 1) ∧
    P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z =
      (∫ ω, steinIndicatorDeriv z (F ω) ∂P) - ∫ ω, F ω * steinIndicatorSol z (F ω) ∂P :=
  ⟨steinIndicatorDeriv_sub_mul_steinIndicatorSol z,
    fun w ↦ ⟨abs_steinIndicatorDeriv_le_one z w, abs_mul_steinIndicatorSol_le_one z w⟩,
    integral_steinIndicatorDeriv_sub_mul_steinIndicatorSol hF z⟩

/-! ### Section 3: Lemma 3.1 and Stein Fragment `L²` Estimates `(3.3)–(3.5)` -/

/-- **Explicit Cutoff-to-Polynomial Bound (`\eqref{minimum}`, `main.tex:534-540`)**:
for every `k : ℕ`, `C₁ : ℝ`, and `z : ℝ`,
`min 1 (C₁ / |z| ^ (2 * k)) ≤ (2 ^ (2 * k) * max 1 C₁) / (1 + |z|) ^ (2 * k)`. -/
theorem lemma_3_1_explicit (k : ℕ) (C₁ z : ℝ) :
    min (1 : ℝ) (C₁ / |z| ^ (2 * k)) ≤ (2 ^ (2 * k) * max 1 C₁) / (1 + |z|) ^ (2 * k) :=
  min_one_div_pow_le C₁ k z

/-- **Lemma 3.1 (`\label{lemma}`, `main.tex:534-540`)**:
for every `k : ℕ` and `C₁ > 0`, there exists `C₂ > 0` such that for all `z : ℝ`,
`min 1 (C₁ / |z| ^ (2 * k)) ≤ C₂ / (1 + |z|) ^ (2 * k)`. -/
theorem lemma_3_1 (k : ℕ) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C₂ > 0, ∀ z : ℝ, min (1 : ℝ) (C₁ / |z| ^ (2 * k)) ≤ C₂ / (1 + |z|) ^ (2 * k) :=
  exists_min_one_div_pow_le k hC₁

/-- **Section 3 Stein Fragment `L²` Bounds `(3.3)–(3.5)` (`main.tex:619-682`)**:
for any random variable `F` on a probability space `(Ω, P)` satisfying `∫ ω, F ω ^ (2 * k) ∂P ≤ M`,
the three Stein fragments `√(𝔼[f_z'(F)²])`, `√(𝔼[(F f_z(F))²])`, and the upper/lower tail
probabilities `√(P(F > z))` (`z ≥ 0`) and `√(P(F ≤ z))` (`z ≤ 0`) decay at rate `O((1 + |z|)⁻ᵏ)`
with explicit constants depending only on `(k, M)`. -/
theorem stein_fragments_3_3_to_3_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : AEMeasurable F P) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    Real.sqrt (∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P) ≤
        steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k ∧
      Real.sqrt (∫ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ∂P) ≤
        steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k ∧
      (0 ≤ z → Real.sqrt (P.real {ω | z < F ω}) ≤
        (2 ^ k * Real.sqrt (max 1 (2 ^ (2 * k) * M))) / (1 + |z|) ^ k) ∧
      (z ≤ 0 → Real.sqrt (P.real {ω | F ω ≤ z}) ≤
        (2 ^ k * Real.sqrt (max 1 (2 ^ (2 * k) * M))) / (1 + |z|) ^ k) := by
  refine ⟨sqrt_integral_steinIndicatorDeriv_sq_le_of_integral_pow_le hF hint hM z, ?_, ?_, ?_⟩
  · calc Real.sqrt (∫ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ∂P)
        ≤ Real.sqrt (9 * Real.exp (-z ^ 2 / 2) + 4 * P.real {ω | |z| / 2 ≤ |F ω|}) :=
          Real.sqrt_le_sqrt (integral_mul_steinIndicatorSol_sq_le hF z)
      _ ≤ Real.sqrt (9 * Real.exp (-z ^ 2 / 2) + 4 * P.real {ω | |z| / 2 ≤ |F ω|}) +
            Real.sqrt (P.real {ω | |z| / 2 ≤ |F ω|}) :=
          le_add_of_nonneg_right (Real.sqrt_nonneg _)
      _ ≤ steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k :=
          sqrt_integral_mul_steinIndicatorSol_add_tail_le_of_integral_pow_le hint hM z
  · intro hz
    exact (Real.sqrt_le_sqrt (measureReal_gt_le_half_abs F hz)).trans
      (sqrt_measureReal_ge_half_le_of_integral_pow_le hint hM z)
  · intro hz
    exact (Real.sqrt_le_sqrt (measureReal_le_le_half_abs F hz)).trans
      (sqrt_measureReal_ge_half_le_of_integral_pow_le hint hM z)

/-! ### Section 2.2: Uniform Malliavin–Stein Baseline Theorems 2.1, 2.4, and 2.7 -/

/-- **Theorem 2.1 (`\label{T1}`, `main.tex:259-268`, Unconditional `ENNReal` Form)**:
for any isonormal Gaussian process `W` over a Hilbert space `H` and any centered
`F ∈ InIsonormalSobolev W P`, both the `1`-Wasserstein distance and the Kolmogorov distance to
`gaussianReal 0 1` are bounded by `‖1 - ⟨DF, -D L⁻¹ F⟩_H‖_{L²(P)}`. -/
theorem theorem_2_1_ennreal {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    (hmean : ∫ ω, F ω ∂P = 0) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P ∧
      ∀ x : ℝ, ENNReal.ofReal |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
        eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P :=
  ⟨wassersteinEDist_one_isonormal_le_eLpNorm_two hW hF hmean,
    ofReal_abs_measureReal_le_sub_cdf_le_eLpNorm_isonormal hW hF hmean⟩

/-- **Theorem 2.1 (`\label{T1}`, `main.tex:259-268`, Real `L²` Form)**:
when `isonormalSteinWeight hW F ∈ L²(P)`, both `d_W(F, Z)` and `|P(F ≤ x) - Φ(x)|` are bounded by
`√(∫ ω, (1 - ⟨DF, -D L⁻¹ F⟩_H)² ∂P)` (with the `1`-Wasserstein bound sharpened by `√(2 / π) ≤ 1`,
and without requiring absolute continuity of the law of `F`). -/
theorem theorem_2_1_wasserstein_and_kolmogorov {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)}
    {P : Measure Ω} (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    (hmean : ∫ ω, F ω ∂P = 0) (hW2 : MemLp (isonormalSteinWeight hW F) 2 P) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P)) ∧
      ∀ x : ℝ, |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
        Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) := by
  refine ⟨?_, abs_measureReal_le_sub_cdf_le_sqrt_isonormal hW hF hmean hW2⟩
  have h1 := wassersteinEDist_one_isonormal_le_sqrt hW hF hmean hW2
  have hpi : Real.sqrt (2 / Real.pi) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  exact h1.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)).trans_eq (one_mul _)))

/-- **Theorem 2.1 (`\label{T1}`, `main.tex:269-272`, `D^{1,4}` Variance Bound)**:
if `F ∈ InIsonormalSobolevFour W P` is centered with unit second moment, then
`⟨DF, -D L⁻¹ F⟩_H ∈ L²(P)` and `∫ |1 - ⟨DF, -D L⁻¹ F⟩_H| ∂P ≤ √(Var[1 - ⟨DF, -D L⁻¹ F⟩_H; P])`. -/
theorem theorem_2_1_sobolev_four {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolevFour W P F)
    (hmean : ∫ ω, F ω ∂P = 0) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) :
    MemLp (isonormalSteinWeight hW F) 2 P ∧
      ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P ≤
        Real.sqrt (Var[fun ω ↦ 1 - isonormalSteinWeight hW F ω; P]) := by
  have := hW.isProbabilityMeasure
  obtain ⟨hW2, hle⟩ := integral_abs_one_sub_isonormalSteinWeight_le_sqrt_variance hW hF hvar hmean
  refine ⟨hW2, ?_⟩
  have hv_eq : Var[fun ω ↦ 1 - isonormalSteinWeight hW F ω; P] =
      Var[isonormalSteinWeight hW F; P] :=
    variance_const_sub hW2.aestronglyMeasurable 1
  rwa [hv_eq]

/-- **Nourdin–Peccati Fourth-Moment Kolmogorov Bound (`main.tex:275-279`)**:
for `1 ≤ q` and `F ∈ isonormalWienerChaos W P q` with `∫ ω, F ω ^ 2 ∂P = 1`,
`|P.real {ω | F ω ≤ x} - Φ(x)| ≤ √(((q - 1) / (3 q)) * (∫ ω, F ω ^ 4 ∂P - 3))` for all `x : ℝ`. -/
theorem fourth_moment_kolmogorov {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) (x : ℝ) :
    |P.real {ω | F ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3)) :=
  abs_measureReal_le_sub_cdf_le_fourthMoment hW hq hF hvar x

/-- **Theorem 2.4 (`\label{T2}`, `main.tex:364-377`)**:
uniform Berry–Esseen bound for centered Poisson functionals `F ∈ InPoissonSobolev Λ` with Skorokhod
divergence `K` of `(x, μ) ↦ D_x F(μ) |D_x L⁻¹ F(μ)|`. -/
theorem theorem_2_4 {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw) +
        2 * ∫ μ, |K μ| ∂Λ.poissonLaw :=
  abs_measureReal_le_sub_cdf_le_poisson_uniform hF hF0 hdiv z

/-- **Theorem 2.7 (`\label{T3}`, `main.tex:480-499`)**:
uniform Berry–Esseen bound for centered Rademacher functionals `F ∈ InRademacherSobolev p` with
adjoint divergence `K` of `k x ↦ (√(p_k (1 - p_k)))⁻¹ D_k F(x) |D_k L⁻¹ F(x)|` (established
without the redundant indicator Sobolev hypothesis `F f_z(F) + 1_{F > z} ∈ D^{1,2}`). -/
theorem theorem_2_7 {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hdiv : HasRademacherDiv p
      (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|) K)
    (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p)) +
        2 * ∫ x, |K x| ∂(rademacherSeqLaw p) :=
  abs_measureReal_le_sub_cdf_le_rademacher_uniform hp hF hF0 hdiv z

/-! ### Non-Vacuity Witnesses for Theorems 2.1, 2.4, and 2.7 -/

/-- **Non-Vacuity Witness for Theorem 2.1 (`theorem_2_1_wasserstein_and_kolmogorov`)**:
on `EuclideanSpace ℝ (Fin 2)` equipped with the standard Gaussian isonormal process `W`, there
exists a centered `F₁ ∈ InIsonormalSobolev W P` (alongside an orthogonal nonzero second-chaos
element `F₂ ∈ InIsonormalSobolevFour W P`) satisfying all hypotheses of
`theorem_2_1_wasserstein_and_kolmogorov` with vanishing `1`-Wasserstein and Kolmogorov distance to
`gaussianReal 0 1`. -/
theorem exists_theorem_2_1_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let W := stdGaussianLinearObservable E
    let P := stdGaussian E
    let hW := isIsonormalProcess_stdGaussian E
    ∃ F₁ F₂ : Lp ℝ 2 P,
      InIsonormalSobolev W P F₁ ∧
      (∫ x, F₁ x ∂P = 0) ∧
      MemLp (isonormalSteinWeight hW F₁) 2 P ∧
      F₂ ≠ 0 ∧
      InIsonormalSobolevFour W P F₂ ∧
      TauCeti.wassersteinEDist 1 (P.map F₁) (gaussianReal 0 1) = 0 ∧
      ∀ x : ℝ, P.real {ω | F₁ ω ≤ x} = cdf (gaussianReal 0 1) x := by
  intro E W P hW
  have := hW.isProbabilityMeasure
  obtain ⟨F₁, F₂, _, hF₁_sob, hF₁_mean, hF₁_wt, _, hF₂_ne, hF₂_sob4, _⟩ :=
    exists_isonormalSteinWeight_and_chaos_two_witness
  have hW2 : MemLp (isonormalSteinWeight hW F₁) 2 P :=
    (memLp_const (1 : ℝ)).ae_eq hF₁_wt.symm
  have hint_zero : ∫ ω, (1 - isonormalSteinWeight hW F₁ ω) ^ 2 ∂P = 0 := by
    have hae : (fun ω ↦ (1 - isonormalSteinWeight hW F₁ ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hF₁_wt] with ω hω
      rw [hω]
      norm_num
    rw [integral_congr_ae hae, integral_zero]
  obtain ⟨hwass, hkolm⟩ := theorem_2_1_wasserstein_and_kolmogorov hW hF₁_sob hF₁_mean hW2
  rw [hint_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at hwass
  rw [hint_zero, Real.sqrt_zero] at hkolm
  refine ⟨F₁, F₂, hF₁_sob, hF₁_mean, hW2, hF₂_ne, hF₂_sob4, nonpos_iff_eq_zero.mp hwass, fun x ↦ ?_⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hkolm x))

/-- **Non-Vacuity Witness for Theorem 2.4 (`theorem_2_4`)**:
for `Λ = volume.restrict (Icc 0 1)` and the unit-variance centered Poisson count functional
`F μ = (∫ x, (Icc 0 1).indicator 1 x ∂μ) - 1` with `K = F`, all hypotheses and the uniform
Berry–Esseen bound of `theorem_2_4` hold with `Var[F; Λ.poissonLaw] = 1`. -/
theorem exists_theorem_2_4_witness :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, g x ∂μ) - 1
    InPoissonSobolev Λ F ∧ ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧ Var[F; Λ.poissonLaw] = 1 ∧
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) F ∧
      ∀ z : ℝ, |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw) +
          2 * ∫ μ, |F μ| ∂Λ.poissonLaw := by
  intro Λ g F
  obtain ⟨hF, hF0, hvar, _, _, hdiv, _, _⟩ := exists_poisson_malliavin_stein_witness_real
  exact ⟨hF, hF0, hvar, hdiv, theorem_2_4 hF hF0 hdiv⟩

/-- **Non-Vacuity Witness for Theorem 2.7 (`theorem_2_7`)**:
on `(ℕ → ℝ, rademacherSeqLaw (fun _ ↦ 1 / 2))`, the centered unit-variance coordinate functional
`F = rademacherStdCoord p 0` satisfies all hypotheses and the uniform Berry–Esseen bound of
`theorem_2_7`. -/
theorem exists_theorem_2_7_witness :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|
    let K : (ℕ → ℝ) → ℝ := rademacherDiv p u
    (∀ k, p k ∈ Set.Ioo 0 1) ∧ InRademacherSobolev p F ∧
      ∫ x, F x ∂(rademacherSeqLaw p) = 0 ∧
      ∫ x, rademacherSteinWeight p F x ∂(rademacherSeqLaw p) = 1 ∧
      HasRademacherDiv p u K ∧
      ∀ z : ℝ, |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (∫ x, |1 - rademacherSteinWeight p F x| ∂(rademacherSeqLaw p)) +
          2 * ∫ x, |K x| ∂(rademacherSeqLaw p) := by
  intro p F u K
  obtain ⟨hp, hF, hW_int, hdiv, _⟩ := exists_nontrivial_rademacher_stein_decomp
  have hF0 : ∫ x, F x ∂(rademacherSeqLaw p) = 0 := integral_rademacherStdCoord_eq_zero hp 0
  exact ⟨hp, hF, hF0, hW_int, hdiv, theorem_2_7 hp hF hF0 hdiv⟩

end Papers.arxiv_2409_09439

end
