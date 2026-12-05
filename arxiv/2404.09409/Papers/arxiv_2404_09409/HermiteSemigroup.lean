module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Malliavin.HermiteIBP
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.Malliavin.IsonormalChaos.SpectralOU
public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos
public import PaperLib.Probability.Percolation.BernoulliProduct
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

import PaperLib.Probability.LogSobolev.Hypercontractivity
import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Multivariate Hermite Semigroup Identities for Continuous and Discrete Perturbations

This module formalizes multivariate Fourier–Hermite expansions, sign-flip symmetries, semigroup
correlation identities for continuous Ornstein–Uhlenbeck and discrete Bernoulli resampling
perturbations, and Hölder log-convexity under the symmetric Ornstein–Uhlenbeck reparametrization on
finite-coordinate standard Gaussian product spaces `(ι → ℝ, γ^ι)`.

## Main declarations

- `hermiteCoeff`, `hermiteCoeff_def`, `hermiteCoeff_eq_repr`, `summable_hermiteCoeff_sq`,
  `tsum_hermiteCoeff_sq_eq_integral_sq`, `tsum_hermiteCoeff_mul_eq_integral_mul`: multivariate
  Hermite coefficients, Parseval identity, and polarized inner-product identity in `L²(γ^ι)`.
- `hermitePiFun_sign_mul`, `measurePreserving_sign_mul`: sign-flip equivariance of normalized
  multivariate Hermite polynomials and invariance of the standard product Gaussian measure.
- `integral_mul_contPerturb_eq_tsum`, `integral_mul_discPerturb_eq_tsum`,
  `integral_mul_contPerturb_nonneg`, `integral_mul_contPerturb_mono`,
  `integral_mul_discPerturb_nonneg`, `integral_mul_discPerturb_mono`: spectral expansion,
  nonnegativity, and monotonicity of perturbed correlations under continuous Gaussian and discrete
  Bernoulli resampling perturbations.
- `symmPerturb`, `symmPerturb_def`, `symmPerturb_apply`, `symmPerturb_zero`,
  `hasLaw_pair_symmPerturb`, `integral_mul_symmPerturb_eq_contPerturb`,
  `integral_mul_symmPerturb_eq_tsum`, `sum_integral_symmPerturb_mono`,
  `sum_integral_symmPerturb_le_rpow`: symmetric Ornstein–Uhlenbeck perturbation, joint-law
  equivalence, monotonicity, and Hölder log-convexity for finite sums of `L²` functionals.

## Source correspondence

From `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- `\label{sec: hermite polynomial expansion}`, `\label{eq: chaos expansion}`: `hermiteCoeff`,
  `hermiteCoeff_eq_repr`, `tsum_hermiteCoeff_sq_eq_integral_sq`,
  `tsum_hermiteCoeff_mul_eq_integral_mul`.
- `\label{lem: coefficient zero}` (sign-flip ingredients): `hermitePiFun_sign_mul`,
  `measurePreserving_sign_mul`.
- `\label{lem: semigroup: main}` (`\label{eq: semigroup: continuous}`,
  `\label{eq: semigroup: discrete}`): `integral_mul_contPerturb_eq_tsum`,
  `integral_mul_discPerturb_eq_tsum`, `integral_mul_contPerturb_nonneg`,
  `integral_mul_contPerturb_mono`, `integral_mul_discPerturb_nonneg`,
  `integral_mul_discPerturb_mono`.
- `\label{add:lem1}`: `symmPerturb`, `hasLaw_pair_symmPerturb`, `sum_integral_symmPerturb_mono`,
  `sum_integral_symmPerturb_le_rpow`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_09409

open MeasureTheory Polynomial ProbabilityTheory
open scoped NNReal ENNReal lp

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Multivariate Hermite Coefficients, Parseval, and Sign-Flip Symmetry -/

section HermiteCoefficients

/-- Multivariate Fourier–Hermite coefficient
$\hat{\varphi}(n) = \int \Psi_n(x)\,\varphi(x)\,d\gamma^\iota(x)$ with respect to the
normalized multivariate probabilists' Hermite basis. -/
def hermiteCoeff {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (n : ι → ℕ) : ℝ :=
  ∫ x, hermitePiFun n x * φ x ∂γ[ι]

/-- Definitional expansion of `hermiteCoeff`. -/
lemma hermiteCoeff_def {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ) (n : ι → ℕ) :
    hermiteCoeff φ n = ∫ x, hermitePiFun n x * φ x ∂γ[ι] := rfl

/-- Identification of `hermiteCoeff φ n` with the Hilbert-basis coordinate
`(TauCeti.gaussianHermitePiBasis ℝ ι).repr (hφ.toLp φ) n` for `φ ∈ L²(γ^ι)`. -/
theorem hermiteCoeff_eq_repr {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ}
    (hφ : MemLp φ 2 γ[ι]) (n : ι → ℕ) :
    hermiteCoeff φ n = (TauCeti.gaussianHermitePiBasis ℝ ι).repr (hφ.toLp φ) n := by
  rw [hermiteCoeff_def, gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx]

/-- Square-summability of multivariate Fourier–Hermite coefficients for any `φ ∈ L²(γ^ι)`. -/
theorem summable_hermiteCoeff_sq {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ}
    (hφ : MemLp φ 2 γ[ι]) :
    Summable (fun n : ι → ℕ ↦ hermiteCoeff φ n ^ 2) := by
  have hsum := (TauCeti.gaussianHermitePiBasis ℝ ι).summable_norm_sq_inner (hφ.toLp φ)
  refine hsum.congr fun n ↦ ?_
  rw [← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply, ← hermiteCoeff_eq_repr hφ n,
    Real.norm_eq_abs, sq_abs]

/-- **Multivariate Parseval identity**: for `φ ∈ L²(γ^ι)`,
`∑' n : ι → ℕ, hermiteCoeff φ n ^ 2 = ∫ x, φ x ^ 2 ∂γ[ι]`. -/
theorem tsum_hermiteCoeff_sq_eq_integral_sq {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ}
    (hφ : MemLp φ 2 γ[ι]) :
    ∑' n : ι → ℕ, hermiteCoeff φ n ^ 2 = ∫ x, φ x ^ 2 ∂γ[ι] := by
  have htsum := (TauCeti.gaussianHermitePiBasis ℝ ι).tsum_norm_sq_inner (hφ.toLp φ)
  have hcongr : (fun n : ι → ℕ ↦ hermiteCoeff φ n ^ 2) =
      fun n ↦ ‖inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι n) (hφ.toLp φ)‖ ^ 2 := by
    ext n
    rw [← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply, ← hermiteCoeff_eq_repr hφ n,
      Real.norm_eq_abs, sq_abs]
  rw [hcongr, htsum, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [Real.norm_eq_abs, sq_abs, hx]

/-- **Polarized multivariate Parseval identity**: for `φ, ψ ∈ L²(γ^ι)`,
`∑' n : ι → ℕ, hermiteCoeff φ n * hermiteCoeff ψ n = ∫ x, φ x * ψ x ∂γ[ι]`. -/
theorem tsum_hermiteCoeff_mul_eq_integral_mul {ι : Type*} [Fintype ι] {φ ψ : (ι → ℝ) → ℝ}
    (hφ : MemLp φ 2 γ[ι]) (hψ : MemLp ψ 2 γ[ι]) :
    ∑' n : ι → ℕ, hermiteCoeff φ n * hermiteCoeff ψ n = ∫ x, φ x * ψ x ∂γ[ι] := by
  have htsum := (TauCeti.gaussianHermitePiBasis ℝ ι).tsum_inner_mul_inner
    (hφ.toLp φ) (hψ.toLp ψ)
  have hcongr : (fun n : ι → ℕ ↦ hermiteCoeff φ n * hermiteCoeff ψ n) =
      fun n ↦ inner ℝ (hφ.toLp φ) (TauCeti.gaussianHermitePiBasis ℝ ι n) *
        inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι n) (hψ.toLp ψ) := by
    ext n
    have hcomm : inner ℝ (hφ.toLp φ) (TauCeti.gaussianHermitePiBasis ℝ ι n) =
        inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι n) (hφ.toLp φ) := real_inner_comm _ _
    rw [hcomm, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply,
      ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply,
      ← hermiteCoeff_eq_repr hφ n, ← hermiteCoeff_eq_repr hψ n]
  rw [hcongr, htsum, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  rw [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

/-- Sign-flip parity of normalized multivariate Hermite polynomials: for `a : ι → ℝ` with
`∀ i, a i = 1 ∨ a i = -1`, `hermitePiFun n (fun i ↦ a i * x i) = (∏ i, a i ^ n i) *
hermitePiFun n x`. -/
theorem hermitePiFun_sign_mul {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (n : ι → ℕ) (x : ι → ℝ) :
    hermitePiFun n (fun i ↦ a i * x i) = (∏ i, a i ^ n i) * hermitePiFun n x := by
  rw [hermitePiFun_apply, hermitePiFun_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases ha i with hi | hi <;> rw [hi]
  · simp
  · rw [neg_one_mul, Polynomial.hermite_aeval_neg, mul_div_assoc]

/-- Coordinatewise sign-flip `x ↦ (fun i ↦ a i * x i)` with `a i ∈ {1, -1}` preserves the
standard product Gaussian measure `γ[ι]`. -/
theorem measurePreserving_sign_mul {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) :
    MeasurePreserving (fun (x : ι → ℝ) i ↦ a i * x i) γ[ι] γ[ι] := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ by fun_prop, ?_⟩
  rw [Measure.pi_map_pi fun i ↦ by fun_prop]
  congr 1
  funext i
  rcases ha i with hi | hi
  · rw [show (HMul.hMul (a i) : ℝ → ℝ) = id from funext fun x ↦ by simp [hi], Measure.map_id]
  · rw [show (HMul.hMul (a i) : ℝ → ℝ) = fun x ↦ -x from funext fun x ↦ by simp [hi]]
    exact IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])

end HermiteCoefficients

/-! ### 2. Continuous and Discrete Perturbation Semigroup Identities -/

section SemigroupMain

private lemma measurePreserving_contPerturb {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) ↦
        fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)
      (γ[ι].prod γ[ι]) γ[ι] := by
  let eArrow := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm
  have hmp1 : MeasurePreserving eArrow (γ[ι].prod γ[ι])
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ ↦ gaussianReal 0 1)
      (fun _ ↦ gaussianReal 0 1)).symm
  let hg : (ι → ℝ × ℝ) → (ι → ℝ) :=
    fun z e ↦ Real.exp (-t) * (z e).1 + Real.sqrt (1 - Real.exp (-2 * t)) * (z e).2
  have hg_meas : ∀ e : ι, Measurable
      (fun q : ℝ × ℝ ↦ Real.exp (-t) * q.1 + Real.sqrt (1 - Real.exp (-2 * t)) * q.2) :=
    fun _ ↦ by fun_prop
  have hmp2 : MeasurePreserving hg
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) γ[ι] := by
    refine ⟨measurable_pi_iff.mpr fun e ↦ (hg_meas e).comp (measurable_pi_apply e), ?_⟩
    dsimp only [hg]
    rw [Measure.pi_map_pi fun e ↦ (hg_meas e).aemeasurable]
    congr 1
    funext _
    exact TauCeti.Probability.gaussianReal_map_mehler t ht
  exact hmp2.comp hmp1

private lemma measurePreserving_discPerturb {ι : Type*} [Fintype ι] (b : ι → Bool) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun e ↦ if b e then p.1 e else p.2 e)
      (γ[ι].prod γ[ι]) γ[ι] := by
  let eArrow := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm
  have hmp1 : MeasurePreserving eArrow (γ[ι].prod γ[ι])
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ ↦ gaussianReal 0 1)
      (fun _ ↦ gaussianReal 0 1)).symm
  let hg : (ι → ℝ × ℝ) → (ι → ℝ) := fun z e ↦ if b e then (z e).1 else (z e).2
  have hg_meas : ∀ e : ι, Measurable (fun q : ℝ × ℝ ↦ if b e then q.1 else q.2) := fun e ↦ by
    cases b e <;> fun_prop
  have hmp2 : MeasurePreserving hg
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) γ[ι] := by
    refine ⟨measurable_pi_iff.mpr fun e ↦ (hg_meas e).comp (measurable_pi_apply e), ?_⟩
    dsimp only [hg]
    rw [Measure.pi_map_pi fun e ↦ (hg_meas e).aemeasurable]
    congr 1 with e
    cases b e
    · simp [measurePreserving_snd.map_eq]
    · simp [measurePreserving_fst.map_eq]
  exact hmp2.comp hmp1

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c : ℝ := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h12 : Integrable (fun x ↦ f x ^ 2 - 2 * c * f x) μ := hf2.sub (hf.const_mul _)
  have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
    ext x; ring
  rw [hexp, integral_add h12 (integrable_const _), integral_sub hf2 (hf.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hnn
  linarith

private lemma memLp_kernelSection {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι])
    (F : Lp ℝ 2 γ[ι]) :
    MemLp (fun x : ι → ℝ ↦ ∫ y : ι → ℝ, F (K (x, y)) ∂γ[ι]) 2 γ[ι] := by
  have hcomp : MemLp (fun p ↦ F (K p)) 2 (γ[ι].prod γ[ι]) :=
    (Lp.memLp F).comp_measurePreserving hK
  have hint : Integrable (fun p ↦ F (K p)) (γ[ι].prod γ[ι]) := hcomp.integrable one_le_two
  have hsq : Integrable (fun p ↦ F (K p) ^ 2) (γ[ι].prod γ[ι]) := hcomp.integrable_sq
  have hae : ∀ᵐ x ∂γ[ι], (∫ y, F (K (x, y)) ∂γ[ι]) ^ 2 ≤ ∫ y, F (K (x, y)) ^ 2 ∂γ[ι] := by
    filter_upwards [hint.prod_right_ae, hsq.prod_right_ae] with x hx hx2
    exact sq_integral_le_integral_sq hx hx2
  have hmeas : AEStronglyMeasurable (fun x : ι → ℝ ↦ ∫ y : ι → ℝ, F (K (x, y)) ∂γ[ι]) γ[ι] :=
    hint.aestronglyMeasurable.integral_prod_right'
  have hGsq : Integrable (fun x : ι → ℝ ↦ (∫ y : ι → ℝ, F (K (x, y)) ∂γ[ι]) ^ 2) γ[ι] :=
    (hsq.integral_prod_left).mono' (hmeas.pow 2) (hae.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  exact (memLp_two_iff_integrable_sq hmeas).mpr hGsq

private noncomputable def kernelOp {ι : Type*} [Fintype ι]
    (K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) (hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι]) :
    Lp ℝ 2 γ[ι] →L[ℝ] Lp ℝ 2 γ[ι] :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (memLp_kernelSection hK F).toLp _
      map_add' := fun F₁ F₂ ↦ by
        apply Lp.ext
        have hae_add : (fun p : (ι → ℝ) × (ι → ℝ) ↦ (F₁ + F₂) (K p)) =ᵐ[γ[ι].prod γ[ι]]
            fun p ↦ F₁ (K p) + F₂ (K p) :=
          hK.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add F₁ F₂)
        have hint₁ : Integrable (fun p ↦ F₁ (K p)) (γ[ι].prod γ[ι]) :=
          ((Lp.memLp F₁).comp_measurePreserving hK).integrable one_le_two
        have hint₂ : Integrable (fun p ↦ F₂ (K p)) (γ[ι].prod γ[ι]) :=
          ((Lp.memLp F₂).comp_measurePreserving hK).integrable one_le_two
        filter_upwards [(memLp_kernelSection hK (F₁ + F₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_kernelSection hK F₁).toLp _) ((memLp_kernelSection hK F₂).toLp _),
          (memLp_kernelSection hK F₁).coeFn_toLp, (memLp_kernelSection hK F₂).coeFn_toLp,
          Measure.ae_ae_of_ae_prod hae_add, hint₁.prod_right_ae, hint₂.prod_right_ae]
          with x h12 hadd h1 h2 hae hi1 hi2
        rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add hi1 hi2]
        exact integral_congr_ae hae
      map_smul' := fun c F ↦ by
        apply Lp.ext
        have hae_smul : (fun p : (ι → ℝ) × (ι → ℝ) ↦ (c • F) (K p)) =ᵐ[γ[ι].prod γ[ι]]
            fun p ↦ c * F (K p) :=
          hK.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c F)
        filter_upwards [(memLp_kernelSection hK (c • F)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_kernelSection hK F).toLp _),
          (memLp_kernelSection hK F).coeFn_toLp, Measure.ae_ae_of_ae_prod hae_smul]
          with x hcf hsmul hf hae
        change _ = (c • (memLp_kernelSection hK F).toLp _) x
        rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf, ← integral_const_mul]
        exact integral_congr_ae hae }
    1 fun F ↦ by
      rw [one_mul]
      have hsq : ‖(memLp_kernelSection hK F).toLp _‖ ^ 2 ≤ ‖F‖ ^ 2 := by
        have hcomp : MemLp (fun p ↦ F (K p)) 2 (γ[ι].prod γ[ι]) :=
          (Lp.memLp F).comp_measurePreserving hK
        have hint : Integrable (fun p ↦ F (K p)) (γ[ι].prod γ[ι]) :=
          hcomp.integrable one_le_two
        have hFsq : Integrable (fun p ↦ F (K p) ^ 2) (γ[ι].prod γ[ι]) := hcomp.integrable_sq
        have hae : ∀ᵐ x ∂γ[ι], (∫ y, F (K (x, y)) ∂γ[ι]) ^ 2 ≤ ∫ y, F (K (x, y)) ^ 2 ∂γ[ι] := by
          filter_upwards [hint.prod_right_ae, hFsq.prod_right_ae] with x hx hx2
          exact sq_integral_le_integral_sq hx hx2
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        have hlhs : ∫ x, ‖((memLp_kernelSection hK F).toLp _) x‖ ^ 2 ∂γ[ι] =
            ∫ x, (∫ y, F (K (x, y)) ∂γ[ι]) ^ 2 ∂γ[ι] := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_kernelSection hK F).coeFn_toLp] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
        have hrhs : ∫ x, ‖F x‖ ^ 2 ∂γ[ι] = ∫ x, ∫ y, F (K (x, y)) ^ 2 ∂γ[ι] ∂γ[ι] := by
          have hnorm : (fun x : ι → ℝ ↦ ‖F x‖ ^ 2) = fun x ↦ F x ^ 2 := by
            ext x; rw [Real.norm_eq_abs, sq_abs]
          rw [hnorm]
          nth_rw 1 [← hK.map_eq]
          rw [integral_map hK.measurable.aemeasurable
              (by rw [hK.map_eq]; exact (Lp.memLp F).integrable_sq.aestronglyMeasurable),
            integral_prod _ hFsq]
        rw [hlhs, hrhs]
        exact integral_mono_ae ((memLp_kernelSection hK F).integrable_sq)
          hFsq.integral_prod_left hae
      change ‖(memLp_kernelSection hK F).toLp _‖ ≤ ‖F‖
      nlinarith [norm_nonneg ((memLp_kernelSection hK F).toLp _), norm_nonneg F]

private lemma kernelOp_coeFn {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι])
    (F : Lp ℝ 2 γ[ι]) :
    ⇑(kernelOp K hK F) =ᵐ[γ[ι]] fun x : ι → ℝ ↦ ∫ y : ι → ℝ, F (K (x, y)) ∂γ[ι] := by
  change ⇑((memLp_kernelSection hK F).toLp _) =ᵐ[γ[ι]] _
  exact (memLp_kernelSection hK F).coeFn_toLp

private lemma inner_kernelOp {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι])
    (H F : Lp ℝ 2 γ[ι]) :
    inner ℝ H (kernelOp K hK F) = ∫ p : (ι → ℝ) × (ι → ℝ), H p.1 * F (K p) ∂(γ[ι].prod γ[ι]) := by
  have hH : MemLp (fun p : (ι → ℝ) × (ι → ℝ) ↦ H p.1) 2 (γ[ι].prod γ[ι]) :=
    (Lp.memLp H).comp_measurePreserving measurePreserving_fst
  have hF : MemLp (fun p : (ι → ℝ) × (ι → ℝ) ↦ F (K p)) 2 (γ[ι].prod γ[ι]) :=
    (Lp.memLp F).comp_measurePreserving hK
  have hprod_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ H p.1 * F (K p)) (γ[ι].prod γ[ι]) :=
    hH.integrable_mul hF
  have hF_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ F (K p)) (γ[ι].prod γ[ι]) :=
    hF.integrable one_le_two
  rw [MeasureTheory.L2.inner_def]
  have hcoe : ∫ x, inner ℝ (H x) (kernelOp K hK F x) ∂γ[ι] =
      ∫ x, H x * ∫ y, F (K (x, y)) ∂γ[ι] ∂γ[ι] := by
    refine integral_congr_ae ?_
    filter_upwards [kernelOp_coeFn hK F] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [hcoe, integral_prod _ hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [hF_int.prod_right_ae] with x _
  rw [integral_const_mul]

private lemma inner_kernelOp_basis {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι])
    (m n : ι → ℕ) :
    inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι m)
      (kernelOp K hK (TauCeti.gaussianHermitePiBasis ℝ ι n)) =
      ∫ p : (ι → ℝ) × (ι → ℝ), hermitePiFun m p.1 * hermitePiFun n (K p) ∂(γ[ι].prod γ[ι]) := by
  rw [inner_kernelOp]
  refine integral_congr_ae ?_
  have hm := (measurePreserving_fst (μ := γ[ι]) (ν := γ[ι])).quasiMeasurePreserving.ae_eq_comp
    (coeFn_gaussianHermitePiBasis_eq_hermitePiFun m)
  have hn := hK.quasiMeasurePreserving.ae_eq_comp
    (coeFn_gaussianHermitePiBasis_eq_hermitePiFun n)
  filter_upwards [hm, hn] with p hmp hnp
  dsimp only [Function.comp_apply] at hmp hnp
  rw [hmp, hnp]

private lemma clm_eq_of_forall_inner_basis {ι : Type*} [Fintype ι]
    {T₁ T₂ : Lp ℝ 2 γ[ι] →L[ℝ] Lp ℝ 2 γ[ι]}
    (h : ∀ m n : ι → ℕ,
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι m)
        (T₁ (TauCeti.gaussianHermitePiBasis ℝ ι n)) =
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι m)
        (T₂ (TauCeti.gaussianHermitePiBasis ℝ ι n))) :
    T₁ = T₂ := by
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  have hbasis : ∀ n : ι → ℕ, T₁ (b n) = T₂ (b n) := fun n ↦ by
    apply b.repr.injective
    ext m
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact h m n
  refine ContinuousLinearMap.ext fun F ↦ ?_
  have h1 : HasSum (fun n ↦ b.repr F n • T₂ (b n)) (T₁ F) :=
    ((b.hasSum_repr F).mapL T₁).congr_fun fun n ↦ by
      dsimp only [Function.comp_apply]; rw [map_smul, hbasis n]
  have h2 : HasSum (fun n ↦ b.repr F n • T₂ (b n)) (T₂ F) :=
    ((b.hasSum_repr F).mapL T₂).congr_fun fun n ↦ by
      dsimp only [Function.comp_apply]; rw [map_smul]
  exact h1.unique h2

private lemma integral_mul_kernelOp_eq {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι])
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    ∫ p : (ι → ℝ) × (ι → ℝ), φ p.1 * φ (K p) ∂(γ[ι].prod γ[ι]) =
      inner ℝ (hφ.toLp φ) (kernelOp K hK (hφ.toLp φ)) := by
  rw [inner_kernelOp]
  refine integral_congr_ae ?_
  have h1 := (measurePreserving_fst (μ := γ[ι]) (ν := γ[ι])).quasiMeasurePreserving.ae_eq_comp
    hφ.coeFn_toLp
  have h2 := hK.quasiMeasurePreserving.ae_eq_comp hφ.coeFn_toLp
  filter_upwards [h1, h2] with p hp1 hp2
  dsimp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2]

/-- **Continuous perturbation Hermite semigroup identity**: for `t ≥ 0` and `φ ∈ L²(γ^ι)`,
$$\int \varphi(x)\,\varphi(e^{-t} x + \sqrt{1 - e^{-2t}} y)\,
  d(\gamma^\iota \otimes \gamma^\iota)(x, y)
  = \sum_{n \in \mathbb{N}^\iota} e^{-(\sum_{e \in \iota} n_e) t}\,\hat{\varphi}(n)^2.$$ -/
theorem integral_mul_contPerturb_eq_tsum {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 *
          φ (fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)
        ∂(γ[ι].prod γ[ι]) =
      ∑' n : ι → ℕ, Real.exp (-(∑ e : ι, n e : ℝ) * t) * hermiteCoeff φ n ^ 2 := by
  let K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) :=
    fun p e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e
  have hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι] := measurePreserving_contPerturb ht
  let tNN : ℝ≥0 := ⟨t, ht⟩
  have hop_eq : kernelOp K hK = spectralOUSemigroup ι tNN := by
    refine clm_eq_of_forall_inner_basis fun m n ↦ ?_
    rw [inner_kernelOp_basis, spectralOUSemigroup_gaussianHermitePiBasis, inner_smul_right,
      orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ ι).orthonormal m n]
    let eArrow := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
    have hmp_arrow : MeasurePreserving eArrow
        (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
        (γ[ι].prod γ[ι]) :=
      measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ ↦ gaussianReal 0 1)
        (fun _ ↦ gaussianReal 0 1)
    have hprod_eq :
        ∫ p : (ι → ℝ) × (ι → ℝ), hermitePiFun m p.1 * hermitePiFun n (K p) ∂(γ[ι].prod γ[ι]) =
          ∏ e : ι, ∫ q : ℝ × ℝ,
            (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
              (aeval (Real.exp (-t) * q.1 + Real.sqrt (1 - Real.exp (-2 * t)) * q.2)
                (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ))
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hmp_arrow.integral_comp']
      have hrew :
          (fun z : ι → ℝ × ℝ ↦ hermitePiFun m (eArrow z).1 * hermitePiFun n (K (eArrow z))) =
          fun z : ι → ℝ × ℝ ↦ ∏ e : ι,
            (aeval (z e).1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
              (aeval (Real.exp (-t) * (z e).1 +
                  Real.sqrt (1 - Real.exp (-2 * t)) * (z e).2)
                (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ)) := by
        ext z
        simp only [hermitePiFun_apply, K]
        rw [← Finset.prod_mul_distrib]
        rfl
      rw [hrew, integral_fintype_prod_eq_prod
        (f := fun (e : ι) (q : ℝ × ℝ) ↦
          (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
            (aeval (Real.exp (-t) * q.1 + Real.sqrt (1 - Real.exp (-2 * t)) * q.2)
              (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ)))]
    have h1d : ∀ e : ι,
        (∫ q : ℝ × ℝ,
            (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
              (aeval (Real.exp (-t) * q.1 + Real.sqrt (1 - Real.exp (-2 * t)) * q.2)
                (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ))
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
          if m e = n e then Real.exp (-t) ^ n e else 0 := fun e ↦ by
      have hrew : (fun q : ℝ × ℝ ↦
            (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
              (aeval (Real.exp (-t) * q.1 + Real.sqrt (1 - Real.exp (-2 * t)) * q.2)
                (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ))) =
          fun q : ℝ × ℝ ↦
            (Real.sqrt ((m e).factorial : ℝ) * Real.sqrt ((n e).factorial : ℝ))⁻¹ *
              (aeval q.1 (hermite (m e)) *
                aeval (Real.exp (-t) * q.1 + Real.sqrt (1 - Real.exp (-t) ^ 2) * q.2)
                  (hermite (n e))) := by
        ext q
        have hexp2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hexp2]; ring
      rw [hrew, integral_const_mul,
        integral_hermite_mul_correlated_gaussianReal (ρ := Real.exp (-t))
          ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith)⟩ (m e) (n e)]
      split_ifs with hmn
      · rw [hmn, Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n e))), one_mul]
      · rw [mul_zero]
    rw [hprod_eq]
    simp_rw [h1d]
    split_ifs with hmn
    · subst hmn
      have hdeg : (multiIndexDeg m : ℝ) = ∑ e : ι, (m e : ℝ) := by
        rw [multiIndexDeg_apply]; push_cast; rfl
      rw [show (tNN : ℝ) = t from rfl, hdeg, ← Finset.sum_neg_distrib, Finset.sum_mul,
        Real.exp_sum, mul_one]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [ite_eq_left rfl, ← Real.exp_nat_mul]; congr 1; ring
    · rw [mul_zero]
      have hne : ∃ e : ι, m e ≠ n e := by
        by_contra hall; push Not at hall; exact hmn (funext hall)
      obtain ⟨e₀, he₀⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (ite_eq_right he₀)
  rw [integral_mul_kernelOp_eq hK hφ, hop_eq,
    ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr.inner_map_map, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, gaussianHermitePiBasis_repr_spectralOUSemigroup,
    ← hermiteCoeff_eq_repr hφ n, multiIndexDeg_apply, show (tNN : ℝ) = t from rfl]
  push_cast
  ring

private noncomputable def discDiagOp {ι : Type*} [Fintype ι] (b : ι → Bool) :
    Lp ℝ 2 γ[ι] →L[ℝ] Lp ℝ 2 γ[ι] :=
  let m : (ι → ℕ) → ℝ := fun n ↦ if ∀ e, 0 < n e → b e = true then 1 else 0
  have hm_le : ∀ n, |m n| ≤ 1 := fun n ↦ by
    dsimp only [m]; split_ifs <;> norm_num
  let mulCLM : ℓ²(ι → ℕ, ℝ) →L[ℝ] ℓ²(ι → ℕ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun n ↦ m n * f n, (lp.memℓp f).mono' fun n ↦ by
          change ‖m n * f n‖ ≤ ‖f n‖; rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hm_le n) (norm_nonneg _)).trans_eq (one_mul _)⟩
        map_add' := fun f g ↦ by ext n; exact mul_add (m n) (f n) (g n)
        map_smul' := fun c f ↦ by ext n; simp [mul_left_comm] }
      1 fun f ↦ by
        rw [one_mul]; refine lp.norm_mono two_ne_zero fun n ↦ ?_
        change ‖m n * f n‖ ≤ ‖f n‖; rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hm_le n) (norm_nonneg _)).trans_eq (one_mul _)
  (TauCeti.gaussianHermitePiBasis ℝ ι).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mulCLM.comp
      (TauCeti.gaussianHermitePiBasis ℝ ι).repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma repr_discDiagOp {ι : Type*} [Fintype ι] (b : ι → Bool)
    (F : Lp ℝ 2 γ[ι]) (n : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (discDiagOp b F) n =
      (if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) *
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F n := by
  let basis := TauCeti.gaussianHermitePiBasis ℝ ι
  have hsymm : ∀ g : ℓ²(ι → ℕ, ℝ),
      basis.repr (basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap g) = g :=
    fun g ↦ basis.repr.apply_symm_apply g
  dsimp only [discDiagOp, ContinuousLinearMap.comp_apply]
  rw [hsymm]
  rfl

/-- **Discrete perturbation Hermite semigroup identity**: for `t ≥ 0` and `φ ∈ L²(γ^ι)`,
averaging over coordinatewise Bernoulli resampling with retention probability `e^{-t}` yields
$$\mathbb{E}_b \int \varphi(x)\,\varphi(x_b, y_{b^c})\,d(\gamma^\iota \otimes \gamma^\iota)(x, y)
  = \sum_{n \in \mathbb{N}^\iota} e^{-|\{e : n_e > 0\}| t}\,\hat{\varphi}(n)^2.$$ -/
theorem integral_mul_discPerturb_eq_tsum {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    ∫ b : ι → Bool, ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 * φ (fun e ↦ if b e then p.1 e else p.2 e) ∂(γ[ι].prod γ[ι])
        ∂(bernoulliHomMeasure ι
          ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩) =
      ∑' n : ι → ℕ,
        Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * t) *
          hermiteCoeff φ n ^ 2 := by
  classical
  let pBer : unitInterval :=
    ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hpt : ∀ b : ι → Bool,
      (∫ p : (ι → ℝ) × (ι → ℝ),
          φ p.1 * φ (fun e ↦ if b e then p.1 e else p.2 e) ∂(γ[ι].prod γ[ι])) =
        ∑' n : ι → ℕ,
          (if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) * hermiteCoeff φ n ^ 2 := by
    intro b
    let K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun p e ↦ if b e then p.1 e else p.2 e
    have hK : MeasurePreserving K (γ[ι].prod γ[ι]) γ[ι] := measurePreserving_discPerturb b
    have hop_eq : kernelOp K hK = discDiagOp b := by
      refine clm_eq_of_forall_inner_basis fun m n ↦ ?_
      rw [inner_kernelOp_basis, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply,
        repr_discDiagOp, (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply,
        orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ ι).orthonormal m n]
      let eArrow := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
      have hmp_arrow : MeasurePreserving eArrow
          (Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
          (γ[ι].prod γ[ι]) :=
        measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ ↦ gaussianReal 0 1)
          (fun _ ↦ gaussianReal 0 1)
      have hprod_eq :
          ∫ p : (ι → ℝ) × (ι → ℝ), hermitePiFun m p.1 * hermitePiFun n (K p) ∂(γ[ι].prod γ[ι]) =
            ∏ e : ι, ∫ q : ℝ × ℝ,
              (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
                (aeval (if b e then q.1 else q.2) (hermite (n e)) /
                  Real.sqrt ((n e).factorial : ℝ))
              ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [← hmp_arrow.integral_comp']
        have hrew : (fun z : ι → ℝ × ℝ ↦
              hermitePiFun m (eArrow z).1 * hermitePiFun n (K (eArrow z))) =
            fun z : ι → ℝ × ℝ ↦ ∏ e : ι,
              (aeval (z e).1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
                (aeval (if b e then (z e).1 else (z e).2) (hermite (n e)) /
                  Real.sqrt ((n e).factorial : ℝ)) := by
          ext z
          simp only [hermitePiFun_apply, K]
          rw [← Finset.prod_mul_distrib]
          rfl
        rw [hrew, integral_fintype_prod_eq_prod
          (f := fun (e : ι) (q : ℝ × ℝ) ↦
            (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
              (aeval (if b e then q.1 else q.2) (hermite (n e)) /
                Real.sqrt ((n e).factorial : ℝ)))]
      have h1d : ∀ e : ι,
          (∫ q : ℝ × ℝ,
              (aeval q.1 (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
                (aeval (if b e then q.1 else q.2) (hermite (n e)) /
                  Real.sqrt ((n e).factorial : ℝ))
              ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
            if m e = n e ∧ (0 < n e → b e = true) then 1 else 0 := fun e ↦ by
        cases hbe : b e
        · simp only [Bool.false_eq_true, ↓reduceIte, imp_false, not_lt, Nat.le_zero]
          rw [integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
            (f := fun x : ℝ ↦ aeval x (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ))
            (g := fun y : ℝ ↦ aeval y (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ))]
          have h0 : ∀ k : ℕ,
              (∫ x : ℝ, aeval x (hermite k) / Real.sqrt (k.factorial : ℝ) ∂(gaussianReal 0 1)) =
                if k = 0 then 1 else 0 := fun k ↦ by
            have hk := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 k
            simp only [hermite_zero, map_one, one_mul] at hk
            rw [integral_div, hk]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp [hk0, Ne.symm hk0]
          rw [h0 (m e), h0 (n e)]
          rcases eq_or_ne (n e) 0 with hn0 | hn0
          · rcases eq_or_ne (m e) 0 with hm0 | hm0 <;> simp [hm0, hn0]
          · simp [hn0]
        · simp only [↓reduceIte, implies_true, and_true]
          have hmp_fst : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
              ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
            measurePreserving_fst
          rw [← integral_map (f := fun x : ℝ ↦
              (aeval x (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
                (aeval x (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ)))
              hmp_fst.measurable.aemeasurable (by rw [hmp_fst.map_eq]; fun_prop),
            hmp_fst.map_eq]
          have hmul : (fun x : ℝ ↦
                (aeval x (hermite (m e)) / Real.sqrt ((m e).factorial : ℝ)) *
                  (aeval x (hermite (n e)) / Real.sqrt ((n e).factorial : ℝ))) =
              fun x : ℝ ↦
                (Real.sqrt ((m e).factorial : ℝ) * Real.sqrt ((n e).factorial : ℝ))⁻¹ *
                  (aeval x (hermite (m e)) * aeval x (hermite (n e))) := by
            ext x; ring
          rw [hmul, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
          split_ifs with hmn
          · rw [hmn, Real.mul_self_sqrt (Nat.cast_nonneg _),
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n e)))]
          · rw [mul_zero]
      rw [hprod_eq]
      simp_rw [h1d]
      by_cases hb : ∀ e, 0 < m e → b e = true
      · rw [ite_eq_left hb, one_mul]
        split_ifs with hmn
        · subst hmn
          exact Finset.prod_eq_one fun e _ ↦ ite_eq_left ⟨rfl, hb e⟩
        · have hne : ∃ e : ι, m e ≠ n e := by
            by_contra hall; push Not at hall; exact hmn (funext hall)
          obtain ⟨e₀, he₀⟩ := hne
          exact Finset.prod_eq_zero (Finset.mem_univ e₀) (ite_eq_right fun h ↦ he₀ h.1)
      · rw [ite_eq_right hb, zero_mul]
        push Not at hb
        obtain ⟨e₀, he₀_pos, he₀_false⟩ := hb
        exact Finset.prod_eq_zero (Finset.mem_univ e₀)
          (ite_eq_right fun h ↦ he₀_false (h.2 (h.1 ▸ he₀_pos)))
    rw [integral_mul_kernelOp_eq hK hφ, hop_eq,
      ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, repr_discDiagOp, ← hermiteCoeff_eq_repr hφ n]
    ring
  simp_rw [hpt]
  let w : (ι → Bool) → ℝ := fun b ↦ ∏ e : ι, if b e then (pBer : ℝ) else 1 - (pBer : ℝ)
  have hw_nn : ∀ b : ι → Bool, 0 ≤ w b := fun b ↦
    Finset.prod_nonneg fun e _ ↦ by
      cases b e
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact sub_nonneg.mpr pBer.2.2
      · simp only [↓reduceIte]; exact pBer.2.1
  have hsum_b : ∀ b : ι → Bool,
      Summable (fun n : ι → ℕ ↦
        w b * ((if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) * hermiteCoeff φ n ^ 2)) :=
    fun b ↦ ((summable_hermiteCoeff_sq hφ).mul_left (w b)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hw_nn b) (mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)))
      (fun n ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hw_nn b)
        split_ifs
        · simp
        · rw [zero_mul]; exact sq_nonneg _)
  have hswap :
      (∑ b : ι → Bool, ∑' n : ι → ℕ,
          w b * ((if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) * hermiteCoeff φ n ^ 2)) =
        ∑' n : ι → ℕ, ∑ b : ι → Bool,
          w b * ((if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) * hermiteCoeff φ n ^ 2) :=
    (hasSum_sum fun b _ ↦ (hsum_b b).hasSum).tsum_eq.symm
  rw [show (bernoulliHomMeasure ι
        ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩) =
      bernoulliHomMeasure ι pBer from rfl,
    bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
  change (∑ b : ι → Bool, w b * ∑' n : ι → ℕ,
      (if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) * hermiteCoeff φ n ^ 2) = _
  simp_rw [← tsum_mul_left]
  rw [hswap]
  refine tsum_congr fun n ↦ ?_
  have hfactor : (∑ b : ι → Bool,
        w b * ((if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) * hermiteCoeff φ n ^ 2)) =
      (∑ b : ι → Bool, w b * (if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0)) *
        hermiteCoeff φ n ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hfactor]
  congr 1
  have hint_b : (∑ b : ι → Bool, w b * (if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0)) =
      ∫ b : ι → Bool, (if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0)
        ∂(bernoulliHomMeasure ι pBer) := by
    rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
  rw [hint_b, bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  have hprod_ind : (fun b : ι → Bool ↦ if ∀ e, 0 < n e → b e = true then (1 : ℝ) else 0) =
      fun b : ι → Bool ↦ ∏ e : ι, if 0 < n e then (if b e then (1 : ℝ) else 0) else 1 := by
    ext b
    by_cases hb : ∀ e, 0 < n e → b e = true
    · rw [ite_eq_left hb]
      refine (Finset.prod_eq_one fun e _ ↦ ?_).symm
      by_cases he : 0 < n e
      · simp [he, hb e he]
      · simp [he]
    · rw [ite_eq_right hb]
      push Not at hb
      obtain ⟨e₀, he₀_pos, he₀_false⟩ := hb
      refine (Finset.prod_eq_zero (Finset.mem_univ e₀) ?_).symm
      simp [he₀_pos, he₀_false]
  rw [hprod_ind, integral_fintype_prod_eq_prod
    (f := fun (e : ι) (x : Bool) ↦ if 0 < n e then (if x then (1 : ℝ) else 0) else 1)]
  have h1d_ber : ∀ e : ι,
      (∫ x : Bool, (if 0 < n e then (if x then (1 : ℝ) else 0) else 1)
          ∂(bernoulliMeasure true false pBer)) =
        if 0 < n e then Real.exp (-t) else 1 := fun e ↦ by
    rw [integral_bernoulliMeasure]
    by_cases he : 0 < n e <;> simp [he, pBer]
  simp_rw [h1d_ber, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    ← Real.exp_nat_mul]
  congr 1; ring

/-- Nonnegativity of the continuous-perturbation covariance for `t ≥ 0` and `φ ∈ L²(γ^ι)`. -/
theorem integral_mul_contPerturb_nonneg {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 *
          φ (fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)
        ∂(γ[ι].prod γ[ι]) := by
  rw [integral_mul_contPerturb_eq_tsum ht hφ]
  exact tsum_nonneg fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Monotonicity (antitonicity in perturbation time `0 ≤ s ≤ t`) of the continuous-perturbation
covariance for `φ ∈ L²(γ^ι)`. -/
theorem integral_mul_contPerturb_mono {ι : Type*} [Fintype ι] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    (∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 *
          φ (fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)
        ∂(γ[ι].prod γ[ι])) ≤
      ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 *
          φ (fun e ↦ Real.exp (-s) * p.1 e + Real.sqrt (1 - Real.exp (-2 * s)) * p.2 e)
        ∂(γ[ι].prod γ[ι]) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [integral_mul_contPerturb_eq_tsum ht hφ, integral_mul_contPerturb_eq_tsum hs hφ]
  have hsumm : ∀ u : ℝ, 0 ≤ u →
      Summable (fun n : ι → ℕ ↦ Real.exp (-(∑ e : ι, n e : ℝ) * u) * hermiteCoeff φ n ^ 2) :=
    fun u hu ↦ (summable_hermiteCoeff_sq hφ).of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (fun n ↦ by
        have hexp : Real.exp (-(∑ e : ι, n e : ℝ) * u) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hnn : 0 ≤ (∑ e : ι, (n e : ℝ)) * u :=
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hu
          linarith
        exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (one_mul _))
  refine (hsumm t ht).tsum_le_tsum (fun n ↦ ?_) (hsumm s hs)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hdeg : 0 ≤ (∑ e : ι, (n e : ℝ)) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  nlinarith

/-- Nonnegativity of the discrete-perturbation covariance for `t ≥ 0` and `φ ∈ L²(γ^ι)`. -/
theorem integral_mul_discPerturb_nonneg {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    0 ≤ ∫ b : ι → Bool, ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 * φ (fun e ↦ if b e then p.1 e else p.2 e) ∂(γ[ι].prod γ[ι])
        ∂(bernoulliHomMeasure ι
          ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩) := by
  rw [integral_mul_discPerturb_eq_tsum ht hφ]
  exact tsum_nonneg fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Monotonicity (antitonicity in perturbation time `0 ≤ s ≤ t`) of the discrete-perturbation
covariance for `φ ∈ L²(γ^ι)`. -/
theorem integral_mul_discPerturb_mono {ι : Type*} [Fintype ι] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    (∫ b : ι → Bool, ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 * φ (fun e ↦ if b e then p.1 e else p.2 e) ∂(γ[ι].prod γ[ι])
        ∂(bernoulliHomMeasure ι
          ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩)) ≤
      ∫ b : ι → Bool, ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 * φ (fun e ↦ if b e then p.1 e else p.2 e) ∂(γ[ι].prod γ[ι])
        ∂(bernoulliHomMeasure ι
          ⟨Real.exp (-s), (Real.exp_pos (-s)).le, Real.exp_le_one_iff.mpr (by linarith)⟩) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [integral_mul_discPerturb_eq_tsum ht hφ, integral_mul_discPerturb_eq_tsum hs hφ]
  have hsumm : ∀ u : ℝ, 0 ≤ u →
      Summable (fun n : ι → ℕ ↦
        Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * u) *
          hermiteCoeff φ n ^ 2) :=
    fun u hu ↦ (summable_hermiteCoeff_sq hφ).of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (fun n ↦ by
        have hexp : Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * u) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hnn : 0 ≤ ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * u :=
            mul_nonneg (Nat.cast_nonneg _) hu
          linarith
        exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (one_mul _))
  refine (hsumm t ht).tsum_le_tsum (fun n ↦ ?_) (hsumm s hs)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hcard : 0 ≤ ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) := Nat.cast_nonneg _
  nlinarith

end SemigroupMain

/-! ### 3. Symmetric Ornstein–Uhlenbeck Reparametrization and Hölder Log-Convexity -/

section SymmetricPerturbation

/-- Symmetric Ornstein–Uhlenbeck perturbation
$J^1(t)_e = e^{-t/2} J_e + \sqrt{1 - e^{-t}} (J_1)_e$. -/
def symmPerturb {ι : Type*} (t : ℝ) (J J₁ : ι → ℝ) (e : ι) : ℝ :=
  Real.exp (-t / 2) * J e + Real.sqrt (1 - Real.exp (-t)) * J₁ e

/-- Definitional expansion of `symmPerturb`. -/
lemma symmPerturb_def {ι : Type*} (t : ℝ) (J J₁ : ι → ℝ) :
    symmPerturb t J J₁ = fun e ↦ Real.exp (-t / 2) * J e + Real.sqrt (1 - Real.exp (-t)) * J₁ e :=
  rfl

/-- Pointwise evaluation of `symmPerturb`. -/
@[simp, grind =]
lemma symmPerturb_apply {ι : Type*} (t : ℝ) (J J₁ : ι → ℝ) (e : ι) :
    symmPerturb t J J₁ e = Real.exp (-t / 2) * J e + Real.sqrt (1 - Real.exp (-t)) * J₁ e := rfl

/-- At `t = 0`, `symmPerturb 0 J J₁` equals `J`. -/
@[simp]
lemma symmPerturb_zero {ι : Type*} (J J₁ : ι → ℝ) :
    symmPerturb 0 J J₁ = J := by
  ext e; simp

private lemma charFunDual_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StrongDual ℝ (ι → ℝ)) :
    charFunDual γ[ι] M =
      Complex.exp (-((∑ e : ι, M (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunDual_pi]
  have hfac : ∀ e : ι,
      charFunDual (gaussianReal 0 1) (M.comp (.single ℝ (fun _ : ι ↦ ℝ) e)) =
        Complex.exp (-((M (Pi.single e 1) : ℂ) ^ 2) / 2) := fun e ↦ by
    rw [charFunDual_apply]
    have hlin : ∀ x : ℝ, (M.comp (.single ℝ (fun _ : ι ↦ ℝ) e)) x = M (Pi.single e 1) * x :=
      fun x ↦ by
        have hx : x = x • (1 : ℝ) := by simp
        conv_lhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
        rfl
    have hcexp : (fun x : ℝ ↦
          Complex.exp (↑((M.comp (.single ℝ (fun _ : ι ↦ ℝ) e)) x) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (↑(M (Pi.single e 1)) * ↑x * Complex.I) := by
      ext x; rw [hlin]; push_cast; ring_nf
    rw [hcexp, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    rw [← neg_div]
  simp_rw [hfac, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  push_cast
  rfl

/-- For `t ≥ 0`, the symmetric Ornstein–Uhlenbeck pair `(J¹(t), J²(t))` under
`γ[ι].prod (γ[ι].prod γ[ι])` has the same joint law as `(J, e^{-t} J + √(1 - e^{-2t}) J')` under
`γ[ι].prod γ[ι]`. -/
theorem hasLaw_pair_symmPerturb {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    HasLaw
      (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦
        (symmPerturb t q.1 q.2.1, symmPerturb t q.1 q.2.2))
      ((γ[ι].prod γ[ι]).map (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (p.1, fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)))
      (γ[ι].prod (γ[ι].prod γ[ι])) := by
  classical
  let Φ₁ : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) :=
    fun q ↦ (symmPerturb t q.1 q.2.1, symmPerturb t q.1 q.2.2)
  let Φ₂ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) :=
    fun p ↦ (p.1, fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)
  have hΦ₁ : Measurable Φ₁ := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun e ↦ ?_) (measurable_pi_iff.mpr fun e ↦ ?_)
    · simp only [symmPerturb_apply]
      exact ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd) |>.const_mul _)
    · simp only [symmPerturb_apply]
      exact ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd) |>.const_mul _)
  have hΦ₂ : Measurable Φ₂ := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun e ↦ ?_)
    exact ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
      ((measurable_pi_apply e).comp measurable_snd |>.const_mul _)
  refine ⟨hΦ₁.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_apply, integral_map hΦ₁.aemeasurable (by fun_prop),
    charFunDual_apply, integral_map hΦ₂.aemeasurable (by fun_prop)]
  let L₁ : StrongDual ℝ (ι → ℝ) := L.comp (.inl ℝ (ι → ℝ) (ι → ℝ))
  let L₂ : StrongDual ℝ (ι → ℝ) := L.comp (.inr ℝ (ι → ℝ) (ι → ℝ))
  set α : ℝ := Real.exp (-t / 2)
  set β : ℝ := Real.sqrt (1 - Real.exp (-t))
  set ρ : ℝ := Real.exp (-t)
  set σ : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hL_split : ∀ u v : ι → ℝ, L (u, v) = L₁ u + L₂ v := fun u v ↦ by
    have huv : ((u, v) : (ι → ℝ) × (ι → ℝ)) =
        ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ) u +
          ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ) v := by
      ext <;> simp
    rw [huv, map_add]; rfl
  have hsymm_lin : ∀ a b : ι → ℝ, symmPerturb t a b = α • a + β • b := fun a b ↦ by
    ext e; simp [symmPerturb_apply, α, β]
  have hLΦ₁ : ∀ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
      L (Φ₁ q) = (α • (L₁ + L₂)) q.1 + ((β • L₁) q.2.1 + (β • L₂) q.2.2) := fun q ↦ by
    dsimp only [Φ₁]
    rw [hL_split, hsymm_lin, hsymm_lin, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hLΦ₂ : ∀ p : (ι → ℝ) × (ι → ℝ),
      L (Φ₂ p) = (L₁ + ρ • L₂) p.1 + (σ • L₂) p.2 := fun p ↦ by
    dsimp only [Φ₂]
    rw [hL_split, show (fun e ↦ ρ * p.1 e + σ * p.2 e) = ρ • p.1 + σ • p.2 from
        funext fun _ ↦ rfl,
      map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hlhs_exp : (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦
        Complex.exp (↑(L (Φ₁ q)) * Complex.I)) =
      fun q ↦ Complex.exp (↑((α • (L₁ + L₂)) q.1) * Complex.I) *
        (Complex.exp (↑((β • L₁) q.2.1) * Complex.I) *
          Complex.exp (↑((β • L₂) q.2.2) * Complex.I)) := by
    ext q
    rw [hLΦ₁, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hrhs_exp : (fun p : (ι → ℝ) × (ι → ℝ) ↦
        Complex.exp (↑(L (Φ₂ p)) * Complex.I)) =
      fun p ↦ Complex.exp (↑((L₁ + ρ • L₂) p.1) * Complex.I) *
        Complex.exp (↑((σ • L₂) p.2) * Complex.I) := by
    ext p
    rw [hLΦ₂, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hlhs_exp,
    integral_prod_mul (μ := γ[ι]) (ν := γ[ι].prod γ[ι])
      (f := fun x : ι → ℝ ↦ Complex.exp (↑((α • (L₁ + L₂)) x) * Complex.I))
      (g := fun r : (ι → ℝ) × (ι → ℝ) ↦
        Complex.exp (↑((β • L₁) r.1) * Complex.I) *
          Complex.exp (↑((β • L₂) r.2) * Complex.I)),
    integral_prod_mul (μ := γ[ι]) (ν := γ[ι])
      (f := fun x : ι → ℝ ↦ Complex.exp (↑((β • L₁) x) * Complex.I))
      (g := fun y : ι → ℝ ↦ Complex.exp (↑((β • L₂) y) * Complex.I)),
    hrhs_exp,
    integral_prod_mul (μ := γ[ι]) (ν := γ[ι])
      (f := fun x : ι → ℝ ↦ Complex.exp (↑((L₁ + ρ • L₂) x) * Complex.I))
      (g := fun y : ι → ℝ ↦ Complex.exp (↑((σ • L₂) y) * Complex.I))]
  simp only [← charFunDual_apply, charFunDual_pi_gaussianReal, ← Complex.exp_add]
  congr 1
  have hα2 : α ^ 2 = ρ := by
    dsimp only [α, ρ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h1 : 0 ≤ 1 - Real.exp (-t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    dsimp only [β]; rw [Real.sq_sqrt h1, hα2]; ring
  have hρ2 : ρ ^ 2 = Real.exp (-2 * t) := by
    dsimp only [ρ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hρσ : ρ ^ 2 + σ ^ 2 = 1 := by
    have h2 : 0 ≤ 1 - Real.exp (-2 * t) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    dsimp only [σ]; rw [Real.sq_sqrt h2, hρ2]; ring
  have hsum_eq :
      (∑ e : ι, (α • (L₁ + L₂)) (Pi.single e 1) ^ 2) +
          ((∑ e : ι, (β • L₁) (Pi.single e 1) ^ 2) +
            ∑ e : ι, (β • L₂) (Pi.single e 1) ^ 2) =
        (∑ e : ι, (L₁ + ρ • L₂) (Pi.single e 1) ^ 2) +
          ∑ e : ι, (σ • L₂) (Pi.single e 1) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [smul_apply, add_apply, smul_eq_mul]
    set c₁ : ℝ := L₁ (Pi.single e 1)
    set c₂ : ℝ := L₂ (Pi.single e 1)
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * hαβ + (2 * c₁ * c₂) * hα2 - c₂ ^ 2 * hρσ
  rw [show (-((∑ e : ι, (α • (L₁ + L₂)) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 +
        (-((∑ e : ι, (β • L₁) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 +
          -((∑ e : ι, (β • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2)) =
      -(((∑ e : ι, (α • (L₁ + L₂)) (Pi.single e 1) ^ 2) +
          ((∑ e : ι, (β • L₁) (Pi.single e 1) ^ 2) +
            ∑ e : ι, (β • L₂) (Pi.single e 1) ^ 2) : ℝ) : ℂ) / 2 by push_cast; ring,
    show (-((∑ e : ι, (L₁ + ρ • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 +
        -((∑ e : ι, (σ • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2) =
      -(((∑ e : ι, (L₁ + ρ • L₂) (Pi.single e 1) ^ 2) +
          ∑ e : ι, (σ • L₂) (Pi.single e 1) ^ 2 : ℝ) : ℂ) / 2 by push_cast; ring,
    hsum_eq]

/-- Equivalence between symmetric Ornstein–Uhlenbeck perturbation covariance and continuous
perturbation covariance for `t ≥ 0` and `φ ∈ L²(γ^ι)`. -/
theorem integral_mul_symmPerturb_eq_contPerturb {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    (∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        φ (symmPerturb t q.1 q.2.1) * φ (symmPerturb t q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) =
      ∫ p : (ι → ℝ) × (ι → ℝ),
        φ p.1 *
          φ (fun e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e)
        ∂(γ[ι].prod γ[ι]) := by
  let K : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) :=
    fun p e ↦ Real.exp (-t) * p.1 e + Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e
  let T : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun p ↦ (p.1, K p)
  have hT_meas : Measurable T :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun e ↦
      ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
        ((measurable_pi_apply e).comp measurable_snd |>.const_mul _))
  let μPair : Measure ((ι → ℝ) × (ι → ℝ)) := (γ[ι].prod γ[ι]).map T
  have hqmp1 : QuasiMeasurePreserving Prod.fst μPair γ[ι] := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [Measure.map_map measurable_fst hT_meas, show Prod.fst ∘ T = Prod.fst from rfl,
      measurePreserving_fst.map_eq]
  have hqmp2 : QuasiMeasurePreserving Prod.snd μPair γ[ι] := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [Measure.map_map measurable_snd hT_meas, show Prod.snd ∘ T = K from rfl,
      (measurePreserving_contPerturb ht).map_eq]
  have hf_meas : AEStronglyMeasurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ φ q.1 * φ q.2) μPair :=
    (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp1).mul
      (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp2)
  exact ((hasLaw_pair_symmPerturb ht).integral_comp hf_meas).trans
    (integral_map hT_meas.aemeasurable hf_meas)

/-- Hermite spectral series expansion for the symmetric Ornstein–Uhlenbeck covariance when
`t ≥ 0` and `φ ∈ L²(γ^ι)`. -/
theorem integral_mul_symmPerturb_eq_tsum {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 γ[ι]) :
    (∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        φ (symmPerturb t q.1 q.2.1) * φ (symmPerturb t q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) =
      ∑' n : ι → ℕ, Real.exp (-(∑ e : ι, n e : ℝ) * t) * hermiteCoeff φ n ^ 2 :=
  (integral_mul_symmPerturb_eq_contPerturb ht hφ).trans
    (integral_mul_contPerturb_eq_tsum ht hφ)

private lemma hasSum_sum_integral_symmPerturb {ι : Type*} [Fintype ι] {m : ℕ}
    {L : Fin m → (ι → ℝ) → ℝ} (hL : ∀ r, MemLp (L r) 2 γ[ι]) {u : ℝ} (hu : 0 ≤ u) :
    HasSum
      (fun rn : Fin m × (ι → ℕ) ↦
        Real.exp (-(∑ e : ι, (rn.2 e : ℝ)) * u) * hermiteCoeff (L rn.1) rn.2 ^ 2)
      (∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        L r (symmPerturb u q.1 q.2.1) * L r (symmPerturb u q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) := by
  classical
  have hsingle : ∀ r : Fin m,
      HasSum
        (fun rn : Fin m × (ι → ℕ) ↦
          if rn.1 = r then
            Real.exp (-(∑ e : ι, (rn.2 e : ℝ)) * u) * hermiteCoeff (L rn.1) rn.2 ^ 2
          else 0)
        (∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb u q.1 q.2.1) * L r (symmPerturb u q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) := fun r ↦ by
    have hsumm : Summable (fun n : ι → ℕ ↦
        Real.exp (-(∑ e : ι, (n e : ℝ)) * u) * hermiteCoeff (L r) n ^ 2) := by
      refine (summable_hermiteCoeff_sq (hL r)).of_nonneg_of_le
        (fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun n ↦ ?_)
      have hexp : Real.exp (-(∑ e : ι, (n e : ℝ)) * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ (∑ e : ι, (n e : ℝ)) * u :=
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hu
        linarith
      exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (one_mul _)
    have hhs_r : HasSum
        (fun n : ι → ℕ ↦ Real.exp (-(∑ e : ι, (n e : ℝ)) * u) * hermiteCoeff (L r) n ^ 2)
        (∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb u q.1 q.2.1) * L r (symmPerturb u q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) := by
      rw [integral_mul_symmPerturb_eq_tsum hu (hL r)]
      simpa using hsumm.hasSum
    refine ((Prod.mk_right_injective r).hasSum_iff ?_).mp ?_
    · intro rn hrn
      have hne : rn.1 ≠ r := fun h ↦ hrn ⟨rn.2, Prod.ext h.symm rfl⟩
      exact ite_eq_right hne
    · simpa only [Function.comp_def, ↓reduceIte] using hhs_r
  have hsum := hasSum_sum fun r (_ : r ∈ Finset.univ) ↦ hsingle r
  refine hsum.congr_fun fun rn ↦ ?_
  simp

/-- Monotonicity and nonnegativity of the symmetric Ornstein–Uhlenbeck covariance sum for
`0 ≤ s ≤ t` over finitely many `L²(γ^ι)` functionals. -/
theorem sum_integral_symmPerturb_mono {ι : Type*} [Fintype ι] {m : ℕ}
    {L : Fin m → (ι → ℝ) → ℝ} (hL : ∀ r, MemLp (L r) 2 γ[ι])
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (0 ≤ ∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        L r (symmPerturb t q.1 q.2.1) * L r (symmPerturb t q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ∧
      ((∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb t q.1 q.2.1) * L r (symmPerturb t q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ≤
        ∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb s q.1 q.2.1) * L r (symmPerturb s q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) := by
  have ht : 0 ≤ t := hs.trans hst
  refine ⟨Finset.sum_nonneg fun r _ ↦ ?_, Finset.sum_le_sum fun r _ ↦ ?_⟩
  · rw [integral_mul_symmPerturb_eq_contPerturb ht (hL r)]
    exact integral_mul_contPerturb_nonneg ht (hL r)
  · rw [integral_mul_symmPerturb_eq_contPerturb ht (hL r),
      integral_mul_symmPerturb_eq_contPerturb hs (hL r)]
    exact integral_mul_contPerturb_mono hs hst (hL r)

/-- Hölder log-convexity of the symmetric Ornstein–Uhlenbeck covariance sum: for `0 ≤ s ≤ t` with
`0 < t`, `φ(s) ≤ φ(t) ^ (s / t) * φ(0) ^ (1 - s / t)`. -/
theorem sum_integral_symmPerturb_le_rpow {ι : Type*} [Fintype ι] {m : ℕ}
    {L : Fin m → (ι → ℝ) → ℝ} (hL : ∀ r, MemLp (L r) 2 γ[ι])
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    (∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
        L r (symmPerturb s q.1 q.2.1) * L r (symmPerturb s q.1 q.2.2)
        ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ≤
      (∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
          L r (symmPerturb t q.1 q.2.1) * L r (symmPerturb t q.1 q.2.2)
          ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ^ (s / t) *
        (∑ r : Fin m, ∫ q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
            L r (symmPerturb 0 q.1 q.2.1) * L r (symmPerturb 0 q.1 q.2.2)
            ∂(γ[ι].prod (γ[ι].prod γ[ι]))) ^ (1 - s / t) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp [ht.ne']
  let p : ℝ := t / s
  let q : ℝ := t / (t - s)
  have hp_gt : 1 < p := (one_lt_div hs_pos).mpr hst_lt
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
    dsimp only [p, q]
    field_simp
    ring
  let φ : ℝ → ℝ := fun u ↦ ∑ r : Fin m, ∫ z : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)),
    L r (symmPerturb u z.1 z.2.1) * L r (symmPerturb u z.1 z.2.2)
    ∂(γ[ι].prod (γ[ι].prod γ[ι]))
  have hφ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ φ u := fun u hu ↦
    (sum_integral_symmPerturb_mono hL hu le_rfl).1
  let c : Fin m × (ι → ℕ) → ℝ≥0 := fun rn ↦ ⟨hermiteCoeff (L rn.1) rn.2 ^ 2, sq_nonneg _⟩
  let deg : Fin m × (ι → ℕ) → ℝ := fun rn ↦ ∑ e : ι, (rn.2 e : ℝ)
  let f : Fin m × (ι → ℕ) → ℝ≥0 :=
    fun rn ↦ ⟨Real.exp (-deg rn * s), (Real.exp_pos _).le⟩ * c rn ^ (s / t)
  let g : Fin m × (ι → ℕ) → ℝ≥0 := fun rn ↦ c rn ^ (1 - s / t)
  have hst_pos : 0 < s / t := div_pos hs_pos ht
  let φsNN : ℝ≥0 := ⟨φ s, hφ_nn s hs_pos.le⟩
  let φtNN : ℝ≥0 := ⟨φ t, hφ_nn t ht.le⟩
  let φ0NN : ℝ≥0 := ⟨φ 0, hφ_nn 0 le_rfl⟩
  have hhs_s : HasSum (fun rn ↦ f rn * g rn) φsNN := by
    rw [← NNReal.hasSum_coe]
    refine (hasSum_sum_integral_symmPerturb hL hs_pos.le).congr_fun fun rn ↦ ?_
    change Real.exp (-deg rn * s) * (c rn : ℝ) ^ (s / t) * (c rn : ℝ) ^ (1 - s / t) =
      Real.exp (-deg rn * s) * (c rn : ℝ)
    rcases (c rn).coe_nonneg.eq_or_lt with h0 | hpos
    · simp [← h0, hst_pos.ne']
    · rw [mul_assoc, ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  have hhs_t : HasSum (fun rn ↦ f rn ^ p) φtNN := by
    rw [← NNReal.hasSum_coe]
    refine (hasSum_sum_integral_symmPerturb hL ht.le).congr_fun fun rn ↦ ?_
    have hexp_p : Real.exp (-deg rn * s) ^ p = Real.exp (-deg rn * t) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; dsimp only [p]; field_simp
    have hc_p : ((c rn : ℝ) ^ (s / t)) ^ p = (c rn : ℝ) := by
      exact_mod_cast show (c rn ^ (s / t)) ^ p = c rn by
        rw [← NNReal.rpow_mul, show s / t * p = 1 by dsimp only [p]; field_simp, NNReal.rpow_one]
    change (Real.exp (-deg rn * s) * (c rn : ℝ) ^ (s / t)) ^ p =
      Real.exp (-deg rn * t) * (c rn : ℝ)
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (c rn).coe_nonneg _), hexp_p, hc_p]
  have hhs_0 : HasSum (fun rn ↦ g rn ^ q) φ0NN := by
    rw [← NNReal.hasSum_coe]
    refine (hasSum_sum_integral_symmPerturb hL le_rfl).congr_fun fun rn ↦ ?_
    have hc_q : g rn ^ q = c rn := by
      dsimp only [g]
      rw [← NNReal.rpow_mul, show (1 - s / t) * q = 1 by dsimp only [q]; field_simp,
        NNReal.rpow_one]
    change (g rn ^ q : ℝ) = Real.exp (-deg rn * 0) * (c rn : ℝ)
    rw [mul_zero, Real.exp_zero, one_mul]
    exact_mod_cast hc_q
  have hholder := NNReal.inner_le_Lp_mul_Lq_tsum hpq hhs_t.summable hhs_0.summable
  rw [hhs_s.tsum_eq, hhs_t.tsum_eq, hhs_0.tsum_eq] at hholder
  have hholder_real : φ s ≤ φ t ^ (1 / p) * φ 0 ^ (1 / q) := by exact_mod_cast hholder
  rw [show (1 / p : ℝ) = s / t by dsimp only [p]; field_simp,
    show (1 / q : ℝ) = 1 - s / t by dsimp only [q]; field_simp] at hholder_real
  exact hholder_real

end SymmetricPerturbation

end Papers.arxiv_2404_09409
