module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v4),
   https://arxiv.org/abs/2402.03100v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2402_03100.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
public import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Spectral Analysis of the Transfer Operator and Eigenvector Centrality

This module formalizes the spectral theory of the rank-two inter-city epidemic transfer operator,
its projection onto the `2 × 2` transmission matrix, the asymptotic basic reproduction number, and
city-size eigenvector centrality for `arXiv:2402.03100v4`.

## Main declarations

* `Papers.arxiv_2402_03100.reproductionLimit`, `Papers.arxiv_2402_03100.iteratedKernelExpect`
* `Papers.arxiv_2402_03100.transferOp_fwd_eq_integral_asymptoticKernel`,
  `Papers.arxiv_2402_03100.iterate_transferOpENNReal_eq_dotProduct`,
  `Papers.arxiv_2402_03100.iterate_transferOp_eq_dotProduct`
* `Papers.arxiv_2402_03100.dominantEigenvalue`, `Papers.arxiv_2402_03100.subdominantEigenvalue`,
  `Papers.arxiv_2402_03100.q0Vec`, `Papers.arxiv_2402_03100.h0Vec`,
  `Papers.arxiv_2402_03100.leadingEigenmeasure`, `Papers.arxiv_2402_03100.leadingEigenfunction`,
  `Papers.arxiv_2402_03100.IsTransferEigenfunction`
* `Papers.arxiv_2402_03100.transferOp_spectral_convergence`,
  `Papers.arxiv_2402_03100.reproductionLimit_fwd_eq_dominantEigenvalue`,
  `Papers.arxiv_2402_03100.pareto_proportional_leadingEigenfunction_unbounded`,
  `Papers.arxiv_2402_03100.threeCity_zero_eigenvalue_not_matrix_eigenvalue`

## Source correspondence

* `arXiv:2402.03100v4`, `JTB_ELS_Main_content.tex`: `\label{Section Reproduction Number}`,
  `\label{Red_spec}`.
* `arXiv:2402.03100v4`, `JTB_Supplementary_material.tex`: `\label{sec_r0_spec}`, `\label{SDT}`.

## Formalization Notes

* Boundedness vs. measurability of eigenfunctions (`JTB_Supplementary_material.tex`, lines 594 vs.
  631): on heavy-tailed distributions with finite `W` (`paretoMeasure 1 3` under Strategy `(P)`),
  `leadingEigenfunction` is unbounded and no bounded non-zero eigenfunction exists.
* Zero eigenvalue of `transferOp` (`JTB_Supplementary_material.tex`, lines 612–614): on a 3-city
  distribution, `0` is a bounded measurable eigenvalue of `transferOp` while `det W < 0`; it is the
  non-zero spectrum of `transferOp` that coincides with that of `W`.
-/

public section

namespace Papers.arxiv_2402_03100

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

noncomputable section

/-! ### Section 1: Transfer operator integral representation, iterates, and infinite entries -/

private lemma ae_pos_of_Iic_zero {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) : ∀ᵐ y ∂β, 0 < y := by
  rw [ae_iff]; convert hβ using 2; ext y; exact not_lt

private lemma rpow_div_self_pos {x : ℝ} (hx : 0 < x) (c a : ℝ) :
    c / x * x ^ a = c * x ^ (a - 1) := by
  conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  field_simp [hx.ne']

private lemma rpow_mul_pos {y : ℝ} (hy : 0 < y) {u v s : ℝ} (h : u + v = s) :
    y ^ u * y ^ v = y ^ s := by rw [← h, Real.rpow_add hy]

private lemma integral_pos_on_Ioi {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0)
    {w : ℝ → ℝ} (hw : ∀ y > 0, 0 < w y) (hi : Integrable w β) : 0 < ∫ y, w y ∂β := by
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ (hw y hy).le) hi]
  have hs : (Function.support w : Set ℝ) =ᵐ[β] Set.univ :=
    ae_eq_univ.mpr ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ Function.mem_support.mpr (hw y hy).ne')
  rw [measure_congr hs, measure_univ]; exact zero_lt_one

private lemma cityMoment_pos {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0)
    {γ : ℝ} (hγ : Integrable (fun y ↦ y ^ γ) β) : 0 < cityMoment β γ := by
  rw [cityMoment_def]; exact integral_pos_on_Ioi hβ (fun _ hy ↦ Real.rpow_pos_of_pos hy γ) hγ

private lemma integral_weighted_toNNReal {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {w : ℝ → ℝ} (hm : Measurable w) (hp : ∀ y > 0, 0 < w y)
    (hi : Integrable w β) (f : ℝ → ℝ) :
    ∫ y, f y ∂β.weighted (fun y ↦ Real.toNNReal (w y)) = (∫ y, w y * f y ∂β) / ∫ y, w y ∂β := by
  have hpos := ae_pos_of_Iic_zero hβ
  have hl : ∫⁻ y, (Real.toNNReal (w y) : ℝ≥0∞) ∂β = ENNReal.ofReal (∫ y, w y ∂β) :=
    (ofReal_integral_eq_lintegral_ofReal hi (hpos.mono fun y hy ↦ (hp y hy).le)).symm
  rw [Measure.integral_weighted hm.real_toNNReal.aemeasurable, hl,
    ENNReal.toReal_ofReal (integral_pos_on_Ioi hβ hp hi).le, smul_eq_mul, inv_mul_eq_div]
  exact congrArg (· / _) (integral_congr_ae (hpos.mono fun y hy ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hp y hy).le]))

private lemma integral_powerBias_eq {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {γ : ℝ} (hγ : Integrable (fun y ↦ y ^ γ) β) (f : ℝ → ℝ) :
    ∫ y, f y ∂β.powerBias γ = (∫ y, y ^ γ * f y ∂β) / cityMoment β γ := by
  rw [Measure.powerBias_def, cityMoment_def]
  exact integral_weighted_toNNReal hβ (measurable_id.pow_const γ)
    (fun _ hy ↦ Real.rpow_pos_of_pos hy γ) hγ f

/-- Integral representation of `transferOp` against `asymptoticKernel` on integrable functions. -/
theorem transferOp_fwd_eq_integral_of_integrable {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    {f : ℝ → ℝ} (hfa : Integrable (fun y ↦ y ^ a * f y) β)
    (hfb : Integrable (fun y ↦ y ^ (1 + b) * f y) β) {x : ℝ} (hx : 0 < x) :
    transferOp (fwdRate kB L a b β) (fwdMeasure β a b) f x =
      ∫ y, asymptoticKernel kB L a b x y * f y ∂β := by
  rw [transferOp_apply, fwdRate_inside, fwdRate_outside, fwdMeasure_inside, fwdMeasure_outside,
    fwdInsideMeasure_def, fwdOutsideMeasure_def, integral_powerBias_eq hβ hb,
    integral_powerBias_eq hβ ha, fwdInsideRate_apply, fwdOutsideRate_apply,
    mul_assoc kB (L x / x) (x ^ a), rpow_div_self_pos hx (L x) a]
  have hI : kB * (L x * x ^ (a - 1)) * cityMoment β (1 + b) *
      ((∫ y, y ^ (1 + b) * f y ∂β) / cityMoment β (1 + b)) =
      ∫ y, kB * (L x * x ^ (a - 1) * (y ^ (1 + b) * f y)) ∂β := by
    rw [mul_assoc _ (cityMoment β (1 + b)), mul_div_cancel₀ _ (cityMoment_pos hβ hb).ne',
      ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hO : kB * L x * x ^ b * cityMoment β a * ((∫ y, y ^ a * f y ∂β) / cityMoment β a) =
      ∫ y, kB * (L x * x ^ b * (y ^ a * f y)) ∂β := by
    rw [mul_assoc _ (cityMoment β a), mul_div_cancel₀ _ (cityMoment_pos hβ ha).ne',
      ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hI, hO, ← integral_add (hfb.const_mul (kB * L x * x ^ (a - 1)) |>.congr
      (Eventually.of_forall fun _ ↦ by ring))
    (hfa.const_mul (kB * L x * x ^ b) |>.congr (Eventually.of_forall fun _ ↦ by ring))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [asymptoticKernel_apply]; ring)

/-- Integral representation `(T f)(x) = \int \kappa(x, y) f(y) \beta(dy)` on bounded measurable
functions for `0 < x`. -/
theorem transferOp_fwd_eq_integral_asymptoticKernel {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ y > 0, ‖f y‖ ≤ M) {x : ℝ}
    (hx : 0 < x) : transferOp (fwdRate kB L a b β) (fwdMeasure β a b) f x =
      ∫ y, asymptoticKernel kB L a b x y * f y ∂β := by
  have hb' : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β → Integrable (fun y ↦ y ^ γ * f y) β :=
    fun {γ} hγ ↦ hγ.const_mul (max M 0) |>.mono'
      ((measurable_id.pow_const γ).mul hf_meas).aestronglyMeasurable
      ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy γ), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hf_bdd y hy).trans (le_max_left M 0))
          (Real.rpow_pos_of_pos hy γ).le)
  exact transferOp_fwd_eq_integral_of_integrable hβ kB L a b ha hb (hb' ha) (hb' hb) hx

/-- Iterated integral expectation operator `(I_\kappa^k f)(x)` wrt `\beta`. -/
def iteratedKernelExpect (κ : ℝ → ℝ → ℝ) (β : Measure ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f | k + 1, f => fun x ↦ ∫ y, κ x y * iteratedKernelExpect κ β k f y ∂β

@[simp] lemma iteratedKernelExpect_zero (κ : ℝ → ℝ → ℝ) (β : Measure ℝ) (f : ℝ → ℝ) :
    iteratedKernelExpect κ β 0 f = f := by rfl

@[simp] lemma iteratedKernelExpect_succ_apply (κ : ℝ → ℝ → ℝ) (β : Measure ℝ) (k : ℕ) (f : ℝ → ℝ)
    (x : ℝ) :
    iteratedKernelExpect κ β (k + 1) f x = ∫ y, κ x y * iteratedKernelExpect κ β k f y ∂β := by rfl

/-- Asymptotic basic reproduction limit `R_0(x) = \lim_{k \to \infty} ((T^k 1)(x))^{1/k}`. -/
def reproductionLimit (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (x : ℝ) : ℝ :=
  limUnder Filter.atTop fun k : ℕ ↦ ((transferOp K ν)^[k] (fun _ ↦ 1) x) ^ ((1 : ℝ) / (k : ℝ))

lemma reproductionLimit_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (x : ℝ) :
    reproductionLimit K ν x = limUnder Filter.atTop fun k : ℕ ↦
      ((transferOp K ν)^[k] (fun _ ↦ (1 : ℝ)) x) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

/-! ### Section 2: Projection of `k`-step iterates onto the `2 × 2` transmission matrix -/

/-- Exact projection of `k`-step iterates (`1 ≤ k`) of `transferOpENNReal` onto `(k - 1)`-th powers
of `transmissionMatrixENNReal`. -/
theorem iterate_transferOpENNReal_eq_dotProduct {K : InfectionMode → ℝ → ℝ}
    (hK : ∀ m, Measurable (K m)) (ν : InfectionMode → Measure ℝ) {k : ℕ} (hk : 1 ≤ k)
    (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (transferOpENNReal K ν)^[k] f x = (fun m ↦ ENNReal.ofReal (K m x)) ⬝ᵥ
      ((transmissionMatrixENNReal K ν ^ (k - 1)) *ᵥ fun m ↦ ∫⁻ y, f y ∂ν m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [Nat.succ_sub_one]
  induction n generalizing x with
  | zero => simp [dotProduct, transferOpENNReal_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', transferOpENNReal_apply]
    let v : InfectionMode → ℝ≥0∞ := (transmissionMatrixENNReal K ν ^ n) *ᵥ fun m ↦ ∫⁻ y, f y ∂ν m
    have hint : ∀ m, ∫⁻ y, (transferOpENNReal K ν)^[n + 1] f y ∂ν m =
        (transmissionMatrixENNReal K ν *ᵥ v) m := fun m ↦ by
      rw [show (fun y ↦ (transferOpENNReal K ν)^[n + 1] f y) = fun y ↦
          ENNReal.ofReal (K .inside y) * v .inside + ENNReal.ofReal (K .outside y) * v .outside from
          funext fun y ↦ by simpa [dotProduct, v] using ih y,
        lintegral_add_left ((hK .inside).ennreal_ofReal.mul_const _),
        lintegral_mul_const _ (hK .inside).ennreal_ofReal,
        lintegral_mul_const _ (hK .outside).ennreal_ofReal]
      simp [Matrix.mulVec, dotProduct, transmissionMatrixENNReal_apply]
    rw [hint .inside, hint .outside, pow_succ', Matrix.mulVec_mulVec]; simp [dotProduct]

/-- Explicit expansion of `(T^2 1)(x)` in terms of the entries of `transmissionMatrixENNReal`. -/
theorem transferOpENNReal_sq_one_eq {K : InfectionMode → ℝ → ℝ} (hK : ∀ m, Measurable (K m))
    (ν : InfectionMode → Measure ℝ) [∀ m, IsProbabilityMeasure (ν m)] (x : ℝ) :
    (transferOpENNReal K ν)^[2] (fun _ ↦ 1) x =
      ENNReal.ofReal (K .inside x) * (transmissionMatrixENNReal K ν .inside .inside +
        transmissionMatrixENNReal K ν .inside .outside) +
      ENNReal.ofReal (K .outside x) * (transmissionMatrixENNReal K ν .outside .inside +
        transmissionMatrixENNReal K ν .outside .outside) := by
  rw [iterate_transferOpENNReal_eq_dotProduct hK ν (by decide : 1 ≤ 2)]
  simp [dotProduct, Matrix.mulVec]

/-- Divergence `(T^2 1)(x) = ⊤` when `K .inside x > 0`, `K .outside x > 0`, and any entry of
`transmissionMatrixENNReal K ν` is `⊤`. -/
theorem transferOpENNReal_sq_one_eq_top_of_entry_eq_top {K : InfectionMode → ℝ → ℝ}
    (hK : ∀ m, Measurable (K m)) (ν : InfectionMode → Measure ℝ) [∀ m, IsProbabilityMeasure (ν m)]
    {x : ℝ} (hKI : 0 < K .inside x) (hKO : 0 < K .outside x)
    (htop : ∃ m₁ m₂, transmissionMatrixENNReal K ν m₁ m₂ = ⊤) :
    (transferOpENNReal K ν)^[2] (fun _ ↦ 1) x = ⊤ := by
  rw [transferOpENNReal_sq_one_eq hK ν x]
  have hI0 := (ENNReal.ofReal_pos.mpr hKI).ne'; have hO0 := (ENNReal.ofReal_pos.mpr hKO).ne'
  rcases htop with ⟨m₁, m₂, hm⟩; cases m₁ <;> cases m₂
  · rw [hm, top_add, ENNReal.mul_top hI0, top_add]
  · rw [hm, add_top, ENNReal.mul_top hI0, top_add]
  · rw [hm, top_add, ENNReal.mul_top hO0, add_top]
  · rw [hm, add_top, ENNReal.mul_top hO0, add_top]

/-- Exact projection of `k`-step iterates (`1 ≤ k`) of `transferOp` onto `(k - 1)`-th powers of
`transmissionMatrix`. -/
theorem iterate_transferOp_eq_dotProduct {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} (hK : ∀ m₁ m₂, Integrable (K m₂) (ν m₁))
    {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) (hf : ∀ m, Integrable f (ν m)) (x : ℝ) :
    (∀ n m, Integrable ((transferOp K ν)^[n] f) (ν m)) ∧
      (transferOp K ν)^[k] f x =
        (fun m ↦ K m x) ⬝ᵥ ((transmissionMatrix K ν ^ (k - 1)) *ᵥ fun m ↦ ∫ y, f y ∂ν m) := by
  have hstep : ∀ n x, (transferOp K ν)^[n + 1] f x =
      (fun m ↦ K m x) ⬝ᵥ ((transmissionMatrix K ν ^ n) *ᵥ fun m ↦ ∫ y, f y ∂ν m) := by
    intro n x
    induction n generalizing x with
    | zero => simp [dotProduct, transferOp_apply]
    | succ n ih =>
      rw [Function.iterate_succ_apply', transferOp_apply]
      let v : InfectionMode → ℝ := (transmissionMatrix K ν ^ n) *ᵥ fun m ↦ ∫ y, f y ∂ν m
      have hint : ∀ m, ∫ y, (transferOp K ν)^[n + 1] f y ∂ν m =
          (transmissionMatrix K ν *ᵥ v) m := fun m ↦ by
        rw [show (fun y ↦ (transferOp K ν)^[n + 1] f y) =
            fun y ↦ K .inside y * v .inside + K .outside y * v .outside from
            funext fun y ↦ by simpa [dotProduct, v] using ih y,
          integral_add ((hK m .inside).mul_const _) ((hK m .outside).mul_const _),
          integral_mul_const, integral_mul_const]
        simp [Matrix.mulVec, dotProduct, transmissionMatrix_apply]
      rw [hint .inside, hint .outside, pow_succ', Matrix.mulVec_mulVec]; simp [dotProduct]
  refine ⟨fun n m ↦ ?_, ?_⟩
  · cases n with
    | zero => exact hf m
    | succ n =>
      have hfun : (transferOp K ν)^[n + 1] f = fun y ↦
          K .inside y * (((transmissionMatrix K ν ^ n) *ᵥ fun m' ↦ ∫ z, f z ∂ν m') .inside) +
            K .outside y *
              (((transmissionMatrix K ν ^ n) *ᵥ fun m' ↦ ∫ z, f z ∂ν m') .outside) :=
        funext fun y ↦ by simpa [dotProduct] using hstep n y
      rw [hfun]
      exact ((hK m .inside).mul_const _).add ((hK m .outside).mul_const _)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [Nat.succ_sub_one]; exact hstep n x

private lemma integrable_powerBias_iff {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {γ : ℝ} (hγ : Integrable (fun y ↦ y ^ γ) β) {g : ℝ → ℝ} :
    Integrable g (β.powerBias γ) ↔ Integrable (fun y ↦ y ^ γ * g y) β := by
  have hpos := ae_pos_of_Iic_zero hβ
  have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable (hpos.mono fun _ hy ↦ hy.le) hγ
  rw [Measure.powerBias_def, Measure.integrable_weighted_iff
    (Measure.measurable_powerBiasWeight γ).aemeasurable
    (by rw [hZ, ← cityMoment_def]; exact ENNReal.ofReal_pos.mpr (cityMoment_pos hβ hγ))
    (by rw [hZ]; exact ENNReal.ofReal_ne_top)]
  exact integrable_congr (hpos.mono fun y hy ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_pos_of_pos hy γ).le])

private lemma isProb_fwdMeasure {β : Measure ℝ} [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (m : InfectionMode) : IsProbabilityMeasure (fwdMeasure β a b m) := by
  have hp : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β → IsProbabilityMeasure (β.powerBias γ) :=
    fun hγ ↦ by
      have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable
        ((ae_pos_of_Iic_zero hβ).mono fun _ hy ↦ hy.le) hγ
      exact Measure.isProbabilityMeasure_powerBias
        (by rw [hZ, ← cityMoment_def]; exact ENNReal.ofReal_pos.mpr (cityMoment_pos hβ hγ))
        (by rw [hZ]; exact ENNReal.ofReal_ne_top)
  cases m
  · rw [fwdMeasure_inside, fwdInsideMeasure_def]; exact hp hb
  · rw [fwdMeasure_outside, fwdOutsideMeasure_def]; exact hp ha

private lemma fwdMeasure_Iic_zero {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) (a b : ℝ)
    (m : InfectionMode) : fwdMeasure β a b m (Set.Iic 0) = 0 := by
  cases m <;> simp [fwdMeasure_inside, fwdMeasure_outside, fwdInsideMeasure_def,
    fwdOutsideMeasure_def, Measure.powerBias_def, Measure.weighted_absolutelyContinuous hβ]

private lemma mul_rpow_fwdRate_ae {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) (kB : ℝ)
    (L : ℝ → ℝ) (a b : ℝ) : ((fun y ↦ y ^ (1 + b) * fwdRate kB L a b β .inside y) =ᵐ[β]
        fun y ↦ (kB * cityMoment β (1 + b)) * (L y * y ^ (a + b))) ∧
      ((fun y ↦ y ^ (1 + b) * fwdRate kB L a b β .outside y) =ᵐ[β]
        fun y ↦ (kB * cityMoment β a) * (L y * y ^ (1 + 2 * b))) ∧
      ((fun y ↦ y ^ a * fwdRate kB L a b β .inside y) =ᵐ[β]
        fun y ↦ (kB * cityMoment β (1 + b)) * (L y * y ^ (2 * a - 1))) ∧
      ((fun y ↦ y ^ a * fwdRate kB L a b β .outside y) =ᵐ[β]
        fun y ↦ (kB * cityMoment β a) * (L y * y ^ (a + b))) := by
  have hp := ae_pos_of_Iic_zero hβ
  refine ⟨hp.mono fun y hy ↦ ?_, hp.mono fun y hy ↦ ?_, hp.mono fun y hy ↦ ?_,
    hp.mono fun y hy ↦ ?_⟩
  · simp only [fwdRate_inside, fwdInsideRate_apply, mul_assoc kB (L y / y) (y ^ a),
      rpow_div_self_pos hy (L y) a, ← rpow_mul_pos hy (by ring : (1 + b) + (a - 1) = a + b)]; ring
  · simp only [fwdRate_outside, fwdOutsideRate_apply,
      ← rpow_mul_pos hy (by ring : (1 + b) + b = 1 + 2 * b)]; ring
  · simp only [fwdRate_inside, fwdInsideRate_apply, mul_assoc kB (L y / y) (y ^ a),
      rpow_div_self_pos hy (L y) a, ← rpow_mul_pos hy (by ring : a + (a - 1) = 2 * a - 1)]; ring
  · simp only [fwdRate_outside, fwdOutsideRate_apply, ← rpow_mul_pos hy (rfl : a + b = a + b)]; ring

/-- Mode-wise integrability of `fwdRate` against `fwdMeasure` under finite city-size moments. -/
theorem integrable_fwdRate_fwdMeasure {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (kB : ℝ) {L : ℝ → ℝ} {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) (m₁ m₂ : InfectionMode) :
    Integrable (fwdRate kB L a b β m₂) (fwdMeasure β a b m₁) := by
  rcases mul_rpow_fwdRate_ae hβ kB L a b with ⟨hII, hIO, hOI, hOO⟩; cases m₁ <;> cases m₂
  · rw [fwdMeasure_inside, fwdInsideMeasure_def, integrable_powerBias_iff hβ hb]
    exact (hab.const_mul _).congr hII.symm
  · rw [fwdMeasure_inside, fwdInsideMeasure_def, integrable_powerBias_iff hβ hb]
    exact (h2b.const_mul _).congr hIO.symm
  · rw [fwdMeasure_outside, fwdOutsideMeasure_def, integrable_powerBias_iff hβ ha]
    exact (h2a.const_mul _).congr hOI.symm
  · rw [fwdMeasure_outside, fwdOutsideMeasure_def, integrable_powerBias_iff hβ ha]
    exact (hab.const_mul _).congr hOO.symm

/-- Evaluation of `k`-step `transferOp` on `(0, ∞)` as `iteratedKernelExpect`. -/
theorem iterate_transferOp_fwd_eq_iteratedKernelExpect {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (kB : ℝ) {L : ℝ → ℝ} {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) (k : ℕ) {f : ℝ → ℝ}
    (hfa : Integrable (fun y ↦ y ^ a * f y) β) (hfb : Integrable (fun y ↦ y ^ (1 + b) * f y) β)
    {x : ℝ} (hx : 0 < x) : (transferOp (fwdRate kB L a b β) (fwdMeasure β a b))^[k] f x =
      iteratedKernelExpect (asymptoticKernel kB L a b) β k f x := by
  have hK := integrable_fwdRate_fwdMeasure hβ kB ha hb hab h2b h2a
  have hf_fwd : ∀ m, Integrable f (fwdMeasure β a b m)
    | .inside => by
      rw [fwdMeasure_inside, fwdInsideMeasure_def, integrable_powerBias_iff hβ hb]; exact hfb
    | .outside => by
      rw [fwdMeasure_outside, fwdOutsideMeasure_def, integrable_powerBias_iff hβ ha]; exact hfa
  rcases mul_rpow_fwdRate_ae hβ kB L a b with ⟨hII, hIO, hOI, hOO⟩
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedKernelExpect_succ_apply]
    have hg : Integrable (fun y ↦ y ^ a *
          (transferOp (fwdRate kB L a b β) (fwdMeasure β a b))^[k] f y) β ∧
        Integrable (fun y ↦ y ^ (1 + b) *
          (transferOp (fwdRate kB L a b β) (fwdMeasure β a b))^[k] f y) β := by
      cases k with
      | zero => exact ⟨hfa, hfb⟩
      | succ n =>
        let v := (transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) ^ n) *ᵥ
          fun m ↦ ∫ z, f z ∂fwdMeasure β a b m
        have hl : ∀ y, (transferOp (fwdRate kB L a b β) (fwdMeasure β a b))^[n + 1] f y =
            fwdRate kB L a b β .inside y * v .inside + fwdRate kB L a b β .outside y * v .outside :=
          fun y ↦ by
            simpa [dotProduct, v] using
              (iterate_transferOp_eq_dotProduct hK n.succ_pos f hf_fwd y).2
        exact ⟨(((h2a.const_mul _).congr hOI.symm).mul_const (v .inside) |>.add
            (((hab.const_mul _).congr hOO.symm).mul_const (v .outside))).congr
            (Eventually.of_forall fun y ↦ by simp only [Pi.add_apply, hl y]; ring),
          (((hab.const_mul _).congr hII.symm).mul_const (v .inside) |>.add
            (((h2b.const_mul _).congr hIO.symm).mul_const (v .outside))).congr
            (Eventually.of_forall fun y ↦ by simp only [Pi.add_apply, hl y]; ring)⟩
    rw [transferOp_fwd_eq_integral_of_integrable hβ kB L a b ha hb hg.1 hg.2 hx]
    exact integral_congr_ae ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦
      congrArg (asymptoticKernel kB L a b x y * ·) (ih hy))

/-- Evaluation of `(T^k 1)(x)` as the `k`-fold iterated integral against `asymptoticKernel`. -/
theorem iterate_transferOp_fwd_one_eq_iteratedKernelExpect {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (kB : ℝ) {L : ℝ → ℝ} {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (transferOp (fwdRate kB L a b β) (fwdMeasure β a b))^[k] (fun _ ↦ 1) x =
      iteratedKernelExpect (asymptoticKernel kB L a b) β k (fun _ ↦ 1) x :=
  iterate_transferOp_fwd_eq_iteratedKernelExpect hβ kB ha hb hab h2b h2a k
    (by simpa using ha) (by simpa using hb) hx

/-! ### Section 3: Spectral analysis of the transmission matrix and transfer operator -/

/-- Closed-form integral entries and diagonal equality `W_{I,I} = W_{O,O}` of `W`. -/
theorem transmissionMatrix_fwd_entries {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ)
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) :
    let K := fwdRate kB L a b β; let ν := fwdMeasure β a b; let W := transmissionMatrix K ν
    (∀ m₁ m₂, Integrable (K m₂) (ν m₁)) ∧
      W .inside .inside = kB * (∫ y, L y * y ^ (a + b) ∂β) ∧
      W .outside .outside = kB * (∫ y, L y * y ^ (a + b) ∂β) ∧
      W .inside .inside = W .outside .outside ∧
      W .inside .outside =
        kB * (cityMoment β a / cityMoment β (1 + b)) * (∫ y, L y * y ^ (1 + 2 * b) ∂β) ∧
      W .outside .inside =
        kB * (cityMoment β (1 + b) / cityMoment β a) * (∫ y, L y * y ^ (2 * a - 1) ∂β) := by
  rcases mul_rpow_fwdRate_ae hβ kB L a b with ⟨hII_ae, hIO_ae, hOI_ae, hOO_ae⟩
  have hZa := (cityMoment_pos hβ ha).ne'; have hZb := (cityMoment_pos hβ hb).ne'
  have hII : transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .inside =
      kB * ∫ y, L y * y ^ (a + b) ∂β := by
    rw [transmissionMatrix_apply, fwdMeasure_inside, fwdInsideMeasure_def,
      integral_powerBias_eq hβ hb, integral_congr_ae hII_ae, integral_const_mul]; field_simp [hZb]
  have hOO : transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .outside .outside =
      kB * ∫ y, L y * y ^ (a + b) ∂β := by
    rw [transmissionMatrix_apply, fwdMeasure_outside, fwdOutsideMeasure_def,
      integral_powerBias_eq hβ ha, integral_congr_ae hOO_ae, integral_const_mul]; field_simp [hZa]
  refine ⟨integrable_fwdRate_fwdMeasure hβ kB ha hb hab h2b h2a, hII, hOO,
    hII.trans hOO.symm, ?_, ?_⟩
  · rw [transmissionMatrix_apply, fwdMeasure_inside, fwdInsideMeasure_def,
      integral_powerBias_eq hβ hb, integral_congr_ae hIO_ae, integral_const_mul]; ring
  · rw [transmissionMatrix_apply, fwdMeasure_outside, fwdOutsideMeasure_def,
      integral_powerBias_eq hβ ha, integral_congr_ae hOI_ae, integral_const_mul]; ring

/-- Strict positivity of all four entries of `transmissionMatrix` for the forward epidemic model. -/
theorem transmissionMatrix_fwd_pos {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB) {L : ℝ → ℝ} (hL : ∀ y > 0, 0 < L y)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) (m₁ m₂ : InfectionMode) :
    0 < transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) m₁ m₂ := by
  rcases transmissionMatrix_fwd_entries hβ kB L a b ha hb hab h2b h2a with
    ⟨-, hII, hOO, -, hIO, hOI⟩
  have hZa := cityMoment_pos hβ ha; have hZb := cityMoment_pos hβ hb
  have hp : ∀ {γ : ℝ}, Integrable (fun y ↦ L y * y ^ γ) β → 0 < ∫ y, L y * y ^ γ ∂β := fun hγ ↦
    integral_pos_on_Ioi hβ (fun y hy ↦ mul_pos (hL y hy) (Real.rpow_pos_of_pos hy _)) hγ
  cases m₁ <;> cases m₂
  · rw [hII]; exact mul_pos hkB (hp hab)
  · rw [hIO]; exact mul_pos (mul_pos hkB (div_pos hZa hZb)) (hp h2b)
  · rw [hOI]; exact mul_pos (mul_pos hkB (div_pos hZb hZa)) (hp h2a)
  · rw [hOO]; exact mul_pos hkB (hp hab)

/-- Dominant eigenvalue `\lambda_0` of a two-by-two matrix on `InfectionMode`. -/
def dominantEigenvalue (W : Matrix InfectionMode InfectionMode ℝ) : ℝ :=
  (W .inside .inside + W .outside .outside) / 2 +
    Real.sqrt ((W .inside .inside - W .outside .outside) ^ 2 / 4 +
      W .inside .outside * W .outside .inside)

lemma dominantEigenvalue_def (W : Matrix InfectionMode InfectionMode ℝ) :
    dominantEigenvalue W = (W .inside .inside + W .outside .outside) / 2 +
      Real.sqrt ((W .inside .inside - W .outside .outside) ^ 2 / 4 +
        W .inside .outside * W .outside .inside) := by rfl

/-- Subdominant eigenvalue `\lambda_1` of a two-by-two matrix on `InfectionMode`. -/
def subdominantEigenvalue (W : Matrix InfectionMode InfectionMode ℝ) : ℝ :=
  (W .inside .inside + W .outside .outside) / 2 -
    Real.sqrt ((W .inside .inside - W .outside .outside) ^ 2 / 4 +
      W .inside .outside * W .outside .inside)

lemma subdominantEigenvalue_def (W : Matrix InfectionMode InfectionMode ℝ) :
    subdominantEigenvalue W = (W .inside .inside + W .outside .outside) / 2 -
      Real.sqrt ((W .inside .inside - W .outside .outside) ^ 2 / 4 +
        W .inside .outside * W .outside .inside) := by rfl

/-- Formula for `dominantEigenvalue` when the diagonal entries coincide. -/
theorem dominantEigenvalue_of_diag_eq {W : Matrix InfectionMode InfectionMode ℝ}
    (hdiag : W .inside .inside = W .outside .outside) :
    dominantEigenvalue W =
      W .inside .inside + Real.sqrt (W .inside .outside * W .outside .inside) := by
  rw [dominantEigenvalue_def, hdiag]; ring_nf

/-- Formula for `subdominantEigenvalue` when the diagonal entries coincide. -/
theorem subdominantEigenvalue_of_diag_eq {W : Matrix InfectionMode InfectionMode ℝ}
    (hdiag : W .inside .inside = W .outside .outside) :
    subdominantEigenvalue W =
      W .inside .inside - Real.sqrt (W .inside .outside * W .outside .inside) := by
  rw [subdominantEigenvalue_def, hdiag]; ring_nf

/-- Normalized leading left eigenvector `(q_0^I, q_0^O)` of `W` with `q_0^I + q_0^O = 1`. -/
def q0Vec (W : Matrix InfectionMode InfectionMode ℝ) : InfectionMode → ℝ
  | .inside => Real.sqrt (W .outside .inside) /
      (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside))
  | .outside => Real.sqrt (W .inside .outside) /
      (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside))

@[simp] lemma q0Vec_inside (W : Matrix InfectionMode InfectionMode ℝ) : q0Vec W .inside =
    Real.sqrt (W .outside .inside) /
      (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside)) := by rfl

@[simp] lemma q0Vec_outside (W : Matrix InfectionMode InfectionMode ℝ) : q0Vec W .outside =
    Real.sqrt (W .inside .outside) /
      (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside)) := by rfl

/-- Normalized leading right eigenvector `(h_0^I, h_0^O)^T` of `W` with `q0Vec W ⬝ᵥ h0Vec W = 1`. -/
def h0Vec (W : Matrix InfectionMode InfectionMode ℝ) : InfectionMode → ℝ
  | .inside => (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside)) /
      (2 * Real.sqrt (W .outside .inside))
  | .outside => (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside)) /
      (2 * Real.sqrt (W .inside .outside))

@[simp] lemma h0Vec_inside (W : Matrix InfectionMode InfectionMode ℝ) : h0Vec W .inside =
    (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside)) /
      (2 * Real.sqrt (W .outside .inside)) := by rfl

@[simp] lemma h0Vec_outside (W : Matrix InfectionMode InfectionMode ℝ) : h0Vec W .outside =
    (Real.sqrt (W .outside .inside) + Real.sqrt (W .inside .outside)) /
      (2 * Real.sqrt (W .inside .outside)) := by rfl

/-- Positivity, unit-sum normalization, and left-eigenvector equation for `q0Vec W`. -/
theorem q0Vec_spec {W : Matrix InfectionMode InfectionMode ℝ}
    (hdiag : W .inside .inside = W .outside .outside) (hIO : 0 < W .inside .outside)
    (hOI : 0 < W .outside .inside) : (∀ m, 0 < q0Vec W m) ∧ q0Vec W .inside + q0Vec W .outside = 1 ∧
      Wᵀ *ᵥ q0Vec W = dominantEigenvalue W • q0Vec W ∧
      q0Vec W ᵥ* W = dominantEigenvalue W • q0Vec W := by
  have hsIO := Real.sqrt_pos.mpr hIO; have hsOI := Real.sqrt_pos.mpr hOI
  have hsum := add_pos hsOI hsIO
  have hleft : Wᵀ *ᵥ q0Vec W = dominantEigenvalue W • q0Vec W := by
    ext m; rw [dominantEigenvalue_of_diag_eq hdiag, Real.sqrt_mul hIO.le]
    cases m <;> simp only [Matrix.mulVec, dotProduct, sum_infectionMode, Matrix.transpose_apply,
      q0Vec_inside, q0Vec_outside, Pi.smul_apply, smul_eq_mul, ← hdiag] <;>
      field_simp [hsum.ne'] <;> nlinarith [Real.sq_sqrt hOI.le, Real.sq_sqrt hIO.le]
  exact ⟨fun m ↦ by cases m <;> exact div_pos (by assumption) hsum,
    by simp only [q0Vec_inside, q0Vec_outside, ← add_div]; exact div_self hsum.ne',
    hleft, by rwa [← Matrix.mulVec_transpose]⟩

/-- Positivity, biorthogonal normalization `q0Vec W ⬝ᵥ h0Vec W = 1`, and right-eigenvector equation
for `h0Vec W`. -/
theorem h0Vec_spec {W : Matrix InfectionMode InfectionMode ℝ}
    (hdiag : W .inside .inside = W .outside .outside) (hIO : 0 < W .inside .outside)
    (hOI : 0 < W .outside .inside) :
    (∀ m, 0 < h0Vec W m) ∧ q0Vec W ⬝ᵥ h0Vec W = 1 ∧
      W *ᵥ h0Vec W = dominantEigenvalue W • h0Vec W := by
  have hsIO := Real.sqrt_pos.mpr hIO; have hsOI := Real.sqrt_pos.mpr hOI
  have hsum := add_pos hsOI hsIO
  refine ⟨fun m ↦ by cases m <;> exact div_pos hsum (by positivity), ?_, ?_⟩
  · simp only [dotProduct, sum_infectionMode, q0Vec_inside, q0Vec_outside,
      h0Vec_inside, h0Vec_outside]; field_simp [hsIO.ne', hsOI.ne', hsum.ne']; ring
  · ext m; rw [dominantEigenvalue_of_diag_eq hdiag, Real.sqrt_mul hIO.le]
    cases m <;> simp only [Matrix.mulVec, dotProduct, sum_infectionMode,
      h0Vec_inside, h0Vec_outside, Pi.smul_apply, smul_eq_mul, ← hdiag] <;>
      field_simp [hsIO.ne', hsOI.ne'] <;> nlinarith [Real.sq_sqrt hIO.le, Real.sq_sqrt hOI.le]

/-- Eigenvalue strict dominance, norm gap, and complex spectral radius for positive `W` with equal
diagonal. -/
theorem dominantEigenvalue_pos_and_spectralRadius {W : Matrix InfectionMode InfectionMode ℝ}
    (hW : ∀ m₁ m₂, 0 < W m₁ m₂) (hdiag : W .inside .inside = W .outside .outside) :
    0 < dominantEigenvalue W ∧ max (subdominantEigenvalue W) 0 < dominantEigenvalue W ∧
      ‖subdominantEigenvalue W‖ < dominantEigenvalue W ∧
      spectralRadius ℂ (W.map Complex.ofReal) = ENNReal.ofReal (dominantEigenvalue W) := by
  have hd := hW .inside .inside
  have hs := Real.sqrt_pos.mpr (mul_pos (hW .inside .outside) (hW .outside .inside))
  have hdom := dominantEigenvalue_of_diag_eq hdiag
  have hsub := subdominantEigenvalue_of_diag_eq hdiag
  rcases h0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hhpos, -, hmul⟩
  exact ⟨by linarith, max_lt (by linarith) (by linarith),
    by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith,
    Matrix.spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ (hW i j).le) hhpos hmul⟩

private lemma cauchy_schwarz_fwd {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB) {L : ℝ → ℝ} (hL : ∀ y > 0, 0 < L y)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) :
    let W := transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b)
    (W .inside .inside ≤ Real.sqrt (W .inside .outside * W .outside .inside) ∧
      subdominantEigenvalue W ≤ 0) ∧
      (subdominantEigenvalue W = 0 → W .inside .outside = W .outside .inside ∧
        ∀ f : ℝ → ℝ, ∫ y, f y ∂fwdMeasure β a b .outside = ∫ y, f y ∂fwdMeasure β a b .inside) := by
  set A := ∫ y, L y * y ^ (1 + 2 * b) ∂β; set B := ∫ y, L y * y ^ (a + b) ∂β
  set C := ∫ y, L y * y ^ (2 * a - 1) ∂β
  have hA : 0 < A := integral_pos_on_Ioi hβ
    (fun y hy ↦ mul_pos (hL y hy) (Real.rpow_pos_of_pos hy _)) h2b
  have hB : 0 < B := integral_pos_on_Ioi hβ
    (fun y hy ↦ mul_pos (hL y hy) (Real.rpow_pos_of_pos hy _)) hab
  let t : ℝ := B / A; let g : ℝ → ℝ := fun y ↦ L y * (t * y ^ (b + 1 / 2) - y ^ (a - 1 / 2)) ^ 2
  have hg_ae : g =ᵐ[β] fun y ↦ (t ^ 2 * (L y * y ^ (1 + 2 * b)) - 2 * t * (L y * y ^ (a + b))) +
      L y * y ^ (2 * a - 1) := (ae_pos_of_Iic_zero hβ).mono fun y hy ↦ by
    have hub : y ^ (1 + 2 * b) = (y ^ (b + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy.le]; ring_nf
    have hua : y ^ (2 * a - 1) = (y ^ (a - 1 / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy.le]; ring_nf
    dsimp [g]; rw [hub, hua, ← rpow_mul_pos hy (by ring : (b + 1 / 2) + (a - 1 / 2) = a + b)]; ring
  have h1 := h2b.const_mul (t ^ 2); have h2 := hab.const_mul (2 * t)
  have h12 : Integrable (fun y ↦ t ^ 2 * (L y * y ^ (1 + 2 * b)) - 2 * t * (L y * y ^ (a + b))) β :=
    h1.sub h2
  have hg_nn : 0 ≤ᵐ[β] g :=
    (ae_pos_of_Iic_zero hβ).mono fun y hy ↦ mul_nonneg (hL y hy).le (sq_nonneg _)
  have hg_eval : ∫ y, g y ∂β = C - B ^ 2 / A := by
    rw [integral_congr_ae hg_ae, integral_add h12 h2a, integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
    change t ^ 2 * A - 2 * t * B + C = C - B ^ 2 / A; dsimp [t]; field_simp [hA.ne']; ring
  have hcs : B ^ 2 ≤ A * C := by
    have hq := integral_nonneg_of_ae hg_nn
    rwa [hg_eval, sub_nonneg, div_le_iff₀ hA, mul_comm] at hq
  rcases transmissionMatrix_fwd_entries hβ kB L a b ha hb hab h2b h2a with
    ⟨-, hII, -, hdiag, hIO, hOI⟩
  have hZa := cityMoment_pos hβ ha; have hZb := cityMoment_pos hβ hb
  have hW := transmissionMatrix_fwd_pos hβ hkB hL ha hb hab h2b h2a
  have hprod : transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .outside *
      transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .outside .inside =
      kB ^ 2 * (A * C) := by
    rw [hIO, hOI]; change kB * _ * A * (kB * _ * C) = _; field_simp [hZa.ne', hZb.ne']
  have hle : transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .inside ≤
      Real.sqrt (transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .outside *
        transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .outside .inside) := by
    rw [hII, hprod]; change kB * B ≤ _; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg kB])
  refine ⟨⟨hle, by rw [subdominantEigenvalue_of_diag_eq hdiag]; linarith⟩, fun hsub ↦ ?_⟩
  have hBA : B ^ 2 = A * C := by
    have hsq := congrArg (· ^ 2) (show transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b)
      .inside .inside = Real.sqrt _ by linarith [subdominantEigenvalue_of_diag_eq hdiag])
    rw [Real.sq_sqrt (mul_pos (hW .inside .outside) (hW .outside .inside)).le, hII, hprod] at hsq
    exact mul_left_cancel₀ (pow_ne_zero 2 hkB.ne')
      (by change (kB * B) ^ 2 = _ at hsq; linear_combination hsq)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn ((h12.add h2a).congr hg_ae.symm)).mp
    (by rw [hg_eval]; field_simp [hA.ne']; linarith)
  have hp_ae : (fun y ↦ y ^ a) =ᵐ[β] fun y ↦ t * y ^ (1 + b) := by
    filter_upwards [ae_pos_of_Iic_zero hβ, hae0] with y hy hgy
    have hs0 := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hgy).resolve_left (hL y hy).ne'))
    have hm := congrArg (· * y ^ (1 / 2 : ℝ)) hs0
    rwa [mul_assoc, rpow_mul_pos hy (by ring : (b + 1 / 2) + 1 / 2 = 1 + b),
      rpow_mul_pos hy (by ring : (a - 1 / 2) + 1 / 2 = a), eq_comm] at hm
  have hZ_eq : cityMoment β a = t * cityMoment β (1 + b) := by
    rw [cityMoment_def, cityMoment_def, integral_congr_ae hp_ae, integral_const_mul]
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [hIO, hOI, hZ_eq]
    change kB * (t * cityMoment β (1 + b) / cityMoment β (1 + b)) * A =
      kB * (cityMoment β (1 + b) / (t * cityMoment β (1 + b))) * C
    dsimp [t]; field_simp [hZb.ne', hA.ne', hB.ne']; nlinarith [hBA]
  · rw [fwdMeasure_outside, fwdOutsideMeasure_def, fwdMeasure_inside, fwdInsideMeasure_def,
      integral_powerBias_eq hβ ha, integral_powerBias_eq hβ hb, hZ_eq, show ∫ y, y ^ a * f y ∂β =
        t * ∫ y, y ^ (1 + b) * f y ∂β by
        rw [← integral_const_mul]
        exact integral_congr_ae (hp_ae.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]; ring),
      mul_div_mul_left _ _ (div_pos hB hA).ne']

/-- Cauchy-Schwarz inequality `W_{I,I} ≤ √(W_{I,O} W_{O,I})` and `subdominantEigenvalue W ≤ 0`. -/
theorem subdominantEigenvalue_fwd_nonpos {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB) {L : ℝ → ℝ} (hL : ∀ y > 0, 0 < L y)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) :
    transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .inside ≤
        Real.sqrt (transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .outside *
          transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .outside .inside) ∧
      subdominantEigenvalue (transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b)) ≤ 0 :=
  (cauchy_schwarz_fwd hβ hkB hL ha hb hab h2b h2a).1

/-- Identification of the forward dominant eigenvalue under `(U)` with `basicReproU`. -/
theorem dominantEigenvalue_fwd_uniformThreshold_eq_basicReproU {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0) {kB lVee : ℝ} (hkB : 0 ≤ kB)
    (hlVee : 0 ≤ lVee) {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (hab : Integrable (fun y ↦ y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ y ^ (2 * a - 1)) β) :
    let K := fwdRate kB (uniformThreshold lVee) a b β; let ν := fwdMeasure β a b
    (∀ m₁ m₂, Integrable (K m₂) (ν m₁)) ∧
      dominantEigenvalue (transmissionMatrix K ν) = basicReproU kB lVee β a b := by
  have hLu : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β →
      Integrable (fun y ↦ uniformThreshold lVee y * y ^ γ) β := fun hγ ↦ by
    simpa [uniformThreshold_apply] using hγ.const_mul lVee
  rcases transmissionMatrix_fwd_entries hβ kB (uniformThreshold lVee) a b ha hb
      (hLu hab) (hLu h2b) (hLu h2a) with ⟨hint, hII, -, hdiag, hIO, hOI⟩
  refine ⟨hint, ?_⟩
  rw [dominantEigenvalue_of_diag_eq hdiag, hII, hIO, hOI]
  simp only [uniformThreshold_apply, integral_const_mul, ← cityMoment_def,
    basicReproU_def, reproFactorU_def, show 1 + 2 * b = 2 * b + 1 by ring]
  have hp : kB * (cityMoment β a / cityMoment β (1 + b)) * (lVee * cityMoment β (2 * b + 1)) *
      (kB * (cityMoment β (1 + b) / cityMoment β a) * (lVee * cityMoment β (2 * a - 1))) =
      (kB * lVee) ^ 2 * (cityMoment β (2 * a - 1) * cityMoment β (2 * b + 1)) := by
    field_simp [(cityMoment_pos hβ ha).ne', (cityMoment_pos hβ hb).ne']
  rw [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hkB hlVee)]; ring

/-- Identification of the forward dominant eigenvalue under `(P)` with `basicReproP`. -/
theorem dominantEigenvalue_fwd_proportionalThreshold_eq_basicReproP {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0) {kB pVee : ℝ} (hkB : 0 ≤ kB)
    (hpVee : 0 ≤ pVee) {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (h1ab : Integrable (fun y ↦ y ^ (1 + a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (2 + 2 * b)) β) (h2a : Integrable (fun y ↦ y ^ (2 * a)) β) :
    let K := fwdRate kB (proportionalThreshold pVee) a b β; let ν := fwdMeasure β a b
    (∀ m₁ m₂, Integrable (K m₂) (ν m₁)) ∧
      dominantEigenvalue (transmissionMatrix K ν) = basicReproP kB pVee β a b := by
  have hLp : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ (1 + γ)) β →
      Integrable (fun y ↦ proportionalThreshold pVee y * y ^ γ) β := fun {γ} hγ ↦
    (hγ.const_mul pVee).congr ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ by
      dsimp only; rw [proportionalThreshold_apply, Real.rpow_add hy, Real.rpow_one]; ring)
  rcases transmissionMatrix_fwd_entries hβ kB (proportionalThreshold pVee) a b ha hb
      (hLp (by simpa [add_assoc] using h1ab))
      (hLp (by simpa [show 1 + (1 + 2 * b) = 2 + 2 * b by ring] using h2b))
      (hLp (by simpa [show 1 + (2 * a - 1) = 2 * a by ring] using h2a)) with
    ⟨hint, hII, -, hdiag, hIO, hOI⟩
  refine ⟨hint, ?_⟩
  have hpow : ∀ γ : ℝ, ∫ y, pVee * y * y ^ γ ∂β = pVee * cityMoment β (1 + γ) := fun γ ↦ by
    rw [cityMoment_def, ← integral_const_mul]; exact integral_congr_ae
      ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ by
        dsimp only; rw [Real.rpow_add hy, Real.rpow_one]; ring)
  rw [dominantEigenvalue_of_diag_eq hdiag, hII, hIO, hOI]
  simp only [proportionalThreshold_apply, hpow, basicReproP_def, reproFactorP_def,
    show 1 + (a + b) = 1 + a + b by ring, show 1 + (1 + 2 * b) = 2 + 2 * b by ring,
    show 1 + (2 * a - 1) = 2 * a by ring]
  have hp : kB * (cityMoment β a / cityMoment β (1 + b)) * (pVee * cityMoment β (2 + 2 * b)) *
      (kB * (cityMoment β (1 + b) / cityMoment β a) * (pVee * cityMoment β (2 * a))) =
      (kB * pVee) ^ 2 * (cityMoment β (2 * a) * cityMoment β (2 + 2 * b)) := by
    field_simp [(cityMoment_pos hβ ha).ne', (cityMoment_pos hβ hb).ne']
  rw [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hkB hpVee)]; ring

/-- Coincidence of both eigenvalues between backward and forward transmission matrices. -/
theorem backward_transmissionMatrix_eigenvalues_eq_forward {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0) (kB : ℝ) {L : ℝ → ℝ}
    (hL_meas : Measurable L) (hL_pos : ∀ y > 0, 0 < L y) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hLb : Integrable (fun y ↦ L y * y ^ b) β) (hLa : Integrable (fun y ↦ L y * y ^ (a - 1)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) :
    let Kb := bwdRate kB L a b β; let νb := bwdMeasure β L a b
    let Kf := fwdRate kB L a b β; let νf := fwdMeasure β a b
    (∀ m₁ m₂, Integrable (Kb m₂) (νb m₁)) ∧ (∀ m₁ m₂, Integrable (Kf m₂) (νf m₁)) ∧
      dominantEigenvalue (transmissionMatrix Kb νb) =
        dominantEigenvalue (transmissionMatrix Kf νf) ∧
      subdominantEigenvalue (transmissionMatrix Kb νb) =
        subdominantEigenvalue (transmissionMatrix Kf νf) := by
  have hbw : ∀ {γ : ℝ}, Integrable (fun y ↦ L y * y ^ γ) β → {g : ℝ → ℝ} →
      Integrable (fun y ↦ (L y * y ^ γ) * g y) β →
      Integrable g (β.weighted fun y ↦ Real.toNNReal (L y * y ^ γ)) := fun {γ} hγ {g} hg ↦ by
    have hpos := ae_pos_of_Iic_zero hβ
    have hZ := (ofReal_integral_eq_lintegral_ofReal hγ
      (hpos.mono fun y hy ↦ (mul_pos (hL_pos y hy) (Real.rpow_pos_of_pos hy γ)).le)).symm
    have hZp := integral_pos_on_Ioi hβ
      (fun y hy ↦ mul_pos (hL_pos y hy) (Real.rpow_pos_of_pos hy γ)) hγ
    have hm : Measurable (fun y : ℝ ↦ Real.toNNReal (L y * y ^ γ)) :=
      (hL_meas.mul (measurable_id.pow_const γ)).real_toNNReal
    rw [Measure.integrable_weighted_iff hm.aemeasurable
      (by simp only [ENNReal.ofNNReal_toNNReal, hZ]; exact ENNReal.ofReal_pos.mpr hZp)
      (by simp only [ENNReal.ofNNReal_toNNReal, hZ]; exact ENNReal.ofReal_ne_top)]
    exact hg.congr (hpos.mono fun y hy ↦ by
      simp [NNReal.smul_def, Real.coe_toNNReal _
        (mul_pos (hL_pos y hy) (Real.rpow_pos_of_pos hy γ)).le])
  have hbw_mul : ∀ {u v s Z : ℝ}, u + v = s → Integrable (fun y ↦ L y * y ^ s) β →
      Integrable (fun y ↦ (L y * y ^ u) * (kB * y ^ v * Z)) β := fun {u v s Z} huv hs ↦
    (hs.const_mul (kB * Z)).congr ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ by
      dsimp only; rw [← rpow_mul_pos hy huv]; ring)
  have hint_b : ∀ m₁ m₂, Integrable (bwdRate kB L a b β m₂) (bwdMeasure β L a b m₁) :=
    fun m₁ m₂ ↦ by
      cases m₁ <;> cases m₂ <;> simp only [bwdMeasure_inside, bwdMeasure_outside,
        bwdInsideMeasure_def, bwdOutsideMeasure_def, bwdRate_inside, bwdRate_outside,
        bwdInsideRate_def, bwdOutsideRate_def]
      · exact hbw hLa (hbw_mul (by ring) hab)
      · exact hbw hLa (hbw_mul (by ring) h2a)
      · exact hbw hLb (hbw_mul (by ring) h2b)
      · exact hbw hLb (hbw_mul (add_comm b a) hab)
  have hw : ∀ γ : ℝ, Integrable (fun y ↦ L y * y ^ γ) β → ∀ f : ℝ → ℝ,
      ∫ x, f x ∂β.weighted (fun y ↦ Real.toNNReal (L y * y ^ γ)) =
        (∫ x, L x * x ^ γ * f x ∂β) / ∫ z, L z * z ^ γ ∂β := fun γ hγ f ↦
    integral_weighted_toNNReal hβ (hL_meas.mul (measurable_id.pow_const γ))
      (fun y hy ↦ mul_pos (hL_pos y hy) (Real.rpow_pos_of_pos hy γ)) hγ f
  have hm : ∀ u v s Z : ℝ, u + v = s →
      ∫ x, L x * x ^ u * (kB * x ^ v * Z) ∂β = (kB * Z) * ∫ x, L x * x ^ s ∂β := fun u v s Z h ↦ by
    rw [← integral_const_mul]; exact integral_congr_ae ((ae_pos_of_Iic_zero hβ).mono fun x hx ↦ by
      dsimp only; rw [← rpow_mul_pos hx h]; ring)
  have hZb := (integral_pos_on_Ioi hβ
    (fun y hy ↦ mul_pos (hL_pos y hy) (Real.rpow_pos_of_pos hy b)) hLb).ne'
  have hZa := (integral_pos_on_Ioi hβ
    (fun y hy ↦ mul_pos (hL_pos y hy) (Real.rpow_pos_of_pos hy _)) hLa).ne'
  have bII : transmissionMatrix (bwdRate kB L a b β) (bwdMeasure β L a b) .inside .inside =
      kB * ∫ x, L x * x ^ (a + b) ∂β := by
    rw [transmissionMatrix_apply, bwdMeasure_inside, bwdInsideMeasure_def, bwdRate_inside,
      bwdInsideRate_def, hw (a - 1) hLa, hm (a - 1) (1 + b) (a + b) _ (by ring)]; field_simp [hZa]
  have bOO : transmissionMatrix (bwdRate kB L a b β) (bwdMeasure β L a b) .outside .outside =
      kB * ∫ x, L x * x ^ (a + b) ∂β := by
    rw [transmissionMatrix_apply, bwdMeasure_outside, bwdOutsideMeasure_def, bwdRate_outside,
      bwdOutsideRate_def, hw b hLb, hm b a (a + b) _ (by ring)]; field_simp [hZb]
  have bIO : transmissionMatrix (bwdRate kB L a b β) (bwdMeasure β L a b) .inside .outside =
      kB * ((∫ z, L z * z ^ b ∂β) / ∫ z, L z * z ^ (a - 1) ∂β) * ∫ x, L x * x ^ (2 * a - 1) ∂β := by
    rw [transmissionMatrix_apply, bwdMeasure_inside, bwdInsideMeasure_def, bwdRate_outside,
      bwdOutsideRate_def, hw (a - 1) hLa, hm (a - 1) a (2 * a - 1) _ (by ring)]; ring
  have bOI : transmissionMatrix (bwdRate kB L a b β) (bwdMeasure β L a b) .outside .inside =
      kB * ((∫ z, L z * z ^ (a - 1) ∂β) / ∫ z, L z * z ^ b ∂β) * ∫ x, L x * x ^ (1 + 2 * b) ∂β := by
    rw [transmissionMatrix_apply, bwdMeasure_outside, bwdOutsideMeasure_def, bwdRate_inside,
      bwdInsideRate_def, hw b hLb, hm b (1 + b) (1 + 2 * b) _ (by ring)]; ring
  rcases transmissionMatrix_fwd_entries hβ kB L a b ha hb hab h2b h2a with
    ⟨hint_f, fII, -, hd_f, fIO, fOI⟩
  have hp : transmissionMatrix (bwdRate kB L a b β) (bwdMeasure β L a b) .inside .outside *
        transmissionMatrix (bwdRate kB L a b β) (bwdMeasure β L a b) .outside .inside =
      transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .inside .outside *
        transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) .outside .inside := by
    rw [bIO, bOI, fIO, fOI]
    field_simp [hZa, hZb, (cityMoment_pos hβ ha).ne', (cityMoment_pos hβ hb).ne']
  exact ⟨hint_b, hint_f, by rw [dominantEigenvalue_of_diag_eq (bII.trans bOO.symm),
      dominantEigenvalue_of_diag_eq hd_f, bII, fII, hp],
    by rw [subdominantEigenvalue_of_diag_eq (bII.trans bOO.symm),
      subdominantEigenvalue_of_diag_eq hd_f, bII, fII, hp]⟩

/-- Leading probability eigenmeasure `\mathfrak{q}_0 = q_0^I \nu_I + q_0^O \nu_O`. -/
def leadingEigenmeasure (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (q0Vec (transmissionMatrix K ν) .inside) • ν .inside +
    ENNReal.ofReal (q0Vec (transmissionMatrix K ν) .outside) • ν .outside

lemma leadingEigenmeasure_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) :
    leadingEigenmeasure K ν = ENNReal.ofReal (q0Vec (transmissionMatrix K ν) .inside) • ν .inside +
      ENNReal.ofReal (q0Vec (transmissionMatrix K ν) .outside) • ν .outside := by rfl

/-- Leading positive eigenfunction `(h_0^I / \lambda_0) K_I(x) + (h_0^O / \lambda_0) K_O(x)`. -/
def leadingEigenfunction (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (x : ℝ) : ℝ :=
  (h0Vec (transmissionMatrix K ν) .inside / dominantEigenvalue (transmissionMatrix K ν)) *
      K .inside x +
    (h0Vec (transmissionMatrix K ν) .outside / dominantEigenvalue (transmissionMatrix K ν)) *
      K .outside x

lemma leadingEigenfunction_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) :
    leadingEigenfunction K ν = fun x ↦
      (h0Vec (transmissionMatrix K ν) .inside / dominantEigenvalue (transmissionMatrix K ν)) *
          K .inside x +
        (h0Vec (transmissionMatrix K ν) .outside / dominantEigenvalue (transmissionMatrix K ν)) *
          K .outside x := by rfl

@[simp] lemma leadingEigenfunction_apply (K : InfectionMode → ℝ → ℝ)
    (ν : InfectionMode → Measure ℝ) (x : ℝ) : leadingEigenfunction K ν x =
      (h0Vec (transmissionMatrix K ν) .inside / dominantEigenvalue (transmissionMatrix K ν)) *
          K .inside x +
        (h0Vec (transmissionMatrix K ν) .outside / dominantEigenvalue (transmissionMatrix K ν)) *
          K .outside x := by rfl

/-- Mode-integrable function `f` non-zero on `(0, ∞)` with `(T f)(x) = \mu f(x)` on `(0, ∞)`. -/
def IsTransferEigenfunction (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (μ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ m, Integrable f (ν m)) ∧ (∃ x > 0, f x ≠ 0) ∧ ∀ x > 0, transferOp K ν f x = μ * f x

@[simp] lemma isTransferEigenfunction_iff (K : InfectionMode → ℝ → ℝ)
    (ν : InfectionMode → Measure ℝ) (μ : ℝ) (f : ℝ → ℝ) : IsTransferEigenfunction K ν μ f ↔
      (∀ m, Integrable f (ν m)) ∧ (∃ x > 0, f x ≠ 0) ∧ ∀ x > 0, transferOp K ν f x = μ * f x := by
  rfl

private lemma integral_leadingEigenmeasure {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} (hqI : 0 ≤ q0Vec (transmissionMatrix K ν) .inside)
    (hqO : 0 ≤ q0Vec (transmissionMatrix K ν) .outside) {f : ℝ → ℝ}
    (hf : ∀ m, Integrable f (ν m)) : ∫ x, f x ∂leadingEigenmeasure K ν =
      q0Vec (transmissionMatrix K ν) .inside * (∫ x, f x ∂ν .inside) +
        q0Vec (transmissionMatrix K ν) .outside * (∫ x, f x ∂ν .outside) := by
  rw [leadingEigenmeasure_def,
    integral_add_measure ((hf .inside).smul_measure ENNReal.ofReal_ne_top)
      ((hf .outside).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hqI, ENNReal.toReal_ofReal hqO, smul_eq_mul, smul_eq_mul]

/-- Leading probability eigenmeasure and quasi-stationary distribution for `transferOp`. -/
theorem leadingEigenmeasure_spec {K : InfectionMode → ℝ → ℝ} {ν : InfectionMode → Measure ℝ}
    [∀ m, IsProbabilityMeasure (ν m)] (hK_nn : ∀ m₁ m₂, 0 ≤ᵐ[ν m₁] K m₂)
    (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁)) (hW : ∀ m₁ m₂, 0 < transmissionMatrix K ν m₁ m₂)
    (hdiag : transmissionMatrix K ν .inside .inside = transmissionMatrix K ν .outside .outside) :
    let W := transmissionMatrix K ν
    IsProbabilityMeasure (leadingEigenmeasure K ν) ∧
      dualTransferMeasure K ν (leadingEigenmeasure K ν) =
        ENNReal.ofReal (dominantEigenvalue W) • leadingEigenmeasure K ν ∧
      (dualTransferMeasure K ν (leadingEigenmeasure K ν) Set.univ)⁻¹ •
          dualTransferMeasure K ν (leadingEigenmeasure K ν) = leadingEigenmeasure K ν := by
  let W := transmissionMatrix K ν
  rcases q0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hq_pos, hq_sum, hq_l, -⟩
  have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW hdiag).1
  have hprob : IsProbabilityMeasure (leadingEigenmeasure K ν) := ⟨by
    rw [leadingEigenmeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (hq_pos .inside).le (hq_pos .outside).le, hq_sum, ENNReal.ofReal_one]⟩
  have hlint : ∀ m, ∫⁻ x, ENNReal.ofReal (K m x) ∂leadingEigenmeasure K ν =
      ENNReal.ofReal (dominantEigenvalue W) * ENNReal.ofReal (q0Vec W m) := fun m ↦ by
    rw [leadingEigenmeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (hK_int .inside m) (hK_nn .inside m),
      ← ofReal_integral_eq_lintegral_ofReal (hK_int .outside m) (hK_nn .outside m),
      ← transmissionMatrix_apply, ← transmissionMatrix_apply,
      ← ENNReal.ofReal_mul (hq_pos .inside).le, ← ENNReal.ofReal_mul (hq_pos .outside).le,
      ← ENNReal.ofReal_add (mul_nonneg (hq_pos .inside).le (hW .inside m).le)
        (mul_nonneg (hq_pos .outside).le (hW .outside m).le),
      show q0Vec W .inside * W .inside m + q0Vec W .outside * W .outside m =
        dominantEigenvalue W * q0Vec W m by
        have hm := congr_fun hq_l m
        simp only [Matrix.mulVec, dotProduct, sum_infectionMode, Matrix.transpose_apply,
          Pi.smul_apply, smul_eq_mul] at hm
        change W .inside m * q0Vec W .inside + W .outside m * q0Vec W .outside =
          dominantEigenvalue W * q0Vec W m at hm
        linarith,
      ENNReal.ofReal_mul hdom_pos.le]
  have hdual : dualTransferMeasure K ν (leadingEigenmeasure K ν) =
      ENNReal.ofReal (dominantEigenvalue W) • leadingEigenmeasure K ν := by
    rw [dualTransferMeasure_def, sum_infectionMode, hlint .inside, hlint .outside,
      leadingEigenmeasure_def, smul_add, smul_smul, smul_smul]
  refine ⟨hprob, hdual, ?_⟩; have := hprob
  rw [hdual, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hdom_pos).ne' ENNReal.ofReal_ne_top, one_smul]

private lemma linearComb_transferOp_eq {K : InfectionMode → ℝ → ℝ} {ν : InfectionMode → Measure ℝ}
    (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁)) {μ : ℝ} (hμ : μ ≠ 0) {u : InfectionMode → ℝ}
    (hu : transmissionMatrix K ν *ᵥ u = μ • u) :
    let g := fun x ↦ (u .inside / μ) * K .inside x + (u .outside / μ) * K .outside x
    (∀ m, Integrable g (ν m)) ∧ (∀ m, ∫ y, g y ∂ν m = u m) ∧ ∀ x, transferOp K ν g x = μ * g x := by
  let g := fun x ↦ (u .inside / μ) * K .inside x + (u .outside / μ) * K .outside x
  have heval : ∀ m, ∫ y, g y ∂ν m = u m := fun m ↦ by
    dsimp [g]; rw [integral_add ((hK_int m .inside).const_mul _) ((hK_int m .outside).const_mul _),
      integral_const_mul, integral_const_mul, ← transmissionMatrix_apply,
      ← transmissionMatrix_apply]
    have hm : transmissionMatrix K ν m .inside * u .inside +
        transmissionMatrix K ν m .outside * u .outside = μ * u m := by
      simpa [Matrix.mulVec, dotProduct, sum_infectionMode] using congr_fun hu m
    calc u .inside / μ * transmissionMatrix K ν m .inside +
          u .outside / μ * transmissionMatrix K ν m .outside
      _ = (transmissionMatrix K ν m .inside * u .inside +
            transmissionMatrix K ν m .outside * u .outside) / μ := by ring
      _ = u m := by rw [hm]; exact mul_div_cancel_left₀ _ hμ
  exact ⟨fun m ↦ ((hK_int m .inside).const_mul _).add ((hK_int m .outside).const_mul _), heval,
    fun x ↦ by rw [transferOp_apply, heval .inside, heval .outside]; dsimp [g]; field_simp [hμ]⟩

/-- Measurability, positivity, eigenfunction, and unit integral of `leadingEigenfunction`. -/
theorem leadingEigenfunction_spec {K : InfectionMode → ℝ → ℝ} {ν : InfectionMode → Measure ℝ}
    (hK_meas : ∀ m, Measurable (K m)) (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁))
    (hW : ∀ m₁ m₂, 0 < transmissionMatrix K ν m₁ m₂)
    (hdiag : transmissionMatrix K ν .inside .inside = transmissionMatrix K ν .outside .outside) :
    let W := transmissionMatrix K ν
    Measurable (leadingEigenfunction K ν) ∧
      (∀ x, 0 < K .inside x → 0 < K .outside x → 0 < leadingEigenfunction K ν x) ∧
      (∀ x, transferOp K ν (leadingEigenfunction K ν) x =
        dominantEigenvalue W * leadingEigenfunction K ν x) ∧
      ∫ x, leadingEigenfunction K ν x ∂leadingEigenmeasure K ν = 1 := by
  rcases q0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hq_pos, -, -, -⟩
  rcases h0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hh_pos, hdot, hmul⟩
  have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW hdiag).1
  rcases linearComb_transferOp_eq hK_int hdom_pos.ne' hmul with ⟨hint_h0, hint_m, heig⟩
  refine ⟨?_, fun x hI hO ↦ ?_, fun x ↦ by rw [leadingEigenfunction_def]; exact heig x, ?_⟩
  · rw [leadingEigenfunction_def]
    exact ((hK_meas .inside).const_mul _).add ((hK_meas .outside).const_mul _)
  · rw [leadingEigenfunction_apply]
    exact add_pos (mul_pos (div_pos (hh_pos .inside) hdom_pos) hI)
      (mul_pos (div_pos (hh_pos .outside) hdom_pos) hO)
  · rw [leadingEigenfunction_def,
      integral_leadingEigenmeasure (hq_pos .inside).le (hq_pos .outside).le hint_h0,
      hint_m .inside, hint_m .outside]
    simpa [dotProduct, sum_infectionMode] using hdot

/-- Every non-zero eigenvalue of `transferOp` on `(0, ∞)` is an eigenvalue of `W`. -/
theorem transferOp_nonzero_eigenvalue_eq {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁)) {μ : ℝ} (hμ : μ ≠ 0)
    {f : ℝ → ℝ} (hf : IsTransferEigenfunction K ν μ f) :
    μ = dominantEigenvalue (transmissionMatrix K ν) ∨
      μ = subdominantEigenvalue (transmissionMatrix K ν) := by
  rcases hf with ⟨_, ⟨x₀, hx₀, hfx₀⟩, heig⟩
  let W := transmissionMatrix K ν; let v : InfectionMode → ℝ := fun m ↦ ∫ y, f y ∂ν m
  have hv_ne : v .inside ≠ 0 ∨ v .outside ≠ 0 := by
    by_contra! h; have h0 := heig x₀ hx₀; rw [transferOp_apply] at h0
    change K .inside x₀ * v .inside + K .outside x₀ * v .outside = μ * f x₀ at h0
    rw [h.1, h.2, mul_zero, mul_zero, add_zero] at h0; exact (mul_ne_zero hμ hfx₀) h0.symm
  have hWv : ∀ m, W m .inside * v .inside + W m .outside * v .outside = μ * v m := fun m ↦ by
    have hae : f =ᵐ[ν m] fun y ↦ μ⁻¹ * (K .inside y * v .inside + K .outside y * v .outside) :=
      (ae_pos_of_Iic_zero (hν0 m)).mono fun y hy ↦ by
        have hy_eq := heig y hy; rw [transferOp_apply] at hy_eq
        change K .inside y * v .inside + K .outside y * v .outside = μ * f y at hy_eq
        dsimp only; rw [hy_eq, inv_mul_cancel_left₀ hμ]
    have hi := integral_congr_ae hae
    rw [integral_const_mul,
      integral_add ((hK_int m .inside).mul_const _) ((hK_int m .outside).mul_const _),
      integral_mul_const, integral_mul_const, ← transmissionMatrix_apply,
      ← transmissionMatrix_apply] at hi
    change v m = μ⁻¹ * (W m .inside * v .inside + W m .outside * v .outside) at hi
    have hm := congrArg (μ * ·) hi; rwa [mul_inv_cancel_left₀ hμ, eq_comm] at hm
  have hI := hWv .inside; have hO := hWv .outside
  have hchar : (W .inside .inside - μ) * (W .outside .outside - μ) -
      W .inside .outside * W .outside .inside = 0 :=
    hv_ne.elim (fun hvI ↦ mul_right_cancel₀ hvI
        (by linear_combination (W .outside .outside - μ) * hI - W .inside .outside * hO))
      (fun hvO ↦ mul_right_cancel₀ hvO
        (by linear_combination -W .outside .inside * hI + (W .inside .inside - μ) * hO))
  have hsq : (μ - (W .inside .inside + W .outside .outside) / 2) ^ 2 =
      (W .inside .inside - W .outside .outside) ^ 2 / 4 + W .inside .outside * W .outside .inside :=
    by linear_combination hchar
  have hdisc : 0 ≤ (W .inside .inside - W .outside .outside) ^ 2 / 4 +
      W .inside .outside * W .outside .inside := by rw [← hsq]; exact sq_nonneg _
  have hfac : (μ - dominantEigenvalue W) * (μ - subdominantEigenvalue W) = 0 := by
    rw [dominantEigenvalue_def, subdominantEigenvalue_def]; nlinarith [Real.sq_sqrt hdisc]
  exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp

private def q1Vec (W : Matrix InfectionMode InfectionMode ℝ) : InfectionMode → ℝ
  | .inside => q0Vec W .inside | .outside => -q0Vec W .outside

private def h1Vec (W : Matrix InfectionMode InfectionMode ℝ) : InfectionMode → ℝ
  | .inside => h0Vec W .inside | .outside => -h0Vec W .outside

/-- Subdominant remainder `(h_1^I / \lambda_1) K_I(x) + (h_1^O / \lambda_1) K_O(x)`. -/
def subdominantEigenfunction (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (x : ℝ) : ℝ :=
  (h1Vec (transmissionMatrix K ν) .inside / subdominantEigenvalue (transmissionMatrix K ν)) *
      K .inside x +
    (h1Vec (transmissionMatrix K ν) .outside / subdominantEigenvalue (transmissionMatrix K ν)) *
      K .outside x

private lemma h1Vec_mulVec {W : Matrix InfectionMode InfectionMode ℝ}
    (hdiag : W .inside .inside = W .outside .outside)
    (hIO : 0 < W .inside .outside) (hOI : 0 < W .outside .inside) :
    W *ᵥ h1Vec W = subdominantEigenvalue W • h1Vec W := by
  have hsIO := Real.sqrt_pos.mpr hIO; have hsOI := Real.sqrt_pos.mpr hOI
  ext m; rw [subdominantEigenvalue_of_diag_eq hdiag, Real.sqrt_mul hIO.le]
  cases m <;> simp only [Matrix.mulVec, dotProduct, sum_infectionMode, h1Vec,
    h0Vec_inside, h0Vec_outside, Pi.smul_apply, smul_eq_mul, ← hdiag] <;>
    field_simp [hsIO.ne', hsOI.ne'] <;> nlinarith [Real.sq_sqrt hIO.le, Real.sq_sqrt hOI.le]

private lemma mulVec_pow_twoByTwo_eq {W : Matrix InfectionMode InfectionMode ℝ}
    (hdiag : W .inside .inside = W .outside .outside)
    (hIO : 0 < W .inside .outside) (hOI : 0 < W .outside .inside) (n : ℕ) (v : InfectionMode → ℝ) :
    (W ^ n) *ᵥ v = (dominantEigenvalue W ^ n * (q0Vec W ⬝ᵥ v)) • h0Vec W +
      (subdominantEigenvalue W ^ n * (q1Vec W ⬝ᵥ v)) • h1Vec W := by
  have hsIO := Real.sqrt_pos.mpr hIO; have hsOI := Real.sqrt_pos.mpr hOI
  induction n with
  | zero =>
    ext m; cases m <;> {
      simp only [pow_zero, Matrix.one_mulVec, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, sum_infectionMode, q1Vec, h1Vec, q0Vec_inside, q0Vec_outside,
        h0Vec_inside, h0Vec_outside]
      field_simp [hsIO.ne', hsOI.ne', (add_pos hsOI hsIO).ne']; ring }
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, (h0Vec_spec hdiag hIO hOI).2.2, h1Vec_mulVec hdiag hIO hOI,
      smul_smul, smul_smul, pow_succ, pow_succ]
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Existence of eigenfunctions of `transferOp` for `dominantEigenvalue` and non-zero
`subdominantEigenvalue`. -/
theorem exists_transferEigenfunction_of_pos {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁))
    (hW : ∀ m₁ m₂, 0 < transmissionMatrix K ν m₁ m₂)
    (hdiag : transmissionMatrix K ν .inside .inside = transmissionMatrix K ν .outside .outside) :
    let W := transmissionMatrix K ν
    IsTransferEigenfunction K ν (dominantEigenvalue W) (leadingEigenfunction K ν) ∧
      (subdominantEigenvalue W ≠ 0 →
        IsTransferEigenfunction K ν (subdominantEigenvalue W) (subdominantEigenfunction K ν)) := by
  let W := transmissionMatrix K ν
  rcases h0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hh_pos, -, hmul0⟩
  have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW hdiag).1
  have mk_eig : ∀ {μ : ℝ} (hμ : μ ≠ 0) {u : InfectionMode → ℝ}, W *ᵥ u = μ • u → u .inside ≠ 0 →
      IsTransferEigenfunction K ν μ
        (fun x ↦ (u .inside / μ) * K .inside x + (u .outside / μ) * K .outside x) := by
    intro μ hμ u hu hu0; rcases linearComb_transferOp_eq hK_int hμ hu with ⟨hint, heval, heig⟩
    refine ⟨hint, ?_, fun x _ ↦ heig x⟩; by_contra! hz; apply hu0
    rw [← heval .inside, integral_congr_ae
      ((ae_pos_of_Iic_zero (hν0 .inside)).mono fun x hx ↦ hz x hx), integral_zero]
  exact ⟨by rw [leadingEigenfunction_def]; exact mk_eig hdom_pos.ne' hmul0 (hh_pos .inside).ne',
    fun hsub ↦ mk_eig hsub (h1Vec_mulVec hdiag (hW .inside .outside) (hW .outside .inside))
      (hh_pos .inside).ne'⟩

/-- Exact spectral convergence (`\lambda_0^{-k} (T^k f)(x) - h_0(x) \langle \mathfrak{q}_0 \mid f
\rangle = (\lambda_1 / \lambda_0)^k h_1(x) \langle \mathfrak{q}_1 \mid f \rangle`) with signed
measure and pointwise remainder bounds for all `1 ≤ k` in the forward epidemic model. -/
theorem transferOp_spectral_convergence {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB) {L : ℝ → ℝ} (hL : ∀ y > 0, 0 < L y)
    {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) :
    let K := fwdRate kB L a b β; let ν := fwdMeasure β a b; let W := transmissionMatrix K ν
    ∃ (h₁ : ℝ → ℝ) (q₁ : SignedMeasure ℝ) (C : ℝ), 0 < C ∧
      (∀ x > 0, |h₁ x| ≤ C * max (K .inside x) (K .outside x)) ∧
      q₁.totalVariation ≤ ENNReal.ofReal C • (ν .inside ⊔ ν .outside) ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ {f : ℝ → ℝ}, (∀ m, Integrable f (ν m)) → ∀ x : ℝ,
        (dominantEigenvalue W) ^ (-(k : ℤ)) * (transferOp K ν)^[k] f x -
            leadingEigenfunction K ν x * (∫ y, f y ∂leadingEigenmeasure K ν) =
          (subdominantEigenvalue W / dominantEigenvalue W) ^ k * h₁ x * (∫ᵛ y, f y ∂<•q₁) := by
  set K := fwdRate kB L a b β; set ν := fwdMeasure β a b; set W := transmissionMatrix K ν
  have hW_eq : transmissionMatrix (fwdRate kB L a b β) (fwdMeasure β a b) = W := rfl
  have hWK : transmissionMatrix K ν = W := rfl
  have : ∀ m, IsProbabilityMeasure (ν m) := isProb_fwdMeasure hβ ha hb
  have hW := transmissionMatrix_fwd_pos hβ hkB hL ha hb hab h2b h2a
  have hdiag := (transmissionMatrix_fwd_entries hβ kB L a b ha hb hab h2b h2a).2.2.2.1
  simp only [hW_eq] at hW hdiag
  rcases q0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hq_pos, hq_sum, -, -⟩
  have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW hdiag).1
  let q₁ : SignedMeasure ℝ :=
    q1Vec W .inside • (ν .inside).toSignedMeasure + q1Vec W .outside • (ν .outside).toSignedMeasure
  let C : ℝ := max 1 (|h1Vec W .inside / subdominantEigenvalue W| +
    |h1Vec W .outside / subdominantEigenvalue W|)
  refine ⟨subdominantEigenfunction K ν, q₁, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ?_, ?_, ?_⟩
  · intro x hx
    have hKI : 0 ≤ K .inside x := by
      dsimp only [K]; rw [fwdRate_inside, fwdInsideRate_apply]
      exact (mul_pos (mul_pos (mul_pos hkB (div_pos (hL x hx) hx))
        (Real.rpow_pos_of_pos hx a)) (cityMoment_pos hβ hb)).le
    have hKO : 0 ≤ K .outside x := by
      dsimp only [K]; rw [fwdRate_outside, fwdOutsideRate_apply]
      exact (mul_pos (mul_pos (mul_pos hkB (hL x hx))
        (Real.rpow_pos_of_pos hx b)) (cityMoment_pos hβ ha)).le
    have hstep : |subdominantEigenfunction K ν x| ≤
        |h1Vec W .inside / subdominantEigenvalue W| * K .inside x +
          |h1Vec W .outside / subdominantEigenvalue W| * K .outside x := by
      dsimp [subdominantEigenfunction]; simp only [hWK]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hKI, abs_of_nonneg hKO])
    refine hstep.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hKI.trans (le_max_left _ _))))
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (K .inside x) (K .outside x))
        (abs_nonneg (h1Vec W .inside / subdominantEigenvalue W)),
      mul_le_mul_of_nonneg_left (le_max_right (K .inside x) (K .outside x))
        (abs_nonneg (h1Vec W .outside / subdominantEigenvalue W))]
  · rw [SignedMeasure.totalVariation_eq_variation]; refine VectorMeasure.variation_add_le.trans ?_
    rw [VectorMeasure.variation_smul, VectorMeasure.variation_smul,
      Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]
    intro s; simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    have h1 : (‖q1Vec W .inside‖₊ : ℝ≥0∞) = ENNReal.ofReal (q0Vec W .inside) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
      dsimp [q1Vec]; rw [abs_of_nonneg (hq_pos .inside).le]
    have h2 : (‖q1Vec W .outside‖₊ : ℝ≥0∞) = ENNReal.ofReal (q0Vec W .outside) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
      dsimp [q1Vec]; rw [abs_neg, abs_of_nonneg (hq_pos .outside).le]
    rw [h1, h2]
    refine (add_le_add (mul_le_mul' le_rfl (Measure.le_iff'.mp (le_sup_left (b := ν .outside)) s))
      (mul_le_mul' le_rfl (Measure.le_iff'.mp (le_sup_right (a := ν .inside)) s))).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (hq_pos .inside).le (hq_pos .outside).le, hq_sum]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  · intro k hk f hf x; let v : InfectionMode → ℝ := fun m ↦ ∫ y, f y ∂ν m
    have hq1_int : (∫ᵛ y, f y ∂<•q₁) = q1Vec W ⬝ᵥ v := by
      have hi : ∀ m, ((ν m).toSignedMeasure).Integrable f := fun m ↦ by
        simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hf m
      rw [VectorMeasure.integral_add_vectorMeasure
          ((hi .inside).smul_vectorMeasure _) ((hi .outside).smul_vectorMeasure _),
        VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_smul_vectorMeasure,
        VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
      simp [dotProduct, sum_infectionMode, v]
    rw [(iterate_transferOp_eq_dotProduct (integrable_fwdRate_fwdMeasure hβ kB ha hb hab h2b h2a)
          hk f hf x).2,
        integral_leadingEigenmeasure (by simp only [hWK]; exact (hq_pos .inside).le)
          (by simp only [hWK]; exact (hq_pos .outside).le) hf, hq1_int]
    simp only [leadingEigenfunction_apply, subdominantEigenfunction, hWK, hW_eq]
    change (dominantEigenvalue W) ^ (-(k : ℤ)) * ((fun m ↦ K m x) ⬝ᵥ ((W ^ (k - 1)) *ᵥ v)) -
        ((h0Vec W .inside / dominantEigenvalue W) * K .inside x +
          (h0Vec W .outside / dominantEigenvalue W) * K .outside x) *
          (q0Vec W .inside * v .inside + q0Vec W .outside * v .outside) =
      (subdominantEigenvalue W / dominantEigenvalue W) ^ k *
        ((h1Vec W .inside / subdominantEigenvalue W) * K .inside x +
          (h1Vec W .outside / subdominantEigenvalue W) * K .outside x) * (q1Vec W ⬝ᵥ v)
    rw [zpow_neg, zpow_natCast]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [Nat.succ_sub_one, mulVec_pow_twoByTwo_eq hdiag (hW .inside .outside) (hW .outside .inside)]
    by_cases hsub : subdominantEigenvalue W = 0
    · cases n with
      | succ m =>
        simp [hsub, pow_succ, dotProduct, sum_infectionMode]; field_simp [hdom_pos.ne']; ring
      | zero =>
        rcases (cauchy_schwarz_fwd hβ hkB hL ha hb hab h2b h2a).2 (by simpa [hW_eq] using hsub)
          with ⟨hIO_OI, hv_eq⟩
        simp only [hW_eq] at hIO_OI
        have hq_eq : q0Vec W .inside = q0Vec W .outside := by
          simp only [q0Vec_inside, q0Vec_outside, hIO_OI]
        have hq1v : q1Vec W ⬝ᵥ v = 0 := by
          simp [dotProduct, sum_infectionMode, q1Vec, hq_eq,
            show v .outside = v .inside from hv_eq f]
        rw [hq1v]
        simp only [hsub, zero_div, zero_pow (Nat.succ_ne_zero 0), zero_mul, mul_zero, pow_zero,
          one_mul, zero_smul, Pi.zero_apply, add_zero, dotProduct, sum_infectionMode, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; field_simp [hdom_pos.ne']; ring
    · simp only [dotProduct, sum_infectionMode, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        pow_succ, div_pow]; field_simp [hdom_pos.ne', hsub]; ring

/-- Asymptotic growth rate `((T^k 1)(x))^{1/k} \to \lambda_0` (`reproductionLimit = \lambda_0`) and
normalized convergence `\lambda_0^{-k} (T^k 1)(x) \to h_0(x)`. -/
theorem reproductionLimit_fwd_eq_dominantEigenvalue {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL : ∀ y > 0, 0 < L y) {a b : ℝ} (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) {x : ℝ} (hx : 0 < x) :
    let K := fwdRate kB L a b β; let ν := fwdMeasure β a b; let W := transmissionMatrix K ν
    Tendsto (fun k : ℕ ↦ (dominantEigenvalue W) ^ (-(k : ℤ)) * (transferOp K ν)^[k] (fun _ ↦ 1) x)
        Filter.atTop (𝓝 (leadingEigenfunction K ν x)) ∧
      Tendsto (fun k : ℕ ↦ ((transferOp K ν)^[k] (fun _ ↦ 1) x) ^ ((1 : ℝ) / (k : ℝ)))
        Filter.atTop (𝓝 (dominantEigenvalue W)) ∧
      reproductionLimit K ν x = dominantEigenvalue W := by
  let K := fwdRate kB L a b β; let ν := fwdMeasure β a b; let W := transmissionMatrix K ν
  have : ∀ m, IsProbabilityMeasure (ν m) := isProb_fwdMeasure hβ ha hb
  have hKp : ∀ {y : ℝ}, 0 < y → ∀ m, 0 < K m y := fun {y} hy m ↦ by
    dsimp only [K]; cases m
    · rw [fwdRate_inside, fwdInsideRate_apply]
      exact mul_pos (mul_pos (mul_pos hkB (div_pos (hL y hy) hy))
        (Real.rpow_pos_of_pos hy a)) (cityMoment_pos hβ hb)
    · rw [fwdRate_outside, fwdOutsideRate_apply]
      exact mul_pos (mul_pos (mul_pos hkB (hL y hy))
        (Real.rpow_pos_of_pos hy b)) (cityMoment_pos hβ ha)
  have hKm : ∀ m, Measurable (K m) := fun m ↦ by
    dsimp only [K]; cases m
    · rw [fwdRate_inside, fwdInsideRate_def]; exact ((measurable_const.mul
        (hL_meas.div measurable_id)).mul (measurable_id.pow_const a)).mul measurable_const
    · rw [fwdRate_outside, fwdOutsideRate_def]; exact ((measurable_const.mul hL_meas).mul
        (measurable_id.pow_const b)).mul measurable_const
  have hKi := integrable_fwdRate_fwdMeasure hβ kB ha hb hab h2b h2a
  have hW := transmissionMatrix_fwd_pos hβ hkB hL ha hb hab h2b h2a
  have hdiag := (transmissionMatrix_fwd_entries hβ kB L a b ha hb hab h2b h2a).2.2.2.1
  rcases dominantEigenvalue_pos_and_spectralRadius hW hdiag with ⟨hdom_pos, -, hnorm_lt, -⟩
  have : IsProbabilityMeasure (leadingEigenmeasure K ν) :=
    (leadingEigenmeasure_spec (fun m₁ m₂ ↦ (ae_pos_of_Iic_zero
      (fwdMeasure_Iic_zero hβ a b m₁)).mono fun _ hy ↦ (hKp hy m₂).le) hKi hW hdiag).1
  have hh0_pos :=
    (leadingEigenfunction_spec hKm hKi hW hdiag).2.1 x (hKp hx .inside) (hKp hx .outside)
  rcases transferOp_spectral_convergence hβ hkB hL ha hb hab h2b h2a with ⟨h₁, q₁, _, -, -, -, hSDT⟩
  have hr : |subdominantEigenvalue W / dominantEigenvalue W| < 1 := by
    rw [abs_div, abs_of_pos hdom_pos, div_lt_one hdom_pos]; simpa [Real.norm_eq_abs] using hnorm_lt
  let cr := h₁ x * ∫ᵛ _ : ℝ, (1 : ℝ) ∂<•q₁
  have hlim1 : Tendsto
      (fun k : ℕ ↦ (dominantEigenvalue W) ^ (-(k : ℤ)) * (transferOp K ν)^[k] (fun _ ↦ 1) x)
      Filter.atTop (𝓝 (leadingEigenfunction K ν x)) := by
    have h1 := tendsto_const_nhds (x := leadingEigenfunction K ν x) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul (tendsto_const_nhds (x := cr)))
    rw [zero_mul, add_zero] at h1; refine h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have h := hSDT hk (fun _ ↦ integrable_const (1 : ℝ)) x
    simp only [integral_const, probReal_univ, one_smul, mul_one] at h; dsimp [cr]; linarith
  have hlim2 : Tendsto (fun k : ℕ ↦ ((transferOp K ν)^[k] (fun _ ↦ 1) x) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (𝓝 (dominantEigenvalue W)) := by
    let u := fun k : ℕ ↦ (dominantEigenvalue W) ^ (-(k : ℤ)) * (transferOp K ν)^[k] (fun _ ↦ 1) x
    have hurpow : Tendsto (fun k : ℕ ↦ (u k) ^ ((1 : ℝ) / (k : ℝ))) Filter.atTop (𝓝 1) := by
      have h := hlim1.rpow ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop) (Or.inl hh0_pos.ne')
      rwa [Real.rpow_zero] at h
    have hm := (tendsto_const_nhds (x := dominantEigenvalue W)).mul hurpow; rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hlim1.eventually (lt_mem_nhds hh0_pos)] with k hk huk
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
    have heq : (transferOp K ν)^[k] (fun _ ↦ 1) x = (dominantEigenvalue W) ^ k * u k := by
      dsimp [u]; rw [zpow_neg, zpow_natCast, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero k hdom_pos.ne'), one_mul]
    rw [heq, Real.mul_rpow (pow_nonneg hdom_pos.le k) huk.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hdom_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  exact ⟨hlim1, hlim2, hlim2.limUnder_eq⟩

/-- Counterexample on `paretoMeasure 1 3` (`\phi = 4`) under `proportionalThreshold 1`: all entries
of `W` are finite, yet `leadingEigenfunction` is unbounded and no bounded non-zero eigenfunction
exists for `μ ≠ 0`. -/
theorem pareto_proportional_leadingEigenfunction_unbounded :
    let β := paretoMeasure 1 3; let L := proportionalThreshold 1
    let K := fwdRate 1 L 1 0 β; let ν := fwdMeasure β 1 0
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧
      Integrable (fun y ↦ y ^ (1 : ℝ)) β ∧ Integrable (fun y ↦ y ^ (1 + (0 : ℝ))) β ∧
      Integrable (fun y ↦ L y * y ^ ((1 : ℝ) + 0)) β ∧
      Integrable (fun y ↦ L y * y ^ (1 + 2 * (0 : ℝ))) β ∧
      Integrable (fun y ↦ L y * y ^ (2 * (1 : ℝ) - 1)) β ∧
      (∀ M : ℝ, ∃ x > 0, M < leadingEigenfunction K ν x) ∧
      ∀ {μ : ℝ}, μ ≠ 0 → ∀ {f : ℝ → ℝ}, (∃ M, ∀ x > 0, ‖f x‖ ≤ M) →
        ¬ ((∃ x > 0, f x ≠ 0) ∧ ∀ x > 0, transferOp K ν f x = μ * f x) := by
  let β := paretoMeasure 1 3; let L := proportionalThreshold 1
  let K := fwdRate 1 L 1 0 β; let ν := fwdMeasure β 1 0
  have hprob : IsProbabilityMeasure β :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hβ : β (Set.Iic 0) = 0 := by
    have hae := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 3; rw [ae_iff] at hae
    exact measure_mono_null (show Set.Iic (0 : ℝ) ⊆ {x : ℝ | ¬ x ∈ Set.Ici (1 : ℝ)} from
      fun x hx h1 ↦ by change x ≤ 0 at hx; change 1 ≤ x at h1; linarith) hae
  have hr1 : Integrable (fun y : ℝ ↦ y ^ (1 : ℝ)) β :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num) 1).mpr
      (by norm_num)
  have hr2 : Integrable (fun y : ℝ ↦ y ^ (2 : ℝ)) β :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num) 2).mpr
      (by norm_num)
  have hLi : ∀ {γ : ℝ}, γ = 1 → Integrable (fun y ↦ L y * y ^ γ) β := by
    rintro _ rfl; refine hr2.congr ((ae_pos_of_Iic_zero hβ).mono fun y hy ↦ ?_)
    dsimp [L]; rw [proportionalThreshold_apply, one_mul,
      show y ^ (2 : ℝ) = y ^ (1 + 1 : ℝ) by norm_num, Real.rpow_add hy, Real.rpow_one]
  have hb : Integrable (fun y ↦ y ^ (1 + (0 : ℝ))) β := by simpa using hr1
  have hab := hLi (γ := (1 : ℝ) + 0) (by ring)
  have h2b := hLi (γ := 1 + 2 * (0 : ℝ)) (by ring)
  have h2a := hLi (γ := 2 * (1 : ℝ) - 1) (by ring)
  have hKx : ∀ {x : ℝ}, 0 < x →
      K .inside x = cityMoment β 1 * x ∧ K .outside x = cityMoment β 1 * x := fun {x} hx ↦
    ⟨by simp [K, L, hx.ne', mul_comm], by simp [K, L, mul_comm]⟩
  refine ⟨hprob, hβ, hr1, hb, hab, h2b, h2a, ?_, ?_⟩
  · have hW := transmissionMatrix_fwd_pos hβ zero_lt_one (fun y hy ↦ by simp [L, hy])
      hr1 hb hab h2b h2a
    have hdiag := (transmissionMatrix_fwd_entries hβ 1 L 1 0 hr1 hb hab h2b h2a).2.2.2.1
    rcases h0Vec_spec hdiag (hW .inside .outside) (hW .outside .inside) with ⟨hh_pos, -, -⟩
    have hdom_pos := (dominantEigenvalue_pos_and_spectralRadius hW hdiag).1
    let W := transmissionMatrix K ν
    let c0 := (h0Vec W .inside / dominantEigenvalue W +
      h0Vec W .outside / dominantEigenvalue W) * cityMoment β 1
    have hc0 : 0 < c0 := mul_pos (add_pos (div_pos (hh_pos .inside) hdom_pos)
      (div_pos (hh_pos .outside) hdom_pos)) (cityMoment_pos hβ hr1)
    intro M; have hx : 0 < (max M 0 + 1) / c0 := div_pos (by positivity) hc0
    refine ⟨(max M 0 + 1) / c0, hx, ?_⟩; change M < leadingEigenfunction K ν ((max M 0 + 1) / c0)
    rw [leadingEigenfunction_apply, (hKx hx).1, (hKx hx).2, show
      (h0Vec W .inside / dominantEigenvalue W) * (cityMoment β 1 * ((max M 0 + 1) / c0)) +
        (h0Vec W .outside / dominantEigenvalue W) * (cityMoment β 1 * ((max M 0 + 1) / c0)) =
        c0 * ((max M 0 + 1) / c0) by dsimp [c0]; ring, mul_div_cancel₀ _ hc0.ne']
    linarith [le_max_left M 0]
  · rintro μ hμ f ⟨M, hM⟩ ⟨⟨x₀, hx₀, hfx₀⟩, heig⟩
    let c := μ⁻¹ * (cityMoment β 1 * ((∫ y, f y ∂ν .inside) + ∫ y, f y ∂ν .outside))
    have hfx : ∀ {x : ℝ}, 0 < x → f x = c * x := fun {x} hx ↦ by
      have h := congrArg (μ⁻¹ * ·) (heig x hx)
      change μ⁻¹ * transferOp K ν f x = μ⁻¹ * (μ * f x) at h
      rw [transferOp_apply, (hKx hx).1, (hKx hx).2, inv_mul_cancel_left₀ hμ] at h
      dsimp [c]; linear_combination -h
    have hc_abs : 0 < |c| := abs_pos.mpr fun hc0 ↦ hfx₀ (by rw [hfx hx₀, hc0, zero_mul])
    have hx₁ : 0 < (max M 0 + 1) / |c| := div_pos (by positivity) hc_abs; have hb1 := hM _ hx₁
    rw [hfx hx₁, Real.norm_eq_abs, abs_mul, abs_of_pos hx₁, mul_div_cancel₀ _ hc_abs.ne'] at hb1
    linarith [le_max_left M 0]

/-- Three-city counterexample: on the uniform probability distribution over `{1, 2, 4}`, `0` is a
bounded measurable eigenvalue of `transferOp` while `W.det < 0`. -/
theorem threeCity_zero_eigenvalue_not_matrix_eigenvalue :
    let β : Measure ℝ := (1 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 2 +
      (1 / 3 : ℝ≥0∞) • Measure.dirac 4
    let K := fwdRate 1 (proportionalThreshold 1) 2 0 β; let ν := fwdMeasure β 2 0
    let W := transmissionMatrix K ν
    let f : ℝ → ℝ := fun y ↦ if y = 1 then 8 else if y = 2 then -6 else if y = 4 then 1 else 0
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧ Measurable f ∧ (∀ y, ‖f y‖ ≤ 8) ∧
      IsTransferEigenfunction K ν 0 f ∧
      W.det < 0 ∧ dominantEigenvalue W ≠ 0 ∧ subdominantEigenvalue W ≠ 0 := by
  let β : Measure ℝ := (1 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 2 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 4
  let K := fwdRate 1 (proportionalThreshold 1) 2 0 β; let ν := fwdMeasure β 2 0
  let W := transmissionMatrix K ν
  let f : ℝ → ℝ := fun y ↦ if y = 1 then 8 else if y = 2 then -6 else if y = 4 then 1 else 0
  have hprob : IsProbabilityMeasure β := ⟨by
    simp only [β, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hβ : β (Set.Iic 0) = 0 := by simp [β, Measure.dirac_apply' _ measurableSet_Iic]
  have hd : ∀ (c : ℝ) (g : ℝ → ℝ), Integrable g ((1 / 3 : ℝ≥0∞) • Measure.dirac c) := fun c g ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint : ∀ g : ℝ → ℝ, Integrable g β := fun g ↦
    ((hd 1 g).add_measure (hd 2 g)).add_measure (hd 4 g)
  have heval : ∀ g : ℝ → ℝ, ∫ y, g y ∂β = (g 1 + g 2 + g 4) / 3 := fun g ↦ by
    rw [integral_add_measure ((hd 1 g).add_measure (hd 2 g)) (hd 4 g),
      integral_add_measure (hd 1 g) (hd 2 g)]; simp [integral_smul_measure, integral_dirac]; ring
  have hf_meas : Measurable f := Measurable.ite (measurableSet_singleton 1) measurable_const
    (Measurable.ite (measurableSet_singleton 2) measurable_const
      (Measurable.ite (measurableSet_singleton 4) measurable_const measurable_const))
  have hf_nu : ∀ m, Integrable f (ν m) := fun m ↦ by
    dsimp only [ν]; cases m <;> simp [fwdMeasure_inside, fwdMeasure_outside, fwdInsideMeasure_def,
      fwdOutsideMeasure_def, integrable_powerBias_iff hβ (hint _), hint]
  have heig : IsTransferEigenfunction K ν 0 f :=
    ⟨hf_nu, ⟨1, zero_lt_one, by norm_num [f]⟩, fun x _ ↦ by
      rw [transferOp_apply,
        show ∫ y, f y ∂ν .inside = 0 by
          dsimp only [ν]; rw [fwdMeasure_inside, fwdInsideMeasure_def,
            integral_powerBias_eq hβ (hint _), heval]; norm_num [f],
        show ∫ y, f y ∂ν .outside = 0 by
          dsimp only [ν]; rw [fwdMeasure_outside, fwdOutsideMeasure_def,
            integral_powerBias_eq hβ (hint _), heval]; norm_num [f]]; ring⟩
  rcases transmissionMatrix_fwd_entries hβ 1 (proportionalThreshold 1) 2 0
      (hint _) (hint _) (hint _) (hint _) (hint _) with ⟨-, hII, -, hdiag, hIO, hOI⟩
  change W .inside .inside = _ at hII; change W .inside .inside = W .outside .outside at hdiag
  have hII_val : W .inside .inside = 73 / 3 := by rw [hII, heval]; norm_num
  have hprod_val : W .inside .outside * W .outside .inside = 637 := by
    change transmissionMatrix _ _ .inside .outside * transmissionMatrix _ _ .outside .inside = _
    rw [hIO, hOI, cityMoment_def, cityMoment_def, heval, heval, heval, heval]
    norm_num [proportionalThreshold_apply]
  let e : InfectionMode ≃ Fin 2 :=
    { toFun | .inside => 0 | .outside => 1, invFun | 0 => .inside | 1 => .outside
      left_inv m := by cases m <;> rfl, right_inv i := by fin_cases i <;> rfl }
  have hdet : W.det < 0 := by
    rw [← Matrix.det_reindex_self e W, Matrix.det_fin_two]
    change W .inside .inside * W .outside .outside - W .inside .outside * W .outside .inside < 0
    rw [hII_val, ← hdiag, hII_val, hprod_val]; norm_num
  exact ⟨hprob, hβ, hf_meas, fun y ↦ by dsimp [f]; split_ifs <;> norm_num, heig, hdet,
    by rw [dominantEigenvalue_of_diag_eq hdiag, hII_val, hprod_val]
       exact (add_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).ne',
    by rw [subdominantEigenvalue_of_diag_eq hdiag, hII_val, hprod_val]
       linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (73 / 3 : ℝ) ^ 2 < 637)]⟩

end

end Papers.arxiv_2402_03100
