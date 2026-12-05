module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantia Yarahmadian, Maryam Rahmani,
   Michael Mazzola, "A Novel Wavelet-base Algorithm for Reconstruction of the Time-Domain
   Impulse Response from Band-limited Scattering Parameters with Applications", arXiv:2412.09633
   (v1), https://arxiv.org/abs/2412.09633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.DiffOp
public import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.Alternation
public import PaperLib.Analysis.Fourier.ContinuousWavelet.Reconstruction
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.HaarTangent
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential-Sum Chebyshev Alternation and Section 10 Benchmark Signal

This module formalizes Sections 9–10 of Yarahmadian, Rahmani, and Mazzola (`arXiv:2412.09633v1`):

1. **Section 9 Chebyshev alternation lemma** (Eqs. (54)–(55)):
   bridging `V_n(ℝ)` (`ExponentialSumApprox.ExponentialSumSpace n`) and the uniform interval norm
   `ExponentialSumApprox.uniformIntervalNorm` to the Braess–Rice–Kammler equioscillation
   equivalence `sec9_chebyshev_alternation_lemma` and its canonical `NormedSpace.metricProjSet`
   characterization `sec9_chebyshev_alternation_metricProjSet_iff` in `C(Set.Icc 0 b, ℝ)`.
2. **Section 10 benchmark signal** (Eq. (56)):
   $$f(t) = \sum_{n=1}^{10} \frac{1}{n} t^n e^{-n |t|},$$
   proving both:
   * `benchmarkSignal_mem_L1_and_L2`: `t ↦ (benchmarkSignal t : ℂ)` belongs to
     `L¹(ℝ) ∩ L²(ℝ)`, feeding directly into Section 5's truncated CWT reconstruction theorem
     (`benchmarkSignal_cwt_reconstruct_tendsto`);
   * `benchmarkSignal_rightHalf_mem_exponentialSumSpace`: on `t ≥ 0`, `benchmarkSignal` agrees
     with `benchmarkSignalPos`, which lies in `ExponentialSumApprox.ExponentialSumSpace 65` via
     annihilation by `∏_{k=1}^{10} (D + k)^{k+1}` (`∑_{k=1}^{10} (k + 1) = 65`).

In Section 9's Lemma (`RYM10.tex:698–700`), the hypotheses `ContinuousOn F (Set.Icc 0 b)`
(written `F ∈ [0, b]` in the preprint) and `1 ≤ k ≤ n` are explicitly included here (see
`AlgorithmErrataCounterexamples.lean` and `README.md#formalization-notes`). In Eq. (56)
(`RYM10.tex:708`), the formalization uses the `1/n`-weighted definition matching the expanded RHS
sum, with the sigma LHS discrepancy documented in `erratum_eq56_sum_missing_inv_n`
(`AlgorithmErrataCounterexamples.lean` and `README.md#formalization-notes`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_09633

open ExponentialSumApprox Filter MeasureTheory Real
open scoped BigOperators ContDiff Topology

/-! ### 1. Section 9 Exponential-Sum Chebyshev Alternation Theorem (Eqs. (54)–(55)) -/

/-- The family `V_n(ℝ)` from Eq. (54) coincides with `ExponentialSumSpace n`. -/
theorem paperExpSumSpace_eq (n : ℕ) :
    {Y : ℝ → ℝ | ContDiff ℝ n Y ∧ ∃ lam : List ℝ, lam.length = n ∧ applyDiffPoly lam Y = 0} =
      ExponentialSumSpace n := by
  ext Y
  exact mem_exponentialSumSpace_iff.symm

/-- Every `k`-term exponential sum with `k ≤ n` belongs to `V_n(ℝ)` (`ExponentialSumSpace n`). -/
theorem sum_exp_mem_V_n {k n : ℕ} (hkn : k ≤ n) (a lam : Fin k → ℝ) :
    (fun t ↦ ∑ i, a i * Real.exp (lam i * t)) ∈ ExponentialSumSpace n :=
  mem_exponentialSumSpace_of_sum_exp hkn a lam

/-- Section 9 Chebyshev alternation lemma (`RYM10.tex:698–700`): for `F ∈ C([0, b])` with
`0 < b` and `Y(t) = ∑_{i=1}^k a_i e^{λ_i t}` (`1 ≤ k ≤ n`, `λ_1 < ⋯ < λ_k`, `a_i ≠ 0`), `Y` is
the unique best uniform approximation to `F` on `[0, b]` from `V_n(ℝ)` iff `F - Y` alternates
at least `n + k` times on `[0, b]` (at `n + k + 1` strictly increasing nodes). Note:
`RYM10.tex:698–700` omits `ContinuousOn F` (`F ∈ [0, b]`) and `1 ≤ k ≤ n`, both repaired here
(counterexamples in `AlgorithmErrataCounterexamples.lean` / `README.md#formalization-notes`). -/
theorem sec9_chebyshev_alternation_lemma {b : ℝ} (hb : 0 < b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 b))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0) :
    IsUniqueBestUniformApprox (ExponentialSumSpace n) F
        (fun t ↦ ∑ i, a i * Real.exp (lam i * t)) 0 b ↔
      AlternatesAtLeast (n + k) (fun t ↦ F t - ∑ i, a i * Real.exp (lam i * t)) 0 b :=
  uniqueBestUniformApprox_exponentialSumSpace_iff hb hF hk hkn hlam ha

/-- Canonical `NormedSpace.metricProjSet` characterization for Section 9's Chebyshev alternation
lemma (`RYM10.tex:698–700`) on `C(Set.Icc 0 b, ℝ)` and `exponentialSumSubspaceOn n 0 b`. Note:
`RYM10.tex:698–700` omits `ContinuousOn F` (`F ∈ [0, b]`) and `1 ≤ k ≤ n`, both repaired here
(counterexamples in `AlgorithmErrataCounterexamples.lean` / `README.md#formalization-notes`). -/
theorem sec9_chebyshev_alternation_metricProjSet_iff {b : ℝ} (hb : 0 < b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 b))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0) :
    let Y : ℝ → ℝ := fun t ↦ ∑ i, a i * Real.exp (lam i * t)
    NormedSpace.metricProjSet (exponentialSumSubspaceOn n 0 b)
        ⟨(Set.Icc 0 b).domRestrict F, hF.domRestrict⟩ =
      {⟨(Set.Icc 0 b).domRestrict Y,
        (Continuous.continuousOn (by continuity)).domRestrict⟩} ↔
      AlternatesAtLeast (n + k) (fun t ↦ F t - Y t) 0 b :=
  ExponentialSumApprox.metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff
    hb hF hk hkn hlam ha

/-! ### 2. Section 10 Benchmark Signal `f(t) = ∑_{n=1}^{10} (1/n) t^n e^{-n|t|}` (Eq. (56)) -/

/-- Section 10 benchmark signal (repaired Eq. (56), `RYM10.tex:708`):
`f(t) = ∑_{n=1}^{10} (1 / n) * t^n * exp(-n * |t|)`. This follows Eq. (56)'s expanded RHS and
`result2.png`; the sigma LHS of Eq. (56) omits `1/n` (refuted by `erratum_eq56_sum_missing_inv_n`
in `AlgorithmErrataCounterexamples.lean` and `README.md#formalization-notes`). -/
noncomputable def benchmarkSignal (t : ℝ) : ℝ :=
  ∑ n : Fin 10, (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
    Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))

theorem benchmarkSignal_def (t : ℝ) :
    benchmarkSignal t = ∑ n : Fin 10, (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|)) := by rfl

/-- Smooth right-half restriction `t ≥ 0` of `benchmarkSignal`. -/
noncomputable def benchmarkSignalPos (t : ℝ) : ℝ :=
  ∑ n : Fin 10, (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
    Real.exp (-(((n : ℕ) + 1 : ℝ) * t))

theorem benchmarkSignalPos_def (t : ℝ) :
    benchmarkSignalPos t = ∑ n : Fin 10, (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * t)) := by rfl

theorem benchmarkSignal_eq_pos_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    benchmarkSignal t = benchmarkSignalPos t := by
  simp only [benchmarkSignal_def, benchmarkSignalPos_def, abs_of_nonneg ht]

theorem continuous_benchmarkSignal : Continuous benchmarkSignal := by
  have hfn : benchmarkSignal = fun t ↦ ∑ n : Fin 10, (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|)) := by ext t; exact benchmarkSignal_def t
  rw [hfn]
  induction (Finset.univ : Finset (Fin 10)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact ((continuous_const.mul (continuous_pow _)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg)).add ih

private theorem integrable_pow_mul_exp_neg_mul_abs (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ t ^ k * Real.exp (-(a * |t|))) volume := by
  let g : ℝ → ℝ := fun t ↦ t ^ k * Real.exp (-(a * |t|))
  have hpos : IntegrableOn g (Set.Ioi 0) volume := by
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).congr_fun ?_ measurableSet_Ioi
    intro t ht; dsimp only [g]; rw [abs_of_pos ht]
  have hneg : IntegrableOn g (Set.Iio 0) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext t; simp [Set.mem_Ioi]
    have hcomp : IntegrableOn (g ∘ fun t : ℝ ↦ -t) ((fun t : ℝ ↦ -t) ⁻¹' Set.Iio 0) volume := by
      rw [hpre]
      have hconst : IntegrableOn (fun t : ℝ ↦ (-1 : ℝ) ^ k * (t ^ k * Real.exp (-(a * t))))
          (Set.Ioi 0) volume :=
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).const_mul ((-1 : ℝ) ^ k)
      refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      dsimp only [Function.comp_apply, g]
      rw [abs_neg, abs_of_pos ht, neg_pow t k, mul_assoc]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hic : IntegrableOn g (Set.Iic 0) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio' (by simp) (by finiteness)).mpr hneg
  have huniv : IntegrableOn g Set.univ volume := by rw [← Set.Iic_union_Ioi]; exact hic.union hpos
  exact integrableOn_univ.mp huniv

private theorem integrable_benchmarkTerm (n : Fin 10) :
    Integrable (fun t : ℝ ↦ (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))) volume := by
  have ha : (0 : ℝ) < ((n : ℕ) + 1 : ℝ) := by positivity
  simpa only [mul_assoc] using
    (integrable_pow_mul_exp_neg_mul_abs ((n : ℕ) + 1) ha).const_mul (((n : ℕ) + 1 : ℝ)⁻¹)

private theorem integrable_benchmarkTerm_sq (n : Fin 10) :
    Integrable (fun t : ℝ ↦ ((((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))) ^ 2) volume := by
  have ha : (0 : ℝ) < 2 * ((n : ℕ) + 1 : ℝ) := by positivity
  have heq : (fun t : ℝ ↦ ((((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))) ^ 2) =
      fun t : ℝ ↦ ((((n : ℕ) + 1 : ℝ)⁻¹) ^ 2) *
        (t ^ (2 * ((n : ℕ) + 1)) * Real.exp (-(2 * ((n : ℕ) + 1 : ℝ) * |t|))) := by
    ext t
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm ((n : ℕ) + 1) 2, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]; ring_nf
  rw [heq]
  exact (integrable_pow_mul_exp_neg_mul_abs (2 * ((n : ℕ) + 1)) ha).const_mul _

/-- The Section 10 benchmark signal belongs to `L¹(ℝ) ∩ L²(ℝ)`, making it a valid input to
Section 5's wavelet reconstruction theorem. -/
theorem benchmarkSignal_mem_L1_and_L2 :
    Integrable (fun t : ℝ ↦ (benchmarkSignal t : ℂ)) volume ∧
      MemLp (fun t : ℝ ↦ (benchmarkSignal t : ℂ)) 2 volume := by
  have hreal_int : Integrable benchmarkSignal volume := by
    have hfn : benchmarkSignal = fun t ↦ ∑ n : Fin 10, (((n : ℕ) + 1 : ℝ)⁻¹) *
        t ^ ((n : ℕ) + 1) * Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|)) := by
      ext t; exact benchmarkSignal_def t
    rw [hfn]
    induction (Finset.univ : Finset (Fin 10)) using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      convert (integrable_benchmarkTerm n).add ih using 1
      ext t; exact Finset.sum_insert hn
  refine ⟨hreal_int.ofReal, ?_⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (benchmarkSignal t : ℂ)) volume :=
    (Complex.continuous_ofReal.comp continuous_benchmarkSignal :
      Continuous (fun t : ℝ ↦ (benchmarkSignal t : ℂ))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsum_sq_int : Integrable (fun t : ℝ ↦ ∑ n : Fin 10,
      ((((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
        Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))) ^ 2) volume := by
    induction (Finset.univ : Finset (Fin 10)) using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      convert (integrable_benchmarkTerm_sq n).add ih using 1
      ext t; exact Finset.sum_insert hn
  have hdom : Integrable (fun t : ℝ ↦ (10 : ℝ) * ∑ n : Fin 10,
      ((((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
        Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))) ^ 2) volume := hsum_sq_int.const_mul 10
  refine hdom.mono'
    ((Continuous.pow (Complex.continuous_ofReal.comp continuous_benchmarkSignal).norm 2 :
      Continuous (fun t : ℝ ↦ ‖(benchmarkSignal t : ℂ)‖ ^ 2)).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  have hsq : ‖(benchmarkSignal t : ℂ)‖ ^ 2 = (benchmarkSignal t) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.norm_of_nonneg (sq_nonneg _), hsq, benchmarkSignal_def]
  simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 10)))
    (f := fun n ↦ (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) *
      Real.exp (-(((n : ℕ) + 1 : ℝ) * |t|))))

/-- Direct bridge to Section 5: truncated continuous wavelet reconstruction of `benchmarkSignal`
converges in `L²(ℝ)` for any `L¹(ℝ)` admissible mother wavelet `ψ`. -/
theorem benchmarkSignal_cwt_reconstruct_tendsto {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    (hadm : IsAdmissibleWavelet ψ) :
    Tendsto (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      ‖benchmarkSignal_mem_L1_and_L2.2.toLp (fun t : ℝ ↦ (benchmarkSignal t : ℂ)) -
        cwtTruncatedReconstruct ψ (fun t : ℝ ↦ (benchmarkSignal t : ℂ))
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖)
      (𝓝[>] 0 ×ˢ atTop ×ˢ atTop ×ˢ atBot ×ˢ atTop) (nhds 0) :=
  cwt_truncated_reconstruct_tendsto benchmarkSignal_mem_L1_and_L2.1 benchmarkSignal_mem_L1_and_L2.2
    hψ hadm

private theorem applyDiffFactor_exp_neg (α : ℝ) :
    applyDiffFactor α (fun t : ℝ ↦ t ^ 0 * Real.exp (-α * t)) = 0 := by
  ext t
  rw [applyDiffFactor_apply, Pi.zero_apply]
  have hd := ((hasDerivAt_id' t).const_mul (-α)).exp
  have hfun : (fun t : ℝ ↦ t ^ 0 * Real.exp (-α * t)) = fun t : ℝ ↦ Real.exp (-α * t) := by
    ext s; simp
  rw [hfun, hd.deriv]
  ring

private theorem applyDiffFactor_pow_succ_exp_neg (α : ℝ) (m : ℕ) :
    applyDiffFactor α (fun t : ℝ ↦ t ^ (m + 1) * Real.exp (-α * t)) =
      ((m + 1 : ℕ) : ℝ) • (fun t : ℝ ↦ t ^ m * Real.exp (-α * t)) := by
  ext t
  rw [applyDiffFactor_apply, Pi.smul_apply, smul_eq_mul]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
    simpa using hasDerivAt_pow (m + 1) t
  have hprod := hpow.mul ((hasDerivAt_id' t).const_mul (-α)).exp
  change deriv ((fun t : ℝ ↦ t ^ (m + 1)) * fun t : ℝ ↦ Real.exp (-α * t)) t +
      α * (t ^ (m + 1) * Real.exp (-α * t)) = ((m + 1 : ℕ) : ℝ) * (t ^ m * Real.exp (-α * t))
  rw [hprod.deriv]
  ring

private theorem applyDiffPoly_replicate_pow_exp (α : ℝ) : ∀ m : ℕ,
    applyDiffPoly (List.replicate (m + 1) α) (fun t : ℝ ↦ t ^ m * Real.exp (-α * t)) = 0
  | 0 => by
    rw [List.replicate_one, applyDiffPoly_cons, applyDiffPoly_nil, applyDiffFactor_exp_neg α]
  | m + 1 => by
    rw [List.replicate_succ, applyDiffPoly_cons, applyDiffFactor_pow_succ_exp_neg α m]
    have hcont : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ m * Real.exp (-α * t)) :=
      (contDiff_id.pow m).mul ((contDiff_const.mul contDiff_id).exp)
    rw [applyDiffPoly_smul hcont, applyDiffPoly_replicate_pow_exp α m, smul_zero]

private theorem applyDiffPoly_sum {ι : Type*} (s : Finset ι) (lam : List ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    applyDiffPoly lam (fun t ↦ ∑ i ∈ s, f i t) = fun t ↦ ∑ i ∈ s, applyDiffPoly lam (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = 0 := rfl
    simp [h0, applyDiffPoly_zero]
  | @insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun t ↦ ∑ i ∈ s, f i t) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hfun, applyDiffPoly_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    ext t; simp [Finset.sum_insert ha]

private noncomputable def benchmarkTermRoots (n : ℕ) : List ℝ :=
  List.replicate (n + 2) ((n : ℝ) + 1)

private noncomputable def benchmarkRoots : List ℝ :=
  (List.range 10).flatMap benchmarkTermRoots

private theorem benchmarkRoots_length : benchmarkRoots.length = 65 := by
  rw [benchmarkRoots, List.length_flatMap]
  simp [benchmarkTermRoots, List.range_succ]

/-- On `t ≥ 0`, `benchmarkSignal` agrees with `benchmarkSignalPos`, which lies in
`ExponentialSumSpace 65` since `∏_{k=1}^{10} (D + k)^{k+1}` annihilates `benchmarkSignalPos`
and `∑_{k=1}^{10} (k + 1) = 65`. -/
theorem benchmarkSignal_rightHalf_mem_exponentialSumSpace :
    benchmarkSignalPos ∈ ExponentialSumSpace 65 ∧
      ∀ t : ℝ, 0 ≤ t → benchmarkSignal t = benchmarkSignalPos t := by
  refine ⟨?_, fun _ ht ↦ benchmarkSignal_eq_pos_of_nonneg ht⟩
  rw [mem_exponentialSumSpace_iff]
  let term : Fin 10 → ℝ → ℝ := fun n t ↦
    (((n : ℕ) + 1 : ℝ)⁻¹) * t ^ ((n : ℕ) + 1) * Real.exp (-(((n : ℕ) + 1 : ℝ) * t))
  have hterm_cont : ∀ n : Fin 10, ContDiff ℝ ∞ (term n) := fun n ↦
    (contDiff_const.mul (contDiff_id.pow _)).mul ((contDiff_const.mul contDiff_id).neg.exp)
  have hpos_eq : benchmarkSignalPos = fun t ↦ ∑ n : Fin 10, term n t := by
    ext t; exact benchmarkSignalPos_def t
  have hpos_cont : ContDiff ℝ ∞ benchmarkSignalPos := by
    rw [hpos_eq]; exact ContDiff.sum fun n _ ↦ hterm_cont n
  refine ⟨hpos_cont.of_le (by simp), benchmarkRoots, benchmarkRoots_length, ?_⟩
  rw [hpos_eq, applyDiffPoly_sum Finset.univ benchmarkRoots term fun n _ ↦ hterm_cont n]
  have hterm_zero : ∀ n : Fin 10, applyDiffPoly benchmarkRoots (term n) = 0 := by
    intro n
    have hmem : n.1 ∈ List.range 10 := List.mem_range.mpr n.2
    obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hmem
    have hperm : benchmarkRoots.Perm
        (benchmarkTermRoots n.1 ++
          (l₁.flatMap benchmarkTermRoots ++ l₂.flatMap benchmarkTermRoots)) := by
      rw [benchmarkRoots, hl, List.flatMap_append, List.flatMap_cons]
      refine List.perm_append_comm.trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    rw [applyDiffPoly_perm hperm (hterm_cont n), applyDiffPoly_append]
    have hterm_smul : term n = (((n : ℕ) + 1 : ℝ)⁻¹) •
        fun t : ℝ ↦ t ^ ((n : ℕ) + 1) * Real.exp (-((n : ℝ) + 1) * t) := by
      ext t; dsimp only [term]; rw [Pi.smul_apply, smul_eq_mul, mul_assoc, neg_mul]
    have hbase : ContDiff ℝ ∞
        (fun t : ℝ ↦ t ^ ((n : ℕ) + 1) * Real.exp (-((n : ℝ) + 1) * t)) :=
      (contDiff_id.pow _).mul ((contDiff_const.mul contDiff_id).exp)
    rw [hterm_smul, applyDiffPoly_smul hbase]
    have hann := applyDiffPoly_replicate_pow_exp ((n : ℝ) + 1) ((n : ℕ) + 1)
    have hroots : benchmarkTermRoots n.1 = List.replicate ((n : ℕ) + 1 + 1) ((n : ℝ) + 1) := rfl
    rw [hroots, hann, smul_zero, applyDiffPoly_zero]
  ext t
  simp [hterm_zero]

end Papers.arxiv_2412_09633
