module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v2), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01100.CircularEstimator
public import Papers.arxiv_2404_01100.SemiInfiniteHansonWright

import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2404_01100.TransientAndExcitation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Counterexamples for Statement Discrepancies

This module formalizes concrete counterexamples on the system, sequence-space, and estimator
carriers witnessing the four statement discrepancies noted in the source text of
`arXiv:2404.01100v2`, under all standing assumptions of the respective results:

1. **Input-dimension factor $\sqrt{d_u}$ in the deterministic transient bound**: for $d_y = 1$,
   $d_u = 2$, $M = 1$, $N = 2$, $D_u = 1$, $\sigma_u = 3/5$, impulse response $g_1 = [1, 0]$
   ($g_t = 0$ for $t \ne 1$, strictly stable with $\|G\|_\star \le 1$), and $1$-periodic
   unit-norm inputs satisfying periodic excitation, the transient matrix at bin $k = 0$ satisfies
   $\|T_{0,2}\|_{\mathrm{op}} \ge 9/5 > \sqrt{2} \ge 2 \|G\|_\star D_u / \sqrt{N}$.
2. **Exponential wrapper in the semi-infinite Hanson–Wright MGF bound**: on an inhabited
   probability space with independent Rademacher innovations and nonzero finite-energy
   Hilbert–Schmidt operator $A$, the un-exponentiated bound fails at $\lambda = 0$ since the
   moment-generating function evaluates to $1 > 0$.
3. **Coordinate independence in the semi-infinite Hanson–Wright tail bound**: for $p = 2000$ on
   $\Omega = \mathbb{N} \to \mathrm{Bool} \times (\mathrm{Fin}\,p \to \mathbb{R})$, time-i.i.d.
   innovations $z_t = \eta_t \varepsilon_t$ (with $\eta_t \in \{0, \sqrt{2}\}$ uniform and
   independent Rademacher $\varepsilon_t$) are zero-mean, isotropic ($\mathbb{E}[z_t z_t^\top] =
   I_p$), and vector $(\sqrt{2})^2$-sub-Gaussian, yet for the $t = 0$ coordinate projection
   $A : \mathcal{L}_2(p) \to \mathbb{R}^p$ ($\|A\|_{\mathrm{op}} = 1$, $\|A\|_{\mathrm{F}}^2 =
   p$), $\mathbb{P}(|\|A(z)\|^2 - \mathbb{E}\|A(z)\|^2| > \frac{1}{2}\|A\|_{\mathrm{F}}^2) = 1$,
   exceeding the exponential Hanson–Wright right-hand side.
4. **Circular wraparound modulo $2\pi$ in the piecewise-constant estimator**: for any grid size
   $M > 0$ and horizon $N = 2M$, on the noiseless identity system $G(e^{j\omega}) = 1$
   ($\|G\|_\star = 0$) driven by a bounded $M$-periodic impulse train satisfying periodic
   excitation, the ETFE is exact on all $M$ grid frequencies and `naiveEstimator` has zero error
   at $\omega = 2\pi - \pi/(2M) \in [0, 2\pi)$, whereas the un-wrapped indicator sum
   `literalNaiveEstimator` vanishes there and incurs error $1$.

## Main declarations

* `Papers.«arxiv-2404.01100».erratum_deterministic_transient_missing_sqrt_du`
* `Papers.«arxiv-2404.01100».erratum_mgf_HW_missing_exp`
* `Papers.«arxiv-2404.01100».erratum_mgf_HW_missing_exp_inhabited`
* `Papers.«arxiv-2404.01100».erratum_coord_indep_counterexample`
* `Papers.«arxiv-2404.01100».literalNaiveEstimator`,
  `Papers.«arxiv-2404.01100».literalNaiveEstimator_def`
* `Papers.«arxiv-2404.01100».erratum_naive_estimator_missing_wraparound`

## Source correspondence

From `arXiv:2404.01100v2` (`sections/formulation.tex`, `sections/analysis.tex`,
`sections/appendix.tex`):

* `\label{lem:deterministic_transient}` (`sections/analysis.tex:62-67`):
  `erratum_deterministic_transient_missing_sqrt_du`.
* `\label{lem:mgf_HW}` (`sections/appendix.tex:73`): `erratum_mgf_HW_missing_exp`,
  `erratum_mgf_HW_missing_exp_inhabited`.
* `\label{assum:noise}`, `\label{thm:HW}`, `\label{lem:mgf_HW}`:
  `erratum_coord_indep_counterexample`.
* `\label{eq:naive_estimator}`, `\label{thm:sup_norm_guarantees}`
  (`sections/analysis.tex:107-119`): `literalNaiveEstimator`,
  `erratum_naive_estimator_missing_wraparound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology

namespace Papers.arxiv_2404_01100

/-! ### 1. Input-Dimension Factor in the Deterministic Transient Bound -/

section DeterministicTransientCounterexample

/-- Counterexample to the dimension-independent deterministic transient bound under strict
stability, uniform input boundedness, and periodic excitation: for $d_y = 1$, $d_u = 2$,
$M = 1$, and $N = 2$, the transient error matrix at bin $k = 0$ satisfies
$2 \|G\|_\star D_u / \sqrt{N} < \|T_{0,N}\|_{\mathrm{op}}$. -/
theorem erratum_deterministic_transient_missing_sqrt_du :
    ∃ (d_y d_u M N : ℕ) (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
      (u : Fin d_u → ℤ → Fin d_u → ℝ) (D_u : ℝ) (σ_u : Fin M → ℝ),
      IsStrictlyStable g ∧ IsBoundedInput u D_u ∧ IsPeriodicExcitation u M N σ_u ∧
        2 * strictStabilityNorm g * D_u / Real.sqrt (N : ℝ) <
          ‖transientMatrix g u N 0‖ := by
  set g1 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  set g : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun t ↦ if t = 1 then g1 else 0
  set u : Fin 2 → ℤ → Fin 2 → ℝ := fun i t j ↦
    if 0 ≤ t then
      if j = 0 then (-4 / 5 : ℝ) else if i = 0 then (3 / 5 : ℝ) else (-3 / 5 : ℝ)
    else
      if j = 0 then (1 : ℝ) else 0
  set σ_u : Fin 1 → ℝ := fun _ ↦ 3 / 5
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hg1_norm : ‖g1‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp only [one_mul, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, g1, Matrix.of_apply]
    simp only [↓reduceIte, h10, zero_mul, add_zero, one_mul, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.ofLp 1)])
  have hstar : strictStabilityNorm g ≤ 1 := by
    rw [strictStabilityNorm_def, tsum_eq_single (1 : ℕ) (fun t ht ↦ by simp [g, ht])]
    simpa [g] using hg1_norm
  refine ⟨1, 2, 1, 2, g, u, 1, σ_u, ?_, ?_, ?_, ?_⟩
  · rw [isStrictlyStable_iff]
    refine summable_of_ne_finset_zero (s := {1}) fun t ht ↦ ?_
    simp [g, show t ≠ 1 from fun h ↦ ht (Finset.mem_singleton.2 h)]
  · rw [isBoundedInput_iff]
    refine ⟨zero_lt_one, fun i t ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases i <;> by_cases ht : 0 ≤ t <;> simp [u, ht, h10] <;> norm_num
  · rw [isPeriodicExcitation_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun _ ↦ by norm_num [σ_u], ?_⟩
    · intro i t r; dsimp only [u]; split_ifs <;> first | rfl | omega
    · intro l
      fin_cases l
      dsimp only
      let U_tilde := stackedDft 1 (fun i t r ↦ (u i (t : ℤ) r : ℂ)) 0
      have hU_entry (r i : Fin 2) : U_tilde r i = (u i 0 r : ℂ) := by
        simp [U_tilde, stackedDft_apply, vecNormDft_def, normDft_def]
      have hdiag : U_tilde * U_tildeᴴ - ((σ_u 0 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal (fun r : Fin 2 ↦
            if r = 0 then ((23 / 25 : ℝ) : ℂ) else ((9 / 25 : ℝ) : ℂ)) := by
        ext r c
        fin_cases r <;> fin_cases c <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hU_entry, u, σ_u,
            h10] <;> norm_num
      change Matrix.PosSemidef
        (U_tilde * U_tildeᴴ - ((σ_u 0 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      rw [hdiag]
      refine Matrix.PosSemidef.diagonal fun r ↦ ?_
      fin_cases r <;> simp [Complex.le_def] <;> norm_num
  · have hbar (i : Fin 2) (t : ℤ) :
        noiselessOutput g u i t 0 = if 0 ≤ t - 1 then (-4 / 5 : ℝ) else 1 := by
      rw [noiselessOutput_def, tsum_eq_single (1 : ℕ) (fun s hs ↦ by simp [g, hs])]
      simp [g, g1, u, h10, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hG0 :
        freqResp g (2 * Real.pi * ((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = g1.map Complex.ofReal := by
      rw [freqResp_def, tsum_eq_single (1 : ℕ) (fun s hs ↦ by simp [g, hs])]; simp [g]
    have hT : transientMatrix g u 2 0 =
        Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ ((9 / 5 : ℂ) / (Real.sqrt 2 : ℂ)) := by
      ext r i
      rw [Subsingleton.elim r 0]
      rw [transientMatrix_def, Matrix.sub_apply, stackedRealDft_apply, hG0, Matrix.mul_apply,
        Fin.sum_univ_two, stackedRealDft_apply, stackedRealDft_apply, Matrix.of_apply]
      simp only [normDft_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
        Nat.cast_one, mul_zero, zero_div, mul_one, Complex.exp_zero, zero_add]
      rw [hbar i 0, hbar i 1]
      simp only [g1, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, h10, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, zero_mul, add_zero, u]
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
      norm_num; field_simp [hsqrt_ne]; ring
    have hT_norm : (9 / 5 : ℝ) ≤ ‖transientMatrix g u 2 0‖ := by
      let v : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 (fun _ : Fin 2 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ))
      have hv : ‖v‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [v, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hTv : ‖WithLp.toLp 2 (transientMatrix g u 2 0 *ᵥ v.ofLp)‖ = 9 / 5 := by
        rw [hT, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, v]
        have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
        have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hentry :
            (9 / 5 : ℂ) / (Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
              (9 / 5 : ℂ) / (Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
            ((9 / 5 : ℝ) : ℂ) := by
          push_cast; field_simp [hsqrt_ne]; rw [hsq]; ring
        rw [hentry, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hop := (transientMatrix g u 2 0).l2_opNorm_mulVec v
      change ‖WithLp.toLp 2 (transientMatrix g u 2 0 *ᵥ v.ofLp)‖ ≤
        ‖transientMatrix g u 2 0‖ * ‖v‖ at hop
      rwa [hTv, hv, mul_one] at hop
    have hlhs : 2 * strictStabilityNorm g * 1 / Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 / Real.sqrt 2 := by
      have hnum : (2 : ℝ) * strictStabilityNorm g * 1 ≤ 2 := by linarith
      simpa using div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg 2)
    have hlt : 2 / Real.sqrt 2 < 9 / 5 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      have hsqrt_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hlt hT_norm)

end DeterministicTransientCounterexample

/-! ### Shared Coordinate-Zero Projection on `L2Seq p` -/

section EvalZeroOperator

private noncomputable def evalZeroCLM (p : ℕ) : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
    1
    (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x 0)

private lemma evalZeroCLM_apply (p : ℕ) (x : L2Seq p) : evalZeroCLM p x = x 0 := rfl

private lemma evalZeroCLM_l2Basis (p : ℕ) (t : ℕ) (q : Fin p) :
    evalZeroCLM p (l2Basis p (t, q)) =
      if t = 0 then EuclideanSpace.single q (1 : ℝ) else 0 := by
  rw [evalZeroCLM_apply, l2Basis_apply]
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact lp.single_apply_ne 2 t _ (Ne.symm ht)

private lemma norm_evalZeroCLM_eq_one {p : ℕ} (hp : 0 < p) : ‖evalZeroCLM p‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let q₀ : Fin p := ⟨0, hp⟩
  have hb_norm : ‖l2Basis p (0, q₀)‖ = 1 := (l2Basis p).orthonormal.1 (0, q₀)
  have hev_norm : ‖evalZeroCLM p (l2Basis p (0, q₀))‖ = 1 := by
    simp only [evalZeroCLM_l2Basis, ↓reduceIte, EuclideanSpace.norm_eq]
    rw [Finset.sum_eq_single q₀]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ q₀) h
  have hle := (evalZeroCLM p).le_opNorm (l2Basis p (0, q₀))
  rwa [hev_norm, hb_norm, mul_one] at hle

private lemma evalZeroCLM_ne_zero {p : ℕ} (hp : 0 < p) : evalZeroCLM p ≠ 0 := by
  intro h0
  have h1 := norm_evalZeroCLM_eq_one hp
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma hilbertSchmidtEnergy_evalZeroCLM_ne_top (p : ℕ) :
    (evalZeroCLM p).hilbertSchmidtEnergy (l2Basis p) ≠ ⊤ := by
  rw [hilbertSchmidtEnergy_ne_top_iff_summable]
  refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
  simp [evalZeroCLM_l2Basis, show t ≠ 0 from fun h ↦ ht (Finset.mem_singleton.2 h)]

private lemma sq_hilbertSchmidtNorm_evalZeroCLM (p : ℕ) :
    (evalZeroCLM p).hilbertSchmidtNorm ^ 2 = (p : ℝ) := by
  rw [sq_hilbertSchmidtNorm_eq_tsum, tsum_eq_single (0 : ℕ)]
  · simp only [evalZeroCLM_l2Basis, ↓reduceIte, EuclideanSpace.inner_single_left, map_one,
      one_mul]
    have hsum : ∀ i ∈ (Finset.univ : Finset (Fin p)),
        (∑ q : Fin p, ((EuclideanSpace.single q (1 : ℝ)).ofLp i) ^ 2) = 1 := by
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl hsum]
    simp
  · intro t ht; simp [evalZeroCLM_l2Basis, ht]

private lemma semiInfiniteExt_evalZeroCLM {Ω : Type*} (p : ℕ)
    (z : ℕ → Fin p → Ω → ℝ) (ω : Ω) :
    semiInfiniteExt (evalZeroCLM p) z ω = WithLp.toLp 2 (fun q : Fin p ↦ z 0 q ω) := by
  rw [semiInfiniteExt_def]
  refine (tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_).limUnder_eq
  rw [partialSum_def, Finset.sum_eq_single 0]
  · ext r
    simp only [evalZeroCLM_l2Basis, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro t _ ht; simp [evalZeroCLM_l2Basis, ht]
  · intro h0; exact absurd (Finset.mem_range.2 hk) h0

end EvalZeroOperator

/-! ### 2. Exponential Wrapper in the Semi-Infinite Hanson–Wright MGF Bound -/

section MgfMissingExpCounterexample

/-- Counterexample to the un-exponentiated quadratic-form moment-generating function bound: for
every probability measure `P` and operator `A`, omitting `Real.exp` on the right-hand side fails
at `lam = 0` because `mgf _ P 0 = 1 > 0`. -/
theorem erratum_mgf_HW_missing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (K : ℝ) :
    ¬ (∀ lam : ℝ, 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| ≤ 1 →
        mgf (fun ω ↦ ‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P) P lam ≤
          36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) := by
  intro h
  have h0 := h 0 (by simp)
  simp only [mgf_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at h0
  linarith

/-- Inhabited witness satisfying all standing hypotheses of `mgf_semiInfinite_quadForm_le`
(`A ≠ 0`, finite Hilbert–Schmidt energy, `0 < K`, joint independence, and coordinate-wise
`K²`-sub-Gaussianity) for which the un-exponentiated MGF bound fails. -/
theorem erratum_mgf_HW_missing_exp_inhabited :
    ∃ (p d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
      (z : ℕ → Fin p → Ω → ℝ) (K : ℝ),
      0 < p ∧ 0 < d ∧ A ≠ 0 ∧
      A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤ ∧
      0 < K ∧
      iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P ∧
      (∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P) ∧
      ¬ (∀ lam : ℝ, 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| ≤ 1 →
          mgf (fun ω ↦ ‖semiInfiniteExt A z ω‖ ^ 2 -
              ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P) P lam ≤
            36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) := by
  let Ω := (ℕ × Fin 1) → ℝ
  let P : Measure Ω :=
    Measure.infinitePi (fun _ : ℕ × Fin 1 ↦ TauCeti.Probability.rademacherMeasure)
  let z : ℕ → Fin 1 → Ω → ℝ := fun t q ω ↦ ω (t, q)
  refine ⟨1, 1, Ω, inferInstance, P, inferInstance, evalZeroCLM 1, z, 1,
    zero_lt_one, zero_lt_one, evalZeroCLM_ne_zero zero_lt_one,
    hilbertSchmidtEnergy_evalZeroCLM_ne_top 1, zero_lt_one, ?_, ?_,
    erratum_mgf_HW_missing_exp (evalZeroCLM 1) z 1⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ × Fin 1 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  · intro t q
    have hparam : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [hparam]
    exact hasSubgaussianMGF_of_hasLaw_rademacherMeasure
      ⟨(measurable_pi_apply (t, q)).aemeasurable,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ × Fin 1 ↦
          TauCeti.Probability.rademacherMeasure) (t, q)⟩

end MgfMissingExpCounterexample

/-! ### 3. Coordinate Independence in the Semi-Infinite Hanson–Wright Inequality -/

section CoordIndepCounterexample

/-- Counterexample on the semi-infinite sequence carrier `L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)`
and `semiInfiniteExt A z` showing that vector `K²`-sub-Gaussianity, zero mean, isotropic unit
covariance across coordinates, and independence across time `t : ℕ` (without independence across
coordinates `Fin p`) do not suffice for the Hanson–Wright concentration bound. -/
theorem erratum_coord_indep_counterexample :
    ∃ (p d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
      (z : ℕ → Fin p → Ω → ℝ) (K : ℝ),
      0 < p ∧ 0 < d ∧ A ≠ 0 ∧
      A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤ ∧
      0 < K ∧
      iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P ∧
      (∀ t : ℕ, ∀ q : Fin p, ∫ ω, z t q ω ∂P = 0) ∧
      (∀ t : ℕ, ∀ q₁ q₂ : Fin p,
        ∫ ω, z t q₁ ω * z t q₂ ω ∂P = if q₁ = q₂ then 1 else 0) ∧
      (∀ t : ℕ, ∀ ξ : Fin p → ℝ,
        Integrable (fun ω ↦ Real.exp (∑ q : Fin p, ξ q * z t q ω)) P ∧
          ∫ ω, Real.exp (∑ q : Fin p, ξ q * z t q ω) ∂P ≤
            Real.exp ((K ^ 2 / 2) * ∑ q : Fin p, ξ q ^ 2)) ∧
      2 * Real.exp (-min ((1 / 2 : ℝ) ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
          ((1 / 2 : ℝ) * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) <
        P.real {ω | (1 / 2 : ℝ) * A.hilbertSchmidtNorm ^ 2 <
          |‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P|} := by
  set p : ℕ := 2000 with hp_def
  have hp : 0 < p := by omega
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true
  let μR : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure
  let X := Bool × (Fin p → ℝ)
  let μ0 : Measure X := μB.prod μR
  have hμB : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  have hμ0 : IsProbabilityMeasure μ0 := by dsimp only [μ0]; infer_instance
  let Ω := ℕ → X
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ0
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let η : Bool → ℝ := fun b ↦ if b then Real.sqrt 2 else 0
  let Z0 : X → Fin p → ℝ := fun x q ↦ η x.1 * x.2 q
  let z : ℕ → Fin p → Ω → ℝ := fun t q ω ↦ Z0 (ω t) q
  let A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin p) := evalZeroCLM p
  have hη_meas : Measurable η := measurable_of_finite η
  have hZ0_meas : Measurable Z0 := Measurable.of_eval fun q ↦
    (hη_meas.comp measurable_fst).mul ((measurable_pi_apply q).comp measurable_snd)
  have hIntB (f : Bool → ℝ) : ∫ b, f b ∂μB = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
    dsimp only [μB]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul]; norm_num
  have hindR : iIndepFun (fun (q : Fin p) (ε : Fin p → ℝ) ↦ ε q) μR :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hsubR (q : Fin p) : HasSubgaussianMGF (fun ε : Fin p → ℝ ↦ ε q) 1 μR :=
    hasSubgaussianMGF_of_hasLaw_rademacherMeasure
      ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  have haeR_sq (q : Fin p) : ∀ᵐ ε ∂μR, ε q ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval _ q).map_eq).mono fun _ h ↦ by rcases h with h | h <;> simp [h]
  have haeR_all : ∀ᵐ ε ∂μR, ∀ q : Fin p, ε q ^ 2 = 1 := ae_all_iff.2 haeR_sq
  have hmeanR (q : Fin p) : ∫ ε, ε q ∂μR = 0 := by
    have hmap : μR.map (fun ε : Fin p → ℝ ↦ ε q) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure) q).map_eq
    have hint := integral_map (μ := μR) (φ := fun ε : Fin p → ℝ ↦ ε q)
      (measurable_pi_apply q).aemeasurable (f := fun y : ℝ ↦ y) aestronglyMeasurable_id
    rw [hmap, TauCeti.Probability.integral_id_rademacherMeasure] at hint
    exact hint.symm
  have hsqR (q : Fin p) : ∫ ε, ε q ^ 2 ∂μR = 1 := by
    rw [integral_congr_ae (haeR_sq q), integral_const, probReal_univ, one_smul]
  have hint_eval (t : ℕ) {g : X → ℝ} (hg : Measurable g) :
      ∫ ω, g (ω t) ∂P = ∫ x, g x ∂μ0 := by
    have hmap : P.map (fun ω : Ω ↦ ω t) = μ0 :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ0) t
    have heq := integral_map (μ := P) (φ := fun ω : Ω ↦ ω t)
      (measurable_pi_apply t).aemeasurable (f := g) hg.aestronglyMeasurable
    rwa [hmap, eq_comm] at heq
  refine ⟨p, p, Ω, inferInstance, P, hP, A, z, Real.sqrt 2, hp, hp,
    evalZeroCLM_ne_zero hp, hilbertSchmidtEnergy_evalZeroCLM_ne_top p,
    Real.sqrt_pos.2 (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ0) (X := fun _ ↦ Z0) fun _ ↦ hZ0_meas
  · intro t q
    rw [hint_eval t (g := fun x : X ↦ Z0 x q) ((measurable_pi_apply q).comp hZ0_meas)]
    have hprod := integral_prod_mul (μ := μB) (ν := μR) η (fun ε : Fin p → ℝ ↦ ε q)
    dsimp only [Z0, μ0]; rw [hprod, hmeanR q, mul_zero]
  · intro t q₁ q₂
    rw [hint_eval t (g := fun x : X ↦ Z0 x q₁ * Z0 x q₂)
      (((measurable_pi_apply q₁).comp hZ0_meas).mul ((measurable_pi_apply q₂).comp hZ0_meas))]
    have heq : (fun x : X ↦ Z0 x q₁ * Z0 x q₂) =
        fun x : X ↦ (η x.1 ^ 2) * (x.2 q₁ * x.2 q₂) := by ext x; dsimp only [Z0]; ring
    rw [heq]
    have hprod := integral_prod_mul (μ := μB) (ν := μR)
      (fun b : Bool ↦ η b ^ 2) (fun ε : Fin p → ℝ ↦ ε q₁ * ε q₂)
    dsimp only [μ0]; rw [hprod, hIntB]
    have hη_sq : (1 / 2 : ℝ) * η false ^ 2 + (1 / 2 : ℝ) * η true ^ 2 = 1 := by
      simp [η, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hη_sq, one_mul]
    by_cases hq : q₁ = q₂
    · subst hq; simp only [↓reduceIte, ← sq]; exact hsqR q₁
    · simp only [hq, ↓reduceIte]
      rw [(hindR.indepFun hq).integral_fun_mul_eq_mul_integral
        (hsubR q₁).aestronglyMeasurable (hsubR q₂).aestronglyMeasurable, hmeanR q₁, zero_mul]
  · intro t ξ
    have hmgf_rad (c : ℝ) :
        Integrable (fun ε : Fin p → ℝ ↦ Real.exp (∑ q : Fin p, (c * ξ q) * ε q)) μR ∧
          ∫ ε, Real.exp (∑ q : Fin p, (c * ξ q) * ε q) ∂μR ≤
            Real.exp ((c ^ 2 / 2) * ∑ q : Fin p, ξ q ^ 2) := by
      have hsub_q (q : Fin p) :
          HasSubgaussianMGF (fun ε : Fin p → ℝ ↦ (c * ξ q) * ε q)
            (Real.toNNReal ((c * ξ q) ^ 2)) μR := by
        convert (hsubR q).const_mul (c * ξ q) using 1
        exact NNReal.eq ((Real.coe_toNNReal _ (sq_nonneg _)).trans (mul_one _).symm)
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun
        (hindR.comp (fun q x ↦ (c * ξ q) * x) fun _ ↦ by fun_prop) (s := Finset.univ)
        (fun q _ ↦ hsub_q q)
      refine ⟨by simpa [one_mul] using hsum.integrable_exp_mul 1, ?_⟩
      have hm := hsum.mgf_le 1
      simp only [mgf, one_mul, one_pow, mul_one, NNReal.coe_sum] at hm
      refine hm.trans_eq (congrArg Real.exp ?_)
      have hcoe : (∑ q : Fin p, ((Real.toNNReal ((c * ξ q) ^ 2) : ℝ≥0) : ℝ)) =
          c ^ 2 * ∑ q : Fin p, ξ q ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Real.coe_toNNReal _ (sq_nonneg _)]; ring
      rw [hcoe]; ring
    let F : X → ℝ := fun x ↦ Real.exp (∑ q : Fin p, ξ q * Z0 x q)
    have hF_meas : Measurable F :=
      Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ fun q _ ↦
          measurable_const.mul ((measurable_pi_apply q).comp hZ0_meas))
    have hF_int : Integrable F μ0 := by
      have hdom : Integrable (fun x : X ↦
          (1 : ℝ) + (1 : ℝ) * Real.exp (∑ q : Fin p, (Real.sqrt 2 * ξ q) * x.2 q)) μ0 :=
        (integrable_const (1 : ℝ)).add
          (Integrable.mul_prod (f := fun _ : Bool ↦ (1 : ℝ))
            (g := fun ε : Fin p → ℝ ↦ Real.exp (∑ q : Fin p, (Real.sqrt 2 * ξ q) * ε q))
            (integrable_const 1) (hmgf_rad (Real.sqrt 2)).1)
      refine hdom.mono' hF_meas.aestronglyMeasurable (.of_forall fun ⟨b, ε⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
      cases b
      · dsimp only [F, Z0, η]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero,
          Real.exp_zero]
        linarith [Real.exp_pos (∑ q : Fin p, (Real.sqrt 2 * ξ q) * ε q)]
      · dsimp only [F, Z0, η]
        have heq : (∑ q : Fin p, ξ q * ((if true = true then Real.sqrt 2 else 0) * ε q)) =
            ∑ q : Fin p, (Real.sqrt 2 * ξ q) * ε q :=
          Finset.sum_congr rfl fun q _ ↦ by simp only [↓reduceIte]; ring
        rw [heq]; linarith
    have hmap_t : P.map (fun ω : Ω ↦ ω t) = μ0 :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ0) t
    have hF_map : Integrable F (P.map (fun ω : Ω ↦ ω t)) := hmap_t.symm ▸ hF_int
    have hint_P : Integrable (F ∘ fun ω : Ω ↦ ω t) P :=
      (integrable_map_measure (μ := P) (f := fun ω : Ω ↦ ω t) (g := F)
        hF_meas.aestronglyMeasurable (measurable_pi_apply t).aemeasurable).mp hF_map
    refine ⟨hint_P, ?_⟩
    change ∫ ω, F (ω t) ∂P ≤ _
    rw [hint_eval t hF_meas]
    dsimp only [μ0]
    rw [integral_prod _ hF_int, hIntB]
    have hfalse : ∫ ε, F (false, ε) ∂μR = 1 := by dsimp only [F, Z0, η]; simp [probReal_univ]
    have htrue : ∫ ε, F (true, ε) ∂μR ≤ Real.exp (∑ q : Fin p, ξ q ^ 2) := by
      have heq : (fun ε : Fin p → ℝ ↦ F (true, ε)) =
          fun ε ↦ Real.exp (∑ q : Fin p, (Real.sqrt 2 * ξ q) * ε q) := by
        ext ε
        dsimp only [F, Z0, η]
        exact congrArg Real.exp (Finset.sum_congr rfl fun q _ ↦ by simp only [↓reduceIte]; ring)
      rw [heq]
      have hle := (hmgf_rad (Real.sqrt 2)).2
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self (by norm_num : (2 : ℝ) ≠ 0),
        one_mul] at hle
    have h1_le : (1 : ℝ) ≤ Real.exp (∑ q : Fin p, ξ q ^ 2) :=
      Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hfalse, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    linarith
  · have hA_op : ‖A‖ = 1 := norm_evalZeroCLM_eq_one hp
    have hA_hs : A.hilbertSchmidtNorm ^ 2 = (p : ℝ) := sq_hilbertSchmidtNorm_evalZeroCLM p
    have hnorm_ext (ω : Ω) : ‖semiInfiniteExt A z ω‖ ^ 2 = ∑ q : Fin p, Z0 (ω 0) q ^ 2 := by
      rw [semiInfiniteExt_evalZeroCLM, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hae_μ0 : ∀ᵐ x ∂μ0, ∑ q : Fin p, Z0 x q ^ 2 = η x.1 ^ 2 * (p : ℝ) := by
      have hsnd : ∀ᵐ x ∂μ0, ∀ q : Fin p, x.2 q ^ 2 = 1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd haeR_all
      filter_upwards [hsnd] with x hx
      calc ∑ q : Fin p, Z0 x q ^ 2
          = ∑ q : Fin p, η x.1 ^ 2 * x.2 q ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Z0]; ring
        _ = ∑ _q : Fin p, η x.1 ^ 2 := Finset.sum_congr rfl fun q _ ↦ by rw [hx q, mul_one]
        _ = η x.1 ^ 2 * (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hmp0 : MeasurePreserving (Function.eval 0) P μ0 :=
      measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ0) 0
    have hae_P : ∀ᵐ ω ∂P, ‖semiInfiniteExt A z ω‖ ^ 2 = η (ω 0).1 ^ 2 * (p : ℝ) := by
      filter_upwards [QuasiMeasurePreserving.ae hmp0.quasiMeasurePreserving hae_μ0] with ω hω
      rwa [hnorm_ext]
    have hint_ext : ∫ ω, ‖semiInfiniteExt A z ω‖ ^ 2 ∂P = (p : ℝ) := by
      rw [integral_congr_ae hae_P,
        hint_eval 0 (g := fun x : X ↦ η x.1 ^ 2 * (p : ℝ))
          (((hη_meas.comp measurable_fst).pow_const 2).mul measurable_const)]
      have hprod := integral_prod_mul (μ := μB) (ν := μR)
        (fun b : Bool ↦ η b ^ 2) (fun _ : Fin p → ℝ ↦ (p : ℝ))
      dsimp only [μ0]
      rw [hprod, hIntB, integral_const, probReal_univ, one_smul]
      simp [η, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hA_op, hA_hs, hint_ext]
    have hae_event : ∀ᵐ ω ∂P,
        (1 / 2 : ℝ) * (p : ℝ) < |‖semiInfiniteExt A z ω‖ ^ 2 - (p : ℝ)| := by
      filter_upwards [hae_P] with ω hω
      rw [hω]
      cases h : (ω 0).1
      · simp only [η, Bool.false_eq_true, ↓reduceIte, zero_pow two_ne_zero, zero_mul, zero_sub,
          abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ))]
        norm_num [hp_def]
      · simp only [η, ↓reduceIte, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show (2 : ℝ) * (p : ℝ) - (p : ℝ) = (p : ℝ) by ring,
          abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ))]
        norm_num [hp_def]
    have hprob_one : P.real {ω | (1 / 2 : ℝ) * (p : ℝ) <
        |‖semiInfiniteExt A z ω‖ ^ 2 - (p : ℝ)|} = 1 := by
      let E : Set Ω := {ω | (1 / 2 : ℝ) * (p : ℝ) < |‖semiInfiniteExt A z ω‖ ^ 2 - (p : ℝ)|}
      have hcompl : P Eᶜ = 0 := ae_iff.1 hae_event
      have h1 : P Set.univ ≤ P E + P Eᶜ := Set.union_compl_self E ▸ measure_union_le E Eᶜ
      rw [hcompl, add_zero, measure_univ] at h1
      rw [Measure.real, le_antisymm prob_le_one h1, ENNReal.toReal_one]
    rw [hprob_one]
    have hK2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hK4 : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, hK2]; norm_num
    have hmin_gt : (3 / 4 : ℝ) <
        min ((1 / 2 : ℝ) ^ 2 * (p : ℝ) / (144 * Real.sqrt 2 ^ 4 * 1 ^ 2))
          ((1 / 2 : ℝ) * (p : ℝ) / (16 * √2 * Real.sqrt 2 ^ 2 * 1 ^ 2)) := by
      rw [lt_min_iff, hK4, hK2]
      refine ⟨by norm_num [hp_def], ?_⟩
      have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [lt_div_iff₀ (by positivity : 0 < 16 * Real.sqrt 2 * 2 * 1 ^ 2)]
      norm_num [hp_def]; linarith
    have hexp_lt : Real.exp (-(3 / 4 : ℝ)) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h ⊢; linarith
    have hle : Real.exp (-min ((1 / 2 : ℝ) ^ 2 * (p : ℝ) / (144 * Real.sqrt 2 ^ 4 * 1 ^ 2))
        ((1 / 2 : ℝ) * (p : ℝ) / (16 * √2 * Real.sqrt 2 ^ 2 * 1 ^ 2))) < 1 / 2 :=
      (Real.exp_lt_exp.2 (neg_lt_neg hmin_gt)).trans hexp_lt
    linarith

end CoordIndepCounterexample

/-! ### 4. Circular Wraparound in the Piecewise-Constant Estimator -/

section NaiveEstimatorWraparoundCounterexample

/-- Un-wrapped indicator-sum piecewise-constant estimator
$$\hat{G}^N_{\mathrm{lit}}(e^{j\omega}) = \sum_{\ell=0}^{M-1} \hat{G}_{\ell(N/M)}
\mathbf{1}_{[-1/2, 1/2)}\!\left(\frac{\omega - 2\pi\ell/M}{2\pi/M}\right),$$
prior to circular angular reduction modulo $2\pi$. -/
noncomputable def literalNaiveEstimator {d_y d_u : ℕ}
    (Ghat : ℕ → Matrix (Fin d_y) (Fin d_u) ℂ) (M N : ℕ) (ω : ℝ) :
    Matrix (Fin d_y) (Fin d_u) ℂ :=
  ∑ l : Fin M,
    if (-(1 / 2 : ℝ) ≤ (ω - 2 * Real.pi * (l.val : ℝ) / (M : ℝ)) / (2 * Real.pi / (M : ℝ)) ∧
        (ω - 2 * Real.pi * (l.val : ℝ) / (M : ℝ)) / (2 * Real.pi / (M : ℝ)) < 1 / 2)
    then Ghat (l.val * (N / M))
    else 0

/-- Definitional unfolding of `literalNaiveEstimator`. -/
theorem literalNaiveEstimator_def {d_y d_u : ℕ}
    (Ghat : ℕ → Matrix (Fin d_y) (Fin d_u) ℂ) (M N : ℕ) (ω : ℝ) :
    literalNaiveEstimator Ghat M N ω =
      ∑ l : Fin M,
        if (-(1 / 2 : ℝ) ≤ (ω - 2 * Real.pi * (l.val : ℝ) / (M : ℝ)) / (2 * Real.pi / (M : ℝ)) ∧
            (ω - 2 * Real.pi * (l.val : ℝ) / (M : ℝ)) / (2 * Real.pi / (M : ℝ)) < 1 / 2)
        then Ghat (l.val * (N / M))
        else 0 := by
  rfl

/-- Counterexample showing the necessity of circular angular wraparound modulo $2\pi$: for every
positive grid size `M` with horizon `N = 2 * M`, there exist a noiseless scalar LTI system `g`
with `strictStabilityNorm g = 0` and a bounded `M`-periodic input `u` satisfying
`IsPeriodicExcitation` such that the ETFE `etfe u y (2 * M)` has zero error at every grid
frequency and the circularly wrapped `naiveEstimator` has zero error at
`ω = 2π - π / (2M) ∈ [0, 2π)`, whereas `literalNaiveEstimator` vanishes there and incurs
operator-norm error `1`. -/
theorem erratum_naive_estimator_missing_wraparound (M : ℕ) [NeZero M] :
    ∃ (g : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (u : Fin 1 → ℤ → Fin 1 → ℝ) (σ_u : Fin M → ℝ),
      let y := noiselessOutput g u
      let ω : ℝ := 2 * Real.pi - Real.pi / (2 * (M : ℝ))
      0 ≤ ω ∧ ω < 2 * Real.pi ∧
        IsStrictlyStable g ∧
        strictStabilityNorm g = 0 ∧
        IsBoundedInput u 1 ∧
        IsPeriodicExcitation u M (2 * M) σ_u ∧
        (∀ l : Fin M,
          ‖freqResp g (2 * Real.pi * (l.val : ℝ) / (M : ℝ)) -
            etfe u y (2 * M) (l.val * (2 * M / M))‖ = 0) ∧
        ‖freqResp g ω - naiveEstimator u y M (2 * M) ω‖ = 0 ∧
        ‖freqResp g ω - literalNaiveEstimator (etfe u y (2 * M)) M (2 * M) ω‖ = 1 := by
  have hM : 0 < M := NeZero.pos M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpi : 0 < Real.pi := Real.pi_pos
  let g : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then 1 else 0
  let u : Fin 1 → ℤ → Fin 1 → ℝ := fun _ t _ ↦ if (M : ℤ) ∣ t then 1 else 0
  let σ_u : Fin M → ℝ := fun _ ↦ 1 / Real.sqrt (M : ℝ)
  let y := noiselessOutput g u
  let ω : ℝ := 2 * Real.pi - Real.pi / (2 * (M : ℝ))
  have hg_term : (fun s : ℕ ↦ (s : ℝ) * ‖g s‖) = fun _ ↦ 0 := by
    ext s; by_cases hs : s = 0 <;> simp [g, hs]
  have hg_stab : IsStrictlyStable g := by rw [isStrictlyStable_iff, hg_term]; exact summable_zero
  have hstar : strictStabilityNorm g = 0 := by rw [strictStabilityNorm_def, hg_term, tsum_zero]
  have hfreq (θ : ℝ) : freqResp g θ = 1 := by
    rw [freqResp_def, tsum_eq_single (0 : ℕ) (fun t ht ↦ by simp [g, ht])]
    ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]; simp [g]
  have hy_eq : y = u := by
    ext i t r; rw [Subsingleton.elim i 0, Subsingleton.elim r 0]
    dsimp only [y]
    rw [noiselessOutput_def, tsum_eq_single (0 : ℕ) (fun s hs ↦ by simp [g, hs])]
    simp [g, Matrix.mulVec, dotProduct]
  have hu_bdd : IsBoundedInput u 1 := by
    rw [isBoundedInput_iff]
    refine ⟨zero_lt_one, fun i t ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    by_cases ht : (M : ℤ) ∣ t <;> simp [u, ht]
  have hu_pe : IsPeriodicExcitation u M (2 * M) σ_u := by
    rw [isPeriodicExcitation_iff]
    refine ⟨hM, by omega, dvd_mul_left M 2, ?_, fun _ ↦ by dsimp [σ_u]; positivity, ?_⟩
    · intro i t r; dsimp only [u]
      have hdvd : (M : ℤ) ∣ ((t + M : ℕ) : ℤ) ↔ (M : ℤ) ∣ (t : ℤ) := by
        rw [Nat.cast_add, dvd_add_self_right]
      simp only [hdvd]
    · intro l; dsimp only
      let U_tilde := stackedDft M (fun i t r ↦ (u i (t : ℤ) r : ℂ)) l.val
      have hU : U_tilde = ((Real.sqrt (M : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext r i; rw [Subsingleton.elim r 0, Subsingleton.elim i 0]
        simp only [U_tilde, stackedDft_apply, vecNormDft_def, normDft_def, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rw [Finset.sum_eq_single 0]
        · simp [u]
        · intro t ht ht0
          have hndvd : ¬ ((M : ℤ) ∣ (t : ℤ)) :=
            Int.natCast_dvd_natCast.not.mpr
              (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) (Finset.mem_range.1 ht))
          simp [u, hndvd]
        · intro h0; exact absurd (Finset.mem_range.2 hM) h0
      have hzero :
          U_tilde * U_tildeᴴ - ((σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
        rw [hU]
        ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, σ_u, one_div, inv_pow, Real.sq_sqrt hM_pos.le, Complex.ofReal_inv,
          Matrix.zero_apply]
        have hconj : star ((Real.sqrt (M : ℝ) : ℂ)⁻¹) = (Real.sqrt (M : ℝ) : ℂ)⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [hconj, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hM_pos.le,
          Complex.ofReal_natCast, sub_self]
      change Matrix.PosSemidef
        (U_tilde * U_tildeᴴ - ((σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      rw [hzero]
      exact Matrix.PosSemidef.zero
  have hetfe_grid (l : Fin M) : etfe u y (2 * M) (l.val * (2 * M / M)) = 1 := by
    let U_k := stackedRealDft (2 * M) (fun i t r ↦ u i (t : ℤ) r) (l.val * (2 * M / M))
    let _ : Invertible U_k := invertible_stackedRealDft_periodic hu_pe l
    have hdet : IsUnit U_k.det := (Matrix.isUnit_iff_isUnit_det U_k).1 (isUnit_of_invertible U_k)
    rw [etfe_def, hy_eq]
    exact Matrix.mul_nonsing_inv U_k hdet
  have hgrid_zero (l : Fin M) :
      ‖freqResp g (2 * Real.pi * (l.val : ℝ) / (M : ℝ)) -
        etfe u y (2 * M) (l.val * (2 * M / M))‖ = 0 := by
    rw [hfreq, hetfe_grid l, sub_self, norm_zero]
  have hω0 : 0 ≤ ω := by
    dsimp only [ω]
    have h1 : Real.pi / (2 * (M : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
    linarith
  have hω1 : ω < 2 * Real.pi := by
    dsimp only [ω]; linarith [div_pos hpi (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
  have hnaive_zero : ‖freqResp g ω - naiveEstimator u y M (2 * M) ω‖ = 0 := by
    have hle := norm_freqResp_sub_naiveEstimator_le hg_stab u y
      (M := M) (N := 2 * M) (by omega) (dvd_mul_left M 2) ω
    have hbin :
        ‖freqResp g (2 * Real.pi *
            (((circularGridIndex M ω).val * (2 * M / M) : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) -
          etfe u y (2 * M) ((circularGridIndex M ω).val * (2 * M / M))‖ = 0 := by
      rw [hfreq, hetfe_grid (circularGridIndex M ω), sub_self, norm_zero]
    rw [hstar, mul_zero, zero_add, hbin] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hlit0 : literalNaiveEstimator (etfe u y (2 * M)) M (2 * M) ω = 0 := by
    rw [literalNaiveEstimator_def]
    refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr ?_
    rintro ⟨_, hlt⟩
    have hstep : 0 < 2 * Real.pi / (M : ℝ) := by positivity
    rw [div_lt_iff₀ hstep] at hlt
    have hl_le : (l.val : ℝ) ≤ (M : ℝ) - 1 := by
      have hl_lt : (l.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast l.isLt
      linarith
    have hnum : 2 * Real.pi * (l.val : ℝ) / (M : ℝ) ≤
        2 * Real.pi - 2 * Real.pi / (M : ℝ) := by
      have h1 : 2 * Real.pi * (l.val : ℝ) / (M : ℝ) ≤
          2 * Real.pi * ((M : ℝ) - 1) / (M : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl_le (by positivity)) hM_pos.le
      have h2 : 2 * Real.pi * ((M : ℝ) - 1) / (M : ℝ) =
          2 * Real.pi - 2 * Real.pi / (M : ℝ) := by field_simp [hM_pos.ne']
      linarith
    have hhalf : (1 / 2 : ℝ) * (2 * Real.pi / (M : ℝ)) = Real.pi / (M : ℝ) := by ring
    have hgap : Real.pi / (2 * (M : ℝ)) < Real.pi / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hM_pos]; nlinarith
    dsimp only [ω] at hlt
    linarith
  refine ⟨g, u, σ_u, hω0, hω1, hg_stab, hstar, hu_bdd, hu_pe, hgrid_zero, hnaive_zero, ?_⟩
  rw [hfreq ω, hlit0, sub_zero]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [h1, Matrix.l2_opNorm_diagonal]
  simp

end NaiveEstimatorWraparoundCounterexample

end Papers.arxiv_2404_01100
