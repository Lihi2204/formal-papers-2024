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

public import Papers.arxiv_2404_01100.SemiInfiniteExtension

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Semi-Infinite Hanson–Wright Inequality

Formalizes the semi-infinite Hanson–Wright moment-generating function bound (`\label{lem:mgf_HW}`)
and concentration inequality (`\label{thm:HW}`) for quadratic forms `‖A(z)‖² - E ‖A(z)‖²` of
independent zero-mean coordinate-wise sub-Gaussian vector sequences `z = {z_t}_{t ≥ 0}` with the
exact paper constants `36`, `144`, and `16√2`:

1. **Sharp symmetric finite-dimensional Hanson–Wright MGF bound**: combines a sharp Hubbard–
   Stratonovich bound on centered sub-Gaussian squares (`28 ≤ 36`) with Bourgain selector
   decoupling and symmetry (`16 ≤ 36`) to yield the literal constant `36` for symmetric matrices
   `Bᵀ = B` under `8√2 K² ‖B‖ |lam| ≤ 1`.
2. **Finite-horizon matrix reduction**: represents `‖partialSum A z k‖²` as `quadForm (Cᵀ * C)`
   on `Fin k × Fin p`, bounding `‖Cᵀ * C‖ ≤ ‖A‖²` and `‖Cᵀ * C‖_F² ≤ ‖A‖² ‖A‖_F²`.
3. **Semi-infinite MGF and tail bounds**: passes `k → ∞` via `ae_tendsto_partialSum`,
   `tendsto_integral_sq_norm_partialSum`, and Fatou's lemma (`mgf_semiInfinite_quadForm_le`), and
   derives the two-regime Chernoff tail inequality (`semiInfinite_hansonWright`,
   `semiInfinite_hansonWright_of_cov`) with exact constants `144` and `16√2`.

## Main declarations

* `Papers.«arxiv-2404.01100».integrable_exp_semiInfinite_quadForm`,
  `Papers.«arxiv-2404.01100».mgf_semiInfinite_quadForm_le`.
* `Papers.«arxiv-2404.01100».semiInfinite_hansonWright`,
  `Papers.«arxiv-2404.01100».semiInfinite_hansonWright_of_cov`.

## Source correspondence

From `arXiv:2404.01100v2` (`sections/analysis.tex`, `sections/appendix.tex`):

* `\label{lem:mgf_HW}`: `mgf_semiInfinite_quadForm_le`.
* `\label{thm:HW}`, `\label{eq:HW_inequality}`: `semiInfinite_hansonWright`,
  `semiInfinite_hansonWright_of_cov`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_01100

/-! ### 1. Sharp symmetric finite-dimensional Hanson–Wright MGF bound (`36`) -/

section SymmetricHansonWright36

private lemma ofReal_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) P)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) P ∧ ∫ ω, Real.exp (f ω) ∂P ≤ C := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp hint ▸ hle)⟩

private lemma exp_le_one_add_add_sq_div_two_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp u - (1 + u)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using
      (hasSum_nat_add_iff' 2).mpr (hs u)
  suffices Real.exp u - (1 + u) ≤ u ^ 2 / 2 * Real.exp |u| by linarith
  rw [← ht.tsum_eq, ← ((hs |u|).mul_left (u ^ 2 / 2)).tsum_eq]
  refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_)
    ((hs |u|).mul_left _).summable
  have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.factorial_succ, mul_assoc] using
      Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial), pow_add, sq_abs,
    mul_comm, show u ^ 2 / 2 * (|u| ^ k / (k.factorial : ℝ)) =
      u ^ 2 * |u| ^ k / (2 * (k.factorial : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma sq_le_four_div_seven_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ (4 / 7 : ℝ) * Real.exp x := by
  have h1 : x / 2 ≤ Real.exp (x / 2 - 1) := by
    linarith [Real.add_one_le_exp (x / 2 - 1)]
  have h2 : (x / 2) ^ 2 ≤ Real.exp (x - 2) := by
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    rw [sq (Real.exp _), ← Real.exp_add, show x / 2 - 1 + (x / 2 - 1) = x - 2 by ring] at hsq
    exact hsq
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have hexp_neg : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h7
  have h3 : Real.exp (x - 2) = Real.exp (-2 : ℝ) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3] at h2
  nlinarith [Real.exp_pos x]

private lemma integrable_and_integral_exp_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasSubgaussianMGF X v P) {s : ℝ} (hs : 0 ≤ s) (hvs : 2 * (v : ℝ) * s < 1) :
    Integrable (fun ω ↦ Real.exp (s * X ω ^ 2)) P ∧
      ∫ ω, Real.exp (s * X ω ^ 2) ∂P ≤ (1 - 2 * (v : ℝ) * s) ^ (-1 / 2 : ℝ) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp (s * X ω ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * X ω)) ∂γ := by
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (√(2 * s) * X ω)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * s)] at hmgf
    rw [show s * X ω ^ 2 = 2 * s * X ω ^ 2 / 2 by ring, ← hmgf, mgf,
      ofReal_integral_exp (integrable_exp_mul_gaussianReal _)]
    exact lintegral_congr fun _ ↦ by congr 2; ring
  refine integrable_and_integral_exp_of_lintegral_le (Real.rpow_nonneg (by linarith) _)
    ((hX.aemeasurable.pow_const 2).const_mul s).exp ?_
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂P
      = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * X ω)) ∂P ∂γ :=
        (lintegral_congr hlin).trans (lintegral_lintegral_swap
          (((measurable_const.mul measurable_snd).aemeasurable.mul
            (hX.aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).exp).ennreal_ofReal)
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (((v : ℝ) * s) * g ^ 2)) ∂γ := lintegral_mono fun g ↦ by
        rw [← ofReal_integral_exp (hX.integrable_exp_mul (√(2 * s) * g))]
        refine ENNReal.ofReal_le_ofReal ((hX.mgf_le (√(2 * s) * g)).trans_eq ?_)
        congr 1; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]; ring
    _ = ENNReal.ofReal ((1 - 2 * (v : ℝ) * s) ^ (-1 / 2 : ℝ)) := by
        have hint_g : Integrable (fun g : ℝ ↦ Real.exp (1 * ((v : ℝ) * s * g ^ 2))) γ :=
          (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
            ((v : ℝ) * s) 1).mpr (by linarith)
        rw [← ofReal_integral_exp (by simpa [one_mul] using hint_g)]
        congr 1; simpa [mgf, one_mul, mul_assoc] using
          TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (v : ℝ) * s) (t := 1) (by linarith)

private lemma mgf_sq_sub_integral_le_14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hX : HasSubgaussianMGF X ⟨K ^ 2, sq_nonneg K⟩ P)
    {a : ℝ} (ha : 4 * √2 * K ^ 2 * |a| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (a * (X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P))) P ∧
      mgf (fun ω ↦ X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂P) P a ≤ Real.exp (14 * a ^ 2 * K ^ 4) := by
  set μ₂ : ℝ := ∫ ω', X ω' ^ 2 ∂P
  set r : ℝ := (4 * K ^ 2)⁻¹
  have hsqrt2 : (141 : ℝ) / 100 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2Ka : 2 * K ^ 2 * |a| < 50 / 141 := by
    have h1 : 2 * K ^ 2 * |a| ≤ 1 / (2 * √2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show 2 * K ^ 2 * |a| * (2 * √2) = 4 * √2 * K ^ 2 * |a| by ring]
    have h2 : 1 / (2 * √2) < 50 / 141 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact h1.trans_lt h2
  have h2Kr : 2 * K ^ 2 * r = 1 / 2 := by
    dsimp only [r]; field_simp [hK.ne']; ring
  have hsum_lt : 2 * ((⟨K ^ 2, sq_nonneg K⟩ : ℝ≥0) : ℝ) * (|a| + r) < 1 := by
    change 2 * K ^ 2 * (|a| + r) < 1
    linarith [show 2 * K ^ 2 * (|a| + r) = 2 * K ^ 2 * |a| + 2 * K ^ 2 * r by ring]
  have htr := integrable_and_integral_exp_mul_sq hX (s := |a| + r) (by positivity) hsum_lt
  have hint_a : Integrable (fun ω ↦ Real.exp (a * X ω ^ 2)) P :=
    Integrable.mono' htr.1 (((hX.aemeasurable.pow_const 2).const_mul a).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        linarith [le_abs_self a, show 0 ≤ r by positivity])
  have hint_sub : Integrable (fun ω ↦ Real.exp (a * (X ω ^ 2 - μ₂))) P := by
    simpa only [mul_sub, Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg] using
      hint_a.const_mul (Real.exp (-(a * μ₂)))
  refine ⟨hint_sub, ?_⟩
  have htr_le3 : ∫ ω, Real.exp ((|a| + r) * X ω ^ 2) ∂P ≤ 3 := by
    refine htr.2.trans ?_
    set u : ℝ := 1 - 2 * ((⟨K ^ 2, sq_nonneg K⟩ : ℝ≥0) : ℝ) * (|a| + r)
    have hu_gt : (1 / 9 : ℝ) < u := by
      change (1 / 9 : ℝ) < 1 - 2 * K ^ 2 * (|a| + r)
      linarith [show 2 * K ^ 2 * (|a| + r) = 2 * K ^ 2 * |a| + 2 * K ^ 2 * r by ring]
    change u ^ (-1 / 2 : ℝ) ≤ 3
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by linarith),
      ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀' (Real.sqrt_pos.2 (by linarith))]
    have hsq : (1 / 3 : ℝ) ≤ √u :=
      (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
    linarith
  have hpt (ω : Ω) : Real.exp (a * X ω ^ 2) ≤
      1 + a * X ω ^ 2 + (32 / 7 : ℝ) * a ^ 2 * K ^ 4 * Real.exp ((|a| + r) * X ω ^ 2) := by
    have h4 : X ω ^ 4 ≤ (64 / 7 : ℝ) * K ^ 4 * Real.exp (r * X ω ^ 2) := by
      have h := sq_le_four_div_seven_mul_exp (show 0 ≤ r * X ω ^ 2 by positivity)
      have heq : (r * X ω ^ 2) ^ 2 = X ω ^ 4 / (16 * K ^ 4) := by
        dsimp only [r]; field_simp [hK.ne']; ring
      rw [heq, div_le_iff₀ (by positivity)] at h
      linarith
    have h1 := exp_le_one_add_add_sq_div_two_mul_exp_abs (a * X ω ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (X ω))] at h1
    rw [add_mul, Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h4
      (show 0 ≤ a ^ 2 / 2 * Real.exp (|a| * X ω ^ 2) by positivity)]
  have hsq_int : Integrable (fun ω ↦ X ω ^ 2) P := (hX.memLp 2).integrable_sq
  have h12 : Integrable (fun ω ↦ 1 + a * X ω ^ 2) P :=
    (integrable_const (1 : ℝ)).add (hsq_int.const_mul a)
  have hmono := integral_mono hint_a (h12.add (htr.1.const_mul _)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add h12 (htr.1.const_mul _), integral_add (integrable_const (1 : ℝ))
    (hsq_int.const_mul a), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul] at hmono
  have hI : ∫ ω, Real.exp (a * X ω ^ 2) ∂P ≤ Real.exp (a * μ₂ + 14 * a ^ 2 * K ^ 4) := by
    have hbound : (32 / 7 : ℝ) * a ^ 2 * K ^ 4 * ∫ ω, Real.exp ((|a| + r) * X ω ^ 2) ∂P ≤
        14 * a ^ 2 * K ^ 4 := by
      nlinarith [show 0 ≤ a ^ 2 * K ^ 4 by positivity]
    linarith [Real.add_one_le_exp (a * μ₂ + 14 * a ^ 2 * K ^ 4)]
  rw [show mgf (fun ω ↦ X ω ^ 2 - μ₂) P a =
      Real.exp (-(a * μ₂)) * ∫ ω, Real.exp (a * X ω ^ 2) ∂P by
    rw [mgf, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)]
  refine (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

private lemma sum_ite_mem_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Finset ι) (f : ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) = ∑ i ∈ Λ, ∑ j ∈ Λᶜ, f i j := by
  simp_rw [show ∀ i, ∑ j : ι, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
      if i ∈ Λ then ∑ j ∈ Λᶜ, f i j else 0 from fun i ↦ by
    by_cases hi : i ∈ Λ
    · simp only [hi, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hi], Finset.sum_ite_mem, Finset.univ_inter]

private lemma l2_opNorm_blockRestrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (Λ : Finset ι) :
    ‖Matrix.of (fun i j : ι ↦ if i ∈ Λ ∧ j ∈ Λᶜ then B i j else 0)‖ ≤ ‖B‖ := by
  let d (S : Finset ι) : Matrix ι ι ℝ := Matrix.diagonal fun i : ι ↦ if i ∈ S then 1 else 0
  have hd (S : Finset ι) : ‖d S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; split_ifs <;> norm_num
  rw [show Matrix.of (fun i j : ι ↦ if i ∈ Λ ∧ j ∈ Λᶜ then B i j else 0) = d Λ * B * d Λᶜ by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, d, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq']; by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λᶜ <;> simp [hi, hj]]
  refine ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ?_
  calc (‖d Λ‖ * ‖B‖) * ‖d Λᶜ‖ ≤ (1 * ‖B‖) * 1 := by gcongr; exacts [hd Λ, hd Λᶜ]
    _ = ‖B‖ := by ring

private lemma mgf_linear_subgaussian {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) v P) (s : Finset ι) (a : ι → ℝ) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * X i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * X i ω) ∂P ≤ Real.exp ((v : ℝ) / 2 * ∑ i ∈ s, a i ^ 2) := by
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (hindep.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop) (s := s)
    (fun i _ ↦ (hX i).const_mul (a i))
  refine ⟨by simpa [one_mul] using hsum.integrable_exp_mul 1, ?_⟩
  have hmgf := hsum.mgf_le 1
  simp only [mgf, one_mul, one_pow, mul_one, NNReal.coe_sum] at hmgf
  refine hmgf.trans_eq (congrArg Real.exp ?_)
  rw [show ∑ i ∈ s, ((⟨a i ^ 2, sq_nonneg (a i)⟩ * v : ℝ≥0) : ℝ) = (∑ i ∈ s, a i ^ 2) * (v : ℝ)
    by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ rfl]
  ring

private lemma lintegral_linear_gaussian {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ENNReal.ofReal (Real.exp ((∑ j : ι, c j ^ 2) / 2)) =
      ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (∑ j : ι, c j * g j))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γn : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (j : ι) (g : ι → ℝ) ↦ g j) γn :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  rw [← ofReal_integral_exp (mgf_linear_subgaussian hind (fun j ↦
    hasSubgaussianMGF_of_hasLaw_gaussianReal ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval _ j).map_eq⟩) Finset.univ c).1]
  congr 1
  have hcomp : iIndepFun (fun (j : ι) (g : ι → ℝ) ↦ c j * g j) γn :=
    hind.comp (fun j u ↦ c j * u) fun _ ↦ by fun_prop
  rw [show ∫ g : ι → ℝ, Real.exp (∑ j : ι, c j * g j) ∂γn =
      mgf (fun g : ι → ℝ ↦ ∑ j : ι, c j * g j) γn 1 by simp [mgf],
    hcomp.mgf_sum_of_aemeasurable (fun j _ ↦ ((measurable_pi_apply j).const_mul _).aemeasurable),
    Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mgf_const_mul, ← mgf_id_map (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval _ j).map_eq, mgf_id_gaussianReal]
  simp [mul_one, mul_comm]

private lemma lintegral_gaussian_quadForm_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {s : ℝ} (hs : 0 ≤ s) (hB : 2 * s * ‖B‖ ^ 2 < 1) :
    ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (s * ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (s * (∑ i : ι, ∑ j : ι, B i j ^ 2) / (1 - 2 * s * ‖B‖ ^ 2))) := by
  set γn : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set M := Bᵀ * B
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hM_herm := hM_psd.isHermitian
  have hM_eig_le (k : ι) : hM_herm.eigenvalues k ≤ ‖B‖ ^ 2 := by
    have h1 := norm_le_pi_norm hM_herm.eigenvalues k
    rwa [← hM_herm.l2_opNorm_eq_norm_eigenvalues, show ‖M‖ = ‖B‖ ^ 2 by
      simpa [M, sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose_mul_self B, Real.norm_eq_abs,
      abs_of_nonneg (hM_psd.eigenvalues_nonneg k)] at h1
  have hM_lt (k : ι) : 2 * s * hM_herm.eigenvalues k < 1 := by nlinarith [hM_eig_le k]
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = γn.map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
    congr 1; funext g; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hquad_eq (g : ι → ℝ) : ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2 =
      inner ℝ (WithLp.toLp 2 g) (M.toEuclideanLin (WithLp.toLp 2 g)) := by
    simp only [M, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hint_std : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (s * inner ℝ x (M.toEuclideanLin x))) (γn.map (WithLp.toLp 2)) :=
    hstd ▸ (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
      hM_herm s).mpr hM_lt
  rw [← ofReal_integral_exp (by simp_rw [hquad_eq]; exact (integrable_map_measure
    hint_std.aestronglyMeasurable hmeas_toLp.aemeasurable).mp hint_std)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htr : ∑ k : ι, hM_herm.eigenvalues k = ∑ i : ι, ∑ j : ι, B i j ^ 2 := by
    have h1 := hM_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← h1]
    simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  calc ∫ g : ι → ℝ, Real.exp (s * ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2) ∂γn
      = ∏ k : ι, (1 - 2 * s * hM_herm.eigenvalues k) ^ (-1 / 2 : ℝ) := by
        simp_rw [hquad_eq]
        rw [← TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hM_herm hM_lt, mgf, hstd,
          integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    _ = Real.exp (∑ k : ι, (1 / 2 : ℝ) * (-Real.log (1 - 2 * s * hM_herm.eigenvalues k))) := by
        rw [Real.exp_sum]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Real.rpow_def_of_pos (sub_pos.mpr (hM_lt k))]; congr 1; ring
    _ ≤ Real.exp (∑ k : ι, (1 / 2 : ℝ) *
          (2 * s * hM_herm.eigenvalues k / (1 - 2 * s * ‖B‖ ^ 2))) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
          have hu := hM_lt k
          have h1 := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hu)
          have h2 : (1 - 2 * s * hM_herm.eigenvalues k)⁻¹ - 1 =
              2 * s * hM_herm.eigenvalues k / (1 - 2 * s * hM_herm.eigenvalues k) := by
            field_simp [sub_ne_zero.mpr hu.ne']; ring
          have h3 : -Real.log (1 - 2 * s * hM_herm.eigenvalues k) ≤
              (1 - 2 * s * hM_herm.eigenvalues k)⁻¹ - 1 := by linarith only [h1]
          rw [h2] at h3
          exact h3.trans (div_le_div_of_nonneg_left
            (mul_nonneg (by positivity) (hM_psd.eigenvalues_nonneg k)) (by linarith)
            (by nlinarith [hM_eig_le k]))) (by positivity))
    _ = Real.exp (s * (∑ i : ι, ∑ j : ι, B i j ^ 2) / (1 - 2 * s * ‖B‖ ^ 2)) := by
        congr 1; rw [← htr, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma two_mul_sum_block_sq_le_offDiagPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Λ : Finset ι) :
    2 * (∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2) ≤ ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2 := by
  have hswap : ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2 = ∑ i ∈ Λᶜ, ∑ j ∈ Λ, A i j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : A i j = A j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA j) i
    rw [hij]
  have h1 : ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2 =
      ∑ i : ι, ∑ j : ι, if i ∈ Λ ∧ j ∈ Λᶜ then A i j ^ 2 else 0 :=
    (sum_ite_mem_compl Λ (fun i j ↦ A i j ^ 2)).symm
  have h2 : ∑ i ∈ Λᶜ, ∑ j ∈ Λ, A i j ^ 2 =
      ∑ i : ι, ∑ j : ι, if i ∈ Λᶜ ∧ j ∈ Λ then A i j ^ 2 else 0 := by
    simpa [compl_compl] using (sum_ite_mem_compl Λᶜ (fun i j ↦ A i j ^ 2)).symm
  calc 2 * (∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2)
      = (∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2) + (∑ i ∈ Λᶜ, ∑ j ∈ Λ, A i j ^ 2) := by
        rw [two_mul, ← hswap]
    _ = ∑ i : ι, ∑ j : ι, ((if i ∈ Λ ∧ j ∈ Λᶜ then A i j ^ 2 else 0) +
          (if i ∈ Λᶜ ∧ j ∈ Λ then A i j ^ 2 else 0)) := by
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
    _ ≤ ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ
        · simp [hi, hj, sq_nonneg]
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [hi, hj, Matrix.offDiagPart_apply_of_ne A hij]
        · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          simp [hi, hj, Matrix.offDiagPart_apply_of_ne A hij]
        · simp [hi, hj, sq_nonneg]

private lemma decoupled_exp_bound_symm {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {K : ℝ} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ P)
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Λ : Finset ι) {t : ℝ}
    (ht : 4 * √2 * K ^ 2 * ‖A‖ * |t| ≤ 1) :
    ∫ p : Ω × Ω, Real.exp (4 * t * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * X i p.1 * X j p.2)
        ∂(P.prod P) ≤
      Real.exp (8 * K ^ 4 * t ^ 2 * ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2) := by
  set B : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then A i j else 0
  set γn : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set v : ℝ≥0 := ⟨K ^ 2, sq_nonneg K⟩
  have hB_op : ‖B‖ ≤ ‖A‖ := l2_opNorm_blockRestrict_le A Λ
  have hB_sq_le : 2 * (8 * K ^ 4 * t ^ 2) * ‖B‖ ^ 2 ≤ 1 / 2 := by
    have h1 : (4 * √2 * K ^ 2 * ‖B‖ * |t|) ^ 2 ≤ 1 ^ 2 := by
      have h0 : 4 * √2 * K ^ 2 * ‖B‖ * |t| ≤ 1 := by
        calc 4 * √2 * K ^ 2 * ‖B‖ * |t|
            = (4 * √2 * K ^ 2 * |t|) * ‖B‖ := by ring
          _ ≤ (4 * √2 * K ^ 2 * |t|) * ‖A‖ :=
              mul_le_mul_of_nonneg_left hB_op (by positivity)
          _ = 4 * √2 * K ^ 2 * ‖A‖ * |t| := by ring
          _ ≤ 1 := ht
      exact pow_le_pow_left₀ (by positivity) h0 2
    have h2 : (4 * √2 * K ^ 2 * ‖B‖ * |t|) ^ 2 = 32 * K ^ 4 * t ^ 2 * ‖B‖ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; ring
    linarith
  simp_rw [show ∀ u v' : ι → ℝ, ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j * u i * v' j =
      ∑ i : ι, ∑ j : ι, B i j * u i * v' j from fun u v' ↦ by
    simpa [B, ite_mul] using (sum_ite_mem_compl Λ (fun i j ↦ A i j * u i * v' j)).symm]
  have hB_frob : 2 * (∑ i : ι, ∑ j : ι, B i j ^ 2) ≤
      ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2 := by
    rw [show ∑ i : ι, ∑ j : ι, B i j ^ 2 = ∑ i ∈ Λ, ∑ j ∈ Λᶜ, A i j ^ 2 by
      simpa [B, apply_ite (· ^ 2)] using (sum_ite_mem_compl Λ (fun i j ↦ A i j ^ 2))]
    exact two_mul_sum_block_sq_le_offDiagPart hA Λ
  have hmeas_prod : AEMeasurable
      (fun p : Ω × Ω ↦ Real.exp (4 * t * ∑ i : ι, ∑ j : ι, B i j * X i p.1 * X j p.2))
      (P.prod P) := ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (((hX i).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).const_mul (B i j)).mul
      ((hX j).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).const_mul _).exp
  refine (integrable_and_integral_exp_of_lintegral_le (Real.exp_nonneg _) hmeas_prod ?_).2
  rw [lintegral_prod _ hmeas_prod.ennreal_ofReal]
  have hinner (ω₁ : Ω) :
      ∫⁻ ω₂, ENNReal.ofReal (Real.exp (4 * t * ∑ i : ι, ∑ j : ι, B i j * X i ω₁ * X j ω₂)) ∂P ≤
        ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp
          (∑ i : ι, (4 * t * K * ∑ j : ι, B i j * g j) * X i ω₁)) ∂γn := by
    simp_rw [show ∀ ω₂, 4 * t * ∑ i : ι, ∑ j : ι, B i j * X i ω₁ * X j ω₂ =
        ∑ j : ι, (4 * t * ∑ i : ι, B i j * X i ω₁) * X j ω₂ from fun ω₂ ↦ by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hmgf := mgf_linear_subgaussian hindep hX Finset.univ (fun j ↦ 4 * t * ∑ i, B i j * X i ω₁)
    set c : ι → ℝ := fun j ↦ 4 * t * K * ∑ i : ι, B i j * X i ω₁
    rw [← ofReal_integral_exp hmgf.1]
    refine (ENNReal.ofReal_le_ofReal (hmgf.2.trans_eq (congrArg Real.exp (show
        ((v : ℝ) / 2) * ∑ j : ι, (4 * t * ∑ i : ι, B i j * X i ω₁) ^ 2 =
          (∑ j : ι, c j ^ 2) / 2 by
      have hv_coe : (v : ℝ) = K ^ 2 := rfl
      rw [hv_coe, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; ring)))).trans ?_
    rw [lintegral_linear_gaussian c]; refine le_of_eq (lintegral_congr fun g ↦ ?_); congr 2
    simp only [c]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∫⁻ ω₁, ∫⁻ ω₂, ENNReal.ofReal
          (Real.exp (4 * t * ∑ i : ι, ∑ j : ι, B i j * X i ω₁ * X j ω₂)) ∂P ∂P
      ≤ ∫⁻ g : ι → ℝ, ∫⁻ ω₁, ENNReal.ofReal (Real.exp
          (∑ i : ι, (4 * t * K * ∑ j : ι, B i j * g j) * X i ω₁)) ∂P ∂γn :=
        (lintegral_mono hinner).trans_eq (lintegral_lintegral_swap
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            (show Measurable fun p : Ω × (ι → ℝ) ↦
              4 * t * K * ∑ j : ι, B i j * p.2 j by fun_prop).aemeasurable.mul
            ((hX i).aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).exp.ennreal_ofReal)
    _ ≤ ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp
          (8 * K ^ 4 * t ^ 2 * ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2)) ∂γn :=
        lintegral_mono fun g ↦ by
          have hmgf := mgf_linear_subgaussian hindep hX Finset.univ
            (fun i ↦ 4 * t * K * ∑ j : ι, B i j * g j)
          rw [← ofReal_integral_exp hmgf.1]
          have hv_coe : (v : ℝ) = K ^ 2 := rfl
          exact ENNReal.ofReal_le_ofReal (hmgf.2.trans_eq (congrArg Real.exp (by
            rw [hv_coe, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring)))
    _ ≤ ENNReal.ofReal (Real.exp (8 * K ^ 4 * t ^ 2 * (∑ i : ι, ∑ j : ι, B i j ^ 2) /
          (1 - 2 * (8 * K ^ 4 * t ^ 2) * ‖B‖ ^ 2))) :=
        lintegral_gaussian_quadForm_psd B (by positivity) (by linarith)
    _ ≤ ENNReal.ofReal (Real.exp (8 * K ^ 4 * t ^ 2 *
          ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hden : 1 / 2 ≤ 1 - 2 * (8 * K ^ 4 * t ^ 2) * ‖B‖ ^ 2 := by linarith
        rw [div_le_iff₀ (by linarith)]
        have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hcoeff_nn : 0 ≤ 8 * K ^ 4 * t ^ 2 := by positivity
        calc 8 * K ^ 4 * t ^ 2 * ∑ i : ι, ∑ j : ι, B i j ^ 2
            ≤ (8 * K ^ 4 * t ^ 2 * ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2) * (1 / 2) := by
              nlinarith [hB_frob]
          _ ≤ (8 * K ^ 4 * t ^ 2 * ∑ i : ι, ∑ j : ι, A.offDiagPart i j ^ 2) *
                (1 - 2 * (8 * K ^ 4 * t ^ 2) * ‖B‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hden (mul_nonneg hcoeff_nn hsum_nn)

private lemma mgf_quadForm_symm_sub_integral_le_36 {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    {K : ℝ} (hK : 0 < K) (hX : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ P)
    {B : Matrix ι ι ℝ} (hB_symm : Bᵀ = B) {lam : ℝ}
    (hlam : 8 * √2 * K ^ 2 * ‖B‖ * |lam| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm B X ω - ∫ ω', quadForm B X ω' ∂P))) P ∧
      mgf (fun ω ↦ quadForm B X ω - ∫ ω', quadForm B X ω' ∂P) P lam ≤
        Real.exp (36 * lam ^ 2 * K ^ 4 * ∑ i : ι, ∑ j : ι, B i j ^ 2) := by
  let μ : ι → ℝ := fun i ↦ ∫ ω', X i ω' ^ 2 ∂P
  let D : Ω → ℝ := fun ω ↦ ∑ i : ι, B i i * (X i ω ^ 2 - μ i)
  let O : Ω → ℝ := quadForm B.offDiagPart X
  have hsplit : (fun ω ↦ quadForm B X ω - ∫ ω', quadForm B X ω' ∂P) =
      fun ω ↦ D ω + O ω := by
    rw [integral_quadForm_eq_sum_diag B hindep (fun i ↦ (hX i).integrable)
      (fun i ↦ ((hX i).memLp 2).integrable_sq) (fun i ↦ (hX i).integral_eq_zero)]
    funext ω
    dsimp only [D, O, μ]
    rw [quadForm_eq_diag_add_offDiag, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2lam : 4 * √2 * K ^ 2 * ‖B‖ * |2 * lam| ≤ 1 := by
    rw [abs_mul, abs_of_pos two_pos]; linarith
  let vK : ℝ≥0 := ⟨K ^ 2, sq_nonneg K⟩
  have h4lt : 4 * (vK : ℝ) * ‖B‖ * |2 * lam| < 1 := by
    have hsqrt2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    change 4 * K ^ 2 * ‖B‖ * |2 * lam| < 1
    have h1 : 4 * K ^ 2 * ‖B‖ * |2 * lam| ≤ 1 / √2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show 4 * K ^ 2 * ‖B‖ * |2 * lam| * √2 = 4 * √2 * K ^ 2 * ‖B‖ * |2 * lam| by ring]
    exact h1.trans_lt ((div_lt_one (by positivity)).2 hsqrt2)
  have hdiag_i (i : ι) :
      Integrable (fun ω ↦ Real.exp ((2 * lam) * (B i i * (X i ω ^ 2 - μ i)))) P ∧
        mgf (fun ω ↦ B i i * (X i ω ^ 2 - μ i)) P (2 * lam) ≤
          Real.exp (14 * (2 * lam * B i i) ^ 2 * K ^ 4) := by
    have hai : 4 * √2 * K ^ 2 * |2 * lam * B i i| ≤ 1 := by
      rw [abs_mul]
      calc 4 * √2 * K ^ 2 * (|2 * lam| * |B i i|)
          = (4 * √2 * K ^ 2 * |2 * lam|) * |B i i| := by ring
        _ ≤ (4 * √2 * K ^ 2 * |2 * lam|) * ‖B‖ :=
            mul_le_mul_of_nonneg_left (Matrix.abs_diag_le_l2_opNorm B i) (by positivity)
        _ = 4 * √2 * K ^ 2 * ‖B‖ * |2 * lam| := by ring
        _ ≤ 1 := h2lam
    have h14 := mgf_sq_sub_integral_le_14 hK (hX i) hai
    refine ⟨by simpa [mul_assoc] using h14.1, ?_⟩
    simpa [mgf, mul_assoc] using h14.2
  have hind_D : iIndepFun (fun i ω ↦ B i i * (X i ω ^ 2 - μ i)) P :=
    hindep.comp (fun i x ↦ B i i * (x ^ 2 - μ i)) fun _ ↦ by fun_prop
  have hmeas_D (i : ι) : AEMeasurable (fun ω ↦ B i i * (X i ω ^ 2 - μ i)) P :=
    (((hX i).aemeasurable.pow_const 2).sub_const (μ i)).const_mul (B i i)
  have hint_2D : Integrable (fun ω ↦ Real.exp ((2 * lam) * D ω)) P :=
    hind_D.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ hmeas_D i)
      (fun i _ ↦ (hdiag_i i).1)
  have hmgf_2D : mgf D P (2 * lam) ≤ Real.exp (56 * lam ^ 2 * K ^ 4 * ∑ i : ι, B i i ^ 2) := by
    rw [show D = fun ω ↦ ∑ i ∈ Finset.univ, B i i * (X i ω ^ 2 - μ i) from rfl,
      hind_D.mgf_sum_of_aemeasurable (fun i _ ↦ hmeas_D i)]
    calc ∏ i ∈ Finset.univ, mgf (fun ω ↦ B i i * (X i ω ^ 2 - μ i)) P (2 * lam)
        ≤ ∏ i ∈ Finset.univ, Real.exp (14 * (2 * lam * B i i) ^ 2 * K ^ 4) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ (hdiag_i i).2)
      _ = Real.exp (∑ i : ι, 14 * (2 * lam * B i i) ^ 2 * K ^ 4) := (Real.exp_sum _ _).symm
      _ = Real.exp (56 * lam ^ 2 * K ^ 4 * ∑ i : ι, B i i ^ 2) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hoff_sg := hindep.hasTwoSidedSubGammaMGF_quadForm_offDiagPart hX B
  have hct_off : ((4 * vK * ‖B‖₊ : ℝ≥0) : ℝ) * |2 * lam| < 1 := by
    simpa [NNReal.coe_mul] using h4lt
  have hint_2O : Integrable (fun ω ↦ Real.exp ((2 * lam) * O ω)) P :=
    hoff_sg.integrable_exp_mul hct_off
  have hmgf_2O : mgf O P (2 * lam) ≤
      Real.exp (32 * lam ^ 2 * K ^ 4 * ∑ i : ι, ∑ j : ι, B.offDiagPart i j ^ 2) := by
    obtain ⟨Λ, hΛ⟩ := mgf_quadFormOffDiag_le_decoupled hindep hX B h4lt
    refine hΛ.trans ((decoupled_exp_bound_symm hK hindep hX hB_symm Λ h2lam).trans_eq ?_)
    congr 1; ring
  have hmem_D : MemLp (fun ω ↦ Real.exp (lam * D ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq]
    · simpa [← Real.exp_nat_mul, mul_assoc] using hint_2D
    · exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas_D i).const_mul
        lam).exp.aestronglyMeasurable
  have hmem_O : MemLp (fun ω ↦ Real.exp (lam * O ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq]
    · simpa [← Real.exp_nat_mul, mul_assoc] using hint_2O
    · exact ((hoff_sg.right.aemeasurable.const_mul lam).exp).aestronglyMeasurable
  have hsplit_apply (ω : Ω) : quadForm B X ω - ∫ ω', quadForm B X ω' ∂P = D ω + O ω :=
    congr_fun hsplit ω
  simp_rw [hsplit_apply]
  refine ⟨?_, ?_⟩
  · have hmul : Integrable (fun ω ↦ Real.exp (lam * D ω) * Real.exp (lam * O ω)) P :=
      hmem_D.integrable_mul hmem_O
    simpa only [mul_add, Real.exp_add] using hmul
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by simpa using hmem_D) (by simpa using hmem_O)
  simp_rw [show ∀ (W : Ω → ℝ) (ω : Ω), Real.exp (lam * W ω) ^ (2 : ℝ) = Real.exp (2 * lam * W ω)
    from fun W ω ↦ by rw [← Real.exp_mul]; congr 1; ring] at hcs
  have hmgf_cs : mgf (fun ω ↦ D ω + O ω) P lam ≤
      mgf D P (2 * lam) ^ (1 / 2 : ℝ) * mgf O P (2 * lam) ^ (1 / 2 : ℝ) := by
    simpa only [mgf, mul_add, Real.exp_add] using hcs
  refine hmgf_cs.trans ((mul_le_mul
    (Real.rpow_le_rpow mgf_nonneg hmgf_2D (by positivity))
    (Real.rpow_le_rpow mgf_nonneg hmgf_2O (by positivity))
    (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans ?_)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [← Matrix.sum_diag_sq_add_sum_offDiagPart_sq B]
  have hd_nn : 0 ≤ ∑ i : ι, B i i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ho_nn : 0 ≤ ∑ i : ι, ∑ j : ι, B.offDiagPart i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ lam ^ 2 * K ^ 4 := by positivity
  nlinarith

end SymmetricHansonWright36

/-! ### 2. Finite-horizon matrix reduction -/

section FiniteQuadFormMGF

private noncomputable def truncMat {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Matrix (Fin d) (Fin k × Fin p) ℝ :=
  Matrix.of fun i u ↦ ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (u.1.1, u.2))⟫_ℝ

private noncomputable def gramMat {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ :=
  (truncMat A k)ᵀ * truncMat A k

private lemma gramMat_transpose {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (gramMat A k)ᵀ = gramMat A k := by
  simp [gramMat, Matrix.transpose_mul]

private lemma l2_opNorm_truncMat_le {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖truncMat A k‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  let x : L2Seq p := ∑ u : Fin k × Fin p, v.ofLp u • l2Basis p (u.1.1, u.2)
  have hx_norm : ‖x‖ = ‖v‖ := by
    have horth : Orthonormal ℝ (fun u : Fin k × Fin p ↦ l2Basis p (u.1.1, u.2)) :=
      (l2Basis p).orthonormal.comp (f := fun u : Fin k × Fin p ↦ (u.1.1, u.2)) fun u v huv ↦ by
        rcases u with ⟨⟨t₁, ht₁⟩, q₁⟩
        rcases v with ⟨⟨t₂, ht₂⟩, q₂⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at huv ⊢
        exact huv
    rw [← sq_eq_sq₀ (norm_nonneg x) (norm_nonneg v)]
    dsimp only [x]
    have hpair : Pairwise fun u₁ u₂ : Fin k × Fin p ↦
        ⟪v.ofLp u₁ • l2Basis p (u₁.1.1, u₁.2), v.ofLp u₂ • l2Basis p (u₂.1.1, u₂.2)⟫_ℝ = 0 := by
      intro u₁ u₂ hne
      rw [inner_smul_left, inner_smul_right, horth.2 hne, mul_zero, mul_zero]
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (hpair.set_pairwise (↑(Finset.univ : Finset (Fin k × Fin p)))),
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [norm_smul, horth.1 u, mul_one]
  have hAx : A x = (truncMat A k).toEuclideanLin v := by
    ext i
    dsimp only [x, truncMat]
    rw [map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  rw [← hAx, ← hx_norm]
  exact A.le_opNorm x

private lemma frobSq_truncMat_le {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤) (k : ℕ) :
    ∑ i : Fin d, ∑ u : Fin k × Fin p, truncMat A k i u ^ 2 ≤ A.hilbertSchmidtNorm ^ 2 := by
  rw [sq_hilbertSchmidtNorm_eq_tsum A]
  have hsum_t : Summable fun t : ℕ ↦
      ∑ i : Fin d, ∑ q : Fin p, ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 := by
    have h1 := (hilbertSchmidtEnergy_ne_top_iff_summable A).1 hA
    have heq : (fun t : ℕ ↦ ∑ i : Fin d, ∑ q : Fin p,
        ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2) =
        fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
      ext t
      simp_rw [sq_norm_apply_l2Basis]
      exact Finset.sum_comm
    rw [heq]; exact h1
  calc ∑ i : Fin d, ∑ u : Fin k × Fin p, truncMat A k i u ^ 2
      = ∑ t : Fin k, ∑ i : Fin d, ∑ q : Fin p,
          ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t.1, q))⟫_ℝ ^ 2 := by
        simp_rw [Fintype.sum_prod_type, truncMat, Matrix.of_apply]
        rw [Finset.sum_comm]
    _ = ∑ t ∈ Finset.range k, ∑ i : Fin d, ∑ q : Fin p,
          ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range]
    _ ≤ ∑' t : ℕ, ∑ i : Fin d, ∑ q : Fin p,
          ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 :=
        hsum_t.sum_le_tsum (Finset.range k) fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma l2_opNorm_gramMat_le {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖gramMat A k‖ ≤ ‖A‖ ^ 2 := by
  dsimp only [gramMat]
  have h1 : ‖(truncMat A k)ᵀ * truncMat A k‖ = ‖truncMat A k‖ ^ 2 := by
    simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self (truncMat A k)
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_truncMat_le A k) 2

private lemma frobSq_gramMat_le {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤) (k : ℕ) :
    ∑ u : Fin k × Fin p, ∑ v : Fin k × Fin p, gramMat A k u v ^ 2 ≤
      ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 := by
  let C := truncMat A k
  have hcol (v : Fin k × Fin p) :
      ∑ u : Fin k × Fin p, gramMat A k u v ^ 2 ≤ ‖C‖ ^ 2 * ∑ i : Fin d, C i v ^ 2 := by
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ C i v)
    let y : EuclideanSpace ℝ (Fin k × Fin p) :=
      (EuclideanSpace.equiv (Fin k × Fin p) ℝ).symm (Cᵀ *ᵥ x.ofLp)
    have hy_entry (u : Fin k × Fin p) : y.ofLp u = gramMat A k u v := by
      change (Cᵀ *ᵥ x.ofLp) u = ((Cᵀ * C) u v)
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, x]
    have hy_norm : ‖y‖ ^ 2 = ∑ u : Fin k × Fin p, gramMat A k u v ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hy_entry]
    have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin d, C i v ^ 2 := by
      simp only [x, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hop : ‖y‖ ≤ ‖Cᵀ‖ * ‖x‖ := Cᵀ.l2_opNorm_mulVec x
    have hCT : ‖Cᵀ‖ = ‖C‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose C
    rw [hCT] at hop
    rw [← hy_norm, ← hx_norm]
    calc ‖y‖ ^ 2 ≤ (‖C‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hop 2
      _ = ‖C‖ ^ 2 * ‖x‖ ^ 2 := by ring
  calc ∑ u : Fin k × Fin p, ∑ v : Fin k × Fin p, gramMat A k u v ^ 2
      = ∑ v : Fin k × Fin p, ∑ u : Fin k × Fin p, gramMat A k u v ^ 2 := Finset.sum_comm
    _ ≤ ∑ v : Fin k × Fin p, ‖C‖ ^ 2 * ∑ i : Fin d, C i v ^ 2 :=
        Finset.sum_le_sum fun v _ ↦ hcol v
    _ = ‖C‖ ^ 2 * ∑ i : Fin d, ∑ v : Fin k × Fin p, C i v ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 := by
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg C) (l2_opNorm_truncMat_le A k) 2)
          (frobSq_truncMat_le A hA k)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sq_nonneg _)

private lemma norm_sq_partialSum_eq_quadForm {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ‖partialSum A z k ω‖ ^ 2 =
      quadForm (gramMat A k) (fun u ω' ↦ z u.1.1 u.2 ω') ω := by
  have hcoord : ∀ i : Fin d,
      (partialSum A z k ω).ofLp i =
        ∑ u : Fin k × Fin p, truncMat A k i u * z u.1.1 u.2 ω := by
    intro i
    have h1 : (partialSum A z k ω).ofLp i =
        ∑ t ∈ Finset.range k, ∑ q : Fin p, z t q ω * (A (l2Basis p (t, q))).ofLp i := by
      simp only [partialSum_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [h1, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [truncMat, Matrix.of_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    ring
  rw [EuclideanSpace.norm_sq_eq, quadForm_def]
  have hsum_i : (∑ i : Fin d, ‖(partialSum A z k ω).ofLp i‖ ^ 2) =
      ∑ i : Fin d, ∑ u : Fin k × Fin p, ∑ v : Fin k × Fin p,
        truncMat A k i u * truncMat A k i v * z u.1.1 u.2 ω * z v.1.1 v.2 ω := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hcoord i, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum_i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [gramMat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

private lemma mgf_partialSum_quadForm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    {lam : ℝ} (hlam : 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| ≤ 1) (k : ℕ) :
    Integrable (fun ω ↦
        Real.exp (lam * (‖partialSum A z k ω‖ ^ 2 - ∫ ω', ‖partialSum A z k ω'‖ ^ 2 ∂P))) P ∧
      mgf (fun ω ↦ ‖partialSum A z k ω‖ ^ 2 - ∫ ω', ‖partialSum A z k ω'‖ ^ 2 ∂P) P lam ≤
        Real.exp (36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) := by
  have hinj : Function.Injective (fun u : Fin k × Fin p ↦ (u.1.1, u.2)) := by
    intro u v huv
    rcases u with ⟨⟨t₁, ht₁⟩, q₁⟩
    rcases v with ⟨⟨t₂, ht₂⟩, q₂⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq] at huv ⊢
    exact huv
  have hind_k : iIndepFun (fun u : Fin k × Fin p ↦ fun ω ↦ z u.1.1 u.2 ω) P :=
    hind.precomp hinj
  have hB_le : 8 * √2 * K ^ 2 * ‖gramMat A k‖ * |lam| ≤ 1 := by
    calc 8 * √2 * K ^ 2 * ‖gramMat A k‖ * |lam|
        = (8 * √2 * K ^ 2 * |lam|) * ‖gramMat A k‖ := by ring
      _ ≤ (8 * √2 * K ^ 2 * |lam|) * ‖A‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (l2_opNorm_gramMat_le A k) (by positivity)
      _ = 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| := by ring
      _ ≤ 1 := hlam
  have hfin := mgf_quadForm_symm_sub_integral_le_36 hind_k hK (fun u ↦ hz u.1.1 u.2)
    (gramMat_transpose A k) hB_le
  simp_rw [norm_sq_partialSum_eq_quadForm A z k]
  refine ⟨hfin.1, hfin.2.trans (Real.exp_le_exp.2 ?_)⟩
  calc 36 * lam ^ 2 * K ^ 4 *
          ∑ u : Fin k × Fin p, ∑ v : Fin k × Fin p, gramMat A k u v ^ 2
      ≤ 36 * lam ^ 2 * K ^ 4 * (‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) :=
        mul_le_mul_of_nonneg_left (frobSq_gramMat_le A hA k) (by positivity)
    _ = 36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 := by ring

private lemma aestronglyMeasurable_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, AEStronglyMeasurable (z t q) P) (k : ℕ) :
    AEStronglyMeasurable (partialSum A z k) P := by
  have hsum : partialSum A z k =
      ∑ t ∈ Finset.range k, ∑ q : Fin p, fun ω ↦ z t q ω • A (l2Basis p (t, q)) := by
    ext ω
    simp only [partialSum_def, Finset.sum_apply]
  rw [hsum]
  exact Finset.aestronglyMeasurable_sum (Finset.range k) fun t _ ↦
    Finset.aestronglyMeasurable_sum Finset.univ fun q _ ↦ (hz t q).smul_const _

end FiniteQuadFormMGF

/-! ### 3. Semi-infinite MGF bound (`\label{lem:mgf_HW}`) -/

section SemiInfiniteMGF

private lemma lintegral_exp_semiInfinite_quadForm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    {lam : ℝ} (hlam : 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| ≤ 1) :
    Integrable (fun ω ↦
        Real.exp (lam * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P))) P ∧
      mgf (fun ω ↦ ‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P) P lam ≤
        Real.exp (36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hmem_z : ∀ t q, MemLp (z t q) 2 P := fun t q ↦ (hz t q).memLp 2
  have hind_t := iIndepFun_time_of_prod (fun t q ↦ (hz t q).aemeasurable) hind
  have hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0 := fun t q ↦ (hz t q).integral_eq_zero
  have hvar : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ K ^ 2 := fun t q ↦ (hz t q).integral_sq_le
  have hae_lim := ae_tendsto_partialSum A hA hmem_z hind_t hmean (sq_nonneg K) hvar
  have htend_int := tendsto_integral_sq_norm_partialSum A hA hmem_z hind_t hmean (sq_nonneg K) hvar
  have hasm_ext : AEStronglyMeasurable (semiInfiniteExt A z) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ aestronglyMeasurable_partialSum A (fun t q ↦ (hz t q).aestronglyMeasurable) k)
      hae_lim
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal
    (Real.exp (lam * (‖partialSum A z k ω‖ ^ 2 - ∫ ω', ‖partialSum A z k ω'‖ ^ 2 ∂P)))
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (Real.exp (lam * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)))
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) P := fun k ↦
    (mgf_partialSum_quadForm_le A hA hK hind hz hlam k).1.aemeasurable.ennreal_ofReal
  have hae_liminf : ∀ᵐ ω ∂P, G ω = Filter.liminf (fun k ↦ F k ω) atTop := by
    filter_upwards [hae_lim] with ω hω
    have hnorm_sq : Tendsto (fun k ↦ ‖partialSum A z k ω‖ ^ 2) atTop
        (𝓝 (‖semiInfiniteExt A z ω‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp hω
    have hsub := hnorm_sq.sub htend_int
    have hexp : Tendsto (fun k ↦ F k ω) atTop (𝓝 (G ω)) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousAt.tendsto.comp hsub
    exact hexp.liminf_eq.symm
  have hfatou : ∫⁻ ω, G ω ∂P ≤ Filter.liminf (fun k ↦ ∫⁻ ω, F k ω ∂P) atTop := by
    calc ∫⁻ ω, G ω ∂P
        = ∫⁻ ω, Filter.liminf (fun k ↦ F k ω) atTop ∂P := lintegral_congr_ae hae_liminf
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ ω, F k ω ∂P) atTop := lintegral_liminf_le' hF_meas
  let C : ℝ := Real.exp (36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2)
  have hliminf_le : Filter.liminf (fun k ↦ ∫⁻ ω, F k ω ∂P) atTop ≤ ENNReal.ofReal C := by
    refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently (.of_forall fun k ↦ ?_))
    have hk := mgf_partialSum_quadForm_le A hA hK hind hz hlam k
    rw [← ofReal_integral_exp hk.1]
    exact ENNReal.ofReal_le_ofReal hk.2
  have hG_asm : AEMeasurable (fun ω ↦
      Real.exp (lam * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P))) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable
      (((hasm_ext.norm.pow 2).sub aestronglyMeasurable_const).const_mul lam)).aemeasurable
  exact integrable_and_integral_exp_of_lintegral_le (Real.exp_nonneg _) hG_asm
    (hfatou.trans hliminf_le)

/-- **Integrability of the exponential quadratic form** (`\label{lem:mgf_HW}`): for any
Hilbert–Schmidt operator `A` and independent zero-mean `K²`-sub-Gaussian innovations `z`,
`exp(lam * (‖A(z)‖² - E ‖A(z)‖²))` is integrable whenever `8√2 K² ‖A‖² |lam| ≤ 1`. -/
theorem integrable_exp_semiInfinite_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    {lam : ℝ} (hlam : 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| ≤ 1) :
    Integrable (fun ω ↦
      Real.exp (lam * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P))) P :=
  (lintegral_exp_semiInfinite_quadForm_le A hA hK hind hz hlam).1

/-- **Semi-infinite Hanson–Wright MGF bound** (`\label{lem:mgf_HW}`): for any Hilbert–Schmidt
operator `A` and independent zero-mean `K²`-sub-Gaussian innovations `z`,
$$\mathbb{E}\exp(\lambda(\|A(z)\|^2 - \mathbb{E}\|A(z)\|^2)) \le
\exp(36 \lambda^2 K^4 \|A\|_{\mathrm{op}}^2 \|A\|_{\mathrm{F}}^2)$$
for all `8√2 K² ‖A‖² |lam| ≤ 1`. -/
theorem mgf_semiInfinite_quadForm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    {lam : ℝ} (hlam : 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |lam| ≤ 1) :
    mgf (fun ω ↦ ‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P) P lam ≤
      Real.exp (36 * lam ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) :=
  (lintegral_exp_semiInfinite_quadForm_le A hA hK hind hz hlam).2

end SemiInfiniteMGF

/-! ### 4. Semi-infinite Hanson–Wright tail inequality (`\label{thm:HW}`) -/

section SemiInfiniteTail

private lemma chernoff_one_sided_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA_ne : A ≠ 0) (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    {sgn α : ℝ} (hsgn : |sgn| = 1) (hα : 0 < α) :
    P.real {ω | α * A.hilbertSchmidtNorm ^ 2 <
        sgn * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} ≤
      Real.exp (-min (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
        (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hop_pos : 0 < ‖A‖ := norm_pos_iff.2 hA_ne
  have hfrob_pos : 0 < A.hilbertSchmidtNorm := by
    by_contra hle
    push Not at hle
    have hzero : A.hilbertSchmidtNorm = 0 := le_antisymm hle A.hilbertSchmidtNorm_nonneg
    have hsq0 : A.hilbertSchmidtNorm ^ 2 = 0 := by rw [hzero]; norm_num
    rw [sq_hilbertSchmidtNorm_eq_tsum A] at hsq0
    have hsum_t : Summable fun t : ℕ ↦ ∑ i : Fin d, ∑ q : Fin p,
        ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 := by
      have h1 := (hilbertSchmidtEnergy_ne_top_iff_summable A).1 hA
      have heq : (fun t : ℕ ↦ ∑ i : Fin d, ∑ q : Fin p,
          ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2) =
          fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
        ext t; simp_rw [sq_norm_apply_l2Basis]; exact Finset.sum_comm
      rw [heq]; exact h1
    have hterm0 (t : ℕ) : ∑ i : Fin d, ∑ q : Fin p,
        ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 = 0 := by
      have hnn (n : ℕ) : 0 ≤ ∑ i : Fin d, ∑ q : Fin p,
          ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (n, q))⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact le_antisymm ((hsum_t.le_tsum t fun n _ ↦ hnn n).trans_eq hsq0) (hnn t)
    apply hA_ne
    have hbasis_zero : ∀ u : ℕ × Fin p, A (l2Basis p u) = 0 := by
      rintro ⟨t, q⟩
      ext i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 (hterm0 t) i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1 q (Finset.mem_univ q)
      have h3 : ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ = 0 :=
        sq_eq_zero_iff.1 h2
      simpa [EuclideanSpace.inner_single_left] using h3
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hhas : HasSum (fun u : ℕ × Fin p ↦ ((l2Basis p).repr x u) • A (l2Basis p u)) (A x) := by
      have hrepr := ((l2Basis p).hasSum_repr x).map A.toLinearMap A.continuous
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, map_smul] using hrepr
    simp_rw [hbasis_zero, smul_zero] at hhas
    exact hhas.unique hasSum_zero
  let t : ℝ := α * A.hilbertSchmidtNorm ^ 2
  have ht_pos : 0 < t := by positivity
  let lamMax : ℝ := (8 * √2 * K ^ 2 * ‖A‖ ^ 2)⁻¹
  have hlamMax_pos : 0 < lamMax := by positivity
  let lamOpt : ℝ := t / (72 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2)
  have hlamOpt_pos : 0 < lamOpt := by positivity
  let lam : ℝ := min lamOpt lamMax
  have hlam_pos : 0 < lam := lt_min hlamOpt_pos hlamMax_pos
  have hlam_le_max : lam ≤ lamMax := min_le_right _ _
  have hcond : 8 * √2 * K ^ 2 * ‖A‖ ^ 2 * |sgn * lam| ≤ 1 := by
    rw [abs_mul, hsgn, one_mul, abs_of_pos hlam_pos]
    exact (mul_le_mul_of_nonneg_left hlam_le_max (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hint := integrable_exp_semiInfinite_quadForm A hA hK hind hz hcond
  have hmgf := mgf_semiInfinite_quadForm_le A hA hK hind hz hcond
  have hmarkov : P.real {ω | t < sgn * (‖semiInfiniteExt A z ω‖ ^ 2 -
      ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} ≤
      Real.exp (-lam * t) *
        mgf (fun ω ↦ ‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P) P
          (sgn * lam) := by
    let f : Ω → ℝ := fun ω ↦ Real.exp ((sgn * lam) * (‖semiInfiniteExt A z ω‖ ^ 2 -
        ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P))
    let f' : Ω → ℝ := hint.aemeasurable.mk f
    have hae_f : f =ᵐ[P] f' := hint.aemeasurable.ae_eq_mk
    let S' : Set Ω := {ω | Real.exp (lam * t) ≤ f' ω}
    have hS'_meas : MeasurableSet S' :=
      measurableSet_le measurable_const hint.aemeasurable.measurable_mk
    have hS_ae : {ω | Real.exp (lam * t) ≤ f ω} =ᵐ[P] S' :=
      hae_f.mono fun ω hω ↦ by simp only [S', Set.mem_ofPred_eq, hω]
    have hlint_le : ENNReal.ofReal (Real.exp (lam * t)) * P {ω | Real.exp (lam * t) ≤ f ω} ≤
        ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
      rw [measure_congr hS_ae, ← setLIntegral_const S' (ENNReal.ofReal (Real.exp (lam * t)))]
      calc ∫⁻ _ in S', ENNReal.ofReal (Real.exp (lam * t)) ∂P
          ≤ ∫⁻ ω in S', ENNReal.ofReal (f' ω) ∂P :=
            setLIntegral_mono' hS'_meas fun _ hω ↦ ENNReal.ofReal_le_ofReal hω
        _ ≤ ∫⁻ ω, ENNReal.ofReal (f' ω) ∂P := setLIntegral_le_lintegral S' _
        _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P :=
            lintegral_congr_ae (hae_f.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
    rw [← ofReal_integral_exp hint] at hlint_le
    have hreal : Real.exp (lam * t) * P.real {ω | Real.exp (lam * t) ≤ f ω} ≤
        ∫ ω, f ω ∂P := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at h1
      exact h1
    have hsub_set : {ω | t < sgn * (‖semiInfiniteExt A z ω‖ ^ 2 -
        ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} ⊆ {ω | Real.exp (lam * t) ≤ f ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, f] at hω ⊢
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hω.le hlam_pos.le
      linarith
    have hmono_meas : P.real {ω | t < sgn * (‖semiInfiniteExt A z ω‖ ^ 2 -
        ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} ≤
        P.real {ω | Real.exp (lam * t) ≤ f ω} :=
      measureReal_mono hsub_set
    have hmul_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    rw [mgf, neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' hmul_pos]
    exact (mul_le_mul_of_nonneg_left hmono_meas hmul_pos.le).trans hreal
  have hexp_le : Real.exp (-lam * t) *
      Real.exp (36 * (sgn * lam) ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2) ≤
      Real.exp (-min (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
        (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsgn_sq : (sgn * lam) ^ 2 = lam ^ 2 := by
      rw [mul_pow, ← sq_abs sgn, hsgn]; ring
    rw [hsgn_sq]
    by_cases hregime : lamOpt ≤ lamMax
    · have hlam_eq : lam = lamOpt := min_eq_left hregime
      rw [hlam_eq]
      refine le_trans (le_of_eq ?_) (neg_le_neg (min_le_left _ _))
      dsimp only [lamOpt, t]
      field_simp [hK.ne', hop_pos.ne', hfrob_pos.ne']
      ring
    · push Not at hregime
      have hlam_eq : lam = lamMax := min_eq_right hregime.le
      rw [hlam_eq]
      have hquad_le : 36 * lamMax ^ 2 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 ≤
          lamMax * t / 2 := by
        have hlt : 72 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 * lamMax < t := by
          have h1 := (lt_div_iff₀ (by positivity :
            0 < 72 * K ^ 4 * ‖A‖ ^ 2 * A.hilbertSchmidtNorm ^ 2)).1 hregime
          linarith
        nlinarith [hlamMax_pos]
      have hlin_eq : lamMax * t / 2 =
          α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2) := by
        dsimp only [lamMax, t]
        field_simp [hK.ne', hop_pos.ne']
        ring
      have hneg := neg_le_neg (min_le_right
        (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
        (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2)))
      linarith
  exact hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans hexp_le)

/-- **Semi-infinite Hanson–Wright inequality** (`\label{thm:HW}`, `\label{eq:HW_inequality}`):
for any nonzero Hilbert–Schmidt operator `A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)` and
independent zero-mean `K²`-sub-Gaussian innovations `z = {z_t}_{t ≥ 0}`,
$$\mathbb{P}\left\{\left|\|A(z)\|^2 - \mathbb{E}\|A(z)\|^2\right| >
\alpha \|A\|_{\mathrm{F}}^2\right\}
\le 2 \exp\left(-\min\left\{\frac{\alpha^2 \|A\|_{\mathrm{F}}^2}{144 K^4 \|A\|_{\mathrm{op}}^2},
\frac{\alpha \|A\|_{\mathrm{F}}^2}{16\sqrt{2} K^2 \|A\|_{\mathrm{op}}^2}\right\}\right)$$
for every `α > 0`. -/
theorem semiInfinite_hansonWright {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA_ne : A ≠ 0) (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | α * A.hilbertSchmidtNorm ^ 2 <
        |‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P|} ≤
      2 * Real.exp (-min (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
        (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hunion : {ω | α * A.hilbertSchmidtNorm ^ 2 <
        |‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P|} ⊆
      {ω | α * A.hilbertSchmidtNorm ^ 2 <
        1 * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} ∪
      {ω | α * A.hilbertSchmidtNorm ^ 2 <
        (-1) * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, one_mul, neg_one_mul] at hω ⊢
    exact hω
  have h1 := chernoff_one_sided_quadForm A hA_ne hA hK hind hz (sgn := 1) (by norm_num) hα
  have h2 := chernoff_one_sided_quadForm A hA_ne hA hK hind hz (sgn := -1) (by norm_num) hα
  calc P.real {ω | α * A.hilbertSchmidtNorm ^ 2 <
          |‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P|}
      ≤ P.real ({ω | α * A.hilbertSchmidtNorm ^ 2 <
            1 * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} ∪
          {ω | α * A.hilbertSchmidtNorm ^ 2 <
            (-1) * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)}) :=
        measureReal_mono hunion
    _ ≤ P.real {ω | α * A.hilbertSchmidtNorm ^ 2 <
            1 * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} +
          P.real {ω | α * A.hilbertSchmidtNorm ^ 2 <
            (-1) * (‖semiInfiniteExt A z ω‖ ^ 2 - ∫ ω', ‖semiInfiniteExt A z ω'‖ ^ 2 ∂P)} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-min (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
          (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) := by
        linarith

/-- Specialization of `semiInfinite_hansonWright` when `E[z_t z_tᵀ] = σ_e² I_p`, replacing
`E ‖A(z)‖²` by `σ_e² ‖A‖_F²`. -/
theorem semiInfinite_hansonWright_of_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA_ne : A ≠ 0) (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} {σ_e K : ℝ} (hK : 0 < K)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P)
    (hz : ∀ t q, HasSubgaussianMGF (z t q) ⟨K ^ 2, sq_nonneg K⟩ P)
    (hvar : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P = σ_e ^ 2)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | α * A.hilbertSchmidtNorm ^ 2 <
        |‖semiInfiniteExt A z ω‖ ^ 2 - σ_e ^ 2 * A.hilbertSchmidtNorm ^ 2|} ≤
      2 * Real.exp (-min (α ^ 2 * A.hilbertSchmidtNorm ^ 2 / (144 * K ^ 4 * ‖A‖ ^ 2))
        (α * A.hilbertSchmidtNorm ^ 2 / (16 * √2 * K ^ 2 * ‖A‖ ^ 2))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hind_t := iIndepFun_time_of_prod (fun t q ↦ (hz t q).aemeasurable) hind
  have hcov : ∀ t q₁ q₂, q₁ ≠ q₂ → ∫ ω, z t q₁ ω * z t q₂ ω ∂P = 0 := by
    intro t q₁ q₂ hq
    have hind_q : IndepFun (z t q₁) (z t q₂) P :=
      hind.indepFun (show (t, q₁) ≠ (t, q₂) by simp [Prod.ext_iff, hq])
    rw [hind_q.integral_fun_mul_eq_mul_integral (hz t q₁).aestronglyMeasurable
      (hz t q₂).aestronglyMeasurable, (hz t q₁).integral_eq_zero, zero_mul]
  rw [← integral_sq_norm_semiInfiniteExt_of_cov A hA (fun t q ↦ (hz t q).memLp 2) hind_t
    (fun t q ↦ (hz t q).integral_eq_zero) hvar hcov]
  exact semiInfinite_hansonWright A hA_ne hA hK hind hz hα

end SemiInfiniteTail

end Papers.arxiv_2404_01100
