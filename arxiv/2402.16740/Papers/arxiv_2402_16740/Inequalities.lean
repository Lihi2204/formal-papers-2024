module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Lane P. Hughston,
   "Decoherence Implies Information Gain", arXiv:2402.16740 (v1),
   https://arxiv.org/abs/2402.16740v1, DOI: https://doi.org/10.1103/PhysRevResearch.7.L012040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Linear Independence, L2 Cauchy-Schwarz, Complex Jensen, and Entropy Jensen

Probabilistic and analytic inequalities supporting the decoherence and information-gain
results for `arXiv:2402.16740v1`.

## Main declarations

* `AeLinIndep`: almost-sure linear independence of a finite family of real random variables,
  with equivalence to linear independence in `Lp ℝ 2 P`, a characterization for two random
  probabilities summing to `1`, non-constancy, and positivity of expectations.
* `l2Norm_sqrt`, `abs_integral_mul_le_integral_abs_mul`, `abs_integral_mul_eq_l2Norm_mul_iff`,
  `integral_abs_mul_eq_l2Norm_mul_iff`, `integral_sqrt_mul_lt_sqrt_integral_mul`, and
  `exists_counterexample_cauchySchwarz_abs_eq`: sharp Cauchy-Schwarz equality characterizations
  with respect to `ProbabilityTheory.l2Norm`, strict inequality for square roots of linearly
  independent nonnegative random variables, and an explicit counterexample to the unqualified
  equality remark in the paper.
* `norm_integral_le_integral_norm_complex`, `norm_integral_eq_integral_norm_iff`, and
  `exists_counterexample_complex_jensen_eq_nonconst`: the complex expectation triangle
  inequality, its sharp ray equality characterization, and an explicit nonconstant
  counterexample to the paper's remark that equality forces constancy.
* `sq_integral_lt_integral_sq`, `integral_mul_log_gt_of_not_ae_const`, and
  `integral_negMulLog_lt_of_not_ae_const`: strict Jensen inequalities for variance and
  Shannon entropy (`x ↦ x * log x` and `Real.negMulLog`).

## Source correspondence

Formalizes the analytic preliminaries in `main.tex`
(`arXiv:2402.16740v1`):
* `\label{condition}` (lines 228-235): `AeLinIndep` and `aeLinIndep_fin_two_iff_not_ae_const`.
* `\label{Schwarz inequality}` and `\label{inequalities}` (lines 242-252, 267-273):
  `ProbabilityTheory.l2Norm`, `abs_integral_mul_le_integral_abs_mul`,
  `ProbabilityTheory.integral_abs_mul_le_l2Norm_mul`, `abs_integral_mul_eq_l2Norm_mul_iff`,
  `integral_abs_mul_eq_l2Norm_mul_iff`, and `integral_sqrt_mul_lt_sqrt_integral_mul`.
* `\label{complex inequality}` (lines 277-281): `norm_integral_le_integral_norm_complex` and
  `norm_integral_eq_integral_norm_iff`.
* `\label{uncertainty reduction}` and Shannon entropy Jensen (lines 344-359, 384-398):
  `sq_integral_lt_integral_sq`, `integral_mul_log_gt_of_not_ae_const`, and
  `integral_negMulLog_lt_of_not_ae_const`.

## Formalization Notes

* Line 252 states that equality on the right of `\label{Schwarz inequality}`
  (`E[|XY|] = ‖X‖_2 ‖Y‖_2`) holds if and only if `X` and `Y` are linearly dependent.
  In fact, equality holds if and only if `|X|` and `|Y|` are linearly dependent a.e.
  (`integral_abs_mul_eq_l2Norm_mul_iff`); `exists_counterexample_cauchySchwarz_abs_eq`
  exhibits linearly independent `X, Y : Bool → ℝ` achieving equality on a fair coin space.
* Line 281 states that equality in `\label{complex inequality}` (`E[|Z|] = |E[Z]|`) holds
  only if `Z` is constant. In fact, equality holds if and only if `Z` vanishes a.e. or lies
  a.e. on a single complex ray `ℝ≥0 * u` (`norm_integral_eq_integral_norm_iff`);
  `exists_counterexample_complex_jensen_eq_nonconst` exhibits a nonconstant `Z : Bool → ℂ`
  achieving equality.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Papers.arxiv_2402_16740

section AeLinIndep

variable {ι Ω : Type*}

/-- Almost-sure linear independence of a finite family of real-valued random variables with
respect to a measure `P`. -/
def AeLinIndep [Fintype ι] [MeasurableSpace Ω] (π : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ c : ι → ℝ, (∀ᵐ ω ∂P, ∑ k : ι, c k * π k ω = 0) → c = 0

/-- Unfolded characterization of `AeLinIndep`. -/
theorem aeLinIndep_iff [Fintype ι] [MeasurableSpace Ω] (π : ι → Ω → ℝ) (P : Measure Ω) :
    AeLinIndep π P ↔ ∀ c : ι → ℝ, (∀ᵐ ω ∂P, ∑ k : ι, c k * π k ω = 0) → c = 0 :=
  Iff.rfl

/-- Definitional equality for `AeLinIndep`. -/
theorem aeLinIndep_def [Fintype ι] [MeasurableSpace Ω] :
    (AeLinIndep (ι := ι) (Ω := Ω)) =
      fun π P ↦ ∀ c : ι → ℝ, (∀ᵐ ω ∂P, ∑ k : ι, c k * π k ω = 0) → c = 0 := by
  funext π P
  exact propext (aeLinIndep_iff π P)

/-- Two distinct members of an almost-surely linearly independent family are linearly
independent as a pair. -/
theorem AeLinIndep.pair [Fintype ι] [MeasurableSpace Ω] {π : ι → Ω → ℝ} {P : Measure Ω}
    (h_indep : AeLinIndep π P) {i j : ι} (hij : i ≠ j) (a b : ℝ)
    (hab : ∀ᵐ ω ∂P, a * π i ω + b * π j ω = 0) : a = 0 ∧ b = 0 := by
  classical
  let c : ι → ℝ := fun k ↦ if k = i then a else if k = j then b else 0
  have hc_ae : ∀ᵐ ω ∂P, ∑ k : ι, c k * π k ω = 0 := by
    filter_upwards [hab] with ω hω
    have hsum : ∑ k : ι, c k * π k ω = c i * π i ω + c j * π j ω := by
      refine Fintype.sum_eq_add i j hij (fun k hk ↦ ?_)
      simp [c, hk.1, hk.2]
    rw [hsum]
    simpa [c, hij, hij.symm] using hω
  have hc0 : c = 0 := (aeLinIndep_iff π P).mp h_indep c hc_ae
  refine ⟨?_, ?_⟩
  · simpa [c] using congrFun hc0 i
  · simpa [c, hij.symm] using congrFun hc0 j

/-- For square-integrable random variables, almost-sure linear independence is equivalent to
linear independence of their images in `Lp ℝ 2 P`. -/
theorem aeLinIndep_iff_linearIndependent_toLp [Fintype ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {P : Measure Ω} (hπ : ∀ k : ι, MemLp (π k) 2 P) :
    AeLinIndep π P ↔ LinearIndependent ℝ (fun k : ι ↦ (hπ k).toLp (π k)) := by
  rw [aeLinIndep_iff, Fintype.linearIndependent_iff]
  have hsum_ae (g : ι → ℝ) :
      ⇑(∑ k : ι, g k • (hπ k).toLp (π k)) =ᵐ[P] fun ω ↦ ∑ k : ι, g k * π k ω := by
    have hcomp : ∀ᵐ ω ∂P, ∀ k : ι, (g k • (hπ k).toLp (π k)) ω = g k * π k ω := by
      rw [ae_all_iff]
      intro k
      filter_upwards [Lp.coeFn_smul (g k) ((hπ k).toLp (π k)), (hπ k).coeFn_toLp] with ω h1 h2
      simp only [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ g k • (hπ k).toLp (π k)),
      hcomp] with ω hsum hω
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ hω k
  constructor
  · intro h g hg
    have h_ae : ∀ᵐ ω ∂P, ∑ k : ι, g k * π k ω = 0 := by
      have hg_ae : ⇑(∑ k : ι, g k • (hπ k).toLp (π k)) =ᵐ[P] 0 :=
        (Lp.eq_zero_iff_ae_eq_zero).mp hg
      filter_upwards [hsum_ae g, hg_ae] with ω h1 h2
      exact h1.symm.trans h2
    exact fun k ↦ congrFun (h g h_ae) k
  · intro h c hc
    have h_lp : ∑ k : ι, c k • (hπ k).toLp (π k) = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hsum_ae c, hc] with ω h1 h2
      exact h1.trans h2
    exact funext (h c h_lp)

/-- For two random variables summing to `1` almost surely on a probability space, almost-sure
linear independence is equivalent to neither being almost surely constant. -/
theorem aeLinIndep_fin_two_iff_not_ae_const [MeasurableSpace Ω] {π : Fin 2 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h_sum : ∀ᵐ ω ∂P, π 0 ω + π 1 ω = 1) :
    AeLinIndep π P ↔
      (¬ ∃ c : ℝ, π 0 =ᵐ[P] fun _ ↦ c) ∧ (¬ ∃ c : ℝ, π 1 =ᵐ[P] fun _ ↦ c) := by
  rw [aeLinIndep_iff]
  constructor
  · intro h_indep
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      let d : Fin 2 → ℝ := ![1 - c, -c]
      have hd_ae : ∀ᵐ ω ∂P, ∑ k : Fin 2, d k * π k ω = 0 := by
        filter_upwards [hc, h_sum] with ω hω hsum
        have h1 : π 1 ω = 1 - c := by linarith
        simp only [Fin.sum_univ_two, d, Matrix.cons_val_zero, Matrix.cons_val_one, hω, h1]
        ring
      have hd0 : d = 0 := h_indep d hd_ae
      have h0 : 1 - c = 0 := congrFun hd0 0
      have h1 : -c = 0 := congrFun hd0 1
      linarith
    · rintro ⟨c, hc⟩
      let d : Fin 2 → ℝ := ![-c, 1 - c]
      have hd_ae : ∀ᵐ ω ∂P, ∑ k : Fin 2, d k * π k ω = 0 := by
        filter_upwards [hc, h_sum] with ω hω hsum
        have h0 : π 0 ω = 1 - c := by linarith
        simp only [Fin.sum_univ_two, d, Matrix.cons_val_zero, Matrix.cons_val_one, hω, h0]
        ring
      have hd0 : d = 0 := h_indep d hd_ae
      have h0 : -c = 0 := congrFun hd0 0
      have h1 : 1 - c = 0 := congrFun hd0 1
      linarith
  · rintro ⟨h0_nc, h1_nc⟩ c hc
    by_cases h_eq : c 0 = c 1
    · have hc_zero_ae : ∀ᵐ ω ∂P, c 0 = 0 := by
        filter_upwards [hc, h_sum] with ω hω hsum
        simp only [Fin.sum_univ_two] at hω
        calc
          c 0 = c 0 * (π 0 ω + π 1 ω) := by rw [hsum, mul_one]
          _ = c 0 * π 0 ω + c 1 * π 1 ω := by rw [h_eq]; ring
          _ = 0 := hω
      obtain ⟨_, hω⟩ := hc_zero_ae.exists
      ext k
      fin_cases k
      · exact hω
      · exact h_eq.symm.trans hω
    · exfalso
      apply h0_nc
      refine ⟨c 1 / (c 1 - c 0), ?_⟩
      have hdiff : c 1 - c 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h_eq)
      filter_upwards [hc, h_sum] with ω hω hsum
      simp only [Fin.sum_univ_two] at hω
      have hmul : (c 1 - c 0) * π 0 ω = c 1 := by
        calc
          (c 1 - c 0) * π 0 ω = c 1 * (π 0 ω + π 1 ω) - (c 0 * π 0 ω + c 1 * π 1 ω) := by ring
          _ = c 1 * 1 - 0 := by rw [hsum, hω]
          _ = c 1 := by ring
      exact eq_div_of_mul_eq hdiff (by linarith)

/-- In a nontrivial family of random variables summing to `1` almost surely, almost-sure
linear independence implies that none of the components is almost surely constant. -/
theorem AeLinIndep.not_ae_eq_const [Fintype ι] [Nontrivial ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {P : Measure Ω}
    (h_indep : AeLinIndep π P) (h_sum : ∀ᵐ ω ∂P, ∑ k : ι, π k ω = 1) :
    ∀ k : ι, ∀ c : ℝ, ¬ (π k =ᵐ[P] fun _ ↦ c) := by
  classical
  intro k c hc
  let d : ι → ℝ := fun j ↦ (if j = k then 1 else 0) - c
  have hd_ae : ∀ᵐ ω ∂P, ∑ j : ι, d j * π j ω = 0 := by
    filter_upwards [hc, h_sum] with ω hω hsum
    have hsplit : ∑ j : ι, d j * π j ω =
        (∑ j : ι, (if j = k then 1 else 0) * π j ω) - c * ∑ j : ι, π j ω := by
      simp only [d, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit]
    have hsingle : ∑ j : ι, (if j = k then (1 : ℝ) else 0) * π j ω = π k ω := by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [hsingle, hsum, hω]
    ring
  have hd0 : d = 0 := (aeLinIndep_iff π P).mp h_indep d hd_ae
  obtain ⟨j, hjk⟩ := exists_ne k
  have hj0 : -c = 0 := by simpa [d, hjk] using congrFun hd0 j
  have hk0 : 1 - c = 0 := by simpa [d] using congrFun hd0 k
  linarith

/-- Nonnegative integrable random variables that are almost-surely linearly independent have
strictly positive expectations. -/
theorem AeLinIndep.integral_pos_of_nonneg [Fintype ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {P : Measure Ω}
    (h_indep : AeLinIndep π P) (h_nonneg : ∀ k : ι, ∀ᵐ ω ∂P, 0 ≤ π k ω)
    (h_int : ∀ k : ι, Integrable (π k) P) :
    ∀ k : ι, 0 < ∫ ω, π k ω ∂P := by
  classical
  intro k
  have hle : 0 ≤ ∫ ω, π k ω ∂P := integral_nonneg_of_ae (h_nonneg k)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hk_zero : π k =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (h_nonneg k) (h_int k)).mp heq.symm
  let c : ι → ℝ := fun j ↦ if j = k then 1 else 0
  have hc_ae : ∀ᵐ ω ∂P, ∑ j : ι, c j * π j ω = 0 := by
    filter_upwards [hk_zero] with ω hω
    have hsingle : ∑ j : ι, c j * π j ω = π k ω := by
      simp [c, ite_mul, Finset.sum_ite_eq']
    rw [hsingle]
    exact hω
  have hc0 : c = 0 := (aeLinIndep_iff π P).mp h_indep c hc_ae
  have hk1 : (1 : ℝ) = 0 := by simpa [c] using congrFun hc0 k
  exact one_ne_zero hk1

end AeLinIndep

section L2CauchySchwarz

variable {Ω : Type*}

/-- For an almost-surely nonnegative integrable random variable `X`, the `L^2` norm of
`ω ↦ Real.sqrt (X ω)` equals `Real.sqrt (∫ ω, X ω ∂P)`. -/
theorem l2Norm_sqrt [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    ProbabilityTheory.l2Norm P (fun ω ↦ Real.sqrt (X ω)) = Real.sqrt (∫ ω, X ω ∂P) := by
  rw [ProbabilityTheory.l2Norm_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hX_nonneg] with ω hω
  exact Real.sq_sqrt hω

private theorem l2Norm_eq_norm_toLp [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : MemLp X 2 P) : ProbabilityTheory.l2Norm P X = ‖hX.toLp X‖ := by
  have hsq : ProbabilityTheory.l2Norm P X ^ 2 = ‖hX.toLp X‖ ^ 2 := by
    rw [ProbabilityTheory.l2Norm_sq, norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def,
      RCLike.re_to_real]
    refine integral_congr_ae ?_
    filter_upwards [hX.coeFn_toLp] with ω hω
    simp [hω, sq]
  exact (sq_eq_sq₀ (ProbabilityTheory.l2Norm_nonneg P X) (norm_nonneg _)).mp hsq

private theorem integral_mul_eq_inner_toLp [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, X ω * Y ω ∂P = ⟪hX.toLp X, hY.toLp Y⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hXω hYω
  simp [hXω, hYω, mul_comm]

/-- The absolute value of the expectation of `X * Y` is at most the expectation of `|X * Y|`. -/
theorem abs_integral_mul_le_integral_abs_mul [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    |∫ ω, X ω * Y ω ∂P| ≤ ∫ ω, |X ω * Y ω| ∂P := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ X ω * Y ω)

/-- Sharp equality characterization in the `L^2` Cauchy-Schwarz inequality for `|E[X * Y]|`:
equality holds if and only if `X` and `Y` are linearly dependent almost surely. -/
theorem abs_integral_mul_eq_l2Norm_mul_iff [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| = ProbabilityTheory.l2Norm P X * ProbabilityTheory.l2Norm P Y ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ᵐ ω ∂P, a * X ω + b * Y ω = 0 := by
  let f := hX.toLp X
  let g := hY.toLp Y
  have h_lhs : |∫ ω, X ω * Y ω ∂P| = ‖⟪f, g⟫_ℝ‖ := by
    rw [integral_mul_eq_inner_toLp hX hY, Real.norm_eq_abs]
  have h_rhs : ProbabilityTheory.l2Norm P X * ProbabilityTheory.l2Norm P Y = ‖f‖ * ‖g‖ := by
    rw [l2Norm_eq_norm_toLp hX, l2Norm_eq_norm_toLp hY]
  have h_tfae : ‖⟪f, g⟫_ℝ‖ = ‖f‖ * ‖g‖ ↔ f = 0 ∨ ∃ r : ℝ, g = r • f :=
    (norm_inner_eq_norm_tfae ℝ f g).out 1 3
  rw [h_lhs, h_rhs, h_tfae]
  constructor
  · rintro (hf0 | ⟨r, hr⟩)
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      have hf_ae : (f : Ω → ℝ) =ᵐ[P] 0 := Lp.eq_zero_iff_ae_eq_zero.mp hf0
      filter_upwards [hX.coeFn_toLp, hf_ae] with ω hXω h0
      have : X ω = 0 := hXω.symm.trans h0
      simp [this]
    · refine ⟨r, -1, Or.inr (neg_ne_zero.mpr one_ne_zero), ?_⟩
      have hrf_ae : ⇑g =ᵐ[P] r • ⇑f := (Lp.ext_iff.mp hr).trans (Lp.coeFn_smul r f)
      filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp, hrf_ae] with ω hXω hYω hgr
      have hY_eq : Y ω = r * X ω := by
        calc
          Y ω = g ω := hYω.symm
          _ = (r • ⇑f) ω := hgr
          _ = r * f ω := by simp [Pi.smul_apply, smul_eq_mul]
          _ = r * X ω := by rw [hXω]
      linarith
  · rintro ⟨a, b, hab, h_ae⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      left
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hX.coeFn_toLp, h_ae] with ω hXω hω
      have : a * X ω = 0 := by simpa [hb] using hω
      have hX0 : X ω = 0 := (mul_eq_zero.mp this).resolve_left ha
      exact hXω.trans hX0
    · right
      refine ⟨-a / b, ?_⟩
      ext1
      filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp, Lp.coeFn_smul (-a / b) f, h_ae] with ω
        hXω hYω hsmul hω
      have hY_eq : Y ω = (-a / b) * X ω := by
        rw [div_mul_eq_mul_div, eq_div_iff hb]
        linarith
      have hsmul' : ((-a / b) • f) ω = (-a / b) * f ω := by
        simpa [Pi.smul_apply, smul_eq_mul] using hsmul
      rw [hYω, hY_eq, hsmul', hXω]

/-- Sharp equality characterization in the `L^2` Cauchy-Schwarz inequality for `E[|X * Y|]`:
equality holds if and only if `|X|` and `|Y|` are linearly dependent almost surely. -/
theorem integral_abs_mul_eq_l2Norm_mul_iff [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, |X ω * Y ω| ∂P = ProbabilityTheory.l2Norm P X * ProbabilityTheory.l2Norm P Y ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ᵐ ω ∂P, a * |X ω| + b * |Y ω| = 0 := by
  have hXa : MemLp (fun ω ↦ |X ω|) 2 P := by simpa only [Real.norm_eq_abs] using hX.norm
  have hYa : MemLp (fun ω ↦ |Y ω|) 2 P := by simpa only [Real.norm_eq_abs] using hY.norm
  have hnormX : ProbabilityTheory.l2Norm P (fun ω ↦ |X ω|) = ProbabilityTheory.l2Norm P X :=
    ProbabilityTheory.l2Norm_abs P X
  have hnormY : ProbabilityTheory.l2Norm P (fun ω ↦ |Y ω|) = ProbabilityTheory.l2Norm P Y :=
    ProbabilityTheory.l2Norm_abs P Y
  have hint_eq : ∫ ω, |X ω * Y ω| ∂P = |∫ ω, |X ω| * |Y ω| ∂P| := by
    have hnonneg : 0 ≤ ∫ ω, |X ω| * |Y ω| ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg hnonneg]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ abs_mul (X ω) (Y ω))
  rw [hint_eq, ← hnormX, ← hnormY]
  exact abs_integral_mul_eq_l2Norm_mul_iff hXa hYa

/-- Strict Cauchy-Schwarz inequality for square roots of two distinct components of an
almost-surely linearly independent family of nonnegative integrable random variables. -/
theorem integral_sqrt_mul_lt_sqrt_integral_mul {ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {P : Measure Ω} {i j : ι} (hij : i ≠ j)
    (hi_nonneg : ∀ᵐ ω ∂P, 0 ≤ π i ω) (hj_nonneg : ∀ᵐ ω ∂P, 0 ≤ π j ω)
    (hi_int : Integrable (π i) P) (hj_int : Integrable (π j) P)
    (h_indep : AeLinIndep π P) :
    ∫ ω, Real.sqrt (π i ω * π j ω) ∂P < Real.sqrt ((∫ ω, π i ω ∂P) * (∫ ω, π j ω ∂P)) := by
  let f : Ω → ℝ := fun ω ↦ Real.sqrt (π i ω)
  let g : Ω → ℝ := fun ω ↦ Real.sqrt (π j ω)
  have hf_mem : MemLp f 2 P := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi_int.aestronglyMeasurable)).mpr ?_
    refine hi_int.congr ?_
    filter_upwards [hi_nonneg] with ω hω
    exact (Real.sq_sqrt hω).symm
  have hg_mem : MemLp g 2 P := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hj_int.aestronglyMeasurable)).mpr ?_
    refine hj_int.congr ?_
    filter_upwards [hj_nonneg] with ω hω
    exact (Real.sq_sqrt hω).symm
  have hprod_ae : (fun ω ↦ Real.sqrt (π i ω * π j ω)) =ᵐ[P] fun ω ↦ f ω * g ω := by
    filter_upwards [hi_nonneg] with ω hω
    exact Real.sqrt_mul hω (π j ω)
  have h_lhs_eq : ∫ ω, Real.sqrt (π i ω * π j ω) ∂P = ∫ ω, f ω * g ω ∂P :=
    integral_congr_ae hprod_ae
  have h_rhs_eq :
      Real.sqrt ((∫ ω, π i ω ∂P) * (∫ ω, π j ω ∂P)) =
        ProbabilityTheory.l2Norm P f * ProbabilityTheory.l2Norm P g := by
    rw [l2Norm_sqrt hi_nonneg, l2Norm_sqrt hj_nonneg]
    exact Real.sqrt_mul (integral_nonneg_of_ae hi_nonneg) _
  have h_nonneg_int : 0 ≤ ∫ ω, f ω * g ω ∂P := by
    rw [← h_lhs_eq]
    exact integral_nonneg fun ω ↦ Real.sqrt_nonneg _
  have h_le : ∫ ω, f ω * g ω ∂P ≤
      ProbabilityTheory.l2Norm P f * ProbabilityTheory.l2Norm P g := by
    calc
      ∫ ω, f ω * g ω ∂P ≤ |∫ ω, f ω * g ω ∂P| := le_abs_self _
      _ ≤ ∫ ω, |f ω * g ω| ∂P := abs_integral_mul_le_integral_abs_mul f g P
      _ ≤ ProbabilityTheory.l2Norm P f * ProbabilityTheory.l2Norm P g :=
        ProbabilityTheory.integral_abs_mul_le_l2Norm_mul hf_mem hg_mem
  rw [h_lhs_eq, h_rhs_eq]
  refine lt_of_le_of_ne h_le ?_
  intro heq
  have habs_eq : |∫ ω, f ω * g ω ∂P| =
      ProbabilityTheory.l2Norm P f * ProbabilityTheory.l2Norm P g := by
    rwa [abs_of_nonneg h_nonneg_int]
  obtain ⟨a, b, hab, hlin⟩ := (abs_integral_mul_eq_l2Norm_mul_iff hf_mem hg_mem).mp habs_eq
  have hsq_ae : ∀ᵐ ω ∂P, a ^ 2 * π i ω + (-b ^ 2) * π j ω = 0 := by
    filter_upwards [hlin, hi_nonneg, hj_nonneg] with ω hω hiω hjω
    have hmul : a * f ω = -(b * g ω) := by linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hmul
    simp only [mul_pow, neg_sq] at hsq
    have hfi : f ω ^ 2 = π i ω := Real.sq_sqrt hiω
    have hgj : g ω ^ 2 = π j ω := Real.sq_sqrt hjω
    rw [hfi, hgj] at hsq
    linarith
  obtain ⟨ha2, hb2⟩ := h_indep.pair hij (a ^ 2) (-b ^ 2) hsq_ae
  have ha0 : a = 0 := sq_eq_zero_iff.mp ha2
  have hb0 : b = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hb2)
  exact hab.elim (fun h ↦ h ha0) (fun h ↦ h hb0)

/-- Counterexample showing that `E[|X * Y|] = ProbabilityTheory.l2Norm P X * l2Norm P Y` can
hold for almost-surely linearly independent random variables `X` and `Y`. -/
theorem exists_counterexample_cauchySchwarz_abs_eq :
    ∃ (P : Measure Bool), IsProbabilityMeasure P ∧ ∃ X Y : Bool → ℝ,
      MemLp X 2 P ∧ MemLp Y 2 P ∧
      ∫ ω, |X ω * Y ω| ∂P = ProbabilityTheory.l2Norm P X * ProbabilityTheory.l2Norm P Y ∧
      ∀ a b : ℝ, (∀ᵐ ω ∂P, a * X ω + b * Y ω = 0) → a = 0 ∧ b = 0 := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let X : Bool → ℝ := fun _ ↦ 1
  let Y : Bool → ℝ := fun b ↦ if b then 1 else -1
  refine ⟨P, inferInstance, X, Y, ?_, ?_, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq (Measurable.of_discrete).aestronglyMeasurable).mpr ?_
    exact ProbabilityTheory.integrable_bernoulliMeasure true false p _
  · refine (memLp_two_iff_integrable_sq (Measurable.of_discrete).aestronglyMeasurable).mpr ?_
    exact ProbabilityTheory.integrable_bernoulliMeasure true false p _
  · have h_abs : ∫ ω, |X ω * Y ω| ∂P = 1 := by
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp [p, X, Y]
    have h_l2X : ProbabilityTheory.l2Norm P X = 1 := by
      rw [ProbabilityTheory.l2Norm_def, ProbabilityTheory.integral_bernoulliMeasure]
      simp [p, X]
    have h_l2Y : ProbabilityTheory.l2Norm P Y = 1 := by
      rw [ProbabilityTheory.l2Norm_def, ProbabilityTheory.integral_bernoulliMeasure]
      simp [p, Y]
    rw [h_abs, h_l2X, h_l2Y, mul_one]
  · intro a b hab
    have h_zero : P {ω : Bool | a * X ω + b * Y ω ≠ 0} = 0 := ae_iff.mp hab
    have h_true_pos : P {true} ≠ 0 := by
      intro h0
      have hr := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
        (x := true) (y := false) p (measurableSet_singleton true) rfl (by simp)
      change P.real {true} = (p : ℝ) at hr
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr
      norm_num [p] at hr
    have h_false_pos : P {false} ≠ 0 := by
      intro h0
      have hr := ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
        (x := true) (y := false) p (measurableSet_singleton false) (by simp) rfl
      change P.real {false} = 1 - (p : ℝ) at hr
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr
      norm_num [p] at hr
    have ht : a * X true + b * Y true = 0 := by
      by_contra hne
      have hle : P {true} ≤ P {ω : Bool | a * X ω + b * Y ω ≠ 0} :=
        measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [h_zero] at hle
      exact h_true_pos (le_antisymm hle bot_le)
    have hf : a * X false + b * Y false = 0 := by
      by_contra hne
      have hle : P {false} ≤ P {ω : Bool | a * X ω + b * Y ω ≠ 0} :=
        measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [h_zero] at hle
      exact h_false_pos (le_antisymm hle bot_le)
    simp only [X, Y, ite_true, ite_false, Bool.false_eq_true] at ht hf
    constructor <;> linarith

end L2CauchySchwarz

section ComplexJensen

variable {Ω : Type*}

/-- Triangle inequality for the expectation of a complex-valued random variable. -/
theorem norm_integral_le_integral_norm_complex [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    ‖∫ ω, Z ω ∂P‖ ≤ ∫ ω, ‖Z ω‖ ∂P :=
  MeasureTheory.norm_integral_le_integral_norm Z

/-- Sharp equality characterization for the complex expectation triangle inequality:
for an integrable `Z : Ω → ℂ`, `‖∫ ω, Z ω ∂P‖ = ∫ ω, ‖Z ω‖ ∂P` if and only if either
`Z = 0` almost surely or `Z` takes values almost surely along a fixed unit complex ray. -/
theorem norm_integral_eq_integral_norm_iff [MeasurableSpace Ω] {Z : Ω → ℂ} {P : Measure Ω}
    (hZ : Integrable Z P) :
    ‖∫ ω, Z ω ∂P‖ = ∫ ω, ‖Z ω‖ ∂P ↔
      (∫ ω, Z ω ∂P = 0 ∧ Z =ᵐ[P] 0) ∨
        ∃ u : ℂ, ‖u‖ = 1 ∧ Z =ᵐ[P] fun ω ↦ (‖Z ω‖ : ℂ) * u := by
  constructor
  · intro heq
    by_cases hI : ∫ ω, Z ω ∂P = 0
    · left
      refine ⟨hI, ?_⟩
      have hnorm0 : ∫ ω, ‖Z ω‖ ∂P = 0 := by rw [← heq, hI, norm_zero]
      have h_ae : (fun ω ↦ ‖Z ω‖) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ norm_nonneg (Z ω)) hZ.norm).mp hnorm0
      filter_upwards [h_ae] with ω hω
      exact norm_eq_zero.mp hω
    · right
      let I : ℂ := ∫ ω, Z ω ∂P
      have hI_norm_ne : ‖I‖ ≠ 0 := norm_ne_zero_iff.mpr hI
      let u : ℂ := I / (‖I‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg I)]
        exact div_self hI_norm_ne
      refine ⟨u, hu_norm, ?_⟩
      have hI_eq : I = (‖I‖ : ℂ) * u := by
        simp only [u]
        have hcast : (‖I‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_norm_ne
        field_simp [hcast]
      have hu_star : star u * u = 1 := by
        have hnsq : (Complex.normSq u : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hu_norm]
          norm_num
        rw [Complex.normSq_eq_conj_mul_self] at hnsq
        simpa [RCLike.star_def] using hnsq
      have hre_int : ∫ ω, (Z ω * star u).re ∂P = ∫ ω, ‖Z ω‖ ∂P := by
        have h_comm : (∫ ω, Z ω * star u ∂P).re = ∫ ω, (Z ω * star u).re ∂P :=
          (Complex.reCLM.integral_comp_comm (hZ.mul_const (star u))).symm
        rw [← h_comm, MeasureTheory.integral_mul_const, show ∫ ω, Z ω ∂P = I from rfl, hI_eq]
        have hmul : (‖I‖ : ℂ) * u * star u = (‖I‖ : ℂ) := by
          calc
            (‖I‖ : ℂ) * u * star u = (‖I‖ : ℂ) * (star u * u) := by ring
            _ = (‖I‖ : ℂ) * 1 := by rw [hu_star]
            _ = (‖I‖ : ℂ) := mul_one _
        rw [hmul, Complex.ofReal_re]
        exact heq
      have hle_ae : (fun ω ↦ (Z ω * star u).re) ≤ᵐ[P] fun ω ↦ ‖Z ω‖ := by
        refine ae_of_all P fun ω ↦ ?_
        calc
          (Z ω * star u).re ≤ ‖Z ω * star u‖ := Complex.re_le_norm _
          _ = ‖Z ω‖ * ‖star u‖ := norm_mul _ _
          _ = ‖Z ω‖ := by simp [hu_norm]
      have hre_ae : (fun ω ↦ (Z ω * star u).re) =ᵐ[P] fun ω ↦ ‖Z ω‖ :=
        (integral_eq_iff_of_ae_le
          (Complex.reCLM.integrable_comp (hZ.mul_const (star u))) hZ.norm hle_ae).mp hre_int
      filter_upwards [hre_ae] with ω hω
      have hw_norm : ‖Z ω * star u‖ = ‖Z ω‖ := by
        rw [norm_mul, norm_star, hu_norm, mul_one]
      have him0 : (Z ω * star u).im = 0 := by
        have hsq : (Z ω * star u).re ^ 2 + (Z ω * star u).im ^ 2 = ‖Z ω * star u‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        rw [hw_norm, hω] at hsq
        have him_sq : (Z ω * star u).im ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp him_sq
      have hw_eq : Z ω * star u = (‖Z ω‖ : ℂ) := by
        apply Complex.ext
        · simpa [Complex.ofReal_re] using hω
        · simpa [Complex.ofReal_im] using him0
      calc
        Z ω = Z ω * (star u * u) := by rw [hu_star, mul_one]
        _ = (Z ω * star u) * u := by ring
        _ = (‖Z ω‖ : ℂ) * u := by rw [hw_eq]
  · rintro (⟨hI, hZ0⟩ | ⟨u, hu_norm, hZ_ray⟩)
    · have hnorm0 : ∫ ω, ‖Z ω‖ ∂P = 0 := by
        have h_ae : (fun ω ↦ ‖Z ω‖) =ᵐ[P] fun _ ↦ 0 := by
          filter_upwards [hZ0] with ω hω
          simp [hω]
        rw [integral_congr_ae h_ae, integral_zero]
      rw [hI, norm_zero, hnorm0]
    · have h_ofReal : ∫ ω, (‖Z ω‖ : ℂ) ∂P = ((∫ ω, ‖Z ω‖ ∂P : ℝ) : ℂ) := integral_ofReal
      have hint_ray : ∫ ω, Z ω ∂P = ((∫ ω, ‖Z ω‖ ∂P : ℝ) : ℂ) * u := by
        rw [integral_congr_ae hZ_ray, MeasureTheory.integral_mul_const, h_ofReal]
      rw [hint_ray, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (Z ω))]

/-- Counterexample showing that `‖∫ ω, Z ω ∂P‖ = ∫ ω, ‖Z ω‖ ∂P` can hold for a nonconstant
complex-valued random variable `Z`. -/
theorem exists_counterexample_complex_jensen_eq_nonconst :
    ∃ (P : Measure Bool), IsProbabilityMeasure P ∧ ∃ Z : Bool → ℂ,
      Integrable Z P ∧
      ‖∫ ω, Z ω ∂P‖ = ∫ ω, ‖Z ω‖ ∂P ∧
      ¬ ∃ c : ℂ, Z =ᵐ[P] fun _ ↦ c := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let Z : Bool → ℂ := fun b ↦ if b then (1 : ℂ) else 2
  refine ⟨P, inferInstance, Z, ?_, ?_, ?_⟩
  · exact ProbabilityTheory.integrable_bernoulliMeasure true false p Z
  · have h_lhs : ‖∫ ω, Z ω ∂P‖ = 3 / 2 := by
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp only [Z, ite_true, p, Complex.real_smul]
      norm_num
    have h_rhs : ∫ ω, ‖Z ω‖ ∂P = 3 / 2 := by
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp only [Z, ite_true, p, smul_eq_mul, norm_one]
      norm_num
    rw [h_lhs, h_rhs]
  · rintro ⟨c, hc⟩
    have h_zero : P {ω : Bool | Z ω ≠ c} = 0 := ae_iff.mp hc
    have h_true_pos : P {true} ≠ 0 := by
      intro h0
      have hr := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
        (x := true) (y := false) p (measurableSet_singleton true) rfl (by simp)
      change P.real {true} = (p : ℝ) at hr
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr
      norm_num [p] at hr
    have h_false_pos : P {false} ≠ 0 := by
      intro h0
      have hr := ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
        (x := true) (y := false) p (measurableSet_singleton false) (by simp) rfl
      change P.real {false} = 1 - (p : ℝ) at hr
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr
      norm_num [p] at hr
    have ht : Z true = c := by
      by_contra hne
      have hle : P {true} ≤ P {ω : Bool | Z ω ≠ c} :=
        measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [h_zero] at hle
      exact h_true_pos (le_antisymm hle bot_le)
    have hf : Z false = c := by
      by_contra hne
      have hle : P {false} ≤ P {ω : Bool | Z ω ≠ c} :=
        measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [h_zero] at hle
      exact h_false_pos (le_antisymm hle bot_le)
    have h12 : (1 : ℂ) = 2 := by simpa [Z] using ht.trans hf.symm
    norm_num at h12

end ComplexJensen

section StrictJensen

variable {Ω : Type*}

/-- Strict Jensen inequality for `x ↦ x ^ 2`: a square-integrable random variable that is not
almost surely constant satisfies `(∫ ω, W ω ∂P) ^ 2 < ∫ ω, W ω ^ 2 ∂P`. -/
theorem sq_integral_lt_integral_sq [MeasurableSpace Ω] {W : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : MemLp W 2 P) (h_not_const : ¬ ∃ c : ℝ, W =ᵐ[P] fun _ ↦ c) :
    (∫ ω, W ω ∂P) ^ 2 < ∫ ω, W ω ^ 2 ∂P := by
  have hsc : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
    even_two.strictConvexOn_pow two_ne_zero
  have h_ae_mem : ∀ᵐ ω ∂P, W ω ∈ (Set.univ : Set ℝ) := ae_of_all P fun _ ↦ Set.mem_univ _
  have hres := hsc.ae_eq_const_or_map_average_lt
    (continuous_pow 2).continuousOn isClosed_univ h_ae_mem
    (hW.integrable one_le_two) hW.integrable_sq
  rcases hres with hconst | hlt
  · exfalso
    exact h_not_const ⟨⨍ ω, W ω ∂P, hconst⟩
  · simpa only [average_eq_integral] using hlt

/-- Strict Jensen inequality for `x ↦ x * Real.log x`: a nonnegative integrable random
variable with integrable `ω ↦ W ω * Real.log (W ω)` that is not almost surely constant satisfies
`(∫ ω, W ω ∂P) * Real.log (∫ ω, W ω ∂P) < ∫ ω, W ω * Real.log (W ω) ∂P`. -/
theorem integral_mul_log_gt_of_not_ae_const [MeasurableSpace Ω] {W : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω) (hW_int : Integrable W P)
    (hW_log_int : Integrable (fun ω ↦ W ω * Real.log (W ω)) P)
    (h_not_const : ¬ ∃ c : ℝ, W =ᵐ[P] fun _ ↦ c) :
    (∫ ω, W ω ∂P) * Real.log (∫ ω, W ω ∂P) < ∫ ω, W ω * Real.log (W ω) ∂P := by
  have hres := Real.strictConvexOn_mul_log.ae_eq_const_or_map_average_lt
    Real.continuous_mul_log.continuousOn isClosed_Ici hW_nonneg hW_int hW_log_int
  rcases hres with hconst | hlt
  · exfalso
    exact h_not_const ⟨⨍ ω, W ω ∂P, hconst⟩
  · simpa only [average_eq_integral] using hlt

/-- Strict Jensen inequality for `Real.negMulLog`: a nonnegative integrable random variable with
integrable `ω ↦ Real.negMulLog (W ω)` that is not almost surely constant satisfies
`∫ ω, Real.negMulLog (W ω) ∂P < Real.negMulLog (∫ ω, W ω ∂P)`. -/
theorem integral_negMulLog_lt_of_not_ae_const [MeasurableSpace Ω] {W : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω) (hW_int : Integrable W P)
    (hW_log_int : Integrable (fun ω ↦ Real.negMulLog (W ω)) P)
    (h_not_const : ¬ ∃ c : ℝ, W =ᵐ[P] fun _ ↦ c) :
    ∫ ω, Real.negMulLog (W ω) ∂P < Real.negMulLog (∫ ω, W ω ∂P) := by
  have hres := Real.strictConcaveOn_negMulLog.ae_eq_const_or_lt_map_average
    Real.continuous_negMulLog.continuousOn isClosed_Ici hW_nonneg hW_int hW_log_int
  rcases hres with hconst | hlt
  · exfalso
    exact h_not_const ⟨⨍ ω, W ω ∂P, hconst⟩
  · simpa only [average_eq_integral] using hlt

end StrictJensen

end Papers.arxiv_2402_16740
