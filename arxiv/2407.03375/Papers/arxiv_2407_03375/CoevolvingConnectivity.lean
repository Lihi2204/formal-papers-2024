module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Burger, N. Loy, A. Rossi, "Asymptotic
   and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn
   approach", arXiv:2407.03375 (v1), https://arxiv.org/abs/2407.03375. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Contractive.Ergodicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_03375.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Co-evolving Connectivity Dynamics and Wasserstein Ergodicity (Section 4.1)

Formalization of the continuous-time jump-process connectivity evolution
and **Theorem 4** of Section 4.1 of Burger, Loy, and Rossi, *"Asymptotic
and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn
approach"* (`arXiv:2407.03375v1`), including the repaired contraction hypothesis $\mathrm{Lip}(P)
< 1$ (`bisiLoy_connectivity_equilibrium`), a Case-1 counterexample showing necessity beyond
$\chi\,\mathrm{Lip}(P) < 1/2$ when $\chi < 1/2$ (`counterexample_theorem4_small_chi`), and a
non-vacuity witness (`witness_theorem4_contractiveKernel`), all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_03375

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Continuous-Time Jump-Process Semigroup (`eq:boltz.T`) -/

/-- Poisson jump-count weight $w_n(\chi, t) = e^{-\chi t} \frac{(\chi t)^n}{n!}$. -/
noncomputable def poissonWeight (χ t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-χ * t) * (χ * t) ^ n / (n.factorial : ℝ)

/-- Unfolding lemma for `poissonWeight`. -/
lemma poissonWeight_def (χ t : ℝ) (n : ℕ) :
    poissonWeight χ t n = Real.exp (-χ * t) * (χ * t) ^ n / (n.factorial : ℝ) := by
      rw [poissonWeight]

/-- Nonnegativity of `poissonWeight` whenever `0 ≤ χ * t`. -/
lemma poissonWeight_nonneg {χ t : ℝ} (h : 0 ≤ χ * t) (n : ℕ) : 0 ≤ poissonWeight χ t n := by
  rw [poissonWeight_def]; positivity

private lemma hasSum_pow_div_factorial_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

/-- The Poisson weights sum to `1` for every `χ, t : ℝ`. -/
theorem hasSum_poissonWeight (χ t : ℝ) : HasSum (poissonWeight χ t) 1 := by
  have hmul := (hasSum_pow_div_factorial_real (χ * t)).mul_left (Real.exp (-χ * t))
  have h1 : Real.exp (-χ * t) * Real.exp (χ * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  exact hmul.congr_fun fun n ↦ by rw [poissonWeight_def, mul_div_assoc]

/-- Derivative of `t ↦ poissonWeight χ t n` at `s`. -/
theorem hasDerivAt_poissonWeight (χ s : ℝ) (n : ℕ) :
    HasDerivAt (fun t ↦ poissonWeight χ t n)
      (χ * (if n = 0 then 0 else poissonWeight χ s (n - 1)) - χ * poissonWeight χ s n) s := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-χ * t)) (-χ * Real.exp (-χ * s)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -χ * t) (-χ) s := by
      simpa using (hasDerivAt_id s).const_mul (-χ)
    simpa [mul_comm] using hlin.exp
  cases n with
  | zero =>
    have hfun : (fun t ↦ poissonWeight χ t 0) = fun t : ℝ ↦ Real.exp (-χ * t) := by
      ext t; simp [poissonWeight_def]
    rw [hfun]; simpa [poissonWeight_def] using hexp
  | succ k =>
    have hlin : HasDerivAt (fun t : ℝ ↦ χ * t) χ s := by simpa using (hasDerivAt_id s).const_mul χ
    have hpow : HasDerivAt (fun t : ℝ ↦ (χ * t) ^ (k + 1)) (((k : ℝ) + 1) * (χ * s) ^ k * χ) s := by
      convert (hasDerivAt_pow (k + 1) (χ * s)).comp s hlin using 1
      · rfl
      · simp
    refine ((hexp.mul hpow).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      poissonWeight_def]
    rw [hfac]; field_simp [hfac_ne, hk1_ne]; ring

/-- Continuous-time Poisson jump semigroup associated with transition kernel `κ` and rate `χ`. -/
noncomputable def connectivitySemigroup (κ : Kernel ℝ ℝ) (χ : ℝ) (μ₀ : Measure ℝ)
    (t : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (poissonWeight χ t n) • ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀)

/-- Unfolding lemma for `connectivitySemigroup`. -/
lemma connectivitySemigroup_def (κ : Kernel ℝ ℝ) (χ : ℝ) (μ₀ : Measure ℝ) (t : ℝ) :
    connectivitySemigroup κ χ μ₀ t = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (poissonWeight χ t n) • ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) := by
  rw [connectivitySemigroup]

/-- When `κ` is Markov, `μ₀` is a probability measure, and `0 ≤ χ * t`, the semigroup state
`connectivitySemigroup κ χ μ₀ t` is a probability measure. -/
theorem isProbabilityMeasure_connectivitySemigroup (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (χ : ℝ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {t : ℝ} (h : 0 ≤ χ * t) :
    IsProbabilityMeasure (connectivitySemigroup κ χ μ₀ t) where
  measure_univ := by
    rw [connectivitySemigroup_def, Measure.sum_apply _ MeasurableSet.univ]
    have hprob : ∀ n : ℕ, ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) univ = 1 := fun _ ↦ measure_univ
    simp only [smul_apply, smul_eq_mul, hprob, mul_one]
    have hsum := hasSum_poissonWeight χ t
    rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg h) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]

private lemma kernelPow_comp_connDomain_compl (κ : Kernel ℝ ℝ) (μ₀ : Measure ℝ)
    (hμ₀ : μ₀ connDomainᶜ = 0) (hκ : ∀ c, κ c connDomainᶜ = 0) (n : ℕ) :
    ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) connDomainᶜ = 0 := by
  cases n with
  | zero =>
    rw [pow_zero]; change (Kernel.id ∘ₘ μ₀) connDomainᶜ = 0; simpa [Measure.id_comp] using hμ₀
  | succ n =>
    rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc,
      Measure.bind_apply measurableSet_connDomain.compl κ.aemeasurable]
    simp [hκ]

/-- Support preservation on `connDomain`: if `μ₀` and `κ` are supported on `connDomain`, then so
is `connectivitySemigroup κ χ μ₀ t`. -/
theorem connectivitySemigroup_connDomain_compl (κ : Kernel ℝ ℝ) (χ : ℝ) (μ₀ : Measure ℝ)
    (t : ℝ) (hμ₀ : μ₀ connDomainᶜ = 0) (hκ : ∀ c, κ c connDomainᶜ = 0) :
    connectivitySemigroup κ χ μ₀ t connDomainᶜ = 0 := by
  rw [connectivitySemigroup_def, Measure.sum_apply _ measurableSet_connDomain.compl]
  simp [kernelPow_comp_connDomain_compl κ μ₀ hμ₀ hκ]

private lemma integral_connectivitySemigroup_eq (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {χ s : ℝ} (hs : 0 ≤ χ * s)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) :
    ∫ c, φ c ∂connectivitySemigroup κ χ μ₀ s =
      ∑' n : ℕ, poissonWeight χ s n * ∫ c, φ c ∂((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) := by
  obtain ⟨C, hC⟩ := hφb
  have hprob := isProbabilityMeasure_connectivitySemigroup κ χ μ₀ hs
  have hint : Integrable φ (connectivitySemigroup κ χ μ₀ s) :=
    Integrable.of_bound hφm.aestronglyMeasurable C
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  rw [connectivitySemigroup_def, integral_sum_measure hint]
  exact tsum_congr fun n ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (poissonWeight_nonneg hs n)]

private lemma integral_comp_connectivitySemigroup_eq (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {χ t : ℝ} (ht : 0 ≤ χ * t)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) :
    ∫ c, φ c ∂(κ ∘ₘ connectivitySemigroup κ χ μ₀ t) =
      ∑' n : ℕ, poissonWeight χ t n * ∫ c, φ c ∂((κ ^ (n + 1) : Kernel ℝ ℝ) ∘ₘ μ₀) := by
  obtain ⟨C, hC⟩ := hφb
  have hprob := isProbabilityMeasure_connectivitySemigroup κ χ μ₀ ht
  have hcomp_eq : κ ∘ₘ connectivitySemigroup κ χ μ₀ t =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (poissonWeight χ t n) • ((κ ^ (n + 1) : Kernel ℝ ℝ) ∘ₘ μ₀) := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, connectivitySemigroup_def, lintegral_sum_measure,
      Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by
      rw [lintegral_smul_measure, smul_apply, smul_eq_mul, add_comm, Kernel.pow_add, pow_one,
        ← Measure.comp_assoc, Measure.bind_apply hs κ.aemeasurable, smul_eq_mul]
  have hint : Integrable φ (κ ∘ₘ connectivitySemigroup κ χ μ₀ t) :=
    Integrable.of_bound hφm.aestronglyMeasurable C
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  rw [hcomp_eq] at hint ⊢; rw [integral_sum_measure hint]
  exact tsum_congr fun n ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (poissonWeight_nonneg ht n)]

/-- Weak Kolmogorov forward ODE for `connectivitySemigroup` (`eq:boltz.T`). -/
theorem connectivitySemigroup_hasDerivAt {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {χ t : ℝ} (hχ : 0 < χ) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) :
    HasDerivAt (fun s ↦ ∫ c, φ c ∂connectivitySemigroup κ χ μ₀ s)
      (χ * (∫ c, φ c ∂(κ ∘ₘ connectivitySemigroup κ χ μ₀ t) -
        ∫ c, φ c ∂connectivitySemigroup κ χ μ₀ t)) t := by
  obtain ⟨C, hC⟩ := hφb
  let a : ℕ → ℝ := fun n ↦ ∫ c, φ c ∂((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀)
  have ha : ∀ n, |a n| ≤ C := fun n ↦ (abs_integral_le_integral_abs).trans <| by
    have hint_abs : Integrable (fun x ↦ |φ x|) (((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀)) :=
      (Integrable.of_bound hφm.aestronglyMeasurable C
        (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).abs
    refine (integral_mono hint_abs (integrable_const C) hC).trans ?_; simp
  let U : Set ℝ := Ioo (t / 2) (t + 1)
  have htU : t ∈ U := ⟨by linarith, by linarith⟩
  let B : ℝ := χ * (t + 1)
  let u : ℕ → ℝ := fun n ↦
    χ * C * (if n = 0 then 0 else B ^ (n - 1) / ((n - 1).factorial : ℝ)) +
      χ * C * (B ^ n / (n.factorial : ℝ))
  have hu_sum : Summable u := by
    have hs0 := Real.summable_pow_div_factorial B
    have hs1 : Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else B ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]; simpa using hs0
    exact (hs1.mul_left (χ * C)).add (hs0.mul_left (χ * C))
  have hbound : ∀ n s, s ∈ U →
      ‖(χ * (if n = 0 then 0 else poissonWeight χ s (n - 1)) - χ * poissonWeight χ s n) * a n‖ ≤
        u n := fun n s hsU ↦ by
    have hχs0 : 0 ≤ χ * s := mul_nonneg hχ.le (by linarith [hsU.1])
    have hpw_le : ∀ m : ℕ, poissonWeight χ s m ≤ B ^ m / (m.factorial : ℝ) := fun m ↦ by
      rw [poissonWeight_def, mul_div_assoc]
      have hexp1 : Real.exp (-χ * s) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      calc _ ≤ 1 * ((χ * s) ^ m / (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp1 (by positivity)
        _ ≤ B ^ m / (m.factorial : ℝ) := by
            rw [one_mul]; exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hχs0 (mul_le_mul_of_nonneg_left hsU.2.le hχ.le) m) (by positivity)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |χ * (if n = 0 then 0 else poissonWeight χ s (n - 1)) - χ * poissonWeight χ s n| ≤
        χ * (if n = 0 then 0 else B ^ (n - 1) / ((n - 1).factorial : ℝ)) +
          χ * (B ^ n / (n.factorial : ℝ)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · cases n with
        | zero => simp
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [abs_of_nonneg (mul_nonneg hχ.le (poissonWeight_nonneg hχs0 k))]
          exact mul_le_mul_of_nonneg_left (hpw_le k) hχ.le
      · rw [abs_of_nonneg (mul_nonneg hχ.le (poissonWeight_nonneg hχs0 n))]
        exact mul_le_mul_of_nonneg_left (hpw_le n) hχ.le
    calc _ ≤ (χ * (if n = 0 then 0 else B ^ (n - 1) / ((n - 1).factorial : ℝ)) +
            χ * (B ^ n / (n.factorial : ℝ))) * C :=
          mul_le_mul h1 (ha n) (abs_nonneg _) (by positivity)
      _ = u n := by simp only [u]; ring
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo
    (convex_Ioo (t / 2) (t + 1)).isPreconnected
    (g := fun n s ↦ poissonWeight χ s n * a n)
    (g' := fun n s ↦ (χ * (if n = 0 then 0 else poissonWeight χ s (n - 1)) -
      χ * poissonWeight χ s n) * a n)
    (fun n s _ ↦ (hasDerivAt_poissonWeight χ s n).mul_const (a n)) hbound htU
    (by
      have hs : Summable (fun n ↦ |poissonWeight χ t n| * C) :=
        ((hasSum_poissonWeight χ t).summable.mul_right C).congr fun n ↦ by
          rw [abs_of_nonneg (poissonWeight_nonneg (mul_nonneg hχ.le ht.le) n)]
      exact Summable.of_norm_bounded hs fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (ha n) (abs_nonneg _))
    htU
  have hcongr : (fun s ↦ ∑' n : ℕ, poissonWeight χ s n * a n) =ᶠ[𝓝 t]
      fun s ↦ ∫ c, φ c ∂connectivitySemigroup κ χ μ₀ s := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htU) fun s hsU ↦ ?_
    exact (integral_connectivitySemigroup_eq κ μ₀ (mul_nonneg hχ.le (by linarith [hsU.1]))
      hφm ⟨C, hC⟩).symm
  refine (htsum_deriv.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  have hχt0 : 0 ≤ χ * t := mul_nonneg hχ.le ht.le
  have hs_cur : Summable (fun n ↦ poissonWeight χ t n * a n) :=
    Summable.of_norm_bounded ((hasSum_poissonWeight χ t).summable.mul_right C) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg hχt0 n)]
      exact mul_le_mul_of_nonneg_left (ha n) (poissonWeight_nonneg hχt0 n)
  have hs_shift : Summable (fun n ↦ poissonWeight χ t n * a (n + 1)) :=
    Summable.of_norm_bounded ((hasSum_poissonWeight χ t).summable.mul_right C) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg hχt0 n)]
      exact mul_le_mul_of_nonneg_left (ha (n + 1)) (poissonWeight_nonneg hχt0 n)
  have hs_if : Summable (fun n ↦ χ * (if n = 0 then 0 else poissonWeight χ t (n - 1)) * a n) := by
    rw [← summable_nat_add_iff 1]; simpa [mul_assoc] using hs_shift.mul_left χ
  have htsum_if : (∑' n : ℕ, χ * (if n = 0 then 0 else poissonWeight χ t (n - 1)) * a n) =
      χ * ∑' n : ℕ, poissonWeight χ t n * a (n + 1) := by
    rw [hs_if.tsum_eq_zero_add]; simp [mul_assoc, tsum_mul_left]
  rw [integral_comp_connectivitySemigroup_eq κ μ₀ hχt0 hφm ⟨C, hC⟩,
    integral_connectivitySemigroup_eq κ μ₀ hχt0 hφm ⟨C, hC⟩]
  have hfun : (fun n : ℕ ↦ (χ * (if n = 0 then 0 else poissonWeight χ t (n - 1)) -
      χ * poissonWeight χ t n) * a n) = fun n ↦
      χ * (if n = 0 then 0 else poissonWeight χ t (n - 1)) * a n -
        χ * poissonWeight χ t n * a n := by ext n; ring
  have htsum_cur : (∑' n : ℕ, χ * poissonWeight χ t n * a n) =
      χ * ∑' n : ℕ, poissonWeight χ t n * a n := by simpa [mul_assoc] using tsum_mul_left
  rw [hfun, hs_if.tsum_sub (by simpa [mul_assoc] using hs_cur.mul_left χ), htsum_if, htsum_cur,
    mul_sub]

/-! ### 2. Theorem 4 (Repaired Sharp Form: `bisiLoy_connectivity_equilibrium`) -/

private lemma measure_sum_smul_const {ι : Type*} (a : ι → ℝ≥0∞)
    (ha : ∑' i, a i = 1) (μ : Measure ℝ) : (Measure.sum fun i ↦ a i • μ) = μ := by
  ext s hs; rw [Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul, ENNReal.tsum_mul_right, ha, one_mul]

/-- Repaired **Theorem 4**: for a Wasserstein-$1$-contractive Markov kernel
`κ` (`L < 1`) supported on $\mathbb{R}_+$ with finite first moment anchor and any jump rate `χ > 0`,
there exists a unique invariant probability measure `μInf` (supported on $\mathbb{R}_+$ with
finite first moment), and the continuous-time jump semigroup converges exponentially in $W_1$ at
rate $\chi (1 - L)$ from every finite-first-moment initial probability measure. -/
theorem bisiLoy_connectivity_equilibrium (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (hκ_supp : ∀ c, κ c connDomainᶜ = 0) {L : ℝ≥0} (hL : L < 1)
    (hLip : ∀ c d : ℝ, TauCeti.wassersteinEDist 1 (κ c) (κ d) ≤ (L : ℝ≥0∞) * edist c d)
    (hκ₀ : ∃ c₀ : ℝ, TauCeti.HasFiniteMoment 1 (κ c₀)) {χ : ℝ} (hχ : 0 < χ) :
    (∃! μInf : ProbabilityMeasure ℝ, Kernel.Invariant κ (μInf : Measure ℝ)) ∧
      ∃ μInf : ProbabilityMeasure ℝ,
        Kernel.Invariant κ (μInf : Measure ℝ) ∧
        (∀ ρ : ProbabilityMeasure ℝ, Kernel.Invariant κ (ρ : Measure ℝ) → ρ = μInf) ∧
        (μInf : Measure ℝ) connDomainᶜ = 0 ∧
        TauCeti.HasFiniteMoment 1 (μInf : Measure ℝ) ∧
        (∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀], TauCeti.HasFiniteMoment 1 μ₀ →
          ∀ t : ℝ, 0 ≤ t →
            TauCeti.wassersteinEDist 1 (connectivitySemigroup κ χ μ₀ t) (μInf : Measure ℝ) ≤
              ENNReal.ofReal (Real.exp (-χ * (1 - (L : ℝ)) * t)) *
                TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ)) ∧
        (∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀], TauCeti.HasFiniteMoment 1 μ₀ →
          Tendsto (fun t : ℝ ↦
            TauCeti.wassersteinEDist 1 (connectivitySemigroup κ χ μ₀ t) (μInf : Measure ℝ))
            atTop (nhds 0)) := by
  have hfact : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine ⟨Kernel.exists_unique_invariant_probabilityMeasure κ ENNReal.one_ne_top hL hLip hκ₀, ?_⟩
  let wInf : TauCeti.WassersteinSpace 1 ℝ :=
    Kernel.stationaryMeasure κ ENNReal.one_ne_top hL hLip hκ₀
  let μInf : ProbabilityMeasure ℝ := (wInf : ProbabilityMeasure ℝ)
  have hinv : Kernel.Invariant κ (μInf : Measure ℝ) :=
    Kernel.stationaryMeasure_invariant κ ENNReal.one_ne_top hL hLip hκ₀
  have hsuppInf : (μInf : Measure ℝ) connDomainᶜ = 0 := by
    rw [← hinv.def,
      Measure.bind_apply measurableSet_connDomain.compl κ.aemeasurable]; simp [hκ_supp]
  have hbound : ∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀], TauCeti.HasFiniteMoment 1 μ₀ →
      ∀ t : ℝ, 0 ≤ t →
        TauCeti.wassersteinEDist 1 (connectivitySemigroup κ χ μ₀ t) (μInf : Measure ℝ) ≤
          ENNReal.ofReal (Real.exp (-χ * (1 - (L : ℝ)) * t)) *
            TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ) := by
    intro μ₀ _ hμ₀ t ht
    have hχt0 : 0 ≤ χ * t := mul_nonneg hχ.le ht
    have hsum_w := hasSum_poissonWeight χ t
    have hsum_enn : (∑' n : ℕ, ENNReal.ofReal (poissonWeight χ t n)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg hχt0) hsum_w.summable,
        hsum_w.tsum_eq, ENNReal.ofReal_one]
    have hmix_inf : (μInf : Measure ℝ) =
        Measure.sum fun n : ℕ ↦ ENNReal.ofReal (poissonWeight χ t n) • (μInf : Measure ℝ) :=
      (measure_sum_smul_const _ hsum_enn _).symm
    have hmix_le : TauCeti.wassersteinEDist 1 (connectivitySemigroup κ χ μ₀ t) (μInf : Measure ℝ) ≤
        ∑' n : ℕ, ENNReal.ofReal (poissonWeight χ t n) *
          TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) (μInf : Measure ℝ) := by
      conv_rhs => arg 1; ext n; rw [← ENNReal.rpow_one (TauCeti.wassersteinEDist 1 _ _)]
      conv_lhs => rw [connectivitySemigroup_def, hmix_inf,
        ← ENNReal.rpow_one (TauCeti.wassersteinEDist 1 _ _)]
      simpa using TauCeti.wassersteinEDist_sum_smul_rpow_le (p := 1) measurable_edist
        one_ne_zero ENNReal.one_ne_top (fun _ ↦ ENNReal.ofReal_ne_top)
        (fun n ↦ ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀)) (fun _ ↦ (μInf : Measure ℝ))
    have hμ₀' : TauCeti.HasFiniteMoment 1 (μ₀.toProbabilityMeasure : Measure ℝ) := by
      simpa using hμ₀
    let ν₀ : TauCeti.WassersteinSpace 1 ℝ :=
      TauCeti.WassersteinSpace.mk μ₀.toProbabilityMeasure hμ₀'
    have hν₀ : ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) = μ₀ := by
      dsimp [ν₀]; simp only [TauCeti.WassersteinSpace.coe_mk]; simp
    have hpow_le : ∀ n : ℕ,
        TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) (μInf : Measure ℝ) ≤
          (L : ℝ≥0∞) ^ n * TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ) := fun n ↦ by
      have herg := (Kernel.tendsto_kernelPow_comp_wassersteinSpace κ ENNReal.one_ne_top hL hLip hκ₀
        ν₀).1 n
      have hto : (((Kernel.stepOperator κ hLip hκ₀)^[n] ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) =
          ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) := by
        rw [Kernel.toMeasure_iterate_stepOperator κ hLip hκ₀ ν₀ n, hν₀]
      have he1 : edist ((Kernel.stepOperator κ hLip hκ₀)^[n] ν₀) wInf =
          TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel ℝ ℝ) ∘ₘ μ₀) (μInf : Measure ℝ) := by
        rw [TauCeti.WassersteinSpace.edist_def, hto]
      have he0 : edist ν₀ wInf = TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ) := by
        rw [TauCeti.WassersteinSpace.edist_def, hν₀]
      rw [← he1, ← he0, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow (NNReal.coe_nonneg L), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal herg
    have hsum_L : (∑' n : ℕ, ENNReal.ofReal (poissonWeight χ t n) * (L : ℝ≥0∞) ^ n) =
        ENNReal.ofReal (Real.exp (-χ * (1 - (L : ℝ)) * t)) := by
      have hmulL : HasSum (fun n : ℕ ↦ poissonWeight χ t n * (L : ℝ) ^ n)
          (Real.exp (-χ * t) * Real.exp (χ * t * (L : ℝ))) := by
        refine ((hasSum_pow_div_factorial_real (χ * t * (L : ℝ))).mul_left
          (Real.exp (-χ * t))).congr_fun fun n ↦ ?_
        simp only [poissonWeight_def, mul_pow]; ring
      have hnnL : ∀ n : ℕ, 0 ≤ poissonWeight χ t n * (L : ℝ) ^ n := fun n ↦
        mul_nonneg (poissonWeight_nonneg hχt0 n) (pow_nonneg (NNReal.coe_nonneg L) n)
      have hcongr : (fun n : ℕ ↦ ENNReal.ofReal (poissonWeight χ t n) * (L : ℝ≥0∞) ^ n) =
          fun n ↦ ENNReal.ofReal (poissonWeight χ t n * (L : ℝ) ^ n) := by
        ext n; rw [ENNReal.ofReal_mul (poissonWeight_nonneg hχt0 n),
          ENNReal.ofReal_pow (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal]
      rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg hnnL hmulL.summable, hmulL.tsum_eq,
        ← Real.exp_add]
      congr 2; ring
    refine hmix_le.trans ?_
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (poissonWeight χ t n) *
            ((L : ℝ≥0∞) ^ n * TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ)) :=
          tsum_le_tsum fun n ↦ mul_le_mul_right (hpow_le n) _
      _ = (∑' n : ℕ, ENNReal.ofReal (poissonWeight χ t n) * (L : ℝ≥0∞) ^ n) *
            TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ) := by
          simp only [← mul_assoc, ENNReal.tsum_mul_right]
      _ = _ := by rw [hsum_L]
  refine ⟨μInf, hinv, fun ρ hρ ↦ ?_, hsuppInf, wInf.hasFiniteMoment, hbound, fun μ₀ _ hμ₀ ↦ ?_⟩
  · exact ProbabilityMeasure.toMeasure_injective
      (Kernel.stationaryMeasure_unique κ ENNReal.one_ne_top hL hLip hκ₀ (ρ : Measure ℝ) hρ)
  · have hW_fin : TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ) ≠ ∞ := by
      have hμ₀' : TauCeti.HasFiniteMoment 1 (μ₀.toProbabilityMeasure : Measure ℝ) := by
        simpa using hμ₀
      let ν₀ : TauCeti.WassersteinSpace 1 ℝ :=
        TauCeti.WassersteinSpace.mk μ₀.toProbabilityMeasure hμ₀'
      have hν₀ : ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) = μ₀ := by
        dsimp [ν₀]; simp only [TauCeti.WassersteinSpace.coe_mk]; simp
      have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν₀ wInf
      rw [hν₀] at hne; simpa [μInf] using hne
    have hrate : 0 < χ * (1 - (L : ℝ)) := mul_pos hχ (sub_pos.mpr hL)
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-χ * (1 - (L : ℝ)) * t)) atTop (nhds 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(χ * (1 - (L : ℝ))) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id
      simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hlin
    have h_enn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-χ * (1 - (L : ℝ)) * t)) *
        TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-χ * (1 - (L : ℝ)) * t)))
          atTop (nhds 0) := by simpa using ENNReal.tendsto_ofReal hexp_lim
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hW_fin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_enn
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbound μ₀ hμ₀ t ht

/-- Corollary under the paper's sufficient condition when `1 / 2 ≤ χ`: then `χ * L < 1 / 2`
implies `L < 1`, so `bisiLoy_connectivity_equilibrium` applies directly. -/
theorem bisiLoy_connectivity_equilibrium_of_chi_ge_half (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (hκ_supp : ∀ c, κ c connDomainᶜ = 0) {L : ℝ≥0} {χ : ℝ} (hχ_half : 1 / 2 ≤ χ)
    (hχL : χ * (L : ℝ) < 1 / 2)
    (hLip : ∀ c d : ℝ, TauCeti.wassersteinEDist 1 (κ c) (κ d) ≤ (L : ℝ≥0∞) * edist c d)
    (hκ₀ : ∃ c₀ : ℝ, TauCeti.HasFiniteMoment 1 (κ c₀)) :
    (∃! μInf : ProbabilityMeasure ℝ, Kernel.Invariant κ (μInf : Measure ℝ)) ∧
      ∃ μInf : ProbabilityMeasure ℝ,
        Kernel.Invariant κ (μInf : Measure ℝ) ∧
        (∀ ρ : ProbabilityMeasure ℝ, Kernel.Invariant κ (ρ : Measure ℝ) → ρ = μInf) ∧
        (μInf : Measure ℝ) connDomainᶜ = 0 ∧
        TauCeti.HasFiniteMoment 1 (μInf : Measure ℝ) ∧
        (∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀], TauCeti.HasFiniteMoment 1 μ₀ →
          ∀ t : ℝ, 0 ≤ t →
            TauCeti.wassersteinEDist 1 (connectivitySemigroup κ χ μ₀ t) (μInf : Measure ℝ) ≤
              ENNReal.ofReal (Real.exp (-χ * (1 - (L : ℝ)) * t)) *
                TauCeti.wassersteinEDist 1 μ₀ (μInf : Measure ℝ)) ∧
        (∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀], TauCeti.HasFiniteMoment 1 μ₀ →
          Tendsto (fun t : ℝ ↦
            TauCeti.wassersteinEDist 1 (connectivitySemigroup κ χ μ₀ t) (μInf : Measure ℝ))
            atTop (nhds 0)) := by
  have hχ : 0 < χ := lt_of_lt_of_le (by norm_num) hχ_half
  have hL : L < 1 := by change (L : ℝ) < 1; nlinarith
  exact bisiLoy_connectivity_equilibrium κ hκ_supp hL hLip hκ₀ hχ

/-! ### 3. Case-1 Counterexample (`counterexample_theorem4_small_chi`) -/

/-- Standard exponential connectivity density $g(c) = e^{-c}$ on $\mathbb{R}_+ = (0, \infty)$. -/
theorem isConnectivityDensity_exp : IsConnectivityDensity (fun c : ℝ ↦ Real.exp (-c)) where
  nonneg _ _ := (Real.exp_pos _).le
  integrable := integrableOn_exp_neg_Ioi 0
  integral_eq_one := integral_exp_neg_Ioi_zero

/-- Exponential connectivity probability measure $\mathrm{d}\nu(c) = e^{-c}\,\mathbf{1}_{c > 0}\,
\mathrm{d}c$. -/
noncomputable def expConnMeasure : Measure ℝ := connMeasure (fun c ↦ Real.exp (-c))

/-- Unfolding lemma for `expConnMeasure`. -/
lemma expConnMeasure_def : expConnMeasure = connMeasure (fun c ↦ Real.exp (-c)) := by
  rw [expConnMeasure]

instance isProbabilityMeasure_expConnMeasure : IsProbabilityMeasure expConnMeasure :=
  isProbabilityMeasure_connMeasure isConnectivityDensity_exp

/-- `expConnMeasure` is supported on `connDomain = (0, ∞)`. -/
theorem expConnMeasure_connDomain_compl : expConnMeasure connDomainᶜ = 0 := by
  rw [expConnMeasure_def, connMeasure_def, withDensity_apply _ measurableSet_connDomain.compl,
    connLebMeasure_def, Measure.restrict_restrict measurableSet_connDomain.compl]; simp

/-- Additive exponential translation kernel `c ↦ δ_c * expConnMeasure` (`c ↦ c + Z`). -/
noncomputable def shiftedExpKernel : Kernel ℝ ℝ :=
  Kernel.additiveNoiseKernel id measurable_id expConnMeasure

/-- Unfolding lemma for `shiftedExpKernel`. -/
lemma shiftedExpKernel_def :
    shiftedExpKernel = Kernel.additiveNoiseKernel id measurable_id expConnMeasure := by
  rw [shiftedExpKernel]

instance isMarkovKernel_shiftedExpKernel : IsMarkovKernel shiftedExpKernel := by
  rw [shiftedExpKernel_def]; infer_instance

private lemma additiveNoise_connDomain_compl {Δ : ℝ → ℝ} (hΔ : Measurable Δ) {c : ℝ}
    (hΔ_nn : 0 ≤ Δ c) : Kernel.additiveNoiseKernel Δ hΔ expConnMeasure c connDomainᶜ = 0 := by
  rw [Kernel.additiveNoiseKernel_apply,
    Measure.map_apply (by fun_prop) measurableSet_connDomain.compl]
  have hsub : (fun z : ℝ ↦ Δ c + z) ⁻¹' connDomainᶜ ⊆ connDomainᶜ := fun z hz ↦ by
    simp only [mem_preimage, mem_compl_iff, connDomain_def, mem_Ioi, not_lt] at hz ⊢; linarith
  exact measure_mono_null hsub expConnMeasure_connDomain_compl

private lemma expConnMeasure_Ioc (M : ℝ) (hM : 0 ≤ M) :
    expConnMeasure (Ioc 0 M) = ENNReal.ofReal (1 - Real.exp (-M)) := by
  rw [expConnMeasure_def, connMeasure_def, withDensity_apply _ measurableSet_Ioc,
    connLebMeasure_def, Measure.restrict_restrict measurableSet_Ioc, connDomain_def,
    Ioc_inter_Ioi, max_eq_right (le_refl 0)]
  have hint : IntegrableOn (fun c : ℝ ↦ Real.exp (-c)) (Ioc 0 M) volume :=
    (integrableOn_exp_neg_Ioi 0).mono_set Ioc_subset_Ioi_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hsum : (∫ c in Ioc 0 M, Real.exp (-c)) + ∫ c in Ioi M, Real.exp (-c) =
      ∫ c in Ioi 0, Real.exp (-c) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint
      (integrableOn_exp_neg_Ioi M), Ioc_union_Ioi_eq_Ioi hM]
  rw [eq_sub_of_add_eq hsum, integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi M]

/-- **Case-1 counterexample to Theorem 4**: `shiftedExpKernel` is a Markov
kernel mapping $\mathbb{R}_+$ into $\mathbb{R}_+$ with $W_1$-Lipschitz constant `1` and satisfies
$\chi\,\mathrm{Lip}(P) = \frac{1}{4} < \frac{1}{2}$ for $\chi = \frac{1}{4} > 0$, yet admits **no**
invariant probability measure supported on $\mathbb{R}_+$. -/
theorem counterexample_theorem4_small_chi :
    IsMarkovKernel shiftedExpKernel ∧
      (∀ c ≥ 0, shiftedExpKernel c connDomainᶜ = 0) ∧
      (∀ c ∈ connDomain, shiftedExpKernel c connDomainᶜ = 0) ∧
      (∀ c d : ℝ, TauCeti.wassersteinEDist 1 (shiftedExpKernel c) (shiftedExpKernel d) ≤
        (1 : ℝ≥0) * edist c d) ∧
      (1 / 4 : ℝ) * (1 : ℝ) < 1 / 2 ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ connDomainᶜ = 0 ∧
        Kernel.Invariant shiftedExpKernel μ := by
  refine ⟨inferInstance, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c d ↦ ?_, by norm_num, ?_⟩
  · rw [shiftedExpKernel_def]; exact additiveNoise_connDomain_compl measurable_id hc
  · rw [shiftedExpKernel_def]; exact additiveNoise_connDomain_compl measurable_id hc.le
  · rw [shiftedExpKernel_def]
    simpa using Kernel.wassersteinEDist_additiveNoiseKernel_le (p := 1) measurable_id
      LipschitzWith.id expConnMeasure c d
  · rintro ⟨μ, hprob, hsupp, hinv⟩
    have hzero_Ioc : ∀ M : ℝ, 0 < M → μ (Ioc 0 M) = 0 := fun M hM ↦ by
      have hfix : μ (Ioc 0 M) = ∫⁻ c, shiftedExpKernel c (Ioc 0 M) ∂μ := by
        conv_lhs =>
          rw [← hinv.def, Measure.bind_apply measurableSet_Ioc shiftedExpKernel.aemeasurable]
      have hle_ae : ∀ᵐ c ∂μ, shiftedExpKernel c (Ioc 0 M) ≤
          (Ioc 0 M).indicator (fun _ ↦ ENNReal.ofReal (1 - Real.exp (-M))) c := by
        filter_upwards [ae_iff.mpr hsupp] with c hc
        by_cases hcM : c ≤ M
        · have hc0 : 0 < c := hc
          have hsub : (fun z : ℝ ↦ c + z) ⁻¹' Ioc 0 M ∩ connDomain ⊆ Ioc 0 M := fun z hz ↦ by
            simp only [mem_inter_iff, mem_preimage, mem_Ioc, connDomain_def, mem_Ioi] at hz ⊢
            exact ⟨hz.2, by linarith [hz.1.2]⟩
          rw [indicator_of_mem (⟨hc0, hcM⟩ : c ∈ Ioc 0 M), shiftedExpKernel_def,
            Kernel.additiveNoiseKernel_apply, Measure.map_apply (by fun_prop) measurableSet_Ioc]
          simp only [id_eq]
          have hI : expConnMeasure ((fun z : ℝ ↦ c + z) ⁻¹' Ioc 0 M) =
              expConnMeasure ((fun z : ℝ ↦ c + z) ⁻¹' Ioc 0 M ∩ connDomain) := by
            have hcompl :
                expConnMeasure (((fun z : ℝ ↦ c + z) ⁻¹' Ioc 0 M) ∩ connDomainᶜ) = 0 :=
              measure_mono_null inter_subset_right expConnMeasure_connDomain_compl
            rw [← measure_inter_add_sdiff ((fun z : ℝ ↦ c + z) ⁻¹' Ioc 0 M)
              measurableSet_connDomain]
            simp only [sdiff_eq_compl_inter, inter_comm connDomainᶜ, hcompl, add_zero]
          rw [hI, ← expConnMeasure_Ioc M hM.le]; exact measure_mono hsub
        · rw [indicator_of_notMem (fun (h : c ∈ Ioc 0 M) ↦ hcM h.2), shiftedExpKernel_def,
            Kernel.additiveNoiseKernel_apply, Measure.map_apply (by fun_prop) measurableSet_Ioc]
          have hsub : (fun z : ℝ ↦ id c + z) ⁻¹' Ioc 0 M ⊆ connDomainᶜ := fun z hz ↦ by
            simp only [id_eq, mem_preimage, mem_Ioc, mem_compl_iff, connDomain_def, mem_Ioi,
              not_lt] at hz ⊢; linarith
          exact le_of_eq (measure_mono_null hsub expConnMeasure_connDomain_compl)
      have hle : μ (Ioc 0 M) ≤ ENNReal.ofReal (1 - Real.exp (-M)) * μ (Ioc 0 M) := by
        calc _ = ∫⁻ c, shiftedExpKernel c (Ioc 0 M) ∂μ := hfix
          _ ≤ ∫⁻ c, (Ioc 0 M).indicator (fun _ ↦ ENNReal.ofReal (1 - Real.exp (-M))) c ∂μ :=
              lintegral_mono_ae hle_ae
          _ = ENNReal.ofReal (1 - Real.exp (-M)) * μ (Ioc 0 M) := by
              rw [lintegral_indicator measurableSet_Ioc, lintegral_const,
                Measure.restrict_apply MeasurableSet.univ, univ_inter]
      by_contra hne
      have hlt1 : ENNReal.ofReal (1 - Real.exp (-M)) < 1 := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        linarith [Real.exp_pos (-M)]
      have hstrict := ENNReal.mul_lt_mul_right hne (measure_ne_top μ _) hlt1
      rw [mul_one] at hstrict; rw [mul_comm] at hle; exact (hle.trans_lt hstrict).false
    have hconn_zero : μ connDomain = 0 := by
      have hunion : connDomain = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
        ext x; simp only [connDomain_def, mem_Ioi, mem_iUnion, mem_Ioc]
        exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, by linarith⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
      rw [hunion]; exact measure_iUnion_null fun n ↦ hzero_Ioc ((n : ℝ) + 1) (by positivity)
    have huniv0 : μ univ = 0 := by
      rw [← union_compl_self connDomain,
        measure_union disjoint_compl_right measurableSet_connDomain.compl, hconn_zero, hsupp,
        zero_add]
    exact one_ne_zero (measure_univ (μ := μ) ▸ huniv0)

/-! ### 4. Non-Vacuity Witness (`witness_theorem4_contractiveKernel`) -/

/-- `1 / 4`-contractive additive exponential kernel `c ↦ max c 0 / 4 + Z`. -/
noncomputable def quarterExpKernel : Kernel ℝ ℝ :=
  Kernel.additiveNoiseKernel (fun c : ℝ ↦ max c 0 / 4)
    ((measurable_id.max measurable_const).div_const 4) expConnMeasure

/-- Unfolding lemma for `quarterExpKernel`. -/
lemma quarterExpKernel_def : quarterExpKernel = Kernel.additiveNoiseKernel
    (fun c : ℝ ↦ max c 0 / 4) ((measurable_id.max measurable_const).div_const 4)
    expConnMeasure := by rw [quarterExpKernel]

instance isMarkovKernel_quarterExpKernel : IsMarkovKernel quarterExpKernel := by
  rw [quarterExpKernel_def]; infer_instance

/-- `expConnMeasure` has finite first moment. -/
theorem hasFiniteMoment_expConnMeasure : TauCeti.HasFiniteMoment 1 expConnMeasure := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  rw [expConnMeasure_def, connMeasure_def, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) (by fun_prop), connLebMeasure_def]
  have hle : ∫⁻ c in connDomain, ENNReal.ofReal (Real.exp (-c)) * edist (0 : ℝ) c ≤
      ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(1 / 2 : ℝ) * c)) := by
    rw [connDomain_def]; refine setLIntegral_mono' measurableSet_Ioi fun c hc ↦ ?_
    have hed : edist (0 : ℝ) c = ENNReal.ofReal c := by
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hc.le]
    have hbound : Real.exp (-c) * c ≤ 2 * Real.exp (-(1 / 2 : ℝ) * c) := by
      have h2 : c ≤ 2 * Real.exp (c / 2) := by linarith [Real.add_one_le_exp (c / 2)]
      calc _ ≤ Real.exp (-c) * (2 * Real.exp (c / 2)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-c)).le
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hed, ← ENNReal.ofReal_mul (Real.exp_pos (-c)).le]; exact ENNReal.ofReal_le_ofReal hbound
  have hdom : IntegrableOn (fun c : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * c)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul 2
  have hfin : ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(1 / 2 : ℝ) * c)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin hle

/-- Unconditional non-vacuity witness for `bisiLoy_connectivity_equilibrium`: `quarterExpKernel`
satisfies all hypotheses with `L = 1 / 4 < 1`, `χ = 1 > 0` (also `χ * L < 1 / 2`), and support on
`connDomain`. -/
theorem witness_theorem4_contractiveKernel :
    IsMarkovKernel quarterExpKernel ∧ (∀ c : ℝ, quarterExpKernel c connDomainᶜ = 0) ∧
      (1 / 4 : ℝ≥0) < 1 ∧ (∀ c d : ℝ, TauCeti.wassersteinEDist 1
        (quarterExpKernel c) (quarterExpKernel d) ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * edist c d) ∧
      (∃ c₀ : ℝ, TauCeti.HasFiniteMoment 1 (quarterExpKernel c₀)) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) * ((1 / 4 : ℝ≥0) : ℝ) < 1 / 2 ∧
      TauCeti.HasFiniteMoment 1 expConnMeasure := by
  have hLip : LipschitzWith (1 / 4 : ℝ≥0) (fun c : ℝ ↦ max c 0 / 4) :=
    LipschitzWith.of_dist_le_mul fun c d ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hmax : |max c 0 - max d 0| ≤ |c - d| := by
        rw [abs_sub_le_iff]
        have h1 : max c 0 ≤ max d 0 + |c - d| := max_le
          (by linarith [le_max_left d 0, le_abs_self (c - d)])
          (le_add_of_le_of_nonneg (le_max_right d 0) (abs_nonneg _))
        have h2 : max d 0 ≤ max c 0 + |c - d| := max_le
          (by linarith [le_max_left c 0, neg_le_abs (c - d)])
          (le_add_of_le_of_nonneg (le_max_right c 0) (abs_nonneg _))
        exact ⟨by linarith, by linarith⟩
      calc _ ≤ |c - d| / 4 := div_le_div_of_nonneg_right hmax (by norm_num)
        _ = ↑(1 / 4 : ℝ≥0) * |c - d| := by norm_num; ring
  refine ⟨inferInstance, fun c ↦ ?_, by norm_num, fun c d ↦ ?_, ⟨0, ?_⟩, zero_lt_one, by norm_num,
    hasFiniteMoment_expConnMeasure⟩
  · rw [quarterExpKernel_def]; exact additiveNoise_connDomain_compl
      ((measurable_id.max measurable_const).div_const 4)
        (div_nonneg (le_max_right c 0) (by norm_num))
  · rw [quarterExpKernel_def]; exact Kernel.wassersteinEDist_additiveNoiseKernel_le (p := 1)
      ((measurable_id.max measurable_const).div_const 4) hLip expConnMeasure c d
  · rw [quarterExpKernel_def]; exact Kernel.hasFiniteMoment_additiveNoiseKernel (p := 1)
      ((measurable_id.max measurable_const).div_const 4) hasFiniteMoment_expConnMeasure 0

end Papers.arxiv_2407_03375
