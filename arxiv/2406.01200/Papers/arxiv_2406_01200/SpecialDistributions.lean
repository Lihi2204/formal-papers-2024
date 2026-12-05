module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuankui Ma, Taekyun Kim, and Dae San Kim,
   "Probabilistic Lah numbers and Lah-Bell polynomials", arXiv:2406.01200 (v1),
   https://arxiv.org/abs/2406.01200v1. Copyright (c) 2024 Yuankui Ma, Taekyun Kim, and Dae San Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_01200/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LahBell
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2406_01200.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Special Distributions for Probabilistic Lah Numbers and Lah–Bell Polynomials

Explicit closed-form evaluations of rising-factorial moments, probabilistic Lah numbers
$L_Y(n, k)$, and probabilistic Lah–Bell polynomials $B_n^{(L, Y)}(x)$ when $Y$ follows a Poisson
distribution `Po(ℝ, α)` (for arbitrary nonnegative rate `α : ℝ≥0`) or a Bernoulli distribution
`Ber((1 : ℝ), 0, p)` (for success probability `p : unitInterval`), together with concrete
infinite-product non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2406_01200.mem_interior_integrableExpSet_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2406_01200.integral_ascPochhammer_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2406_01200.integral_ascPochhammer_partialSum_of_hasLaw_poissonMeasure`:
  exponential integrability and rising-factorial moment identities for Poisson random variables and
  their independent partial sums.
- `Papers.arxiv_2406_01200.probLahNumber_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2406_01200.probLahBellPoly_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_of_hasLaw_poissonMeasure`: Stirling–Lah and
  Touchard–Lah expansions of $L_Y(n, k)$ and $B_n^{(L, Y)}(x)$ under `HasLaw Y Po(ℝ, α) P`.
- `Papers.arxiv_2406_01200.mem_interior_integrableExpSet_of_hasLaw_bernoulliMeasure`,
  `Papers.arxiv_2406_01200.integral_ascPochhammer_of_hasLaw_bernoulliMeasure`,
  `Papers.arxiv_2406_01200.probLahNumber_of_hasLaw_bernoulliMeasure`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_of_hasLaw_bernoulliMeasure`,
  `Papers.arxiv_2406_01200.probLahBellPoly_of_hasLaw_bernoulliMeasure`: rising-factorial moments
  and rescaled Lah / Lah–Bell evaluations under `HasLaw Y Ber((1 : ℝ), 0, p) P`.
- `Papers.arxiv_2406_01200.exists_iid_poisson_probLah_witness`,
  `Papers.arxiv_2406_01200.exists_iid_bernoulli_probLah_witness`: concrete i.i.d. infinite-product
  probability space witnesses.

## Source correspondence

Source file: `main.tex` (`arXiv:2406.01200v1`, Section 2):
- `\label{36}`: `mem_interior_integrableExpSet_of_hasLaw_poissonMeasure`,
  `integral_ascPochhammer_of_hasLaw_poissonMeasure`,
  `integral_ascPochhammer_partialSum_of_hasLaw_poissonMeasure`,
  `exists_iid_poisson_probLah_witness`.
- `\label{38}`: `eval_probLahBellPoly_of_hasLaw_poissonMeasure`,
  `probLahBellPoly_of_hasLaw_poissonMeasure`,
  `probLahNumber_of_hasLaw_poissonMeasure`.
- `\label{39}`: `mem_interior_integrableExpSet_of_hasLaw_bernoulliMeasure`,
  `integral_ascPochhammer_of_hasLaw_bernoulliMeasure`.
- `\label{40}`, `\label{41}`: `probLahNumber_of_hasLaw_bernoulliMeasure`,
  `eval_probLahBellPoly_of_hasLaw_bernoulliMeasure`,
  `probLahBellPoly_of_hasLaw_bernoulliMeasure`,
  `exists_iid_bernoulli_probLah_witness`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01200

open Combinatorics Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped NNReal ProbabilityTheory PowerSeries Topology unitInterval

/-! ### Shared distribution and power-series helpers -/

private lemma identDistrib_id_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ : Measure ℝ} (hY : HasLaw Y μ P) : IdentDistrib Y id P μ :=
  ⟨hY.aemeasurable, aemeasurable_id, by rw [hY.map_eq, Measure.map_id]⟩

private lemma mem_interior_integrableExpSet_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {μ : Measure ℝ} (hY : HasLaw Y μ P)
    (hμ : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    0 ∈ interior (integrableExpSet Y P) := by
  have huniv : integrableExpSet Y P = Set.univ := by
    ext t
    simpa [integrableExpSet] using hY.integrable_fun_comp (hμ t)
  simp [huniv]

private lemma eq_of_eventually_hasSum_div_factorial {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun m : ℕ ↦ a m * t ^ m / (m.factorial : ℝ)) (f t))
    (hb : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun m : ℕ ↦ b m * t ^ m / (m.factorial : ℝ)) (f t))
    (n : ℕ) : a n = b n := by
  let pa := FormalMultilinearSeries.ofScalars ℝ fun m ↦ a m / (m.factorial : ℝ)
  let pb := FormalMultilinearSeries.ofScalars ℝ fun m ↦ b m / (m.factorial : ℝ)
  have hpa : HasFPowerSeriesAt f pa 0 := hasFPowerSeriesAt_iff.mpr <| by
    filter_upwards [ha] with t ht
    rw [zero_add]
    refine ht.congr_fun fun m ↦ ?_
    simp only [pa, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    ring
  have hpb : HasFPowerSeriesAt f pb 0 := hasFPowerSeriesAt_iff.mpr <| by
    filter_upwards [hb] with t ht
    rw [zero_add]
    refine ht.congr_fun fun m ↦ ?_
    simp only [pb, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    ring
  have hc : a n / (n.factorial : ℝ) = b n / (n.factorial : ℝ) := by
    simpa [pa, pb, FormalMultilinearSeries.coeff_ofScalars] using
      (hpa.coeff_taylorSeries n).symm.trans (hpb.coeff_taylorSeries n)
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hc

private lemma exists_iid_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∃ (P : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → ℝ) (Y_seq : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ HasLaw Y μ P ∧ iIndepFun Y_seq P ∧
        ∀ j, IdentDistrib (Y_seq j) Y P P := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Y_seq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hLaw : ∀ j, HasLaw (Y_seq j) μ P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  refine ⟨P, Y_seq 0, Y_seq, inferInstance, hLaw 0,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id),
    fun j ↦ ⟨(hLaw j).aemeasurable, (hLaw 0).aemeasurable,
      (hLaw j).map_eq.trans (hLaw 0).map_eq.symm⟩⟩

/-! ### Poisson distribution specializations -/

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {α : ℝ≥0}

/-- Any real-valued Poisson random variable with rate $\alpha \ge 0$ has $0$ in the interior of its
exponential-integrability domain `integrableExpSet Y P`. -/
theorem mem_interior_integrableExpSet_of_hasLaw_poissonMeasure (hY_law : HasLaw Y Po(ℝ, α) P) :
    0 ∈ interior (integrableExpSet Y P) :=
  mem_interior_integrableExpSet_of_hasLaw hY_law
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure α)

/-- For a real-valued Poisson random variable $Y$ with rate $\alpha \ge 0$ and any
$n \in \mathbb{N}$, the $n$-th rising-factorial moment satisfies
$\mathbb{E}[\langle Y \rangle_n] = B_n^L(\alpha)$. -/
theorem integral_ascPochhammer_of_hasLaw_poissonMeasure (hY_law : HasLaw Y Po(ℝ, α) P) (n : ℕ) :
    ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P = (Polynomial.lahBellPoly ℝ n).eval (α : ℝ) := by
  have hR : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  have hnhds : {t : ℝ | |t| < 1 - Real.exp (-1)} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hR])
  have hr : ∀ u : ℝ, |u| < 1 → Integrable (fun ω ↦ Real.exp (u * Y ω)) P := fun u _ ↦
    hY_law.integrable_fun_comp
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure α u)
  refine eq_of_eventually_hasSum_div_factorial
    (a := fun m ↦ ∫ ω, (ascPochhammer ℝ m).eval (Y ω) ∂P)
    (b := fun m ↦ (Polynomial.lahBellPoly ℝ m).eval (α : ℝ))
    (f := fun t ↦ Real.exp ((α : ℝ) * (1 / (1 - t) - 1))) ?_ ?_ n
  · filter_upwards [hnhds] with t ht
    have h1t : 0 < 1 - t := one_sub_pos_of_abs_lt_one_sub_exp_neg ht
    have hval : (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) =
        Real.exp ((α : ℝ) * (1 / (1 - t) - 1)) := by
      rw [integral_inv_one_sub_rpow_eq_mgf ht,
        congrFun (mgf_congr_identDistrib (identDistrib_id_of_hasLaw hY_law)) (-Real.log (1 - t)),
        show (id : ℝ → ℝ) = fun x : ℝ ↦ x from rfl,
        congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure α) (-Real.log (1 - t)),
        Real.exp_neg, Real.exp_log h1t, one_div]
    exact hval ▸ hasSum_integral_ascPochhammer_div_factorial zero_lt_one hr ht
  · filter_upwards [hnhds] with t ht
    exact Real.hasSum_lahBellPoly_div_factorial (α : ℝ)
      (ht.trans_le (by linarith [Real.exp_pos (-1)]))

private lemma hasLaw_partialSum_poissonMeasure (hY_law : HasLaw Y Po(ℝ, α) P)
    {Y_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun Y_seq P)
    (h_ident : ∀ j, IdentDistrib (Y_seq j) Y P P) (k : ℕ) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range k, Y_seq j ω) Po(ℝ, k • α) P := by
  have hP : IsProbabilityMeasure P := hY_law.isProbabilityMeasure
  have hmeas : ∀ j, AEMeasurable (Y_seq j) P := fun j ↦ (h_ident j).aemeasurable_fst
  have hseq_law : ∀ j, HasLaw (Y_seq j) Po(ℝ, α) P := fun j ↦
    ⟨hmeas j, (h_ident j).map_eq.trans hY_law.map_eq⟩
  induction k with
  | zero =>
    have h0 : Po(ℝ, (0 : ℕ) • α) = Measure.dirac (0 : ℝ) := by
      rw [zero_nsmul, TauCeti.Probability.poissonMeasure_zero,
        Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero]
    simpa [h0] using
      hasLaw_dirac_of_ae_eq (P := P) (X := fun _ : Ω ↦ (0 : ℝ)) (ae_of_all _ fun _ ↦ rfl)
  | succ k ih =>
    have hind : IndepFun (∑ j ∈ Finset.range k, Y_seq j) (Y_seq k) P :=
      h_indep.indepFun_sum_range_succ₀ hmeas k
    have ih' : HasLaw (∑ j ∈ Finset.range k, Y_seq j) Po(ℝ, k • α) P := by
      rwa [show (∑ j ∈ Finset.range k, Y_seq j) = fun ω ↦ ∑ j ∈ Finset.range k, Y_seq j ω from
        funext fun ω ↦ Finset.sum_apply ω _ _]
    have hadd := hind.hasLaw_add_map_cast_poissonMeasure ih' (hseq_law k)
    rwa [← succ_nsmul, show (∑ j ∈ Finset.range k, Y_seq j) + Y_seq k =
      fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y_seq j ω from
        funext fun ω ↦ by simp [Finset.sum_range_succ]] at hadd

/-- For independent copies $(Y_j)_{j \in \mathbb{N}}$ of a Poisson random variable $Y$ with rate
$\alpha \ge 0$ and partial sums $S_k = \sum_{j < k} Y_j$, the rising-factorial moment satisfies
$\mathbb{E}[\langle S_k \rangle_n] = B_n^L(\alpha k)$ for all $n, k \in \mathbb{N}$. -/
theorem integral_ascPochhammer_partialSum_of_hasLaw_poissonMeasure
    (hY_law : HasLaw Y Po(ℝ, α) P) {Y_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun Y_seq P)
    (h_ident : ∀ j, IdentDistrib (Y_seq j) Y P P) (n k : ℕ) :
    ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range k, Y_seq j ω) ∂P =
      (Polynomial.lahBellPoly ℝ n).eval ((α : ℝ) * (k : ℝ)) := by
  rw [integral_ascPochhammer_of_hasLaw_poissonMeasure
    (hasLaw_partialSum_poissonMeasure hY_law h_indep h_ident k) n]
  congr 1
  push_cast
  ring

/-- For a Poisson random variable $Y$ with rate $\alpha \ge 0$, the probabilistic Lah numbers expand
as $L_Y(n, k) = \sum_{m=k}^{n} \genfrac{\{}{\}}{0pt}{}{m}{k} \alpha^m L(n, m)$. -/
theorem probLahNumber_of_hasLaw_poissonMeasure (hY_law : HasLaw Y Po(ℝ, α) P) (n k : ℕ) :
    probLahNumber Y P n k =
      ∑ m ∈ Finset.Icc k n,
        (Nat.stirlingSecond m k : ℝ) * (α : ℝ) ^ m * (Nat.lahNumber n m : ℝ) := by
  have hP : IsProbabilityMeasure P := hY_law.isProbabilityMeasure
  have hY : 0 ∈ interior (integrableExpSet Y P) :=
    mem_interior_integrableExpSet_of_hasLaw_poissonMeasure hY_law
  let U : ℝ⟦X⟧ := (PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧) - 1
  let V : ℝ⟦X⟧ := PowerSeries.C (α : ℝ) * U
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [U, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have hV0 : PowerSeries.constantCoeff V = 0 := by simp [V, hU0]
  have hV_subst : PowerSeries.HasSubst V := PowerSeries.HasSubst.of_constantCoeff_zero' hV0
  have hts : TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0 =
      (PowerSeries.exp ℝ - 1).subst V := by
    rw [PowerSeries.subst_sub hV_subst, PowerSeries.subst_one,
      PowerSeries.subst_exp_C_mul_invOneSubPow_sub_one (α : ℝ),
      taylorSeries_integral_inv_one_sub_rpow_sub_one hY]
    ext m
    rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hm, integral_ascPochhammer_of_hasLaw_poissonMeasure hY_law m]
  have hpow : (((k.factorial : ℝ)⁻¹) •
      (TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0) ^ k) =
      (PowerSeries.stirlingSecondPow ℝ k).subst V := by
    have hq : ((k.factorial : ℝ)⁻¹) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
    rw [hts, hq, ← PowerSeries.subst_pow hV_subst, ← PowerSeries.subst_smul hV_subst,
      ← PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow]
  have hc := congrArg (PowerSeries.coeff n)
    ((probLahNumber_egf_eq_taylorSeries hY k).trans hpow)
  rw [PowerSeries.coeff_mk,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.stirlingSecondPow ℝ k) hV0 n] at hc
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hn0, Finset.sum_mul] at hc
  rw [hc]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (PowerSeries.coeff m (PowerSeries.stirlingSecondPow ℝ k) • PowerSeries.coeff n (V ^ m)) *
        (n.factorial : ℝ) =
      (Nat.stirlingSecond m k : ℝ) * (α : ℝ) ^ m * (Nat.lahNumber n m : ℝ) := fun m _ ↦ by
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]
    simp only [V, U, mul_pow, ← map_pow,
      PowerSeries.invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, PowerSeries.coeff_lahPow, smul_eq_mul,
      eq_ratCast]
    push_cast
    field_simp [hm0, hn0]
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_subset
    (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun m hm hmn ↦ ?_
  have hmk : m < k := by
    simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hm hmn
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hmk, Nat.cast_zero, zero_mul, zero_mul]

/-- Polynomial identity expressing `probLahBellPoly Y P n` for a Poisson random variable $Y$ with
rate $\alpha \ge 0$ in terms of Touchard polynomials `Polynomial.bellPoly ℝ k` and Lah numbers. -/
theorem probLahBellPoly_of_hasLaw_poissonMeasure (hY_law : HasLaw Y Po(ℝ, α) P) (n : ℕ) :
    probLahBellPoly Y P n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((α : ℝ) ^ k * (Nat.lahNumber n k : ℝ)) * Polynomial.bellPoly ℝ k := by
  ext j
  rw [coeff_probLahBellPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_bellPoly]
  split_ifs with hjn
  · rw [probLahNumber_of_hasLaw_poissonMeasure hY_law n j]
    refine (Finset.sum_subset
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
      fun m hm hmj ↦ ?_).trans (Finset.sum_congr rfl fun m _ ↦ by ring)
    have hlt : m < j := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hm hmj
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hlt : m < j := by
      simp only [Finset.mem_range] at hm
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Pointwise evaluation $B_n^{(L, Y)}(x) = \sum_{k=0}^n B_k(x) \alpha^k L(n, k)$ of the
probabilistic Lah–Bell polynomial for a Poisson random variable $Y$ with rate $\alpha \ge 0$. -/
theorem eval_probLahBellPoly_of_hasLaw_poissonMeasure (hY_law : HasLaw Y Po(ℝ, α) P)
    (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (Polynomial.bellPoly ℝ k).eval x * (α : ℝ) ^ k * (Nat.lahNumber n k : ℝ) := by
  rw [probLahBellPoly_of_hasLaw_poissonMeasure hY_law n, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring

end Poisson

/-! ### Bernoulli distribution specializations -/

section Bernoulli

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {p : unitInterval}

/-- Any real-valued Bernoulli random variable `Ber((1 : ℝ), 0, p)` has $0$ in the interior of its
exponential-integrability domain `integrableExpSet Y P`. -/
theorem mem_interior_integrableExpSet_of_hasLaw_bernoulliMeasure
    (hY_law : HasLaw Y Ber((1 : ℝ), 0, p) P) :
    0 ∈ interior (integrableExpSet Y P) :=
  mem_interior_integrableExpSet_of_hasLaw hY_law
    (fun t ↦ integrable_bernoulliMeasure (1 : ℝ) 0 p (fun x ↦ Real.exp (t * x)))

/-- For a Bernoulli random variable $Y$ with success probability $p \in [0, 1]$ and any $n \ge 1$,
the $n$-th rising-factorial moment satisfies $\mathbb{E}[\langle Y \rangle_n] = n!\, p$. -/
theorem integral_ascPochhammer_of_hasLaw_bernoulliMeasure
    (hY_law : HasLaw Y Ber((1 : ℝ), 0, p) P) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P = (n.factorial : ℝ) * (p : ℝ) := by
  rw [show (fun ω ↦ (ascPochhammer ℝ n).eval (Y ω)) =
      (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) ∘ Y from rfl,
    hY_law.integral_comp (by fun_prop), integral_bernoulliMeasure, ascPochhammer_eval_one,
    ascPochhammer_eval_zero, ite_eq_right (Nat.one_le_iff_ne_zero.mp hn)]
  simp [mul_comm]

/-- For a Bernoulli random variable $Y$ with success probability $p \in [0, 1]$ and all
$n, k \in \mathbb{N}$, the probabilistic Lah number satisfies $L_Y(n, k) = p^k L(n, k)$. -/
theorem probLahNumber_of_hasLaw_bernoulliMeasure
    (hY_law : HasLaw Y Ber((1 : ℝ), 0, p) P) (n k : ℕ) :
    probLahNumber Y P n k = (p : ℝ) ^ k * (Nat.lahNumber n k : ℝ) := by
  have hP : IsProbabilityMeasure P := hY_law.isProbabilityMeasure
  have hY : 0 ∈ interior (integrableExpSet Y P) :=
    mem_interior_integrableExpSet_of_hasLaw_bernoulliMeasure hY_law
  let G := TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [G, taylorSeries_integral_inv_one_sub_rpow_sub_one hY]
  have hcoeff := PowerSeries.coeff_pow_eq_expPartialBellPoly hG0 n k
  have hq : algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) • G ^ k =
      ((k.factorial : ℝ)⁻¹) • G ^ k := by simp
  rw [hq, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [probLahNumber_eq_coeff_taylorSeries hY n k, show TauCeti.taylorSeries
      (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0 = G from rfl,
    mul_assoc, hcoeff]
  have hcancel : (n.factorial : ℝ) *
      (algebraMap ℚ ℝ (1 / (n.factorial : ℚ)) *
        expPartialBellPoly n k (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j G)) =
      expPartialBellPoly n k (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j G) := by
    simp only [eq_ratCast]
    push_cast
    field_simp [hn0]
  rw [hcancel]
  have hcongr : expPartialBellPoly n k (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j G) =
      expPartialBellPoly n k (fun j ↦ (p : ℝ) * (j.factorial : ℝ)) :=
    expPartialBellPoly_congr fun j hj1 _ ↦ by
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hj_ne : j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj1
      simp only [G, taylorSeries_integral_inv_one_sub_rpow_sub_one hY, PowerSeries.coeff_mk,
        hj_ne, ↓reduceIte, integral_ascPochhammer_of_hasLaw_bernoulliMeasure hY_law hj1]
      field_simp [hj0]
  rw [hcongr, expPartialBellPoly_smul, expPartialBellPoly_factorial]

/-- For a Bernoulli random variable $Y$ with success probability $p \in [0, 1]$, the probabilistic
Lah–Bell polynomial evaluates as $B_n^{(L, Y)}(x) = B_n^L(p x)$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem eval_probLahBellPoly_of_hasLaw_bernoulliMeasure
    (hY_law : HasLaw Y Ber((1 : ℝ), 0, p) P) (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x = (Polynomial.lahBellPoly ℝ n).eval ((p : ℝ) * x) := by
  rw [eval_probLahBellPoly, Polynomial.eval_lahBellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probLahNumber_of_hasLaw_bernoulliMeasure hY_law n k]
  ring

/-- Polynomial composition identity $B_n^{(L, Y)}(X) = B_n^L(p X)$ for a Bernoulli random variable
$Y$ with success probability $p \in [0, 1]$. -/
theorem probLahBellPoly_of_hasLaw_bernoulliMeasure
    (hY_law : HasLaw Y Ber((1 : ℝ), 0, p) P) (n : ℕ) :
    probLahBellPoly Y P n =
      (Polynomial.lahBellPoly ℝ n).comp (Polynomial.C (p : ℝ) * Polynomial.X) := by
  apply Polynomial.funext fun x ↦ ?_
  rw [eval_probLahBellPoly_of_hasLaw_bernoulliMeasure hY_law n x, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

end Bernoulli

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Concrete infinite-product probability space carrying an i.i.d. sequence of rate-$2$ Poisson
random variables satisfying all moment-generating hypotheses together with explicit partial-sum and
Lah–Bell evaluations $\mathbb{E}[\langle S_3 \rangle_2] = 48$ and $B_2^{(L, Y)}(1) = 12$. -/
theorem exists_iid_poisson_probLah_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → ℝ) (Y_seq : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw Y Po(ℝ, 2) P ∧ 0 ∈ interior (integrableExpSet Y P) ∧
        iIndepFun Y_seq P ∧ (∀ j, IdentDistrib (Y_seq j) Y P P) ∧
        ∫ ω, (ascPochhammer ℝ 2).eval (∑ j ∈ Finset.range 3, Y_seq j ω) ∂P = 48 ∧
        (probLahBellPoly Y P 2).eval 1 = 12 := by
  obtain ⟨P, Y, Y_seq, hP, hY_law, h_indep, h_ident⟩ := exists_iid_infinitePi (μ := Po(ℝ, 2))
  have hmom : ∫ ω, (ascPochhammer ℝ 2).eval (∑ j ∈ Finset.range 3, Y_seq j ω) ∂P = 48 := by
    rw [integral_ascPochhammer_partialSum_of_hasLaw_poissonMeasure hY_law h_indep h_ident 2 3,
      Polynomial.lahBellPoly_two]
    norm_num
  have hpoly : (probLahBellPoly Y P 2).eval 1 = 12 := by
    rw [eval_probLahBellPoly_of_hasLaw_poissonMeasure hY_law 2 1,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.bellPoly_zero, Polynomial.bellPoly_one, Polynomial.bellPoly_two,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_pow,
      Nat.lahNumber_succ_zero, Nat.lahNumber_succ_succ, Nat.lahNumber_self]
    norm_num
  exact ⟨ℕ → ℝ, inferInstance, P, Y, Y_seq, hP, hY_law,
    mem_interior_integrableExpSet_of_hasLaw_poissonMeasure hY_law, h_indep, h_ident, hmom, hpoly⟩

/-- Concrete infinite-product probability space carrying an i.i.d. sequence of fair Bernoulli
random variables ($p = 1/2$) satisfying all moment-generating hypotheses together with explicit
evaluations $L_Y(3, 2) = 3/2$ and $B_3^{(L, Y)}(2) = 13$. -/
theorem exists_iid_bernoulli_probLah_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → ℝ) (Y_seq : ℕ → Ω → ℝ)
      (p : unitInterval),
      (p : ℝ) = 1 / 2 ∧ IsProbabilityMeasure P ∧ HasLaw Y Ber((1 : ℝ), 0, p) P ∧
        0 ∈ interior (integrableExpSet Y P) ∧ iIndepFun Y_seq P ∧
        (∀ j, IdentDistrib (Y_seq j) Y P P) ∧
        probLahNumber Y P 3 2 = 3 / 2 ∧ (probLahBellPoly Y P 3).eval 2 = 13 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  obtain ⟨P, Y, Y_seq, hP, hY_law, h_indep, h_ident⟩ :=
    exists_iid_infinitePi (μ := Ber((1 : ℝ), 0, p))
  have hlah : probLahNumber Y P 3 2 = 3 / 2 := by
    rw [probLahNumber_of_hasLaw_bernoulliMeasure hY_law 3 2]
    simp only [p, Nat.lahNumber_succ_succ, Nat.lahNumber_self, Nat.lahNumber_succ_zero]
    norm_num
  have hpoly : (probLahBellPoly Y P 3).eval 2 = 13 := by
    have hp2 : (p : ℝ) * 2 = 1 := by simp [p]
    have hb3 : Nat.lahBell 3 = 13 := by decide
    rw [eval_probLahBellPoly_of_hasLaw_bernoulliMeasure hY_law 3 2, hp2,
      Polynomial.eval_one_lahBellPoly, hb3]
    norm_num
  exact ⟨ℕ → ℝ, inferInstance, P, Y, Y_seq, p, rfl, hP, hY_law,
    mem_interior_integrableExpSet_of_hasLaw_bernoulliMeasure hY_law, h_indep, h_ident, hlah, hpoly⟩

end Papers.arxiv_2406_01200
