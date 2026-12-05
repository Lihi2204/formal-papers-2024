module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Gomez-Leos, Oscar López, "Simple
   and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan", arXiv:2408.05431
   (v1), https://arxiv.org/abs/2408.05431v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05431.RowCollector
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Information-Theoretic Lower Bound and Parallel Coupon Collector

Formalizes Section 6 and Appendix A of `arXiv:2408.05431v1`: the parallel coupon-collector
martingale/Hoeffding MGF bound (`claim:martinagle`), the sample lower bound `lemma:parallel_ccp`
(repaired to require `2 ≤ d`), the Frobenius-error lower bound against arbitrary randomized
estimators drawing fewer than `C * d * log (d * N)` uniform entries (`theorem:main-result`),
and compiling counterexamples to the `d = 1` omission and quantitative proof bounds in
Appendix A and Section 6.

## Main declarations

* `Papers.arxiv_2408_05431.unseenBalls`, `Papers.arxiv_2408_05431.singleUnseen`,
  `Papers.arxiv_2408_05431.totalUnseen`: unseen balls per urn and total unseen balls `Z_m`
  after `m` simultaneous uniform draws from `N` urns of size `d`.
* `Papers.arxiv_2408_05431.claim_martinagle`: inductive Hoeffding MGF bound
  `E[exp (-s * Z_{t+1})] ≤ exp (s^2 * dN / 8 - s * (1 - 1/d)^t * (dN / 2))` for `s > 0`,
  `2 ≤ d`, `1 ≤ N`.
* `Papers.arxiv_2408_05431.lemma_parallel_ccp`: for `1 ≤ N`, `2 ≤ d`, and `78 ≤ dN`, fewer
  than `(1 / 8) * d * log (dN)` draws leave an unseen ball with probability `≥ 2/3`.
* `Papers.arxiv_2408_05431.signTensor`, `Papers.arxiv_2408_05431.signMeasure`,
  `Papers.arxiv_2408_05431.lower_bound_distributional`,
  `Papers.arxiv_2408_05431.lower_bound_minimax`: distributional and minimax Frobenius-error
  lower bounds (`‖Û - U‖_F ≥ ρ * √(d^(N-1))` with probability `≥ 1/3`) for any randomized
  estimator drawing fewer than `(1 / 8) * d * log (d * N)` entries.
* `Papers.arxiv_2408_05431.erratum_parallel_ccp_d_one_counterexample`,
  `Papers.arxiv_2408_05431.erratum_lower_bound_step_d_two_counterexample`,
  `Papers.arxiv_2408_05431.erratum_lower_bound_frob_sq_counterexample`: compiling
  counterexamples for the `d = 1` omission and quantitative lower-bound proof steps.
-/

@[expose] public section

namespace Papers.arxiv_2408_05431

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Parallel Coupon Collector Random Variables -/

section CouponCollector

/-- Set of balls `j : Fin d` in urn `i : Fin N` not yet seen across draws `y : Fin m → Fin N →
Fin d`. -/
def unseenBalls {m N d : ℕ} (y : Fin m → Fin N → Fin d) (i : Fin N) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ ∀ s : Fin m, y s i ≠ j

/-- Definitional expansion of `unseenBalls`. -/
theorem unseenBalls_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) (i : Fin N) :
    unseenBalls y i = Finset.univ.filter fun j ↦ ∀ s : Fin m, y s i ≠ j := rfl

@[simp, grind =] theorem mem_unseenBalls {m N d : ℕ} (y : Fin m → Fin N → Fin d) (i : Fin N)
    (j : Fin d) : j ∈ unseenBalls y i ↔ ∀ s : Fin m, y s i ≠ j := by
  simp [unseenBalls_def]

/-- Number `Z_m^i` of unseen balls remaining in urn `i` after `m` draws. -/
def singleUnseen {m N d : ℕ} (y : Fin m → Fin N → Fin d) (i : Fin N) : ℕ :=
  (unseenBalls y i).card

/-- Definitional expansion of `singleUnseen`. -/
theorem singleUnseen_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) (i : Fin N) :
    singleUnseen y i = (unseenBalls y i).card := rfl

/-- Total number `Z_m = ∑ i, Z_m^i` of unseen balls across all `N` urns after `m` draws. -/
def totalUnseen {m N d : ℕ} (y : Fin m → Fin N → Fin d) : ℕ :=
  ∑ i : Fin N, singleUnseen y i

/-- Definitional expansion of `totalUnseen`. -/
theorem totalUnseen_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) :
    totalUnseen y = ∑ i : Fin N, singleUnseen y i := rfl

private lemma unseenBalls_insertNth_last {m N d : ℕ} (last : Fin N → Fin d)
    (init : Fin m → Fin N → Fin d) (i : Fin N) :
    unseenBalls (Fin.insertNth (Fin.last m) last init) i = (unseenBalls init i).erase (last i) := by
  ext j
  simp only [mem_unseenBalls, Finset.mem_erase, ne_eq]
  constructor
  · intro h
    refine ⟨?_, fun s ↦ ?_⟩
    · simpa [eq_comm] using h (Fin.last m)
    · have := h s.castSucc
      rwa [← Fin.succAbove_last, Fin.insertNth_apply_succAbove] at this
  · rintro ⟨hne, hinit⟩ t
    refine Fin.lastCases ?_ ?_ t
    · simpa [eq_comm] using hne
    · intro s
      rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
      exact hinit s

private lemma singleUnseen_insertNth_last {m N d : ℕ} (last : Fin N → Fin d)
    (init : Fin m → Fin N → Fin d) (i : Fin N) :
    (singleUnseen (Fin.insertNth (Fin.last m) last init) i : ℝ) =
      (singleUnseen init i : ℝ) - if last i ∈ unseenBalls init i then 1 else 0 := by
  rw [singleUnseen_def, singleUnseen_def, unseenBalls_insertNth_last]
  by_cases h : last i ∈ unseenBalls init i
  · rw [ite_eq_left h, Finset.card_erase_of_mem h]
    have hpos : 1 ≤ (unseenBalls init i).card := Finset.card_pos.mpr ⟨last i, h⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · rw [ite_eq_right h, Finset.erase_eq_of_notMem h, sub_zero]

private lemma totalUnseen_insertNth_last {m N d : ℕ} (last : Fin N → Fin d)
    (init : Fin m → Fin N → Fin d) :
    (totalUnseen (Fin.insertNth (Fin.last m) last init) : ℝ) =
      (totalUnseen init : ℝ) - ∑ i : Fin N, if last i ∈ unseenBalls init i then (1 : ℝ) else 0 := by
  simp only [totalUnseen_def, Nat.cast_sum, singleUnseen_insertNth_last, Finset.sum_sub_distrib]

private lemma totalUnseen_fin_one {N d : ℕ} (y : Fin 1 → Fin N → Fin d) :
    totalUnseen y = N * (d - 1) := by
  rw [totalUnseen_def]
  have hsingle : ∀ i : Fin N, singleUnseen y i = d - 1 := by
    intro i
    rw [singleUnseen_def]
    have hunseen : unseenBalls y i = Finset.univ.erase (y 0 i) := by
      ext j
      simp only [mem_unseenBalls, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · exact fun h ↦ (h 0).symm
      · intro hj s
        rw [Fin.eq_zero s]
        exact hj.symm
    rw [hunseen, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp_rw [hsingle, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma isProbabilityMeasure_uniform_fin_fun_lower (N d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))) := by
  refine ⟨?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : (Finset.univ : Finset (Fin N → Fin d)).Nonempty := Finset.univ_nonempty
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hne.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma isProbabilityMeasure_uniform_fin (d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin d))) := by
  refine ⟨?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hne.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma uniform_fin_fun_eq_pi (N d : ℕ) (hd : 0 < d) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d)) =
      Measure.pi fun _ : Fin N ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin d)) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin d))) :=
    isProbabilityMeasure_uniform_fin d hd
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ f), Measure.pi_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Finset.prod_const]
  rw [Nat.cast_pow, ENNReal.inv_pow]

end CouponCollector

/-! ### 2. Inductive Martingale / Hoeffding MGF Bound (`claim:martinagle`) -/

section MartingaleMGF

private lemma single_urn_exp_integral_le {d : ℕ} (hd : 0 < d) (s : ℝ) (U : Finset (Fin d)) :
    ∫ x : Fin d, Real.exp (s * if x ∈ U then 1 else 0)
        ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin d))) ≤
      Real.exp (s * ((U.card : ℝ) / d) + s ^ 2 / 8) := by
  let μ₁ := Measure.uniformOfFinset (Finset.univ : Finset (Fin d))
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniform_fin d hd
  let X : Fin d → ℝ := fun x ↦ if x ∈ U then 1 else 0
  have hX_meas : AEMeasurable X μ₁ := Measurable.of_discrete.aemeasurable
  have hX_mem : ∀ᵐ x ∂μ₁, X x ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all μ₁ fun x ↦ by dsimp [X]; split_ifs <;> norm_num
  have hmean : μ₁[X] = (U.card : ℝ) / d := by
    have hint : Integrable X μ₁ := .of_finite
    rw [integral_fintype hint]
    have hreal : ∀ x : Fin d, μ₁.real {x} = (d : ℝ)⁻¹ := fun x ↦ by
      rw [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum, X]
    have hsum : (∑ x : Fin d, if x ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) := by
      simp
    rw [hsum, div_eq_inv_mul]
  have hsubg : HasSubgaussianMGF (fun x ↦ X x - μ₁[X]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ₁ :=
    hasSubgaussianMGF_of_mem_Icc hX_meas hX_mem
  have hmgf := hsubg.mgf_le s
  have hmgf_eq : mgf (fun x ↦ X x - μ₁[X]) μ₁ s =
      Real.exp (-s * μ₁[X]) * ∫ x : Fin d, Real.exp (s * X x) ∂μ₁ := by
    rw [mgf]
    have hfun : (fun x : Fin d ↦ Real.exp (s * (X x - μ₁[X]))) =
        fun x ↦ Real.exp (-s * μ₁[X]) * Real.exp (s * X x) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_const_mul]
  have hparam : ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) * s ^ 2 / 2 = s ^ 2 / 8 := by
    norm_num
    ring
  rw [hmgf_eq, hparam] at hmgf
  have hmul : ∫ x : Fin d, Real.exp (s * X x) ∂μ₁ ≤
      Real.exp (s * μ₁[X]) * Real.exp (s ^ 2 / 8) := by
    calc
      ∫ x : Fin d, Real.exp (s * X x) ∂μ₁
          = Real.exp (s * μ₁[X]) *
              (Real.exp (-s * μ₁[X]) * ∫ x : Fin d, Real.exp (s * X x) ∂μ₁) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp (s * μ₁[X]) * Real.exp (s ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
  rw [← Real.exp_add, hmean] at hmul
  exact hmul

private lemma exp_step_integral_le {m N d : ℕ} (hd : 0 < d) (s : ℝ)
    (init : Fin m → Fin N → Fin d) :
    ∫ last : Fin N → Fin d,
        Real.exp (-s * (totalUnseen (Fin.insertNth (Fin.last m) last init) : ℝ))
        ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))) ≤
      Real.exp (s ^ 2 * (N : ℝ) / 8) *
        Real.exp (-(s * (1 - 1 / (d : ℝ))) * (totalUnseen init : ℝ)) := by
  let μ₁ := Measure.uniformOfFinset (Finset.univ : Finset (Fin d))
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniform_fin d hd
  have hrew :
      (fun last : Fin N → Fin d ↦
          Real.exp (-s * (totalUnseen (Fin.insertNth (Fin.last m) last init) : ℝ))) =
        fun last : Fin N → Fin d ↦
          Real.exp (-s * (totalUnseen init : ℝ)) *
            ∏ i : Fin N, Real.exp (s * if last i ∈ unseenBalls init i then 1 else 0) := by
    ext last
    rw [totalUnseen_insertNth_last,
      show -s * ((totalUnseen init : ℝ) -
          ∑ i : Fin N, if last i ∈ unseenBalls init i then (1 : ℝ) else 0) =
        -s * (totalUnseen init : ℝ) +
          s * ∑ i : Fin N, if last i ∈ unseenBalls init i then (1 : ℝ) else 0 by ring,
      Finset.mul_sum, Real.exp_add, Real.exp_sum]
  rw [hrew, uniform_fin_fun_eq_pi N d hd, integral_const_mul,
    integral_fin_nat_prod_eq_prod (fun (i : Fin N) (x : Fin d) ↦
      Real.exp (s * if x ∈ unseenBalls init i then 1 else 0))]
  have hprod_le :
      (∏ i : Fin N, ∫ x : Fin d, Real.exp (s * if x ∈ unseenBalls init i then 1 else 0) ∂μ₁) ≤
        ∏ i : Fin N, Real.exp (s * ((singleUnseen init i : ℝ) / d) + s ^ 2 / 8) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ ?_
    simpa [singleUnseen_def] using single_urn_exp_integral_le hd s (unseenBalls init i)
  have hprod_eq :
      (∏ i : Fin N, Real.exp (s * ((singleUnseen init i : ℝ) / d) + s ^ 2 / 8)) =
        Real.exp (s ^ 2 * (N : ℝ) / 8 + s * ((totalUnseen init : ℝ) / d)) := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_div, totalUnseen_def, Nat.cast_sum]
    congr 1
    ring
  calc
    Real.exp (-s * (totalUnseen init : ℝ)) *
        (∏ i : Fin N, ∫ x : Fin d, Real.exp (s * if x ∈ unseenBalls init i then 1 else 0) ∂μ₁)
        ≤ Real.exp (-s * (totalUnseen init : ℝ)) *
            Real.exp (s ^ 2 * (N : ℝ) / 8 + s * ((totalUnseen init : ℝ) / d)) :=
      mul_le_mul_of_nonneg_left (hprod_le.trans_eq hprod_eq) (Real.exp_pos _).le
    _ = Real.exp (s ^ 2 * (N : ℝ) / 8) *
          Real.exp (-(s * (1 - 1 / (d : ℝ))) * (totalUnseen init : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- `Claim` (`claim:martinagle`): for any `s > 0`, `2 ≤ d`, `1 ≤ N`, and `t : ℕ`,
`E[exp (-s * Z_{t+1})] ≤ exp (s^2 * d * N / 8 - s * (1 - 1/d)^t * (d * N / 2))`. (States the
inductive bound cleanly across all `t : ℕ`, including `t ≥ 1` as in the source.) -/
theorem claim_martinagle {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (t : ℕ) :
    ∀ {s : ℝ}, 0 < s →
      ∫ y : Fin (t + 1) → Fin N → Fin d, Real.exp (-s * (totalUnseen y : ℝ))
          ∂(rowSampleMeasure (t + 1) N d) ≤
        Real.exp (s ^ 2 * (d : ℝ) * N / 8 -
          s * (1 - 1 / (d : ℝ)) ^ t * ((d : ℝ) * N / 2)) := by
  have hd_pos : 0 < d := by omega
  induction t with
  | zero =>
    intro s hs
    have : IsProbabilityMeasure (rowSampleMeasure 1 N d) :=
      isProbabilityMeasure_rowSampleMeasure 1 N d hd_pos
    have hconst : ∀ y : Fin 1 → Fin N → Fin d,
        Real.exp (-s * (totalUnseen y : ℝ)) = Real.exp (-s * (N * (d - 1) : ℝ)) := by
      intro y
      rw [totalUnseen_fin_one y, Nat.cast_mul]
      have hd1 : 1 ≤ d := by omega
      rw [Nat.cast_sub hd1, Nat.cast_one]
    simp_rw [hconst, integral_const, probReal_univ, one_smul, pow_zero, mul_one]
    rw [Real.exp_le_exp]
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hN_nonneg : (0 : ℝ) ≤ N := by positivity
    have hdiff : s ^ 2 * (d : ℝ) * N / 8 - s * ((d : ℝ) * N / 2) - -s * (N * ((d : ℝ) - 1)) =
        s ^ 2 * d * N / 8 + s * N * ((d : ℝ) - 2) / 2 := by ring
    have hnn : 0 ≤ s ^ 2 * (d : ℝ) * N / 8 + s * (N : ℝ) * ((d : ℝ) - 2) / 2 := by
      have : 0 ≤ (d : ℝ) - 2 := sub_nonneg.mpr hd_real
      positivity
    linarith
  | succ t ih =>
    intro s hs
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))
    have : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_fin_fun_lower N d hd_pos
    have : IsProbabilityMeasure (rowSampleMeasure (t + 1) N d) :=
      isProbabilityMeasure_rowSampleMeasure (t + 1) N d hd_pos
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (t + 2) ↦ μ) (Fin.last (t + 1))).symm
    have hcomp :
        ∫ y : Fin (t + 2) → Fin N → Fin d, Real.exp (-s * (totalUnseen y : ℝ))
            ∂(rowSampleMeasure (t + 2) N d) =
          ∫ p : (Fin N → Fin d) × (Fin (t + 1) → Fin N → Fin d),
            Real.exp (-s * (totalUnseen (Fin.insertNth (Fin.last (t + 1)) p.1 p.2) : ℝ))
            ∂(μ.prod (rowSampleMeasure (t + 1) N d)) := by
      simp_rw [rowSampleMeasure_def]
      exact (hmp.integral_comp' (g := fun y ↦ Real.exp (-s * (totalUnseen y : ℝ)))).symm
    rw [hcomp]
    have hint_prod : Integrable
        (fun p : (Fin N → Fin d) × (Fin (t + 1) → Fin N → Fin d) ↦
          Real.exp (-s * (totalUnseen (Fin.insertNth (Fin.last (t + 1)) p.1 p.2) : ℝ)))
        (μ.prod (rowSampleMeasure (t + 1) N d)) := .of_finite
    rw [integral_prod_symm _ hint_prod]
    have hint1 : Integrable
        (fun init : Fin (t + 1) → Fin N → Fin d ↦
          ∫ last : Fin N → Fin d,
            Real.exp (-s * (totalUnseen (Fin.insertNth (Fin.last (t + 1)) last init) : ℝ)) ∂μ)
        (rowSampleMeasure (t + 1) N d) := .of_finite
    have hint2 : Integrable
        (fun init : Fin (t + 1) → Fin N → Fin d ↦
          Real.exp (s ^ 2 * (N : ℝ) / 8) *
            Real.exp (-(s * (1 - 1 / (d : ℝ))) * (totalUnseen init : ℝ)))
        (rowSampleMeasure (t + 1) N d) := .of_finite
    have hmono := integral_mono hint1 hint2 fun init ↦ exp_step_integral_le hd_pos s init
    rw [integral_const_mul] at hmono
    let α : ℝ := 1 - 1 / (d : ℝ)
    have hα_pos : 0 < α := by
      have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_real
      dsimp [α]; linarith
    have hs'_pos : 0 < s * α := mul_pos hs hα_pos
    have hih := ih hs'_pos
    have hstep := hmono.trans (mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le)
    rw [← Real.exp_add] at hstep
    refine hstep.trans ?_
    rw [Real.exp_le_exp]
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hquad : s ^ 2 * (N : ℝ) / 8 + (s * α) ^ 2 * (d : ℝ) * N / 8 ≤ s ^ 2 * (d : ℝ) * N / 8 := by
      have hpoly : (N : ℝ) + α ^ 2 * (d : ℝ) * N ≤ (d : ℝ) * N := by
        have hdiff : (d : ℝ) * N - ((N : ℝ) + α ^ 2 * (d : ℝ) * N) =
            (N : ℝ) * ((d : ℝ) - 1) / d := by
          dsimp [α]
          field_simp
          ring
        have hnn : 0 ≤ (N : ℝ) * ((d : ℝ) - 1) / d := by
          have : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr hd_real
          positivity
        linarith
      nlinarith [sq_nonneg s]
    have hpow : s * α * α ^ t * ((d : ℝ) * N / 2) = s * α ^ (t + 1) * ((d : ℝ) * N / 2) := by
      rw [pow_succ']
      ring
    linarith

end MartingaleMGF

/-! ### 3. Parallel Coupon Collector Lower Bound (`lemma:parallel_ccp`) -/

section ParallelCCP

private lemma one_sub_inv_ge_exp_neg_two_div {d : ℕ} (hd : 2 ≤ d) :
    Real.exp (-2 / (d : ℝ)) ≤ 1 - 1 / (d : ℝ) := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos1 : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_real
    linarith
  have hinv_le : (1 - 1 / (d : ℝ))⁻¹ ≤ Real.exp (2 / (d : ℝ)) := by
    have hle : (1 - 1 / (d : ℝ))⁻¹ ≤ 1 + 2 / (d : ℝ) := by
      have hd1 : 0 < (d : ℝ) - 1 := by linarith
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1.ne'
      have hd_ne : (d : ℝ) ≠ 0 := by linarith
      have hpos1_ne : 1 - 1 / (d : ℝ) ≠ 0 := hpos1.ne'
      have hsub : (1 + 2 / (d : ℝ)) - (1 - 1 / (d : ℝ))⁻¹ =
          ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1)) := by
        rw [show 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) by field_simp, inv_div]
        field_simp
        ring
      have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
      have : 0 ≤ (1 + 2 / (d : ℝ)) - (1 - 1 / (d : ℝ))⁻¹ := by rw [hsub]; positivity
      linarith
    have hexp := Real.add_one_le_exp (2 / (d : ℝ))
    linarith
  calc
    Real.exp (-2 / (d : ℝ)) = (Real.exp (2 / (d : ℝ)))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    _ ≤ ((1 - 1 / (d : ℝ))⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hpos1) hinv_le
    _ = 1 - 1 / (d : ℝ) := inv_inv _

/-- `Lemma` (`lemma:parallel_ccp`, repaired to require `2 ≤ d`): there exist absolute constants
`n₀ : ℕ` and `C > 0` (explicitly `n₀ = 78` and `C = 1 / 8`) such that for `1 ≤ N`, `2 ≤ d`, and
`n₀ ≤ d * N`, drawing fewer than `C * d * log (d * N)` uniform entries leaves at least one ball
unseen (`0 < totalUnseen y`) with probability at least `2/3`. -/
theorem lemma_parallel_ccp :
    ∃ n₀ : ℕ, ∃ C > (0 : ℝ),
      ∀ {N d m : ℕ}, 1 ≤ N → 2 ≤ d → n₀ ≤ d * N →
        (m : ℝ) < C * d * Real.log (d * N) →
        (2 : ℝ) / 3 ≤ (rowSampleMeasure m N d).real {y | 0 < totalUnseen y} := by
  refine ⟨78, 1 / 8, by norm_num, fun {N d m} hN hd hdn hm ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have : IsProbabilityMeasure (rowSampleMeasure m N d) :=
    isProbabilityMeasure_rowSampleMeasure m N d hd_pos
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · have hm_eq : m = 0 := by omega
    subst hm_eq
    have huniv : {y : Fin 0 → Fin N → Fin d | 0 < totalUnseen y} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, totalUnseen_def]
      have hcard : ∀ i : Fin N, singleUnseen y i = d := fun i ↦ by
        rw [singleUnseen_def]
        have : unseenBalls y i = Finset.univ := by
          ext j
          simp only [mem_unseenBalls, Finset.mem_univ, iff_true]
          intro s
          exact Fin.elim0 s
        rw [this, Finset.card_fin]
      simp_rw [hcard, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      exact Nat.mul_pos hN hd_pos
    rw [huniv, probReal_univ]
    norm_num
  · have huniv : {y : Fin 1 → Fin N → Fin d | 0 < totalUnseen y} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, totalUnseen_fin_one]
      have : 1 ≤ d - 1 := by omega
      exact Nat.mul_pos hN this
    rw [huniv, probReal_univ]
    norm_num
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ht_pos : 1 ≤ t := by omega
    let α : ℝ := 1 - 1 / (d : ℝ)
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hα_pos : 0 < α := by
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_real
      dsimp [α]; linarith
    let s : ℝ := 2 * α ^ t
    have hs_pos : 0 < s := by positivity
    have hmgf := claim_martinagle hN hd t hs_pos
    have hbad_le : (rowSampleMeasure (t + 1) N d).real {y | totalUnseen y = 0} ≤ (1 : ℝ) / 3 := by
      have hsub : {y : Fin (t + 1) → Fin N → Fin d | totalUnseen y = 0} ⊆
          {y | (1 : ℝ) ≤ Real.exp (-s * (totalUnseen y : ℝ))} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [hy]
        norm_num
      have h1 : (rowSampleMeasure (t + 1) N d).real {y | totalUnseen y = 0} ≤
          (rowSampleMeasure (t + 1) N d).real
            {y | (1 : ℝ) ≤ Real.exp (-s * (totalUnseen y : ℝ))} :=
        measureReal_mono hsub
      have hmarkov :
          (1 : ℝ) * (rowSampleMeasure (t + 1) N d).real
              {y | (1 : ℝ) ≤ Real.exp (-s * (totalUnseen y : ℝ))} ≤
            ∫ y, Real.exp (-s * (totalUnseen y : ℝ)) ∂(rowSampleMeasure (t + 1) N d) :=
        mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun y ↦ (Real.exp_pos _).le) .of_finite 1
      have hexp_simp :
          s ^ 2 * (d : ℝ) * N / 8 - s * α ^ t * ((d : ℝ) * N / 2) =
            -(α ^ (2 * t) * ((d : ℝ) * N) / 2) := by
        dsimp [s]
        rw [pow_mul', show (α ^ t) ^ 2 = α ^ (2 * t) by rw [← pow_mul, mul_comm]]
        ring
      have hα_lb : Real.exp (-(1 / 2 : ℝ) * Real.log (d * N)) ≤ α ^ (2 * t) := by
        have hstep : Real.exp (-2 / (d : ℝ)) ≤ α := one_sub_inv_ge_exp_neg_two_div hd
        have hpow : Real.exp (-2 * ((2 * t : ℕ) : ℝ) / (d : ℝ)) ≤ α ^ (2 * t) := by
          calc
            Real.exp (-2 * ((2 * t : ℕ) : ℝ) / (d : ℝ))
                = (Real.exp (-2 / (d : ℝ))) ^ (2 * t) := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
            _ ≤ α ^ (2 * t) := pow_le_pow_left₀ (Real.exp_pos _).le hstep (2 * t)
        have ht_lt : (t : ℝ) < (1 / 8 : ℝ) * d * Real.log (d * N) := by
          have : (t : ℝ) < ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self t
          linarith
        have hexp_lt : -(1 / 2 : ℝ) * Real.log (d * N) ≤ -2 * ((2 * t : ℕ) : ℝ) / (d : ℝ) := by
          have h1' : (4 * (t : ℝ)) / (d : ℝ) < (1 / 2 : ℝ) * Real.log (d * N) := by
            rw [div_lt_iff₀ (by positivity)]
            linarith
          have h2' : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
          rw [h2', show -2 * (2 * (t : ℝ)) / (d : ℝ) = -((4 * (t : ℝ)) / (d : ℝ)) by ring]
          linarith
        exact (Real.exp_le_exp.mpr hexp_lt).trans hpow
      have hdn_pos : (0 : ℝ) < (d : ℝ) * N := by exact_mod_cast (by omega : 0 < d * N)
      have hsqrt_eq : Real.exp (-(1 / 2 : ℝ) * Real.log (d * N)) * ((d : ℝ) * N) =
          Real.sqrt ((d : ℝ) * N) := by
        have hhalf : Real.exp ((1 / 2 : ℝ) * Real.log ((d : ℝ) * N)) = Real.sqrt ((d : ℝ) * N) := by
          have hsq : Real.exp ((1 / 2 : ℝ) * Real.log ((d : ℝ) * N)) ^ 2 = (d : ℝ) * N := by
            rw [sq, ← Real.exp_add, ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul,
              Real.exp_log hdn_pos]
          conv_rhs => rw [← hsq]
          rw [Real.sqrt_sq (Real.exp_pos _).le]
        calc
          Real.exp (-(1 / 2 : ℝ) * Real.log (d * N)) * ((d : ℝ) * N)
              = (Real.exp ((1 / 2 : ℝ) * Real.log ((d : ℝ) * N)))⁻¹ *
                  (Real.sqrt ((d : ℝ) * N) * Real.sqrt ((d : ℝ) * N)) := by
            rw [neg_mul, Real.exp_neg, Real.mul_self_sqrt hdn_pos.le]
          _ = Real.sqrt ((d : ℝ) * N) := by
            rw [hhalf]
            have hs_ne : Real.sqrt ((d : ℝ) * N) ≠ 0 := (Real.sqrt_pos.mpr hdn_pos).ne'
            field_simp
      have hdn_sqrt : (4 : ℝ) ≤ Real.sqrt ((d : ℝ) * N) := by
        have : (16 : ℝ) ≤ (d : ℝ) * N := by exact_mod_cast (by omega : 16 ≤ d * N)
        calc
          (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt ((d : ℝ) * N) := Real.sqrt_le_sqrt (by linarith)
      have hexp_bound : Real.exp (-(α ^ (2 * t) * ((d : ℝ) * N) / 2)) ≤ (1 : ℝ) / 3 := by
        have hmul_dn : Real.sqrt ((d : ℝ) * N) ≤ α ^ (2 * t) * ((d : ℝ) * N) := by
          rw [← hsqrt_eq]
          exact mul_le_mul_of_nonneg_right hα_lb hdn_pos.le
        have hexp_le : -(α ^ (2 * t) * ((d : ℝ) * N) / 2) ≤ -2 := by linarith
        calc
          Real.exp (-(α ^ (2 * t) * ((d : ℝ) * N) / 2))
              ≤ Real.exp (-2) := Real.exp_le_exp.mpr hexp_le
          _ = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (0.37 : ℝ) ^ 2 := by
            gcongr
            linarith [Real.exp_neg_one_lt_d9]
          _ ≤ (1 : ℝ) / 3 := by norm_num
      rw [hexp_simp] at hmgf
      linarith
    have hcompl : {y : Fin (t + 1) → Fin N → Fin d | 0 < totalUnseen y} =
        {y : Fin (t + 1) → Fin N → Fin d | totalUnseen y = 0}ᶜ := by
      ext y; simp [Nat.pos_iff_ne_zero]
    rw [hcompl, measureReal_compl (MeasurableSet.of_discrete), probReal_univ]
    linarith

end ParallelCCP

/-! ### 4. Tensor Lower Bound (`theorem:main-result`, Lower Bound) -/

section TensorLowerBound

/-- Rank-1 Rademacher sign tensor `ρ * ∏ k, (±1)` indexed by sign bits `u : Fin N → Fin d → Bool`
(`true ↦ 1`, `false ↦ -1`). -/
def signTensor {N d : ℕ} (ρ : ℝ) (u : Fin N → Fin d → Bool) : (Fin N → Fin d) → ℝ :=
  fun idx ↦ ρ * ∏ k : Fin N, if u k (idx k) then 1 else -1

/-- Definitional expansion of `signTensor`. -/
theorem signTensor_def {N d : ℕ} (ρ : ℝ) (u : Fin N → Fin d → Bool) :
    signTensor ρ u = fun idx ↦ ρ * ∏ k : Fin N, if u k (idx k) then 1 else -1 := rfl

@[simp, grind =] theorem signTensor_apply {N d : ℕ} (ρ : ℝ) (u : Fin N → Fin d → Bool)
    (idx : Fin N → Fin d) :
    signTensor ρ u idx = ρ * ∏ k : Fin N, if u k (idx k) then 1 else -1 := rfl

/-- When `0 < N`, `signTensor ρ u` is rank-1. -/
theorem isRankOne_signTensor {N d : ℕ} (hN : 0 < N) (ρ : ℝ) (u : Fin N → Fin d → Bool) :
    IsRankOne (signTensor ρ u) := by
  rw [isRankOne_iff]
  let k₀ : Fin N := ⟨0, hN⟩
  refine ⟨fun k j ↦ if k = k₀ then ρ * (if u k j then 1 else -1) else if u k j then 1 else -1, ?_⟩
  ext idx
  rw [signTensor_apply, Matrix.outerProd_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [↓reduceIte]
  have hrest :
      (∏ k ∈ Finset.univ.erase k₀,
          (if k = k₀ then ρ * if u k (idx k) then 1 else -1 else if u k (idx k) then 1 else -1)) =
        ∏ k ∈ Finset.univ.erase k₀, if u k (idx k) then 1 else -1 :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hrest]
  ring

/-- When `ρ ≠ 0`, `signTensor ρ u` has all nonzero entries. -/
theorem hasNonzeroEntries_signTensor {N d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : Fin N → Fin d → Bool) : HasNonzeroEntries (signTensor ρ u) := by
  intro idx
  rw [signTensor_apply]
  refine mul_ne_zero hρ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
  split_ifs <;> norm_num

/-- Every entry of `signTensor ρ u` has absolute value `|ρ|` (hence `≤ ρ` when `0 ≤ ρ`). -/
theorem abs_signTensor_apply {N d : ℕ} (ρ : ℝ) (u : Fin N → Fin d → Bool) (idx : Fin N → Fin d) :
    |signTensor ρ u idx| = |ρ| := by
  rw [signTensor_apply, abs_mul]
  have hprod : |∏ k : Fin N, (if u k (idx k) then (1 : ℝ) else -1)| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    split_ifs <;> norm_num
  rw [hprod, mul_one]

/-- Uniform product probability measure on sign configurations `Fin N → Fin d → Bool`. -/
noncomputable def signMeasure (N d : ℕ) : Measure (Fin N → Fin d → Bool) :=
  Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦
    Measure.uniformOfFinset (Finset.univ : Finset Bool)

/-- Definitional expansion of `signMeasure`. -/
theorem signMeasure_def (N d : ℕ) :
    signMeasure N d = Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦
      Measure.uniformOfFinset (Finset.univ : Finset Bool) := rfl

private lemma isProbabilityMeasure_uniform_bool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- `signMeasure N d` is a probability measure. -/
theorem isProbabilityMeasure_signMeasure (N d : ℕ) : IsProbabilityMeasure (signMeasure N d) := by
  have := isProbabilityMeasure_uniform_bool
  rw [signMeasure_def]
  infer_instance

private lemma signMeasure_singleton (N d : ℕ) (u : Fin N → Fin d → Bool) :
    signMeasure N d {u} = ((2 : ℝ≥0∞) ^ (N * d))⁻¹ := by
  have := isProbabilityMeasure_uniform_bool
  rw [signMeasure_def, Measure.pi_singleton]
  simp_rw [Measure.pi_singleton, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const, Finset.card_fin]
  rw [← pow_mul, mul_comm d N, ← ENNReal.inv_pow]

private def flipSign {N d : ℕ} (k' : Fin N) (ℓ' : Fin d) (u : Fin N → Fin d → Bool) :
    Fin N → Fin d → Bool :=
  Function.update u k' (Function.update (u k') ℓ' (!(u k' ℓ')))

private lemma flipSign_involutive {N d : ℕ} (k' : Fin N) (ℓ' : Fin d) :
    Function.Involutive (flipSign (N := N) (d := d) k' ℓ') := by
  intro u
  ext k j
  by_cases hk : k = k'
  · subst hk
    by_cases hj : j = ℓ'
    · subst hj
      simp [flipSign]
    · simp [flipSign]
  · simp [flipSign, hk]

private lemma signTensor_flipSign_eq_of_ne {N d : ℕ} (ρ : ℝ) (k' : Fin N) (ℓ' : Fin d)
    (u : Fin N → Fin d → Bool) {idx : Fin N → Fin d} (hne : idx k' ≠ ℓ') :
    signTensor ρ (flipSign k' ℓ' u) idx = signTensor ρ u idx := by
  simp only [signTensor_apply]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k = k'
  · subst hk
    simp [flipSign, hne]
  · simp [flipSign, hk]

private lemma signTensor_flipSign_eq_neg {N d : ℕ} (ρ : ℝ) (k' : Fin N) (ℓ' : Fin d)
    (u : Fin N → Fin d → Bool) {idx : Fin N → Fin d} (heq : idx k' = ℓ') :
    signTensor ρ (flipSign k' ℓ' u) idx = -signTensor ρ u idx := by
  simp only [signTensor_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k'),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k')]
  have h1 :
      (if flipSign k' ℓ' u k' (idx k') then (1 : ℝ) else -1) =
        -(if u k' (idx k') then 1 else -1) := by
    rw [heq]
    dsimp [flipSign]
    simp only [Function.update_self]
    cases u k' ℓ' <;> norm_num
  have hrest :
      (∏ k ∈ Finset.univ.erase k',
          if flipSign k' ℓ' u k (idx k) then (1 : ℝ) else -1) =
        ∏ k ∈ Finset.univ.erase k', if u k (idx k) then 1 else -1 :=
    Finset.prod_congr rfl fun k hk ↦ by simp [flipSign, Finset.ne_of_mem_erase hk]
  rw [h1, hrest]
  ring

private lemma frobeniusNorm_flipSign_pair_ge {N d : ℕ} (hN : 0 < N) {ρ : ℝ}
    (Uhat : (Fin N → Fin d) → ℝ) (u : Fin N → Fin d → Bool) (k' : Fin N) (ℓ' : Fin d) :
    2 * ρ ^ 2 * (d : ℝ) ^ (N - 1) ≤
      Matrix.frobeniusNorm (Uhat - signTensor ρ u) ^ 2 +
        Matrix.frobeniusNorm (Uhat - signTensor ρ (flipSign k' ℓ' u)) ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    Matrix.frobeniusInner_def, ← Finset.sum_add_distrib]
  let slice := Finset.univ.filter fun idx : Fin N → Fin d ↦ idx k' = ℓ'
  have hsub :
      (∑ idx ∈ slice, ((Uhat - signTensor ρ u) idx ^ 2 +
          (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx ^ 2)) ≤
        ∑ idx : Fin N → Fin d,
          ((Uhat - signTensor ρ u) idx * (Uhat - signTensor ρ u) idx +
            (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx *
              (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx) := by
    have hrew :
        (∑ idx : Fin N → Fin d,
            ((Uhat - signTensor ρ u) idx * (Uhat - signTensor ρ u) idx +
              (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx *
                (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx)) =
          ∑ idx : Fin N → Fin d,
            ((Uhat - signTensor ρ u) idx ^ 2 +
              (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx ^ 2) :=
      Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hslice_lb :
      (∑ idx ∈ slice, ((Uhat - signTensor ρ u) idx ^ 2 +
          (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx ^ 2)) ≥
        (slice.card : ℝ) * (2 * ρ ^ 2) := by
    have hpt : ∀ idx ∈ slice, 2 * ρ ^ 2 ≤
        (Uhat - signTensor ρ u) idx ^ 2 +
          (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx ^ 2 := by
      intro idx hidx
      have heq : idx k' = ℓ' := (Finset.mem_filter.mp hidx).2
      have hneg := signTensor_flipSign_eq_neg ρ k' ℓ' u heq
      have habs : (signTensor ρ u idx) ^ 2 = ρ ^ 2 := by
        rw [← sq_abs, abs_signTensor_apply, sq_abs]
      simp only [Pi.sub_apply, hneg]
      have hsq : (Uhat idx - signTensor ρ u idx) ^ 2 +
          (Uhat idx - -signTensor ρ u idx) ^ 2 =
          2 * (Uhat idx) ^ 2 + 2 * (signTensor ρ u idx) ^ 2 := by ring
      rw [hsq, habs]
      nlinarith [sq_nonneg (Uhat idx)]
    calc
      (slice.card : ℝ) * (2 * ρ ^ 2) = ∑ _ ∈ slice, (2 * ρ ^ 2) := by simp
      _ ≤ ∑ idx ∈ slice, ((Uhat - signTensor ρ u) idx ^ 2 +
            (Uhat - signTensor ρ (flipSign k' ℓ' u)) idx ^ 2) := Finset.sum_le_sum hpt
  have hcard_slice : slice.card = d ^ (N - 1) := by
    let equiv : ({k : Fin N // k ≠ k'} → Fin d) ≃ slice :=
      { toFun := fun g ↦
          ⟨fun k ↦ if hk : k = k' then ℓ' else g ⟨k, hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        invFun := fun idx k ↦ idx.1 k.1
        left_inv := fun g ↦ by
          funext ⟨k, hk⟩
          simp [hk]
        right_inv := fun ⟨idx, hidx⟩ ↦ by
          ext k
          by_cases hk : k = k'
          · subst hk
            simp [(Finset.mem_filter.mp hidx).2]
          · simp [hk] }
    rw [← Fintype.card_coe slice, ← Fintype.card_congr equiv, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_eq : Fintype.card {k : Fin N // k = k'} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨k', rfl⟩, fun ⟨k, hk⟩ ↦ Subtype.ext hk⟩
    rw [hcard_eq]
  rw [hcard_slice, Nat.cast_pow] at hslice_lb
  have : 0 < N := hN
  linarith

/-- Distributional lower bound (`theorem:main-result`, lower bound): there exist absolute constants
`n₀ : ℕ` and `C > 0` (`n₀ = 78`, `C = 1 / 8`) such that whenever `1 ≤ N`, `2 ≤ d`, `n₀ ≤ d * N`,
and `m < C * d * log (d * N)`, any randomized estimator `(R, ν, est)` receiving `m` uniformly
sampled entries `(y t, U (y t))` suffers Frobenius error at least `ρ * √(d^(N - 1))` with joint
probability at least `1 / 3` under uniform random sign tensors `U = signTensor ρ u`. -/
theorem lower_bound_distributional :
    ∃ n₀ : ℕ, ∃ C > (0 : ℝ),
      ∀ {N d m : ℕ} {ρ : ℝ} {R : Type*} [MeasurableSpace R] (ν : Measure R)
        [IsProbabilityMeasure ν]
        (est : R → (Fin m → (Fin N → Fin d) × ℝ) → (Fin N → Fin d) → ℝ),
        (∀ (y : Fin m → Fin N → Fin d) (v : Fin m → ℝ) (idx : Fin N → Fin d),
          Measurable fun r ↦ est r (fun t ↦ (y t, v t)) idx) →
        1 ≤ N → 2 ≤ d → n₀ ≤ d * N → 0 < ρ →
        (m : ℝ) < C * d * Real.log (d * N) →
        (1 : ℝ) / 3 ≤
          ((signMeasure N d).prod ((rowSampleMeasure m N d).prod ν)).real
            {p : (Fin N → Fin d → Bool) × (Fin m → Fin N → Fin d) × R |
              ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
                Matrix.frobeniusNorm
                  (est p.2.2 (fun t ↦ (p.2.1 t, signTensor ρ p.1 (p.2.1 t))) -
                    signTensor ρ p.1)} := by
  obtain ⟨n₀, C, hC, hccp⟩ := lemma_parallel_ccp
  refine ⟨n₀, C, hC, fun {N d m ρ R} _ ν _ est hest hN hd hdn hρ hm ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hN_pos : 0 < N := by omega
  have : IsProbabilityMeasure (signMeasure N d) := isProbabilityMeasure_signMeasure N d
  have : IsProbabilityMeasure (rowSampleMeasure m N d) :=
    isProbabilityMeasure_rowSampleMeasure m N d hd_pos
  let badEvent : Set ((Fin N → Fin d → Bool) × (Fin m → Fin N → Fin d) × R) :=
    {p | ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
      Matrix.frobeniusNorm
        (est p.2.2 (fun t ↦ (p.2.1 t, signTensor ρ p.1 (p.2.1 t))) - signTensor ρ p.1)}
  let sliceEvent : (Fin N → Fin d → Bool) → (Fin m → Fin N → Fin d) → Set R :=
    fun u y ↦ {r | ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
      Matrix.frobeniusNorm (est r (fun t ↦ (y t, signTensor ρ u (y t))) - signTensor ρ u)}
  have hmeas_slice : ∀ u y, MeasurableSet (sliceEvent u y) := by
    intro u y
    have hm_norm : Measurable fun r : R ↦
        Matrix.frobeniusNorm (est r (fun t ↦ (y t, signTensor ρ u (y t))) - signTensor ρ u) := by
      have hinner : Measurable fun r : R ↦
          ∑ idx : Fin N → Fin d,
            (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx) *
              (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx) := by
        refine Finset.measurable_sum Finset.univ fun idx _ ↦ ?_
        have hi := hest y (fun t ↦ signTensor ρ u (y t)) idx
        exact (hi.sub_const _).mul (hi.sub_const _)
      have heq : (fun r : R ↦
          Matrix.frobeniusNorm (est r (fun t ↦ (y t, signTensor ρ u (y t))) - signTensor ρ u)) =
          fun r ↦ Real.sqrt (∑ idx : Fin N → Fin d,
            (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx) *
              (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx)) := by
        ext r
        rw [Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def]
        rfl
      rw [heq]
      exact hinner.sqrt
    exact measurableSet_le measurable_const hm_norm
  have hbad_eq : badEvent =
      ⋃ u : Fin N → Fin d → Bool, ⋃ y : Fin m → Fin N → Fin d,
        {u} ×ˢ ({y} ×ˢ sliceEvent u y) := by
    ext ⟨u, y, r⟩
    simp [badEvent, sliceEvent]
  have hmeas_bad : MeasurableSet badEvent := by
    rw [hbad_eq]
    refine MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun y ↦ ?_
    exact (MeasurableSet.singleton u).prod ((MeasurableSet.singleton y).prod (hmeas_slice u y))
  have hcond_u : ∀ (y : Fin m → Fin N → Fin d), 0 < totalUnseen y → ∀ (r : R),
      (1 : ℝ≥0∞) / 2 ≤ signMeasure N d {u | r ∈ sliceEvent u y} := by
    intro y hy r
    obtain ⟨k', hk'⟩ : ∃ k' : Fin N, 0 < singleUnseen y k' := by
      rw [totalUnseen_def] at hy
      exact Finset.exists_ne_zero_of_sum_ne_zero hy.ne' |>.imp fun k' hk ↦ Nat.pos_of_ne_zero hk.2
    obtain ⟨ℓ', hℓ'⟩ := Finset.card_pos.mp hk'
    have hne_obs : ∀ t : Fin m, y t k' ≠ ℓ' := (mem_unseenBalls y k' ℓ').mp hℓ'
    let S : Set (Fin N → Fin d → Bool) := {u | r ∈ sliceEvent u y}
    have hcov : ∀ u : Fin N → Fin d → Bool, u ∈ S ∨ flipSign k' ℓ' u ∈ S := by
      intro u
      let Uhat := est r (fun t ↦ (y t, signTensor ρ u (y t)))
      have hsame : est r (fun t ↦ (y t, signTensor ρ (flipSign k' ℓ' u) (y t))) = Uhat := by
        congr 1
        funext t
        rw [signTensor_flipSign_eq_of_ne ρ k' ℓ' u (hne_obs t)]
      have hsum_ge := frobeniusNorm_flipSign_pair_ge hN_pos (ρ := ρ) Uhat u k' ℓ'
      have hsq_half :
          ρ ^ 2 * (d : ℝ) ^ (N - 1) ≤ Matrix.frobeniusNorm (Uhat - signTensor ρ u) ^ 2 ∨
            ρ ^ 2 * (d : ℝ) ^ (N - 1) ≤
              Matrix.frobeniusNorm (Uhat - signTensor ρ (flipSign k' ℓ' u)) ^ 2 := by
        by_contra! hboth
        linarith
      have hthresh : ∀ v : (Fin N → Fin d) → ℝ,
          ρ ^ 2 * (d : ℝ) ^ (N - 1) ≤ Matrix.frobeniusNorm v ^ 2 →
            ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤ Matrix.frobeniusNorm v := by
        intro v hv
        have hsq : (ρ * Real.sqrt ((d : ℝ) ^ (N - 1))) ^ 2 ≤ Matrix.frobeniusNorm v ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact hv
        exact (sq_le_sq₀ (by positivity) (Matrix.frobeniusNorm_nonneg v)).mp hsq
      rcases hsq_half with h | h
      · exact Or.inl (hthresh _ h)
      · refine Or.inr ?_
        change ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
          Matrix.frobeniusNorm
            (est r (fun t ↦ (y t, signTensor ρ (flipSign k' ℓ' u) (y t))) -
              signTensor ρ (flipSign k' ℓ' u))
        rw [hsame]
        exact hthresh _ h
    have hinv : signMeasure N d ((flipSign k' ℓ') ⁻¹' S) = signMeasure N d S := by
      classical
      have hmeas_sum : ∀ T : Set (Fin N → Fin d → Bool),
          signMeasure N d T = ∑ u ∈ Finset.univ.filter (· ∈ T), signMeasure N d {u} := by
        intro T
        rw [sum_measure_singleton]
        congr 1
        ext u
        simp
      rw [hmeas_sum, hmeas_sum]
      refine Finset.sum_bij (fun u _ ↦ flipSign k' ℓ' u) ?_ ?_ ?_ ?_
      · intro u hu; simpa using hu
      · intro u₁ _ u₂ _ h; exact (flipSign_involutive k' ℓ').injective h
      · intro u hu
        refine ⟨flipSign k' ℓ' u, ?_, (flipSign_involutive k' ℓ') u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage, true_and] at hu ⊢
        rwa [flipSign_involutive k' ℓ' u]
      · intro u _; rw [signMeasure_singleton, signMeasure_singleton]
    have hunion : S ∪ (flipSign k' ℓ') ⁻¹' S = Set.univ := by
      ext u
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hcov u
    have htwo : (1 : ℝ≥0∞) ≤ 2 * signMeasure N d S := by
      calc
        (1 : ℝ≥0∞) = signMeasure N d Set.univ := measure_univ.symm
        _ = signMeasure N d (S ∪ (flipSign k' ℓ') ⁻¹' S) := by rw [hunion]
        _ ≤ signMeasure N d S + signMeasure N d ((flipSign k' ℓ') ⁻¹' S) := measure_union_le _ _
        _ = 2 * signMeasure N d S := by rw [hinv, two_mul]
    calc
      (1 : ℝ≥0∞) / 2 ≤ (2 * signMeasure N d S) / 2 := ENNReal.div_le_div_right htwo 2
      _ = signMeasure N d S := by
        rw [div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have henn :
      (1 : ℝ≥0∞) / 3 ≤
        ((signMeasure N d).prod ((rowSampleMeasure m N d).prod ν)) badEvent := by
    let goodY : Set (Fin m → Fin N → Fin d) := {y | 0 < totalUnseen y}
    have hprod_eval :
        ((signMeasure N d).prod ((rowSampleMeasure m N d).prod ν)) badEvent =
          ∫⁻ p : (Fin m → Fin N → Fin d) × R,
            signMeasure N d {u | p.2 ∈ sliceEvent u p.1} ∂((rowSampleMeasure m N d).prod ν) := by
      rw [Measure.prod_apply_symm hmeas_bad]
      exact lintegral_congr fun _ ↦ rfl
    have htonelli :
        ∫⁻ p : (Fin m → Fin N → Fin d) × R,
            signMeasure N d {u | p.2 ∈ sliceEvent u p.1} ∂((rowSampleMeasure m N d).prod ν) =
          ∫⁻ y : Fin m → Fin N → Fin d,
            ∫⁻ r : R, signMeasure N d {u | r ∈ sliceEvent u y} ∂ν
            ∂(rowSampleMeasure m N d) := by
      refine lintegral_prod _ ?_
      have hfn : AEMeasurable
          (fun p : (Fin m → Fin N → Fin d) × R ↦
            signMeasure N d {u | p.2 ∈ sliceEvent u p.1})
          ((rowSampleMeasure m N d).prod ν) := by
        have hm : Measurable fun p : (Fin m → Fin N → Fin d) × R ↦
            signMeasure N d {u | p.2 ∈ sliceEvent u p.1} := by
          refine measurable_from_prod_countable_right fun y ↦ ?_
          have heq : (fun r : R ↦ signMeasure N d {u | r ∈ sliceEvent u y}) =
              fun r ↦ ∑ u : Fin N → Fin d → Bool,
                if r ∈ sliceEvent u y then signMeasure N d {u} else 0 := by
            ext r
            rw [← Finset.sum_filter, sum_measure_singleton]
            congr 1
            ext u
            simp
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun u _ ↦ ?_
          exact Measurable.ite (hmeas_slice u y) measurable_const measurable_const
        exact hm.aemeasurable
      exact hfn
    have hlow_y :
        (rowSampleMeasure m N d) goodY * ((1 : ℝ≥0∞) / 2) ≤
          ∫⁻ y : Fin m → Fin N → Fin d,
            ∫⁻ r : R, signMeasure N d {u | r ∈ sliceEvent u y} ∂ν
            ∂(rowSampleMeasure m N d) := by
      calc
        (rowSampleMeasure m N d) goodY * ((1 : ℝ≥0∞) / 2)
            = ∫⁻ y : Fin m → Fin N → Fin d,
                goodY.indicator (fun _ ↦ (1 : ℝ≥0∞) / 2) y ∂(rowSampleMeasure m N d) := by
          rw [lintegral_indicator (MeasurableSet.of_discrete), lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
        _ ≤ ∫⁻ y : Fin m → Fin N → Fin d,
              ∫⁻ r : R, signMeasure N d {u | r ∈ sliceEvent u y} ∂ν
              ∂(rowSampleMeasure m N d) := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ goodY
          · rw [Set.indicator_of_mem hy]
            calc
              (1 : ℝ≥0∞) / 2 = ∫⁻ _ : R, (1 : ℝ≥0∞) / 2 ∂ν := by
                rw [lintegral_const, measure_univ, mul_one]
              _ ≤ ∫⁻ r : R, signMeasure N d {u | r ∈ sliceEvent u y} ∂ν :=
                lintegral_mono fun r ↦ hcond_u y hy r
          · rw [Set.indicator_of_notMem hy]
            exact zero_le
    have hccp_enn : (2 : ℝ≥0∞) / 3 ≤ (rowSampleMeasure m N d) goodY := by
      have hr := hccp hN hd hdn hm
      have hne_top : (rowSampleMeasure m N d) goodY ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top]
      calc
        (2 : ℝ≥0∞) / 3 = ENNReal.ofReal ((2 : ℝ) / 3) := by
          norm_num [ENNReal.ofReal_div_of_pos]
        _ ≤ ENNReal.ofReal ((rowSampleMeasure m N d).real goodY) :=
          ENNReal.ofReal_le_ofReal hr
    rw [hprod_eval, htonelli]
    calc
      (1 : ℝ≥0∞) / 3 = ((2 : ℝ≥0∞) / 3) * ((1 : ℝ≥0∞) / 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          show (2 : ℝ≥0∞) * 3⁻¹ * (1 * 2⁻¹) = (2 * 2⁻¹) * 3⁻¹ by ring,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (rowSampleMeasure m N d) goodY * ((1 : ℝ≥0∞) / 2) := by gcongr
      _ ≤ _ := hlow_y
  rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hthird : ENNReal.ofReal ((1 : ℝ) / 3) = (1 : ℝ≥0∞) / 3 := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hthird]
  exact ENNReal.toReal_mono (measure_ne_top _ _) henn

/-- Minimax lower bound (`theorem:main-result`, lower bound): there exist absolute constants
`n₀ : ℕ` and `C > 0` (`n₀ = 78`, `C = 1 / 8`) such that whenever `1 ≤ N`, `2 ≤ d`, `n₀ ≤ d * N`,
and `m < C * d * log (d * N)`, for every randomized estimator `(R, ν, est)` there exists a rank-1
nonzero-entry tensor `U` with `∀ idx, |U idx| ≤ ρ` on which the estimator suffers Frobenius error
at least `ρ * √(d^(N - 1))` with probability at least `1 / 3`. -/
theorem lower_bound_minimax :
    ∃ n₀ : ℕ, ∃ C > (0 : ℝ),
      ∀ {N d m : ℕ} {ρ : ℝ} {R : Type*} [MeasurableSpace R] (ν : Measure R)
        [IsProbabilityMeasure ν]
        (est : R → (Fin m → (Fin N → Fin d) × ℝ) → (Fin N → Fin d) → ℝ),
        (∀ (y : Fin m → Fin N → Fin d) (v : Fin m → ℝ) (idx : Fin N → Fin d),
          Measurable fun r ↦ est r (fun t ↦ (y t, v t)) idx) →
        1 ≤ N → 2 ≤ d → n₀ ≤ d * N → 0 < ρ →
        (m : ℝ) < C * d * Real.log (d * N) →
        ∃ U : (Fin N → Fin d) → ℝ,
          IsRankOne U ∧ HasNonzeroEntries U ∧ (∀ idx, |U idx| ≤ ρ) ∧
            (1 : ℝ) / 3 ≤
              ((rowSampleMeasure m N d).prod ν).real
                {p : (Fin m → Fin N → Fin d) × R |
                  ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
                    Matrix.frobeniusNorm (est p.2 (fun t ↦ (p.1 t, U (p.1 t))) - U)} := by
  obtain ⟨n₀, C, hC, hdist⟩ := lower_bound_distributional
  refine ⟨n₀, C, hC, fun {N d m ρ R} _ ν _ est hest hN hd hdn hρ hm ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hN_pos : 0 < N := by omega
  have : IsProbabilityMeasure (signMeasure N d) := isProbabilityMeasure_signMeasure N d
  have : IsProbabilityMeasure (rowSampleMeasure m N d) :=
    isProbabilityMeasure_rowSampleMeasure m N d hd_pos
  have hjoint := hdist ν est hest hN hd hdn hρ hm
  let g : (Fin N → Fin d → Bool) → ℝ := fun u ↦
    ((rowSampleMeasure m N d).prod ν).real
      {p : (Fin m → Fin N → Fin d) × R |
        ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
          Matrix.frobeniusNorm (est p.2 (fun t ↦ (p.1 t, signTensor ρ u (p.1 t))) -
            signTensor ρ u)}
  have hex_u : ∃ u : Fin N → Fin d → Bool, (1 : ℝ) / 3 ≤ g u := by
    by_contra! hall
    have hint_g : Integrable g (signMeasure N d) := .of_finite
    have hlt_int : ∫ u, g u ∂(signMeasure N d) < (1 : ℝ) / 3 := by
      have hint_c : Integrable (fun _ : Fin N → Fin d → Bool ↦ (1 : ℝ) / 3) (signMeasure N d) :=
        .of_finite
      have hc : (1 : ℝ) / 3 = ∫ _ : Fin N → Fin d → Bool, (1 : ℝ) / 3 ∂(signMeasure N d) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hc, integral_fintype hint_g, integral_fintype hint_c]
      refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨fun _ _ ↦ true, Finset.mem_univ _, ?_⟩
      · simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hall u).le ENNReal.toReal_nonneg
      · simp only [smul_eq_mul]
        refine mul_lt_mul_of_pos_left (hall _) ?_
        rw [Measure.real, signMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat]
        positivity
    have heq_int :
        ((signMeasure N d).prod ((rowSampleMeasure m N d).prod ν)).real
          {p : (Fin N → Fin d → Bool) × (Fin m → Fin N → Fin d) × R |
            ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
              Matrix.frobeniusNorm
                (est p.2.2 (fun t ↦ (p.2.1 t, signTensor ρ p.1 (p.2.1 t))) -
                  signTensor ρ p.1)} =
          ∫ u, g u ∂(signMeasure N d) := by
      let badEvent : Set ((Fin N → Fin d → Bool) × (Fin m → Fin N → Fin d) × R) :=
        {p | ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
          Matrix.frobeniusNorm
            (est p.2.2 (fun t ↦ (p.2.1 t, signTensor ρ p.1 (p.2.1 t))) - signTensor ρ p.1)}
      have hm_bad : MeasurableSet badEvent := by
        have heq : badEvent =
            ⋃ u : Fin N → Fin d → Bool, ⋃ y : Fin m → Fin N → Fin d,
              {u} ×ˢ ({y} ×ˢ {r : R | ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
                Matrix.frobeniusNorm
                  (est r (fun t ↦ (y t, signTensor ρ u (y t))) - signTensor ρ u)}) := by
          ext ⟨u, y, r⟩; simp [badEvent]
        rw [heq]
        refine MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun y ↦ ?_
        refine (MeasurableSet.singleton u).prod ((MeasurableSet.singleton y).prod ?_)
        have hm_norm : Measurable fun r : R ↦
            Matrix.frobeniusNorm
              (est r (fun t ↦ (y t, signTensor ρ u (y t))) - signTensor ρ u) := by
          have hinner : Measurable fun r : R ↦
              ∑ idx : Fin N → Fin d,
                (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx) *
                  (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx) := by
            refine Finset.measurable_sum Finset.univ fun idx _ ↦ ?_
            have hi := hest y (fun t ↦ signTensor ρ u (y t)) idx
            exact (hi.sub_const _).mul (hi.sub_const _)
          have hfn : (fun r : R ↦
              Matrix.frobeniusNorm
                (est r (fun t ↦ (y t, signTensor ρ u (y t))) - signTensor ρ u)) =
              fun r ↦ Real.sqrt (∑ idx : Fin N → Fin d,
                (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx) *
                  (est r (fun t ↦ (y t, signTensor ρ u (y t))) idx - signTensor ρ u idx)) := by
            ext r; rw [Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def]; rfl
          rw [hfn]; exact hinner.sqrt
        exact measurableSet_le measurable_const hm_norm
      rw [Measure.real, Measure.prod_apply hm_bad, lintegral_fintype, ENNReal.toReal_sum
        (fun u _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      rw [integral_fintype hint_g]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm, smul_eq_mul]
      rfl
    linarith
  obtain ⟨u, hu⟩ := hex_u
  exact ⟨signTensor ρ u, isRankOne_signTensor hN_pos ρ u, hasNonzeroEntries_signTensor hρ.ne' u,
    fun idx ↦ by rw [abs_signTensor_apply, abs_of_pos hρ], hu⟩

end TensorLowerBound

/-! ### 5. Compiling Counterexamples for `d = 1` and Lower-Bound Proof Steps -/

section Counterexamples

/-- Counterexample for the `d = 1` omission in `lemma:parallel_ccp` (`arXiv:2408.05431v1`,
lines 746–753): for any `n₀ : ℕ` and `C > 0`, taking `d = 1`, sufficiently large `N` with
`1 * N ≥ n₀` and `1 < C * 1 * log (1 * N)`, a single draw (`m = 1`) collects the sole ball in every
urn deterministically, leaving `0` probability of a missed ball. -/
theorem erratum_parallel_ccp_d_one_counterexample (n₀ : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ N m : ℕ, 1 ≤ N ∧ n₀ ≤ 1 * N ∧ (m : ℝ) < C * 1 * Real.log (1 * N) ∧
      (rowSampleMeasure m N 1).real {y | 0 < totalUnseen y} = 0 := by
  let k : ℕ := Nat.ceil (Real.exp (2 / C)) + 2
  let N : ℕ := max n₀ k
  refine ⟨N, 1, by omega, by omega, ?_, ?_⟩
  · have hN_real : Real.exp (2 / C) < (N : ℝ) := by
      have hk : Real.exp (2 / C) < k := by
        have hceil := Nat.le_ceil (Real.exp (2 / C))
        have hk_gt : (Nat.ceil (Real.exp (2 / C)) : ℝ) < k := by
          dsimp [k]; push_cast; linarith
        linarith
      exact lt_of_lt_of_le hk (by exact_mod_cast le_max_right n₀ k)
    have hlog : 2 / C < Real.log (1 * N : ℝ) := by
      rw [one_mul, ← Real.exp_lt_exp, Real.exp_log (by positivity)]
      exact hN_real
    have hmul : 2 < C * 1 * Real.log (1 * N : ℝ) := by
      calc
        2 = C * (2 / C) := by field_simp
        _ < C * Real.log (1 * N : ℝ) := mul_lt_mul_of_pos_left hlog hC
        _ = C * 1 * Real.log (1 * N : ℝ) := by ring
    push_cast
    linarith
  · have hempty : {y : Fin 1 → Fin N → Fin 1 | 0 < totalUnseen y} = ∅ := by
      ext y
      simp [totalUnseen_fin_one y]
    simp [hempty]

/-- Counterexample for the intermediate lower-bound estimate `(1 - 1/d)^t ≥ (dN)^(-β)` at
`arXiv:2408.05431v1`, line 851: for `d = 2, N = 39, t = 2, β = 1/4`, the assumption
`t ≤ β * d * log (d * N)` holds while `(1 - 1/d)^t < (d * N) ^ (-β)`. -/
theorem erratum_lower_bound_step_d_two_counterexample :
    (2 : ℝ) ≤ (1 / 4 : ℝ) * 2 * Real.log ((2 : ℝ) * 39) ∧
      (1 - 1 / (2 : ℝ)) ^ 2 < ((2 : ℝ) * 39) ^ (-(1 / 4 : ℝ)) := by
  constructor
  · have hexp : Real.exp 4 < (2 : ℝ) * 39 := by
      have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < (2 : ℝ) * 39 := by norm_num
    have h4 : 4 < Real.log ((2 : ℝ) * 39) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      exact hexp
    calc
      (2 : ℝ) = (1 / 4 : ℝ) * 2 * 4 := by norm_num
      _ ≤ (1 / 4 : ℝ) * 2 * Real.log ((2 : ℝ) * 39) := by gcongr
  · have hlhs : (1 - 1 / (2 : ℝ)) ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hlhs]
    have h78 : (2 : ℝ) * 39 < (4 : ℝ) ^ (4 : ℕ) := by norm_num
    have hrpow : ((4 : ℝ) ^ (-(1 : ℝ))) < ((2 : ℝ) * 39) ^ (-(1 / 4 : ℝ)) := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) * 39 := by norm_num
      have h14 : ((4 : ℝ) ^ (4 : ℕ)) ^ (-(1 / 4 : ℝ)) < ((2 : ℝ) * 39) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_lt_rpow_of_neg hpos1 h78 (by norm_num)
      have hsimp : ((4 : ℝ) ^ (4 : ℕ)) ^ (-(1 / 4 : ℝ)) = (4 : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [hsimp] at h14
    have hfour : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by norm_num
    rwa [hfour] at hrpow

/-- Counterexample for the missing exponent on `ρ` in the squared Frobenius inequality
`‖Û - U‖_F^2 ≥ ρ d^(N-1)` (`arXiv:2408.05431v1`, line 780): for `ρ = 1/4, d = 2, N = 2`,
`U = signTensor (1/4) (fun _ _ ↦ true)`, and `Û = 0`, we have `‖Û - U‖_F^2 = 1/4 < 1/2 =
ρ * d^(N - 1)`. -/
theorem erratum_lower_bound_frob_sq_counterexample :
    let U : (Fin 2 → Fin 2) → ℝ := signTensor (1 / 4) fun _ _ ↦ true
    IsRankOne U ∧ HasNonzeroEntries U ∧ (∀ idx, |U idx| ≤ 1 / 4) ∧
      Matrix.frobeniusNorm (0 - U) ^ 2 < (1 / 4 : ℝ) * (2 : ℝ) ^ (2 - 1) := by
  intro U
  refine ⟨isRankOne_signTensor (by omega) _ _, hasNonzeroEntries_signTensor (by norm_num) _,
    fun idx ↦ by rw [abs_signTensor_apply]; norm_num, ?_⟩
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  have hsum : (∑ idx : Fin 2 → Fin 2, (0 - U) idx * (0 - U) idx) = (1 / 4 : ℝ) := by
    have hpt : ∀ idx : Fin 2 → Fin 2, (0 - U) idx * (0 - U) idx = 1 / 16 := fun idx ↦ by
      have : U idx = 1 / 4 := by
        dsimp [U]
        simp
      rw [Pi.sub_apply, Pi.zero_apply, this]
      norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  rw [hsum]
  norm_num

end Counterexamples

end Papers.arxiv_2408_05431
