module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Martingale Maximal Bound and Generalized Hölder Inequality

This module formalizes the discrete-time martingale maximal tail inequality
(`lem:martingale-bound` in `Appendix/App-Discrete-Stoch.tex`) together with the generalized
Hölder inequality for nonnegative finite sums (`Appendix/App-Discrete-Stoch.tex:35-38`), under
standard Lean axioms:

- `rpow_sum_mul_le_holder_gen`, `rpow_sum_mul_le_holder`, `rpow_sum_sq_mul_sq_le_holder`:
  generalized Hölder inequalities for nonnegative finite sums with real exponents.
- `shiftedFiltration`, `martingale_sum_Icc`, `integrable_quadraticVariation_rpow_of_sub`:
  1-based to 0-based filtration alignment and $L^{q/2}$ integrability of optional quadratic
  variation from increment $L^q$ bounds.
- `martingale_maximal_bound_partialSups`, `martingale_maximal_bound`,
  `martingale_maximal_bound_sum`: maximal tail probability bounds combining Markov's inequality,
  discrete upper Burkholder–Davis–Gundy (`MeasureTheory.discreteBdgConst`), and generalized
  Hölder.
-/

namespace Papers.arxiv_2412_20365

open Filter MeasureTheory
open scoped BigOperators

public section

/-! ## Generalized Hölder Inequality for Nonnegative Finite Sums -/

section HolderInequalities

/-- Generalized Hölder inequality (`Appendix/App-Discrete-Stoch.tex:36`): for nonnegative
`a k, b k` on `s`, exponent `ρ > 1`, and `lam < 1`,
`(∑ k ∈ s, a k * b k) ^ ρ ≤ (∑ k ∈ s, a k ^ (lam * ρ / (ρ - 1))) ^ (ρ - 1) *
∑ k ∈ s, a k ^ ((1 - lam) * ρ) * b k ^ ρ`. -/
theorem rpow_sum_mul_le_holder_gen {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k)
    {ρ lam : ℝ} (hρ : 1 < ρ) (hlam1 : lam < 1) :
    (∑ k ∈ s, a k * b k) ^ ρ ≤
      (∑ k ∈ s, a k ^ (lam * ρ / (ρ - 1))) ^ (ρ - 1) *
        ∑ k ∈ s, a k ^ ((1 - lam) * ρ) * b k ^ ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ.ne'
  have hpq : (ρ / (ρ - 1)).HolderConjugate ρ := (Real.HolderConjugate.conjExponent hρ).symm
  let f : ι → ℝ := fun k ↦ a k ^ lam
  let g : ι → ℝ := fun k ↦ a k ^ (1 - lam) * b k
  have hf_nn : ∀ k ∈ s, 0 ≤ f k := fun k hk ↦ Real.rpow_nonneg (ha k hk) lam
  have hg_nn : ∀ k ∈ s, 0 ≤ g k := fun k hk ↦
    mul_nonneg (Real.rpow_nonneg (ha k hk) (1 - lam)) (hb k hk)
  have hfg_eq : ∑ k ∈ s, a k * b k = ∑ k ∈ s, f k * g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases eq_or_lt_of_le (ha k hk) with hk0 | hkpos
    · have h1ml : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
      simp only [f, g, ← hk0, Real.zero_rpow h1ml, mul_zero, zero_mul]
    · simp only [f, g, ← mul_assoc, ← Real.rpow_add hkpos, add_sub_cancel, Real.rpow_one]
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hf_nn hg_nn
  have hA_eq : ∑ k ∈ s, f k ^ (ρ / (ρ - 1)) = ∑ k ∈ s, a k ^ (lam * ρ / (ρ - 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [f, ← Real.rpow_mul (ha k hk), mul_div_assoc]
  have hB_eq : ∑ k ∈ s, g k ^ ρ = ∑ k ∈ s, a k ^ ((1 - lam) * ρ) * b k ^ ρ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [g, Real.mul_rpow (Real.rpow_nonneg (ha k hk) (1 - lam)) (hb k hk),
      ← Real.rpow_mul (ha k hk)]
  have hA_nn : 0 ≤ ∑ k ∈ s, a k ^ (lam * ρ / (ρ - 1)) :=
    Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (ha k hk) _
  have hB_nn : 0 ≤ ∑ k ∈ s, a k ^ ((1 - lam) * ρ) * b k ^ ρ :=
    Finset.sum_nonneg fun k hk ↦
      mul_nonneg (Real.rpow_nonneg (ha k hk) _) (Real.rpow_nonneg (hb k hk) _)
  rw [← hfg_eq, hA_eq, hB_eq] at hholder
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) (hb k hk)) hholder hρ0.le
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
    ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn]
  have hexp1 : 1 / (ρ / (ρ - 1)) * ρ = ρ - 1 := by
    field_simp [hρ0.ne', hρ1]
  have hexp2 : 1 / ρ * ρ = 1 := by
    field_simp [hρ0.ne']
  rw [hexp1, hexp2, Real.rpow_one]

/-- Specialized generalized Hölder inequality for `q > 2` with `ρ = q / 2` and
`lam = 1 / 2 - 1 / q` (`Appendix/App-Discrete-Stoch.tex:35-38`). -/
theorem rpow_sum_mul_le_holder {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) {q : ℝ} (hq : 2 < q) :
    (∑ k ∈ s, a k * b k) ^ (q / 2) ≤
      (∑ k ∈ s, a k ^ ((1 / 2 : ℝ))) ^ (q / 2 - 1) *
        ∑ k ∈ s, a k ^ ((q + 2) / 4) * b k ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hq2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hρ : 1 < q / 2 := by linarith
  have hlam1 : 1 / 2 - 1 / q < 1 := by
    have hpos : 0 < 1 / q := one_div_pos.mpr hq0
    linarith
  have hgen := rpow_sum_mul_le_holder_gen s ha hb hρ hlam1
  have hexp1 : (1 / 2 - 1 / q) * (q / 2) / (q / 2 - 1) = (1 / 2 : ℝ) := by
    field_simp [hq0.ne', hq2]
  have hexp2 : (1 - (1 / 2 - 1 / q)) * (q / 2) = (q + 2) / 4 := by
    field_simp [hq0.ne']
    ring
  simpa only [hexp1, hexp2] using hgen

/-- Generalized Hölder inequality in the step-size / noise form used in `lem:martingale-bound`:
for `0 ≤ γ k` and `0 ≤ x k` on `s` and `q > 2`,
`(∑ k ∈ s, γ k ^ 2 * x k ^ 2) ^ (q / 2) ≤
(∑ k ∈ s, γ k) ^ (q / 2 - 1) * ∑ k ∈ s, γ k ^ (q / 2 + 1) * x k ^ q`. -/
theorem rpow_sum_sq_mul_sq_le_holder {ι : Type*} (s : Finset ι) {γ x : ι → ℝ}
    (hγ : ∀ k ∈ s, 0 ≤ γ k) (hx : ∀ k ∈ s, 0 ≤ x k) {q : ℝ} (hq : 2 < q) :
    (∑ k ∈ s, γ k ^ 2 * x k ^ 2) ^ (q / 2) ≤
      (∑ k ∈ s, γ k) ^ (q / 2 - 1) * ∑ k ∈ s, γ k ^ (q / 2 + 1) * x k ^ q := by
  have h := rpow_sum_mul_le_holder s (a := fun k ↦ γ k ^ 2) (b := fun k ↦ x k ^ 2)
    (fun k _ ↦ sq_nonneg (γ k)) (fun k _ ↦ sq_nonneg (x k)) hq
  have h1 : ∀ k ∈ s, (γ k ^ 2) ^ ((1 / 2 : ℝ)) = γ k := fun k hk ↦ by
    rw [← Real.rpow_natCast (γ k) 2, ← Real.rpow_mul (hγ k hk)]
    norm_num
  have h2 : ∀ k ∈ s, (γ k ^ 2) ^ ((q + 2) / 4) = γ k ^ (q / 2 + 1) := fun k hk ↦ by
    rw [← Real.rpow_natCast (γ k) 2, ← Real.rpow_mul (hγ k hk)]
    congr 1
    push_cast
    ring
  have h3 : ∀ k ∈ s, (x k ^ 2) ^ (q / 2) = x k ^ q := fun k hk ↦ by
    rw [← Real.rpow_natCast (x k) 2, ← Real.rpow_mul (hx k hk)]
    congr 1
    push_cast
    ring
  refine h.trans_eq ?_
  rw [Finset.sum_congr rfl h1]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h2 k hk, h3 k hk]

end HolderInequalities

/-! ## Filtration Alignment, Quadratic Variation Integrability, and Maximal Bound -/

section MartingaleBound

/-- Shifted filtration `k ↦ ℱ (k + 1)` aligning 1-based martingale-difference sums
`M n = ∑ k ∈ Finset.Icc 1 n, γ k * ξ k` (`M 0 = 0`) with 0-indexed `MeasureTheory.Martingale`. -/
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij 1)
  le' k := ℱ.le (k + 1)

/-- Pointwise evaluation formula for `shiftedFiltration`. -/
@[simp, grind =]
theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    shiftedFiltration ℱ k = ℱ (k + 1) :=
  by rfl

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- On a finite measure space, $L^q$-integrability for `1 ≤ q` implies $L^1$-integrability. -/
theorem integrable_of_integrable_abs_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ q) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf_int).mono' hf_meas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  rcases le_or_gt |f ω| 1 with hle | hgt
  · linarith [Real.rpow_nonneg (abs_nonneg (f ω)) q]
  · have hpow : |f ω| ≤ |f ω| ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hq
    linarith

/-- A 1-based sum `M n ω = ∑ k ∈ Finset.Icc 1 n, γ k * ξ k ω` of `ℱ (k + 1)`-measurable
increments with `μ[ξ k | ℱ k] =ᵐ[μ] 0` (`k ≥ 1`) is a `Martingale` for `shiftedFiltration ℱ`. -/
theorem martingale_sum_Icc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} (γ : ℕ → ℝ) (ξ : ℕ → Ω → ℝ)
    (hξ_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k ≥ 1, Integrable (ξ k) μ)
    (hξ_ce : ∀ k ≥ 1, μ[ξ k | ℱ k] =ᵐ[μ] 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.Icc 1 n, γ k * ξ k ω) (shiftedFiltration ℱ) μ := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    let : MeasurableSpace Ω := shiftedFiltration ℱ n
    refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact ((hξ_meas k hk1).const_mul (γ k)).mono (ℱ.mono (Nat.add_le_add_right hkn 1))
  · intro n
    refine integrable_finset_sum_fun (Finset.Icc 1 n) fun k hk ↦ ?_
    exact (hξ_int k (Finset.mem_Icc.mp hk).1).const_mul (γ k)
  · intro i
    have hsub :
        (fun ω ↦ ∑ k ∈ Finset.Icc 1 (i + 1), γ k * ξ k ω) -
          (fun ω ↦ ∑ k ∈ Finset.Icc 1 i, γ k * ξ k ω) =
          γ (i + 1) • ξ (i + 1) := by
      ext ω
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : i + 1 ∉ Finset.Icc 1 i := by
        simp only [Finset.mem_Icc, not_and, not_le]
        omega
      rw [hIcc, Finset.sum_insert hnot, add_sub_cancel_right]
    rw [hsub, shiftedFiltration_apply]
    refine (condExp_smul (γ (i + 1)) (ξ (i + 1)) (ℱ (i + 1))).trans ?_
    filter_upwards [hξ_ce (i + 1) (Nat.succ_pos i)] with ω hω
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hω, mul_zero]

private lemma quadraticVariation_eq_sum_Icc {Ω : Type*}
    (M : ℕ → Ω → ℝ) {γ : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} (n : ℕ)
    (hdiff : ∀ k < n, ∀ ω, M (k + 1) ω - M k ω = γ (k + 1) * ξ (k + 1) ω) (ω : Ω) :
    quadraticVariation M n ω = ∑ k ∈ Finset.Icc 1 n, γ k ^ 2 * |ξ k ω| ^ 2 := by
  rw [quadraticVariation_def]
  have hrange :
      ∑ k ∈ Finset.range n, ‖M (k + 1) ω - M k ω‖ ^ 2 =
        ∑ k ∈ Finset.range n, γ (k + 1) ^ 2 * |ξ (k + 1) ω| ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hdiff k (Finset.mem_range.mp hk) ω, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
  rw [hrange]
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Integrability of `quadraticVariation M n ω ^ (q / 2)` from `L^q` integrability of the
normalized increments `ξ k` (`k ∈ Finset.Icc 1 n`), proved via `rpow_sum_sq_mul_sq_le_holder`. -/
theorem integrable_quadraticVariation_rpow_of_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    {γ : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} {q : ℝ} (hq : 2 < q) (n : ℕ)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 ≤ γ k)
    (hdiff : ∀ k < n, ∀ ω, M (k + 1) ω - M k ω = γ (k + 1) * ξ (k + 1) ω)
    (hξ_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ |ξ k ω| ^ q) μ) :
    Integrable (fun ω ↦ quadraticVariation M n ω ^ (q / 2)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ quadraticVariation M n ω ^ (q / 2)) μ :=
    (((hM.quadraticVariation n).mono (ℱ.le n)).measurable.pow_const (q / 2)).aestronglyMeasurable
  let g : Ω → ℝ := fun ω ↦
    (∑ k ∈ Finset.Icc 1 n, γ k) ^ (q / 2 - 1) *
      ∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * |ξ k ω| ^ q
  have hg_int : Integrable g μ := by
    refine Integrable.const_mul ?_ _
    exact integrable_finset_sum_fun (Finset.Icc 1 n) fun k hk ↦ (hξ_int k hk).const_mul _
  refine hg_int.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg M n ω) _),
    quadraticVariation_eq_sum_Icc M n hdiff ω]
  exact rpow_sum_sq_mul_sq_le_holder (Finset.Icc 1 n) hγ (fun k _ ↦ abs_nonneg (ξ k ω)) hq

/-- Expected `q/2`-moment bound on the optional quadratic variation `[M]_n`. -/
theorem integral_quadraticVariation_rpow_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    {γ σ : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} {q : ℝ} (hq : 2 < q) (n : ℕ)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 ≤ γ k)
    (hdiff : ∀ k < n, ∀ ω, M (k + 1) ω - M k ω = γ (k + 1) * ξ (k + 1) ω)
    (hξ_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ |ξ k ω| ^ q) μ)
    (hξ_bound : ∀ k ∈ Finset.Icc 1 n, ∫ ω, |ξ k ω| ^ q ∂μ ≤ σ k ^ q) :
    ∫ ω, quadraticVariation M n ω ^ (q / 2) ∂μ ≤
      (∑ k ∈ Finset.Icc 1 n, γ k) ^ (q / 2 - 1) *
        ∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q := by
  have hq_int := integrable_quadraticVariation_rpow_of_sub hM hq n hγ hdiff hξ_int
  have hsum_int :
      Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * |ξ k ω| ^ q) μ :=
    integrable_finset_sum_fun (Finset.Icc 1 n) fun k hk ↦ (hξ_int k hk).const_mul _
  have hg_int :
      Integrable (fun ω ↦ (∑ k ∈ Finset.Icc 1 n, γ k) ^ (q / 2 - 1) *
        ∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * |ξ k ω| ^ q) μ :=
    hsum_int.const_mul _
  have hmono := integral_mono hq_int hg_int fun ω ↦ by
    rw [quadraticVariation_eq_sum_Icc M n hdiff ω]
    exact rpow_sum_sq_mul_sq_le_holder (Finset.Icc 1 n) hγ (fun k _ ↦ abs_nonneg (ξ k ω)) hq
  refine hmono.trans ?_
  rw [integral_const_mul, integral_finset_sum_fun _ fun k hk ↦ (hξ_int k hk).const_mul _]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Finset.sum_nonneg hγ) _)
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hξ_bound k hk) (Real.rpow_nonneg (hγ k hk) _)

private lemma stronglyMeasurable_partialSups_abs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (n : ℕ) :
    StronglyMeasurable[ℱ n] (partialSups (fun k ω ↦ |M k ω|) n) := by
  let : MeasurableSpace Ω := ℱ n
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j hj ↦
    (continuous_abs.comp_stronglyMeasurable (hM j)).mono (ℱ.mono (Finset.mem_Iic.mp hj))

private lemma integrable_partialSups_abs_rpow_of_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (hM0 : M 0 =ᵐ[μ] 0)
    {q : ℝ} (hq : 0 < q) (n : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M n ω ^ (q / 2)) μ) :
    Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q) μ :=
    (((stronglyMeasurable_partialSups_abs hM n).mono (ℱ.le n)).measurable.pow_const
      q).aestronglyMeasurable
  refine (hquad.const_mul ((n : ℝ) ^ q)).mono' hmeas ?_
  filter_upwards [hM0] with ω hω0
  have hU_nn : 0 ≤ partialSups (fun k ω' ↦ |M k ω'|) n ω :=
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le n) ω)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hU_nn q)]
  have hU_le : partialSups (fun k ω' ↦ |M k ω'|) n ω ≤
      (n : ℝ) * Real.sqrt (quadraticVariation M n ω) := by
    rw [Pi.partialSups_apply]
    refine partialSups_le _ _ _ fun k hk ↦ ?_
    have htele : M k ω = ∑ j ∈ Finset.range k, (M (j + 1) ω - M j ω) := by
      have h := Finset.sum_range_sub (fun j ↦ M j ω) k
      have h0 : M 0 ω = 0 := hω0
      simpa only [h0, sub_zero] using h.symm
    have hsum_le : |M k ω| ≤ ∑ j ∈ Finset.range k, |M (j + 1) ω - M j ω| := by
      rw [htele]
      exact Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ j ∈ Finset.range k, |M (j + 1) ω - M j ω| ≤
        Real.sqrt (quadraticVariation M n ω) := fun j hj ↦ by
      have hj_n : j ∈ Finset.range n :=
        Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hk)
      have hsq : (M (j + 1) ω - M j ω) ^ 2 ≤ quadraticVariation M n ω := by
        rw [quadraticVariation_def]
        simpa only [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
          (f := fun i ↦ ‖M (i + 1) ω - M i ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hj_n
      exact Real.abs_le_sqrt hsq
    calc |M k ω| ≤ ∑ j ∈ Finset.range k, |M (j + 1) ω - M j ω| := hsum_le
      _ ≤ ∑ _j ∈ Finset.range k, Real.sqrt (quadraticVariation M n ω) :=
        Finset.sum_le_sum hterm_le
      _ = (k : ℝ) * Real.sqrt (quadraticVariation M n ω) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.sqrt (quadraticVariation M n ω) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Real.sqrt_nonneg _)
  have hpow := Real.rpow_le_rpow hU_nn hU_le hq.le
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (quadraticVariation_nonneg M n ω), show (1 / 2 : ℝ) * q = q / 2 by ring]

/-- For a process with `M 0 ω = 0` and `1 ≤ n`, the running maximum on `[0, n]` coincides with
the maximum over `[1, n]`. -/
theorem partialSups_abs_eq_sup'_Icc {Ω : Type*} (M : ℕ → Ω → ℝ) {ω : Ω}
    (hM0 : M 0 ω = 0) {n : ℕ} (hn : 1 ≤ n) :
    partialSups (fun k ω' ↦ |M k ω'|) n ω =
      Finset.sup' (Finset.Icc 1 n) (Finset.nonempty_Icc.mpr hn) fun k ↦ |M k ω| := by
  rw [Pi.partialSups_apply, partialSups_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [hM0, abs_zero]
      exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |M j ω|)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    · exact Finset.le_sup' (fun j ↦ |M j ω|)
        (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, Finset.mem_Iic.mp hk⟩)
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    exact Finset.le_sup' (fun j ↦ |M j ω|) (Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2)

/-- Martingale maximal tail bound (`lem:martingale-bound` in `Appendix/App-Discrete-Stoch.tex`)
expressed in terms of `partialSups (fun k ω' ↦ |M k ω'|) n`. -/
theorem martingale_maximal_bound_partialSups
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {γ σ : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} {q μ_exp c : ℝ}
    (hq : 2 < q) (hc : 0 < c) (n : ℕ)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 ≤ γ k)
    (hS : 0 < ∑ k ∈ Finset.Icc 1 n, γ k)
    (hdiff : ∀ k < n, ∀ ω, M (k + 1) ω - M k ω = γ (k + 1) * ξ (k + 1) ω)
    (hξ_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ |ξ k ω| ^ q) μ)
    (hξ_bound : ∀ k ∈ Finset.Icc 1 n, ∫ ω, |ξ k ω| ^ q ∂μ ≤ σ k ^ q) :
    μ.real {ω | c * (∑ k ∈ Finset.Icc 1 n, γ k) ^ μ_exp <
        partialSups (fun k ω' ↦ |M k ω'|) n ω} ≤
      (MeasureTheory.discreteBdgConst q / c ^ q) *
        (∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) /
          (∑ k ∈ Finset.Icc 1 n, γ k) ^ (1 + q * (μ_exp - 1 / 2)) := by
  set S : ℝ := ∑ k ∈ Finset.Icc 1 n, γ k
  set t : ℝ := c * S ^ μ_exp
  have hq0 : 0 < q := by linarith
  have ht_pos : 0 < t := mul_pos hc (Real.rpow_pos_of_pos hS μ_exp)
  have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  have hquad_int : Integrable (fun ω ↦ quadraticVariation M n ω ^ (q / 2)) μ :=
    integrable_quadraticVariation_rpow_of_sub hM.stronglyAdapted hq n hγ hdiff hξ_int
  have hU_int : Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q) μ :=
    integrable_partialSups_abs_rpow_of_sub hM.stronglyAdapted hM0 hq0 n hquad_int
  have hU_nn : 0 ≤ᵐ[μ] fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q :=
    .of_forall fun ω ↦ Real.rpow_nonneg
      ((abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le n) ω)) q
  have hsub : {ω | t < partialSups (fun k ω' ↦ |M k ω'|) n ω} ⊆
      {ω | t ^ q ≤ partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q} := fun ω hω ↦
    Real.rpow_le_rpow ht_pos.le (le_of_lt hω) hq0.le
  have hmarkov : t ^ q * μ.real {ω | t < partialSups (fun k ω' ↦ |M k ω'|) n ω} ≤
      ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q ∂μ := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) htq_pos.le).trans ?_
    exact mul_meas_ge_le_integral_of_nonneg hU_nn hU_int (t ^ q)
  have hprob_le : μ.real {ω | t < partialSups (fun k ω' ↦ |M k ω'|) n ω} ≤
      (∫ ω, partialSups (fun k ω' ↦ |M k ω'|) n ω ^ q ∂μ) / t ^ q :=
    (le_div_iff₀' htq_pos).mpr hmarkov
  have hbdg := MeasureTheory.Martingale.integral_partialSups_abs_rpow_le_quadraticVariation hM hM0
    (by linarith : 1 ≤ q) n hquad_int
  have hqv := integral_quadraticVariation_rpow_le hM.stronglyAdapted hq n hγ hdiff hξ_int hξ_bound
  have hcomb : μ.real {ω | t < partialSups (fun k ω' ↦ |M k ω'|) n ω} ≤
      (MeasureTheory.discreteBdgConst q * (S ^ (q / 2 - 1) *
        ∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q)) / t ^ q := by
    refine hprob_le.trans (div_le_div_of_nonneg_right ?_ htq_pos.le)
    exact hbdg.trans (mul_le_mul_of_nonneg_left hqv (MeasureTheory.discreteBdgConst_pos q).le)
  refine hcomb.trans_eq ?_
  have htq_eq : t ^ q = c ^ q * S ^ (μ_exp * q) := by
    simp only [t, Real.mul_rpow hc.le (Real.rpow_nonneg hS.le μ_exp), ← Real.rpow_mul hS.le]
  have hS_pow : S ^ (q / 2 - 1) / S ^ (μ_exp * q) =
      (S ^ (1 + q * (μ_exp - 1 / 2)))⁻¹ := by
    rw [← Real.rpow_sub hS, show (q / 2 - 1) - μ_exp * q = -(1 + q * (μ_exp - 1 / 2)) by ring,
      Real.rpow_neg hS.le]
  rw [htq_eq]
  calc MeasureTheory.discreteBdgConst q * (S ^ (q / 2 - 1) *
        ∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) / (c ^ q * S ^ (μ_exp * q))
      = (MeasureTheory.discreteBdgConst q / c ^ q) *
          (∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) *
          (S ^ (q / 2 - 1) / S ^ (μ_exp * q)) := by ring
    _ = (MeasureTheory.discreteBdgConst q / c ^ q) *
          (∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) *
          (S ^ (1 + q * (μ_exp - 1 / 2)))⁻¹ := by rw [hS_pow]
    _ = (MeasureTheory.discreteBdgConst q / c ^ q) *
          (∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) /
          S ^ (1 + q * (μ_exp - 1 / 2)) := by simp only [div_eq_mul_inv]

/-- Martingale maximal tail bound (`lem:martingale-bound` in `Appendix/App-Discrete-Stoch.tex`)
over the 1-based horizon `1 ≤ k ≤ n`. -/
theorem martingale_maximal_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {γ σ : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} {q μ_exp c : ℝ}
    (hq : 2 < q) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 ≤ γ k)
    (hS : 0 < ∑ k ∈ Finset.Icc 1 n, γ k)
    (hdiff : ∀ k < n, ∀ ω, M (k + 1) ω - M k ω = γ (k + 1) * ξ (k + 1) ω)
    (hξ_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ |ξ k ω| ^ q) μ)
    (hξ_bound : ∀ k ∈ Finset.Icc 1 n, ∫ ω, |ξ k ω| ^ q ∂μ ≤ σ k ^ q) :
    μ.real {ω | c * (∑ k ∈ Finset.Icc 1 n, γ k) ^ μ_exp <
        Finset.sup' (Finset.Icc 1 n) (Finset.nonempty_Icc.mpr hn) fun k ↦ |M k ω|} ≤
      (MeasureTheory.discreteBdgConst q / c ^ q) *
        (∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) /
          (∑ k ∈ Finset.Icc 1 n, γ k) ^ (1 + q * (μ_exp - 1 / 2)) := by
  have hsub :
      {ω | c * (∑ k ∈ Finset.Icc 1 n, γ k) ^ μ_exp <
          Finset.sup' (Finset.Icc 1 n) (Finset.nonempty_Icc.mpr hn) fun k ↦ |M k ω|} ⊆
        {ω | c * (∑ k ∈ Finset.Icc 1 n, γ k) ^ μ_exp <
          partialSups (fun k ω' ↦ |M k ω'|) n ω} := by
    intro ω hω
    have hle :
        Finset.sup' (Finset.Icc 1 n) (Finset.nonempty_Icc.mpr hn) (fun k ↦ |M k ω|) ≤
          partialSups (fun k ω' ↦ |M k ω'|) n ω := by
      rw [Pi.partialSups_apply]
      exact Finset.sup'_le _ _ fun k hk ↦
        le_partialSups_of_le (fun j ↦ |M j ω|) (Finset.mem_Icc.mp hk).2
    exact lt_of_lt_of_le hω hle
  exact (measureReal_mono hsub).trans
    (martingale_maximal_bound_partialSups hM hM0 hq hc n hγ hS hdiff hξ_int hξ_bound)

/-- Direct 1-based `lem:martingale-bound` corollary for `M n ω = ∑ k ∈ Finset.Icc 1 n, γ k * ξ k ω`
when `ξ k` (`k ≥ 1`) is `ℱ (k + 1)`-measurable with `μ[ξ k | ℱ k] =ᵐ[μ] 0` and `L^q` bounded. -/
theorem martingale_maximal_bound_sum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {γ σ : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} {q μ_exp c : ℝ}
    (hq : 2 < q) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n)
    (hγ : ∀ k ∈ Finset.Icc 1 n, 0 ≤ γ k)
    (hS : 0 < ∑ k ∈ Finset.Icc 1 n, γ k)
    (hξ_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_ce : ∀ k ≥ 1, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_qint : ∀ k ≥ 1, Integrable (fun ω ↦ |ξ k ω| ^ q) μ)
    (hξ_bound : ∀ k ∈ Finset.Icc 1 n, ∫ ω, |ξ k ω| ^ q ∂μ ≤ σ k ^ q) :
    μ.real {ω | c * (∑ k ∈ Finset.Icc 1 n, γ k) ^ μ_exp <
        Finset.sup' (Finset.Icc 1 n) (Finset.nonempty_Icc.mpr hn)
          fun k ↦ |∑ j ∈ Finset.Icc 1 k, γ j * ξ j ω|} ≤
      (MeasureTheory.discreteBdgConst q / c ^ q) *
        (∑ k ∈ Finset.Icc 1 n, γ k ^ (q / 2 + 1) * σ k ^ q) /
          (∑ k ∈ Finset.Icc 1 n, γ k) ^ (1 + q * (μ_exp - 1 / 2)) := by
  have hξ_l1 : ∀ k ≥ 1, Integrable (ξ k) μ := fun k hk ↦
    integrable_of_integrable_abs_rpow (by linarith)
      ((hξ_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable (hξ_qint k hk)
  have hM : Martingale (fun m ω ↦ ∑ k ∈ Finset.Icc 1 m, γ k * ξ k ω)
      (shiftedFiltration ℱ) μ :=
    martingale_sum_Icc γ ξ hξ_meas hξ_l1 hξ_ce
  have hM0 : (fun ω ↦ ∑ k ∈ Finset.Icc 1 0, γ k * ξ k ω) =ᵐ[μ] 0 :=
    .of_forall fun ω ↦ by simp
  have hdiff : ∀ k < n, ∀ ω,
      (∑ j ∈ Finset.Icc 1 (k + 1), γ j * ξ j ω) - (∑ j ∈ Finset.Icc 1 k, γ j * ξ j ω) =
        γ (k + 1) * ξ (k + 1) ω := by
    intro k _ ω
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    rw [hIcc, Finset.sum_insert hnot, add_sub_cancel_right]
  exact martingale_maximal_bound hM hM0 hq hc n hn hγ hS hdiff
    (fun k hk ↦ hξ_qint k (Finset.mem_Icc.mp hk).1) hξ_bound

end MartingaleBound

end

end Papers.arxiv_2412_20365
