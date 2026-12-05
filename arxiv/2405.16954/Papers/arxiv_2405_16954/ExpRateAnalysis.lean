module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.RateAnalysis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exponential-Clock Convergence Rates (`arXiv:2405.16954`)

This module formalizes Part `(b)` of Theorem `thm:convergence-rate` from Junwen Qiu, Bohao Ma, and
Andre Milzarek, *Convergence of SGD with momentum in the nonconvex setting: A time window-based
analysis*, `arXiv:2405.16954` (2024): for step sizes satisfying
`∑ α_k = ∞` and `∑ α_k^2 (Δ_k^q exp(r Δ_k))^2 < ∞` (`r > 0`, arbitrary `q : ℝ`), and at any
limit point `x^*` where `θ = 1 / 2` and `r < C^2 / 400`, we obtain
`‖x^k - x^*‖ = O((Δ_k^q exp(r Δ_k))⁻¹)` and
`max |f(x^k) - f(x^*)| ‖∇f(x^k)‖^2 = O(((Δ_k^q exp(r Δ_k))^2)⁻¹)`.

To cover both `q ≥ 0` (from the statement of `thm:convergence-rate` `(b)`) and `q < 0` (used in the
proof and in `coro:local-rate` `(b)`), we define the eventually matching monotone weight
`clampedExpWeight q r x₀ x = (max x x₀)^q * exp(r * max x x₀)`.

## Main declarations

* `Papers.arxiv_2405_16954.clampedExpWeight`: positive monotone proxy weight agreeing with
  `x^q * exp(r * x)` on `[x₀, ∞)`.
* `Papers.arxiv_2405_16954.isAdmissibleStepSize_clampedExp`,
  `Papers.arxiv_2405_16954.errorEvent_clampedExp_eq`: admissibility and error-event coincidence
  for exponential-clock weights.
* `Papers.arxiv_2405_16954.convergence_rate_exp_pathwise`,
  `Papers.arxiv_2405_16954.convergence_rate_exp`: pathwise and measurable event forms of Part
  `(b)` of `thm:convergence-rate`.

## Source correspondence

* `\label{thm:convergence-rate}` (b) (`sgdm.tex`, lines 850–856,
  1627–1663): `convergence_rate_exp_pathwise`, `convergence_rate_exp`.

## Formalization Notes

* `sgdm.tex` line 850 states `g(x) = x^p exp(rx)` (`p ≥ 0`) while line 1627 writes
  `g(x) = exp(rx) / x^p` (`p ≥ 0`). Formalizing arbitrary `q : ℝ` covers both; for `q > 0`, the
  step from the homogeneous decay `(1 - C_λ)^{k - t + 1}` to `g(Δ_{γ_k})^{-2}` uses the strict
  margin `C_λ - 2 r T > 0` (`r < C^2 / 400`).
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section ClampedExpWeight

/-- Monotone exponential-clock weight `(max x x₀)^q * exp(r * max x x₀)` coinciding with
`x^q * exp(r * x)` for `x ≥ x₀`. -/
def clampedExpWeight (q r x₀ x : ℝ) : ℝ :=
  max x x₀ ^ q * Real.exp (r * max x x₀)

lemma clampedExpWeight_def (q r x₀ x : ℝ) :
    clampedExpWeight q r x₀ x = max x x₀ ^ q * Real.exp (r * max x x₀) := by
  rfl

lemma clampedExpWeight_of_le {q r x₀ x : ℝ} (hx : x₀ ≤ x) :
    clampedExpWeight q r x₀ x = x ^ q * Real.exp (r * x) := by
  simp [clampedExpWeight_def, max_eq_left hx]

lemma clampedExpWeight_pos {q r x₀ : ℝ} (hx₀ : 0 < x₀) (x : ℝ) :
    0 < clampedExpWeight q r x₀ x := by
  rw [clampedExpWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hx₀ (le_max_right x x₀)) q)
    (Real.exp_pos _)

private lemma monotoneOn_rpow_mul_exp_Ici {q r x₀ : ℝ} (hx₀ : 0 < x₀) (hr : 0 ≤ r)
    (hqr : 0 ≤ q + r * x₀) :
    MonotoneOn (fun x : ℝ ↦ x ^ q * Real.exp (r * x)) (Set.Ici x₀) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q * Real.exp (r * x)) (Set.Icc a b) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hx₀ (ha.trans hx.1)
      exact (ContinuousAt.rpow_const continuousAt_id (Or.inl hx_pos.ne')).mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun t : ℝ ↦ t ^ q * Real.exp (r * t))
          (q * x ^ (q - 1) * Real.exp (r * x) + x ^ q * (Real.exp (r * x) * r)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hx₀ (ha.trans hx.1.le)
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (p := q) (Or.inl hx_pos.ne')
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (Real.exp (r * x) * r) x := by
        simpa using ((hasDerivAt_id x).const_mul r).exp
      exact h1.fun_mul h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ t ^ q * Real.exp (r * t))
      (fun x ↦ q * x ^ (q - 1) * Real.exp (r * x) + x ^ q * (Real.exp (r * x) * r))
      hlt hcont hderiv
    have hc_pos : 0 < c := lt_of_lt_of_le hx₀ (ha.trans hc.1.le)
    have hc_ge : x₀ ≤ c := ha.trans hc.1.le
    have hcq : c ^ q = c * c ^ (q - 1) := by
      have h1 : q = 1 + (q - 1) := by ring
      calc c ^ q = c ^ (1 + (q - 1)) := by rw [← h1]
        _ = c ^ (1 : ℝ) * c ^ (q - 1) := Real.rpow_add hc_pos _ _
        _ = c * c ^ (q - 1) := by rw [Real.rpow_one]
    have hderiv_nn :
        0 ≤ q * c ^ (q - 1) * Real.exp (r * c) + c ^ q * (Real.exp (r * c) * r) := by
      have hfact :
          q * c ^ (q - 1) * Real.exp (r * c) + c ^ q * (Real.exp (r * c) * r) =
            (c ^ (q - 1) * Real.exp (r * c)) * (q + r * c) := by
        rw [hcq]; ring
      rw [hfact]
      have hrc : 0 ≤ q + r * c := by nlinarith
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.exp_pos _).le) hrc
    have hdiff := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
    have hmul : 0 ≤ (q * c ^ (q - 1) * Real.exp (r * c) +
        c ^ q * (Real.exp (r * c) * r)) * (b - a) :=
      mul_nonneg hderiv_nn (sub_nonneg.mpr hlt.le)
    linarith

lemma monotone_clampedExpWeight {q r x₀ : ℝ} (hx₀ : 0 < x₀) (hr : 0 ≤ r)
    (hqr : 0 ≤ q + r * x₀) :
    Monotone (clampedExpWeight q r x₀) := by
  intro a b hab
  exact monotoneOn_rpow_mul_exp_Ici hx₀ hr hqr (le_max_right a x₀) (le_max_right b x₀)
    (max_le_max_right x₀ hab)

lemma eventually_timeClock_ge {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_ns : ¬ Summable α)
    (x₀ : ℝ) :
    ∃ K₀ ≥ (1 : ℕ), ∀ k ≥ K₀, x₀ ≤ timeClock α k := by
  have htop : Tendsto (timeClock α) atTop atTop :=
    tendsto_timeClock_atTop_of_not_summable (fun i hi ↦ (hα_pos i hi).le) hα_ns
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htop.eventually (eventually_ge_atTop x₀))
  exact ⟨max K 1, le_max_right K 1, fun k hk ↦ hK k ((le_max_left K 1).trans hk)⟩

lemma isAdmissibleStepSize_clampedExp {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k)
    (hα_anti : AntitoneOn α (Set.Ici 1)) (hα_ns : ¬ Summable α) {q r : ℝ} (hr : 0 < r)
    (hα_sum : Summable fun k : ℕ ↦
      α k ^ 2 * (timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2) :
    let x₀ := max 1 (-q / r)
    IsAdmissibleStepSize α (fun k ↦ clampedExpWeight q r x₀ (timeClock α k)) := by
  intro x₀
  have hx₀_ge1 : 1 ≤ x₀ := le_max_left 1 _
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
  have hqr : 0 ≤ q + r * x₀ := by
    have h1 : -q / r ≤ x₀ := le_max_right 1 _
    have h2 : -q ≤ r * x₀ := by
      have := mul_le_mul_of_nonneg_left h1 hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at this
    linarith
  have hmono := monotone_clampedExpWeight hx₀_pos hr.le hqr
  obtain ⟨K₀, _, hK₀⟩ := eventually_timeClock_ge hα_pos hα_ns x₀
  refine isAdmissibleStepSize_iff.mpr ⟨hα_pos, hα_anti, hα_ns, fun k _ ↦ ?_, ?_, ?_⟩
  · exact clampedExpWeight_pos hx₀_pos _
  · intro a _ b _ hab
    exact hmono (timeClock_mono (fun i hi ↦ (hα_pos i hi).le) hab)
  · rw [← summable_nat_add_iff K₀]
    have hshift := (summable_nat_add_iff K₀).mpr hα_sum
    refine hshift.congr fun k ↦ ?_
    rw [clampedExpWeight_of_le (hK₀ (k + K₀) (Nat.le_add_left K₀ k))]

lemma errorEvent_clampedExp_eq {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_ns : ¬ Summable α)
    (q r x₀ T : ℝ) (e : ℕ → Ω → E) :
    errorEvent α (fun k ↦ clampedExpWeight q r x₀ (timeClock α k)) T e =
      errorEvent α (fun k ↦ timeClock α k ^ q * Real.exp (r * timeClock α k)) T e := by
  obtain ⟨K₀, _, hK₀⟩ := eventually_timeClock_ge hα_pos hα_ns x₀
  ext ω
  simp only [mem_errorEvent_iff]
  conv_lhs => rw [← summable_nat_add_iff K₀]
  conv_rhs => rw [← summable_nat_add_iff K₀]
  refine summable_congr fun k ↦ ?_
  have hk_ge : K₀ ≤ windowIndex α T (k + K₀) :=
    (Nat.le_add_left K₀ k).trans (le_windowIndex α T (k + K₀))
  rw [clampedExpWeight_of_le (hK₀ _ hk_ge)]

lemma eventually_le_rpow_mul_exp {q r : ℝ} (hr : 0 < r) :
    ∃ M ≥ (1 : ℝ), ∀ x ≥ M, x ≤ x ^ q * Real.exp (r * x) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - q) r hr
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max M 1, le_max_right M 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_right M 1).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlt : x ^ (1 - q) * Real.exp (-r * x) ≤ 1 := (hM x ((le_max_left M 1).trans hx)).le
  have hexp_le : x ^ (1 - q) ≤ Real.exp (r * x) := by
    have hmul := mul_le_mul_of_nonneg_right hlt (Real.exp_pos (r * x)).le
    have heq : x ^ (1 - q) * Real.exp (-r * x) * Real.exp (r * x) = x ^ (1 - q) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [heq]
  have hxq : x = x ^ q * x ^ (1 - q) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ = x ^ (q + (1 - q)) := by congr 1; ring
      _ = x ^ q * x ^ (1 - q) := Real.rpow_add hx_pos q (1 - q)
  calc x = x ^ q * x ^ (1 - q) := hxq
    _ ≤ x ^ q * Real.exp (r * x) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hx_pos.le q)

lemma summable_sq_timeClock_one_of_exp {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k)
    (hα_ns : ¬ Summable α) {q r : ℝ} (hr : 0 < r)
    (hα_sum : Summable fun k : ℕ ↦
      α k ^ 2 * (timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2) :
    Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * (1 : ℝ)) := by
  obtain ⟨M, _, hM⟩ := eventually_le_rpow_mul_exp (q := q) hr
  obtain ⟨K₀, _, hK₀⟩ := eventually_timeClock_ge hα_pos hα_ns M
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) _))
    (fun k ↦ ?_) ((summable_nat_add_iff K₀).mpr hα_sum)
  have hclk_M : M ≤ timeClock α (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hclk_nn : 0 ≤ timeClock α (k + K₀) :=
    timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _
  have h1 := hM _ hclk_M
  have hsq : timeClock α (k + K₀) ^ 2 ≤
      (timeClock α (k + K₀) ^ q * Real.exp (r * timeClock α (k + K₀))) ^ 2 :=
    pow_le_pow_left₀ hclk_nn h1 2
  have hrp : timeClock α (k + K₀) ^ (2 * (1 : ℝ)) = timeClock α (k + K₀) ^ 2 := by
    norm_num
  rw [hrp]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

lemma errorEvent_exp_subset_rpow_one {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_ns : ¬ Summable α) {q r : ℝ} (hr : 0 < r)
    (T : ℝ) (e : ℕ → Ω → E) :
    errorEvent α (fun k ↦ timeClock α k ^ q * Real.exp (r * timeClock α k)) T e ⊆
      errorEvent α (fun k ↦ timeClock α k ^ (1 : ℝ)) T e := by
  obtain ⟨M, _, hM⟩ := eventually_le_rpow_mul_exp (q := q) hr
  obtain ⟨K₀, _, hK₀⟩ := eventually_timeClock_ge hα_pos hα_ns M
  intro ω hω
  rw [mem_errorEvent_iff] at hω ⊢
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_nat_add_iff K₀).mpr hω)
  have hclk_M : M ≤ timeClock α (windowIndex α T (k + K₀)) :=
    hK₀ _ ((Nat.le_add_left K₀ k).trans (le_windowIndex α T (k + K₀)))
  have hclk_nn : 0 ≤ timeClock α (windowIndex α T (k + K₀)) :=
    timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _
  have h1 := hM _ hclk_M
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hclk_nn h1 2) (sq_nonneg _)

end ClampedExpWeight

section ExpSeriesAndRecursion

private lemma summable_one_add_mul_rpow_mul_exp_neg {A s η : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hη : 0 < η) :
    Summable fun j : ℕ ↦ (1 + A * ((j : ℝ) + 1)) ^ s * Real.exp (-η * (j : ℝ)) := by
  let B : ℝ := max 1 A
  have hB_ge1 : 1 ≤ B := le_max_left 1 A
  let m : ℕ := Nat.ceil s
  have hm_ge : s ≤ (m : ℝ) := Nat.le_ceil s
  have hbase : Summable fun j : ℕ ↦ (2 * B) ^ m * ((j : ℝ) ^ m * Real.exp (-η * (j : ℝ))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul m hη).mul_left ((2 * B) ^ m)
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    ((summable_nat_add_iff 2).mpr hbase)
  let k : ℕ := j + 2
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hk_pos : (0 : ℝ) < k := by linarith
  have h1A_nn : 0 ≤ 1 + A * ((k : ℝ) + 1) := by positivity
  have h1A_le : 1 + A * ((k : ℝ) + 1) ≤ (2 * B) * (k : ℝ) := by
    have hA_B : A ≤ B := le_max_right 1 A
    calc 1 + A * ((k : ℝ) + 1) ≤ B + B * ((k : ℝ) + 1) :=
          add_le_add hB_ge1 (mul_le_mul_of_nonneg_right hA_B (by positivity))
      _ = B * ((k : ℝ) + 2) := by ring
      _ ≤ B * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (2 * B) * (k : ℝ) := by ring
  have hBk_ge1 : 1 ≤ (2 * B) * (k : ℝ) := by nlinarith
  calc (1 + A * ((k : ℝ) + 1)) ^ s * Real.exp (-η * (k : ℝ))
      ≤ ((2 * B) * (k : ℝ)) ^ s * Real.exp (-η * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1A_nn h1A_le hs) (Real.exp_pos _).le
    _ ≤ ((2 * B) * (k : ℝ)) ^ (m : ℝ) * Real.exp (-η * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hBk_ge1 hm_ge)
          (Real.exp_pos _).le
    _ = (2 * B) ^ m * ((k : ℝ) ^ m * Real.exp (-η * (k : ℝ))) := by
        rw [Real.rpow_natCast, mul_pow]; ring

private lemma rpow_ratio_le_abs {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hB : b / a ≤ B)
    (s : ℝ) :
    (b / a) ^ s ≤ B ^ |s| := by
  have hba_ge1 : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hB_ge1 : 1 ≤ B := hba_ge1.trans hB
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact Real.rpow_le_rpow (zero_le_one.trans hba_ge1) hB hs
  · rw [abs_of_nonpos hs]
    have hle1 : (b / a) ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hba_ge1 hs
    exact hle1.trans (Real.one_le_rpow hB_ge1 (neg_nonneg.mpr hs))

private lemma expWeight_ratio_le_of_le {q r a b B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hB : b / a ≤ B) :
    (a ^ q * Real.exp (r * a))⁻¹ ≤
      B ^ |q| * Real.exp (r * (b - a)) * (b ^ q * Real.exp (r * b))⁻¹ := by
  have hb : 0 < b := ha.trans_le hab
  have hap : 0 < a ^ q := Real.rpow_pos_of_pos ha q
  have hbp : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have hpow : a ^ (-q) ≤ B ^ |q| * b ^ (-q) := by
    have hdiv_eq : a ^ (-q) / b ^ (-q) = (b / a) ^ q := by
      rw [Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
      field_simp [hap.ne', hbp.ne']
    have h1 := rpow_ratio_le_abs ha hab hB q
    rw [← hdiv_eq] at h1
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hb (-q))).mp h1
  have hexp_eq : Real.exp (-r * a) = Real.exp (r * (b - a)) * Real.exp (-r * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrp_a : (a ^ q * Real.exp (r * a))⁻¹ = a ^ (-q) * Real.exp (-r * a) := by
    rw [mul_inv, Real.rpow_neg ha.le, ← Real.exp_neg, neg_mul]
  have hrp_b : (b ^ q * Real.exp (r * b))⁻¹ = b ^ (-q) * Real.exp (-r * b) := by
    rw [mul_inv, Real.rpow_neg hb.le, ← Real.exp_neg, neg_mul]
  rw [hrp_a, hrp_b, hexp_eq]
  calc a ^ (-q) * (Real.exp (r * (b - a)) * Real.exp (-r * b))
      ≤ (B ^ |q| * b ^ (-q)) * (Real.exp (r * (b - a)) * Real.exp (-r * b)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = B ^ |q| * Real.exp (r * (b - a)) * (b ^ (-q) * Real.exp (-r * b)) := by ring

private lemma linear_rec_le_sum {y w : ℕ → ℝ} {ρ D : ℝ} (hρ : 0 ≤ ρ) (t : ℕ)
    (hrec : ∀ k ≥ t, y (k + 1) ≤ ρ * y k + D * w k) :
    ∀ k ≥ t, y (k + 1) ≤ ρ ^ (k + 1 - t) * y t +
      D * ∑ i ∈ Finset.Ico t (k + 1), ρ ^ (k - i) * w i := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simpa [Nat.Ico_succ_singleton] using hrec t le_rfl
  | succ m hm ih =>
    have hstep := hrec (m + 1) (hm.trans (Nat.le_succ m))
    have hmul := mul_le_mul_of_nonneg_left ih hρ
    rw [Finset.sum_Ico_succ_top (by omega : t ≤ m + 1), Nat.sub_self, pow_zero, one_mul]
    have hpow : ρ * ρ ^ (m + 1 - t) = ρ ^ (m + 1 + 1 - t) := by
      rw [← pow_succ', show m + 1 - t + 1 = m + 1 + 1 - t by omega]
    have hsum : ρ * ∑ i ∈ Finset.Ico t (m + 1), ρ ^ (m - i) * w i =
        ∑ i ∈ Finset.Ico t (m + 1), ρ ^ (m + 1 - i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m + 1 := (Finset.mem_Ico.mp hi).2
      rw [← mul_assoc, ← pow_succ', show m - i + 1 = m + 1 - i by omega]
    calc y (m + 1 + 1)
        ≤ ρ * y (m + 1) + D * w (m + 1) := hstep
      _ ≤ ρ * (ρ ^ (m + 1 - t) * y t + D * ∑ i ∈ Finset.Ico t (m + 1), ρ ^ (m - i) * w i) +
            D * w (m + 1) := by linarith
      _ = (ρ * ρ ^ (m + 1 - t)) * y t +
            D * (ρ * ∑ i ∈ Finset.Ico t (m + 1), ρ ^ (m - i) * w i + w (m + 1)) := by ring
      _ = _ := by rw [hpow, hsum]

private lemma exp_rec_isBigO {α : ℕ → ℝ} (hα : IsBasicStepSize α) {T q r : ℝ} (hT0 : 0 < T)
    (hr : 0 < r) {y : ℕ → ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hy : ∀ k ≥ k₀, 0 ≤ y k)
    {C_lam D : ℝ} (hC_gt : 2 * r * T < C_lam) (hD : 0 ≤ D)
    (hrec : ∀ k ≥ k₀, y (k + 1) ≤ (1 - C_lam) * y k +
      D * ((timeClock α (windowIndex α T k) ^ q *
        Real.exp (r * timeClock α (windowIndex α T k))) ^ 2)⁻¹) :
    y =O[atTop] fun k : ℕ ↦ ((timeClock α (windowIndex α T k) ^ q *
      Real.exp (r * timeClock α (windowIndex α T k))) ^ 2)⁻¹ := by
  have hα_pos : ∀ j ≥ 1, 0 < α j := fun j hj ↦ hα.pos hj
  let v : ℕ → ℝ := fun k ↦
    (timeClock α (windowIndex α T k) ^ q * Real.exp (r * timeClock α (windowIndex α T k)))⁻¹
  have hv_nn : ∀ j : ℕ, 0 ≤ v j := fun j ↦
    inv_nonneg.mpr (mul_nonneg
      (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) q)
      (Real.exp_pos _).le)
  let w : ℕ → ℝ := fun k ↦ v k ^ 2
  have hw_eq : ∀ k, ((timeClock α (windowIndex α T k) ^ q *
      Real.exp (r * timeClock α (windowIndex α T k))) ^ 2)⁻¹ = w k := fun k ↦ by
    dsimp only [w, v]; rw [inv_pow]
  simp_rw [hw_eq] at hrec ⊢
  obtain ⟨K_δ, hK_δ1, hK_δ⟩ := timeScale_windowIndex_mem_Icc hα_pos hα.tendsto_zero
    hα.not_summable hT0 (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨K_α, hK_α⟩ := eventually_atTop.mp (hα.tendsto_zero.eventually (gt_mem_nhds hT0))
  obtain ⟨K_lin, _, c₁, hc₁, c₂, hc₂, hlin⟩ := timeClock_windowIndex_linear_bounds hα hT0
  obtain ⟨K_one, _, hK_one⟩ := eventually_timeClock_ge hα_pos hα.not_summable 1
  let t : ℕ := max k₀ (max K_δ (max K_α (max K_lin K_one)))
  have ht_k₀ : k₀ ≤ t := le_max_left _ _
  have ht_δ : K_δ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_α : K_α ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht_lin : K_lin ≤ t := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have ht_one : K_one ≤ t := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have ht1 : 1 ≤ t := hk₀.trans ht_k₀
  have hclk_t_pos : 0 < timeClock α (windowIndex α T t) :=
    timeClock_pos hα_pos (ht1.trans (le_windowIndex α T t))
  have hstep_le_2T : ∀ {i k : ℕ}, t ≤ i → i ≤ k →
      timeClock α (windowIndex α T k) - timeClock α (windowIndex α T i) ≤
        T * (k - i : ℕ) + T := by
    intro i k hi hik
    have hi_δ : K_δ ≤ i := ht_δ.trans hi
    have hsub := timeClock_windowIndex_sub_le hα_pos hK_δ1 (fun j hj ↦ (hK_δ j hj).2) hi_δ hik
    have hk_α : K_α ≤ windowIndex α T k := (ht_α.trans (hi.trans hik)).trans (le_windowIndex α T k)
    have hα_le : α (windowIndex α T k) ≤ T := (hK_α _ hk_α).le
    linarith
  have hstep_w_succ : ∀ k ≥ t,
      w k ≤ ((1 + 2 * T / c₁) ^ (2 * |q|) * Real.exp (4 * r * T)) * w (k + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := ht1.trans hk
    have hclk_k_pos : 0 < timeClock α (windowIndex α T k) :=
      timeClock_pos hα_pos (hk1.trans (le_windowIndex α T k))
    have hclk_k1_ge : timeClock α (windowIndex α T k) ≤ timeClock α (windowIndex α T (k + 1)) :=
      timeClock_mono (fun i hi ↦ (hα_pos i hi).le)
        ((windowIndex_strictMono α T).monotone (Nat.le_succ k))
    have hsub :
        timeClock α (windowIndex α T (k + 1)) - timeClock α (windowIndex α T k) ≤ 2 * T := by
      have h1 := hstep_le_2T hk (Nat.le_succ k)
      have hsub1 : (k + 1 - k : ℕ) = 1 := by omega
      rw [hsub1, Nat.cast_one, mul_one] at h1
      linarith
    have hlin_k : c₁ * (k : ℝ) ≤ timeClock α (windowIndex α T k) :=
      (hlin k (ht_lin.trans hk)).1
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hdiv_le : timeClock α (windowIndex α T (k + 1)) / timeClock α (windowIndex α T k) ≤
        1 + 2 * T / c₁ := by
      rw [div_le_iff₀ hclk_k_pos]
      have h1 : 2 * T ≤ (2 * T / c₁) * timeClock α (windowIndex α T k) := by
        calc 2 * T = (2 * T / c₁) * (c₁ * 1) := by field_simp [hc₁.ne']
          _ ≤ (2 * T / c₁) * (c₁ * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1k hc₁.le) (by positivity)
          _ ≤ (2 * T / c₁) * timeClock α (windowIndex α T k) :=
              mul_le_mul_of_nonneg_left hlin_k (by positivity)
      linarith
    have hv_le := expWeight_ratio_le_of_le (q := q) (r := r) hclk_k_pos hclk_k1_ge hdiv_le
    have hexp_mono : Real.exp (r * (timeClock α (windowIndex α T (k + 1)) -
        timeClock α (windowIndex α T k))) ≤ Real.exp (2 * r * T) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hsub hr.le])
    have hv_k_nn : 0 ≤ v k := hv_nn k
    have hv_k1_nn : 0 ≤ v (k + 1) := hv_nn (k + 1)
    have hv_bound : v k ≤ (1 + 2 * T / c₁) ^ |q| * Real.exp (2 * r * T) * v (k + 1) :=
      hv_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_mono (Real.rpow_nonneg (by positivity) _)) hv_k1_nn)
    have hsq := pow_le_pow_left₀ hv_k_nn hv_bound 2
    have hpow_eq : ((1 + 2 * T / c₁) ^ |q| * Real.exp (2 * r * T)) ^ 2 =
        (1 + 2 * T / c₁) ^ (2 * |q|) * Real.exp (4 * r * T) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + 2 * T / c₁) ^ |q|) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm |q| 2,
        sq, ← Real.exp_add, show 2 * r * T + 2 * r * T = 4 * r * T by ring]
    simpa only [w, mul_pow, hpow_eq] using hsq
  by_cases hC1 : 1 ≤ C_lam
  · let M_tr : ℝ := (1 + 2 * T / c₁) ^ (2 * |q|) * Real.exp (4 * r * T)
    refine Asymptotics.isBigO_iff.mpr ⟨D * M_tr, ?_⟩
    filter_upwards [eventually_ge_atTop (t + 1)] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hkt : t ≤ k := by omega
    have hstep := hrec k (ht_k₀.trans hkt)
    have hneg : (1 - C_lam) * y k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy k (ht_k₀.trans hkt))
    have hy_nn : 0 ≤ y (k + 1) := hy (k + 1) ((ht_k₀.trans hkt).trans (Nat.le_succ k))
    have hw_nn : 0 ≤ w (k + 1) := sq_nonneg _
    rw [Real.norm_of_nonneg hy_nn, Real.norm_of_nonneg hw_nn]
    calc y (k + 1) ≤ D * w k := by linarith
      _ ≤ D * (M_tr * w (k + 1)) := mul_le_mul_of_nonneg_left (hstep_w_succ k hkt) hD
      _ = D * M_tr * w (k + 1) := by ring
  · have hC_lt : C_lam < 1 := not_le.mp hC1
    let ρ : ℝ := 1 - C_lam
    have hρ_pos : 0 < ρ := sub_pos.mpr hC_lt
    let η : ℝ := C_lam - 2 * r * T
    have hη_pos : 0 < η := sub_pos.mpr hC_gt
    have hρ_exp : ρ ≤ Real.exp (-(2 * r * T + η)) := by
      have heq : -(2 * r * T + η) = -C_lam := by dsimp [η]; ring
      rw [heq]
      linarith [Real.add_one_le_exp (-C_lam)]
    let A : ℝ := T / timeClock α (windowIndex α T t)
    have hA_nn : 0 ≤ A := div_nonneg hT0.le hclk_t_pos.le
    have hsum_j : Summable fun j : ℕ ↦
        (1 + A * ((j : ℝ) + 1)) ^ (2 * |q|) * Real.exp (-η * (j : ℝ)) :=
      summable_one_add_mul_rpow_mul_exp_neg hA_nn (by positivity) hη_pos
    let S_sum : ℝ := ∑' j : ℕ, (1 + A * ((j : ℝ) + 1)) ^ (2 * |q|) * Real.exp (-η * (j : ℝ))
    have hS_nn : 0 ≤ S_sum := tsum_nonneg fun _ ↦ by positivity
    let M_tr : ℝ := (1 + 2 * T / c₁) ^ (2 * |q|) * Real.exp (4 * r * T)
    have hM_tr_nn : 0 ≤ M_tr := by positivity
    have h_hom_lim : Tendsto (fun k : ℕ ↦
        (c₂ * (k : ℝ)) ^ (2 * |q|) * Real.exp (-η * (k : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * |q|) η hη_pos).comp
        tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul (c₂ ^ (2 * |q|))
      rw [mul_zero] at h2
      refine h2.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.mul_rpow hc₂.le (Nat.cast_nonneg k), mul_assoc]
    obtain ⟨K_hom, hK_hom⟩ := eventually_atTop.mp (h_hom_lim.eventually (gt_mem_nhds one_pos))
    let C_hom : ℝ := Real.exp (2 * r * timeClock α (windowIndex α T t) + η * (t : ℝ)) * y t
    have hC_hom_nn : 0 ≤ C_hom := mul_nonneg (Real.exp_pos _).le (hy t ht_k₀)
    let C_y : ℝ := (C_hom + D * Real.exp (2 * r * T) * S_sum) * M_tr
    refine Asymptotics.isBigO_iff.mpr ⟨C_y, ?_⟩
    filter_upwards [eventually_ge_atTop (max (t + 1) (K_hom + 1))] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hkt : t ≤ k := by omega
    have hk_hom : K_hom ≤ k := by omega
    have hk1 : 1 ≤ k := ht1.trans hkt
    have hclk_k_pos : 0 < timeClock α (windowIndex α T k) :=
      timeClock_pos hα_pos (hk1.trans (le_windowIndex α T k))
    have hclk_k_ge1 : 1 ≤ timeClock α (windowIndex α T k) :=
      hK_one _ ((ht_one.trans hkt).trans (le_windowIndex α T k))
    have hrec_t : y (k + 1) ≤ ρ ^ (k + 1 - t) * y t +
        D * ∑ i ∈ Finset.Ico t (k + 1), ρ ^ (k - i) * w i :=
      linear_rec_le_sum hρ_pos.le t (fun j hj ↦ hrec j (ht_k₀.trans hj)) k hkt
    have hterm1 : ρ ^ (k + 1 - t) * y t ≤ C_hom * w k := by
      have hpow_exp : ρ ^ (k + 1 - t) ≤
          Real.exp (-(2 * r * T + η) * ((k + 1 - t : ℕ) : ℝ)) := by
        calc ρ ^ (k + 1 - t) ≤ (Real.exp (-(2 * r * T + η))) ^ (k + 1 - t) :=
              pow_le_pow_left₀ hρ_pos.le hρ_exp _
          _ = Real.exp (-(2 * r * T + η) * ((k + 1 - t : ℕ) : ℝ)) := by
              rw [← Real.exp_nat_mul]; ring_nf
      have hsub_t : timeClock α (windowIndex α T k) - timeClock α (windowIndex α T t) ≤
          T * ((k + 1 - t : ℕ) : ℝ) := by
        have h1 := hstep_le_2T le_rfl hkt
        have hcast : ((k - t : ℕ) : ℝ) + 1 = ((k + 1 - t : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - t + 1 = k + 1 - t)
        nlinarith
      have hexp1 : Real.exp (-2 * r * T * ((k + 1 - t : ℕ) : ℝ)) ≤
          Real.exp (2 * r * timeClock α (windowIndex α T t)) *
            Real.exp (-2 * r * timeClock α (windowIndex α T k)) := by
        have harg : -2 * r * T * ((k + 1 - t : ℕ) : ℝ) ≤
            2 * r * timeClock α (windowIndex α T t) +
              (-2 * r * timeClock α (windowIndex α T k)) := by
          nlinarith [hr]
        calc Real.exp (-2 * r * T * ((k + 1 - t : ℕ) : ℝ))
            ≤ Real.exp (2 * r * timeClock α (windowIndex α T t) +
                (-2 * r * timeClock α (windowIndex α T k))) := Real.exp_le_exp.mpr harg
          _ = _ := Real.exp_add _ _
      have hexp2 : Real.exp (-η * ((k + 1 - t : ℕ) : ℝ)) ≤
          Real.exp (η * (t : ℝ)) * Real.exp (-η * (k : ℝ)) := by
        have hcast : (k : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) + (t : ℝ) := by
          have : k ≤ (k + 1 - t) + t := by omega
          exact_mod_cast this
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hη_pos])
      have hclk_k_le : timeClock α (windowIndex α T k) ≤ c₂ * (k : ℝ) := by
        have h1 : timeClock α (windowIndex α T k) ≤ timeClock α (windowIndex α T (k + 1)) :=
          timeClock_mono (fun i hi ↦ (hα_pos i hi).le)
            ((windowIndex_strictMono α T).monotone (Nat.le_succ k))
        exact h1.trans (hlin k (ht_lin.trans hkt)).2
      have hpoly_exp : Real.exp (-η * (k : ℝ)) ≤ timeClock α (windowIndex α T k) ^ (-2 * q) := by
        have hhom_le : (c₂ * (k : ℝ)) ^ (2 * |q|) * Real.exp (-η * (k : ℝ)) ≤ 1 :=
          (hK_hom k hk_hom).le
        have hck_ge1 : 1 ≤ c₂ * (k : ℝ) := hclk_k_ge1.trans hclk_k_le
        have hclk_pow : timeClock α (windowIndex α T k) ^ (2 * q) ≤ (c₂ * (k : ℝ)) ^ (2 * |q|) := by
          rcases le_total 0 q with hq | hq
          · rw [abs_of_nonneg hq]
            exact Real.rpow_le_rpow hclk_k_pos.le hclk_k_le (by linarith)
          · rw [abs_of_nonpos hq]
            have hle1 : timeClock α (windowIndex α T k) ^ (2 * q) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hclk_k_ge1 (by linarith)
            exact hle1.trans (Real.one_le_rpow hck_ge1 (by linarith))
        have hpow_exp1 : timeClock α (windowIndex α T k) ^ (2 * q) * Real.exp (-η * (k : ℝ)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hclk_pow (Real.exp_pos _).le).trans hhom_le
        have hpos_pow : 0 < timeClock α (windowIndex α T k) ^ (2 * q) :=
          Real.rpow_pos_of_pos hclk_k_pos _
        rw [show (-2 : ℝ) * q = -(2 * q) by ring, Real.rpow_neg hclk_k_pos.le, ← one_div]
        have hmul_comm :
            Real.exp (-η * (k : ℝ)) * timeClock α (windowIndex α T k) ^ (2 * q) ≤ 1 := by
          linarith [mul_comm (timeClock α (windowIndex α T k) ^ (2 * q)) (Real.exp (-η * (k : ℝ)))]
        exact (le_div_iff₀ hpos_pow).mpr hmul_comm
      have hw_eq_k : w k = timeClock α (windowIndex α T k) ^ (-2 * q) *
          Real.exp (-2 * r * timeClock α (windowIndex α T k)) := by
        dsimp [w, v]
        rw [inv_pow, mul_pow, mul_inv, ← Real.rpow_natCast (_ ^ q) 2,
          ← Real.rpow_mul hclk_k_pos.le, Nat.cast_ofNat, mul_comm q 2,
          ← Real.rpow_neg hclk_k_pos.le, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1
        · rw [show (-2 : ℝ) * q = -(2 * q) by ring]
        · congr 1; push_cast; ring
      have hcomb_exp : Real.exp (-(2 * r * T + η) * ((k + 1 - t : ℕ) : ℝ)) ≤
          Real.exp (2 * r * timeClock α (windowIndex α T t) + η * (t : ℝ)) * w k := by
        have hsplit : -(2 * r * T + η) * ((k + 1 - t : ℕ) : ℝ) =
            -2 * r * T * ((k + 1 - t : ℕ) : ℝ) + (-η * ((k + 1 - t : ℕ) : ℝ)) := by ring
        rw [hsplit, Real.exp_add]
        calc Real.exp (-2 * r * T * ((k + 1 - t : ℕ) : ℝ)) *
              Real.exp (-η * ((k + 1 - t : ℕ) : ℝ))
            ≤ (Real.exp (2 * r * timeClock α (windowIndex α T t)) *
                  Real.exp (-2 * r * timeClock α (windowIndex α T k))) *
                (Real.exp (η * (t : ℝ)) * Real.exp (-η * (k : ℝ))) :=
              mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (by positivity)
          _ = Real.exp (2 * r * timeClock α (windowIndex α T t) + η * (t : ℝ)) *
                (Real.exp (-η * (k : ℝ)) *
                  Real.exp (-2 * r * timeClock α (windowIndex α T k))) := by
              rw [Real.exp_add]; ring
          _ ≤ Real.exp (2 * r * timeClock α (windowIndex α T t) + η * (t : ℝ)) *
                (timeClock α (windowIndex α T k) ^ (-2 * q) *
                  Real.exp (-2 * r * timeClock α (windowIndex α T k))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = Real.exp (2 * r * timeClock α (windowIndex α T t) + η * (t : ℝ)) * w k := by
              rw [← hw_eq_k]
      calc ρ ^ (k + 1 - t) * y t
          ≤ Real.exp (-(2 * r * T + η) * ((k + 1 - t : ℕ) : ℝ)) * y t :=
            mul_le_mul_of_nonneg_right hpow_exp (hy t ht_k₀)
        _ ≤ (Real.exp (2 * r * timeClock α (windowIndex α T t) + η * (t : ℝ)) * w k) * y t :=
            mul_le_mul_of_nonneg_right hcomb_exp (hy t ht_k₀)
        _ = C_hom * w k := by dsimp [C_hom]; ring
    have hterm2 : ∑ i ∈ Finset.Ico t (k + 1), ρ ^ (k - i) * w i ≤
        Real.exp (2 * r * T) * S_sum * w k := by
      let F : ℕ → ℝ := fun j ↦ (1 + A * ((j : ℝ) + 1)) ^ (2 * |q|) * Real.exp (-η * (j : ℝ))
      have hterm_i : ∀ i ∈ Finset.Ico t (k + 1),
          ρ ^ (k - i) * w i ≤ Real.exp (2 * r * T) * w k * F (k - i) := by
        intro i hi
        have hti : t ≤ i := (Finset.mem_Ico.mp hi).1
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
        have hi1 : 1 ≤ i := ht1.trans hti
        have hclk_i_pos : 0 < timeClock α (windowIndex α T i) :=
          timeClock_pos hα_pos (hi1.trans (le_windowIndex α T i))
        have hclk_ti : timeClock α (windowIndex α T t) ≤ timeClock α (windowIndex α T i) :=
          timeClock_mono (fun j hj ↦ (hα_pos j hj).le) ((windowIndex_strictMono α T).monotone hti)
        have hclk_ik : timeClock α (windowIndex α T i) ≤ timeClock α (windowIndex α T k) :=
          timeClock_mono (fun j hj ↦ (hα_pos j hj).le) ((windowIndex_strictMono α T).monotone hik)
        have hsub_ik : timeClock α (windowIndex α T k) - timeClock α (windowIndex α T i) ≤
            T * ((k - i : ℕ) : ℝ) + T := hstep_le_2T hti hik
        have hdiv_ik : timeClock α (windowIndex α T k) / timeClock α (windowIndex α T i) ≤
            1 + A * (((k - i : ℕ) : ℝ) + 1) := by
          rw [div_le_iff₀ hclk_i_pos]
          have h1 : T * (((k - i : ℕ) : ℝ) + 1) ≤
              (A * (((k - i : ℕ) : ℝ) + 1)) * timeClock α (windowIndex α T i) := by
            calc T * (((k - i : ℕ) : ℝ) + 1)
                = (A * (((k - i : ℕ) : ℝ) + 1)) * timeClock α (windowIndex α T t) := by
                  dsimp [A]; field_simp [hclk_t_pos.ne']
              _ ≤ (A * (((k - i : ℕ) : ℝ) + 1)) * timeClock α (windowIndex α T i) :=
                  mul_le_mul_of_nonneg_left hclk_ti (by positivity)
          linarith
        have hv_i := expWeight_ratio_le_of_le (q := q) (r := r) hclk_i_pos hclk_ik hdiv_ik
        have hw_i : w i ≤ (1 + A * (((k - i : ℕ) : ℝ) + 1)) ^ (2 * |q|) *
            Real.exp (2 * r * (timeClock α (windowIndex α T k) -
              timeClock α (windowIndex α T i))) * w k := by
          have hv_i_nn : 0 ≤ v i := hv_nn i
          have hsq := pow_le_pow_left₀ hv_i_nn hv_i 2
          have hpow1 : ((1 + A * (((k - i : ℕ) : ℝ) + 1)) ^ |q|) ^ 2 =
              (1 + A * (((k - i : ℕ) : ℝ) + 1)) ^ (2 * |q|) := by
            rw [← Real.rpow_natCast (_ ^ |q|) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
              mul_comm |q| 2]
          have hpow2 : Real.exp (r * (timeClock α (windowIndex α T k) -
              timeClock α (windowIndex α T i))) ^ 2 =
              Real.exp (2 * r * (timeClock α (windowIndex α T k) -
                timeClock α (windowIndex α T i))) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [mul_pow, mul_pow, hpow1, hpow2] at hsq
          exact hsq
        have hexp_bound : ρ ^ (k - i) * Real.exp (2 * r * (timeClock α (windowIndex α T k) -
            timeClock α (windowIndex α T i))) ≤
            Real.exp (2 * r * T) * Real.exp (-η * ((k - i : ℕ) : ℝ)) := by
          have h1 : ρ ^ (k - i) ≤ Real.exp (-(2 * r * T + η) * ((k - i : ℕ) : ℝ)) := by
            calc ρ ^ (k - i) ≤ (Real.exp (-(2 * r * T + η))) ^ (k - i) :=
                  pow_le_pow_left₀ hρ_pos.le hρ_exp _
              _ = Real.exp (-(2 * r * T + η) * ((k - i : ℕ) : ℝ)) := by
                  rw [← Real.exp_nat_mul]; ring_nf
          have h2 : Real.exp (2 * r * (timeClock α (windowIndex α T k) -
              timeClock α (windowIndex α T i))) ≤
              Real.exp (2 * r * T * ((k - i : ℕ) : ℝ) + 2 * r * T) :=
            Real.exp_le_exp.mpr (by nlinarith [hr])
          calc ρ ^ (k - i) * Real.exp (2 * r * (timeClock α (windowIndex α T k) -
                timeClock α (windowIndex α T i)))
              ≤ Real.exp (-(2 * r * T + η) * ((k - i : ℕ) : ℝ)) *
                  Real.exp (2 * r * T * ((k - i : ℕ) : ℝ) + 2 * r * T) :=
                mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (2 * r * T) * Real.exp (-η * ((k - i : ℕ) : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hwk_nn : 0 ≤ w k := sq_nonneg _
        calc ρ ^ (k - i) * w i
            ≤ ρ ^ (k - i) * ((1 + A * (((k - i : ℕ) : ℝ) + 1)) ^ (2 * |q|) *
                Real.exp (2 * r * (timeClock α (windowIndex α T k) -
                  timeClock α (windowIndex α T i))) * w k) :=
              mul_le_mul_of_nonneg_left hw_i (pow_nonneg hρ_pos.le _)
          _ = (1 + A * (((k - i : ℕ) : ℝ) + 1)) ^ (2 * |q|) *
                (ρ ^ (k - i) * Real.exp (2 * r * (timeClock α (windowIndex α T k) -
                  timeClock α (windowIndex α T i)))) * w k := by ring
          _ ≤ (1 + A * (((k - i : ℕ) : ℝ) + 1)) ^ (2 * |q|) *
                (Real.exp (2 * r * T) * Real.exp (-η * ((k - i : ℕ) : ℝ))) * w k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg (by positivity) _)) hwk_nn
          _ = Real.exp (2 * r * T) * w k * F (k - i) := by dsimp [F]; ring
      have hinj : Set.InjOn (fun i : ℕ ↦ k - i) (Finset.Ico t (k + 1) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ha).2
        have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hb).2
        omega
      have himage : ∑ i ∈ Finset.Ico t (k + 1), F (k - i) =
          ∑ j ∈ (Finset.Ico t (k + 1)).image (fun i ↦ k - i), F j :=
        (Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab).symm
      have hsum_F : ∑ i ∈ Finset.Ico t (k + 1), F (k - i) ≤ S_sum := by
        rw [himage]
        exact hsum_j.sum_le_tsum _ fun _ _ ↦ by dsimp [F]; positivity
      calc ∑ i ∈ Finset.Ico t (k + 1), ρ ^ (k - i) * w i
          ≤ ∑ i ∈ Finset.Ico t (k + 1), Real.exp (2 * r * T) * w k * F (k - i) :=
            Finset.sum_le_sum hterm_i
        _ = Real.exp (2 * r * T) * w k * ∑ i ∈ Finset.Ico t (k + 1), F (k - i) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (2 * r * T) * w k * S_sum :=
            mul_le_mul_of_nonneg_left hsum_F (by positivity)
        _ = Real.exp (2 * r * T) * S_sum * w k := by ring
    have hy_nn : 0 ≤ y (k + 1) := hy (k + 1) ((ht_k₀.trans hkt).trans (Nat.le_succ k))
    have hw_nn : 0 ≤ w (k + 1) := sq_nonneg _
    rw [Real.norm_of_nonneg hy_nn, Real.norm_of_nonneg hw_nn]
    calc y (k + 1)
        ≤ C_hom * w k + D * (Real.exp (2 * r * T) * S_sum * w k) :=
          hrec_t.trans (add_le_add hterm1 (mul_le_mul_of_nonneg_left hterm2 hD))
      _ = (C_hom + D * Real.exp (2 * r * T) * S_sum) * w k := by ring
      _ ≤ (C_hom + D * Real.exp (2 * r * T) * S_sum) * (M_tr * w (k + 1)) :=
          mul_le_mul_of_nonneg_left (hstep_w_succ k hkt) (by positivity)
      _ = C_y * w (k + 1) := by dsimp [C_y]; ring

end ExpSeriesAndRecursion

section ExponentialClockRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pathwise exponential-clock convergence rates (`thm:convergence-rate` `(b)`): for any sample
`ω` in `errorEvent α (fun k ↦ timeClock α k ^ q * Real.exp (r * timeClock α k))
(canonicalWindow L lam nu) e` (`r > 0`, arbitrary `q : ℝ`) and in `boundedSubseqEvent x`,
`{x^k(ω)}` converges to `x^* ∈ critSet f`, and for every merit Łojasiewicz constant `C > 0`
at `x^*` with `θ = 1 / 2` and `r < C ^ 2 / 400`,
`‖x^k(ω) - x^*‖ = O((Δ_k^q exp(r Δ_k))⁻¹)` and
`max |f(x^k(ω)) - f(x^*)| ‖∇f(x^k(ω))‖^2 = O(((Δ_k^q exp(r Δ_k))^2)⁻¹)`. -/
theorem convergence_rate_exp_pathwise [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ q r : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 0 < r)
    (hα_sum : Summable fun k : ℕ ↦
      α k ^ 2 * (timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2)
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) {ω : Ω}
    (hω_s : ω ∈ errorEvent α (fun k ↦ timeClock α k ^ q * Real.exp (r * timeClock α k))
      (canonicalWindow L lam nu) e)
    (hω_x : ω ∈ boundedSubseqEvent x) :
    ∃ xStar ∈ critSet f, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧
      ∀ C : ℝ, HasMeritLojasiewiczAt f L lam xStar (1 / 2) C → r < C ^ 2 / 400 →
        (fun k ↦ ‖x k ω - xStar‖) =O[atTop]
          (fun k ↦ (timeClock α k ^ q * Real.exp (r * timeClock α k))⁻¹) ∧
        (fun k ↦ max |f (x k ω) - f xStar| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
          (fun k ↦ ((timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2)⁻¹) := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  let x₀ : ℝ := max 1 (-q / r)
  have hx₀_ge1 : 1 ≤ x₀ := le_max_left 1 _
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
  have hqr : 0 ≤ q + r * x₀ := by
    have h1 : -q / r ≤ x₀ := le_max_right 1 _
    have h2 : -q ≤ r * x₀ := by
      have := mul_le_mul_of_nonneg_left h1 hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at this
    linarith
  have hmono_cl := monotone_clampedExpWeight hx₀_pos hr.le hqr
  have hαβ_cl := isAdmissibleStepSize_clampedExp hα_pos hα_anti hα_ns hr hα_sum
  have hα : IsBasicStepSize α := hαβ_cl.isBasicStepSize
  have hω_cl : ω ∈ errorEvent α (fun k ↦ clampedExpWeight q r x₀ (timeClock α k)) T e := by
    rwa [errorEvent_clampedExp_eq hα_pos hα_ns q r x₀ T e]
  have hα_sum_1 := summable_sq_timeClock_one_of_exp hα_pos hα_ns hr hα_sum
  have hω_rpow1 : ω ∈ errorEvent α (fun k ↦ timeClock α k ^ (1 : ℝ)) T e :=
    errorEvent_exp_subset_rpow_one hα_pos hα_ns hr T e hω_s
  have hω_1 : ω ∈ errorEvent α (fun _ ↦ 1) T e :=
    errorEvent_rpow_subset_errorEvent_one hα_pos zero_lt_one T e hω_rpow1
  obtain ⟨xStar, hxStar_crit, hsum_d, hx_lim⟩ :=
    iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns
      (by norm_num : (1 / 2 : ℝ) < 1) hα_sum_1 hx he hω_rpow1 hω_x
  refine ⟨xStar, hxStar_crit, hx_lim, fun C hmer_kl hr_C ↦ ?_⟩
  obtain ⟨K₁, hK₁, hrec_all⟩ :=
    merit_sub_kl_recursion hf hlam hnu hα hx he hω_1 hmer_kl hx_lim
  obtain ⟨K_lin, hK_lin1, c₁, hc₁, _, _, hlin⟩ := timeClock_windowIndex_linear_bounds hα hT0
  obtain ⟨K_δ, hK_δ1, hK_δ⟩ := timeScale_windowIndex_mem_Icc hα_pos hα.tendsto_zero
    hα.not_summable hT0 (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨K_α, hK_α⟩ := eventually_atTop.mp (hα.tendsto_zero.eventually (gt_mem_nhds hT0))
  obtain ⟨K_x₀, _, hK_x₀⟩ := eventually_timeClock_ge hα_pos hα_ns x₀
  let β_cl : ℕ → ℝ := fun k ↦ clampedExpWeight q r x₀ (timeClock α k)
  have hsum_w : Summable fun j : ℕ ↦
      β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2 :=
    mem_errorEvent_iff.mp hω_cl
  have hB_lim : Tendsto (fun k : ℕ ↦ (8 / ((1 - lam) * T)) *
      ∑' i : ℕ, β_cl (windowIndex α T (k + i)) ^ 2 * aggError α T e (k + i) ω ^ 2) atTop (𝓝 0) := by
    have htail : Tendsto (fun k : ℕ ↦
        ∑' i : ℕ, β_cl (windowIndex α T (k + i)) ^ 2 * aggError α T e (k + i) ω ^ 2)
        atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ∑' i : ℕ, β_cl (windowIndex α T (k + i)) ^ 2 *
            aggError α T e (k + i) ω ^ 2) = fun k ↦
          (∑' j : ℕ, β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2) -
            ∑ j ∈ Finset.range k, β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2 := by
        ext k
        have hs := hsum_w.sum_add_tsum_nat_add k
        have h2 : ∑' i : ℕ, β_cl (windowIndex α T (i + k)) ^ 2 * aggError α T e (i + k) ω ^ 2 =
            ∑' i : ℕ, β_cl (windowIndex α T (k + i)) ^ 2 * aggError α T e (k + i) ω ^ 2 := by
          congr 1; ext i; rw [add_comm]
        linarith
      rw [heq]
      have hlim : Tendsto (fun k ↦
          (∑' j : ℕ, β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2) -
            ∑ j ∈ Finset.range k, β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2) atTop
          (𝓝 ((∑' j : ℕ, β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2) -
            ∑' j : ℕ, β_cl (windowIndex α T j) ^ 2 * aggError α T e j ω ^ 2)) :=
        tendsto_const_nhds.sub hsum_w.hasSum.tendsto_sum_nat
      rw [sub_self] at hlim
      exact hlim
    simpa only [mul_zero] using htail.const_mul (8 / ((1 - lam) * T))
  have hclk_uk : ∀ k ≥ 1, β_cl (windowIndex α T k) ^ 2 * tailError lam T α e k ω ≤
      (8 / ((1 - lam) * T)) *
        ∑' i : ℕ, β_cl (windowIndex α T (k + i)) ^ 2 * aggError α T e (k + i) ω ^ 2 := by
    intro k _
    have hsum_s : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2 := by
      simpa [mem_errorEvent_iff] using hω_1
    have hsum_ki : Summable fun i : ℕ ↦ aggError α T e (k + i) ω ^ 2 :=
      (summable_nat_add_iff k).mpr hsum_s |>.congr fun i ↦ by rw [add_comm]
    have hsum_wki : Summable fun i : ℕ ↦
        β_cl (windowIndex α T (k + i)) ^ 2 * aggError α T e (k + i) ω ^ 2 :=
      (summable_nat_add_iff k).mpr hsum_w |>.congr fun i ↦ by rw [add_comm]
    have hle : ∀ i : ℕ,
        β_cl (windowIndex α T k) ^ 2 * aggError α T e (k + i) ω ^ 2 ≤
          β_cl (windowIndex α T (k + i)) ^ 2 * aggError α T e (k + i) ω ^ 2 := fun i ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hmono_k := hmono_cl (timeClock_mono (fun j hj ↦ (hα_pos j hj).le)
        ((windowIndex_strictMono α T).monotone (Nat.le_add_right k i)))
      exact pow_le_pow_left₀ (clampedExpWeight_pos hx₀_pos _).le hmono_k 2
    have htsum := (hsum_ki.mul_left (β_cl (windowIndex α T k) ^ 2)).tsum_le_tsum hle hsum_wki
    rw [hsum_ki.tsum_mul_left] at htsum
    rw [tailError_def]
    calc β_cl (windowIndex α T k) ^ 2 * ((8 / ((1 - lam) * T)) *
            ∑' i : ℕ, aggError α T e (k + i) ω ^ 2)
        = (8 / ((1 - lam) * T)) * (β_cl (windowIndex α T k) ^ 2 *
            ∑' i : ℕ, aggError α T e (k + i) ω ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htsum (by positivity)
  obtain ⟨K_u0, hK_u0⟩ := eventually_atTop.mp (hB_lim.eventually (gt_mem_nhds one_pos))
  let v : ℕ → ℝ := fun k ↦
    (timeClock α (windowIndex α T k) ^ q * Real.exp (r * timeClock α (windowIndex α T k)))⁻¹
  have hv_nn : ∀ j : ℕ, 0 ≤ v j := fun j ↦
    inv_nonneg.mpr (mul_nonneg
      (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) q)
      (Real.exp_pos _).le)
  let w : ℕ → ℝ := fun k ↦ v k ^ 2
  have hw_eq : ∀ k, ((timeClock α (windowIndex α T k) ^ q *
      Real.exp (r * timeClock α (windowIndex α T k))) ^ 2)⁻¹ = w k := fun k ↦ by
    dsimp only [w, v]; rw [inv_pow]
  let K_u : ℕ := max K_u0 (max K_x₀ 1)
  have huk_le : ∀ k ≥ K_u, tailError lam T α e k ω ≤ w k := by
    intro k hk
    have hk1 : 1 ≤ k := ((le_max_right K_x₀ 1).trans (le_max_right _ _)).trans hk
    have hkx : K_x₀ ≤ windowIndex α T k :=
      ((le_max_left K_x₀ 1).trans (le_max_right _ _)).trans hk |>.trans (le_windowIndex α T k)
    have hβ_eq : β_cl (windowIndex α T k) =
        timeClock α (windowIndex α T k) ^ q * Real.exp (r * timeClock α (windowIndex α T k)) :=
      clampedExpWeight_of_le (hK_x₀ _ hkx)
    have hβ_pos : 0 < β_cl (windowIndex α T k) := clampedExpWeight_pos hx₀_pos _
    have h1 : β_cl (windowIndex α T k) ^ 2 * tailError lam T α e k ω ≤ 1 :=
      (hclk_uk k hk1).trans (hK_u0 k ((le_max_left _ _).trans hk)).le
    have h2 : tailError lam T α e k ω ≤ (β_cl (windowIndex α T k) ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (sq_pos_of_pos hβ_pos)]
      linarith [mul_comm (β_cl (windowIndex α T k) ^ 2) (tailError lam T α e k ω)]
    simpa only [w, v, inv_pow, hβ_eq] using h2
  let C_lam : ℝ := C ^ 2 * T / (200 * (1 - lam))
  have hC_lam_gt : 2 * r * T < C_lam := by
    have h1lam_le1 : 1 - lam ≤ 1 := by linarith [hlam.1]
    have h1 : 2 * r * T < (C ^ 2 / 200) * T := by
      have : 2 * r < C ^ 2 / 200 := by linarith
      exact mul_lt_mul_of_pos_right this hT0
    have h2 : (C ^ 2 / 200) * T ≤ C_lam := by
      dsimp only [C_lam]
      have heq : (C ^ 2 / 200) * T = C ^ 2 * T / (200 * 1) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg C) hT0.le) (by positivity)
        (by nlinarith)
    exact h1.trans_le h2
  have hC_lam_pos : 0 < C_lam := lt_trans (by positivity) hC_lam_gt
  let y : ℕ → ℝ := fun k ↦
    merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) - f xStar + tailError lam T α e k ω
  let k₀ : ℕ := max K₁ K_u
  have hk₀1 : 1 ≤ k₀ := hK₁.trans (le_max_left _ _)
  have hy_nn : ∀ k ≥ k₀, 0 ≤ y k := fun k hk ↦ (hrec_all k ((le_max_left _ _).trans hk)).1
  have hy_isBigO : y =O[atTop] w := by
    let D : ℝ := 2 * C_lam
    have hD_nn : 0 ≤ D := by positivity
    have hrec_y : ∀ k ≥ k₀, y (k + 1) ≤ (1 - C_lam) * y k + D *
        ((timeClock α (windowIndex α T k) ^ q *
          Real.exp (r * timeClock α (windowIndex α T k))) ^ 2)⁻¹ := by
      intro k hk
      have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
      have hku : K_u ≤ k := (le_max_right _ _).trans hk
      have hstep := (hrec_all k hk1).2.2.2.2
      have h21 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h21, Real.rpow_one, Real.rpow_one] at hstep
      have hmul : 2 * C_lam * tailError lam T α e k ω ≤ 2 * C_lam * w k :=
        mul_le_mul_of_nonneg_left (huk_le k hku) (by positivity)
      rw [hw_eq k]
      dsimp only [D]
      linarith
    have hbo := exp_rec_isBigO hα hT0 hr hk₀1 hy_nn hC_lam_gt hD_nn hrec_y
    exact hbo.congr_right hw_eq
  obtain ⟨C_y, hC_y_pos, hC_y_ev⟩ := Asymptotics.isBigO_iff'.mp hy_isBigO
  obtain ⟨K_y, hK_y⟩ := eventually_atTop.mp hC_y_ev
  let K₂ : ℕ := max k₀ (max K_y (max K_lin (max K_δ K_α)))
  have hK₂_k₀ : k₀ ≤ K₂ := le_max_left _ _
  have hK₂_Ky : K_y ≤ K₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂_lin : K_lin ≤ K₂ := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hK₂_δ : K_δ ≤ K₂ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK₂_α : K_α ≤ K₂ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK₂1 : 1 ≤ K₂ := hk₀1.trans hK₂_k₀
  have hwin_step : ∀ k ≥ K₂,
      0 ≤ y k ∧ 0 ≤ y (k + 1) ∧
        y (k + 1) + (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
          (T / (100 * (1 - lam))) *
            ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
              (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤ y k ∧
        y k ≤ C_y * w k ∧ tailError lam T α e k ω ≤ 1 * w k := by
    intro k hk
    have hk_k₀ : k₀ ≤ k := hK₂_k₀.trans hk
    have hk_K₁ : K₁ ≤ k := (le_max_left _ _).trans hk_k₀
    have hk_Ky : K_y ≤ k := hK₂_Ky.trans hk
    have hk_Ku : K_u ≤ k := (le_max_right _ _).trans hk_k₀
    have hrec_k := hrec_all k hk_K₁
    have hrec_k1 := hrec_all (k + 1) (hk_K₁.trans (Nat.le_succ k))
    have hyk_b := hK_y k hk_Ky
    rw [Real.norm_of_nonneg hrec_k.1, Real.norm_of_nonneg (sq_nonneg _)] at hyk_b
    exact ⟨hrec_k.1, hrec_k1.1, hrec_k.2.1, hyk_b, by rw [one_mul]; exact huk_le k hk_Ku⟩
  obtain ⟨M, hM_nn, hM_win⟩ := window_to_iterate_rates_of_bound hf hlam hnu hC_y_pos.le
    (C_u := 1) (w := w) (fun _ _ ↦ sq_nonneg _) hwin_step
  have htransfer_v : ∀ k ≥ K₂, ∀ ℓ ∈ windowSet α T k,
      v k ≤ (1 + 2 * T / c₁) ^ |q| * Real.exp (2 * r * T) *
        (timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ))⁻¹ := by
    intro k hk ℓ hℓ
    have hk1 : 1 ≤ k := hK₂1.trans hk
    have hclk_k_pos : 0 < timeClock α (windowIndex α T k) :=
      timeClock_pos hα_pos (hk1.trans (le_windowIndex α T k))
    have hmem := (mem_windowSet_iff α T k ℓ).mp hℓ
    have hclk_kℓ : timeClock α (windowIndex α T k) ≤ timeClock α ℓ :=
      timeClock_mono (fun i hi ↦ (hα_pos i hi).le) hmem.1.le
    have hclk_ℓk1 : timeClock α ℓ ≤ timeClock α (windowIndex α T (k + 1)) :=
      timeClock_mono (fun i hi ↦ (hα_pos i hi).le) hmem.2
    have hk_δ : K_δ ≤ k := hK₂_δ.trans hk
    have hsub1 := timeClock_windowIndex_sub_le hα_pos hK_δ1 (fun j hj ↦ (hK_δ j hj).2)
      hk_δ (Nat.le_succ k)
    have hk1_α : K_α ≤ windowIndex α T (k + 1) :=
      (hK₂_α.trans (hk.trans (Nat.le_succ k))).trans (le_windowIndex α T (k + 1))
    have hα_le : α (windowIndex α T (k + 1)) ≤ T := (hK_α _ hk1_α).le
    have hsub_ℓ : timeClock α ℓ - timeClock α (windowIndex α T k) ≤ 2 * T := by
      have hcast : (k + 1 - k : ℕ) = 1 := by omega
      rw [hcast, Nat.cast_one, mul_one] at hsub1
      linarith
    have hlin_k : c₁ * (k : ℝ) ≤ timeClock α (windowIndex α T k) :=
      (hlin k (hK₂_lin.trans hk)).1
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hdiv_le : timeClock α ℓ / timeClock α (windowIndex α T k) ≤ 1 + 2 * T / c₁ := by
      rw [div_le_iff₀ hclk_k_pos]
      have h1 : 2 * T ≤ (2 * T / c₁) * timeClock α (windowIndex α T k) := by
        calc 2 * T = (2 * T / c₁) * (c₁ * 1) := by field_simp [hc₁.ne']
          _ ≤ (2 * T / c₁) * (c₁ * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1k hc₁.le) (by positivity)
          _ ≤ (2 * T / c₁) * timeClock α (windowIndex α T k) :=
              mul_le_mul_of_nonneg_left hlin_k (by positivity)
      linarith
    have hratio := expWeight_ratio_le_of_le (q := q) (r := r) hclk_k_pos hclk_kℓ hdiv_le
    have hexp_mono : Real.exp (r * (timeClock α ℓ - timeClock α (windowIndex α T k))) ≤
        Real.exp (2 * r * T) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsub_ℓ hr.le).trans_eq (by ring))
    have hinv_nn : 0 ≤ (timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg
        (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) q)
        (Real.exp_pos _).le)
    exact hratio.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_mono (Real.rpow_nonneg (by positivity) _)) hinv_nn)
  let M_tr2 : ℝ := ((1 + 2 * T / c₁) ^ |q| * Real.exp (2 * r * T)) ^ 2
  have hrate_fg : (fun k ↦ max |f (x k ω) - f xStar| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
      (fun k ↦ ((timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2)⁻¹) := by
    refine Asymptotics.isBigO_iff.mpr ⟨M * M_tr2, ?_⟩
    filter_upwards [eventually_gt_atTop (windowIndex α T K₂)] with ℓ hℓ_gt
    obtain ⟨k, hkK₂, hk_mem⟩ := exists_ge_mem_windowSet_of_lt hℓ_gt
    have hv_nn_k : 0 ≤ v k := hv_nn k
    have hw_tr : w k ≤ M_tr2 * ((timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ)) ^ 2)⁻¹ := by
      have h1 := pow_le_pow_left₀ hv_nn_k (htransfer_v k hkK₂ ℓ hk_mem) 2
      simpa only [w, M_tr2, mul_pow, inv_pow] using h1
    have hfg_nn : 0 ≤ max |f (x ℓ ω) - f xStar| (‖gradient f (x ℓ ω)‖ ^ 2) :=
      le_max_of_le_left (abs_nonneg _)
    have hinv_nn : 0 ≤ ((timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ)) ^ 2)⁻¹ :=
      inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_of_nonneg hfg_nn, Real.norm_of_nonneg hinv_nn]
    calc max |f (x ℓ ω) - f xStar| (‖gradient f (x ℓ ω)‖ ^ 2)
        ≤ M * w k := hM_win k hkK₂ ℓ hk_mem
      _ ≤ M * (M_tr2 * ((timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hw_tr hM_nn
      _ = M * M_tr2 * ((timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ)) ^ 2)⁻¹ := by ring
  have hrate_x : (fun k ↦ ‖x k ω - xStar‖) =O[atTop]
      (fun k ↦ (timeClock α k ^ q * Real.exp (r * timeClock α k))⁻¹) := by
    obtain ⟨K_kl, hK_kl1, hkl_win⟩ := kl_window_ineq_unified hf hlam hnu hαβ_cl hx he
    let K₃ : ℕ := max K₂ K_kl
    have hK₃_K₂ : K₂ ≤ K₃ := le_max_left _ _
    have hK₃1 : 1 ≤ K₃ := hK₂1.trans hK₃_K₂
    have hclk_K₃_pos : 0 < timeClock α (windowIndex α T K₃) :=
      timeClock_pos hα_pos (hK₃1.trans (le_windowIndex α T K₃))
    let A : ℝ := T / timeClock α (windowIndex α T K₃)
    have hA_nn : 0 ≤ A := div_nonneg hT0.le hclk_K₃_pos.le
    let η : ℝ := r * T / 2
    have hη_pos : 0 < η := by positivity
    have hsum_vj : Summable fun j : ℕ ↦ (1 + A * ((j : ℝ) + 1)) ^ |q| * Real.exp (-η * (j : ℝ)) :=
      summable_one_add_mul_rpow_mul_exp_neg hA_nn (abs_nonneg q) hη_pos
    let S_v : ℝ := ∑' j : ℕ, (1 + A * ((j : ℝ) + 1)) ^ |q| * Real.exp (-η * (j : ℝ))
    have hS_v_nn : 0 ≤ S_v := tsum_nonneg fun _ ↦ by positivity
    have hC_pos : 0 < C := (hasMeritLojasiewiczAt_iff.mp hmer_kl).1
    let sM : ℝ := 150 * (1 + 2 * nu) / (1 - lam) ^ 3
    let sC : ℝ := 3 * (1 + 2 * nu) * C * T
    have hsM_nn : 0 ≤ sM := div_nonneg (by positivity) (pow_nonneg h1lam.le 3)
    have hsC_nn : 0 ≤ sC := by positivity
    let C_sum : ℝ := sM * (2 / C) * √C_y + sC * Real.exp (r * T) * S_v
    have hC_sum_nn : 0 ≤ C_sum := by positivity
    have hv_sum_bound : ∀ m ≥ K₃, Summable (fun j : ℕ ↦ v (m + j)) ∧
        ∑' j : ℕ, v (m + j) ≤ Real.exp (r * T) * S_v * v m := by
      intro m hm
      have hm_K₂ : K₂ ≤ m := hK₃_K₂.trans hm
      have hm1 : 1 ≤ m := hK₃1.trans hm
      have hclk_m_pos : 0 < timeClock α (windowIndex α T m) :=
        timeClock_pos hα_pos (hm1.trans (le_windowIndex α T m))
      have hclk_Km : timeClock α (windowIndex α T K₃) ≤ timeClock α (windowIndex α T m) :=
        timeClock_mono (fun i hi ↦ (hα_pos i hi).le) ((windowIndex_strictMono α T).monotone hm)
      have hpt : ∀ j : ℕ, v (m + j) ≤ Real.exp (r * T) * v m *
          ((1 + A * ((j : ℝ) + 1)) ^ |q| * Real.exp (-η * (j : ℝ))) := by
        intro j
        have hmj1 : 1 ≤ m + j := hm1.trans (Nat.le_add_right m j)
        have hclk_mj_pos : 0 < timeClock α (windowIndex α T (m + j)) :=
          timeClock_pos hα_pos (hmj1.trans (le_windowIndex α T (m + j)))
        have hclk_mono : timeClock α (windowIndex α T m) ≤
            timeClock α (windowIndex α T (m + j)) :=
          timeClock_mono (fun i hi ↦ (hα_pos i hi).le)
            ((windowIndex_strictMono α T).monotone (Nat.le_add_right m j))
        have hm_δ : K_δ ≤ m := hK₂_δ.trans hm_K₂
        have hsub_u := timeClock_windowIndex_sub_le hα_pos hK_δ1 (fun i hi ↦ (hK_δ i hi).2)
          hm_δ (Nat.le_add_right m j)
        have hmj_α : K_α ≤ windowIndex α T (m + j) :=
          (hK₂_α.trans (hm_K₂.trans (Nat.le_add_right m j))).trans (le_windowIndex α T (m + j))
        have hα_mj : α (windowIndex α T (m + j)) ≤ T := (hK_α _ hmj_α).le
        have hsub_upper : timeClock α (windowIndex α T (m + j)) -
            timeClock α (windowIndex α T m) ≤ T * ((j : ℝ) + 1) := by
          have hcast : (m + j - m : ℕ) = j := by omega
          rw [hcast] at hsub_u
          linarith
        have hdiv_mj : timeClock α (windowIndex α T (m + j)) / timeClock α (windowIndex α T m) ≤
            1 + A * ((j : ℝ) + 1) := by
          rw [div_le_iff₀ hclk_m_pos]
          have h1 : T * ((j : ℝ) + 1) ≤
              (A * ((j : ℝ) + 1)) * timeClock α (windowIndex α T m) := by
            calc T * ((j : ℝ) + 1)
                = (A * ((j : ℝ) + 1)) * timeClock α (windowIndex α T K₃) := by
                  dsimp [A]; field_simp [hclk_K₃_pos.ne']
              _ ≤ (A * ((j : ℝ) + 1)) * timeClock α (windowIndex α T m) :=
                  mul_le_mul_of_nonneg_left hclk_Km (by positivity)
          linarith
        have hpow_ratio : timeClock α (windowIndex α T (m + j)) ^ (-q) ≤
            (1 + A * ((j : ℝ) + 1)) ^ |q| * timeClock α (windowIndex α T m) ^ (-q) := by
          have hdiv_eq : timeClock α (windowIndex α T (m + j)) ^ (-q) /
              timeClock α (windowIndex α T m) ^ (-q) =
              (timeClock α (windowIndex α T (m + j)) /
                timeClock α (windowIndex α T m)) ^ (-q) := by
            rw [Real.div_rpow hclk_mj_pos.le hclk_m_pos.le]
          have hr1 := rpow_ratio_le_abs hclk_m_pos hclk_mono hdiv_mj (-q)
          rw [abs_neg, ← hdiv_eq] at hr1
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hclk_m_pos (-q))).mp hr1
        have hsum_l := timeScale_windowIndex_sum_ge (fun i hi ↦ (hK_δ i hi).1)
          hm_δ (Nat.le_add_right m j)
        have hγm_le : windowIndex α T m ≤ windowIndex α T (m + j) :=
          (windowIndex_strictMono α T).monotone (Nat.le_add_right m j)
        have hsub_clock : timeClock α (windowIndex α T (m + j)) -
            timeClock α (windowIndex α T m) =
            timeScale α (windowIndex α T m) (windowIndex α T (m + j)) -
              α (windowIndex α T m) + α (windowIndex α T (m + j)) := by
          have h1 := timeScale_succ_left (α := α) (Nat.lt_succ_of_le hγm_le)
          have h2 := timeScale_succ_right (α := α) hγm_le
          rw [timeClock_sub hγm_le]
          linarith
        have hm_α : K_α ≤ windowIndex α T m :=
          (hK₂_α.trans hm_K₂).trans (le_windowIndex α T m)
        have hα_m : α (windowIndex α T m) ≤ T := (hK_α _ hm_α).le
        have hα_mj_nn : 0 ≤ α (windowIndex α T (m + j)) :=
          (hα_pos _ (hmj1.trans (le_windowIndex α T (m + j)))).le
        have hsub_lower : (T / 2) * (j : ℝ) - T ≤
            timeClock α (windowIndex α T (m + j)) - timeClock α (windowIndex α T m) := by
          have hcast : (m + j - m : ℕ) = j := by omega
          rw [hcast] at hsum_l
          linarith [show (1 / 2 : ℝ) * T * (j : ℝ) = (T / 2) * (j : ℝ) by ring]
        have hexp_ratio : Real.exp (-r * timeClock α (windowIndex α T (m + j))) ≤
            Real.exp (r * T) * Real.exp (-η * (j : ℝ)) *
              Real.exp (-r * timeClock α (windowIndex α T m)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          dsimp only [η]
          nlinarith [hr]
        have hvmj_eq : v (m + j) = timeClock α (windowIndex α T (m + j)) ^ (-q) *
            Real.exp (-r * timeClock α (windowIndex α T (m + j))) := by
          dsimp [v]
          rw [mul_inv, Real.rpow_neg hclk_mj_pos.le, ← Real.exp_neg, neg_mul]
        have hvm_eq : v m = timeClock α (windowIndex α T m) ^ (-q) *
            Real.exp (-r * timeClock α (windowIndex α T m)) := by
          dsimp [v]
          rw [mul_inv, Real.rpow_neg hclk_m_pos.le, ← Real.exp_neg, neg_mul]
        rw [hvmj_eq, hvm_eq]
        calc timeClock α (windowIndex α T (m + j)) ^ (-q) *
              Real.exp (-r * timeClock α (windowIndex α T (m + j)))
            ≤ ((1 + A * ((j : ℝ) + 1)) ^ |q| * timeClock α (windowIndex α T m) ^ (-q)) *
                (Real.exp (r * T) * Real.exp (-η * (j : ℝ)) *
                  Real.exp (-r * timeClock α (windowIndex α T m))) :=
              mul_le_mul hpow_ratio hexp_ratio (Real.exp_pos _).le (by positivity)
          _ = Real.exp (r * T) * (timeClock α (windowIndex α T m) ^ (-q) *
                Real.exp (-r * timeClock α (windowIndex α T m))) *
                ((1 + A * ((j : ℝ) + 1)) ^ |q| * Real.exp (-η * (j : ℝ))) := by ring
      have hsum_rhs : Summable fun j : ℕ ↦ Real.exp (r * T) * v m *
          ((1 + A * ((j : ℝ) + 1)) ^ |q| * Real.exp (-η * (j : ℝ))) :=
        hsum_vj.mul_left (Real.exp (r * T) * v m)
      have hsum_v : Summable fun j : ℕ ↦ v (m + j) :=
        Summable.of_nonneg_of_le (fun j ↦ hv_nn (m + j)) hpt hsum_rhs
      refine ⟨hsum_v, ?_⟩
      calc ∑' j : ℕ, v (m + j)
          ≤ ∑' j : ℕ, Real.exp (r * T) * v m *
              ((1 + A * ((j : ℝ) + 1)) ^ |q| * Real.exp (-η * (j : ℝ))) :=
            hsum_v.tsum_le_tsum hpt hsum_rhs
        _ = Real.exp (r * T) * v m * S_v := hsum_vj.tsum_mul_left _
        _ = Real.exp (r * T) * S_v * v m := by ring
    have htail_d : ∀ m ≥ K₃, ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
        C_sum * v m := by
      intro m hm
      have hm_K₂ : K₂ ≤ m := hK₃_K₂.trans hm
      have hm_k₀ : k₀ ≤ m := hK₂_k₀.trans hm_K₂
      have hm_K₁ : K₁ ≤ m := (le_max_left _ _).trans hm_k₀
      let Ψ : ℕ → ℝ := fun k ↦ klPotential f L lam C (1 / 2) (f xStar)
        (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
        (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) (tailError lam T α e k ω)
      have hpartial : ∀ N : ℕ,
          ∑ j ∈ Finset.range N, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
            sM * (Ψ m - Ψ (m + N)) +
              sC * ∑ j ∈ Finset.range N, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          have hstep_N : windowDiam α T lam (fun i ↦ x i ω) (m + N) ≤
              sM * (Ψ (m + N) - Ψ (m + N + 1)) +
                sC * tailError lam T α e (m + N) ω ^ (1 / 2 : ℝ) := by
            have hk_K₁ : K₁ ≤ m + N := hm_K₁.trans (Nat.le_add_right m N)
            have hk_Kkl : K_kl ≤ m + N :=
              ((le_max_right K₂ K_kl).trans hm).trans (Nat.le_add_right m N)
            have hrec_mN := hrec_all (m + N) hk_K₁
            have hrec_mN1 := hrec_all (m + N + 1) (hk_K₁.trans (Nat.le_succ _))
            have hfy1 : f xStar ≤ merit f L lam
                (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (m + N)))
                (auxZ lam (fun j ↦ x j ω) (windowIndex α T (m + N))) +
                tailError lam T α e (m + N) ω := by linarith [hrec_mN.1]
            have hfy2 : f xStar ≤ merit f L lam
                (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (m + N + 1)))
                (auxZ lam (fun j ↦ x j ω) (windowIndex α T (m + N + 1))) +
                tailError lam T α e (m + N + 1) ω := by linarith [hrec_mN1.1]
            exact hkl_win ω hω_1 xStar hC_pos ⟨le_rfl, by norm_num⟩ le_rfl (by norm_num)
              (m + N) hk_Kkl hrec_mN.2.2.2.1 hrec_mN.2.2.1 hfy1 hfy2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, show m + (N + 1) = m + N + 1 by omega]
          linarith
      have hΨ_nn : ∀ k ≥ K₁, 0 ≤ Ψ k := fun k hk ↦
        klPotential_nonneg hC_pos (by norm_num : (1 / 2 : ℝ) < 1) (by linarith [(hrec_all k hk).1])
      have hu_pt : ∀ j : ℕ, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) ≤ v (m + j) := by
        intro j
        have hu_j := huk_le (m + j)
          ((le_max_right K₁ K_u).trans (hm_k₀.trans (Nat.le_add_right m j)))
        have hu_nn := tailError_nonneg hlam.2 hT0 α e (m + j) ω
        have hv_mj_nn : 0 ≤ v (m + j) := hv_nn (m + j)
        calc tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ)
            ≤ (v (m + j) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu_nn hu_j (by positivity)
          _ = v (m + j) := by
              rw [← Real.rpow_natCast (v (m + j)) 2, ← Real.rpow_mul hv_mj_nn, Nat.cast_ofNat]
              norm_num
      have hsum_v : Summable fun j : ℕ ↦ v (m + j) := (hv_sum_bound m hm).1
      have hshift_u : Summable fun j : ℕ ↦ tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) :=
        Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) _)
          hu_pt hsum_v
      have hpartial' : ∀ N : ℕ,
          ∑ j ∈ Finset.range N, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
            sM * Ψ m + sC * ∑' j : ℕ, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) := by
        intro N
        have h1 := hpartial N
        have hΨ_mN : 0 ≤ Ψ (m + N) := hΨ_nn (m + N) (hm_K₁.trans (Nat.le_add_right m N))
        have hu_le : ∑ j ∈ Finset.range N, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) ≤
            ∑' j : ℕ, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) :=
          hshift_u.sum_le_tsum _ fun _ _ ↦
            Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) _
        nlinarith [hsM_nn, hsC_nn, hΨ_mN, hu_le]
      have hshift_d : Summable fun j : ℕ ↦ windowDiam α T lam (fun i ↦ x i ω) (m + j) :=
        (summable_nat_add_iff m).mpr hsum_d |>.congr fun j ↦ by rw [add_comm]
      have hsum_d_le : ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
          sM * Ψ m + sC * ∑' j : ℕ, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) :=
        le_of_tendsto hshift_d.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial')
      have hΨ_bound : Ψ m ≤ (2 / C) * √C_y * v m := by
        have hym := (hwin_step m hm_K₂).2.2.2.1
        have hvm_nn : 0 ≤ v m := hv_nn m
        have hpow_y : y m ^ (1 - (1 / 2 : ℝ)) ≤ (C_y * w m) ^ (1 / 2 : ℝ) := by
          rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
          exact Real.rpow_le_rpow (hwin_step m hm_K₂).1 hym (by norm_num)
        have hsqrt_w : (C_y * w m) ^ (1 / 2 : ℝ) = √C_y * v m := by
          rw [Real.mul_rpow hC_y_pos.le (sq_nonneg _), ← Real.sqrt_eq_rpow,
            ← Real.rpow_natCast (v m) 2, ← Real.rpow_mul hvm_nn, Nat.cast_ofNat]
          norm_num
        have hΨ_eq : Ψ m = (2 / C) * y m ^ (1 - (1 / 2 : ℝ)) := by
          dsimp only [Ψ]
          rw [klPotential_def]
          dsimp only [y]
          congr 1
          field_simp [hC_pos.ne']
          ring
        rw [hΨ_eq]
        calc (2 / C) * y m ^ (1 - (1 / 2 : ℝ))
            ≤ (2 / C) * (√C_y * v m) :=
              mul_le_mul_of_nonneg_left (hpow_y.trans_eq hsqrt_w) (by positivity)
          _ = (2 / C) * √C_y * v m := by ring
      have hu_tsum : ∑' j : ℕ, tailError lam T α e (m + j) ω ^ (1 / 2 : ℝ) ≤
          Real.exp (r * T) * S_v * v m :=
        (hshift_u.tsum_le_tsum hu_pt hsum_v).trans (hv_sum_bound m hm).2
      calc ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j)
          ≤ sM * ((2 / C) * √C_y * v m) + sC * (Real.exp (r * T) * S_v * v m) :=
            hsum_d_le.trans (add_le_add (mul_le_mul_of_nonneg_left hΨ_bound hsM_nn)
              (mul_le_mul_of_nonneg_left hu_tsum hsC_nn))
        _ = C_sum * v m := by dsimp only [C_sum]; ring
    let M_tr1 : ℝ := (1 + 2 * T / c₁) ^ |q| * Real.exp (2 * r * T)
    refine Asymptotics.isBigO_iff.mpr ⟨2 * C_sum * M_tr1, ?_⟩
    filter_upwards [eventually_gt_atTop (windowIndex α T K₃)] with ℓ hℓ_gt
    obtain ⟨m, hmK₃, hm_mem⟩ := exists_ge_mem_windowSet_of_lt hℓ_gt
    have hm_K₂ : K₂ ≤ m := hK₃_K₂.trans hmK₃
    have hshift_d : Summable fun j : ℕ ↦ windowDiam α T lam (fun i ↦ x i ω) (m + j) :=
      (summable_nat_add_iff m).mpr hsum_d |>.congr fun j ↦ by rw [add_comm]
    have hdm_le : windowDiam α T lam (fun i ↦ x i ω) m ≤
        ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) :=
      hshift_d.le_tsum 0 fun _ _ ↦ windowDiam_nonneg α T lam _ _
    have hdist_le := norm_sub_limit_le_tsum_windowDiam hsum_d hx_lim hm_mem
    have hinv_nn : 0 ≤ (timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg
        (Real.rpow_nonneg (timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) _) q)
        (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hinv_nn]
    calc ‖x ℓ ω - xStar‖
        ≤ windowDiam α T lam (fun i ↦ x i ω) m +
            ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) := hdist_le
      _ ≤ 2 * ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) := by linarith
      _ ≤ 2 * (C_sum * v m) := mul_le_mul_of_nonneg_left (htail_d m hmK₃) zero_le_two
      _ ≤ 2 * (C_sum * (M_tr1 * (timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (htransfer_v m hm_K₂ ℓ hm_mem) hC_sum_nn) zero_le_two
      _ = 2 * C_sum * M_tr1 * (timeClock α ℓ ^ q * Real.exp (r * timeClock α ℓ))⁻¹ := by ring
  exact ⟨hrate_x, hrate_fg⟩

/-- **Exponential-clock local convergence rates (`thm:convergence-rate` `(b)`)**: there exists a
strongly measurable critical-point mapping `x^* : Ω → E` and a measurable event
`R ⊆ boundedSubseqEvent x` with `P R = P (boundedSubseqEvent x)` such that on `R`,
`x^k(ω) → x^*(ω) ∈ critSet f`, and for every merit Łojasiewicz constant `C > 0` at `x^*(ω)`
with `θ = 1 / 2` and `r < C ^ 2 / 400`, `‖x^k(ω) - x^*(ω)‖ = O((Δ_k^q exp(r Δ_k))⁻¹)` and
`max |f(x^k(ω)) - f(x^*(ω))| ‖∇f(x^k(ω))‖^2 = O(((Δ_k^q exp(r Δ_k))^2)⁻¹)`. -/
theorem convergence_rate_exp [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ q r : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 0 < r)
    (hα_sum : Summable fun k : ℕ ↦
      α k ^ 2 * (timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2)
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) :
    ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ boundedSubseqEvent x ∧ P R = P (boundedSubseqEvent x) ∧
        ∀ ω ∈ R, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) ∧
          ∀ C : ℝ, HasMeritLojasiewiczAt f L lam (xStar ω) (1 / 2) C → r < C ^ 2 / 400 →
            (fun k ↦ ‖x k ω - xStar ω‖) =O[atTop]
              (fun k ↦ (timeClock α k ^ q * Real.exp (r * timeClock α k))⁻¹) ∧
            (fun k ↦ max |f (x k ω) - f (xStar ω)| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
              (fun k ↦ ((timeClock α k ^ q * Real.exp (r * timeClock α k)) ^ 2)⁻¹) := by
  let T := canonicalWindow L lam nu
  let x₀ : ℝ := max 1 (-q / r)
  have hαβ_cl := isAdmissibleStepSize_clampedExp hα_pos hα_anti hα_ns hr hα_sum
  have hx_meas : ∀ k, StronglyMeasurable (x k) := fun k ↦ (hx.stronglyAdapted k).mono (ℱ.le k)
  have he_meas : ∀ k, StronglyMeasurable (e k) :=
    fun k ↦ (he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  let R : Set Ω :=
    errorEvent α (fun k ↦ timeClock α k ^ q * Real.exp (r * timeClock α k)) T e ∩
      boundedSubseqEvent x
  have hR_meas : MeasurableSet R :=
    (measurableSet_errorEvent he_meas).inter (measurableSet_boundedSubseqEvent hx_meas)
  have herr_prob :
      P (errorEvent α (fun k ↦ timeClock α k ^ q * Real.exp (r * timeClock α k)) T e) = 1 := by
    rw [← errorEvent_clampedExp_eq hα_pos hα_ns q r x₀ T e]
    exact prob_errorEvent_eq_one he hαβ_cl
  have hR_prob : P R = P (boundedSubseqEvent x) :=
    measure_inter_eq_of_measure_eq_one (measurableSet_boundedSubseqEvent hx_meas) herr_prob
  refine ⟨limitIter x, stronglyMeasurable_limitIter hx_meas, R, hR_meas,
    Set.inter_subset_right, hR_prob, fun ω hω ↦ ?_⟩
  obtain ⟨z, hz_crit, hz_lim, hrate⟩ :=
    convergence_rate_exp_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω.1 hω.2
  obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz_lim
  refine ⟨heq ▸ hz_crit, hlim, fun C hC hr_C ↦ ?_⟩
  rw [heq] at hC ⊢
  exact hrate C hC hr_C

end ExponentialClockRates

end Papers.arxiv_2405_16954
