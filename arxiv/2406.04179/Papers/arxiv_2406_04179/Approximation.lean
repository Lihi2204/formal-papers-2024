module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_04179.DiscreteZeroFree
public import Papers.arxiv_2406_04179.GaussianZeroFree
public import Papers.arxiv_2406_04179.PolyLogTaylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Uniform
/-! # Quasi-Polynomial Approximation Algorithms for Discrete and Gaussian Partition Functions
Polynomial interpolation and truncated-logarithm Taylor algorithms from Alexander Barvinok, *On the
zeros of partition functions with multi-spin interactions* (`arXiv:2406.04179`, `main.tex` Section
`1` lines 92–104: `card_biUnion_tuple_le`, `card_tuple_support_subtype_le`; Sections `(5.1)`–`(5.3)`
lines 435–495: `discrete_partition_approx`, `gaussianPi_partition_approx`,
`stdGaussian_partition_approx`). -/
public section
namespace Papers.arxiv_2406_04179
open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology
/-- Distributive expansion of `(∑ i : κ, φ i x) ^ s` into `(Fintype.card κ) ^ s` tuple products. -/
theorem pow_sum_eq_sum_pi {α κ : Type*} [Fintype κ] (Φ : κ → α → ℂ) (s : ℕ) (x : α) : (∑ i : κ, Φ i
    x) ^ s = ∑ t : Fin s → κ, ∏ l : Fin s, Φ (t l) x := by
  trans (∏ _l : Fin s, ∑ i : κ, Φ i x); · simp
  exact Fintype.prod_sum fun (_ : Fin s) (i : κ) ↦ Φ i x
/-- Expectation of `(∑ i : κ, φ i x) ^ s` expanded into `(Fintype.card κ) ^ s` tuple moments. -/
theorem integral_pow_sum_eq_sum_pi {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure α) (Φ
    : κ → α → ℂ) (s : ℕ) (hint : ∀ t : Fin s → κ, Integrable (fun x : α ↦ ∏ l, Φ (t l) x) ν) : ∫ x,
    (∑ i, Φ i x) ^ s ∂ν = ∑ t : Fin s → κ, ∫ x, (∏ l : Fin s, Φ (t l) x) ∂ν := by
  simp_rw [pow_sum_eq_sum_pi Φ s]; exact integral_finsetSum Finset.univ fun t _ ↦ hint t
/-- Explicit degree-`N` Taylor polynomial `p_N(w)` of `w ↦ ∫ x, exp ((z * w) * ∑ i, φ i x) ∂ν`. -/
noncomputable def partitionTaylorPoly {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure α)
    (Φ : κ → α → ℂ) (z : ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ s ∈ Finset.range (N + 1), Polynomial.monomial s ((z ^ s / (s ! : ℂ)) * ∫ x, (∑ i, Φ i x) ^ s ∂ν)
/-- Definitional formula for `partitionTaylorPoly`. -/
theorem partitionTaylorPoly_def {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure α) (Φ :
    κ → α → ℂ) (z : ℂ) (N : ℕ) : partitionTaylorPoly ν Φ z N = ∑ s ∈ Finset.range (N + 1),
    Polynomial.monomial s ((z ^ s / (s ! : ℂ)) * ∫ x, (∑ i, Φ i x) ^ s ∂ν) := by rfl
/-- The `s`-th coefficient of `partitionTaylorPoly ν φ z N` for `s ≤ N` and `N < s`. -/
theorem partitionTaylorPoly_coeff {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure α) (Φ
    : κ → α → ℂ) (z : ℂ) (N s : ℕ) : (partitionTaylorPoly ν Φ z N).coeff s = if s ≤ N then (z ^ s /
    (s ! : ℂ)) * ∫ x, (∑ i, Φ i x) ^ s ∂ν else 0 := by
  rw [partitionTaylorPoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  by_cases hs : s ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, Finset.sum_eq_single s (fun _ _ hbs ↦ by
      simp [hbs]) (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hnot)]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]; exact Finset.sum_eq_zero fun b hb ↦ by
      simp [show b ≠ s from fun h ↦ hs (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
/-- The degree of `partitionTaylorPoly ν φ z N` is at most `N`. -/
theorem partitionTaylorPoly_natDegree_le {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure
    α) (Φ : κ → α → ℂ) (z : ℂ) (N : ℕ) : (partitionTaylorPoly ν Φ z N).natDegree ≤ N := by
  rw [partitionTaylorPoly_def]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; exact ⟨Nat.zero_le N, fun s hs ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))⟩
/-- Evaluation of `partitionTaylorPoly ν φ z N` at `w : ℂ`. -/
theorem partitionTaylorPoly_eval {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure α) (Φ :
    κ → α → ℂ) (z w : ℂ) (N : ℕ) : (partitionTaylorPoly ν Φ z N).eval w = ∑ s ∈ Finset.range (N +
    1), ((z * w) ^ s / (s ! : ℂ)) * ∫ x, (∑ i, Φ i x) ^ s ∂ν := by
  rw [partitionTaylorPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Polynomial.eval_monomial, mul_pow]; ring
/-- On any probability space, `partitionTaylorPoly ν φ z N` evaluates to `1` at `w = 0`. -/
@[simp] theorem partitionTaylorPoly_eval_zero {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν :
    Measure α) [IsProbabilityMeasure ν] (Φ : κ → α → ℂ) (z : ℂ) (N : ℕ) : (partitionTaylorPoly ν Φ
    z N).eval 0 = 1 := by
  rw [partitionTaylorPoly_eval, Finset.sum_range_succ']; simp
/-- The `s`-th derivative (`s ≤ N`) of `partitionTaylorPoly` at `0` from `m ^ s` tuple moments. -/
theorem iteratedDeriv_partitionTaylorPoly_eval_zero {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (ν : Measure α) (Φ : κ → α → ℂ) (z : ℂ) {N s : ℕ} (hsN : s ≤ N) (hint : ∀ t : Fin s → κ,
    Integrable (fun x : α ↦ ∏ l, Φ (t l) x) ν) : iteratedDeriv s (fun w : ℂ ↦ (partitionTaylorPoly
    ν Φ z N).eval w) 0 = z ^ s * ∑ t : Fin s → κ, ∫ x, (∏ l : Fin s, Φ (t l) x) ∂ν := by
  rw [poly_iteratedDeriv_eval_zero, partitionTaylorPoly_coeff,
    ite_eq_left_iff.mpr fun h ↦ absurd hsN h, integral_pow_sum_eq_sum_pi ν Φ s hint]
  field_simp [show (s ! : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)]
/-- Explicit order-`k` log-Taylor partition estimator from tuple moments `M j t` (`1 ≤ j ≤ k`). -/
noncomputable def logTaylorPartitionEst {κ : Type*} [Fintype κ] (z : ℂ)
    (M : ∀ s : ℕ, (Fin s → κ) → ℂ) (k : ℕ) : ℂ := Complex.exp (∑ s ∈ Finset.Icc 1 k,
      (logBranchDerivRec 1 (fun j ↦ z ^ j * ∑ t : Fin j → κ, M j t) s / (s ! : ℂ)))
/-- Definitional formula for `logTaylorPartitionEst`. -/
theorem logTaylorPartitionEst_def {κ : Type*} [Fintype κ] (z : ℂ) (M : ∀ s : ℕ, (Fin s → κ) → ℂ) (k
    : ℕ) : logTaylorPartitionEst z M k = Complex.exp (∑ s ∈ Finset.Icc 1 k, (logBranchDerivRec 1
    (fun j ↦ z ^ j * ∑ t : Fin j → κ, M j t) s / (s ! : ℂ))) := by rfl
private lemma logBranchDerivRec_congr (p0 : ℂ) (d₁ d₂ : ℕ → ℂ) (s : ℕ) (hd : ∀ j ∈ Finset.Icc 1 s,
    d₁ j = d₂ j) : logBranchDerivRec p0 d₁ s = logBranchDerivRec p0 d₂ s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | m; · simp
    have hs : 1 ≤ m + 1 := by omega
    rw [logBranchDerivRec_def p0 d₁ hs, logBranchDerivRec_def p0 d₂ hs,
      hd (m + 1) (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)]; congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjb := Finset.mem_Ico.mp hj
    rw [ih j hjb.2 (fun i hi ↦ hd i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans hjb.2.le⟩)),
      hd (m + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
/-- For `k ≤ N` and a holomorphic logarithm `g` (`g 0 = 0`) of `partitionTaylorPoly ν φ z N` on
`Metric.ball 0 β` (`0 < β`), `logTaylorPartitionEst` equals `exp (taylorPolySum g k 1)`. -/
theorem logTaylorPartitionEst_eq_exp_taylorPolySum {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν
    : Measure α) [IsProbabilityMeasure ν] (Φ : κ → α → ℂ) (z : ℂ) {N k : ℕ} (hkN : k ≤ N) {β : ℝ}
    (hβ : 0 < β) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β)) (hgp : ∀ w ∈ Metric.ball
    (0 : ℂ) β, Complex.exp (g w) = (partitionTaylorPoly ν Φ z N).eval w) (hg0 : g 0 = 0) (hint : ∀
    s ∈ Finset.Icc 1 k, ∀ t : Fin s → κ, Integrable (fun x : α ↦ ∏ l, Φ (t l) x) ν) :
    logTaylorPartitionEst z (fun s t ↦ ∫ x, (∏ l : Fin s, Φ (t l) x) ∂ν) k = Complex.exp
    (taylorPolySum g k 1) := by
  rw [logTaylorPartitionEst_def, taylorPolySum_def, hg0, zero_add]; congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_; have hsb := Finset.mem_Icc.mp hs
  simp only [one_pow, mul_one]; congr 1
  rw [← logBranchDerivRec_poly_eq_iteratedDeriv hβ hg hgp hsb.1, partitionTaylorPoly_eval_zero]
  refine logBranchDerivRec_congr 1 _ _ s fun j hj ↦ ?_; have hjb := Finset.mem_Icc.mp hj
  rw [iteratedDeriv_partitionTaylorPoly_eval_zero ν Φ z (hjb.2.trans (hsb.2.trans hkN))
    (hint j (Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hsb.2⟩))]
/-- Shifting potentials by `φ i x₀` scales the partition function by `exp (-z * ∑ i, φ i x₀)`. -/
theorem integral_exp_sum_sub_const {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure α) (Φ
    : κ → α → ℂ) (z : ℂ) (x₀ : α) : ∫ x, Complex.exp (z * ∑ i, (Φ i x - Φ i x₀)) ∂ν = Complex.exp
    (-z * ∑ i, Φ i x₀) * ∫ x, Complex.exp (z * ∑ i, Φ i x) ∂ν := by
  simp_rw [show ∀ x, Complex.exp (z * ∑ i, (Φ i x - Φ i x₀)) = Complex.exp (-z * ∑ i, Φ i x₀) *
      Complex.exp (z * ∑ i, Φ i x) from fun x ↦ by
    rw [← Complex.exp_add]; congr 1; rw [Finset.sum_sub_distrib]; ring]
  exact integral_const_mul _ _
/-- Rescaling a centered-partition estimator by `exp (z * ∑ i, φ i x₀)` preserves `ApproxRelErr`. -/
theorem approxRelErr_mul_exp_of_shifted {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν : Measure
    α) (Φ : κ → α → ℂ) (z : ℂ) (x₀ : α) {est : ℂ} {ε : ℝ} (h : ApproxRelErr est (∫ x, Complex.exp
    (z * ∑ i, (Φ i x - Φ i x₀)) ∂ν) ε) : ApproxRelErr (Complex.exp (z * ∑ i, Φ i x₀) * est) (∫ x,
    Complex.exp (z * ∑ i, Φ i x) ∂ν) ε := by
  have h1 := h.mul_exp (z * ∑ i, Φ i x₀); rwa [integral_exp_sum_sub_const, ← mul_assoc,
    ← Complex.exp_add, show z * ∑ i, Φ i x₀ + -z * ∑ i, Φ i x₀ = 0 by ring, Complex.exp_zero,
    one_mul] at h1
private lemma exp_neg_mul_eps_six_eq {A ε : ℝ} (hε0 : 0 < ε) : Real.exp (-A) * (ε / 6) = Real.exp
    (-A + Real.log ε - Real.log 6) := by
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hε0, Real.exp_log (by norm_num)]; ring
private lemma exp_neg_le_exp_neg_pi_sq_div {n r : ℕ} (hr : 2 ≤ r) : Real.exp (-(n : ℝ)) ≤ Real.exp
    (-Real.pi ^ 2 * (n : ℝ) / (32 * (r : ℝ))) := by
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  have hpi4 : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_pos, Real.pi_le_four]
  have hfrac : Real.pi ^ 2 / (32 * (r : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [hpi4, hr_r]); refine Real.exp_le_exp.mpr ?_
  rw [show -Real.pi ^ 2 * (n : ℝ) / (32 * (r : ℝ)) = -((n : ℝ) * (Real.pi ^ 2 / (32 * (r : ℝ)))) by
    ring]; nlinarith only [hfrac, Nat.cast_nonneg (α := ℝ) n]
private lemma zw_bound_of_disc {δ c r : ℝ} (k_const : ℝ) (h1δ : 0 < 1 - δ) (hc : 1 ≤ c) (hr : 2 ≤
    r) (hk : 3 ≤ k_const) {z w : ℂ} (hz : ‖z‖ ≤ (1 - δ) / (k_const * c * Real.sqrt (r - 1))) (hw :
    ‖w‖ ≤ (1 - δ)⁻¹) : ‖z * w‖ ≤ 1 / (k_const * c * Real.sqrt (r - 1)) ∧ ‖z * w‖ ≤ 1 := by
  have hsqrt1 : 1 ≤ Real.sqrt (r - 1) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hden_pos : 0 < k_const * c * Real.sqrt (r - 1) := by positivity
  have h1 : ‖z * w‖ ≤ 1 / (k_const * c * Real.sqrt (r - 1)) := by
    rw [norm_mul]
    exact (mul_le_mul hz hw (norm_nonneg w) (by positivity)).trans_eq (by field_simp [h1δ.ne'])
  have hden3 : 3 ≤ k_const * c * Real.sqrt (r - 1) :=
    (by norm_num : (3 : ℝ) = 3 * 1 * 1).trans_le (by gcongr)
  exact ⟨h1, h1.trans ((div_le_one hden_pos).mpr (by linarith))⟩
private lemma exists_logPoly_orders_of_poly_bound {β : ℝ} (hβ : 1 < β) : ∃ C_log > 0, ∀ (N₀ : ℕ) {ε
    : ℝ}, 0 < ε → ε < 1 → ∃ k N : ℕ, 1 ≤ k ∧ N₀ ≤ N ∧ k ≤ N ∧ (N : ℝ) ≤ (N₀ : ℝ) + (k : ℝ) ∧ (N :
    ℝ) / ((k + 1 : ℝ) * (β - 1) * β ^ k) ≤ ε / 3 ∧ (k : ℝ) ≤ C_log * (Real.log ((N₀ : ℝ) + 2) -
    Real.log (ε / 6)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hβm : 0 < β - 1 := sub_pos.mpr hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := max (-Real.log (β - 1)) 0 / Real.log β + 2
  have hA : 0 < A := by linarith [div_nonneg (le_max_right (-Real.log (β - 1)) 0) hlogβ.le]
  let C_log : ℝ := 1 / Real.log β + A / Real.log 2
  refine ⟨C_log, by positivity, fun N₀ {ε} hε0 hε1 ↦ ?_⟩; have hε6 : 0 < ε / 6 := by positivity
  let x : ℝ := Real.log (((N₀ : ℝ) + 1) / ((ε / 6) * (β - 1))) / Real.log β
  let k : ℕ := Nat.ceil x + 1; let N : ℕ := max N₀ k
  have hk_ge : x ≤ ((k : ℕ) : ℝ) := (Nat.le_ceil x).trans (by dsimp [k]; push_cast; linarith)
  have hp_prod : (N₀ : ℝ) + 1 ≤ (ε / 6) * (β - 1) * β ^ k := by
    have heq : Real.log (((N₀ : ℝ) + 1) / ((ε / 6) * (β - 1))) = x * Real.log β := by
      dsimp [x]; rw [div_mul_cancel₀ _ hlogβ.ne']
    have hexp := Real.exp_le_exp.mpr (heq.trans_le (mul_le_mul_of_nonneg_right hk_ge hlogβ.le))
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hβ0] at hexp
    have h := mul_le_mul_of_nonneg_right hexp (mul_pos hε6 hβm).le
    rw [div_mul_cancel₀ _ (mul_pos hε6 hβm).ne'] at h
    linarith [show β ^ k * ((ε / 6) * (β - 1)) = (ε / 6) * (β - 1) * β ^ k by ring]
  have hN_sum : (N : ℝ) ≤ (N₀ : ℝ) + (k : ℝ) := by rcases le_total N₀ k with h | h <;> simp [N, h]
  refine ⟨k, N, by omega, le_max_left _ _, le_max_right _ _, hN_sum, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; have hN_le : (N : ℝ) ≤ ((k : ℝ) + 1) * ((N₀ : ℝ) + 1) := by
      nlinarith [hN_sum, Nat.cast_nonneg (α := ℝ) N₀, Nat.cast_nonneg (α := ℝ) k]
    exact (hN_le.trans (mul_le_mul_of_nonneg_left
      (by linarith [hp_prod, Nat.cast_nonneg (α := ℝ) N₀] :
        (N₀ : ℝ) + 1 ≤ 2 * ((ε / 6) * (β - 1) * β ^ k)) (by positivity))).trans_eq (by ring)
  · have hceil_le : (Nat.ceil x : ℝ) ≤ max x 0 + 1 := by
      rcases le_total x 0 with hx | hx; · simp [Nat.ceil_eq_zero.mpr hx, max_eq_right hx]
      exact (Nat.ceil_lt_add_one hx).le.trans (by simp [max_eq_left hx])
    have hL_ge : Real.log 2 ≤ Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6) := by
      linarith [Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N₀] :
        (2 : ℝ) ≤ (N₀ : ℝ) + 2), Real.log_nonpos hε6.le (by linarith : ε / 6 ≤ 1)]
    have hx_le : max x 0 ≤ (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6)) / Real.log β +
        max (-Real.log (β - 1)) 0 / Real.log β := by
      have hlogN : Real.log ((N₀ : ℝ) + 1) ≤ Real.log ((N₀ : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hu : x ≤ (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6)) / Real.log β +
          max (-Real.log (β - 1)) 0 / Real.log β := by
        dsimp [x]; rw [Real.log_div (by positivity) (mul_pos hε6 hβm).ne',
          Real.log_mul hε6.ne' hβm.ne', ← add_div]
        gcongr; linarith [le_max_left (-Real.log (β - 1)) 0]
      exact max_le hu (add_nonneg (div_nonneg (by linarith [hlog2, hL_ge]) hlogβ.le)
        (div_nonneg (le_max_right _ _) hlogβ.le))
    have hA_le : A ≤ (A / Real.log 2) * (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6)) :=
      (mul_one A).symm.trans_le ((mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hL_ge)
        hA.le).trans_eq (by ring))
    have hstep : (k : ℝ) ≤ (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6)) / Real.log β +
        (A / Real.log 2) * (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6)) := by
      rw [show (k : ℝ) = (Nat.ceil x : ℝ) + 1 by dsimp [k]; push_cast; rfl]; dsimp [A]; linarith
    exact hstep.trans_eq (by dsimp [C_log]; ring)
private lemma log_bound_two_le_sum {C_k ε : ℝ} {m n k : ℕ} (hC : 0 < C_k) (hε0 : 0 < ε) (hε1 : ε <
    1) (hk : (k : ℝ) ≤ C_k * (Real.log ((m + n + 2 : ℕ) : ℝ) - Real.log ε)) (hmn2 : 2 ≤ m + n) : (k
    : ℝ) ≤ (2 * C_k) * (Real.log ((m + n : ℕ) : ℝ) - Real.log ε) := by
  have hmn : (2 : ℝ) ≤ ((m + n : ℕ) : ℝ) := Nat.cast_le.mpr hmn2
  have hlog2 : Real.log (((m + n : ℕ) : ℝ) + 2) ≤ 2 * Real.log ((m + n : ℕ) : ℝ) :=
    (Real.log_le_log (by linarith) (by nlinarith : ((m + n : ℕ) : ℝ) + 2 ≤ ((m + n : ℕ) : ℝ) ^ 2)
      ).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hle : Real.log ((m + n + 2 : ℕ) : ℝ) - Real.log ε ≤
      2 * (Real.log ((m + n : ℕ) : ℝ) - Real.log ε) := by
    rw [show ((m + n + 2 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 2 by push_cast; ring]
    linarith [Real.log_nonpos hε0.le hε1.le]
  exact (hk.trans (mul_le_mul_of_nonneg_left hle hC.le)).trans_eq (by ring)
private lemma log_N0_bound_of_poly {S L_ε C_log ε : ℝ} {A p N₀ k : ℕ} (hS : 2 ≤ S) (hLε_eq : L_ε =
    1 - Real.log ε) (hLε : 1 ≤ L_ε) (hA22 : A ≤ 22) (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hC_log : 0 <
    C_log) (hε0 : 0 < ε) (hε1 : ε < 1) (hceil : (N₀ : ℝ) ≤ 5 * ((A : ℝ) * S ^ p * L_ε) + 1) (hk_log
    : (k : ℝ) ≤ C_log * (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6))) : (k : ℝ) ≤ (20 * C_log) *
    (Real.log S - Real.log ε) ∧ (N₀ : ℝ) + (k : ℝ) ≤ ((5 * (A : ℝ) + 1) + 20 * C_log) * (S * L_ε) ^
    p := by
  have hS_nn : 0 ≤ S := zero_le_two.trans hS; have hSL : 2 ≤ S * L_ε := by nlinarith only [hS, hLε]
  have hSpL : S ^ p * L_ε ≤ (S * L_ε) ^ p :=
    (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hLε (by omega : 1 ≤ p))
      (pow_nonneg hS_nn p)).trans_eq (by ring)
  have hN₀_SLp : (N₀ : ℝ) ≤ (5 * (A : ℝ) + 1) * (S * L_ε) ^ p := by
    have hmul := mul_le_mul_of_nonneg_left hSpL (Nat.cast_nonneg (α := ℝ) A)
    linarith only [hceil, hmul, one_le_pow₀ (by linarith only [hSL] : (1 : ℝ) ≤ S * L_ε) (n := p)]
  have hS2 : 4 ≤ S ^ 2 := by nlinarith only [hS]
  have hS3 : 8 ≤ S ^ 3 := by nlinarith only [hS, hS2]
  have hS4 : 16 ≤ S ^ 4 := by nlinarith only [hS, hS3]
  have hA_le : (A : ℝ) ≤ 22 := Nat.cast_le.mpr hA22; have hL2 : 1 ≤ L_ε ^ 2 := by
    nlinarith only [hLε]
  have h1 : (A : ℝ) * S ^ p * L_ε ≤ 22 * S ^ 4 * L_ε ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hA_le (pow_le_pow_right₀ (by linarith only [hS]) hp4)
      (pow_nonneg hS_nn p) (by norm_num)) (by linarith only [hLε])).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hLε]) (by linarith only [hS4]))
  have hS4L2 : 16 ≤ S ^ 4 * L_ε ^ 2 := by nlinarith only [hS4, hL2]
  have hS11 : 117 * S ^ 4 ≤ S ^ 11 := (mul_le_mul_of_nonneg_right ((by norm_num : (117 : ℝ) ≤
    2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hS 7)) (by linarith only [hS4])).trans_eq (by ring)
  have hN₀2 : (N₀ : ℝ) + 2 ≤ S ^ 11 * L_ε ^ 2 :=
    (by linarith only [hceil, h1, hS4L2] : (N₀ : ℝ) + 2 ≤ 117 * S ^ 4 * L_ε ^ 2).trans
      (mul_le_mul_of_nonneg_right hS11 (sq_nonneg _))
  have hlp := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) N₀]) hN₀2
  rw [Real.log_mul (pow_pos (by linarith only [hS]) 11).ne'
    (by linarith only [hL2] : 0 < L_ε ^ 2).ne', Real.log_pow, Real.log_pow] at hlp; push_cast at hlp
  have hlogL : Real.log L_ε ≤ L_ε - 1 := Real.log_le_sub_one_of_pos (by linarith only [hLε])
  have hlog6_le : Real.log 6 ≤ 3 * Real.log S := (Real.log_le_log (by norm_num)
    (by linarith only [hS3] : (6 : ℝ) ≤ S ^ 3)).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hcomb : Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6) ≤ 20 * (Real.log S - Real.log ε) := by
    rw [Real.log_div hε0.ne' (by norm_num)]; linarith only [hlp, hlogL, hlog6_le,
      Real.log_nonneg (by linarith only [hS] : 1 ≤ S), Real.log_nonpos hε0.le hε1.le, hLε_eq]
  have hk_S : (k : ℝ) ≤ (20 * C_log) * (Real.log S - Real.log ε) :=
    hk_log.trans ((mul_le_mul_of_nonneg_left hcomb hC_log.le).trans_eq (by ring))
  have hlogS_le : Real.log S ≤ S - 1 := Real.log_le_sub_one_of_pos (by linarith only [hS])
  have hdiff2 : Real.log S - Real.log ε ≤ (S * L_ε) ^ 2 := by
    nlinarith only [hlogS_le, hSL, hS, hLε, hLε_eq]
  have hk_SLp : (k : ℝ) ≤ (20 * C_log) * (S * L_ε) ^ p := hk_S.trans (mul_le_mul_of_nonneg_left
    (hdiff2.trans (pow_le_pow_right₀ (by linarith only [hSL]) hp2)) (by positivity))
  exact ⟨hk_S, (add_le_add hN₀_SLp hk_SLp).trans_eq (by ring)⟩
private lemma bounded_partition_approx_core {α κ : Type*} [MeasurableSpace α] [Fintype κ] (ν :
    Measure α) [IsProbabilityMeasure ν] {ψ : κ → α → ℂ} (hmeas : ∀ i : κ, Measurable (ψ i)) {M_ψ :
    ℝ} (hM_ψ : 0 ≤ M_ψ) (hbound : ∀ (i : κ) (x : α), ‖ψ i x‖ ≤ M_ψ) {z : ℂ} {β C_log : ℝ} (hβ : 1 <
    β) (hC_log : 0 < C_log) (horders : ∀ (N₀ : ℕ) {ε : ℝ}, 0 < ε → ε < 1 → ∃ k N : ℕ, 1 ≤ k ∧ N₀ ≤
    N ∧ k ≤ N ∧ (N : ℝ) ≤ (N₀ : ℝ) + (k : ℝ) ∧ (N : ℝ) / ((k + 1 : ℝ) * (β - 1) * β ^ k) ≤ ε / 3 ∧
    (k : ℝ) ≤ C_log * (Real.log ((N₀ : ℝ) + 2) - Real.log (ε / 6))) {n : ℕ} (hzw1 : ∀ w : ℂ, ‖w‖ ≤
    β → ‖z * w‖ ≤ 1) (hlow : ∀ w : ℂ, ‖w‖ ≤ β → Real.exp (-((Fintype.card κ : ℝ) * M_ψ + (n : ℝ)))
    ≤ ‖∫ x, Complex.exp ((z * w) * ∑ i, ψ i x) ∂ν‖) {S : ℝ} {A p : ℕ} (hS : 2 ≤ S) (hA1 : 1 ≤ A)
    (hA22 : A ≤ 22) (hp2 : 2 ≤ p) (hp4 : p ≤ 4) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hmM_le :
    (Fintype.card κ : ℝ) * M_ψ ≤ (A : ℝ) * S ^ p * (1 - Real.log ε)) (hsum_tail : (Fintype.card κ :
    ℝ) * M_ψ + (n : ℝ) + 4 + (1 - Real.log ε) ≤ (2 * A : ℝ) * S ^ p * (1 - Real.log ε)) : ∃ N k :
    ℕ, 1 ≤ k ∧ k ≤ N ∧ (N : ℝ) ≤ ((5 * (A : ℝ) + 1) + 20 * C_log) * (S * (1 - Real.log ε)) ^ p ∧ (k
    : ℝ) ≤ (20 * C_log) * (Real.log S - Real.log ε) ∧ (∀ w : ℂ, ‖w‖ ≤ β → (partitionTaylorPoly ν ψ
    z N).eval w ≠ 0) ∧ ApproxRelErr ((partitionTaylorPoly ν ψ z N).eval 1) (∫ x, Complex.exp (z * ∑
    i, ψ i x) ∂ν) (ε / 3) ∧ ApproxRelErr (logTaylorPartitionEst z (fun s t ↦ ∫ x, (∏ l : Fin s, ψ
    (t l) x) ∂ν) k) ((partitionTaylorPoly ν ψ z N).eval 1) (ε / 3) := by
  obtain ⟨L_ε, hLε_eq⟩ : ∃ L_ε : ℝ, L_ε = 1 - Real.log ε := ⟨_, rfl⟩
  have hLε : 1 ≤ L_ε := by rw [hLε_eq]; linarith [Real.log_nonpos hε0.le hε1.le]
  let B : ℝ := (Fintype.card κ : ℝ) * M_ψ; have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hM_ψ
  have hsum_b : ∀ x, ‖∑ i, ψ i x‖ ≤ B := fun x ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hbound i x).trans (by simp [B]))
  let ρ : ℝ := (A : ℝ) * S ^ p * L_ε; have hρ : 0 < ρ := mul_pos (mul_pos (Nat.cast_pos.mpr hA1)
    (pow_pos (by linarith only [hS]) p)) (by linarith only [hLε])
  have hzw_rho : ∀ w : ℂ, ‖w‖ ≤ β → ‖z * w‖ * B ≤ ρ := fun w hw ↦
    (mul_le_mul_of_nonneg_right (hzw1 w hw) hB_nn).trans
      (by simpa [one_mul, B, ρ, hLε_eq] using hmM_le)
  have htail : Real.exp (-2 * ρ) ≤ Real.exp (-(B + (n : ℝ))) * (ε / 6) := by
    have hlog6 : Real.log 6 ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    have h2ρ : 2 * ρ = (2 * A : ℝ) * S ^ p * L_ε := by dsimp [ρ]; ring
    have hst : B + (n : ℝ) + 4 + L_ε ≤ (2 * A : ℝ) * S ^ p * L_ε := by
      simpa only [B, ← hLε_eq] using hsum_tail
    rw [exp_neg_mul_eps_six_eq hε0, Real.exp_le_exp]; linarith only [hlog6, h2ρ, hst, hLε_eq]
  let N₀ : ℕ := Nat.ceil (5 * ρ)
  obtain ⟨k, N, hk1, hN₀N, hkN, hN_sum, hk_err, hk_log⟩ := horders N₀ hε0 hε1
  have hN_ge : 5 * ρ ≤ (N : ℝ) := (Nat.le_ceil (5 * ρ)).trans (Nat.cast_le.mpr hN₀N)
  have hsum_m : Measurable (fun x ↦ ∑ i, ψ i x) := Finset.measurable_sum _ fun i _ ↦ hmeas i
  have herr : ∀ w : ℂ, ‖w‖ ≤ β → ‖(∫ x, Complex.exp ((z * w) * ∑ i, ψ i x) ∂ν) -
      (partitionTaylorPoly ν ψ z N).eval w‖ ≤ Real.exp (-2 * ρ) := fun w hw ↦ by
    have hzw_w := hzw_rho w hw
    have hexp_i : Integrable (fun x ↦ Complex.exp ((z * w) * ∑ i, ψ i x)) ν := Integrable.of_bound
      (Complex.continuous_exp.measurable.comp (measurable_const.mul hsum_m)).aestronglyMeasurable
      (Real.exp ρ) (ae_of_all _ fun x ↦ by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hsum_b x) (norm_nonneg _)).trans hzw_w)
    have hpow_i : ∀ s : ℕ, Integrable (fun x ↦ ((z * w) ^ s / (s ! : ℂ)) * (∑ i, ψ i x) ^ s) ν :=
      fun s ↦ Integrable.const_mul (Integrable.of_bound (hsum_m.pow_const s).aestronglyMeasurable
        (B ^ s) (ae_of_all _ fun x ↦ by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsum_b x) s)) _
    rw [partitionTaylorPoly_eval, show ∑ s ∈ Finset.range (N + 1),
        ((z * w) ^ s / (s ! : ℂ)) * ∫ x, (∑ i, ψ i x) ^ s ∂ν =
        ∫ x, ∑ s ∈ Finset.range (N + 1), ((z * w) ^ s / (s ! : ℂ)) * (∑ i, ψ i x) ^ s ∂ν by
      rw [integral_finsetSum _ fun s _ ↦ hpow_i s]
      exact Finset.sum_congr rfl fun s _ ↦ (integral_const_mul _ _).symm,
      ← integral_sub hexp_i (integrable_finsetSum _ fun s _ ↦ hpow_i s)]
    have hpt : ∀ x, ‖Complex.exp ((z * w) * ∑ i, ψ i x) - ∑ s ∈ Finset.range (N + 1),
        ((z * w) ^ s / (s ! : ℂ)) * (∑ i, ψ i x) ^ s‖ ≤ Real.exp (-2 * ρ) := fun x ↦ by
      have harg : ‖(z * w) * ∑ i, ψ i x‖ ≤ ρ := by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hsum_b x) (norm_nonneg _)).trans hzw_w
      rw [show (∑ s ∈ Finset.range (N + 1), ((z * w) ^ s / (s ! : ℂ)) * (∑ i, ψ i x) ^ s) =
          ∑ s ∈ Finset.range (N + 1), ((z * w) * ∑ i, ψ i x) ^ s / (s ! : ℂ) from
        Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow]; ring]
      exact norm_exp_sub_taylorSum_le hρ hN_ge harg
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq (by simp)
  have hpoly_ne : ∀ w : ℂ, ‖w‖ ≤ β → (partitionTaylorPoly ν ψ z N).eval w ≠ 0 := fun w hw h0 ↦ by
    have h1 := herr w hw; rw [h0, sub_zero] at h1
    have hlt := mul_lt_of_lt_one_right (Real.exp_pos (-(B + (n : ℝ))))
      (by linarith only [hε1] : ε / 6 < 1); linarith only [h1, htail, hlt, hlow w hw]
  have hpoly_approx : ApproxRelErr ((partitionTaylorPoly ν ψ z N).eval 1) (∫ x, Complex.exp (z * ∑
      i, ψ i x) ∂ν) (ε / 3) := by
    have hw1 : ‖(1 : ℂ)‖ ≤ β := by simpa using hβ.le
    have hZ1_ge : Real.exp (-(B + (n : ℝ))) ≤ ‖∫ x, Complex.exp (z * ∑ i, ψ i x) ∂ν‖ := by
      simpa [B] using hlow 1 hw1
    have hZ1_ne : (∫ x, Complex.exp (z * ∑ i, ψ i x) ∂ν) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hZ1_ge; linarith [Real.exp_pos (-(B + (n : ℝ)))]
    refine approxRelErr_of_norm_sub_div_le hZ1_ne ?_
    have h1 : ‖(partitionTaylorPoly ν ψ z N).eval 1 - ∫ x, Complex.exp (z * ∑ i, ψ i x) ∂ν‖ ≤
        Real.exp (-2 * ρ) := by rw [norm_sub_rev]; simpa using herr 1 hw1
    have hdiv : ‖(partitionTaylorPoly ν ψ z N).eval 1 - ∫ x, Complex.exp (z * ∑ i, ψ i x) ∂ν‖ /
        ‖∫ x, Complex.exp (z * ∑ i, ψ i x) ∂ν‖ ≤ ε / 6 := by
      rw [div_le_iff₀ ((Real.exp_pos _).trans_le hZ1_ge), mul_comm (ε / 6)]
      exact h1.trans (htail.trans (mul_le_mul_of_nonneg_right hZ1_ge (by positivity)))
    exact hdiv.trans (le_min (by linarith only [hε0, hε1]) (by linarith only [hε0, hε1]))
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hball_ne : ∀ w ∈ Metric.ball (0 : ℂ) β,
      (partitionTaylorPoly ν ψ z N).eval w ≠ 0 :=
    fun w hw ↦ hpoly_ne w ((dist_zero_right w ▸ Metric.mem_ball.mp hw).le)
  obtain ⟨g₀, hg₀_diff, hg₀_exp⟩ := exists_holomorphic_logBranch_on_ball hβ0 hball_ne
  let g : ℂ → ℂ := fun w ↦ g₀ w - g₀ 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 β) := hg₀_diff.sub (differentiableOn_const _)
  have hg_exp : ∀ w ∈ Metric.ball (0 : ℂ) β, Complex.exp (g w) = (partitionTaylorPoly ν ψ z N).eval
      w := fun w hw ↦ by dsimp [g]; rw [Complex.exp_sub, hg₀_exp w hw,
        hg₀_exp 0 (Metric.mem_ball_self hβ0), partitionTaylorPoly_eval_zero, div_one]
  have hint_tuple : ∀ (s : ℕ) (t : Fin s → κ), Integrable (fun x : α ↦ ∏ l : Fin s, ψ (t l) x) ν :=
    fun s t ↦ Integrable.of_bound
      (Finset.measurable_prod Finset.univ fun l _ ↦ hmeas (t l)).aestronglyMeasurable
      (M_ψ ^ s) (ae_of_all _ fun x ↦ by induction s with | zero => simp | succ s ih =>
        rw [Fin.prod_univ_succ, norm_mul, pow_succ']; exact mul_le_mul (hbound (t 0) x)
          (by simpa [norm_prod] using ih (fun l ↦ t l.succ)) (norm_nonneg _) hM_ψ)
  have hest_approx : ApproxRelErr (logTaylorPartitionEst z (fun s t ↦ ∫ x, (∏ l : Fin s, ψ (t l) x)
      ∂ν) k) ((partitionTaylorPoly ν ψ z N).eval 1) (ε / 3) := by
    rw [logTaylorPartitionEst_eq_exp_taylorPolySum ν ψ z hkN hβ0 hg_diff hg_exp (sub_self _)
      (fun s _ t ↦ hint_tuple s t)]
    exact approxRelErr_exp_taylorPolySum_poly (partitionTaylorPoly_natDegree_le _ _ _ _)
      hβ hball_ne hg_diff hg_exp hk1 (by simp) hk_err
  obtain ⟨hk_S, hNk_b⟩ := log_N0_bound_of_poly hS hLε_eq hLε hA22 hp2 hp4 hC_log hε0 hε1
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hρ.le)).le hk_log; rw [hLε_eq] at hNk_b
  exact ⟨N, k, hk1, hkN, hN_sum.trans hNk_b, hk_S, hpoly_ne, hpoly_approx, hest_approx⟩
/-- **Discrete multi-spin partition function quasi-polynomial approximation theorem.** -/
theorem discrete_partition_approx {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ (C_k C_N : ℝ) (p_N : ℕ),
    0 < C_k ∧ 0 < C_N ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : ι → Type*} [∀
    j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)] (Φ : κ →
    (∀ j, X j) → ℂ) (J : κ → Finset ι) {r c : ℕ}, 2 ≤ r → 1 ≤ c → ∀ {z : ℂ}, ‖z‖ ≤ (1 - δ) / (3 *
    (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) → (∀ i : κ, Measurable (Φ i)) → (∀ i : κ,
    IsHammingOneLipschitz (Φ i)) → (∀ i : κ, DependsOnCoords (J i) (Φ i)) → (∀ i : κ, (J i).card ≤
    r) → (∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤ c) → ∀ (x₀ : ∀ j, X j) {ε : ℝ},
    0 < ε → ε < 1 → ∃ N k : ℕ, 1 ≤ k ∧ k ≤ N ∧ (N : ℝ) ≤ C_N * (((Fintype.card κ + Fintype.card ι +
    2 : ℕ) : ℝ) * (1 - Real.log ε)) ^ p_N ∧ (k : ℝ) ≤ C_k * (Real.log ((Fintype.card κ +
    Fintype.card ι + 2 : ℕ) : ℝ) - Real.log ε) ∧ (2 ≤ Fintype.card κ + Fintype.card ι → (k : ℝ) ≤
    (2 * C_k) * (Real.log ((Fintype.card κ + Fintype.card ι : ℕ) : ℝ) - Real.log ε)) ∧ (∀ w : ℂ,
    ‖w‖ ≤ (1 - δ)⁻¹ → (partitionTaylorPoly (Measure.pi μ) (fun i x ↦ Φ i x - Φ i x₀) z N).eval w ≠
    0) ∧ ApproxRelErr ((partitionTaylorPoly (Measure.pi μ) (fun i x ↦ Φ i x - Φ i x₀) z N).eval 1)
    (∫ x, Complex.exp (z * ∑ i, (Φ i x - Φ i x₀)) ∂Measure.pi μ) (ε / 3) ∧ ApproxRelErr
    (Complex.exp (z * ∑ i, Φ i x₀) * logTaylorPartitionEst z (fun s t ↦ ∫ x, (∏ l : Fin s, (Φ (t l)
    x - Φ (t l) x₀)) ∂Measure.pi μ) k) (∫ x, Complex.exp (z * ∑ i, Φ i x) ∂Measure.pi μ) ε := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1; let β : ℝ := (1 - δ)⁻¹
  have hβ : 1 < β := one_lt_inv₀ h1δ |>.mpr (by linarith)
  obtain ⟨C_log, hC_log, horders⟩ := exists_logPoly_orders_of_poly_bound hβ
  refine ⟨20 * C_log, (5 * (2 : ℝ) + 1) + 20 * C_log, 2, by positivity, by positivity, ?_⟩
  intro ι κ _ _ _ X _ μ _ Φ J r c hr hc z hz hmeas hlip hdep hcard hdeg x₀ ε hε0 hε1
  let m : ℕ := Fintype.card κ; have hr_r : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  let n : ℕ := Fintype.card ι; have hc_r : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  obtain ⟨S, hS_eq⟩ : ∃ S : ℝ, S = ((m + n + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hS_ge : 2 ≤ S := by rw [hS_eq]; push_cast; linarith
  let ψ : κ → (∀ j, X j) → ℂ := fun i x ↦ Φ i x - Φ i x₀
  have hψ_meas : ∀ i : κ, Measurable (ψ i) := fun i ↦ (hmeas i).sub measurable_const
  have hψ_bound : ∀ (i : κ) (x : ∀ j, X j), ‖ψ i x‖ ≤ (n : ℝ) := fun i x ↦
    (hlip i).norm_sub_le_card x x₀
  have hzw := fun (w : ℂ) (hw : ‖w‖ ≤ β) ↦ zw_bound_of_disc 3 h1δ hc_r hr_r le_rfl hz hw
  have hlow : ∀ w : ℂ, ‖w‖ ≤ β → Real.exp (-((m : ℝ) * (n : ℝ) + (n : ℝ))) ≤
      ‖∫ x, Complex.exp ((z * w) * ∑ i, ψ i x) ∂Measure.pi μ‖ := fun w hw ↦ by
    obtain ⟨hlb, _⟩ := norm_integral_exp_sum_bounds_of_isHammingOneLipschitz μ ψ J hr hc
      (hzw w hw).1 hψ_meas (fun i ↦ (hlip i).sub_const (Φ i x₀))
      (fun i ↦ (hdep i).sub (dependsOnCoords_const (J i) _)) hcard hdeg (Nat.cast_nonneg n) hψ_bound
    have hr1 : 1 ≤ Real.sqrt ((r : ℝ) - 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith only [hr_r])]; linarith only [hr_r]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hcos_m : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [Real.pi_pos])
        (div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num) (by linarith only [hr1]))
    rw [Real.cos_pi_div_four] at hcos_m
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    have h12 : Real.exp (-1) ≤ (1 / 2 : ℝ) := (Real.exp_le_exp.mpr
      (by linarith only [hlog2] : (-1 : ℝ) ≤ -Real.log 2)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
    have hpow_ge : Real.exp (-(n : ℝ)) ≤
        Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) ^ n := by
      rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (h12.trans (by linarith only [hcos_m, hsqrt2])) n
    have hexp1 : Real.exp (-((m : ℝ) * (n : ℝ))) ≤ Real.exp (-‖z * w‖ * (m : ℝ) * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_; have hmn_nn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
      nlinarith only [hmn_nn, (hzw w hw).2]
    rw [show -((m : ℝ) * (n : ℝ) + (n : ℝ)) = -((m : ℝ) * (n : ℝ)) + -(n : ℝ) by ring, Real.exp_add]
    exact (mul_le_mul hexp1 hpow_ge (Real.exp_pos _).le (Real.exp_pos _).le).trans hlb
  have hm_le : (m : ℝ) ≤ S := by rw [hS_eq]; push_cast; linarith
  have hn_le : (n : ℝ) ≤ S := by rw [hS_eq]; push_cast; linarith
  have hS2 : 4 ≤ S ^ 2 := by nlinarith only [hS_ge]
  have hmn_S2 : (m : ℝ) * (n : ℝ) ≤ S ^ 2 := by
    nlinarith only [hm_le, hn_le, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1.le
  obtain ⟨N, k, hk1, hkN, hN_b, hk_b, hpoly_ne, hpoly_ap, hest_ap⟩ :=
    bounded_partition_approx_core (Measure.pi μ) hψ_meas (Nat.cast_nonneg n) hψ_bound hβ hC_log
      horders (fun w hw ↦ (hzw w hw).2) hlow (A := 2) (p := 2) hS_ge (by norm_num) (by norm_num)
      le_rfl (by norm_num) hε0 hε1
      (by push_cast; change (m : ℝ) * (n : ℝ) ≤ _; nlinarith only [hmn_S2, hS2, hlogε])
      (by push_cast; change (m : ℝ) * (n : ℝ) + (n : ℝ) + 4 + (1 - Real.log ε) ≤ _
          nlinarith only [hmn_S2, hn_le, hS_ge, hS2, hlogε]); rw [hS_eq] at hN_b hk_b
  have hsh := (hest_ap.trans hpoly_ap).mono (by linarith only [hε0] : ε / 3 + ε / 3 ≤ ε)
  exact ⟨N, k, hk1, hkN, hN_b, hk_b,
    fun hmn2 ↦ log_bound_two_le_sum (by positivity) hε0 hε1 hk_b hmn2,
    hpoly_ne, hpoly_ap, approxRelErr_mul_exp_of_shifted (Measure.pi μ) Φ z x₀ hsh⟩
/-- An `s`-tuple product `∏ l : Fin s, ψ (t l) x` depends only on the union of `J (t l)`. -/
theorem dependsOnCoords_finset_prod_tuple {ι κ α : Type*} [DecidableEq ι] [CommMonoid α] {X : ι →
    Type*} {J : κ → Finset ι} {ψ : κ → (∀ j, X j) → α} (hdep : ∀ i : κ, DependsOnCoords (J i) (ψ
    i)) {s : ℕ} (t : Fin s → κ) : DependsOnCoords (Finset.univ.biUnion fun l : Fin s ↦ J (t l))
    (fun x : ∀ j, X j ↦ ∏ l : Fin s, ψ (t l) x) := DependsOnCoords.prod fun l _ ↦ hdep (t l)
/-- If each `(J i).card ≤ r`, any `s`-tuple union of supports (`s ≤ k`) has card `≤ k * r`. -/
theorem card_biUnion_tuple_le {ι κ : Type*} [DecidableEq ι] {J : κ → Finset ι} {r : ℕ} (hcard : ∀ i
    : κ, (J i).card ≤ r) {s k : ℕ} (hsk : s ≤ k) (t : Fin s → κ) : (Finset.univ.biUnion fun l : Fin
    s ↦ J (t l)).card ≤ k * r :=
  Finset.card_biUnion_le.trans (((Finset.sum_le_sum fun l _ ↦ hcard (t l)).trans_eq
    (by simp)).trans (Nat.mul_le_mul_right r hsk))
/-- Product-measure expectation of `∏ l : Fin s, ψ (t l) x` equals its `S_t`-marginal integral. -/
theorem integral_prod_tuple_eq_integral_updateFinset {ι κ E : Type*} [Fintype ι] [DecidableEq ι] {X
    : ι → Type*} [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure
    (μ j)] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CommMonoid E] {J : κ →
    Finset ι} {ψ : κ → (∀ j, X j) → E} (hdep : ∀ i : κ, DependsOnCoords (J i) (ψ i)) {s : ℕ} (t :
    Fin s → κ) (hint : Integrable (fun x : ∀ j, X j ↦ ∏ l : Fin s, ψ (t l) x) (Measure.pi μ)) (x₀ :
    ∀ j, X j) : ∫ x, (∏ l : Fin s, ψ (t l) x) ∂Measure.pi μ = ∫ y : ∀ j : (Finset.univ.biUnion fun
    l : Fin s ↦ J (t l)), X j, (∏ l : Fin s, ψ (t l) (Function.updateFinset x₀ _ y)) ∂Measure.pi
    (fun j : (Finset.univ.biUnion fun l : Fin s ↦ J (t l)) ↦ μ j) := by
  let S_t : Finset ι := Finset.univ.biUnion fun l : Fin s ↦ J (t l)
  let f : (∀ j, X j) → E := fun x ↦ ∏ l : Fin s, ψ (t l) x
  have huniv : S_t ∪ (Finset.univ \ S_t) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S_t)
  have hdisj : Disjoint S_t (Finset.univ \ S_t) := disjoint_sdiff_self_right
  have hf_union_int : Integrable (fun w : ∀ j : ↥(S_t ∪ (Finset.univ \ S_t)), X j ↦
      f (Function.updateFinset x₀ (S_t ∪ (Finset.univ \ S_t)) w))
      (Measure.pi fun j : ↥(S_t ∪ (Finset.univ \ S_t)) ↦ μ j) := by
    rw [huniv]; let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hcomp := (measurePreserving_piCongrLeft μ e).integrable_comp_of_integrable hint
    rwa [show (f ∘ ⇑(MeasurableEquiv.piCongrLeft X e)) =
        fun w ↦ f (Function.updateFinset x₀ Finset.univ w) by
      ext w; exact congrArg f (funext fun j ↦ (MeasurableEquiv.piCongrLeft_apply_apply (β := X)
        e w ⟨j, Finset.mem_univ j⟩).trans Function.updateFinset_univ_apply.symm)] at hcomp
  rw [← condExpFinset_univ μ f x₀, ← huniv, condExpFinset_union μ hdisj hf_union_int,
    funext fun x ↦ condExpFinset_of_dependsOnCoords_disjoint μ
      (dependsOnCoords_finset_prod_tuple hdep t) hdisj x, condExpFinset_def]
/-- Finite-alphabet marginal domain `∀ j : S, X j` (`S.card ≤ k * r`) has card `≤ q ^ (r * k)`. -/
theorem card_pi_tuple_support_le {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, Fintype (X j)]
    {q : ℕ} (hq1 : 1 ≤ q) (hq : ∀ j : ι, Fintype.card (X j) ≤ q) {S : Finset ι} {k r : ℕ} (hS :
    S.card ≤ k * r) : Fintype.card (∀ j : S, X j) ≤ q ^ (r * k) := by
  rw [Fintype.card_pi]; have hp : ∏ j : S, Fintype.card (X j) ≤ q ^ S.card :=
    (Finset.prod_le_prod (fun j _ ↦ hq j.1)).trans_eq (by simp)
  exact hp.trans (Nat.pow_le_pow_right hq1 (by nlinarith))
private lemma integral_exp_mul_abs_gaussianReal_le (a : ℝ) : ∫ t : ℝ, Real.exp (a * |t|)
    ∂gaussianReal 0 1 ≤ Real.exp (a ^ 2 / 2 + 1) := by
  have hint_pos := integrable_exp_mul_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) a
  have hint_neg := integrable_exp_mul_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) (-a)
  have hpt : ∀ t : ℝ, Real.exp (a * |t|) ≤ Real.exp (a * t) + Real.exp ((-a) * t) := fun t ↦ by
    rcases le_total 0 t with ht | ht; · rw [abs_of_nonneg ht]; linarith [Real.exp_pos ((-a) * t)]
    rw [abs_of_nonpos ht, show a * -t = (-a) * t by ring]; linarith [Real.exp_pos (a * t)]
  have h1 : ∫ t : ℝ, Real.exp (a * t) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
  have h2 : ∫ t : ℝ, Real.exp ((-a) * t) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-a)
  have hint_sum : Integrable (fun t : ℝ ↦ Real.exp (a * t) + Real.exp ((-a) * t))
      (gaussianReal 0 1) := hint_pos.add hint_neg
  exact ((integral_mono (integrable_exp_mul_abs_gaussianReal a) hint_sum
    hpt).trans_eq (by rw [integral_add hint_pos hint_neg, h1, h2]; ring)).trans
    ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf))
private lemma integral_exp_mul_sum_abs_stdGaussianPi_le {ι : Type*} [Fintype ι] (a : ℝ) : ∫ x : ι →
    ℝ, Real.exp (a * ∑ j : ι, |x j|) ∂stdGaussianPi ι ≤ Real.exp ((Fintype.card ι : ℝ) * (a ^ 2 / 2
    + 1)) := by
  rw [(funext fun x ↦ by rw [Finset.mul_sum, Real.exp_sum] :
      (fun x : ι → ℝ ↦ Real.exp (a * ∑ j : ι, |x j|)) = fun x ↦ ∏ j : ι, Real.exp (a * |x j|)),
    stdGaussianPi_def, MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : ι) (t : ℝ) ↦ Real.exp (a * |t|))]; exact ((Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (fun _ _ ↦ integral_exp_mul_abs_gaussianReal_le a)).trans_eq (by simp [← Real.exp_nat_mul]))
private lemma integral_exp_neg_mul_abs_gaussianReal_ge {b : ℝ} (hb : 0 ≤ b) : Real.exp (-16 * b) ≤
    ∫ t : ℝ, Real.exp (-b * |t|) ∂gaussianReal 0 1 := by
  have habs_int : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_gaussianReal 1).mono' continuous_abs.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg t), one_mul]; linarith [Real.add_one_le_exp |t|])
  have hexp_half : Real.exp (1 / 2) ≤ 2 :=
    (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos (1 / 2))).mp
      (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])
  have hexp2 : Real.exp ((1 : ℝ) ^ 2 / 2 + 1) ≤ 16 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ^ 2 / 2 + 1 ≤ 2)).trans
      ((by rw [← Real.exp_nat_mul]; norm_num : Real.exp 2 = (Real.exp (1 / 2)) ^ 4).trans_le
        ((pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4).trans_eq (by norm_num)))
  have habs_le : ∫ t : ℝ, |t| ∂gaussianReal 0 1 ≤ 16 :=
    (integral_mono habs_int (integrable_exp_mul_abs_gaussianReal 1) fun t ↦ by
      dsimp only; rw [one_mul]; linarith [Real.add_one_le_exp |t|]).trans
      ((integral_exp_mul_abs_gaussianReal_le 1).trans hexp2)
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (habs_int.const_mul (-b))
    (by simpa [Function.comp_def] using integrable_exp_mul_abs_gaussianReal (-b))
  rw [integral_const_mul] at hjensen; exact (Real.exp_le_exp.mpr (by nlinarith)).trans hjensen
private lemma norm_integral_exp_sum_centered_stdGaussianPi_ge {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {Φ₀ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c : ℕ} {z : ℂ} (hr : 2
    ≤ r) (hc : 1 ≤ c) (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1))) (hlip : ∀ i : κ,
    IsOneLipschitzL1 (Φ₀ i)) (hzero : ∀ i : κ, Φ₀ i 0 = 0) (hdep : ∀ i : κ, DependsOnCoords (J i)
    (Φ₀ i)) (hcard : ∀ i : κ, (J i).card ≤ r) (hdeg : ∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈
    J i).card ≤ c) : Real.exp (-(16 * (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ) + (Fintype.card ι
    : ℝ))) ≤ ‖∫ x : ι → ℝ, Complex.exp (z * ∑ i : κ, Φ₀ i x) ∂stdGaussianPi ι‖ := by
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc; have hz_le_one : ‖z‖ ≤ 1 := by
    have hr1 : 1 ≤ Real.sqrt ((r : ℝ) - 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    exact hz.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  have hge := norm_condExpFinset_gaussian_ge hr
    (fun i (_ : i ∈ (Finset.univ : Finset κ)) ↦ hlip i) z (Finset.Subset.refl Finset.univ)
    (fun T _ k hkT y ε hε ↦ (condExpFinset_gaussian_ne_zero_and_local_step (s := Finset.univ)
      hr hc hz (fun i _ ↦ hlip i) (fun i _ ↦ hdep i) (fun i _ ↦ hcard i) hdeg T).2 k hkT y ε hε)
    (fun T _ y ↦ (condExpFinset_gaussian_ne_zero_and_local_step (s := Finset.univ)
      hr hc hz (fun i _ ↦ hlip i) (fun i _ ↦ hdep i) (fun i _ ↦ hcard i) hdeg T).1 y) (fun _ ↦ 0)
  rw [condExpFinset_univ, ← stdGaussianPi_def, Finset.sdiff_self, Finset.card_univ,
    (funext fun _ ↦ by simp only [condExpFinset_empty] : (fun y : ι → ℝ ↦ ‖condExpFinset
      (fun _ : ι ↦ gaussianReal 0 1) ∅ (fun w ↦ Complex.exp (z * ∑ i : κ, Φ₀ i w)) y‖) =
      fun y : ι → ℝ ↦ ‖Complex.exp (z * ∑ i : κ, Φ₀ i y)‖), condExpFinset_univ,
    ← stdGaussianPi_def] at hge
  have hint := IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi (s := Finset.univ)
    (fun i _ ↦ hlip i) z
  have hpt_lb : ∀ x : ι → ℝ, Real.exp (-(Fintype.card κ : ℝ) * ∑ j : ι, |x j|) ≤
      ‖Complex.exp (z * ∑ i : κ, Φ₀ i x)‖ := fun x ↦ by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have h1 : -(‖z‖ * ‖∑ i : κ, Φ₀ i x‖) ≤ (z * ∑ i : κ, Φ₀ i x).re := by
      rw [← norm_mul]; exact neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have h2 : ‖∑ i : κ, Φ₀ i x‖ ≤ (Fintype.card κ : ℝ) * ∑ j : ι, |x j| :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
        (hlip i).norm_le_sum_abs_of_zero (hzero i) x).trans (by simp [nsmul_eq_mul]))
    have hnn : 0 ≤ (Fintype.card κ : ℝ) * ∑ j : ι, |x j| :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    nlinarith [norm_nonneg z, norm_nonneg (∑ i : κ, Φ₀ i x)]
  have hprod_lb : Real.exp (-16 * (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)) ≤
      ∫ x : ι → ℝ, Real.exp (-(Fintype.card κ : ℝ) * ∑ j : ι, |x j|) ∂stdGaussianPi ι := by
    rw [(funext fun x ↦ by rw [Finset.mul_sum, Real.exp_sum] :
        (fun x : ι → ℝ ↦ Real.exp (-(Fintype.card κ : ℝ) * ∑ j : ι, |x j|)) =
          fun x ↦ ∏ j : ι, Real.exp (-(Fintype.card κ : ℝ) * |x j|)),
      stdGaussianPi_def, MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : ι) (t : ℝ) ↦ Real.exp (-(Fintype.card κ : ℝ) * |t|)),
      show Real.exp (-16 * (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)) =
        ∏ _j : ι, Real.exp (-16 * (Fintype.card κ : ℝ)) by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; ring]
    exact Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ ↦ integral_exp_neg_mul_abs_gaussianReal_ge (Nat.cast_nonneg _))
  have hint_lb := hprod_lb.trans (integral_mono
    (integrable_exp_mul_sum_abs_stdGaussianPi (-(Fintype.card κ : ℝ))) hint.norm hpt_lb)
  have hpi_le : Real.exp (-(Fintype.card ι : ℝ)) ≤
      Real.exp (-(Fintype.card ι : ℝ) * Real.pi ^ 2 / (32 * (r : ℝ))) :=
    (exp_neg_le_exp_neg_pi_sq_div hr).trans_eq (by congr 1; ring)
  rw [show -(16 * (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ)) =
    -(Fintype.card ι : ℝ) + -16 * (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ) by ring, Real.exp_add]
  exact (mul_le_mul hpi_le hint_lb (Real.exp_pos _).le (Real.exp_pos _).le).trans hge
/-- **Gaussian multi-spin partition function quasi-polynomial approximation on `stdGaussianPi`.** -/
theorem gaussianPi_partition_approx {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ (C_k C_N : ℝ) (p_N :
    ℕ), 0 < C_k ∧ 0 < C_N ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (Φ : κ → (ι →
    ℝ) → ℂ) (J : κ → Finset ι) {r c : ℕ}, 2 ≤ r → 1 ≤ c → ∀ {z : ℂ}, ‖z‖ ≤ (1 - δ) / (6 * (c : ℝ) *
    Real.sqrt ((r : ℝ) - 1)) → (∀ i : κ, IsOneLipschitzL1 (Φ i)) → (∀ i : κ, DependsOnCoords (J i)
    (Φ i)) → (∀ i : κ, (J i).card ≤ r) → (∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤
    c) → ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ (L : ℝ) (N k : ℕ), 0 < L ∧ 1 ≤ k ∧ k ≤ N ∧ (N : ℝ) ≤ C_N *
    (((Fintype.card κ + Fintype.card ι + 2 : ℕ) : ℝ) * (1 - Real.log ε)) ^ p_N ∧ (k : ℝ) ≤ C_k *
    (Real.log ((Fintype.card κ + Fintype.card ι + 2 : ℕ) : ℝ) - Real.log ε) ∧ (2 ≤ Fintype.card κ +
    Fintype.card ι → (k : ℝ) ≤ (2 * C_k) * (Real.log ((Fintype.card κ + Fintype.card ι : ℕ) : ℝ) -
    Real.log ε)) ∧ (∀ w : ℂ, ‖w‖ ≤ (1 - δ)⁻¹ → (partitionTaylorPoly (stdGaussianPi ι) (fun i x ↦
    radialProjBall L (Φ i x - Φ i 0)) z N).eval w ≠ 0) ∧ ApproxRelErr ((partitionTaylorPoly
    (stdGaussianPi ι) (fun i x ↦ radialProjBall L (Φ i x - Φ i 0)) z N).eval 1) (∫ x, Complex.exp
    (z * ∑ i, radialProjBall L (Φ i x - Φ i 0)) ∂stdGaussianPi ι) (ε / 3) ∧ ApproxRelErr
    (Complex.exp (z * ∑ i, Φ i 0) * logTaylorPartitionEst z (fun s t ↦ ∫ x, (∏ l : Fin s,
    radialProjBall L (Φ (t l) x - Φ (t l) 0)) ∂stdGaussianPi ι) k) (∫ x, Complex.exp (z * ∑ i, Φ i
    x) ∂stdGaussianPi ι) ε := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1; let β : ℝ := (1 - δ)⁻¹
  have hβ : 1 < β := one_lt_inv₀ h1δ |>.mpr (by linarith)
  obtain ⟨C_log, hC_log, horders⟩ := exists_logPoly_orders_of_poly_bound hβ
  refine ⟨20 * C_log, (5 * (22 : ℝ) + 1) + 20 * C_log, 4, by positivity, by positivity, ?_⟩
  intro ι κ _ _ _ Φ J r c hr hc z hz hlip hdep hcard hdeg ε hε0 hε1
  let m : ℕ := Fintype.card κ; have hr_r : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  let n : ℕ := Fintype.card ι; have hc_r : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  obtain ⟨S, hS_eq⟩ : ∃ S : ℝ, S = ((m + n + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨L_ε, hLε_eq⟩ : ∃ L_ε : ℝ, L_ε = 1 - Real.log ε := ⟨_, rfl⟩
  have hS_ge : 2 ≤ S := by rw [hS_eq]; push_cast; linarith
  have hLε_ge : 1 ≤ L_ε := by rw [hLε_eq]; linarith [Real.log_nonpos hε0.le hε1.le]
  have hm_le : (m : ℝ) ≤ S := by rw [hS_eq]; push_cast; linarith
  have hn_le : (n : ℝ) ≤ S := by rw [hS_eq]; push_cast; linarith
  have hzw := fun (w : ℂ) (hw : ‖w‖ ≤ β) ↦ zw_bound_of_disc 6 h1δ hc_r hr_r (by norm_num) hz hw
  have hz_le_one : ‖z‖ ≤ 1 := by simpa using (hzw 1 (by simpa using hβ.le)).2
  let Φ₀ : κ → (ι → ℝ) → ℂ := fun i x ↦ Φ i x - Φ i 0
  have hΦ₀_lip : ∀ i : κ, IsOneLipschitzL1 (Φ₀ i) := fun i ↦ (hlip i).sub_apply 0
  have hΦ₀_dep : ∀ i : κ, DependsOnCoords (J i) (Φ₀ i) := fun i ↦
    (hdep i).sub (dependsOnCoords_const (J i) _)
  have hZ0_ge := norm_integral_exp_sum_centered_stdGaussianPi_ge hr hc
    (by simpa using (hzw 1 (by simpa using hβ.le)).1) hΦ₀_lip (fun _ ↦ sub_self _)
    hΦ₀_dep hcard hdeg
  have hZ0_ne : (∫ x, Complex.exp (z * ∑ i, Φ₀ i x) ∂stdGaussianPi ι) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hZ0_ge; linarith [Real.exp_pos (-(16 * (m : ℝ) * (n : ℝ) + (n : ℝ)))]
  let L : ℝ := 20 * S ^ 3 + L_ε; have hL_pos : 0 < L := by positivity
  have hS2 : 4 ≤ S ^ 2 := by nlinarith only [hS_ge]
  have hS3 : 8 ≤ S ^ 3 := by nlinarith only [hS_ge, hS2]
  have hS4 : 16 ≤ S ^ 4 := by nlinarith only [hS_ge, hS3]
  have htrunc_approx : ApproxRelErr
      (∫ x, Complex.exp (z * ∑ i, radialProjBall L (Φ i x - Φ i 0)) ∂stdGaussianPi ι)
      (∫ x, Complex.exp (z * ∑ i, (Φ i x - Φ i 0)) ∂stdGaussianPi ι) (ε / 3) := by
    have hsub := norm_integral_exp_sum_sub_radialProjBall_le_stdGaussianPi (s := Finset.univ)
      (fun i _ ↦ hlip i) hL_pos.le zero_le_one hz_le_one
    have hmgf := integral_exp_mul_sum_abs_stdGaussianPi_le (ι := ι) (1 * (m : ℝ) + 1)
    have hexp_bound : 2 * Real.exp (-L) * Real.exp ((n : ℝ) * ((1 * (m : ℝ) + 1) ^ 2 / 2 + 1)) ≤
        Real.exp (-(16 * (m : ℝ) * (n : ℝ) + (n : ℝ))) * (ε / 6) := by
      have hlog6 : Real.log 6 ≤ 5 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hquad : (1 * (m : ℝ) + 1) ^ 2 / 2 + 1 ≤ 2 * S ^ 2 := by
        nlinarith only [hm_le, hS_ge, hS2]
      have hcube := (mul_le_mul hn_le hquad (by positivity) (by positivity)).trans_eq
        (show S * (2 * S ^ 2) = 2 * S ^ 3 by ring)
      have hmn_le : (m : ℝ) * (n : ℝ) ≤ S ^ 2 := by
        nlinarith only [hm_le, hn_le, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
      have hS2_le_S3 : S ^ 2 ≤ S ^ 3 := by nlinarith only [hS_ge, hS2]
      have hS_le_S3 : S ≤ S ^ 3 := by nlinarith only [hS_ge, hS2_le_S3]
      rw [exp_neg_mul_eps_six_eq hε0]
      refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, ← Real.exp_add])).trans (Real.exp_le_exp.mpr ?_)
      dsimp [L]; linarith only [hlog6, hcube, hmn_le, hS2_le_S3, hS_le_S3, hS3, hn_le, hLε_eq]
    have hsub' : ‖(∫ x, Complex.exp (z * ∑ i, (Φ i x - Φ i 0)) ∂stdGaussianPi ι) -
        ∫ x, Complex.exp (z * ∑ i, radialProjBall L (Φ i x - Φ i 0)) ∂stdGaussianPi ι‖ ≤
        2 * Real.exp (-L) * ∫ x, Real.exp ((1 * (m : ℝ) + 1) * ∑ j, |x j|) ∂stdGaussianPi ι := by
      simpa [Finset.card_univ, m] using hsub
    have hdiff_le : ‖(∫ x, Complex.exp (z * ∑ i, radialProjBall L (Φ i x - Φ i 0)) ∂stdGaussianPi ι)
        - ∫ x, Complex.exp (z * ∑ i, (Φ i x - Φ i 0)) ∂stdGaussianPi ι‖ ≤
        ‖∫ x, Complex.exp (z * ∑ i, (Φ i x - Φ i 0)) ∂stdGaussianPi ι‖ * (ε / 6) := by
      rw [norm_sub_rev]
      exact ((hsub'.trans (mul_le_mul_of_nonneg_left hmgf (by positivity))).trans hexp_bound).trans
        (mul_le_mul_of_nonneg_right hZ0_ge (by positivity))
    refine approxRelErr_of_norm_sub_div_le hZ0_ne ?_
    rw [div_le_iff₀ (norm_pos_iff.mpr hZ0_ne), mul_comm (min _ _)]; exact hdiff_le.trans
      (mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith)) (norm_nonneg _))
  let φL : κ → (ι → ℝ) → ℂ := fun i x ↦ radialProjBall L (Φ i x - Φ i 0)
  have hφL_lip : ∀ i : κ, IsOneLipschitzL1 (φL i) := fun i ↦ (hΦ₀_lip i).radialProjBall hL_pos.le
  have hφL_dep : ∀ i : κ, DependsOnCoords (J i) (φL i) := fun i ↦
    (hΦ₀_dep i).comp (radialProjBall L)
  have hφL_bound : ∀ (i : κ) (x : ι → ℝ), ‖φL i x‖ ≤ L := fun _ _ ↦
    norm_radialProjBall_le hL_pos.le _
  have hlowL : ∀ w : ℂ, ‖w‖ ≤ β → Real.exp (-((m : ℝ) * L + (n : ℝ))) ≤
      ‖∫ x, Complex.exp ((z * w) * ∑ i, φL i x) ∂stdGaussianPi ι‖ := fun w hw ↦ by
    obtain ⟨hlb, _⟩ := norm_integral_exp_sum_bounds_stdGaussianPi hr hc (hzw w hw).1
      hφL_lip hφL_dep hcard hdeg hφL_bound
    have hexp1 : Real.exp (-((m : ℝ) * L)) ≤ Real.exp (-‖z * w‖ * (m : ℝ) * L) := by
      refine Real.exp_le_exp.mpr ?_; have hmL_nn : 0 ≤ (m : ℝ) * L := by positivity
      nlinarith only [hmL_nn, (hzw w hw).2]
    rw [show -((m : ℝ) * L + (n : ℝ)) = -((m : ℝ) * L) + -(n : ℝ) by ring, Real.exp_add]
    exact (mul_le_mul hexp1 (exp_neg_le_exp_neg_pi_sq_div hr)
      (Real.exp_pos _).le (Real.exp_pos _).le).trans hlb
  have hS_le_S4 : S ≤ S ^ 4 := by nlinarith only [hS_ge, hS2, hS3, hS4]
  have hS4L : S ^ 4 ≤ S ^ 4 * L_ε := by nlinarith only [hS4, hLε_ge]
  have hmL_le : (m : ℝ) * L ≤ 21 * S ^ 4 * L_ε := by
    have h1 : (m : ℝ) * L ≤ S * (20 * S ^ 3 + L_ε) :=
      mul_le_mul hm_le le_rfl hL_pos.le (by positivity)
    have h3 : S * L_ε ≤ S ^ 4 * L_ε := mul_le_mul_of_nonneg_right hS_le_S4 (by positivity)
    dsimp [L] at h1 ⊢
    linarith only [h1, show S * (20 * S ^ 3 + L_ε) = 20 * S ^ 4 + S * L_ε by ring, h3, hS4L]
  have hLε_S4L : 16 * L_ε ≤ S ^ 4 * L_ε := mul_le_mul_of_nonneg_right hS4 (zero_le_one.trans hLε_ge)
  obtain ⟨N, k, hk1, hkN, hN_b, hk_b, hpoly_ne, hpoly_ap, hest_ap⟩ :=
    bounded_partition_approx_core (stdGaussianPi ι) (fun i ↦ (hφL_lip i).measurable) hL_pos.le
      hφL_bound hβ hC_log horders (fun w hw ↦ (hzw w hw).2) hlowL (A := 22) (p := 4) hS_ge
      (by norm_num) le_rfl (by norm_num) le_rfl hε0 hε1
      (by rw [← hLε_eq]; push_cast; change (m : ℝ) * L ≤ _; linarith only [hmL_le, hS4, hS4L])
      (by rw [← hLε_eq]; push_cast; change (m : ℝ) * L + (n : ℝ) + 4 + L_ε ≤ _
          linarith only [hmL_le, hn_le, hS_le_S4, hS4, hS4L, hLε_S4L, hLε_ge])
  rw [hS_eq] at hN_b hk_b; have hsh := ((hest_ap.trans hpoly_ap).trans htrunc_approx).mono
    (by linarith only : ε / 3 + ε / 3 + ε / 3 ≤ ε); exact ⟨L, N, k, hL_pos, hk1, hkN, hN_b, hk_b,
    fun hmn2 ↦ log_bound_two_le_sum (by positivity) hε0 hε1 hk_b hmn2,
    hpoly_ne, hpoly_ap, approxRelErr_mul_exp_of_shifted (stdGaussianPi ι) Φ z 0 hsh⟩
/-- **Gaussian multi-spin partition function approximation on `EuclideanSpace ℝ (Fin n)`.** -/
theorem stdGaussian_partition_approx {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ C_k > 0, ∀ {n m r c :
    ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n) → ℂ) (J : Fin m → Finset (Fin n)), 2 ≤ r → 1 ≤ c → ∀
    {z : ℂ}, ‖z‖ ≤ (1 - δ) / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) → (∀ i : Fin m,
    IsEuclideanOneLipschitzL1 (Φ i)) → (∀ i : Fin m, DependsOnEuclideanCoords (J i) (Φ i)) → (∀ i :
    Fin m, (J i).card ≤ r) → (∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c) →
    ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ (L : ℝ) (k : ℕ), 0 < L ∧ 1 ≤ k ∧ (k : ℝ) ≤ C_k * (Real.log ((m + n
    + 2 : ℕ) : ℝ) - Real.log ε) ∧ (2 ≤ m + n → (k : ℝ) ≤ (2 * C_k) * (Real.log ((m + n : ℕ) : ℝ) -
    Real.log ε)) ∧ ApproxRelErr (Complex.exp (z * ∑ i : Fin m, Φ i 0) * logTaylorPartitionEst z
    (fun s t ↦ ∫ x : EuclideanSpace ℝ (Fin n), (∏ l : Fin s, radialProjBall L (Φ (t l) x - Φ (t l)
    0)) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) k) (∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (z
    * ∑ i : Fin m, Φ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ε := by
  obtain ⟨C_k, _, _, hC_k, _, happrox⟩ := gaussianPi_partition_approx hδ0 hδ1
  refine ⟨C_k, hC_k, fun {n m r c} Φ J hr hc {z} hz hlip hdep hcard hdeg {ε} hε0 hε1 ↦ ?_⟩
  let ψ : Fin m → (Fin n → ℝ) → ℂ := fun i x ↦ Φ i (WithLp.toLp 2 x)
  obtain ⟨L, _, k, hL, hk1, _, _, hk_bound, hk_bound2, _, _, herr⟩ := happrox ψ J hr hc hz
    (fun i ↦ (isEuclideanOneLipschitzL1_iff_isOneLipschitzL1 (Φ i)).mp (hlip i))
    (fun i ↦ (dependsOnEuclideanCoords_iff_dependsOnCoords (J i) (Φ i)).mp (hdep i))
    hcard hdeg hε0 hε1; refine ⟨L, k, hL, hk1, by simpa only [Fintype.card_fin] using hk_bound,
    by simpa only [Fintype.card_fin] using hk_bound2, ?_⟩
  have h0 : ∀ i : Fin m, ψ i 0 = Φ i 0 := fun _ ↦ rfl
  have hint_main := integral_stdGaussian_eq_integral_stdGaussianPi (Fin n)
    (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (z * ∑ i : Fin m, Φ i x))
  have hint_mom : ∀ (s : ℕ) (t : Fin s → Fin m),
      (∫ x : EuclideanSpace ℝ (Fin n), (∏ l : Fin s, radialProjBall L (Φ (t l) x - Φ (t l) 0))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ x : Fin n → ℝ, (∏ l : Fin s, radialProjBall L (ψ (t l) x - ψ (t l) 0))
        ∂stdGaussianPi (Fin n) := fun _ _ ↦ integral_stdGaussian_eq_integral_stdGaussianPi (Fin n) _
  simpa only [h0, hint_main, hint_mom] using herr
/-- The ambient dimension `Fintype.card S_t` of the union `S_t` (`s ≤ k`) is at most `k * r`. -/
theorem card_tuple_support_subtype_le {ι κ : Type*} [DecidableEq ι] {J : κ → Finset ι} {r : ℕ}
    (hcard : ∀ i : κ, (J i).card ≤ r) {s k : ℕ} (hsk : s ≤ k) (t : Fin s → κ) : Fintype.card
    (Finset.univ.biUnion fun l : Fin s ↦ J (t l)) ≤ k * r := by
  rw [Fintype.card_coe]; exact card_biUnion_tuple_le hcard hsk t
/-- Reduction of `∫ x : ι → ℝ, ∏ l : Fin s, ψ (t l) x ∂stdGaussianPi ι` to `stdGaussianPi S_t`. -/
theorem integral_prod_tuple_eq_integral_stdGaussianPi_subtype {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {ψ : κ → (ι → ℝ) → ℂ} (hlip : ∀ i : κ, IsOneLipschitzL1 (ψ i)) {J : κ → Finset
    ι} (hdep : ∀ i : κ, DependsOnCoords (J i) (ψ i)) {s : ℕ} (t : Fin s → κ) : ∫ x : ι → ℝ, (∏ l :
    Fin s, ψ (t l) x) ∂stdGaussianPi ι = ∫ y : (Finset.univ.biUnion fun l : Fin s ↦ J (t l)) → ℝ,
    (∏ l : Fin s, ψ (t l) (Function.updateFinset 0 _ y)) ∂stdGaussianPi (Finset.univ.biUnion fun l
    : Fin s ↦ J (t l)) := by
  have hint := IsOneLipschitzL1.integrable_finset_prod_stdGaussianPi (s := Finset.univ)
    (fun l _ ↦ hlip (t l)); rw [stdGaussianPi_def] at hint; rw [stdGaussianPi_def,
    stdGaussianPi_def]; exact integral_prod_tuple_eq_integral_updateFinset
    (fun _ : ι ↦ gaussianReal 0 1) hdep t hint 0
/-- Reduction of radially truncated `s`-tuple Gaussian moments (`0 ≤ L`) to `stdGaussianPi S_t`. -/
theorem integral_prod_tuple_radialProjBall_eq_integral_stdGaussianPi_subtype {ι κ : Type*} [Fintype
    ι] [DecidableEq ι] {Φ : κ → (ι → ℝ) → ℂ} (hlip : ∀ i : κ, IsOneLipschitzL1 (Φ i)) {J : κ →
    Finset ι} (hdep : ∀ i : κ, DependsOnCoords (J i) (Φ i)) {L : ℝ} (hL : 0 ≤ L) {s : ℕ} (t : Fin s
    → κ) : ∫ x : ι → ℝ, (∏ l : Fin s, radialProjBall L (Φ (t l) x - Φ (t l) 0)) ∂stdGaussianPi ι =
    ∫ y : (Finset.univ.biUnion fun l : Fin s ↦ J (t l)) → ℝ, (∏ l : Fin s, radialProjBall L (Φ (t
    l) (Function.updateFinset 0 _ y) - Φ (t l) 0)) ∂stdGaussianPi (Finset.univ.biUnion fun l : Fin
    s ↦ J (t l)) :=
  integral_prod_tuple_eq_integral_stdGaussianPi_subtype
    (fun i ↦ ((hlip i).sub_apply 0).radialProjBall hL)
    (fun i ↦ ((hdep i).sub (dependsOnCoords_const (J i) (Φ i 0))).comp (radialProjBall L)) t
/-- Concrete non-degenerate two-spin Boolean witness (`δ = 1 / 2`, `ε = 1 / 4`, `r = 2`, `c = 2`,
`n = 2`, `m = 2`, `z = 1 / 12`) jointly satisfying `discrete_partition_approx`. -/
theorem exists_discrete_partition_approx_witness : ∃ (C_k : ℝ) (μ : Fin 2 → Measure Bool) (_ : ∀ j,
    IsProbabilityMeasure (μ j)) (Φ : Fin 2 → (Fin 2 → Bool) → ℂ) (x₀ : Fin 2 → Bool) (z : ℂ) (N k :
    ℕ), 0 < C_k ∧ 1 ≤ k ∧ k ≤ N ∧ (k : ℝ) ≤ C_k * (Real.log 6 - Real.log (1 / 4)) ∧ (∀ w : ℂ, ‖w‖ ≤
    2 → (partitionTaylorPoly (Measure.pi μ) (fun i x ↦ Φ i x - Φ i x₀) z N).eval w ≠ 0) ∧
    ApproxRelErr (Complex.exp (z * ∑ i : Fin 2, Φ i x₀) * logTaylorPartitionEst z (fun s t ↦ ∫ x,
    (∏ l : Fin s, (Φ (t l) x - Φ (t l) x₀)) ∂Measure.pi μ) k) (∫ x, Complex.exp (z * ∑ i : Fin 2, Φ
    i x) ∂Measure.pi μ) (1 / 4) := by
  obtain ⟨C_k, _, _, hC_k, _, happrox⟩ :=
    discrete_partition_approx (δ := 1 / 2) (by norm_num) (by norm_num)
  let μ₀ : Measure Bool := Measure.uniformOfFinset Finset.univ
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    dsimp [μ₀]; rw [Measure.uniformOfFinset_apply]; simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  let μ : Fin 2 → Measure Bool := fun _ ↦ μ₀; let J : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0, 1}]
  let Φ : Fin 2 → (Fin 2 → Bool) → ℂ := ![fun x ↦ if x 0 && x 1 then 1 else 0,
    fun x ↦ if x 0 != x 1 then Complex.I else 0]
  let z : ℂ := (1 / 12 : ℝ); let x₀ : Fin 2 → Bool := fun _ ↦ false
  have hz_bound : ‖z‖ ≤ (1 - (1 / 2 : ℝ)) / (3 * (2 : ℝ) * Real.sqrt ((2 : ℝ) - 1)) := by
    dsimp [z]; rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hlip : ∀ i : Fin 2, IsHammingOneLipschitz (Φ i) := fun i ↦ by
    rw [isHammingOneLipschitz_iff]; intro x y _ _; fin_cases i <;> dsimp [Φ] <;> split_ifs <;> simp
  have hdep : ∀ i : Fin 2, DependsOnCoords (J i) (Φ i) := fun i ↦ by
    rw [dependsOnCoords_iff]; intro x y hxy
    fin_cases i <;> simp [Φ, hxy 0 (by simp [J]), hxy 1 (by simp [J])]
  obtain ⟨N, k, hk1, hkN, _, hk_bound, _, hpoly_ne, _, hest_approx⟩ :=
    happrox μ Φ J (r := 2) (c := 2) (by norm_num) (by norm_num) hz_bound
      (fun _ ↦ Measurable.of_discrete) hlip hdep (fun i ↦ by fin_cases i <;> decide)
      (fun j ↦ by fin_cases j <;> decide) x₀ (ε := 1 / 4) (by norm_num) (by norm_num)
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hpoly_ne; exact ⟨C_k, μ, fun _ ↦ hμ₀, Φ, x₀, z,
    N, k, hC_k, hk1, hkN, by simpa using hk_bound, hpoly_ne, hest_approx⟩
end Papers.arxiv_2406_04179
