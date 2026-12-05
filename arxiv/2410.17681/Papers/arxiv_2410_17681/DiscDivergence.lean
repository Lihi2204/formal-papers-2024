module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.DiscExpansions

import Papers.arxiv_2410_17681.BesselZeros

/-!
# Endpoint Decay Conjectures, Disk `L^1` Divergence, and Alternating Cesàro Bounds

Formalization of the endpoint decay conjectures and conditional `L^1(B_1)` divergence result
(`conc.tex`, lines 18--80) together with the unconditional alternating Cesàro bound for
`J_1(j_m) / √j_m` (`sdthm.tex`, Remark, lines 88--126) from Acosta Babb, *A partial converse to
the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero* (`arXiv:2410.17681v1`),
proved under standard Lean axioms.

1. **Endpoint decay conjectures**: `BesselDecayEndpointConjecture` (`\label{conj:decay}`,
   formalized as a `Prop` predicate corresponding to the order-zero endpoint decay statement) and
   `BesselDecayParityConjecture`.
2. **Conditional `L^1(B_1)` divergence**:
   `exists_integrableOn_ball_besselFourierPartialSum2D_diverges` and its
   sequential specialization `exists_integrableOn_ball_besselFourierPartialSum2D_diverges_seq`
   for arbitrary index sequences `M_k, N_k → ∞`.
3. **Alternating Cesàro remark (`sdthm.tex`, lines 88--126)**: unconditional uniform bounds on
   `∑_{m=1}^M (1 - m / (M + 1)) J_1(j_m) / √j_m` via sign alternation and strict decrease of
   `|J_1(j_m)|`.

## Main declarations (`Papers.arxiv_2410_17681`)

* `BesselDecayEndpointConjecture`, `besselDecayEndpointConjecture_def`,
  `besselDecayEndpointConjecture_iff`.
* `BesselDecayParityConjecture`, `besselDecayParityConjecture_def`,
  `besselDecayParityConjecture_iff`.
* `exists_integrableOn_ball_besselFourierPartialSum2D_diverges`,
  `exists_integrableOn_ball_besselFourierPartialSum2D_diverges_seq`.
* `sum_cesaro_besselJ_one_div_sqrt_mem_Icc`,
  `exists_abs_sum_cesaro_besselJ_one_div_sqrt_le`.

## Source correspondence

* `conc.tex`:
  - `\label{conj:decay}` (lines 18--24): `BesselDecayEndpointConjecture`.
  - `\label{conj:evenodd}` (lines 29--35): `BesselDecayParityConjecture`.
  - `\label{prop:L1div}` (lines 45--80):
    `exists_integrableOn_ball_besselFourierPartialSum2D_diverges`,
    `exists_integrableOn_ball_besselFourierPartialSum2D_diverges_seq`.
* `sdthm.tex` (Remark, lines 88--126):
  `sum_cesaro_besselJ_one_div_sqrt_mem_Icc`,
  `exists_abs_sum_cesaro_besselJ_one_div_sqrt_le`.

## Formalization Notes

* In `conc.tex` lines 54, 57, and 77 (`arXiv:2410.17681v1`), the proof of `\label{prop:L1div}`
  writes `a_m = 1 / \log m` (undefined at `m = 1`, here shifted cleanly to `1 / \log (m + 2)`),
  treats only the odd-nonzero branch while leaving the `k = 1` coefficient implicit (`2m + 1 ≥ 3`
  for `m ≥ 1`), prints the swapped subscript `S_{N, M}` in place of `S_{M, N}`, and writes
  `\sqrt{j_{0, 2m+1}}` in place of `\sqrt{j_{0, m}}` with an omitted `2π` polar area factor. The
  formal proof handles both disjunction branches of `BesselDecayParityConjecture` and isolates the
  `k = 1` term cleanly.
-/

public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### 1. Endpoint Decay Conjectures and Disk `L^1` Divergence -/

/-- Endpoint decay conjecture: for every nonnegative null sequence
`a : ℕ → ℝ`, there exists `f` with `x f(x) ∈ L¹([0, 1])` whose order-zero Bessel--Fourier
coefficients satisfy `a_m ≤ f_m / √j_m → 0` as `m → ∞`. -/
def BesselDecayEndpointConjecture : Prop :=
  ∀ a : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → a m ≤ besselFourierCoeff f m / √(besselJZero m)) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / √(besselJZero m)) atTop (𝓝 0)

/-- Unfolding formula for `Papers.arxiv_2410_17681.BesselDecayEndpointConjecture`. -/
lemma besselDecayEndpointConjecture_def :
    BesselDecayEndpointConjecture =
      ∀ a : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
          (∀ m : ℕ, 1 ≤ m → a m ≤ besselFourierCoeff f m / √(besselJZero m)) ∧
          Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / √(besselJZero m)) atTop (𝓝 0) := by
  rfl

@[simp, grind =]
theorem besselDecayEndpointConjecture_iff :
    BesselDecayEndpointConjecture ↔
      ∀ a : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
          (∀ m : ℕ, 1 ≤ m → a m ≤ besselFourierCoeff f m / √(besselJZero m)) ∧
          Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / √(besselJZero m)) atTop (𝓝 0) := by
  rfl

/-- Parity endpoint decay conjecture: strengthened endpoint conjecture
asking that `f` can additionally be chosen with either all positive even coefficients vanishing
(`f_{2m} = 0` and `f_{2m+1} ≥ √j_m a_m` for `m ≥ 1`) or all `2m + 1` coefficients vanishing
(`f_{2m} ≥ √j_m a_m` and `f_{2m+1} = 0` for `m ≥ 1`). -/
def BesselDecayParityConjecture : Prop :=
  ∀ a : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧
        √(besselJZero m) * a m ≤ besselFourierCoeff f (2 * m + 1)) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / √(besselJZero m))
        atTop (𝓝 0)) ∨
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → √(besselJZero m) * a m ≤ besselFourierCoeff f (2 * m) ∧
        besselFourierCoeff f (2 * m + 1) = 0) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / √(besselJZero m))
        atTop (𝓝 0))

/-- Unfolding formula for `Papers.arxiv_2410_17681.BesselDecayParityConjecture`. -/
lemma besselDecayParityConjecture_def :
    BesselDecayParityConjecture =
      ∀ a : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
        (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
          (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧
            √(besselJZero m) * a m ≤ besselFourierCoeff f (2 * m + 1)) ∧
          Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / √(besselJZero m))
            atTop (𝓝 0)) ∨
        (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
          (∀ m : ℕ, 1 ≤ m → √(besselJZero m) * a m ≤ besselFourierCoeff f (2 * m) ∧
            besselFourierCoeff f (2 * m + 1) = 0) ∧
          Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / √(besselJZero m))
            atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem besselDecayParityConjecture_iff :
    BesselDecayParityConjecture ↔
      ∀ a : ℕ → ℝ, (∀ m : ℕ, 1 ≤ m → 0 ≤ a m) → Tendsto a atTop (𝓝 0) →
        (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
          (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧
            √(besselJZero m) * a m ≤ besselFourierCoeff f (2 * m + 1)) ∧
          Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / √(besselJZero m))
            atTop (𝓝 0)) ∨
        (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1) ∧
          (∀ m : ℕ, 1 ≤ m → √(besselJZero m) * a m ≤ besselFourierCoeff f (2 * m) ∧
            besselFourierCoeff f (2 * m + 1) = 0) ∧
          Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / √(besselJZero m))
            atTop (𝓝 0)) := by
  rfl

private lemma tendsto_sum_inv_mul_log_atTop :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.Icc 1 K, 1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)))
      atTop atTop := by
  have hlog_pos : ∀ x : ℝ, 3 ≤ x → 0 < Real.log x := fun x hx ↦
    Real.log_pos (by linarith)
  have hcont_range : ∀ a b : ℝ, 3 ≤ a → a ≤ b →
      ContinuousOn (fun x : ℝ ↦ 1 / (x * Real.log x)) (Icc a b) := fun a b _ _ ↦
    continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦
      (by linarith [hx.1] : x ≠ 0)))
      fun x hx ↦ mul_ne_zero (by linarith [hx.1]) (hlog_pos x (by linarith [hx.1])).ne'
  have hftc : ∀ K : ℕ,
      ∫ x in (3 : ℝ)..((K : ℝ) + 3), 1 / (x * Real.log x) =
        Real.log (Real.log ((K : ℝ) + 3)) - Real.log (Real.log 3) := fun K ↦ by
    have hle : (3 : ℝ) ≤ (K : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hderiv : ∀ x ∈ uIcc (3 : ℝ) ((K : ℝ) + 3),
        HasDerivAt (fun t ↦ Real.log (Real.log t)) (1 / (x * Real.log x)) x := fun x hx ↦ by
      rw [uIcc_of_le hle] at hx
      refine ((Real.hasDerivAt_log (by linarith [hx.1])).log
        (hlog_pos x hx.1).ne').congr_deriv ?_
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_range 3 ((K : ℝ) + 3) le_rfl hle).intervalIntegrable_of_Icc hle)
  have hsplit : ∀ K : ℕ,
      ∫ x in (3 : ℝ)..((K : ℝ) + 3), 1 / (x * Real.log x) =
        ∑ m ∈ Finset.Icc 1 K, ∫ x in ((m : ℝ) + 2)..((m : ℝ) + 3), 1 / (x * Real.log x) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hi1 : IntervalIntegrable (fun x ↦ 1 / (x * Real.log x)) volume 3 ((K : ℝ) + 3) :=
        (hcont_range 3 ((K : ℝ) + 3) le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) K])
          ).intervalIntegrable_of_Icc (by linarith [Nat.cast_nonneg (α := ℝ) K])
      have hi2 : IntervalIntegrable (fun x ↦ 1 / (x * Real.log x)) volume
          ((K : ℝ) + 3) (((K + 1 : ℕ) : ℝ) + 3) :=
        (hcont_range ((K : ℝ) + 3) (((K + 1 : ℕ) : ℝ) + 3)
          (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by push_cast; linarith)
          ).intervalIntegrable_of_Icc (by push_cast; linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ih,
        show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), add_comm]
      congr 2
      push_cast; ring
  have hterm_le : ∀ m : ℕ, 1 ≤ m →
      ∫ x in ((m : ℝ) + 2)..((m : ℝ) + 3), 1 / (x * Real.log x) ≤
        1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hle : (m : ℝ) + 2 ≤ (m : ℝ) + 3 := by linarith
    have hm3 : (3 : ℝ) ≤ (m : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (g := fun _ : ℝ ↦ 1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)))
      hle ((hcont_range ((m : ℝ) + 2) ((m : ℝ) + 3) hm3 hle).intervalIntegrable_of_Icc hle)
      intervalIntegrable_const fun x hx ↦ by
        have hm2_pos : 0 < (m : ℝ) + 2 := by positivity
        have hlog_m : 0 < Real.log ((m : ℝ) + 2) := hlog_pos ((m : ℝ) + 2) hm3
        have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log x := Real.log_le_log hm2_pos hx.1
        have hden_le : (m : ℝ) * Real.log ((m : ℝ) + 2) ≤ x * Real.log x :=
          mul_le_mul (by linarith [hx.1]) hlog_le hlog_m.le (by linarith [hx.1])
        exact one_div_le_one_div_of_le (mul_pos hm_pos hlog_m) hden_le
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (m : ℝ) + 3 - ((m : ℝ) + 2) = 1 by ring, one_mul]
  have hlower : ∀ K : ℕ,
      Real.log (Real.log ((K : ℝ) + 3)) - Real.log (Real.log 3) ≤
        ∑ m ∈ Finset.Icc 1 K, 1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)) := fun K ↦ by
    rw [← hftc K, hsplit K]
    exact Finset.sum_le_sum fun m hm ↦ hterm_le m (Finset.mem_Icc.mp hm).1
  have hlog_lim :
      Tendsto (fun K : ℕ ↦ Real.log (Real.log ((K : ℝ) + 3)) - Real.log (Real.log 3))
        atTop atTop := by
    have hlog2 : Tendsto (fun K : ℕ ↦ Real.log (Real.log ((K : ℝ) + 3))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlog2 (B + Real.log (Real.log 3))
    exact ⟨N, fun K hK ↦ by linarith [hN K hK]⟩
  exact tendsto_atTop_mono hlower hlog_lim

private lemma radial_partialSum_abs_integral_eq {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) (M N : ℕ) :
    2 * π * |∑ m ∈ Finset.Icc 1 M,
        besselFourierCoeff g m * besselJ 1 (besselJZero m) / besselJZero m| ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖besselFourierPartialSum2D (fun q ↦ (g ‖q‖ : ℂ)) M N x‖ := by
  have h0_cont : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hint_term : ∀ m : ℕ,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (besselFourierCoeff g m : ℂ) * (besselJ 0 (besselJZero m * ‖x‖) : ℂ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun m ↦
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (h0_cont.comp (continuous_const.mul continuous_norm)))
      ).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hnorm_le : ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        besselFourierPartialSum2D (fun q ↦ (g ‖q‖ : ℂ)) M N x‖ ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖besselFourierPartialSum2D (fun q ↦ (g ‖q‖ : ℂ)) M N x‖ :=
    norm_integral_le_integral_norm _
  have hint_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        besselFourierPartialSum2D (fun q ↦ (g ‖q‖ : ℂ)) M N x =
      ((2 * π * ∑ m ∈ Finset.Icc 1 M,
        besselFourierCoeff g m * besselJ 1 (besselJZero m) / besselJZero m : ℝ) : ℂ) := by
    have hcongr : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          besselFourierPartialSum2D (fun q ↦ (g ‖q‖ : ℂ)) M N x =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∑ m ∈ Finset.Icc 1 M,
          (besselFourierCoeff g m : ℂ) * (besselJ 0 (besselJZero m * ‖x‖) : ℂ) :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦
        besselFourierPartialSum2D_radial_eq hg M N x
    rw [hcongr, integral_finsetSum (Finset.Icc 1 M) fun m _ ↦ hint_term m]
    have hterm_eq : ∀ m ∈ Finset.Icc 1 M,
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (besselFourierCoeff g m : ℂ) * (besselJ 0 (besselJZero m * ‖x‖) : ℂ) =
          ((2 * π * (besselFourierCoeff g m * besselJ 1 (besselJZero m) /
            besselJZero m) : ℝ) : ℂ) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [integral_const_mul]
      have hreal : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
            besselJ 0 (besselJZero m * ‖x‖))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        ((h0_cont.comp (continuous_const.mul continuous_norm)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
      have hcomp : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (besselJ 0 (besselJZero m * ‖x‖) : ℂ) =
          ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            besselJ 0 (besselJZero m * ‖x‖) : ℝ) : ℂ) := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.integral_comp_comm hreal
      rw [hcomp, setIntegral_ball_besselJ_zero_eq hm1]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm_eq, ← Complex.ofReal_sum, ← Finset.mul_sum]
  rw [hint_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pi_pos] at hnorm_le
  exact hnorm_le

private lemma tendsto_abs_partialSum_oneD_atTop_of_parity
    (s κ : ℝ) (hs : |s| = 1) (hκ : 0 < κ)
    (t : ℕ → ℝ)
    (ht_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ s * t k)
    (K : ℕ → ℕ) (hK_lim : Tendsto K atTop atTop)
    (hK_sum : ∀ M : ℕ, 3 ≤ M →
      κ * ∑ m ∈ Finset.Icc 1 (K M), 1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)) ≤
        ∑ k ∈ Finset.Icc 2 M, s * t k) :
    Tendsto (fun M : ℕ ↦ |∑ k ∈ Finset.Icc 1 M, t k|) atTop atTop := by
  have hlower : ∀ᶠ M : ℕ in atTop,
      κ * ∑ m ∈ Finset.Icc 1 (K M), 1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)) - |t 1| ≤
        |∑ k ∈ Finset.Icc 1 M, t k| := by
    filter_upwards [eventually_ge_atTop 3] with M hM
    have hsplit : ∑ k ∈ Finset.Icc 1 M, t k = t 1 + ∑ k ∈ Finset.Icc 2 M, t k := by
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have hscale : |∑ k ∈ Finset.Icc 1 M, t k| =
        |s * t 1 + ∑ k ∈ Finset.Icc 2 M, s * t k| := by
      rw [hsplit, ← Finset.mul_sum, ← mul_add, abs_mul, hs, one_mul]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 M, s * t k :=
      Finset.sum_nonneg fun k hk ↦ ht_nonneg k (Finset.mem_Icc.mp hk).1
    have htri : (∑ k ∈ Finset.Icc 2 M, s * t k) - |t 1| ≤
        |s * t 1 + ∑ k ∈ Finset.Icc 2 M, s * t k| := by
      have h1 := abs_sub_abs_le_abs_sub (∑ k ∈ Finset.Icc 2 M, s * t k) (-(s * t 1))
      rw [abs_neg, abs_mul, hs, one_mul, abs_of_nonneg hsum_nn, sub_neg_eq_add, add_comm] at h1
      exact h1
    rw [hscale]
    linarith [hK_sum M hM]
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      κ * ∑ m ∈ Finset.Icc 1 (K M), 1 / ((m : ℝ) * Real.log ((m : ℝ) + 2)) - |t 1|)
      atTop atTop := by
    have hmul := (tendsto_sum_inv_mul_log_atTop.comp hK_lim).const_mul_atTop hκ
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hmul (B + |t 1|)
    exact ⟨N, fun M hM ↦ by dsimp only [Function.comp_apply] at hN; linarith [hN M hM]⟩
  exact tendsto_atTop_mono' atTop hlower hlim_rhs

private lemma coeff_term_lower_bound {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hc_bd : ∀ k : ℕ, 1 ≤ k → c / √(besselJZero k) ≤ |besselJ 1 (besselJZero k)|)
    (hC_bd : ∀ k : ℕ, 1 ≤ k → besselJZero k ≤ C * (k : ℝ))
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hk3m : k ≤ 3 * m)
    {coeff : ℝ} (hcoeff : √(besselJZero m) / Real.log ((m : ℝ) + 2) ≤ coeff) :
    c / (3 * C) ^ (3 / 2 : ℝ) * (1 / ((m : ℝ) * Real.log ((m : ℝ) + 2))) ≤
      coeff * |besselJ 1 (besselJZero k)| / besselJZero k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log ((m : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hj_k_pos : 0 < besselJZero k := besselJZero_pos hk
  have hsqrt_m : √(m : ℝ) ≤ √(besselJZero m) := sqrt_le_sqrt (natCast_lt_besselJZero hm).le
  have hjk_le : besselJZero k ≤ 3 * C * (m : ℝ) := by
    have hk_real : (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hk3m
    calc besselJZero k ≤ C * (k : ℝ) := hC_bd k hk
      _ ≤ C * (3 * (m : ℝ)) := mul_le_mul_of_nonneg_left hk_real hC.le
      _ = 3 * C * (m : ℝ) := by ring
  have hj32 :
      besselJZero k * √(besselJZero k) ≤ (3 * C) ^ (3 / 2 : ℝ) * ((m : ℝ) * √(m : ℝ)) := by
    have hpow_k : besselJZero k * √(besselJZero k) = (besselJZero k) ^ (3 / 2 : ℝ) := by
      rw [sqrt_eq_rpow]
      nth_rw 1 [← rpow_one (besselJZero k)]
      rw [← rpow_add hj_k_pos, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    have hm32 : (m : ℝ) * √(m : ℝ) = (m : ℝ) ^ (3 / 2 : ℝ) := by
      rw [sqrt_eq_rpow]
      nth_rw 1 [← rpow_one (m : ℝ)]
      rw [← rpow_add hm_pos, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    rw [hpow_k, hm32, ← mul_rpow (by positivity) hm_pos.le]
    exact rpow_le_rpow hj_k_pos.le hjk_le (by norm_num)
  have hstep1 :
      √(m : ℝ) * (1 / Real.log ((m : ℝ) + 2)) * (c / √(besselJZero k)) / besselJZero k ≤
        coeff * |besselJ 1 (besselJZero k)| / besselJZero k := by
    have h1 : √(m : ℝ) * (1 / Real.log ((m : ℝ) + 2)) ≤ coeff := by
      have hdiv :
          √(m : ℝ) / Real.log ((m : ℝ) + 2) ≤
            √(besselJZero m) / Real.log ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_right hsqrt_m hlog_pos.le
      rw [mul_one_div]
      exact hdiv.trans hcoeff
    have hnn1 : 0 ≤ √(m : ℝ) * (1 / Real.log ((m : ℝ) + 2)) := by positivity
    have hnn2 : 0 ≤ c / √(besselJZero k) := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul h1 (hc_bd k hk) hnn2 (hnn1.trans h1))
      hj_k_pos.le
  have hstep2 : c / (3 * C) ^ (3 / 2 : ℝ) * (1 / ((m : ℝ) * Real.log ((m : ℝ) + 2))) ≤
      √(m : ℝ) * (1 / Real.log ((m : ℝ) + 2)) * (c / √(besselJZero k)) / besselJZero k := by
    have hsqrt_m_pos : 0 < √(m : ℝ) := sqrt_pos.mpr hm_pos
    have hj_sqrt_pos : 0 < √(besselJZero k) := sqrt_pos.mpr hj_k_pos
    have hrew1 : c / (3 * C) ^ (3 / 2 : ℝ) * (1 / ((m : ℝ) * Real.log ((m : ℝ) + 2))) =
        c * √(m : ℝ) /
          ((3 * C) ^ (3 / 2 : ℝ) * ((m : ℝ) * √(m : ℝ)) * Real.log ((m : ℝ) + 2)) := by
      field_simp [hm_pos.ne', hlog_pos.ne', hsqrt_m_pos.ne']
    have hrew2 :
        √(m : ℝ) * (1 / Real.log ((m : ℝ) + 2)) * (c / √(besselJZero k)) / besselJZero k =
          c * √(m : ℝ) / (besselJZero k * √(besselJZero k) * Real.log ((m : ℝ) + 2)) := by
      field_simp [hlog_pos.ne', hj_sqrt_pos.ne', hj_k_pos.ne']
    rw [hrew1, hrew2]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right hj32 hlog_pos.le
  exact hstep2.trans hstep1

private lemma tendsto_abs_partialSum_odd_branch {g : ℝ → ℝ}
    (hcoeff : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff g (2 * m) = 0 ∧
      √(besselJZero m) * (1 / Real.log ((m : ℝ) + 2)) ≤ besselFourierCoeff g (2 * m + 1)) :
    Tendsto (fun M : ℕ ↦
      |∑ m ∈ Finset.Icc 1 M,
        besselFourierCoeff g m * besselJ 1 (besselJZero m) / besselJZero m|)
      atTop atTop := by
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_le_abs_besselJ_one_besselJZero
  obtain ⟨C, hC_pos, hC_bd⟩ := besselJZero_le_mul
  set κ : ℝ := c / (3 * C) ^ (3 / 2 : ℝ)
  let t : ℕ → ℝ := fun k ↦ besselFourierCoeff g k * besselJ 1 (besselJZero k) / besselJZero k
  have ht_nn : ∀ k : ℕ, 2 ≤ k → 0 ≤ (1 : ℝ) * t k := fun k hk2 ↦ by
    rw [one_mul]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have heq0 : besselFourierCoeff g (m + m) = 0 := by
        simpa [two_mul] using (hcoeff m hm).1
      dsimp only [t]; rw [heq0, zero_mul, zero_div]
    · have hm : 1 ≤ m := by omega
      have hj_pos : 0 < besselJZero (2 * m + 1) := besselJZero_pos (by omega)
      have hJ1_pos : 0 < besselJ 1 (besselJZero (2 * m + 1)) :=
        (besselJ_one_besselJZero_alternating (2 * m + 1) (by omega)).2 ⟨m, rfl⟩
      have hlog_nn : 0 ≤ 1 / Real.log ((m : ℝ) + 2) :=
        div_nonneg zero_le_one (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).le
      have hg_nn : 0 ≤ besselFourierCoeff g (2 * m + 1) :=
        (mul_nonneg (sqrt_nonneg _) hlog_nn).trans (hcoeff m hm).2
      dsimp only [t]; positivity
  refine tendsto_abs_partialSum_oneD_atTop_of_parity 1 κ (by norm_num)
    (by positivity) t ht_nn (fun M ↦ (M - 1) / 2) ?_ ?_
  · exact tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B + 1, fun M hM ↦ by omega⟩
  · intro M _
    let K : ℕ := (M - 1) / 2
    have hterm_K : ∀ m ∈ Finset.Icc 1 K,
        κ * (1 / ((m : ℝ) * Real.log ((m : ℝ) + 2))) ≤ (1 : ℝ) * t (2 * m + 1) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hJ1_pos : 0 < besselJ 1 (besselJZero (2 * m + 1)) :=
        (besselJ_one_besselJZero_alternating (2 * m + 1) (by omega)).2 ⟨m, rfl⟩
      have h_eq : (1 : ℝ) * t (2 * m + 1) =
          besselFourierCoeff g (2 * m + 1) * |besselJ 1 (besselJZero (2 * m + 1))| /
            besselJZero (2 * m + 1) := by
        dsimp only [t]; rw [one_mul, abs_of_pos hJ1_pos]
      rw [h_eq]
      refine coeff_term_lower_bound hc_pos hC_pos hc_bd hC_bd hm1 (by omega) (by omega) ?_
      simpa only [mul_one_div] using (hcoeff m hm1).2
    have hsum_img : ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) * t (2 * m + 1) ≤
        ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) * t k := by
      have hinj : ∀ m₁ ∈ Finset.Icc 1 K, ∀ m₂ ∈ Finset.Icc 1 K,
          2 * m₁ + 1 = 2 * m₂ + 1 → m₁ = m₂ := fun _ _ _ _ h ↦ by omega
      rw [← Finset.sum_image (f := fun k ↦ (1 : ℝ) * t k) (g := fun m ↦ 2 * m + 1) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦ ?_)
      · rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        have hm1 := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [K] at hm1; omega⟩
      · exact ht_nn k (Finset.mem_Icc.mp hk).1
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_K).trans hsum_img

private lemma tendsto_abs_partialSum_even_branch {g : ℝ → ℝ}
    (hcoeff : ∀ m : ℕ, 1 ≤ m →
      √(besselJZero m) * (1 / Real.log ((m : ℝ) + 2)) ≤ besselFourierCoeff g (2 * m) ∧
        besselFourierCoeff g (2 * m + 1) = 0) :
    Tendsto (fun M : ℕ ↦
      |∑ m ∈ Finset.Icc 1 M,
        besselFourierCoeff g m * besselJ 1 (besselJZero m) / besselJZero m|)
      atTop atTop := by
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_le_abs_besselJ_one_besselJZero
  obtain ⟨C, hC_pos, hC_bd⟩ := besselJZero_le_mul
  set κ : ℝ := c / (3 * C) ^ (3 / 2 : ℝ)
  let t : ℕ → ℝ := fun k ↦ besselFourierCoeff g k * besselJ 1 (besselJZero k) / besselJZero k
  have ht_nn : ∀ k : ℕ, 2 ≤ k → 0 ≤ (-1 : ℝ) * t k := fun k hk2 ↦ by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have hj_pos : 0 < besselJZero (2 * m) := besselJZero_pos (by omega)
      have hJ1_neg : besselJ 1 (besselJZero (2 * m)) < 0 :=
        (besselJ_one_besselJZero_alternating (2 * m) (by omega)).1 ⟨m, by ring⟩
      have hlog_nn : 0 ≤ 1 / Real.log ((m : ℝ) + 2) :=
        div_nonneg zero_le_one (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).le
      have hg_nn : 0 ≤ besselFourierCoeff g (2 * m) :=
        (mul_nonneg (sqrt_nonneg _) hlog_nn).trans (hcoeff m hm).1
      dsimp only [t]
      rw [show m + m = 2 * m by ring,
        show (-1 : ℝ) * (besselFourierCoeff g (2 * m) * besselJ 1 (besselJZero (2 * m)) /
            besselJZero (2 * m)) =
          besselFourierCoeff g (2 * m) * (-besselJ 1 (besselJZero (2 * m))) /
            besselJZero (2 * m) by ring]
      exact div_nonneg (mul_nonneg hg_nn (neg_nonneg.mpr hJ1_neg.le)) hj_pos.le
    · have hm : 1 ≤ m := by omega
      dsimp only [t]
      rw [(hcoeff m hm).2, zero_mul, zero_div, mul_zero]
  refine tendsto_abs_partialSum_oneD_atTop_of_parity (-1) κ (by norm_num)
    (by positivity) t ht_nn (fun M ↦ M / 2) ?_ ?_
  · exact tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun M hM ↦ by omega⟩
  · intro M _
    let K : ℕ := M / 2
    have hterm_K : ∀ m ∈ Finset.Icc 1 K,
        κ * (1 / ((m : ℝ) * Real.log ((m : ℝ) + 2))) ≤ (-1 : ℝ) * t (2 * m) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hJ1_neg : besselJ 1 (besselJZero (2 * m)) < 0 :=
        (besselJ_one_besselJZero_alternating (2 * m) (by omega)).1 ⟨m, by ring⟩
      have h_eq : (-1 : ℝ) * t (2 * m) =
          besselFourierCoeff g (2 * m) * |besselJ 1 (besselJZero (2 * m))| /
            besselJZero (2 * m) := by
        dsimp only [t]; rw [abs_of_neg hJ1_neg]; ring
      rw [h_eq]
      refine coeff_term_lower_bound hc_pos hC_pos hc_bd hC_bd hm1 (by omega) (by omega) ?_
      simpa only [mul_one_div] using (hcoeff m hm1).1
    have hsum_img : ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) * t (2 * m) ≤
        ∑ k ∈ Finset.Icc 2 M, (-1 : ℝ) * t k := by
      have hinj : ∀ m₁ ∈ Finset.Icc 1 K, ∀ m₂ ∈ Finset.Icc 1 K,
          2 * m₁ = 2 * m₂ → m₁ = m₂ := fun _ _ _ _ h ↦ by omega
      rw [← Finset.sum_image (f := fun k ↦ (-1 : ℝ) * t k) (g := fun m ↦ 2 * m) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦ ?_)
      · rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        have hm1 := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [K] at hm1; omega⟩
      · exact ht_nn k (Finset.mem_Icc.mp hk).1
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_K).trans hsum_img

private lemma radial_ball_partialSum_diverges {g : ℝ → ℝ}
    (hg : IntegrableOn (fun x ↦ x * g x) (Set.Icc 0 1))
    (hg_lim : Tendsto (fun M : ℕ ↦
      |∑ m ∈ Finset.Icc 1 M,
        besselFourierCoeff g m * besselJ 1 (besselJZero m) / besselJZero m|)
      atTop atTop) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖besselFourierPartialSum2D f p.1 p.2 x‖)
        (atTop ×ˢ atTop) atTop := by
  have hg_int : IntervalIntegrable (fun x ↦ g x * x) volume 0 1 :=
    intervalIntegrable_mul_iff_integrableOn_Icc.mpr hg
  refine ⟨fun p ↦ (g ‖p‖ : ℂ), integrableOn_radial_ball.mpr hg, ?_⟩
  have hcomp : Tendsto (fun p : ℕ × ℕ ↦
      2 * π * |∑ m ∈ Finset.Icc 1 p.1,
        besselFourierCoeff g m * besselJ 1 (besselJZero m) / besselJZero m|)
      (atTop ×ˢ atTop) atTop :=
    (hg_lim.const_mul_atTop two_pi_pos).comp tendsto_fst
  exact tendsto_atTop_mono (fun p ↦ radial_partialSum_abs_integral_eq hg_int p.1 p.2) hcomp

/-- Conditional `L^1(B_1)` divergence of two-dimensional Bessel--Fourier partial sums: assuming
`BesselDecayParityConjecture`, there exists a radial `L^1(B_1)`
function `f` whose partial sums `besselFourierPartialSum2D f M N` diverge in `L^1(B_1)` along
`atTop ×ˢ atTop` (and hence along any sequences `M_k, N_k → ∞`). -/
theorem exists_integrableOn_ball_besselFourierPartialSum2D_diverges
    (hpar : BesselDecayParityConjecture) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖besselFourierPartialSum2D f p.1 p.2 x‖)
        (atTop ×ˢ atTop) atTop := by
  have ha_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ (1 : ℝ) / Real.log ((m : ℝ) + 2) := fun m _ ↦
    div_nonneg zero_le_one (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).le
  have ha_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / Real.log ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rcases hpar (fun m : ℕ ↦ 1 / Real.log ((m : ℝ) + 2)) ha_nn ha_lim with
      ⟨g, hg, hcoeff, _⟩ | ⟨g, hg, hcoeff, _⟩
  · exact radial_ball_partialSum_diverges hg (tendsto_abs_partialSum_odd_branch hcoeff)
  · exact radial_ball_partialSum_diverges hg (tendsto_abs_partialSum_even_branch hcoeff)

/-- Sequential `L^1(B_1)` divergence of two-dimensional Bessel--Fourier partial sums: assuming
`BesselDecayParityConjecture`, there exists `f ∈ L^1(B_1)` whose
partial sums `besselFourierPartialSum2D f (M k) (N k)` diverge in `L^1(B_1)` for every pair of
sequences `M, N : ℕ → ℕ` with `M_k, N_k → ∞`. -/
theorem exists_integrableOn_ball_besselFourierPartialSum2D_diverges_seq
    (hpar : BesselDecayParityConjecture) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∀ (M N : ℕ → ℕ), Tendsto M atTop atTop → Tendsto N atTop atTop →
        Tendsto
          (fun k : ℕ ↦
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              ‖besselFourierPartialSum2D f (M k) (N k) x‖)
          atTop atTop := by
  obtain ⟨f, hf_int, hlim⟩ := exists_integrableOn_ball_besselFourierPartialSum2D_diverges hpar
  refine ⟨f, hf_int, fun M N hM hN ↦ ?_⟩
  have hprod : Tendsto (fun k : ℕ ↦ (M k, N k)) atTop (atTop ×ˢ atTop) := hM.prodMk hN
  simpa only [Function.comp_def] using hlim.comp hprod

/-! ### 2. Alternating Cesàro Bound for `J_1(j_m) / √j_m` -/

private lemma alternating_partial_sum_mem_Icc {d : ℕ → ℝ} (hd_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ d m)
    (hd_anti : ∀ m : ℕ, 1 ≤ m → d (m + 1) ≤ d m) :
    ∀ k : ℕ,
      (∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * d m) ∈ Set.Icc 0 (d 1) := by
  let S : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * d m
  have hS_even : ∀ j : ℕ, 0 ≤ S (2 * j) := fun j ↦ by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have hstep : S (2 * (j + 1)) = S (2 * j) + (d (2 * j + 1) - d (2 * j + 2)) := by
        have hIcc1 : Finset.Icc 1 (2 * (j + 1)) =
            insert (2 * j + 2) (Finset.Icc 1 (2 * j + 1)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hIcc2 : Finset.Icc 1 (2 * j + 1) = insert (2 * j + 1) (Finset.Icc 1 (2 * j)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        dsimp only [S]
        rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp)]
        have hp1 : (-1 : ℝ) ^ (2 * j + 2 + 1) = -1 := by
          rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, pow_add, pow_mul, neg_one_sq,
            one_pow, one_mul, pow_one]
        have hp2 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul, neg_one_sq, one_pow]
        rw [hp1, hp2]
        ring
      have hdec := hd_anti (2 * j + 1) (by omega)
      linarith
  have hS_odd : ∀ j : ℕ, S (2 * j + 1) ≤ d 1 := fun j ↦ by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have hstep : S (2 * (j + 1) + 1) = S (2 * j + 1) - (d (2 * j + 2) - d (2 * j + 3)) := by
        have hIcc1 : Finset.Icc 1 (2 * (j + 1) + 1) =
            insert (2 * j + 3) (Finset.Icc 1 (2 * j + 2)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hIcc2 : Finset.Icc 1 (2 * j + 2) =
            insert (2 * j + 2) (Finset.Icc 1 (2 * j + 1)) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        dsimp only [S]
        rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp)]
        have hp1 : (-1 : ℝ) ^ (2 * j + 3 + 1) = 1 := by
          rw [show 2 * j + 3 + 1 = 2 * (j + 2) by omega, pow_mul, neg_one_sq, one_pow]
        have hp2 : (-1 : ℝ) ^ (2 * j + 2 + 1) = -1 := by
          rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, pow_add, pow_mul, neg_one_sq,
            one_pow, one_mul, pow_one]
        rw [hp1, hp2]
        ring
      have hdec := hd_anti (2 * j + 2) (by omega)
      linarith
  intro k
  have hnext : ∀ j : ℕ, S (2 * j + 1) = S (2 * j) + d (2 * j + 1) := fun j ↦ by
    have hIcc : Finset.Icc 1 (2 * j + 1) = insert (2 * j + 1) (Finset.Icc 1 (2 * j)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp only [S]
    rw [hIcc, Finset.sum_insert (by simp),
      show (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul, neg_one_sq, one_pow],
      one_mul, add_comm]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by ring]
    exact ⟨hS_even j, by linarith [hnext j, hS_odd j, hd_nn (2 * j + 1) (by omega)]⟩
  · exact ⟨by linarith [hnext j, hS_even j, hd_nn (2 * j + 1) (by omega)], hS_odd j⟩

private lemma cesaro_sum_eq_avg_partial_sums (u : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 - (m : ℝ) / ((M : ℝ) + 1)) * u m =
      (1 / ((M : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 k, u m := by
  have hid : ∑ m ∈ Finset.Icc 1 M, (((M : ℝ) + 1) - (m : ℝ)) * u m =
      ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 k, u m := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc_rhs : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      conv_rhs => rw [hIcc_rhs, Finset.sum_insert (by simp), ← ih]
      have hsplit_lhs :
          ∑ m ∈ Finset.Icc 1 (M + 1), (((((M + 1 : ℕ) : ℝ) + 1) - (m : ℝ)) * u m) =
            (∑ m ∈ Finset.Icc 1 (M + 1), (((M : ℝ) + 1) - (m : ℝ)) * u m) +
              ∑ m ∈ Finset.Icc 1 (M + 1), u m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        push_cast; ring
      rw [hsplit_lhs, add_comm (∑ m ∈ Finset.Icc 1 (M + 1), u m)]
      congr 1
      rw [hIcc_rhs, Finset.sum_insert (by simp)]
      simp
  have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
  have hrew : ∑ m ∈ Finset.Icc 1 M, (1 - (m : ℝ) / ((M : ℝ) + 1)) * u m =
      (1 / ((M : ℝ) + 1)) * ∑ m ∈ Finset.Icc 1 M, (((M : ℝ) + 1) - (m : ℝ)) * u m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hden]
  rw [hrew, hid]

/-- Alternating Cesàro interval bound: unconditionally, because `J_1(j_m)` alternates in sign and
`|J_1(j_m)| / √j_m` strictly decreases, every Cesàro sum
`∑_{m=1}^M (1 - m / (M + 1)) J_1(j_m) / √j_m` lies in `[0, J_1(j_1) / √j_1]`. -/
theorem sum_cesaro_besselJ_one_div_sqrt_mem_Icc (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * besselJ 1 (besselJZero m) / √(besselJZero m)) ∈
      Set.Icc 0 (besselJ 1 (besselJZero 1) / √(besselJZero 1)) := by
  let d : ℕ → ℝ := fun m ↦ |besselJ 1 (besselJZero m)| / √(besselJZero m)
  have hd_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ d m := fun m _ ↦ by positivity
  have hd_anti : ∀ m : ℕ, 1 ≤ m → d (m + 1) ≤ d m := fun m hm ↦ by
    have hnum : |besselJ 1 (besselJZero (m + 1))| ≤ |besselJ 1 (besselJZero m)| :=
      (abs_besselJ_one_besselJZero_lt_of_lt hm (Nat.lt_succ_self m)).le
    have hden_pos : 0 < √(besselJZero m) := sqrt_pos.mpr (besselJZero_pos hm)
    have hden_le : √(besselJZero m) ≤ √(besselJZero (m + 1)) :=
      sqrt_le_sqrt (strictMono_besselJZero (Nat.lt_succ_self m)).le
    exact div_le_div₀ (abs_nonneg _) hnum hden_pos hden_le
  have hsign : ∀ m : ℕ, 1 ≤ m →
      besselJ 1 (besselJZero m) / √(besselJZero m) = (-1 : ℝ) ^ (m + 1) * d m := fun m hm ↦ by
    dsimp only [d]
    rcases Nat.even_or_odd m with heven | hodd
    · have hlt := (besselJ_one_besselJZero_alternating m hm).1 heven
      have hpow : (-1 : ℝ) ^ (m + 1) = -1 := by
        rcases heven with ⟨k, rfl⟩
        rw [show k + k + 1 = 2 * k + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
          one_mul, pow_one]
      rw [hpow, abs_of_neg hlt]; ring
    · have hgt := (besselJ_one_besselJZero_alternating m hm).2 hodd
      have hpow : (-1 : ℝ) ^ (m + 1) = 1 := by
        rcases hodd with ⟨k, rfl⟩
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
      rw [hpow, abs_of_pos hgt, one_mul]
  have hcongr : ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * besselJ 1 (besselJZero m) / √(besselJZero m) =
      ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * ((-1 : ℝ) ^ (m + 1) * d m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mul_div_assoc, hsign m (Finset.mem_Icc.mp hm).1]
  have hS := alternating_partial_sum_mem_Icc hd_nn hd_anti
  have hd1 : d 1 = besselJ 1 (besselJZero 1) / √(besselJZero 1) := by
    have hgt := (besselJ_one_besselJZero_alternating 1 le_rfl).2 ⟨0, rfl⟩
    dsimp only [d]
    rw [abs_of_pos hgt]
  rw [hcongr, cesaro_sum_eq_avg_partial_sums _ M]
  have hden_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hS k).1), ?_⟩
  have hsum_le : ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * d m ≤
      ((M : ℝ) + 1) * d 1 := by
    calc ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * d m
        ≤ ∑ _k ∈ Finset.Icc 1 M, d 1 := Finset.sum_le_sum fun k _ ↦ (hS k).2
      _ = (M : ℝ) * d 1 := by simp [nsmul_eq_mul]
      _ ≤ ((M : ℝ) + 1) * d 1 := mul_le_mul_of_nonneg_right (by linarith) (hd_nn 1 le_rfl)
  calc (1 / ((M : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * d m
      ≤ (1 / ((M : ℝ) + 1)) * (((M : ℝ) + 1) * d 1) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = d 1 := by field_simp [hden_pos.ne']
    _ = besselJ 1 (besselJZero 1) / √(besselJZero 1) := hd1

/-- Uniform boundedness of the Cesàro-weighted `α = 1 / 2` critical-value sums
`∑_{m=1}^M (1 - m / (M + 1)) J_1(j_m) / √j_m`. -/
theorem exists_abs_sum_cesaro_besselJ_one_div_sqrt_le :
    ∃ C > 0, ∀ M : ℕ,
      |∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * besselJ 1 (besselJZero m) / √(besselJZero m)| ≤ C := by
  have hJ1_pos : 0 < besselJ 1 (besselJZero 1) :=
    (besselJ_one_besselJZero_alternating 1 le_rfl).2 ⟨0, rfl⟩
  have hC_pos : 0 < besselJ 1 (besselJZero 1) / √(besselJZero 1) :=
    div_pos hJ1_pos (sqrt_pos.mpr (besselJZero_pos le_rfl))
  refine ⟨besselJ 1 (besselJZero 1) / √(besselJZero 1), hC_pos, fun M ↦ ?_⟩
  have hmem := sum_cesaro_besselJ_one_div_sqrt_mem_Icc M
  rw [abs_of_nonneg hmem.1]
  exact hmem.2

end Papers.arxiv_2410_17681

end
