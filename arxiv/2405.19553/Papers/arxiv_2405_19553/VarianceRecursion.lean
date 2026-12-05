module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.VarianceConstants

/-!
# Non-Asymptotic SMC Variance Recursion (Schweizer Theorem 2.1)

Formalizes Schweizer's non-asymptotic SMC variance recursion (`Theorem \ref{t:2.1}`, Section 5
of `arXiv:2405.19553`), using the path-variance and stability constants `vHat`, `vBar`, `cHat`,
`cBar` defined in `Papers.arxiv_2405_19553.VarianceConstants`.

## Main declarations

- `Papers.arxiv_2405_19553.variance_nuN_le_schweizer`: `Theorem \ref{t:2.1}` (`main.tex:1032`).
- `Papers.arxiv_2405_19553.variance_nuN_le_simplified`: simplified variance bound
  (`main.tex:1034`, repaired with `lpNorm p μ_n f ^ 2`).

## Formalization notes

- In `Theorem \ref{t:2.1}` (`main.tex` line 1034), the simplified inequality omits
  `\norm{f}_{L_p(\mu_n)}^2` from the leading `\bar v_n` term; `variance_nuN_le_simplified`
  proves the sharp bound with `\bar v_n * lpNorm p μ_n f ^ 2`. See `README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section SchweizerTheorem21

variable {E : Type*} [MeasurableSpace E]
/-- **Schweizer Non-Asymptotic Variance Recursion (`Theorem \ref{t:2.1}`, `main.tex:1032`)**:
for `N ≥ 2 \bar c_k(p)` and `p ≥ 2`,
`Var(ν_k^N(f)) ≤ (1/N) * (∑_{j ≤ k} Var_{μ_j}(q_{j,k} f) +`
`2 \bar v_k ‖f‖_{L_p(μ_k)}^2 \hat c_k / N)`. -/
theorem variance_nuN_le_schweizer {steps N : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p)
    (μ : Fin (steps + 1) → Measure E) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {c : ℕ → ℕ → ℝ} (hc_nn : ∀ (j k : ℕ), j < k → k ≤ steps → 0 ≤ c j k)
    (hc_bd : ∀ (j k : ℕ) (hjk : j < k) (hk : k ≤ steps) (f : E → ℝ), IsBoundedMeasurable f →
      max (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (fun x ↦ qOp gBar P j k f x ^ 2))
        (max (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (qOp gBar P j k f) ^ 2)
          (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (qOp gBar P j k (fun x ↦ f x ^ 2)))) ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2)
    {k : ℕ} (hk : k ≤ steps) (hN : 2 * cBar p gBar P μ c k ≤ (N : ℝ))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    variance (nuN gBar k f)
        (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) ≤
      ((1 : ℝ) / N) *
        ((∑ j ∈ Finset.range (k + 1), if hj : j ≤ steps then
            variance (qOp gBar P j k f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) +
          2 * vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 *
            cHat p gBar P μ c k / N) := by
  let hg_meas := fun i ↦ (hg_bm i).measurable
  let traj := smcTrajectory (N := N) (μ 0) P hg_nn hg_meas
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_bd1 : ∀ (j k : ℕ) (hjk : j < k) (hk' : k ≤ steps) (φ : E → ℝ), IsBoundedMeasurable φ →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk')⟩)
        (fun x ↦ qOp gBar P j k φ x ^ 2) ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk'⟩) φ ^ 2 :=
    fun j k hjk hk' φ hφ ↦ (le_max_left _ _).trans (hc_bd j k hjk hk' φ hφ)
  have hc_bd2 : ∀ (j k : ℕ) (hjk : j < k) (hk' : k ≤ steps) (φ : E → ℝ), IsBoundedMeasurable φ →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk')⟩) (qOp gBar P j k φ) ^ 2 ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk'⟩) φ ^ 2 :=
    fun j k hjk hk' φ hφ ↦
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hc_bd j k hjk hk' φ hφ)
  have hc_bd3 : ∀ (j k : ℕ) (hjk : j < k) (hk' : k ≤ steps) (φ : E → ℝ), IsBoundedMeasurable φ →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk')⟩)
        (qOp gBar P j k (fun x ↦ φ x ^ 2)) ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk'⟩) φ ^ 2 :=
    fun j k hjk hk' φ hφ ↦
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hc_bd j k hjk hk' φ hφ)
  have hind : ∀ n : ℕ, ∀ (hn : n ≤ steps), 2 * cBar p gBar P μ c n ≤ (N : ℝ) →
      ∀ φ : E → ℝ, IsBoundedMeasurable φ →
        variance (nuN gBar n φ) traj ≤ ((1 : ℝ) / N) *
          ((∑ j ∈ Finset.range (n + 1), if hj : j ≤ steps then
              variance (qOp gBar P j n φ) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) +
            2 * vBar p gBar P μ n * lpNorm p (μ ⟨n, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
              cHat p gBar P μ c n / N) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hNn φ hφ
      cases n with
      | zero =>
        rw [variance_nuN_zero (μ 0) P hg_nn hg_meas hφ, cHat_zero, mul_zero, zero_div, add_zero]
        simp [hn]
      | succ m =>
        have hm_lt : m < steps := hn
        have hih_r : ∀ (r : ℕ) (hr : r ≤ m) (ψ : E → ℝ), IsBoundedMeasurable ψ →
            variance (nuN gBar r ψ) traj ≤
              (2 * vBar p gBar P μ (m + 1) / N) *
                lpNorm p (μ ⟨r, Nat.lt_succ_of_le (le_trans hr hm_lt.le)⟩) ψ ^ 2 := by
          intro r hr ψ hψ
          have hr_lt : r < m + 1 := Nat.lt_succ_of_le hr
          have hr_le : r ≤ steps := le_trans hr hm_lt.le
          have hNr : 2 * cBar p gBar P μ c r ≤ (N : ℝ) := by
            have hmono : cBar p gBar P μ c r ≤ cBar p gBar P μ c (m + 1) := by
              rw [cBar_def, cBar_def]
              exact Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hr_lt.le)) _
            exact (mul_le_mul_of_nonneg_left hmono zero_le_two).trans hNn
          have hbase := ih r hr_lt hr_le hNr ψ hψ
          have hsum_v := sum_ite_variance_qOp_le_vBar_mul hp hg_bm P μ hc_bd2 hr_le hψ
          have hc_le : 2 * cHat p gBar P μ c r ≤ (N : ℝ) :=
            (mul_le_mul_of_nonneg_left (cHat_le_cBar p gBar P μ c hr_lt.le) zero_le_two).trans hNn
          have hv_nn : 0 ≤ vBar p gBar P μ r := vBar_nonneg p gBar P μ r
          have hnorm_nn : 0 ≤ lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 := sq_nonneg _
          have herr : 2 * vBar p gBar P μ r * lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 *
              cHat p gBar P μ c r / N ≤
              vBar p gBar P μ r * lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 := by
            rw [div_le_iff₀ hN_pos]
            calc 2 * vBar p gBar P μ r * lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 *
                  cHat p gBar P μ c r
                = (vBar p gBar P μ r * lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2) *
                    (2 * cHat p gBar P μ c r) := by ring
              _ ≤ (vBar p gBar P μ r * lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2) * N :=
                  mul_le_mul_of_nonneg_left hc_le (mul_nonneg hv_nn hnorm_nn)
          have hmono_v : vBar p gBar P μ r ≤ vBar p gBar P μ (m + 1) :=
            vBar_mono p gBar P μ hr_lt.le
          calc variance (nuN gBar r ψ) traj
              ≤ ((1 : ℝ) / N) * (vBar p gBar P μ r *
                    lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 +
                  vBar p gBar P μ r * lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2) :=
                hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hsum_v herr) (by positivity))
            _ = (2 * vBar p gBar P μ r / N) *
                  lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 := by ring
            _ ≤ (2 * vBar p gBar P μ (m + 1) / N) *
                  lpNorm p (μ ⟨r, Nat.lt_succ_of_le hr_le⟩) ψ ^ 2 := by gcongr
        let A : ℝ := 2 * vBar p gBar P μ (m + 1) / N
        have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg zero_le_two (vBar_nonneg p gBar P μ (m + 1)))
          hN_pos.le
        let h : ℕ → E → ℝ := fun j ↦ qOp gBar P j (m + 1) φ
        have hh_bm : ∀ j, IsBoundedMeasurable (h j) :=
          fun j ↦ isBoundedMeasurable_qOp hg_bm P j _ hφ
        let V : ℕ → ℝ := fun j ↦ variance (nuN gBar j (h j)) traj
        have hV_tele : V (m + 1) = V 0 + ∑ j ∈ Finset.range (m + 1), (V (j + 1) - V j) := by
          rw [Finset.sum_range_sub V (m + 1)]; ring
        have hV0 : V 0 = ((1 : ℝ) / N) * variance (h 0) (μ ⟨0, Nat.zero_lt_succ steps⟩) :=
          variance_nuN_zero (μ 0) P hg_nn hg_meas (hh_bm 0)
        have hmean_h : ∀ j ≤ m + 1, ∫ ω, nuN gBar j (h j) ω ∂traj =
            ∫ x, φ x ∂(μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) := fun j hj ↦ by
          have hj_le : j ≤ steps := hj.trans hn
          rw [integral_nuN_eq μ P hg_bm hg_nn hq_step hj_le (hh_bm j),
            integral_qOp_eq μ P hg_bm hq_step hj hn hφ]
        have hstep_sq : ∀ (j : ℕ) (hj_le : j ≤ m),
            V (j + 1) - V j ≤ ((1 : ℝ) / N) *
              (∫ ω, (nuN gBar j (qStep (gBar ⟨j, Nat.lt_of_le_of_lt hj_le hm_lt⟩)
                  (P ⟨j + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hj_le hm_lt)⟩) 1) ω *
                nuN gBar j (qStep (gBar ⟨j, Nat.lt_of_le_of_lt hj_le hm_lt⟩)
                  (P ⟨j + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hj_le hm_lt)⟩)
                  (fun y ↦ h (j + 1) y ^ 2)) ω) ∂traj -
                (∫ x, h (j + 1) x ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)) ^ 2) := by
          intro j hj_le
          have hj_lt : j < steps := Nat.lt_of_le_of_lt hj_le hm_lt
          have hV_sub : V (j + 1) - V j =
              ∫ ω, nuN gBar (j + 1) (h (j + 1)) ω ^ 2 ∂traj -
                ∫ ω, nuN gBar j (h j) ω ^ 2 ∂traj := by
            dsimp only [V]
            rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable
                  (isBoundedMeasurable_nuN hg_bm _ (hh_bm _))),
              variance_eq_sub (memLp_two_of_isBoundedMeasurable
                  (isBoundedMeasurable_nuN hg_bm _ (hh_bm _))),
              hmean_h (j + 1) (by omega), hmean_h j (by omega)]
            simp only [Pi.pow_apply]
            ring
          have hq_succ : h j =
              qStep (gBar ⟨j, hj_lt⟩) (P ⟨j + 1, Nat.succ_lt_succ hj_lt⟩) (h (j + 1)) := by
            exact qOp_succ_left gBar P (Nat.lt_succ_of_le hj_le) hn φ
          have hsq := integral_nuN_sq_succ (N := N) (μ 0) P hg_bm hg_nn hj_lt (hh_bm (j + 1))
          rw [← hq_succ] at hsq
          have hbm_one_sq : IsBoundedMeasurable (fun ω ↦
              nuN (N := N) gBar j
                  (qStep (gBar ⟨j, hj_lt⟩) (P ⟨j + 1, Nat.succ_lt_succ hj_lt⟩) 1) ω *
                nuN (N := N) gBar j (qStep (gBar ⟨j, hj_lt⟩)
                  (P ⟨j + 1, Nat.succ_lt_succ hj_lt⟩) (fun y ↦ h (j + 1) y ^ 2)) ω) :=
            (isBoundedMeasurable_nuN hg_bm j (isBoundedMeasurable_qStep (hg_bm ⟨j, hj_lt⟩) _
              (isBoundedMeasurable_const 1))).mul
              (isBoundedMeasurable_nuN hg_bm j (isBoundedMeasurable_qStep (hg_bm ⟨j, hj_lt⟩) _
                ((hh_bm (j + 1)).pow 2)))
          have hbm_hj_sq : IsBoundedMeasurable (fun ω ↦ nuN (N := N) gBar j (h j) ω ^ 2) :=
            (isBoundedMeasurable_nuN hg_bm j (hh_bm j)).pow 2
          rw [integral_sub hbm_one_sq.integrable_finite hbm_hj_sq.integrable_finite] at hsq
          have hE_hj_sq : (∫ x, h (j + 1) x ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)) ^ 2 ≤
              ∫ ω, nuN gBar j (h j) ω ^ 2 ∂traj := by
            have hv_nn : 0 ≤ variance (nuN gBar j (h j)) traj := variance_nonneg _ _
            rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable
              (isBoundedMeasurable_nuN hg_bm j (hh_bm j)))] at hv_nn
            simp only [Pi.pow_apply] at hv_nn
            have hm_eq : ∫ ω, nuN gBar j (h j) ω ∂traj =
                ∫ x, h (j + 1) x ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩) := by
              rw [hmean_h j (by omega),
                ← integral_qOp_eq μ P hg_bm hq_step (by omega : j + 1 ≤ m + 1) hn hφ]
            rw [← hm_eq]
            linarith
          rw [hV_sub, hsq]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left hE_hj_sq _) (by positivity)
        have hdiff_one : ∀ (j : ℕ) (hj_mem : j ∈ Finset.range m),
            V (j + 1) - V j ≤ ((1 : ℝ) / N) *
              (variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le
                (by have := Finset.mem_range.mp hj_mem; omega)⟩) +
                A * c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) := by
          intro j hj_mem
          have hjm : j < m := Finset.mem_range.mp hj_mem
          have hj_lt : j < steps := by omega
          have hj1_steps : j + 1 ≤ steps := by omega
          have hbase := hstep_sq j (le_of_lt hjm)
          have hshift := integral_nuN_one_mul_nuN_succ (N := N) (μ 0) P hg_bm hg_nn hj_lt
            ((hh_bm (j + 1)).pow 2)
          change ∫ ω, nuN (N := N) gBar (j + 1) 1 ω *
                nuN (N := N) gBar (j + 1) (fun y ↦ h (j + 1) y ^ 2) ω ∂traj =
              ∫ ω, nuN (N := N) gBar j
                  (qStep (gBar ⟨j, hj_lt⟩) (P ⟨j + 1, Nat.succ_lt_succ hj_lt⟩) 1) ω *
                nuN (N := N) gBar j
                  (qStep (gBar ⟨j, hj_lt⟩) (P ⟨j + 1, Nat.succ_lt_succ hj_lt⟩)
                    (fun y ↦ h (j + 1) y ^ 2)) ω ∂traj at hshift
          have hcov := integral_nuN_one_sub_mul_nuN_le (N := N) μ P hg_bm hg_nn hq_step hj1_steps
            (isBoundedMeasurable_const (1 : ℝ)) ((hh_bm (j + 1)).pow 2) (by simp [integral_const])
          change ∫ ω, nuN (N := N) gBar (j + 1) 1 ω *
                nuN (N := N) gBar (j + 1) (fun y ↦ h (j + 1) y ^ 2) ω ∂traj -
              ∫ x, h (j + 1) x ^ 2 ∂(μ ⟨j + 1, Nat.lt_succ_of_le hj1_steps⟩) ≤
            Real.sqrt (variance (nuN gBar (j + 1) 1) traj) *
              Real.sqrt (variance (nuN gBar (j + 1) (fun y ↦ h (j + 1) y ^ 2)) traj) at hcov
          have hv1 : variance (nuN gBar (j + 1) 1) traj ≤ A := by
            have := hih_r (j + 1) (by omega) (1 : E → ℝ) (isBoundedMeasurable_const 1)
            simpa [A, lpNorm_one (by linarith : 0 < p)] using this
          have hv2 : variance (nuN gBar (j + 1) (fun x ↦ h (j + 1) x ^ 2)) traj ≤
              A * (c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) ^ 2 := by
            have hv := hih_r (j + 1) (by omega) (fun x ↦ h (j + 1) x ^ 2) ((hh_bm (j + 1)).pow 2)
            have hcb := hc_bd1 (j + 1) (m + 1) (by omega) hn φ hφ
            have hcb_sq : lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le hj1_steps⟩)
                  (fun x ↦ h (j + 1) x ^ 2) ^ 2 ≤
                (c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (lpNorm_nonneg p _ _) hcb 2
            exact hv.trans (mul_le_mul_of_nonneg_left hcb_sq hA_nn)
          have hprod : Real.sqrt (variance (nuN gBar (j + 1) 1) traj) *
                Real.sqrt (variance (nuN gBar (j + 1) (fun x ↦ h (j + 1) x ^ 2)) traj) ≤
              A * c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 := by
            have hc_prod_nn : 0 ≤ c (j + 1) (m + 1) *
                lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 :=
              mul_nonneg (hc_nn (j + 1) (m + 1) (by omega) hn) (sq_nonneg _)
            calc Real.sqrt (variance (nuN gBar (j + 1) 1) traj) *
                  Real.sqrt (variance (nuN gBar (j + 1) (fun x ↦ h (j + 1) x ^ 2)) traj)
                ≤ Real.sqrt A * Real.sqrt (A *
                    (c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) ^ 2) :=
                  mul_le_mul (Real.sqrt_le_sqrt hv1) (Real.sqrt_le_sqrt hv2)
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              _ = Real.sqrt A * (Real.sqrt A *
                    (c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2)) := by
                  rw [Real.sqrt_mul hA_nn, Real.sqrt_sq hc_prod_nn]
              _ = (Real.sqrt A * Real.sqrt A) *
                    (c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) := by
                  ring
              _ = A * c (j + 1) (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 := by
                  rw [Real.mul_self_sqrt hA_nn, mul_assoc]
          have hvar_eq : variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le hj1_steps⟩) =
              ∫ x, h (j + 1) x ^ 2 ∂(μ ⟨j + 1, Nat.lt_succ_of_le hj1_steps⟩) -
                (∫ x, h (j + 1) x ∂(μ ⟨j + 1, Nat.lt_succ_of_le hj1_steps⟩)) ^ 2 := by
            rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable (hh_bm (j + 1)))]
            simp [Pi.pow_apply]
          rw [← hshift] at hbase
          refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith
        have hdiff_last : V (m + 1) - V m ≤ ((1 : ℝ) / N) *
            (variance φ (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) +
              A * (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                  (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) *
                c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) := by
          have hbase := hstep_sq m le_rfl
          have hq1_eq : qOp gBar P m (m + 1) 1 =
              qStep (gBar ⟨m, hm_lt⟩) (P ⟨m + 1, Nat.succ_lt_succ hm_lt⟩) 1 := by
            rw [qOp_succ_left gBar P (Nat.lt_succ_self m) hn (1 : E → ℝ), qOp_self]
          have hqphi_eq : qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2) =
              qStep (gBar ⟨m, hm_lt⟩) (P ⟨m + 1, Nat.succ_lt_succ hm_lt⟩)
                (fun y ↦ h (m + 1) y ^ 2) := by
            have hm1 : h (m + 1) = φ := qOp_self gBar P (m + 1) φ
            rw [hm1, qOp_succ_left gBar P (Nat.lt_succ_self m) hn (fun x ↦ φ x ^ 2), qOp_self]
          have hq1_bm : IsBoundedMeasurable (qOp gBar P m (m + 1) 1) :=
            isBoundedMeasurable_qOp hg_bm P m (m + 1) (isBoundedMeasurable_const 1)
          have hqphi_bm : IsBoundedMeasurable (qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2)) :=
            isBoundedMeasurable_qOp hg_bm P m (m + 1) (hφ.pow 2)
          have hq1_mean :
              ∫ x, qOp gBar P m (m + 1) 1 x ∂(μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩) = 1 := by
            exact (integral_qOp_eq μ P hg_bm hq_step (Nat.le_succ m) hn
              (isBoundedMeasurable_const (1 : ℝ))).trans (by simp [integral_const])
          have hqphi_mean : ∫ x, qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2) x
              ∂(μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩) =
              ∫ x, φ x ^ 2 ∂(μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) :=
            integral_qOp_eq μ P hg_bm hq_step (Nat.le_succ m) hn (hφ.pow 2)
          have hcov := integral_nuN_one_sub_mul_nuN_le (N := N) μ P hg_bm hg_nn hq_step hm_lt.le
            hq1_bm hqphi_bm hq1_mean
          have hsplit : nuN (N := N) gBar m (qOp gBar P m (m + 1) 1) =
              fun ω ↦ nuN (N := N) gBar m (fun x ↦ qOp gBar P m (m + 1) 1 x - 1) ω +
                nuN (N := N) gBar m 1 ω := by
            ext ω
            have hsub := nuN_sub (N := N) gBar m (qOp gBar P m (m + 1) 1) (fun _ ↦ (1 : ℝ)) ω
            change nuN (N := N) gBar m (fun x ↦ qOp gBar P m (m + 1) 1 x - 1) ω =
              nuN (N := N) gBar m (qOp gBar P m (m + 1) 1) ω - nuN (N := N) gBar m 1 ω at hsub
            linarith
          have hv1_tri : Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) 1)) traj) ≤
              Real.sqrt (variance (nuN gBar m (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) traj) +
                Real.sqrt (variance (nuN gBar m 1) traj) := by
            rw [hsplit]
            exact variance_add_le_sqrt traj
              (isBoundedMeasurable_nuN hg_bm m (hq1_bm.sub (isBoundedMeasurable_const 1)))
              (isBoundedMeasurable_nuN hg_bm m (isBoundedMeasurable_const 1))
          have hv_sub : variance (nuN gBar m (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) traj ≤
              A * lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                (fun x ↦ qOp gBar P m (m + 1) 1 x - 1) ^ 2 :=
            hih_r m le_rfl _ (hq1_bm.sub (isBoundedMeasurable_const 1))
          have hv_one : variance (nuN gBar m 1) traj ≤ A := by
            have := hih_r m le_rfl (1 : E → ℝ) (isBoundedMeasurable_const 1)
            simpa [A, lpNorm_one (by linarith : 0 < p)] using this
          have hv_phi : variance (nuN gBar m (qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2))) traj ≤
              A * (c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) ^ 2 := by
            have hv := hih_r m le_rfl _ hqphi_bm
            have hcb := hc_bd3 m (m + 1) (Nat.lt_succ_self m) hn φ hφ
            have hcb_sq : lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                  (qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2)) ^ 2 ≤
                (c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (lpNorm_nonneg p _ _) hcb 2
            exact hv.trans (mul_le_mul_of_nonneg_left hcb_sq hA_nn)
          have hsqrt1 : Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) 1)) traj) ≤
              Real.sqrt A * (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) := by
            have hln_nn := lpNorm_nonneg p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
              (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)
            have ha1 : Real.sqrt (variance (nuN gBar m
                  (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) traj) ≤
                Real.sqrt A * lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                  (fun x ↦ qOp gBar P m (m + 1) 1 x - 1) := by
              calc Real.sqrt _ ≤ Real.sqrt (A * lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                    (fun x ↦ qOp gBar P m (m + 1) 1 x - 1) ^ 2) := Real.sqrt_le_sqrt hv_sub
                _ = Real.sqrt A * _ := by rw [Real.sqrt_mul hA_nn, Real.sqrt_sq hln_nn]
            have ha2 : Real.sqrt (variance (nuN gBar m 1) traj) ≤ Real.sqrt A :=
              Real.sqrt_le_sqrt hv_one
            linarith
          have hsqrt2 :
              Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2))) traj) ≤
                Real.sqrt A * (c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) := by
            have hc_prod_nn : 0 ≤ c m (m + 1) *
                lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 :=
              mul_nonneg (hc_nn m (m + 1) (Nat.lt_succ_self m) hn) (sq_nonneg _)
            calc Real.sqrt _ ≤ Real.sqrt (A *
                  (c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) ^ 2) :=
                Real.sqrt_le_sqrt hv_phi
              _ = Real.sqrt A * _ := by rw [Real.sqrt_mul hA_nn, Real.sqrt_sq hc_prod_nn]
          have hprod : Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) 1)) traj) *
                Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2))) traj) ≤
              A * (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                  (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) *
                c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 := by
            have h1_nn : 0 ≤ 1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                (fun x ↦ qOp gBar P m (m + 1) 1 x - 1) := by
              linarith [lpNorm_nonneg p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)]
            calc Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) 1)) traj) *
                  Real.sqrt (variance (nuN gBar m (qOp gBar P m (m + 1) (fun x ↦ φ x ^ 2))) traj)
                ≤ (Real.sqrt A * (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                      (fun x ↦ qOp gBar P m (m + 1) 1 x - 1))) *
                    (Real.sqrt A *
                      (c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2)) :=
                  mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _)
                    (mul_nonneg (Real.sqrt_nonneg _) h1_nn)
              _ = (Real.sqrt A * Real.sqrt A) *
                    (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                      (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) *
                    c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 := by ring
              _ = _ := by rw [Real.mul_self_sqrt hA_nn]
          have hvar_phi : variance φ (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) =
              ∫ x, φ x ^ 2 ∂(μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) -
                (∫ x, φ x ∂(μ ⟨m + 1, Nat.lt_succ_of_le hn⟩)) ^ 2 := by
            rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable hφ)]
            simp [Pi.pow_apply]
          have hm1 : h (m + 1) = φ := qOp_self gBar P (m + 1) φ
          rw [← hq1_eq, ← hqphi_eq, hm1] at hbase
          refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith
        have hsum_all : V (m + 1) ≤ ((1 : ℝ) / N) *
            ((∑ j ∈ Finset.range (m + 2), if hj : j ≤ steps then
                variance (h j) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) +
              A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
                ((∑ j ∈ Finset.range m, c (j + 1) (m + 1)) +
                  (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                    (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) * c m (m + 1))) := by
          rw [hV_tele, Finset.sum_range_succ (fun j ↦ V (j + 1) - V j) m, ← add_assoc]
          have hsum_prev : ∑ j ∈ Finset.range m, (V (j + 1) - V j) ≤ ((1 : ℝ) / N) *
              ((∑ j ∈ Finset.range m, if hj1 : j + 1 ≤ steps then
                  variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le hj1⟩) else 0) +
                A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
                  ∑ j ∈ Finset.range m, c (j + 1) (m + 1)) := by
            calc ∑ j ∈ Finset.range m, (V (j + 1) - V j)
                ≤ ∑ j ∈ Finset.range m, ((1 : ℝ) / N) *
                    ((if hj1 : j + 1 ≤ steps then
                        variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le hj1⟩) else 0) +
                      A * c (j + 1) (m + 1) *
                        lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hjm : j < m := Finset.mem_range.mp hj
                  have hj1s : j + 1 ≤ steps := by omega
                  simp only [hj1s, ↓reduceDIte]
                  exact hdiff_one j hj
              _ = ((1 : ℝ) / N) * ((∑ j ∈ Finset.range m, if hj1 : j + 1 ≤ steps then
                      variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le hj1⟩) else 0) +
                    A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
                      ∑ j ∈ Finset.range m, c (j + 1) (m + 1)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1; congr 1
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hvar_split : (∑ j ∈ Finset.range (m + 2), if hj : j ≤ steps then
                variance (h j) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) =
              variance (h 0) (μ ⟨0, Nat.zero_lt_succ steps⟩) +
                (∑ j ∈ Finset.range m, if hj1 : j + 1 ≤ steps then
                  variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le hj1⟩) else 0) +
                variance φ (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ']
            simp only [hn, Nat.zero_le, ↓reduceDIte]
            have hm1 : h (m + 1) = φ := qOp_self gBar P (m + 1) φ
            rw [hm1]
            ring
          rw [hvar_split]
          calc V 0 + ∑ j ∈ Finset.range m, (V (j + 1) - V j) + (V (m + 1) - V m)
              ≤ ((1 : ℝ) / N) * variance (h 0) (μ ⟨0, Nat.zero_lt_succ steps⟩) +
                  ((1 : ℝ) / N) *
                    ((∑ j ∈ Finset.range m, if hj1 : j + 1 ≤ steps then
                        variance (h (j + 1)) (μ ⟨j + 1, Nat.lt_succ_of_le hj1⟩) else 0) +
                      A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
                        ∑ j ∈ Finset.range m, c (j + 1) (m + 1)) +
                  ((1 : ℝ) / N) *
                    (variance φ (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) +
                      A * (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                          (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) *
                        c m (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2) := by
                rw [hV0]
                exact add_le_add (add_le_add le_rfl hsum_prev) hdiff_last
            _ = _ := by ring
        have hc_comb : (∑ j ∈ Finset.range m, c (j + 1) (m + 1)) +
              (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) * c m (m + 1) ≤
            cHat p gBar P μ c (m + 1) := by
          have h1 : ∑ j ∈ Finset.range m, c (j + 1) (m + 1) ≤
              ∑ j ∈ Finset.range (m + 1), c j (m + 1) := by
            rw [Finset.sum_range_succ']
            linarith [hc_nn 0 (m + 1) (Nat.zero_lt_succ m) hn]
          have h2 : (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) * c m (m + 1) ≤
              ∑ j ∈ Finset.range (m + 1),
                if hjs : j ≤ steps then
                  (1 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩)
                    (fun x ↦ qOp gBar P j (j + 1) 1 x - 1)) * c j (m + 1)
                else 0 := by
            have hm_mem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
            have hle := Finset.single_le_sum (f := fun j ↦
                if hjs : j ≤ steps then
                  (1 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩)
                    (fun x ↦ qOp gBar P j (j + 1) 1 x - 1)) * c j (m + 1)
                else 0) (fun j hj ↦ ?_) hm_mem
            · simpa only [hm_lt.le, ↓reduceDIte] using hle
            · have hjm1 : j < m + 1 := Finset.mem_range.mp hj
              split_ifs with hjs
              · have hln_nn : 0 ≤ lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩)
                    (fun x ↦ qOp gBar P j (j + 1) 1 x - 1) := lpNorm_nonneg p _ _
                exact mul_nonneg (by linarith) (hc_nn j (m + 1) hjm1 hn)
              · exact le_rfl
          have hsum_eq : cHat p gBar P μ c (m + 1) =
              (∑ j ∈ Finset.range (m + 1), c j (m + 1)) +
                ∑ j ∈ Finset.range (m + 1),
                  if hjs : j ≤ steps then
                    (1 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩)
                      (fun x ↦ qOp gBar P j (j + 1) 1 x - 1)) * c j (m + 1)
                  else 0 := by
            rw [cHat_def, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm1 : j < m + 1 := Finset.mem_range.mp hj
            have hjs : j ≤ steps := by omega
            simp only [hjs, ↓reduceDIte]
            ring
          rw [hsum_eq]
          exact add_le_add h1 h2
        dsimp only [V, h] at hsum_all
        rw [qOp_self] at hsum_all
        refine hsum_all.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
        have hAφ : 0 ≤ A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 :=
          mul_nonneg hA_nn (sq_nonneg _)
        calc A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
              ((∑ j ∈ Finset.range m, c (j + 1) (m + 1)) +
                (1 + lpNorm p (μ ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)
                  (fun x ↦ qOp gBar P m (m + 1) 1 x - 1)) * c m (m + 1))
            ≤ A * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
                cHat p gBar P μ c (m + 1) := mul_le_mul_of_nonneg_left hc_comb hAφ
          _ = 2 * vBar p gBar P μ (m + 1) * lpNorm p (μ ⟨m + 1, Nat.lt_succ_of_le hn⟩) φ ^ 2 *
                cHat p gBar P μ c (m + 1) / N := by dsimp only [A]; ring
  exact hind k hk hN f hf

/-- Simplified variance bound (`main.tex:1034`, repaired with `lpNorm p μ_k f ^ 2` on `\bar v_k`):
for `N ≥ 2 \bar c_k(p)`, `Var(ν_k^N(f)) ≤ (1/N) * \bar v_k * ‖f‖_{L_p}^2 * (1 + 2 \hat c_k / N) ≤
(2 \bar v_k / N) * ‖f‖_{L_p}^2`. -/
theorem variance_nuN_le_simplified {steps N : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p)
    (μ : Fin (steps + 1) → Measure E) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {c : ℕ → ℕ → ℝ} (hc_nn : ∀ (j k : ℕ), j < k → k ≤ steps → 0 ≤ c j k)
    (hc_bd : ∀ (j k : ℕ) (hjk : j < k) (hk : k ≤ steps) (f : E → ℝ), IsBoundedMeasurable f →
      max (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (fun x ↦ qOp gBar P j k f x ^ 2))
        (max (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (qOp gBar P j k f) ^ 2)
          (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
            (qOp gBar P j k (fun x ↦ f x ^ 2)))) ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2)
    {k : ℕ} (hk : k ≤ steps) (hN : 2 * cBar p gBar P μ c k ≤ (N : ℝ))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    variance (nuN gBar k f)
        (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) ≤
      (2 * vBar p gBar P μ k / N) * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
  have hmain := variance_nuN_le_schweizer (N := N) hp μ P hg_bm hg_nn hq_step hc_nn hc_bd hk hN hf
  have hc_bd2 : ∀ (j k : ℕ) (hjk : j < k) (hk' : k ≤ steps) (φ : E → ℝ), IsBoundedMeasurable φ →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk')⟩) (qOp gBar P j k φ) ^ 2 ≤
        c j k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk'⟩) φ ^ 2 :=
    fun j k hjk hk' φ hφ ↦
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hc_bd j k hjk hk' φ hφ)
  have hsum := sum_ite_variance_qOp_le_vBar_mul hp hg_bm P μ hc_bd2 hk hf
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_le : 2 * cHat p gBar P μ c k ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (cHat_le_cBar p gBar P μ c le_rfl) zero_le_two).trans hN
  have herr : 2 * vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 *
      cHat p gBar P μ c k / N ≤
      vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    calc 2 * vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 *
          cHat p gBar P μ c k
        = (vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) *
            (2 * cHat p gBar P μ c k) := by ring
      _ ≤ (vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) * N :=
          mul_le_mul_of_nonneg_left hc_le (mul_nonneg (vBar_nonneg p gBar P μ k) (sq_nonneg _))
  calc variance (nuN gBar k f)
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable))
      ≤ ((1 : ℝ) / N) * (vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 +
          vBar p gBar P μ k * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) :=
        hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hsum herr) (by positivity))
    _ = (2 * vBar p gBar P μ k / N) * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by ring

end SchweizerTheorem21

end Papers.arxiv_2405_19553
