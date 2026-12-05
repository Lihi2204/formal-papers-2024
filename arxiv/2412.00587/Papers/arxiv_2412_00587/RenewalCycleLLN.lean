module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation
public import Papers.arxiv_2412_00587.EmbeddedRenewal
public import Papers.arxiv_2412_00587.IteratedReturnTimes
public import Papers.arxiv_2412_00587.CycleBlockCovariance

import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.StoppedValue

/-!
# Cycle-Block Law of Large Numbers and Cesaro Convergence from `R`

Combines the second-moment and exponential cross-cycle covariance bounds from
`CycleBlockCovariance` to prove the `O(K)` variance bound for sums of centered cycle blocks, `L^1`
law-of-large-numbers convergence of `(1 / n) ∑_{k < K_n} (B_k - E_μ[B_0])`, and Cesaro average
convergence `(1 / n) E_x^u[∑_{i=0}^{n-1} g(X_i^u)] → ∫ g dπ^u` for every `x ∈ R` under `(EC)`
and `(ER)` for Section 4 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`).

## Main declarations

* `Papers.arxiv_2412_00587.integral_sum_cycleBlockSum_sub_mean_sq_le`: `O(K)` second-moment
  bound on sums of `K` centered cycle blocks.
* `Papers.arxiv_2412_00587.tendsto_cesaro_integral_renewalInvariantMeasure_of_mem_R`: Cesaro
  ergodic convergence `(1 / n) E_x^u[∑_{i=0}^{n-1} g(X_i^u)] → ∫ g dπ^u` for `x ∈ R`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 4 (lines 375–410, 475–487).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Cycle-Block `L^2` Concentration and Cesaro Law of Large Numbers on `R` -/

section CycleLawOfLargeNumbers

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

theorem integral_sum_cycleBlockSum_sub_mean_sq_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u : E → U) (hu : Measurable u) (x : R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (K : ℕ) :
    let μ := embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
    let H_mean := ∫ z : R, (∫ ω, cycleBlockSum R R₁ g ω ∂(controlledChainLaw P u hu z.1)) ∂μ
    let Z : (ℕ → E) → ℝ := fun ω ↦ ∑ k ∈ Finset.range K,
      (cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω) -
        H_mean)
    Integrable Z (controlledChainLaw P u hu x.1) ∧
      Integrable (fun ω ↦ Z ω ^ 2) (controlledChainLaw P u hu x.1) ∧
      ∫ ω, Z ω ^ 2 ∂(controlledChainLaw P u hu x.1) ≤
        (2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) + 8 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R)) * (K : ℝ) := by
  intro μ H_mean Z
  have hM0 : 0 ≤ M := (abs_nonneg (g x.1)).trans (hM x.1)
  have hM2 : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  have hΔ0 : 0 ≤ Δ_R := (embeddedUniformErgodic_iff.mp hER).1
  have hΔ1 : Δ_R < 1 := (embeddedUniformErgodic_iff.mp hER).2.1
  let Y : ℕ → (ℕ → E) → ℝ := fun k ω ↦
    cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω) - H_mean
  have hH_mean_bd : |H_mean| ≤ M * M₂ := by
    let H_R : R → ℝ := fun z ↦ ∫ ω, cycleBlockSum R R₁ g ω ∂(controlledChainLaw P u hu z.1)
    have hH_m : Measurable H_R :=
      (measurable_integral_controlledChainLaw P u hu (measurable_cycleBlockSum hR hR₁ hg)).comp
        measurable_subtype_coe
    have hH_bd : ∀ z : R, |H_R z| ≤ M * M₂ := fun z ↦ by
      calc
        |H_R z| ≤ ∫ ω, |cycleBlockSum R R₁ g ω| ∂(controlledChainLaw P u hu z.1) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, M * ((returnTimeAfterExit R R₁ ω).toNat : ℝ)
              ∂(controlledChainLaw P u hu z.1) := by
            refine integral_mono ?_ ?_ (abs_cycleBlockSum_le R R₁ hM)
            · exact ((integrable_cycleSum_of_EC' P hR hR₁ hEC u hu z.2 hg hM).abs).congr
                (Eventually.of_forall fun ω ↦ by simp [cycleBlockSum_def])
            · exact ((integrable_cycleSum_of_EC' P hR hR₁ hEC u hu z.2 (g := fun _ ↦ (1 : ℝ))
                measurable_const (M := 1) (fun _ ↦ by norm_num)).const_mul M).congr
                (Eventually.of_forall fun ω ↦ by simp [Finset.sum_const, mul_comm])
        _ = M * ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu z.1) :=
            integral_const_mul M _
        _ ≤ M * M₂ := mul_le_mul_of_nonneg_left
            (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu z.2).2 hM0
    calc
      |H_mean| ≤ ∫ z : R, |H_R z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : R, M * M₂ ∂μ := integral_mono
          (Integrable.of_bound hH_m.aestronglyMeasurable (M * M₂)
            (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hH_bd z)).abs
          (integrable_const _) hH_bd
      _ = M * M₂ := by simp
  have hY_int : ∀ k, Integrable (Y k) (controlledChainLaw P u hu x.1) := fun k ↦
    (integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu x.2 k hg hM).1.sub
      (integrable_const _)
  have hY2_int : ∀ k, Integrable (fun ω ↦ Y k ω ^ 2) (controlledChainLaw P u hu x.1) := by
    intro k
    have ⟨_, hsq, _, _⟩ :=
      integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu x.2 k hg hM
    have hsm := (measurable_cycleBlockSum hR hR₁ hg).comp
      (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_iterReturnTime hR hR₁ k).measurable')
    refine ((hsq.add (integrable_const (H_mean ^ 2))).const_mul 2).mono'
      ((hsm.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Y, Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (cycleBlockSum R R₁ g
      (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω) + H_mean)]
  have hY2_bd : ∀ k,
      ∫ ω, Y k ω ^ 2 ∂(controlledChainLaw P u hu x.1) ≤ 2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) := by
    intro k
    have ⟨_, hsq_int, _, hsq_le⟩ :=
      integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu x.2 k hg hM
    have hH2 : H_mean ^ 2 ≤ (M * M₂) ^ 2 := by
      have h1 : |H_mean| ^ 2 ≤ (M * M₂) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg H_mean, mul_nonneg hM0 hM2.le]) hH_mean_bd
      simpa [sq_abs] using h1
    calc
      ∫ ω, Y k ω ^ 2 ∂(controlledChainLaw P u hu x.1)
        ≤ ∫ ω, 2 * ((cycleBlockSum R R₁ g
              (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω)) ^ 2 + H_mean ^ 2)
            ∂(controlledChainLaw P u hu x.1) := by
          refine integral_mono (hY2_int k)
            ((hsq_int.add (integrable_const _)).const_mul 2) fun ω ↦ ?_
          dsimp only [Y, Pi.add_apply]
          nlinarith [sq_nonneg (cycleBlockSum R R₁ g
            (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω) + H_mean)]
      _ = 2 * ((∫ ω, (cycleBlockSum R R₁ g
              (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω)) ^ 2
            ∂(controlledChainLaw P u hu x.1)) + H_mean ^ 2) := by
          rw [integral_const_mul, integral_add hsq_int (integrable_const _), integral_const,
            probReal_univ, one_smul]
      _ ≤ 2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) := by gcongr
  have hprod_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) (controlledChainLaw P u hu x.1) := by
    intro i j
    have hm_i : Measurable (Y i) :=
      ((measurable_cycleBlockSum hR hR₁ hg).comp
        (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
          (isStoppingTime_iterReturnTime hR hR₁ i).measurable')).sub measurable_const
    have hm_j : Measurable (Y j) :=
      ((measurable_cycleBlockSum hR hR₁ hg).comp
        (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
          (isStoppingTime_iterReturnTime hR hR₁ j).measurable')).sub measurable_const
    refine (((hY2_int i).add (hY2_int j)).div_const 2).mono'
      (hm_i.mul hm_j).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.div_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Y i ω| - |Y j ω|), sq_abs (Y i ω), sq_abs (Y j ω)]
  have hZ_int : Integrable Z (controlledChainLaw P u hu x.1) :=
    integrable_finsetSum (Finset.range K) fun k _ ↦ hY_int k
  have hZ2_eq : (fun ω ↦ Z ω ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, Y i ω * Y j ω := by
    ext ω
    simp only [Y, Z, sq, Finset.sum_mul_sum]
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) (controlledChainLaw P u hu x.1) := by
    rw [hZ2_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j
  refine ⟨hZ_int, hZ2_int, ?_⟩
  rw [hZ2_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  have h_row : ∀ i ∈ Finset.range K,
      ∫ ω, ∑ j ∈ Finset.range K, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1) ≤
        2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) + 8 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) := by
    intro i hi
    have hi_lt : i < K := Finset.mem_range.mp hi
    rw [integral_finsetSum _ fun j _ ↦ hprod_int i j]
    have hsplit : ∑ j ∈ Finset.range K, ∫ ω, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1) =
        (∑ j ∈ Finset.range i, ∫ ω, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1)) +
        (∫ ω, Y i ω * Y i ω ∂(controlledChainLaw P u hu x.1)) +
        (∑ d ∈ Finset.range (K - (i + 1)),
          ∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1)) := by
      have hK1 : K = i + (K - i) := by omega
      have hK2 : K - i = 1 + (K - (i + 1)) := by omega
      conv_lhs =>
        rw [hK1, Finset.sum_range_add]
        arg 2
        rw [hK2, Finset.sum_range_add, Finset.sum_range_one, add_zero]
      have hcongr : ∑ d ∈ Finset.range (K - (i + 1)),
            ∫ ω, Y i ω * Y (i + (1 + d)) ω ∂(controlledChainLaw P u hu x.1) =
          ∑ d ∈ Finset.range (K - (i + 1)),
            ∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1) :=
        Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_assoc]
      rw [hcongr]
      ring
    have hdiag : ∫ ω, Y i ω * Y i ω ∂(controlledChainLaw P u hu x.1) ≤
        2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) := by
      simpa only [← sq] using hY2_bd i
    have hupper : ∑ d ∈ Finset.range (K - (i + 1)),
          ∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1) ≤
        4 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) := by
      calc
        ∑ d ∈ Finset.range (K - (i + 1)),
            ∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1)
          ≤ ∑ d ∈ Finset.range (K - (i + 1)),
              |∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1)| :=
            Finset.sum_le_sum fun d _ ↦ le_abs_self _
        _ ≤ ∑ d ∈ Finset.range (K - (i + 1)), 4 * M ^ 2 * M₂ ^ 2 * Δ_R ^ d :=
            Finset.sum_le_sum fun d _ ↦
              abs_integral_cycleBlockSum_sub_mean_mul_le P R R₁ hR hR₁ hsub hEC hER u hu x hg hM i d
        _ = 4 * M ^ 2 * M₂ ^ 2 * ∑ d ∈ Finset.range (K - (i + 1)), Δ_R ^ d :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * M ^ 2 * M₂ ^ 2 * (1 / (1 - Δ_R)) := by
            gcongr
            exact sum_range_pow_le_inv hΔ0 hΔ1 (K - (i + 1))
        _ = 4 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) := by ring
    have hlower : ∑ j ∈ Finset.range i, ∫ ω, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1) ≤
        4 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) := by
      calc
        ∑ j ∈ Finset.range i, ∫ ω, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1)
          ≤ ∑ j ∈ Finset.range i, |∫ ω, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1)| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ j ∈ Finset.range i, 4 * M ^ 2 * M₂ ^ 2 * Δ_R ^ (i - 1 - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < i := Finset.mem_range.mp hj
            have hcomm : ∫ ω, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1) =
                ∫ ω, Y j ω * Y (j + 1 + (i - 1 - j)) ω ∂(controlledChainLaw P u hu x.1) :=
              integral_congr_ae (Eventually.of_forall fun ω ↦ by
                dsimp only
                rw [show j + 1 + (i - 1 - j) = i by omega, mul_comm])
            rw [hcomm]
            exact abs_integral_cycleBlockSum_sub_mean_mul_le P R R₁ hR hR₁ hsub hEC hER u hu x
              hg hM j (i - 1 - j)
        _ = 4 * M ^ 2 * M₂ ^ 2 * ∑ j ∈ Finset.range i, Δ_R ^ (i - 1 - j) :=
            (Finset.mul_sum _ _ _).symm
        _ = 4 * M ^ 2 * M₂ ^ 2 * ∑ d ∈ Finset.range i, Δ_R ^ d := by
            rw [sum_range_reflect_pow]
        _ ≤ 4 * M ^ 2 * M₂ ^ 2 * (1 / (1 - Δ_R)) := by
            gcongr
            exact sum_range_pow_le_inv hΔ0 hΔ1 i
        _ = 4 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) := by ring
    have halg : 4 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) + 4 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) =
        8 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R) := by ring
    rw [hsplit]
    linarith
  calc
    ∑ i ∈ Finset.range K,
        ∫ ω, ∑ j ∈ Finset.range K, Y i ω * Y j ω ∂(controlledChainLaw P u hu x.1)
      ≤ ∑ _ ∈ Finset.range K,
          (2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) + 8 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R)) :=
        Finset.sum_le_sum h_row
    _ = (2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) + 8 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R)) * (K : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

omit [MeasurableSpace E] in
private lemma abs_sum_range_sub_sum_range_le {g : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |g y| ≤ M) (n m : ℕ) (ω : ℕ → E) :
    |(∑ t ∈ Finset.range n, g (ω t)) - (∑ t ∈ Finset.range m, g (ω t))| ≤
      M * |(n : ℝ) - (m : ℝ)| := by
  wlog hle : m ≤ n
  · have h := this hM0 hM m n ω (Nat.le_of_not_ge hle)
    rwa [abs_sub_comm, abs_sub_comm (m : ℝ) (n : ℝ)] at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Finset.sum_range_add, add_sub_cancel_left]
  push_cast
  rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hM (ω (m + i))).trans_eq (by simp [Finset.sum_const, mul_comm]))

private lemma tendsto_div_integral_abs_sum_sub_mean_zero (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u : E → U) (hu : Measurable u) (x : R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (K_fn : ℕ → ℕ) (hK_le : ∀ n, K_fn n ≤ n) :
    let μ := embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
    let H_mean := ∫ z : R, (∫ ω, cycleBlockSum R R₁ g ω ∂(controlledChainLaw P u hu z.1)) ∂μ
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ ω, |∑ k ∈ Finset.range (K_fn n),
        (cycleBlockSum R R₁ g (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω) -
          H_mean)| ∂(controlledChainLaw P u hu x.1))
      atTop (𝓝 0) := by
  intro μ H_mean
  have hM0 : 0 ≤ M := (abs_nonneg (g x.1)).trans (hM x.1)
  have hM2 : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  have hΔ1 : Δ_R < 1 := (embeddedUniformErgodic_iff.mp hER).2.1
  let C := 2 * (M ^ 2 * M₂ + (M * M₂) ^ 2) + 8 * M ^ 2 * M₂ ^ 2 / (1 - Δ_R)
  have hC0 : 0 ≤ C := by
    have h1 : 0 < 1 - Δ_R := sub_pos.mpr hΔ1
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C / ε ^ 2)
  refine ⟨max N0 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hZ := integral_sum_cycleBlockSum_sub_mean_sq_le P R R₁ hR hR₁ hsub hEC hER u hu x hg hM
    (K_fn n)
  let Z : (ℕ → E) → ℝ := fun ω ↦ ∑ k ∈ Finset.range (K_fn n),
    (cycleBlockSum R R₁ g (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω) -
      H_mean)
  have hnonneg : 0 ≤ (1 / (n : ℝ)) * ∫ ω, |Z ω| ∂(controlledChainLaw P u hu x.1) :=
    mul_nonneg (div_nonneg zero_le_one hn0.le) (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  let t := ε * (n : ℝ)
  have ht : 0 < t := mul_pos hε hn0
  have hpw : ∀ ω, |Z ω| ≤ t / 2 + Z ω ^ 2 / (2 * t) := fun ω ↦ by
    have hsq := sq_nonneg (|Z ω| - t)
    have h1 : |Z ω| ≤ (t ^ 2 + Z ω ^ 2) / (2 * t) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hsq, sq_abs (Z ω)]
    have heq : t / 2 + Z ω ^ 2 / (2 * t) = (t ^ 2 + Z ω ^ 2) / (2 * t) := by
      field_simp [ht.ne']
    linarith
  have hint_bd : ∫ ω, |Z ω| ∂(controlledChainLaw P u hu x.1) ≤
      t / 2 + (C * (K_fn n : ℝ)) / (2 * t) := by
    calc
      ∫ ω, |Z ω| ∂(controlledChainLaw P u hu x.1)
        ≤ ∫ ω, (t / 2 + Z ω ^ 2 / (2 * t)) ∂(controlledChainLaw P u hu x.1) :=
          integral_mono hZ.1.abs ((integrable_const _).add (hZ.2.1.div_const _)) hpw
      _ = t / 2 + (∫ ω, Z ω ^ 2 ∂(controlledChainLaw P u hu x.1)) / (2 * t) := by
          rw [integral_add (integrable_const _) (hZ.2.1.div_const _), integral_const,
            probReal_univ, one_smul, integral_div]
      _ ≤ t / 2 + (C * (K_fn n : ℝ)) / (2 * t) := by gcongr; exact hZ.2.2
  have hK_real : (K_fn n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hK_le n)
  have hC_lt : C / (2 * ε * (n : ℝ)) < ε / 2 := by
    have hn_gt : C / ε ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn))
    have h1 : C < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hscale : (1 / (n : ℝ)) * (t / 2 + (C * (K_fn n : ℝ)) / (2 * t)) ≤
      ε / 2 + C / (2 * ε * (n : ℝ)) := by
    have h1 : (1 / (n : ℝ)) * (t / 2) = ε / 2 := by
      dsimp [t]; field_simp [hn0.ne']
    have h2 : (1 / (n : ℝ)) * ((C * (K_fn n : ℝ)) / (2 * t)) ≤ C / (2 * ε * (n : ℝ)) := by
      have hle : C * (K_fn n : ℝ) ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left hK_real hC0
      calc
        (1 / (n : ℝ)) * ((C * (K_fn n : ℝ)) / (2 * t))
          ≤ (1 / (n : ℝ)) * ((C * (n : ℝ)) / (2 * t)) := by gcongr
        _ = C / (2 * ε * (n : ℝ)) := by dsimp [t]; field_simp [hn0.ne', hε.ne']
    rw [mul_add, h1]
    exact add_le_add le_rfl h2
  have hmul : (1 / (n : ℝ)) * ∫ ω, |Z ω| ∂(controlledChainLaw P u hu x.1) ≤
      (1 / (n : ℝ)) * (t / 2 + (C * (K_fn n : ℝ)) / (2 * t)) :=
    mul_le_mul_of_nonneg_left hint_bd (div_nonneg zero_le_one hn0.le)
  linarith

/-- Under `(EC)` and `(ER)`, for any bounded measurable function `g : E → ℝ` and any starting state
`x ∈ R`, the Cesàro averages `(1 / n) E_x^u[∑_{i=0}^{n-1} g(X_i^u)]` converge to `∫ g dπ^u`. -/
theorem tendsto_cesaro_integral_renewalInvariantMeasure_of_mem_R
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    let π := renewalInvariantMeasure P R R₁ u hu
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g (ω i)
        ∂(controlledChainLaw P u hu x))
      atTop (𝓝 (∫ y, g y ∂π)) := by
  intro π
  have _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  let μ := embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have hM2 : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  let c₀ : ℝ := ∫ y, g y ∂π
  let g₀ : E → ℝ := fun y ↦ g y - c₀
  have hg₀_m : Measurable g₀ := hg.sub measurable_const
  have hc₀_bd : |c₀| ≤ M := by
    have hg_int : Integrable g π := Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)
    calc
      |c₀| ≤ ∫ y, |g y| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, M ∂π := integral_mono hg_int.abs (integrable_const M) hM
      _ = M := by simp
  have hg₀_bd : ∀ y, |g₀ y| ≤ 2 * M := fun y ↦
    (abs_sub _ _).trans (add_le_add (hM y) hc₀_bd) |>.trans_eq (by ring)
  have hL_bar_bd :
      1 ≤ ∫ z : R, (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ)
        ∂(controlledChainLaw P u hu z.1)) ∂μ ∧
      ∫ z : R, (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ)
        ∂(controlledChainLaw P u hu z.1)) ∂μ ≤ M₂ := by
    let ℓ : R → ℝ := fun z ↦
      ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu z.1)
    have hℓ_m : Measurable ℓ :=
      (measurable_integral_controlledChainLaw P u hu ((measurable_of_countable _).comp
        ((measurable_of_countable ENat.toNat).comp
          (measurable_returnTimeAfterExit hR hR₁)))).comp measurable_subtype_coe
    have hℓ_bd : ∀ z : R, 1 ≤ ℓ z ∧ ℓ z ≤ M₂ := fun z ↦
      integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu z.2
    have hℓ_int : Integrable ℓ μ :=
      Integrable.of_bound hℓ_m.aestronglyMeasurable M₂ (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (zero_le_one.trans (hℓ_bd z).1)]
        exact (hℓ_bd z).2)
    refine ⟨?_, ?_⟩
    · calc
        (1 : ℝ) = ∫ _ : R, (1 : ℝ) ∂μ := by simp
        _ ≤ ∫ z : R, ℓ z ∂μ := integral_mono (integrable_const 1) hℓ_int fun z ↦ (hℓ_bd z).1
    · calc
        ∫ z : R, ℓ z ∂μ ≤ ∫ _ : R, M₂ ∂μ :=
            integral_mono hℓ_int (integrable_const M₂) fun z ↦ (hℓ_bd z).2
        _ = M₂ := by simp
  let L_bar : ℝ :=
    ∫ z : R, (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu z.1)) ∂μ
  have hL_pos : 0 < L_bar := lt_of_lt_of_le zero_lt_one hL_bar_bd.1
  have hg₀_mean :
      ∫ z : R, (∫ ω, cycleBlockSum R R₁ g₀ ω ∂(controlledChainLaw P u hu z.1)) ∂μ = 0 := by
    have hint := integral_renewalInvariantMeasure_eq P hR hR₁ hsub hEC u hu μ hg₀_m hg₀_bd
    have hπ_zero : ∫ y, g₀ y ∂π = 0 := by
      have hg_int : Integrable g π := Integrable.of_bound hg.aestronglyMeasurable M
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)
      simp only [g₀]
      rw [integral_sub hg_int (integrable_const c₀), integral_const, probReal_univ, one_smul,
        sub_self]
    rw [hπ_zero] at hint
    rcases div_eq_zero_iff.mp hint.symm with hnum | hden
    · simpa only [cycleBlockSum_def] using hnum
    · exfalso; linarith [hL_bar_bd.1]
  let K_fn : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) / L_bar⌋₊
  have hK_le : ∀ n : ℕ, K_fn n ≤ n := fun n ↦ by
    refine Nat.floor_le_of_le ?_
    exact div_le_self (Nat.cast_nonneg n) hL_bar_bd.1
  have hKL_bd : ∀ n : ℕ, |(n : ℝ) - (K_fn n : ℝ) * L_bar| ≤ M₂ := fun n ↦ by
    have h1 : (K_fn n : ℝ) * L_bar ≤ (n : ℝ) := by
      have hfl := Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hL_pos.le)
      exact (le_div_iff₀ hL_pos).mp hfl
    have h2 : (n : ℝ) < ((K_fn n : ℝ) + 1) * L_bar := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) / L_bar)
      exact (div_lt_iff₀ hL_pos).mp hfl
    rw [abs_le]
    constructor <;> linarith [hL_bar_bd.2]
  have hblock1 : ∀ ω : ℕ → E,
      cycleBlockSum R R₁ (fun _ : E ↦ (1 : ℝ)) ω = ((returnTimeAfterExit R R₁ ω).toNat : ℝ) :=
    fun ω ↦ by simp [cycleBlockSum_def]
  have h1_mean :
      ∫ z : R, (∫ ω, cycleBlockSum R R₁ (fun _ : E ↦ (1 : ℝ)) ω
        ∂(controlledChainLaw P u hu z.1)) ∂μ = L_bar := by
    simp_rw [hblock1]
    rfl
  have ht_g₀ := tendsto_div_integral_abs_sum_sub_mean_zero P R R₁ hR hR₁ hsub hEC hER u hu
    ⟨x, hx⟩ hg₀_m hg₀_bd K_fn hK_le
  dsimp only at ht_g₀
  rw [hg₀_mean] at ht_g₀
  simp only [sub_zero] at ht_g₀
  have ht_one := tendsto_div_integral_abs_sum_sub_mean_zero P R R₁ hR hR₁ hsub hEC hER u hu
    ⟨x, hx⟩ (g := fun _ : E ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ ↦ by norm_num) K_fn
    hK_le
  dsimp only at ht_one
  rw [h1_mean] at ht_one
  have ht_rem : Tendsto (fun n : ℕ ↦ (2 * M) * M₂ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_maj : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∫ ω, |∑ k ∈ Finset.range (K_fn n),
        cycleBlockSum R R₁ g₀
          (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω)|
        ∂(controlledChainLaw P u hu x) +
      (2 * M) * ((1 / (n : ℝ)) * ∫ ω, |∑ k ∈ Finset.range (K_fn n),
        (cycleBlockSum R R₁ (fun _ : E ↦ (1 : ℝ))
          (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω) - L_bar)|
        ∂(controlledChainLaw P u hu x)) +
      (2 * M) * M₂ / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (ht_g₀.add (ht_one.const_mul (2 * M))).add ht_rem
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ ht_maj
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have heq_sub : (1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g (ω i)
        ∂(controlledChainLaw P u hu x) - c₀ =
      (1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g₀ (ω i) ∂(controlledChainLaw P u hu x) := by
    have hint_g : Integrable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range n, g (ω i))
        (controlledChainLaw P u hu x) :=
      Integrable.of_bound
        (Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)).aestronglyMeasurable
        ((n : ℝ) * M) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ ↦ hM (ω i)).trans_eq
              (by simp [Finset.sum_const, mul_comm])))
    have heq_fn : (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range n, g₀ (ω i)) =
        fun ω : ℕ → E ↦ (∑ i ∈ Finset.range n, g (ω i)) - (n : ℝ) * c₀ := by
      ext ω
      simp [g₀, Finset.sum_sub_distrib, Finset.sum_const]
    rw [heq_fn, integral_sub hint_g (integrable_const ((n : ℝ) * c₀)), integral_const,
      probReal_univ, one_smul]
    field_simp [hn0.ne']
  rw [Real.norm_eq_abs, heq_sub, abs_mul, abs_of_pos (div_pos zero_lt_one hn0)]
  let S_K : (ℕ → E) → ℝ := fun ω ↦ ∑ k ∈ Finset.range (K_fn n),
    cycleBlockSum R R₁ g₀ (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω)
  let D_K : (ℕ → E) → ℝ := fun ω ↦ ∑ k ∈ Finset.range (K_fn n),
    (cycleBlockSum R R₁ (fun _ : E ↦ (1 : ℝ))
      (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω) - L_bar)
  have hSn_int : Integrable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range n, g₀ (ω i))
      (controlledChainLaw P u hu x) :=
    Integrable.of_bound
      (Finset.measurable_sum _ fun i _ ↦ hg₀_m.comp (measurable_pi_apply i)).aestronglyMeasurable
      ((n : ℝ) * (2 * M)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hg₀_bd (ω i)).trans_eq
            (by simp [Finset.sum_const, mul_comm])))
  have hSK_int : Integrable S_K (controlledChainLaw P u hu x) :=
    integrable_finsetSum _ fun k _ ↦
      (integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu hx k hg₀_m hg₀_bd).1
  have hDK_int : Integrable D_K (controlledChainLaw P u hu x) :=
    integrable_finsetSum _ fun k _ ↦
      (integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu hx k
        (g := fun _ : E ↦ (1 : ℝ)) measurable_const (M := 1)
        (fun _ ↦ by norm_num)).1.sub (integrable_const _)
  have hae_K := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu hx (K_fn n)
  have hae_pw : ∀ᵐ ω ∂(controlledChainLaw P u hu x),
      |∑ i ∈ Finset.range n, g₀ (ω i)| ≤ |S_K ω| + (2 * M) * (|D_K ω| + M₂) := by
    filter_upwards [hae_K] with ω ⟨hfin, _⟩
    have hsum_g : S_K ω = ∑ t ∈ Finset.range (iterReturnTime R R₁ (K_fn n) ω).toNat, g₀ (ω t) :=
      sum_range_cycleBlockSum_eq R R₁ g₀ (K_fn n) hfin
    have hsum_1 : ∑ k ∈ Finset.range (K_fn n),
          cycleBlockSum R R₁ (fun _ : E ↦ (1 : ℝ))
            (stoppedValue (fun j ↦ (shift E)^[j]) (iterReturnTime R R₁ k) ω) =
        ((iterReturnTime R R₁ (K_fn n) ω).toNat : ℝ) := by
      rw [sum_range_cycleBlockSum_eq R R₁ (fun _ : E ↦ (1 : ℝ)) (K_fn n) hfin]
      simp [Finset.sum_const]
    have hDK_eq : D_K ω = ((iterReturnTime R R₁ (K_fn n) ω).toNat : ℝ) - (K_fn n : ℝ) * L_bar := by
      dsimp [D_K]
      rw [Finset.sum_sub_distrib, hsum_1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdiff := abs_sum_range_sub_sum_range_le (mul_nonneg zero_le_two hM0) hg₀_bd n
      (iterReturnTime R R₁ (K_fn n) ω).toNat ω
    rw [← hsum_g] at hdiff
    have hlen : |(n : ℝ) - ((iterReturnTime R R₁ (K_fn n) ω).toNat : ℝ)| ≤ |D_K ω| + M₂ := by
      have hrew : (n : ℝ) - ((iterReturnTime R R₁ (K_fn n) ω).toNat : ℝ) =
          ((n : ℝ) - (K_fn n : ℝ) * L_bar) - D_K ω := by
        rw [hDK_eq]; ring
      rw [hrew]
      exact (abs_sub _ _).trans (by linarith [hKL_bd n])
    calc
      |∑ i ∈ Finset.range n, g₀ (ω i)|
        ≤ |S_K ω| + |(∑ i ∈ Finset.range n, g₀ (ω i)) - S_K ω| := by
          have h1 := abs_add_le (S_K ω) ((∑ i ∈ Finset.range n, g₀ (ω i)) - S_K ω)
          simpa using h1
      _ ≤ |S_K ω| + (2 * M) * |(n : ℝ) - ((iterReturnTime R R₁ (K_fn n) ω).toNat : ℝ)| := by
          gcongr
      _ ≤ |S_K ω| + (2 * M) * (|D_K ω| + M₂) := by gcongr
  have hDM2_int : Integrable (fun ω ↦ |D_K ω| + M₂) (controlledChainLaw P u hu x) :=
    hDK_int.abs.add (integrable_const M₂)
  have h2MD_int : Integrable (fun ω ↦ (2 * M) * (|D_K ω| + M₂)) (controlledChainLaw P u hu x) :=
    hDM2_int.const_mul (2 * M)
  have hint_mono : |∫ ω, ∑ i ∈ Finset.range n, g₀ (ω i) ∂(controlledChainLaw P u hu x)| ≤
      (∫ ω, |S_K ω| ∂(controlledChainLaw P u hu x)) +
        (2 * M) * (∫ ω, |D_K ω| ∂(controlledChainLaw P u hu x)) + (2 * M) * M₂ := by
    calc
      |∫ ω, ∑ i ∈ Finset.range n, g₀ (ω i) ∂(controlledChainLaw P u hu x)|
        ≤ ∫ ω, |∑ i ∈ Finset.range n, g₀ (ω i)| ∂(controlledChainLaw P u hu x) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (|S_K ω| + (2 * M) * (|D_K ω| + M₂)) ∂(controlledChainLaw P u hu x) :=
          integral_mono_ae hSn_int.abs (hSK_int.abs.add h2MD_int) hae_pw
      _ = (∫ ω, |S_K ω| ∂(controlledChainLaw P u hu x)) +
            (2 * M) * ((∫ ω, |D_K ω| ∂(controlledChainLaw P u hu x)) + M₂) := by
          rw [integral_add hSK_int.abs h2MD_int, integral_const_mul,
            integral_add hDK_int.abs (integrable_const M₂), integral_const,
            probReal_univ, one_smul]
      _ = (∫ ω, |S_K ω| ∂(controlledChainLaw P u hu x)) +
            (2 * M) * (∫ ω, |D_K ω| ∂(controlledChainLaw P u hu x)) + (2 * M) * M₂ := by ring
  calc
    (1 / (n : ℝ)) * |∫ ω, ∑ i ∈ Finset.range n, g₀ (ω i) ∂(controlledChainLaw P u hu x)|
      ≤ (1 / (n : ℝ)) * ((∫ ω, |S_K ω| ∂(controlledChainLaw P u hu x)) +
          (2 * M) * (∫ ω, |D_K ω| ∂(controlledChainLaw P u hu x)) + (2 * M) * M₂) :=
        mul_le_mul_of_nonneg_left hint_mono (div_nonneg zero_le_one hn0.le)
    _ = (1 / (n : ℝ)) * ∫ ω, |S_K ω| ∂(controlledChainLaw P u hu x) +
          (2 * M) * ((1 / (n : ℝ)) * ∫ ω, |D_K ω| ∂(controlledChainLaw P u hu x)) +
          (2 * M) * M₂ / (n : ℝ) := by ring

end CycleLawOfLargeNumbers

end Papers.arxiv_2412_00587
