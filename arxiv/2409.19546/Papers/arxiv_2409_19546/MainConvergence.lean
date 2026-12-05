module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import Papers.arxiv_2409_19546.LearningRates
public import Papers.arxiv_2409_19546.InexactKMRate
public import Papers.arxiv_2409_19546.BorkarExtension
public import Papers.arxiv_2409_19546.PoissonBounds

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries

/-!
# Almost Sure Convergence of Markovian Nonexpansive Stochastic Approximation

Formalization of `thm:main_conv_result` and its supporting lemmas from Section 3 and Appendix B of
Blaser–Zhang (`arXiv:2409.19546v1`).

## Source correspondence (`icml2025.tex`)

* `lem: beppo levi`: `lintegral_tendsto_of_monotone`, `ae_tendsto_finite_of_monotone_bdd_integral`.
* `lem:sup_M`, `lem: M rate`: `integral_barSum_poissonMartingale_le_one_add_tauClock`,
  `integral_barSum_poissonMartingale_le`, `tendsto_doubleBarSum_poissonMartingale_ae`.
* `lem:sup_e1`–`lem:sup_e3`: `tendsto_doubleBarSum_e1_ae`,
  `norm_barSum_poissonErr2_le_of_summable`,
  `summable_skmStep_mul_norm_barSum_poissonErr2_of_summable`, `tendsto_doubleBarSum_poissonErr2_ae`,
  `norm_poissonErr3_le_of_summable`, `norm_barSum_poissonErr3_le_of_summable`,
  `summable_skmStep_mul_norm_barSum_poissonErr3_of_summable`, `tendsto_doubleBarSum_poissonErr3_ae`.
* `lem:martingale_series_bound`, `lem:ak_e2`, `lem:ak_e3`:
  `ae_tendsto_sum_skmStep_poissonMartingale`, `ae_isBounded_sum_skmStep_poissonMartingale`,
  `norm_sum_skmStep_poissonErr2_bdd_of_summable`, `ae_isBounded_sum_skmStep_poissonErr2`,
  `summable_skmStep_mul_norm_poissonErr3_of_summable`, `ae_isBounded_sum_skmStep_poissonErr3`.
* `eq:sum_Uk_converges`, `lem:xi_noise_convergence`, `eq:limit_to_0`:
  `summable_skmStep_mul_norm_noiseTracker_ae`,
  `ae_isBounded_noiseTracker_and_kushnerClark_totalNonMartingale`,
  `tendsto_noiseTracker_zero_of_isBounded_ae`, `tendsto_noiseTracker_zero_ae`.
* `lem: applying bravo 2.1`, `thm:main_conv_result`:
  `tendsto_skmIterate_fixedPoint_of_noiseTracker`, `main_convergence_result_of_unichain`,
  `main_convergence_result`.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology
open PaperLib
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2409_19546

/-! ### Monotone Convergence and Almost-Sure Finiteness (`lem: beppo levi`) -/

section BeppoLevi

/-- Monotone convergence theorem on `L^+` (`lem: beppo levi`, `icml2025.tex:841-843`). -/
theorem lintegral_tendsto_of_monotone {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} {f_lim : Ω → ℝ≥0∞}
    (hf_meas : ∀ n, AEMeasurable (f n) μ)
    (hf_mono : ∀ᵐ ω ∂μ, Monotone (fun n ↦ f n ω))
    (hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (f_lim ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, f n ω ∂μ) atTop (𝓝 (∫⁻ ω, f_lim ω ∂μ)) :=
  MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_lim

/-- Almost-sure finite convergence for a nonnegative monotone sequence of integrable real
functions with uniformly bounded expectations. -/
theorem ae_tendsto_finite_of_monotone_bdd_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hf_nn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hf_mono : ∀ n, f n ≤ᵐ[μ] f (n + 1)) (hC : ∃ C : ℝ, ∀ n, ∫ ω, f n ω ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := hC
  let d : ℕ → Ω → ℝ := fun n ω ↦ match n with | 0 => f 0 ω | k + 1 => f (k + 1) ω - f k ω
  have hd_int : ∀ n, Integrable (d n) μ := fun
    | 0 => hf_int 0
    | k + 1 => (hf_int (k + 1)).sub (hf_int k)
  have hd_nn : ∀ n, 0 ≤ᵐ[μ] d n := fun
    | 0 => hf_nn 0
    | k + 1 => (hf_mono k).mono fun ω hω ↦ by dsimp only [d, Pi.zero_apply]; linarith
  have hpart : ∀ n ω, ∑ k ∈ Finset.range (n + 1), d k ω = f n ω := fun n ω ↦ by
    induction n with
    | zero => simp [d]
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [d]; ring
  have hsum_int : Summable (fun n ↦ ∫ ω, d n ω ∂μ) := by
    refine summable_of_sum_range_le (fun n ↦ integral_nonneg_of_ae (hd_nn n))
      (c := max C 0) fun
      | 0 => by simp
      | m + 1 => by
        rw [← integral_finsetSum _ fun k _ ↦ hd_int k,
          show (fun ω ↦ ∑ k ∈ Finset.range (m + 1), d k ω) = f m from funext (hpart m)]
        exact (hC m).trans (le_max_left C 0)
  filter_upwards [ae_summable_of_nonneg_of_summable_integral hd_int hd_nn hsum_int] with ω hsum
  exact ⟨∑' k, d k ω,
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ hpart n ω⟩

end BeppoLevi

/-! ### Double-Bar Almost-Sure Finiteness (`lem:sup_M`, `lem:sup_e1`, `lem:sup_e2`, `lem:sup_e3`) -/

section DoubleBarBounds

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) :=
  (Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩) (fun _ _ ↦ rfl)).symm

private lemma sum_Icc_le_tsum_nonneg {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hsum : Summable f) (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k ≤ ∑' k, f k :=
  (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun _ _ _ ↦ hf0 _).trans
    (hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ hf0 _)

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.succ_sub_one, ih]; ring

private lemma summable_skmStep_sq {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hτ1 : 0 < tauClock (skmStep b) 1 :=
    tauClock_pos (fun k hk ↦ skmStep_pos b (by omega)) (fun k _ ↦ skmStep_lt_one hb0 k) le_rfl
  refine (summable_skmStep_sq_mul_tauClock hb45 hb1 |>.mul_left
    (tauClock (skmStep b) 1)⁻¹).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · have hmono := tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0.le) (Nat.pos_of_ne_zero hk)
    have h1τ : 1 ≤ (tauClock (skmStep b) 1)⁻¹ * tauClock (skmStep b) k := by
      rw [← inv_mul_cancel₀ hτ1.ne']; exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ1.le)
    exact (le_mul_of_one_le_right (sq_nonneg _) h1τ).trans_eq (by ring)

private lemma not_summable_skmStep_succ {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ¬ Summable (fun k ↦ skmStep b (k + 1)) := by
  intro hsum
  have hle : ∀ n : ℕ, tauClock (skmStep b) n ≤ ∑' k, skmStep b (k + 1) := fun n ↦
    (tauClock_skmStep_le_sum b n).trans <|
      (sum_Icc_one_eq_sum_range_succ (skmStep b) n).le.trans
        (hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ skmStep_nonneg b _)
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_tauClock_skmStep_atTop hb0 hb1).eventually_gt_atTop (∑' k, skmStep b (k + 1)))
  linarith [hn n le_rfl, hle n]

private lemma one_add_tauClock_le_mul_tauClock_of_le {b : ℝ} (hb0 : 0 < b) {k m : ℕ}
    (hk : k ≤ m) (hm : 1 ≤ m) :
    1 + tauClock (skmStep b) k ≤
      ((tauClock (skmStep b) 1)⁻¹ + 1) * tauClock (skmStep b) m := by
  have hτ1 : 0 < tauClock (skmStep b) 1 :=
    tauClock_pos (fun j hj ↦ skmStep_pos b (by omega)) (fun j _ ↦ skmStep_lt_one hb0 j) le_rfl
  have h1τ : 1 ≤ (tauClock (skmStep b) 1)⁻¹ * tauClock (skmStep b) m := by
    rw [← inv_mul_cancel₀ hτ1.ne']
    exact mul_le_mul_of_nonneg_left (tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0.le) hm)
      (inv_nonneg.mpr hτ1.le)
  linarith [tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0.le) hk]

private lemma sum_Icc_smul_sub_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (u : ℕ → E) :
    ∀ {m j : ℕ}, 1 ≤ m → m ≤ j →
      ∑ k ∈ Finset.Icc m j, a k • (u (k - 1) - u k) =
        a (m - 1) • u (m - 1) - a j • u j -
          ∑ k ∈ Finset.Icc m j, (a (k - 1) - a k) • u (k - 1) := by
  intro m j hm hmj
  induction j, hmj using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton, smul_sub, sub_smul]; abel
  | succ j hmj ih =>
    have hsplit : Finset.Icc m (j + 1) = insert (j + 1) (Finset.Icc m j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    simp only [Nat.succ_sub_one, smul_sub, sub_smul]; abel

private lemma barSum_memLp_two {F Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} (α : ℕ → ℝ) {u : ℕ → Ω → F}
    (hu_L2 : ∀ n ≥ 1, MemLp (u n) 2 μ) (m : ℕ) :
    MemLp (barSum α u m) 2 μ := by
  rw [show barSum α u m = fun ω ↦ ∑ k ∈ Finset.Icc 1 m, (alphaProd α k m • u k) ω from
    funext fun ω ↦ by simp [barSum_def]]
  exact memLp_finsetSum (Finset.Icc 1 m) fun k hk ↦
    (hu_L2 k (Finset.mem_Icc.mp hk).1).const_smul (alphaProd α k m)

private lemma ae_tendsto_doubleBarSum_of_summable_integral {F Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {u : ℕ → Ω → F}
    (hu_L2 : ∀ n ≥ 1, MemLp (u n) 2 μ)
    (hsum : Summable (fun k ↦ ∫ ω, α k * ‖barSum α u (k - 1) ω‖ ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ α k * ‖barSum α u (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ doubleBarSum α u n ω) atTop (𝓝 L) := by
  let g : ℕ → Ω → ℝ := fun k ω ↦ α k * ‖barSum α u (k - 1) ω‖
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
    ((barSum_memLp_two α hu_L2 (k - 1)).integrable one_le_two).norm.const_mul (α k)
  refine ⟨ae_summable_of_nonneg_of_summable_integral hg_int
    (fun k ↦ ae_of_all μ fun ω ↦ mul_nonneg (hα k) (norm_nonneg _)) hsum, ?_⟩
  have hdb_eq : ∀ n, (fun ω ↦ doubleBarSum α u n ω) = fun ω ↦ ∑ k ∈ Finset.Icc 1 n, g k ω :=
    fun n ↦ funext (doubleBarSum_def α u n)
  have hdb_int : ∀ n, Integrable (fun ω ↦ doubleBarSum α u n ω) μ := fun n ↦ by
    rw [hdb_eq n]; exact integrable_finsetSum _ fun k _ ↦ hg_int k
  have hbdd : ∃ C : ℝ, ∀ n, ∫ ω, doubleBarSum α u n ω ∂μ ≤ C :=
    ⟨∑' k, ∫ ω, g k ω ∂μ, fun n ↦ by
      rw [hdb_eq n, integral_finsetSum _ fun k _ ↦ hg_int k]
      exact sum_Icc_le_tsum_nonneg (fun k ↦ integral_nonneg fun ω ↦
        mul_nonneg (hα k) (norm_nonneg _)) hsum n⟩
  exact ae_tendsto_finite_of_monotone_bdd_integral hdb_int
    (fun n ↦ ae_of_all μ fun ω ↦ by
      rw [Pi.zero_apply, doubleBarSum_def]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (norm_nonneg _))
    (fun n ↦ ae_of_all μ fun ω ↦ doubleBarSum_mono hα u ω (Nat.le_succ n)) hbdd

private lemma tendsto_doubleBarSum_of_ae_summable {F Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {α : ℕ → ℝ} (hα0 : α 0 = 0)
    {u : ℕ → Ω → F} (hsum_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ α k * ‖barSum α u (k - 1) ω‖)) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ α k * ‖barSum α u (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ doubleBarSum α u n ω) atTop (𝓝 L) := by
  refine ⟨hsum_ae, ?_⟩
  filter_upwards [hsum_ae] with ω hω
  refine ⟨∑' k, α k * ‖barSum α u (k - 1) ω‖,
    (hω.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [doubleBarSum_def, Finset.sum_range_succ', hα0, zero_mul, add_zero]
  exact (sum_Icc_one_eq_sum_range_succ (fun k ↦ α k * ‖barSum α u (k - 1) ω‖) n).symm

/-- Non-asymptotic expectation bound for the averaged martingale noise (`1 + τ_n` form):
`E[‖\bar{M}_n‖] ≤ C (1 + τ_n) √α_{n+1}` for all `n : ℕ`. -/
theorem integral_barSum_poissonMartingale_le_one_add_tauClock {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖barSum (skmStep b)
          (poissonMartingale P (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ∂μ ≤
        C * (1 + tauClock (skmStep b) n) * Real.sqrt (skmStep b (n + 1)) := by
  have : Nonempty Y := hU.nonempty
  have hb0 : 0 < b := by linarith
  let α := skmStep b
  let x := skmIterate H α Y_seq e₁ x₀
  let M := poissonMartingale P (poissonLift H hU.deviationMatrix) x Y_seq
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable
  have hM_L2 : ∀ j, MemLp (M (j + 1)) 2 μ := fun j ↦
    memLp_poissonMartingale hU hH α hx₀_L2 hY_ae he₁_L2 j
  let T := (toEuclidean E).toContinuousLinearMap
  let S := (toEuclidean E).symm.toContinuousLinearMap
  have hTM_mds : IsMartingaleDifference (fun j ω ↦ T (M (j + 1) ω)) 𝒢 μ :=
    isMartingaleDifference_toEuclidean_poissonMartingale hU hH α hx₀_meas hx₀_L2 he₁_meas
      he₁_L2 hMC
  obtain ⟨C₂, hC₂, hbd_sq⟩ := integral_toEuclidean_norm_poissonMartingale_sq_le_one_add_tauClock
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  refine ⟨‖S‖ * C₂, mul_nonneg (norm_nonneg S) hC₂, fun n ↦ ?_⟩
  let w : ℕ → Ω → ℝ := fun j _ ↦ alphaProd α (j + 1) n
  have hw_L2 : ∀ j, MemLp (fun ω ↦ w j ω • T (M (j + 1) ω)) 2 μ := fun j ↦
    (T.comp_memLp' (hM_L2 j)).const_smul (alphaProd α (j + 1) n)
  let barTM : Ω → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun ω ↦ T (barSum α M n ω)
  have hbarTM_eq : barTM = weightedNoiseSum w (fun j ω ↦ T (M (j + 1) ω)) n := by
    funext ω; dsimp only [barTM, w]
    rw [barSum_def, weightedNoiseSum_def, sum_Icc_one_eq_sum_range_succ, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul T _ _
  have hbarTM_L2 : MemLp barTM 2 μ := by rw [hbarTM_eq]; exact memLp_weightedNoiseSum hw_L2 n
  have hbarM_L2 : MemLp (barSum α M n) 2 μ := barSum_memLp_two α (fun k hk ↦ by
    rw [← Nat.sub_add_cancel hk]; exact hM_L2 (k - 1)) n
  have hint_S : ∫ ω, ‖barSum α M n ω‖ ∂μ ≤ ‖S‖ * ∫ ω, ‖barTM ω‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hbarM_L2.integrable one_le_two).norm
      ((hbarTM_L2.integrable one_le_two).norm.const_mul ‖S‖) fun ω ↦ ?_
    simpa [barTM, S, T] using S.le_opNorm (barTM ω)
  have hpyth : ∫ ω, ‖barTM ω‖ ^ 2 ∂μ =
      ∑ j ∈ Finset.range n, alphaProd α (j + 1) n ^ 2 * ∫ ω, ‖T (M (j + 1) ω)‖ ^ 2 ∂μ := by
    rw [hbarTM_eq, hTM_mds.integral_norm_weightedNoiseSum_sq_eq (fun _ ↦ stronglyMeasurable_const)
      hw_L2 n]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have h_αsq : ∑ j ∈ Finset.range n, alphaProd α (j + 1) n ^ 2 ≤ skmStep b (n + 1) := by
    rw [← sum_Icc_one_eq_sum_range_succ (fun k ↦ alphaProd α k n ^ 2) n]
    cases n with
    | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact skmStep_nonneg b 1
    | succ m => exact sum_alphaProd_skmStep_sq_le hb0 hb1 (Nat.succ_pos m)
  have hτ_mono := tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0.le)
  have hτn : 0 ≤ 1 + tauClock α n :=
    add_nonneg zero_le_one (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n)
  have hsum_sq_le : ∫ ω, ‖barTM ω‖ ^ 2 ∂μ ≤ (C₂ * (1 + tauClock α n)) ^ 2 * skmStep b (n + 1) := by
    rw [hpyth]
    calc ∑ j ∈ Finset.range n, alphaProd α (j + 1) n ^ 2 * ∫ ω, ‖T (M (j + 1) ω)‖ ^ 2 ∂μ
        ≤ ∑ j ∈ Finset.range n, alphaProd α (j + 1) n ^ 2 * (C₂ ^ 2 * (1 + tauClock α j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbd_sq j) (sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range n, alphaProd α (j + 1) n ^ 2 * (C₂ ^ 2 * (1 + tauClock α n) ^ 2) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (add_nonneg zero_le_one (tauClock_nonneg (skmStep_nonneg b)
              (skmStep_le_one hb0.le) j)) (add_le_add le_rfl
                (hτ_mono (Finset.mem_range.mp hj).le)) 2) (sq_nonneg _)) (sq_nonneg _)
      _ = (C₂ * (1 + tauClock α n)) ^ 2 * ∑ j ∈ Finset.range n, alphaProd α (j + 1) n ^ 2 := by
          rw [← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_αsq (sq_nonneg _)
  have hsqrt_le : ∫ ω, ‖barTM ω‖ ∂μ ≤ C₂ * (1 + tauClock α n) * Real.sqrt (skmStep b (n + 1)) := by
    have hs := Real.sqrt_le_sqrt ((sq_integral_norm_le_integral_norm_sq hbarTM_L2).trans hsum_sq_le)
    rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hC₂ hτn)] at hs
  exact (hint_S.trans (mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg S))).trans_eq (by ring)

/-- Non-asymptotic expectation bound for the averaged martingale noise (`lem: M rate`,
`icml2025.tex:1662`): `E[‖\bar{M}_n‖] ≤ C τ_n √α_{n+1}` for all `n : ℕ`. -/
theorem integral_barSum_poissonMartingale_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖barSum (skmStep b)
          (poissonMartingale P (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ∂μ ≤
        C * tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := integral_barSum_poissonMartingale_le_one_add_tauClock
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  refine ⟨C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1), mul_nonneg hC₀ (by
    have := tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 1; positivity), fun
    | 0 => by simp [barSum_zero]
    | m + 1 => (hbd (m + 1)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (one_add_tauClock_le_mul_tauClock_of_le hb0 le_rfl (Nat.succ_pos m)) hC₀)
        (Real.sqrt_nonneg (skmStep b (m + 2)))).trans_eq (by ring))⟩

/-- Almost-sure summability and convergence of `\bar{\bar{M}}_n` (`lem:sup_M`,
`icml2025.tex:1312`). -/
theorem tendsto_doubleBarSum_poissonMartingale_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    let M := poissonMartingale P (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq
    (∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖barSum (skmStep b) M (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ doubleBarSum (skmStep b) M n ω) atTop (𝓝 L) := by
  intro M
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable
  have hM_L2 : ∀ n ≥ 1, MemLp (M n) 2 μ := fun n hn ↦ by
    rw [← Nat.sub_add_cancel hn]
    exact memLp_poissonMartingale hU hH (skmStep b) hx₀_L2 hY_ae he₁_L2 (n - 1)
  obtain ⟨C, hC, hbd⟩ := integral_barSum_poissonMartingale_le
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  have hsum_int : Summable (fun k ↦ ∫ ω, skmStep b k * ‖barSum (skmStep b) M (k - 1) ω‖ ∂μ) := by
    refine ((summable_skmStep_rpow_three_halves_mul_tauClock_pred hb45 hb1).mul_left
      C).of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦
        mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)) fun k ↦ ?_
    rw [integral_const_mul]
    rcases k with _ | _ | m
    · simp
    · simp [barSum_zero]
    · have hm2 : m + 1 + 1 = m + 2 := by ring
      have hkpos : 0 < skmStep b (m + 2) := skmStep_pos b (Nat.succ_ne_zero (m + 1))
      have hrpow : skmStep b (m + 2) * Real.sqrt (skmStep b (m + 2)) =
          skmStep b (m + 2) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hkpos, Real.rpow_one]
      have h1 := mul_le_mul_of_nonneg_left (hbd (m + 1)) (skmStep_nonneg b (m + 2))
      rw [Nat.add_sub_cancel, hm2]; rw [hm2] at h1
      exact h1.trans_eq (by rw [← hrpow]; ring)
  exact ae_tendsto_doubleBarSum_of_summable_integral (skmStep_nonneg b) hM_L2 hsum_int

/-- Almost-sure summability and convergence of `\bar{\bar{\varepsilon}}^{(1)}_n` (`lem:sup_e1`,
`icml2025.tex:1352`). -/
theorem tendsto_doubleBarSum_e1_ae {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    {e₁ : ℕ → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖barSum (skmStep b) e₁ (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ doubleBarSum (skmStep b) e₁ n ω) atTop (𝓝 L) := by
  have hb0 : 0 ≤ b := by linarith
  have he_int : ∀ j ≥ 1, Integrable (fun ω ↦ ‖e₁ j ω‖) μ := fun j hj ↦
    ((he₁_L2 j hj).integrable one_le_two).norm
  have hsum_int :
      Summable (fun k ↦ ∫ ω, skmStep b k * ‖barSum (skmStep b) e₁ (k - 1) ω‖ ∂μ) := by
    refine (summable_skmStep_mul_sum_alphaProd_integral_norm_e1 hb45 hb1 he₁_L2
      he₁_sq).of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦
        mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)) fun k ↦ ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (skmStep_nonneg b k)
    refine (integral_mono
      ((barSum_memLp_two (skmStep b) he₁_L2 (k - 1)).integrable one_le_two).norm
      (integrable_finsetSum (Finset.Icc 1 (k - 1)) fun j hj ↦
        (he_int j (Finset.mem_Icc.mp hj).1).const_mul (alphaProd (skmStep b) j (k - 1)))
      fun ω ↦ ?_).trans_eq ?_
    · rw [barSum_def]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [norm_smul,
        Real.norm_of_nonneg (alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0) j _)]
    · rw [integral_finsetSum _ fun j hj ↦ (he_int j (Finset.mem_Icc.mp hj).1).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  exact ae_tendsto_doubleBarSum_of_summable_integral (skmStep_nonneg b) he₁_L2 hsum_int

private lemma norm_sum_Icc_smul_poissonErr2_le {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (ω : Ω)
    (a : ℕ → ℝ) {m j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) :
    ‖∑ k ∈ Finset.Icc m j, a k • poissonErr2 ν x Y_seq k ω‖ ≤
      |a (m - 1)| * ‖ν (x (m - 1) ω) (Y_seq m ω)‖ +
        |a j| * ‖ν (x j ω) (Y_seq (j + 1) ω)‖ +
        ∑ k ∈ Finset.Icc m j, |a (k - 1) - a k| * ‖ν (x (k - 1) ω) (Y_seq k ω)‖ := by
  let u : ℕ → E := fun k ↦ ν (x k ω) (Y_seq (k + 1) ω)
  have heq : ∑ k ∈ Finset.Icc m j, a k • poissonErr2 ν x Y_seq k ω =
      ∑ k ∈ Finset.Icc m j, a k • (u (k - 1) - u k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← Nat.sub_add_cancel (hm.trans (Finset.mem_Icc.mp hk).1), poissonErr2_succ]
      simp only [u, Nat.add_sub_cancel]
  rw [heq, sum_Icc_smul_sub_succ a u hm hmj, sub_eq_add_neg, sub_eq_add_neg]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs]; simp only [u, Nat.sub_add_cancel hm]; exact le_rfl
  · rw [norm_neg, norm_smul, Real.norm_eq_abs]
  · rw [norm_neg]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    simp only [u, Nat.sub_add_cancel (hm.trans (Finset.mem_Icc.mp hk).1)]

/-- Sample-path bound `‖\bar{\varepsilon}^{(2)}_n‖ ≤ ζ α_n τ_n` whenever `∑ α_k ‖e₁_k‖ < ∞`
(`lem:sup_e2`, `icml2025.tex:465-483`). -/
theorem norm_barSum_poissonErr2_le_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∃ ζ ≥ 0, ∀ n : ℕ,
      ‖barSum (skmStep b)
          (poissonErr2 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ≤
        ζ * skmStep b n * tauClock (skmStep b) n := by
  let α := skmStep b; let x := skmIterate H α Y_seq e₁ x₀
  let ν := poissonLift H hU.deviationMatrix; let e₂ := poissonErr2 ν x Y_seq
  obtain ⟨ζ₀, hζ₀, hν_all, _⟩ :=
    norm_poissonLift_skmIterate_le_of_summable hU hH hb0 Y_seq e₁ x₀ hsum
  have hτ1 : 0 < tauClock α 1 :=
    tauClock_pos (fun k hk ↦ skmStep_pos b (by omega)) (fun k _ ↦ skmStep_lt_one hb0 k) le_rfl
  refine ⟨2 * ζ₀ * ((tauClock α 1)⁻¹ + 1),
    mul_nonneg (mul_nonneg zero_le_two hζ₀) (by positivity), fun
    | 0 => by simp [barSum_zero]
    | m + 1 => ?_⟩
  have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hnorm1 := norm_sum_Icc_smul_poissonErr2_le ν x Y_seq ω
    (fun k ↦ alphaProd α k (m + 1)) le_rfl hn1
  rw [← barSum_def, Nat.sub_self, alphaProd_zero_left (skmStep_zero b), abs_zero, zero_mul,
    zero_add, alphaProd_self, abs_of_nonneg (skmStep_nonneg b (m + 1))] at hnorm1
  have hτ_mono := tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0.le)
  have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
      |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| * ‖ν (x (k - 1) ω) (Y_seq k ω)‖ ≤
        (alphaProd α k (m + 1) - alphaProd α (k - 1) (m + 1)) *
          (ζ₀ * (1 + tauClock α (m + 1))) := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkm := (Finset.mem_Icc.mp hk).2
    have hmono_k : alphaProd α (k - 1) (m + 1) ≤ alphaProd α k (m + 1) := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [Nat.sub_self]; rw [alphaProd_zero_left (skmStep_zero b)]
        exact alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 1 (m + 1)
      · rw [← Nat.sub_add_cancel hk1]
        exact alphaProd_skmStep_mono_left hb0 hb1 (by omega : 1 ≤ k - 1) (by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono_k), neg_sub]
    exact mul_le_mul_of_nonneg_left ((hν_all (k - 1) (Y_seq k ω)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hτ_mono (by omega : k - 1 ≤ m + 1))) hζ₀)) (sub_nonneg.mpr hmono_k)
  have htel := sum_Icc_sub_pred (fun k ↦ alphaProd α k (m + 1)) (m + 1)
  rw [alphaProd_self, alphaProd_zero_left (skmStep_zero b), sub_zero] at htel
  have hsum_abs : ∑ k ∈ Finset.Icc 1 (m + 1),
      |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| * ‖ν (x (k - 1) ω) (Y_seq k ω)‖ ≤
      ζ₀ * α (m + 1) * (1 + tauClock α (m + 1)) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul, htel]; ring)
  have hu_m : α (m + 1) * ‖ν (x (m + 1) ω) (Y_seq (m + 2) ω)‖ ≤
      ζ₀ * α (m + 1) * (1 + tauClock α (m + 1)) :=
    (mul_le_mul_of_nonneg_left (hν_all (m + 1) (Y_seq (m + 2) ω))
      (skmStep_nonneg b (m + 1))).trans_eq (by ring)
  have hcomb : ‖barSum α e₂ (m + 1) ω‖ ≤ 2 * ζ₀ * α (m + 1) * (1 + tauClock α (m + 1)) := by
    linarith [hnorm1, hu_m, hsum_abs]
  exact hcomb.trans ((mul_le_mul_of_nonneg_left
    (one_add_tauClock_le_mul_tauClock_of_le hb0 le_rfl hn1)
    (mul_nonneg (mul_nonneg zero_le_two hζ₀) (skmStep_nonneg b (m + 1)))).trans_eq (by ring))

/-- Pointwise sample-path summability of `α_k ‖\bar{\varepsilon}^{(2)}_{k-1}‖` (`lem:sup_e2`). -/
theorem summable_skmStep_mul_norm_barSum_poissonErr2_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    Summable (fun k ↦ skmStep b k *
      ‖barSum (skmStep b)
        (poissonErr2 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) (k - 1) ω‖) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨ζ, hζ, hbd⟩ := norm_barSum_poissonErr2_le_of_summable hU hH hb0 hb1 Y_seq e₁ x₀ hsum
  rw [← summable_nat_add_iff 1]
  refine ((summable_skmStep_sq_mul_tauClock hb45 hb1).mul_left ζ).of_nonneg_of_le
    (fun k ↦ mul_nonneg (skmStep_nonneg b (k + 1)) (norm_nonneg _)) fun
    | 0 => by simp [barSum_zero]
    | m + 1 => by
      have hα_anti := skmStep_antitone_pos hb0.le (Nat.succ_pos m) (Nat.le_succ (m + 1))
      have hτ_nn := tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) (m + 1)
      rw [Nat.succ_sub_one]
      calc skmStep b (m + 2) * ‖barSum (skmStep b) _ (m + 1) ω‖
          ≤ skmStep b (m + 2) * (ζ * skmStep b (m + 1) * tauClock (skmStep b) (m + 1)) :=
            mul_le_mul_of_nonneg_left (hbd (m + 1)) (skmStep_nonneg b (m + 2))
        _ = ζ * ((skmStep b (m + 2) * skmStep b (m + 1)) * tauClock (skmStep b) (m + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by rw [sq]; exact mul_le_mul_of_nonneg_right hα_anti (skmStep_nonneg b (m + 1)))
            hτ_nn) hζ

/-- Almost-sure convergence of `\bar{\bar{\varepsilon}}^{(2)}_n` (`lem:sup_e2`). -/
theorem tendsto_doubleBarSum_poissonErr2_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    let e₂ := poissonErr2 (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq
    (∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖barSum (skmStep b) e₂ (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ doubleBarSum (skmStep b) e₂ n ω) atTop (𝓝 L) := by
  refine tendsto_doubleBarSum_of_ae_summable (skmStep_zero b) ?_
  filter_upwards [he₁_ae] with ω hω
  exact summable_skmStep_mul_norm_barSum_poissonErr2_of_summable hU hH hb45 hb1 Y_seq e₁ x₀ hω

/-- Sample-path bound `‖ε^{(3)}_k‖ ≤ ζ α_k (τ_k + ‖e₁_k‖)` for `k ≥ 1` (`lem:sup_e3`,
`lem:ak_e3`). -/
theorem norm_poissonErr3_le_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∃ ζ ≥ 0, ∀ k ≥ 1,
      ‖poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq k ω‖ ≤
        ζ * skmStep b k * (tauClock (skmStep b) k + ‖e₁ k ω‖) := by
  have : Nonempty Y := hU.nonempty
  let α := skmStep b; let x := skmIterate H α Y_seq e₁ x₀; let ν := poissonLift H hU.deviationMatrix
  obtain ⟨Cν, hCν, _, _, hν_lip, _⟩ := norm_poissonLift_le hU hH
  obtain ⟨ζ₁, hζ₁, hx_bd⟩ := norm_skmIterate_le_one_add_tauClock hH hb0 Y_seq e₁ x₀ ω
  set CH : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖)
  set S : ℝ := ∑' k : ℕ, α k * ‖e₁ k ω‖
  have hCH : 0 ≤ CH := zero_le_sup'_norm_H_zero H
  have hS : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)
  have hτ1 : 0 < tauClock α 1 :=
    tauClock_pos (fun k hk ↦ skmStep_pos b (by omega)) (fun k _ ↦ skmStep_lt_one hb0 k) le_rfl
  set cτ : ℝ := (tauClock α 1)⁻¹ + 1; set C₀ : ℝ := Cν * (2 * ζ₁ + 2 * S + CH + 1)
  have hcτ : 0 ≤ cτ := by positivity
  have hC₀ : 0 ≤ C₀ := mul_nonneg hCν.le (by positivity)
  refine ⟨C₀ * cτ, mul_nonneg hC₀ hcτ, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [poissonErr3_succ]
  have hdiff_le : ‖x (m + 1) ω - x m ω‖ ≤ α (m + 1) * (CH + 2 * ‖x m ω‖ + ‖e₁ (m + 1) ω‖) := by
    have hstep : x (m + 1) ω - x m ω =
        α (m + 1) • (H (x m ω) (Y_seq (m + 1) ω) - x m ω + e₁ (m + 1) ω) := by
      dsimp only [x]; rw [skmIterate_succ]; abel
    rw [hstep, norm_smul, Real.norm_of_nonneg (skmStep_nonneg b (m + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (skmStep_nonneg b (m + 1))
    have h1 := norm_add_le (H (x m ω) (Y_seq (m + 1) ω) - x m ω) (e₁ (m + 1) ω)
    have h2 := norm_sub_le (H (x m ω) (Y_seq (m + 1) ω)) (x m ω)
    have h3 := norm_H_le_const_add hH (x m ω) (Y_seq (m + 1) ω)
    dsimp only [CH] at *; linarith
  have hsum_m : ∑ j ∈ Finset.Icc 1 m, α j * ‖e₁ j ω‖ ≤ S :=
    sum_Icc_le_tsum_nonneg (fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)) hsum m
  have hτ_m := tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) m
  have hinner : CH + 2 * ‖x m ω‖ + ‖e₁ (m + 1) ω‖ ≤
      (2 * ζ₁ + 2 * S + CH + 1) * (1 + tauClock α m + ‖e₁ (m + 1) ω‖) := by
    have hx := hx_bd m
    have h2S : 2 * S ≤ 2 * S * (1 + tauClock α m) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    have hCH1 : CH ≤ CH * (1 + tauClock α m) := le_mul_of_one_le_right hCH (by linarith)
    have he1 : ‖e₁ (m + 1) ω‖ ≤ (2 * ζ₁ + 2 * S + CH + 1) * ‖e₁ (m + 1) ω‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    nlinarith
  have h1τ := one_add_tauClock_le_mul_tauClock_of_le hb0 (Nat.le_succ m) (Nat.succ_pos m)
  have hcτ1 : 1 ≤ cτ := by dsimp only [cτ]; linarith [inv_nonneg.mpr hτ1.le]
  have hcomb : 1 + tauClock α m + ‖e₁ (m + 1) ω‖ ≤ cτ * (tauClock α (m + 1) + ‖e₁ (m + 1) ω‖) := by
    nlinarith [norm_nonneg (e₁ (m + 1) ω)]
  calc ‖ν (x (m + 1) ω) (Y_seq (m + 2) ω) - ν (x m ω) (Y_seq (m + 2) ω)‖
      ≤ Cν * ‖x (m + 1) ω - x m ω‖ := hν_lip _ _ _
    _ ≤ Cν * (α (m + 1) * (CH + 2 * ‖x m ω‖ + ‖e₁ (m + 1) ω‖)) :=
        mul_le_mul_of_nonneg_left hdiff_le hCν.le
    _ ≤ C₀ * α (m + 1) * (1 + tauClock α m + ‖e₁ (m + 1) ω‖) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner
          (skmStep_nonneg b (m + 1))) hCν.le).trans_eq (by dsimp only [C₀]; ring)
    _ ≤ C₀ * α (m + 1) * (cτ * (tauClock α (m + 1) + ‖e₁ (m + 1) ω‖)) :=
        mul_le_mul_of_nonneg_left hcomb (mul_nonneg hC₀ (skmStep_nonneg b (m + 1)))
    _ = C₀ * cτ * skmStep b (m + 1) * (tauClock (skmStep b) (m + 1) + ‖e₁ (m + 1) ω‖) := by ring

/-- Sample-path bound `‖\bar{\varepsilon}^{(3)}_n‖ ≤ ζ α_n ∑_{i=1}^n α_i τ_i` (`lem:sup_e3`,
`icml2025.tex:1448`). -/
theorem norm_barSum_poissonErr3_le_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∃ ζ ≥ 0, ∀ n : ℕ,
      ‖barSum (skmStep b)
          (poissonErr3 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ≤
        ζ * skmStep b n * ∑ i ∈ Finset.Icc 1 n, skmStep b i * tauClock (skmStep b) i := by
  let α := skmStep b
  let e₃ := poissonErr3 (poissonLift H hU.deviationMatrix) (skmIterate H α Y_seq e₁ x₀) Y_seq
  obtain ⟨ζ₀, hζ₀, he₃_bd⟩ := norm_poissonErr3_le_of_summable hU hH hb0 Y_seq e₁ x₀ hsum
  set S : ℝ := ∑' k : ℕ, α k * ‖e₁ k ω‖
  have hS : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)
  have hc1 : 0 < α 1 * tauClock α 1 := mul_pos (skmStep_pos b one_ne_zero)
    (tauClock_pos (fun k hk ↦ skmStep_pos b (by omega)) (fun k _ ↦ skmStep_lt_one hb0 k) le_rfl)
  refine ⟨ζ₀ * (1 + S / (α 1 * tauClock α 1)),
    mul_nonneg hζ₀ (add_nonneg zero_le_one (div_nonneg hS hc1.le)), fun
    | 0 => by simp [barSum_zero]
    | m + 1 => ?_⟩
  have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hsum_e1 : ∑ i ∈ Finset.Icc 1 (m + 1), α i * ‖e₁ i ω‖ ≤ S :=
    sum_Icc_le_tsum_nonneg (fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)) hsum (m + 1)
  have hc_le : α 1 * tauClock α 1 ≤ ∑ i ∈ Finset.Icc 1 (m + 1), α i * tauClock α i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (skmStep_nonneg b i)
      (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) i))
      (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
  have hS_le : S ≤ (S / (α 1 * tauClock α 1)) *
      ∑ i ∈ Finset.Icc 1 (m + 1), α i * tauClock α i :=
    (div_mul_cancel₀ S hc1.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hc_le (div_nonneg hS hc1.le))
  calc ‖barSum α e₃ (m + 1) ω‖
      ≤ ∑ i ∈ Finset.Icc 1 (m + 1), alphaProd α i (m + 1) * ‖e₃ i ω‖ := by
        rw [barSum_def]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg
          (alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) i (m + 1))]
    _ ≤ ∑ i ∈ Finset.Icc 1 (m + 1), α (m + 1) * (ζ₀ * α i * (tauClock α i + ‖e₁ i ω‖)) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul (alphaProd_skmStep_le_skmStep hb0 hb1
          (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
          (he₃_bd i (Finset.mem_Icc.mp hi).1) (norm_nonneg _) (skmStep_nonneg b (m + 1))
    _ = ζ₀ * α (m + 1) * ((∑ i ∈ Finset.Icc 1 (m + 1), α i * tauClock α i) +
          ∑ i ∈ Finset.Icc 1 (m + 1), α i * ‖e₁ i ω‖) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ζ₀ * α (m + 1) * ((1 + S / (α 1 * tauClock α 1)) *
          ∑ i ∈ Finset.Icc 1 (m + 1), α i * tauClock α i) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hζ₀ (skmStep_nonneg b (m + 1)))
        linarith [hsum_e1, hS_le]
    _ = _ := by ring

/-- Pointwise sample-path summability of `α_k ‖\bar{\varepsilon}^{(3)}_{k-1}‖` (`lem:sup_e3`). -/
theorem summable_skmStep_mul_norm_barSum_poissonErr3_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    Summable (fun k ↦ skmStep b k *
      ‖barSum (skmStep b)
        (poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) (k - 1) ω‖) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨ζ, hζ, hbd⟩ :=
    norm_barSum_poissonErr3_le_of_summable hU hH hb0 hb1 Y_seq e₁ x₀ hsum
  rw [← summable_nat_add_iff 1]
  refine ((summable_skmStep_sq_mul_sum_skmStep_mul_tauClock_self hb45 hb1).mul_left
    ζ).of_nonneg_of_le (fun k ↦ mul_nonneg (skmStep_nonneg b (k + 1)) (norm_nonneg _)) fun k ↦ ?_
  cases k with
  | zero => simp [barSum_zero]
  | succ m =>
    have hα_anti := skmStep_antitone_pos hb0.le (Nat.succ_pos m) (Nat.le_succ (m + 1))
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (m + 1), skmStep b j * tauClock (skmStep b) j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (skmStep_nonneg b j)
        (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) j)
    rw [Nat.succ_sub_one]
    calc skmStep b (m + 2) * ‖barSum (skmStep b) _ (m + 1) ω‖
        ≤ skmStep b (m + 2) * (ζ * skmStep b (m + 1) *
            ∑ j ∈ Finset.Icc 1 (m + 1), skmStep b j * tauClock (skmStep b) j) :=
          mul_le_mul_of_nonneg_left (hbd (m + 1)) (skmStep_nonneg b (m + 2))
      _ = ζ * ((skmStep b (m + 2) * skmStep b (m + 1)) *
            ∑ j ∈ Finset.Icc 1 (m + 1), skmStep b j * tauClock (skmStep b) j) := by ring
      _ ≤ ζ * (skmStep b (m + 1) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (m + 1), skmStep b j * tauClock (skmStep b) j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by rw [sq]; exact mul_le_mul_of_nonneg_right hα_anti (skmStep_nonneg b (m + 1)))
            hsum_nn) hζ

/-- Almost-sure convergence of `\bar{\bar{\varepsilon}}^{(3)}_n` (`lem:sup_e3`,
`icml2025.tex:1423`). -/
theorem tendsto_doubleBarSum_poissonErr3_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    let e₃ := poissonErr3 (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq
    (∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖barSum (skmStep b) e₃ (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ doubleBarSum (skmStep b) e₃ n ω) atTop (𝓝 L) := by
  refine tendsto_doubleBarSum_of_ae_summable (skmStep_zero b) ?_
  filter_upwards [he₁_ae] with ω hω
  exact summable_skmStep_mul_norm_barSum_poissonErr3_of_summable hU hH hb45 hb1 Y_seq e₁ x₀ hω

end DoubleBarBounds

/-! ### Weighted Partial-Sum Bounds (`lem:martingale_series_bound`, `lem:ak_e2`, `lem:ak_e3`) -/

section WeightedNoiseBounds

private lemma isBounded_range_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {s : E} (hu : Tendsto u atTop (𝓝 s)) : Bornology.IsBounded (Set.range u) := by
  rw [Metric.isBounded_iff_subset_closedBall s]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ dist (u k) s), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall]
  by_cases hn : n < N
  · exact (Finset.le_sup' (fun k ↦ dist (u k) s)
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right 1 _)
  · exact (hN n (not_lt.mp hn)).le.trans (le_max_left 1 _)

private lemma norm_sum_Icc_smul_le_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {v : ℕ → E} (hv : Summable (fun k ↦ α k * ‖v k‖)) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, α k • v k‖ ≤ ∑' k, α k * ‖v k‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hα k)]]
  exact sum_Icc_le_tsum_nonneg (fun k ↦ mul_nonneg (hα k) (norm_nonneg _)) hv n

/-- Almost-sure convergence, boundedness, and Kushner–Clark property for `∑ α_k M_k`
(`lem:martingale_series_bound`, `icml2025.tex:1462`). -/
theorem ae_tendsto_sum_skmStep_poissonMartingale {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    let M := poissonMartingale P (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq
    (∀ᵐ ω ∂μ, ∃ s : E,
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, skmStep b k • M k ω) atTop (𝓝 s)) ∧
      (∀ᵐ ω ∂μ, Bornology.IsBounded
        (Set.range fun n ↦ ∑ k ∈ Finset.Icc 1 n, skmStep b k • M k ω)) ∧
      ∀ᵐ ω ∂μ, ProbabilityTheory.IsKushnerClarkNoise
        (fun k ↦ skmStep b (k + 1)) (fun k ↦ M (k + 1) ω) := by
  intro M
  have hb0 : 0 < b := by linarith
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable
  let d : ℕ → Ω → E := fun k ω ↦ M (k + 1) ω
  let a : ℕ → ℝ := fun k ↦ skmStep b (k + 1)
  have hd_mds : IsMartingaleDifference d 𝒢 μ :=
    isMartingaleDifference_poissonMartingale hU hH (skmStep b) hx₀_meas hx₀_L2 he₁_meas he₁_L2 hMC
  have hd_L2 : ∀ k, MemLp (d k) 2 μ := fun k ↦
    memLp_poissonMartingale hU hH (skmStep b) hx₀_L2 hY_ae he₁_L2 k
  obtain ⟨C, hC, hM_sq⟩ := integral_norm_poissonMartingale_sq_le_one_add_tauClock
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  let g : ℕ → Ω → ℝ := fun k ω ↦ a k ^ 2 * μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | 𝒢 k] ω
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦ integrable_condExp.const_mul (a k ^ 2)
  have hg_nn : ∀ k, 0 ≤ᵐ[μ] g k := fun k ↦
    (condExp_nonneg (m := 𝒢 k) (ae_of_all _ fun _ ↦ sq_nonneg _)).mono
      fun _ hω ↦ mul_nonneg (sq_nonneg _) hω
  let cτ : ℝ := (tauClock (skmStep b) 1)⁻¹ + 1
  have hsum_int : Summable (fun k ↦ ∫ ω, g k ω ∂μ) := by
    have hsq_sum : Summable (fun k ↦ skmStep b (k + 1) ^ 2 * tauClock (skmStep b) (k + 1) ^ 2) :=
      (summable_nat_add_iff 1).mpr (summable_skmStep_sq_mul_tauClock_sq hb45 hb1)
    refine (hsq_sum.mul_left ((C * cτ) ^ 2)).of_nonneg_of_le
      (fun k ↦ integral_nonneg_of_ae (hg_nn k)) fun k ↦ ?_
    dsimp only [g]; rw [integral_const_mul, integral_condExp (𝒢.le k)]
    have h1τ := one_add_tauClock_le_mul_tauClock_of_le hb0 (Nat.le_succ k) (Nat.succ_pos k)
    have hsq1 : (C * (1 + tauClock (skmStep b) k)) ^ 2 ≤
        (C * cτ * tauClock (skmStep b) (k + 1)) ^ 2 := by
      have hnn := mul_nonneg hC (add_nonneg zero_le_one
        (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) k))
      exact pow_le_pow_left₀ hnn ((mul_le_mul_of_nonneg_left h1τ hC).trans_eq (by ring)) 2
    exact (mul_le_mul_of_nonneg_left ((hM_sq k).trans (by simpa only [mul_pow] using hsq1))
      (sq_nonneg _)).trans_eq (by ring)
  have hconv_ae : ∀ᵐ ω ∂μ, ∃ s : E,
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, skmStep b k • M k ω) atTop (𝓝 s) := by
    filter_upwards
      [ae_exists_tendsto_deterministic_weightedNoiseSum_on_event_finiteDim hd_mds hd_L2 a,
        ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hsum_int] with ω hω hsum
    obtain ⟨s, hs⟩ := hω hsum
    refine ⟨s, hs.congr fun n ↦ ?_⟩
    rw [weightedNoiseSum_def, sum_Icc_one_eq_sum_range_succ (fun k ↦ skmStep b k • M k ω) n]
  refine ⟨hconv_ae, ?_, ?_⟩
  · filter_upwards [hconv_ae] with ω ⟨_, hs⟩; exact isBounded_range_of_tendsto hs
  · filter_upwards [hconv_ae] with ω ⟨s, hs⟩
    exact ProbabilityTheory.isKushnerClarkNoise_of_tendsto
      (hs.congr fun n ↦ sum_Icc_one_eq_sum_range_succ (fun k ↦ skmStep b k • M k ω) n)

/-- Almost-sure boundedness of `∑_{k=1}^n α_k M_k` (`lem:martingale_series_bound`). -/
theorem ae_isBounded_sum_skmStep_poissonMartingale {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ ∑ k ∈ Finset.Icc 1 n,
      skmStep b k • poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq k ω) :=
  (ae_tendsto_sum_skmStep_poissonMartingale
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC).2.1

private lemma sum_Icc_abs_sub_skmStep_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    {b ζ : ℝ} (hb0 : 0 ≤ b) (hζ : 0 ≤ ζ) {u : ℕ → E}
    (hu : ∀ m ≥ 1, ‖u m‖ ≤ ζ * tauClock (skmStep b) m)
    (hsum : Summable (fun k ↦ |skmStep b k - skmStep b (k + 1)| * tauClock (skmStep b) k))
    {a j : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a j, |skmStep b (k - 1) - skmStep b k| * ‖u (k - 1)‖ ≤
      ζ * ∑' r, |skmStep b (r + (a - 1)) - skmStep b (r + (a - 1) + 1)| *
        tauClock (skmStep b) (r + (a - 1)) := by
  have hle1 : ∑ k ∈ Finset.Icc a j, |skmStep b (k - 1) - skmStep b k| * ‖u (k - 1)‖ ≤
      ζ * ∑ k ∈ Finset.Icc a j,
        |skmStep b (k - 1) - skmStep b k| * tauClock (skmStep b) (k - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_left
      (hu (k - 1) (by have := (Finset.mem_Icc.mp hk).1; omega)) (abs_nonneg _)).trans_eq (by ring)
  have hrew : ∑ k ∈ Finset.Icc a j,
      |skmStep b (k - 1) - skmStep b k| * tauClock (skmStep b) (k - 1) =
      ∑ r ∈ Finset.range (j + 1 - a),
        |skmStep b (r + (a - 1)) - skmStep b (r + (a - 1) + 1)| *
          tauClock (skmStep b) (r + (a - 1)) :=
    Finset.sum_bij (fun k _ ↦ k - a)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
      (fun r hr ↦ ⟨r + a, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega), by omega⟩)
      (fun k hk ↦ by
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [show k - a + (a - 1) = k - 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ k)])
  have hsum_sh : Summable (fun r ↦ |skmStep b (r + (a - 1)) - skmStep b (r + (a - 1) + 1)| *
      tauClock (skmStep b) (r + (a - 1))) := by
    simpa only [add_assoc] using (summable_nat_add_iff (a - 1)).mpr hsum
  have htsum := hsum_sh.sum_le_tsum (Finset.range (j + 1 - a)) fun _ _ ↦
    mul_nonneg (abs_nonneg _) (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0) _)
  exact hle1.trans (hrew ▸ mul_le_mul_of_nonneg_left htsum hζ)

/-- Sample-path uniform bound and tail-norm decay for `∑ α_k ε^{(2)}_k` (`lem:ak_e2`,
`icml2025.tex:1487`, `1581-1604`). -/
theorem norm_sum_skmStep_poissonErr2_bdd_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    let e₂ := poissonErr2 (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq
    (∃ C ≥ 0, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, skmStep b k • e₂ k ω‖ ≤ C) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ n,
        ‖∑ k ∈ Finset.Icc n j, skmStep b k • e₂ k ω‖ < ε := by
  intro e₂
  have hb0 : 0 < b := by linarith
  let α := skmStep b; let x := skmIterate H α Y_seq e₁ x₀
  let ν := poissonLift H hU.deviationMatrix; let u : ℕ → E := fun k ↦ ν (x k ω) (Y_seq (k + 1) ω)
  obtain ⟨ζ, hζ, hν_all, hν_pos⟩ :=
    norm_poissonLift_skmIterate_le_of_summable hU hH hb0 Y_seq e₁ x₀ hsum
  have hsum_abs := summable_abs_skmStep_sub_succ_mul_tauClock hb45 hb1
  have hlim_ατ := tendsto_skmStep_mul_tauClock_zero (by linarith : 1 / 2 < b) hb1
  obtain ⟨Bτ, hBτ⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_range_of_tendsto hlim_ατ)
  have hBτ_le : ∀ n, α n * tauClock α n ≤ Bτ := fun n ↦ by
    have h := Metric.mem_closedBall.mp (hBτ (Set.mem_range_self n))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (skmStep_nonneg b n)
      (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n))] at h
  have hBτ_nn : 0 ≤ Bτ := (mul_nonneg (skmStep_nonneg b 0)
    (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 0)).trans (hBτ_le 0)
  let Sabs : ℝ := ∑' k, |α k - α (k + 1)| * tauClock α k
  have hSabs_nn : 0 ≤ Sabs := tsum_nonneg fun k ↦
    mul_nonneg (abs_nonneg _) (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) k)
  have hC_nn : 0 ≤ ζ * Bτ + ζ * α 1 + ζ * Sabs :=
    add_nonneg (add_nonneg (mul_nonneg hζ hBτ_nn) (mul_nonneg hζ (skmStep_nonneg b 1)))
      (mul_nonneg hζ hSabs_nn)
  have hcongr : ∀ {a j : ℕ}, 1 ≤ a →
      ∑ k ∈ Finset.Icc a j, |α (k - 1) - α k| * ‖ν (x (k - 1) ω) (Y_seq k ω)‖ =
        ∑ k ∈ Finset.Icc a j, |α (k - 1) - α k| * ‖u (k - 1)‖ := fun {a j} ha ↦
    Finset.sum_congr rfl fun k hk ↦ by
      have hk1 : 1 ≤ k := ha.trans (Finset.mem_Icc.mp hk).1
      dsimp only [u]; rw [Nat.sub_add_cancel hk1]
  refine ⟨⟨ζ * Bτ + ζ * α 1 + ζ * Sabs, hC_nn, fun
    | 0 => by rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; exact hC_nn
    | m + 1 => ?_⟩, ?_⟩
  · have h1 := norm_sum_Icc_smul_poissonErr2_le ν x Y_seq ω α le_rfl (Nat.succ_pos m)
    rw [Nat.sub_self, show α 0 = 0 from skmStep_zero b, abs_zero, zero_mul, zero_add,
      abs_of_nonneg (skmStep_nonneg b (m + 1)), hcongr le_rfl] at h1
    have hα_um : α (m + 1) * ‖u (m + 1)‖ ≤ ζ * Bτ :=
      (mul_le_mul_of_nonneg_left (hν_pos (m + 1) (Nat.succ_pos m) _)
        (skmStep_nonneg b (m + 1))).trans <|
        ((mul_le_mul_of_nonneg_left (hBτ_le (m + 1)) hζ).trans_eq' (by ring))
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk1 : |α (1 - 1) - α 1| * ‖u (1 - 1)‖ ≤ ζ * α 1 := by
      rw [Nat.sub_self, show α 0 = 0 from skmStep_zero b, zero_sub, abs_neg,
        abs_of_nonneg (skmStep_nonneg b 1)]
      have h0 := hν_all 0 (Y_seq 1 ω)
      rw [tauClock_zero, add_zero, mul_one] at h0
      exact (mul_le_mul_of_nonneg_left h0 (skmStep_nonneg b 1)).trans_eq (mul_comm _ _)
    have hts1 : ∑' r, |α (r + 1) - α (r + 1 + 1)| * tauClock α (r + 1) ≤ Sabs := by
      have hs0 := hsum_abs.tsum_eq_zero_add
      have h0 : 0 ≤ |α 0 - α (0 + 1)| * tauClock α 0 :=
        mul_nonneg (abs_nonneg _) (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 0)
      dsimp only [Sabs, α] at hs0 ⊢; linarith
    have htail := (sum_Icc_abs_sub_skmStep_mul_norm_le hb0.le hζ (u := u)
      (fun m hm ↦ hν_pos m hm _) hsum_abs (a := 2) (j := m + 1) le_rfl).trans
      (mul_le_mul_of_nonneg_left hts1 hζ)
    have hsum_terms : ∑ k ∈ Finset.Icc 1 (m + 1), |α (k - 1) - α k| * ‖u (k - 1)‖ ≤
        ζ * α 1 + ζ * Sabs := by
      rw [hsplit, Finset.sum_insert (by simp)]
      linarith [hk1, htail]
    exact h1.trans ((add_le_add hα_um hsum_terms).trans_eq (by ring))
  · intro ε hε
    let η : ℝ := ε / (3 * (ζ + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_ατ η hη
    have htail_zero : Tendsto (fun N ↦ ∑' k, |α (k + N) - α (k + N + 1)| * tauClock α (k + N))
        atTop (𝓝 0) := by
      simpa only [add_assoc] using tendsto_sum_nat_add (fun k ↦ |α k - α (k + 1)| * tauClock α k)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail_zero η hη
    refine ⟨max 2 (max (N₁ + 1) (N₂ + 1)), fun n hn j hnj ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hN12 : max (N₁ + 1) (N₂ + 1) ≤ n := (le_max_right _ _).trans hn
    have hnN₁ : N₁ ≤ n - 1 := by have := (le_max_left _ _).trans hN12; omega
    have hjN₁ : N₁ ≤ j := by omega
    have hnN₂ : N₂ ≤ n - 1 := by have := (le_max_right _ _).trans hN12; omega
    have h1 := norm_sum_Icc_smul_poissonErr2_le ν x Y_seq ω α (by omega) hnj
    have hν_n : ν (x (n - 1) ω) (Y_seq n ω) = u (n - 1) := by
      dsimp only [u]; rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [abs_of_nonneg (skmStep_nonneg b (n - 1)), abs_of_nonneg (skmStep_nonneg b j),
      hν_n, hcongr (by omega : 1 ≤ n)] at h1
    have hbd_ατ : ∀ m ≥ 1, N₁ ≤ m → α m * ‖u m‖ < ζ * η + η := fun m hm hmN ↦ by
      have hdist := hN₁ m hmN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (skmStep_nonneg b m)
        (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) m))] at hdist
      have hmul : α m * ‖u m‖ ≤ ζ * η := (mul_le_mul_of_nonneg_left (hν_pos m hm _)
        (skmStep_nonneg b m)).trans ((mul_le_mul_of_nonneg_left hdist.le hζ).trans_eq' (by ring))
      linarith
    have htsum_lt :
        ∑' k, |α (k + (n - 1)) - α (k + (n - 1) + 1)| * tauClock α (k + (n - 1)) < η := by
      have hdist := hN₂ (n - 1) hnN₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _)
        (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) _))] at hdist
    have hsum_tail := (sum_Icc_abs_sub_skmStep_mul_norm_le hb0.le hζ (u := u)
      (fun m hm ↦ hν_pos m hm _) hsum_abs hn2 (j := j)).trans_lt
      ((mul_le_mul_of_nonneg_left htsum_lt.le hζ).trans_lt (lt_add_of_pos_right _ hη))
    have hε_eq : 3 * (ζ * η + η) = ε := by dsimp only [η]; field_simp
    refine h1.trans_lt ((add_lt_add (add_lt_add
      (hbd_ατ (n - 1) (by omega) hnN₁) (hbd_ατ j (by omega) hjN₁)) hsum_tail).trans_eq ?_)
    linarith [hε_eq]

/-- Almost-sure boundedness of `∑_{k=1}^n α_k ε^{(2)}_k` (`lem:ak_e2`). -/
theorem ae_isBounded_sum_skmStep_poissonErr2 {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ ∑ k ∈ Finset.Icc 1 n,
      skmStep b k • poissonErr2 (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq k ω) := by
  filter_upwards [he₁_ae] with ω hω
  obtain ⟨⟨C, _, hC⟩, _⟩ :=
    norm_sum_skmStep_poissonErr2_bdd_of_summable hU hH hb45 hb1 Y_seq e₁ x₀ hω
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  exact ⟨C, by rintro _ ⟨n, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC n⟩

/-- Pointwise sample-path summability of `α_k ‖ε^{(3)}_k‖` (`lem:ak_e3`, `icml2025.tex:1527`). -/
theorem summable_skmStep_mul_norm_poissonErr3_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    Summable (fun k ↦ skmStep b k *
      ‖poissonErr3 (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq k ω‖) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨ζ, hζ, hbd⟩ := norm_poissonErr3_le_of_summable hU hH hb0 Y_seq e₁ x₀ hsum
  refine (((summable_skmStep_sq_mul_tauClock hb45 hb1).add hsum).mul_left ζ).of_nonneg_of_le
    (fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)) fun
    | 0 => by
      have := tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 0
      simp only [skmStep_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    | m + 1 => by
      have h1 := mul_le_mul_of_nonneg_left (hbd (m + 1) (Nat.succ_pos m)) (skmStep_nonneg b (m + 1))
      have h2 : skmStep b (m + 1) ^ 2 * ‖e₁ (m + 1) ω‖ ≤ skmStep b (m + 1) * ‖e₁ (m + 1) ω‖ := by
        rw [sq, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (skmStep_nonneg b (m + 1)) (norm_nonneg _))
          (skmStep_le_one hb0.le (m + 1))
      calc skmStep b (m + 1) * ‖poissonErr3 _ _ Y_seq (m + 1) ω‖
          ≤ ζ * (skmStep b (m + 1) ^ 2 * tauClock (skmStep b) (m + 1) +
              skmStep b (m + 1) ^ 2 * ‖e₁ (m + 1) ω‖) := h1.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hζ

/-- Almost-sure summability and boundedness of `∑_{k=1}^n α_k ε^{(3)}_k` (`lem:ak_e3`). -/
theorem ae_isBounded_sum_skmStep_poissonErr3 {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    let e₃ := poissonErr3 (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq
    (∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₃ k ω‖)) ∧
      ∀ᵐ ω ∂μ, Bornology.IsBounded
        (Set.range fun n ↦ ∑ k ∈ Finset.Icc 1 n, skmStep b k • e₃ k ω) := by
  intro e₃
  have hsum_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₃ k ω‖) :=
    he₁_ae.mono fun ω hω ↦
      summable_skmStep_mul_norm_poissonErr3_of_summable hU hH hb45 hb1 Y_seq e₁ x₀ hω
  refine ⟨hsum_ae, ?_⟩
  filter_upwards [hsum_ae] with ω hω
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  exact ⟨∑' k, skmStep b k * ‖e₃ k ω‖, by
    rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_sum_Icc_smul_le_tsum (skmStep_nonneg b) hω n⟩

end WeightedNoiseBounds

/-! ### Noise Tracker Convergence (`eq:sum_Uk_converges`, `lem:xi_noise_convergence`) -/

section NoiseTrackerConvergence

/-- Almost-sure summability of `∑_{k=1}^∞ α_k ‖U_{k-1}‖` (`eq:sum_Uk_converges`,
`icml2025.tex:445`). -/
theorem summable_skmStep_mul_norm_noiseTracker_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    let ν := poissonLift H hU.deviationMatrix
    let x := skmIterate H (skmStep b) Y_seq e₁ x₀
    let M := poissonMartingale P ν x Y_seq
    let ξ := totalNonMartingale e₁ (poissonErr2 ν x Y_seq) (poissonErr3 ν x Y_seq)
    let U := noiseTracker (skmStep b) M ξ
    (∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖U (k - 1) ω‖)) ∧
      ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b (k + 1) * ‖U k ω‖) := by
  intro ν x M ξ U
  let e₂ := poissonErr2 ν x Y_seq; let e₃ := poissonErr3 ν x Y_seq
  have hM := (tendsto_doubleBarSum_poissonMartingale_ae
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC).1
  have he1 := (tendsto_doubleBarSum_e1_ae hb45 hb1 he₁_L2 he₁_sq).1
  have he2 := (tendsto_doubleBarSum_poissonErr2_ae hU hH hb45 hb1 Y_seq e₁ x₀ he₁_ae).1
  have he3 := (tendsto_doubleBarSum_poissonErr3_ae hU hH hb45 hb1 Y_seq e₁ x₀ he₁_ae).1
  have hpred : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖U (k - 1) ω‖) := by
    filter_upwards [hM, he1, he2, he3] with ω hMω he1ω he2ω he3ω
    refine (((hMω.add he1ω).add he2ω).add he3ω).of_nonneg_of_le
      (fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)) fun k ↦ ?_
    have htri : ‖U (k - 1) ω‖ ≤ ‖barSum (skmStep b) M (k - 1) ω‖ +
        ‖barSum (skmStep b) e₁ (k - 1) ω‖ + ‖barSum (skmStep b) e₂ (k - 1) ω‖ +
        ‖barSum (skmStep b) e₃ (k - 1) ω‖ := by
      dsimp only [U, ξ]; rw [noiseTracker_eq_barSum (skmStep b) M e₁ e₂ e₃ (k - 1) ω]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    exact (mul_le_mul_of_nonneg_left htri (skmStep_nonneg b k)).trans_eq (by ring)
  exact ⟨hpred, hpred.mono fun ω hω ↦
    ((summable_nat_add_iff 1).mpr hω).congr fun k ↦ by simp only [Nat.add_sub_cancel]⟩

private lemma exists_forall_sum_Icc_smul_tail_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {u : ℕ → E}
    (hu : Summable (fun k ↦ α k * ‖u k‖)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ n, ‖∑ k ∈ Finset.Icc n j, α k • u k‖ < δ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add fun k ↦ α k * ‖u k‖) δ hδ
  refine ⟨N, fun n hn j hnj ↦ (norm_sum_le _ _).trans_lt ?_⟩
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hα k)]]
  have hrew : ∑ k ∈ Finset.Icc n j, α k * ‖u k‖ =
      ∑ r ∈ Finset.range (j + 1 - n), α (r + n) * ‖u (r + n)‖ :=
    Finset.sum_bij (fun k _ ↦ k - n)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
      (fun r hr ↦ ⟨r + n, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega), by omega⟩)
      (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; rw [Nat.sub_add_cancel (by omega)])
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (tsum_nonneg fun k ↦ mul_nonneg (hα _) (norm_nonneg _))] at hdist
  rw [hrew]
  exact (((summable_nat_add_iff n).mpr hu).sum_le_tsum (Finset.range (j + 1 - n))
    fun r _ ↦ mul_nonneg (hα _) (norm_nonneg _)).trans_lt hdist

/-- Almost-sure boundedness and asymptotic rate-of-change for `U_n` and `ξ_{n+1}`
(`icml2025.tex:499-504`, `1568-1625`). -/
theorem ae_isBounded_noiseTracker_and_kushnerClark_totalNonMartingale
    {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    let ν := poissonLift H hU.deviationMatrix
    let x := skmIterate H (skmStep b) Y_seq e₁ x₀
    let M := poissonMartingale P ν x Y_seq
    let ξ := totalNonMartingale e₁ (poissonErr2 ν x Y_seq) (poissonErr3 ν x Y_seq)
    let U := noiseTracker (skmStep b) M ξ
    (∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ U n ω)) ∧
      (∀ᵐ ω ∂μ, HasAsymptoticRateOfChange (fun k ↦ skmStep b (k + 1)) (fun k ↦ ξ (k + 1) ω)) ∧
      ∀ᵐ ω ∂μ, ProbabilityTheory.IsKushnerClarkNoise
        (fun k ↦ skmStep b (k + 1)) (fun k ↦ ξ (k + 1) ω) := by
  intro ν x M ξ U
  have hb0 : 0 < b := by linarith
  let e₂ := poissonErr2 ν x Y_seq; let e₃ := poissonErr3 ν x Y_seq
  have hU_sum := (summable_skmStep_mul_norm_noiseTracker_ae
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_ae he₁_L2 he₁_sq hMC).1
  have hM_bdd := ae_isBounded_sum_skmStep_poissonMartingale
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  have he2_bdd := ae_isBounded_sum_skmStep_poissonErr2 hU hH hb45 hb1 Y_seq e₁ x₀ he₁_ae
  have he3 := ae_isBounded_sum_skmStep_poissonErr3 hU hH hb45 hb1 Y_seq e₁ x₀ he₁_ae
  have hbdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ U n ω) := by
    filter_upwards [hU_sum, hM_bdd, he₁_ae, he2_bdd, he3.2] with ω hUω hMω he1ω he2ω he3ω
    obtain ⟨RM, hRM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hMω
    obtain ⟨R2, hR2⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp he2ω
    obtain ⟨R3, hR3⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp he3ω
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨(∑' k, skmStep b k * ‖U (k - 1) ω‖) + RM +
      (∑' k, skmStep b k * ‖e₁ k ω‖) + R2 + R3, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let SU := ∑ k ∈ Finset.Icc 1 n, skmStep b k • U (k - 1) ω
    let SM := ∑ k ∈ Finset.Icc 1 n, skmStep b k • M k ω
    let S1 := ∑ k ∈ Finset.Icc 1 n, skmStep b k • e₁ k ω
    let S2 := ∑ k ∈ Finset.Icc 1 n, skmStep b k • e₂ k ω
    let S3 := ∑ k ∈ Finset.Icc 1 n, skmStep b k • e₃ k ω
    have hU_eq : U n ω = -SU + SM + S1 + S2 + S3 := by
      have hid := noiseTracker_eq_sum_sub (skmStep b) M ξ n ω
      have hξ_eq : ∑ k ∈ Finset.Icc 1 n, skmStep b k • (M k ω + ξ k ω) = SM + S1 + S2 + S3 := by
        dsimp only [SM, S1, S2, S3]; simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
        simp only [ξ, totalNonMartingale_succ, e₂, e₃, smul_add]; abel
      dsimp only [U, SU] at *; rw [hid, hξ_eq]; abel
    have htri : ‖U n ω‖ ≤ ‖SU‖ + ‖SM‖ + ‖S1‖ + ‖S2‖ + ‖S3‖ := by
      rw [hU_eq]
      have h1 := norm_add_le (-SU + SM + S1 + S2) S3
      have h2 := norm_add_le (-SU + SM + S1) S2
      have h3 := norm_add_le (-SU + SM) S1
      have h4 := norm_add_le (-SU) SM; rw [norm_neg] at h4; linarith
    have hRM_le : ‖SM‖ ≤ RM := by
      simpa [SM, Metric.mem_closedBall, dist_zero_right] using hRM (Set.mem_range_self n)
    have hR2_le : ‖S2‖ ≤ R2 := by
      simpa [S2, Metric.mem_closedBall, dist_zero_right] using hR2 (Set.mem_range_self n)
    have hR3_le : ‖S3‖ ≤ R3 := by
      simpa [S3, Metric.mem_closedBall, dist_zero_right] using hR3 (Set.mem_range_self n)
    linarith [norm_sum_Icc_smul_le_tsum (skmStep_nonneg b) hUω n,
      norm_sum_Icc_smul_le_tsum (skmStep_nonneg b) he1ω n]
  have harc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange (fun k ↦ skmStep b (k + 1))
      (fun k ↦ ξ (k + 1) ω) := by
    filter_upwards [he₁_ae, he3.1] with ω he1ω he3ω
    obtain ⟨_, he2_tail⟩ :=
      norm_sum_skmStep_poissonErr2_bdd_of_summable hU hH hb45 hb1 Y_seq e₁ x₀ he1ω
    refine hasAsymptoticRateOfChange_of_forall_tail_norm_sum_Icc_lt fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ :=
      exists_forall_sum_Icc_smul_tail_lt (skmStep_nonneg b) he1ω (by positivity : 0 < ε / 3)
    obtain ⟨N₂, hN₂⟩ := he2_tail (ε / 3) (by positivity)
    obtain ⟨N₃, hN₃⟩ :=
      exists_forall_sum_Icc_smul_tail_lt (skmStep_nonneg b) he3ω (by positivity : 0 < ε / 3)
    refine ⟨max N₁ (max N₂ N₃), fun n hn j hnj ↦ ?_⟩
    have hn1 : N₁ ≤ n + 1 := (le_max_left _ _).trans (hn.trans (Nat.le_succ n))
    have hn2 : N₂ ≤ n + 1 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans (Nat.le_succ n))
    have hn3 : N₃ ≤ n + 1 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hn.trans (Nat.le_succ n))
    have hshift : ∀ u : ℕ → E,
        ∑ i ∈ Finset.Icc n j, skmStep b (i + 1) • u (i + 1) =
          ∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • u k := fun u ↦
      Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
          Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hk).1; omega)⟩) (fun _ _ ↦ rfl)
    have hsum_split : ∑ i ∈ Finset.Icc n j, skmStep b (i + 1) • ξ (i + 1) ω =
        ∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₁ k ω +
        ∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₂ k ω +
        ∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₃ k ω := by
      rw [← hshift (fun k ↦ e₁ k ω), ← hshift (fun k ↦ e₂ k ω), ← hshift (fun k ↦ e₃ k ω),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [ξ, totalNonMartingale_succ, e₂, e₃, smul_add]
    calc ‖∑ i ∈ Finset.Icc n j, skmStep b (i + 1) • ξ (i + 1) ω‖
        = ‖∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₁ k ω +
            ∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₂ k ω +
            ∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₃ k ω‖ := by rw [hsum_split]
      _ ≤ ‖∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₁ k ω‖ +
            ‖∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₂ k ω‖ +
            ‖∑ k ∈ Finset.Icc (n + 1) (j + 1), skmStep b k • e₃ k ω‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by
          linarith [hN₁ (n + 1) hn1 (j + 1) (Nat.succ_le_succ hnj),
            hN₂ (n + 1) hn2 (j + 1) (Nat.succ_le_succ hnj),
            hN₃ (n + 1) hn3 (j + 1) (Nat.succ_le_succ hnj)]
      _ = ε := by ring
  exact ⟨hbdd, harc, harc.mono fun ω hω ↦ hω.isKushnerClarkNoise
    (fun k ↦ skmStep_pos b (Nat.succ_ne_zero k)) (not_summable_skmStep_succ hb0 hb1)⟩

/-- `lem:xi_noise_convergence` (`icml2025.tex:1555`): if `sup_n ‖U_n‖ < ∞` a.s., then `U_n → 0`
almost surely. -/
theorem tendsto_noiseTracker_zero_of_isBounded_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ)
    (hU_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦
      noiseTracker (skmStep b)
        (poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
        (totalNonMartingale e₁
          (poissonErr2 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
          (poissonErr3 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      noiseTracker (skmStep b)
        (poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
        (totalNonMartingale e₁
          (poissonErr2 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
          (poissonErr3 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) n ω) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  let ν := poissonLift H hU.deviationMatrix
  let x := skmIterate H (skmStep b) Y_seq e₁ x₀
  let M := poissonMartingale P ν x Y_seq
  let ξ := totalNonMartingale e₁ (poissonErr2 ν x Y_seq) (poissonErr3 ν x Y_seq)
  let U := noiseTracker (skmStep b) M ξ
  let a : ℕ → ℝ := fun k ↦ skmStep b (k + 1)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ skmStep_pos b (Nat.succ_ne_zero k)
  have ha_div : ¬ Summable a := not_summable_skmStep_succ hb0 hb1
  have ha_rm := ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr
    ⟨fun k ↦ (ha_pos k).le, ha_div, (summable_nat_add_iff 1).mpr (summable_skmStep_sq hb45 hb1)⟩
  have hM_kc := (ae_tendsto_sum_skmStep_poissonMartingale
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC).2.2
  have hξ_kc := (ae_isBounded_noiseTracker_and_kushnerClark_totalNonMartingale
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_ae he₁_L2 he₁_sq hMC).2.2
  have hv : LipschitzWith 1 (fun u : E ↦ -u) := LipschitzWith.id.neg
  have hflow_eq : borkarFlow (fun u : E ↦ -u) hv =
      Dynamics.Semigroup.expContractionFlow (E := E) 1 := funext fun t ↦ funext fun u ↦ by
    rw [borkarFlow_neg_id hv t u, Dynamics.Semigroup.expContractionFlow_apply, neg_one_mul]
  have hclk := (ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable
    fun k ↦ (ha_pos k).le).mpr ha_div
  filter_upwards [hU_bdd, hM_kc, hξ_kc] with ω hbdd hMω hξω
  have hstep_U : ∀ n, U (n + 1) ω = U n ω + a n • (-U n ω + (M (n + 1) ω + ξ (n + 1) ω) + 0) :=
    fun n ↦ by
      dsimp only [U, a]
      simp only [noiseTracker_succ, sub_smul, one_smul, smul_add, smul_neg, add_zero]; abel
  have hAPT := ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt
    (L := 1) zero_le_one (fun u v ↦ by simpa [dist_eq_norm] using hv.dist_le_mul u v)
    (borkarFlow_zero _ hv) (fun y r _ s _ ↦ borkarFlow_add _ hv r s y)
    (borkarFlow_hasDerivAt _ hv) ha_pos ha_div ha_rm.tendsto_zero hstep_U hbdd
    (isKushnerClarkNoise_add hMω hξω) tendsto_const_nhds
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hxK : ∀ n, U n ω ∈ Metric.closedBall (0 : E) R := fun n ↦ hR (Set.mem_range_self n)
  have hXK : ∀ t ≥ 0, ProbabilityTheory.interpolatedPath a (fun n ↦ U n ω) t ∈
      Metric.closedBall (0 : E) R := fun t _ ↦
    ProbabilityTheory.interpolatedPath_mem_of_convex
      ha_pos ha_div (convex_closedBall (0 : E) R) hxK t
  have hict := hAPT.isInternallyChainTransitive_aptOmegaLimit
    (borkarFlow_isContinuousSemigroup _ hv) (borkarFlow_continuous _ hv).continuousOn
    (isCompact_closedBall (0 : E) R) hXK
  rw [hflow_eq] at hict
  obtain ⟨_, _, hdist⟩ := ProbabilityTheory.tendsto_infDist_of_aptOmegaLimit_subset
    (isCompact_closedBall (0 : E) R) hXK Subset.rfl
  rw [isInternallyChainTransitive_expContractionFlow_eq_singleton_zero hict] at hdist
  exact tendsto_zero_iff_norm_tendsto_zero.mpr ((hdist.comp hclk).congr fun n ↦ by
    simp only [U, M, ξ, ν, x, Function.comp_apply,
      ProbabilityTheory.interpolatedPath_stepClock ha_pos,
      Metric.infDist_singleton, dist_zero_right])

/-- Unconditional almost-sure convergence `U_n → 0` (`eq:limit_to_0`, `icml2025.tex:446`). -/
theorem tendsto_noiseTracker_zero_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      noiseTracker (skmStep b)
        (poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
        (totalNonMartingale e₁
          (poissonErr2 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
          (poissonErr3 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) n ω) atTop (𝓝 0) :=
  tendsto_noiseTracker_zero_of_isBounded_ae hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2
    he₁_meas he₁_ae he₁_L2 he₁_sq hMC
    (ae_isBounded_noiseTracker_and_kushnerClark_totalNonMartingale
      hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_ae he₁_L2 he₁_sq hMC).1

end NoiseTrackerConvergence

/-! ### Main Convergence Result (`lem: applying bravo 2.1`, `thm:main_conv_result`) -/

section MainConvergenceTheorem

/-- Sample-path fixed-point convergence from noise-tracker summability and decay
(`lem: applying bravo 2.1`, `icml2025.tex:1638`). -/
theorem tendsto_skmIterate_fixedPoint_of_noiseTracker {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H hU.stationary)).Nonempty)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b (k + 1) * ‖noiseTracker (skmStep b)
      (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
      (totalNonMartingale e₁
        (poissonErr2 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
        (poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) k ω‖))
    (hlim : Tendsto (fun n ↦ noiseTracker (skmStep b)
      (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
      (totalNonMartingale e₁
        (poissonErr2 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
        (poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) n ω) atTop (𝓝 0)) :
    ∃ xStar ∈ Function.fixedPoints (stationaryOp H hU.stationary),
      Tendsto (fun n ↦ skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) atTop (𝓝 xStar) := by
  let α := skmStep b; let ν := poissonLift H hU.deviationMatrix
  let x := skmIterate H α Y_seq e₁ x₀; let M := poissonMartingale P ν x Y_seq
  let ξ := totalNonMartingale e₁ (poissonErr2 ν x Y_seq) (poissonErr3 ν x Y_seq)
  let U := noiseTracker α M ξ; let h := stationaryOp H hU.stationary
  let z : ℕ → E := fun n ↦ x n ω - U n ω
  let e : ℕ → E := fun n ↦ if n = 0 then 0 else h (x (n - 1) ω) - h (z (n - 1))
  have hz_ikm := skmIterate_sub_noiseTracker_eq_inexactKM (P := P) (d := hU.stationary)
    (H := H) (α := α) (Y_seq := Y_seq) (e₁ := e₁) (x₀ := x₀)
    (poissonLift_sub_markovLift hU H) ω
  have hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (h (z k) - z k + e (k + 1)) := fun k ↦ by
    have hz1 : z (k + 1) = _ := hz_ikm (k + 1)
    have hz0 : z k = _ := hz_ikm k
    rw [hz1, Optimization.inexactKM_succ, ← hz0]
    simp only [e, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, sub_smul, one_smul, smul_add,
      smul_sub]
    abel
  have hh_nonexp := stationaryOp_nonexpansive hH hU.isProbDist_stationary
  have he_bd : ∀ k, ‖e (k + 1)‖ ≤ ‖U k ω‖ := fun k ↦ by
    dsimp only [e]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)), Nat.succ_sub_one]
    exact (hh_nonexp (x k ω) (z k)).trans_eq (by dsimp only [z]; simp)
  have he_lim : Tendsto (fun n ↦ ‖e n‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp <|
      squeeze_zero (fun _ ↦ norm_nonneg _) he_bd (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
  have he_sum : Summable (fun k ↦ α (k + 1) * ‖e (k + 1)‖) :=
    hsum.of_nonneg_of_le (fun k ↦ mul_nonneg (skmStep_nonneg b (k + 1)) (norm_nonneg _))
      fun k ↦ mul_le_mul_of_nonneg_left (he_bd k) (skmStep_nonneg b (k + 1))
  obtain ⟨_, _, xStar, hxStar_mem, hxStar_lim⟩ :=
    inexactKM_sigmaBound_and_tendsto_fixedPoint hh_nonexp hfix
      (fun k _ ↦ skmStep_nonneg b k) (fun k _ ↦ skmStep_le_one hb0.le k)
      (tendsto_tauClock_skmStep_atTop hb0 hb1) he_lim he_sum hstep
  refine ⟨xStar, hxStar_mem, ?_⟩
  rw [show (fun n ↦ x n ω) = fun n ↦ z n + U n ω from funext fun n ↦ by dsimp only [z]; abel]
  simpa only [add_zero] using hxStar_lim.add hlim

/-- Unichain form of `thm:main_conv_result` (`icml2025.tex:390`). -/
theorem main_convergence_result_of_unichain {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H hU.stationary)).Nonempty)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ Function.fixedPoints (stationaryOp H hU.stationary),
      Tendsto (fun n ↦ skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) atTop (𝓝 xStar) := by
  have hb0 : 0 < b := by linarith
  have hsum := (summable_skmStep_mul_norm_noiseTracker_ae
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_ae he₁_L2 he₁_sq hMC).2
  have hlim := tendsto_noiseTracker_zero_ae
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_ae he₁_L2 he₁_sq hMC
  filter_upwards [hsum, hlim] with ω hω_sum hω_lim
  exact tendsto_skmIterate_fixedPoint_of_noiseTracker hU hH hfix hb0 hb1 Y_seq e₁ x₀
    hω_sum hω_lim

/-- **Main convergence theorem (`thm:main_conv_result`, `icml2025.tex:390-514`)**: under
ergodicity of the finite-state Markov chain `P`, 1-Lipschitz continuity of `H`, nonemptiness of the
stationary fixed-point set, step size `α_n = (n + 1)^{-b}` with `4 / 5 < b ≤ 1`, and `L^2`
decay / a.s. summability of the additive noise `ε^{(1)}`, the Markovian SKM iterates converge
almost surely to a sample-path-dependent fixed point of `h`. -/
theorem main_convergence_result {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H (hIrr.isUnichain hStoch).stationary)).Nonempty)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hStoch.toRowStochastic) μ) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ Function.fixedPoints (stationaryOp H (hIrr.isUnichain hStoch).stationary),
      Tendsto (fun n ↦ skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) atTop (𝓝 xStar) :=
  main_convergence_result_of_unichain (hIrr.isUnichain hStoch) hH hfix hb45 hb1
    Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_ae he₁_L2 he₁_sq hMC

end MainConvergenceTheorem

end Papers.arxiv_2409_19546
