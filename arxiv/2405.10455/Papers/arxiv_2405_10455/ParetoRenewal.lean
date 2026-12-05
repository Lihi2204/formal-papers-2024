module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.OneChoice

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Square-summability of renewal probabilities for heavy Pareto tails

Analytic proof that when a delay distribution on `ℕ` has a lower Pareto tail
`q_n ≥ c₁ n^{-(1 + α)}` for all `n ≥ N` with `0 < α < 1 / 2`, the one-choice renewal
probabilities satisfy `∑_{n ≥ 0} r_n^2 < ∞` (`Surf2arXiv.tex:444-445`, Remark `pareto`).

## Main declarations

* `rProb_map_max_one`: invariance of `rProb` under clamping `0 ↦ 1` via `max 1`.
* `summable_rProb_sq_of_pareto_lower`: `∑_{n ≥ 0} r_n^2 < ∞` for `0 < α < 1 / 2` under `μ {0} = 0`.
* `summable_rProb_sq_of_pareto_lower'`: version without `μ {0} = 0` via `rProb_map_max_one`.

## Source correspondence

* Section 1.3 (`Surf2arXiv.tex:442-446`): Remark `pareto` (`∑_n r_n^2 < ∞` for `α ∈ (0, 1/2)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Real

namespace Papers.arxiv_2405_10455

/-! ### Invariance of `rProb` under clamping `0 ↦ 1` -/

private lemma zChain_max_one_eq_pr (s : ℕ → ℕ) (n : ℤ) :
    zChain (fun k => max 1 (s k)) n = zChain s n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases h0 : n ≤ 0
    · rw [zChain_le_zero _ h0, zChain_le_zero _ h0]
    · have hpos : 1 ≤ n := by omega
      rw [zChain_pos _ hpos, zChain_pos _ hpos]
      have h1 := stepPos_pos s n
      have hlt : (n - (stepPos s n : ℤ)).toNat < d := by omega
      have hsp1 : max (1 : ℤ) ((max 1 (s n.toNat) : ℕ) : ℤ) = (stepPos s n : ℤ) := by
        simp [stepPos_def]
      have hsp2 : max (1 : ℤ) ((s n.toNat : ℕ) : ℤ) = (stepPos s n : ℤ) := by
        simp [stepPos_def]
      rw [hsp1, hsp2, ih _ hlt _ rfl]

/-- Clamping delays via `max 1` preserves `rProb`. -/
lemma rProb_map_max_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    rProb (μ.map (max 1)) n = rProb μ n := by
  rw [rProb_def, rProb_def]
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hm_max : Measurable (max 1 : ℕ → ℕ) := measurable_from_top
  have hind : iIndepFun (fun k (x : ℕ → ℕ) => max 1 (x k)) P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ (n : ℕ) => max 1 n)
      (fun _ => hm_max)
  have hmap_k : ∀ k : ℕ, P₀.map (fun x : ℕ → ℕ => max 1 (x k)) = μ.map (max 1) := fun k => by
    have hcomp : (fun x : ℕ → ℕ => max 1 (x k)) = (max 1) ∘ (fun x : ℕ → ℕ => x k) := rfl
    rw [hcomp, ← Measure.map_map hm_max (measurable_pi_apply k),
      Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) k]
  have hpi : P₀.map (fun x k => max 1 (x k)) = Measure.infinitePi fun _ : ℕ => μ.map (max 1) := by
    have heq := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun k (x : ℕ → ℕ) => max 1 (x k)) (P := P₀)
      (fun k => hm_max.comp (measurable_pi_apply k))).1 hind
    rw [heq]
    congr 1; funext k; exact hmap_k k
  have hm_fun : Measurable (fun (x : ℕ → ℕ) (k : ℕ) => max 1 (x k)) :=
    measurable_pi_iff.2 fun k => hm_max.comp (measurable_pi_apply k)
  rw [← hpi, measureReal_def, measureReal_def,
    Measure.map_apply hm_fun (measurableSet_zChain_mem 0 n)]
  congr 2
  ext x
  simp [zChain_max_one_eq_pr]

private lemma qProb_map_max_one_eq (μ : Measure ℕ) {n : ℕ} (hn : 2 ≤ n) :
    qProb (μ.map (max 1)) n = qProb μ n := by
  rw [qProb_def, qProb_def, measureReal_def, measureReal_def,
    Measure.map_apply measurable_from_top (measurableSet_singleton n)]
  congr 2
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  omega

/-! ### Power series generating functions for `q_k` and `r_n` -/

private lemma summable_qProb_pr (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun k : ℕ => qProb μ k) := by
  have huniv : (Set.univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) := by ext; simp
  have hdisj : Pairwise fun k₁ k₂ : ℕ => Disjoint ({k₁} : Set ℕ) {k₂} := fun _ _ h => by
    simpa [Set.disjoint_singleton] using h
  have hne : (∑' k : ℕ, μ {k}) ≠ ⊤ := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _), ← huniv]
    exact measure_ne_top _ _
  simpa only [qProb_def, measureReal_def] using ENNReal.summable_toReal hne

private lemma tsum_qProb_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' k : ℕ, qProb μ k = 1 := by
  have huniv : (Set.univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) := by ext; simp
  have hdisj : Pairwise fun k₁ k₂ : ℕ => Disjoint ({k₁} : Set ℕ) {k₂} := fun _ _ h => by
    simpa [Set.disjoint_singleton] using h
  have hsum : (∑' k : ℕ, μ {k}) = 1 := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _), ← huniv, measure_univ]
  have hne : (∑' k : ℕ, μ {k}) ≠ ⊤ := by rw [hsum]; exact ENNReal.one_ne_top
  simp_rw [qProb_def, measureReal_def, ← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),
    hsum, ENNReal.toReal_one]

private def qGen (μ : Measure ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (qProb μ k : ℂ) * z ^ k

private def rGen (μ : Measure ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (rProb μ n : ℂ) * z ^ n

private lemma summable_norm_qGen (μ : Measure ℕ) [IsProbabilityMeasure μ] {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun k : ℕ => ‖(qProb μ k : ℂ) * z ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qProb_nonneg μ k), norm_pow]
  have hq1 : qProb μ k ≤ 1 := by rw [qProb_def]; exact measureReal_le_one
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k) hq1

private lemma summable_norm_rGen (μ : Measure ℕ) [IsProbabilityMeasure μ] {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(rProb μ n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rProb_nonneg μ n), norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (rProb_le_one μ n)

private lemma norm_qGen_le (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖qGen μ z‖ ≤ ‖z‖ := by
  have hq0 : qProb μ 0 = 0 := by rw [qProb_def, measureReal_def, h0, ENNReal.toReal_zero]
  have hle : ‖qGen μ z‖ ≤ ∑' k : ℕ, ‖(qProb μ k : ℂ) * z ^ k‖ :=
    norm_tsum_le_tsum_norm (summable_norm_qGen μ hz)
  have hterm : ∀ k : ℕ, ‖(qProb μ k : ℂ) * z ^ k‖ ≤ qProb μ k * ‖z‖ := fun k => by
    rcases k with _ | k
    · simp [hq0]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qProb_nonneg μ _), norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg z) hz.le (by omega))
        (qProb_nonneg μ _)
  have hsum_q : Summable (fun k : ℕ => qProb μ k * ‖z‖) :=
    (summable_qProb_pr μ).mul_right ‖z‖
  calc ‖qGen μ z‖ ≤ ∑' k : ℕ, ‖(qProb μ k : ℂ) * z ^ k‖ := hle
    _ ≤ ∑' k : ℕ, qProb μ k * ‖z‖ :=
        (summable_norm_qGen μ hz).tsum_le_tsum hterm hsum_q
    _ = (∑' k : ℕ, qProb μ k) * ‖z‖ := tsum_mul_right
    _ = ‖z‖ := by rw [tsum_qProb_eq_one, one_mul]

private lemma rGen_eq_inv (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    rGen μ z = (1 - qGen μ z)⁻¹ := by
  have hq0 : qProb μ 0 = 0 := by rw [qProb_def, measureReal_def, h0, ENNReal.toReal_zero]
  have hmul : qGen μ z * rGen μ z =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
        ((qProb μ kl.1 : ℂ) * z ^ kl.1) * ((rProb μ kl.2 : ℂ) * z ^ kl.2) :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_qGen μ hz) (summable_norm_rGen μ hz)
  have hterm : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        ((qProb μ kl.1 : ℂ) * z ^ kl.1) * ((rProb μ kl.2 : ℂ) * z ^ kl.2)) =
      if n = 0 then 0 else (rProb μ n : ℂ) * z ^ n := fun n => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((qProb μ i : ℂ) * z ^ i) * ((rProb μ j : ℂ) * z ^ j))]
    rcases n with _ | m
    · simp [hq0]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsum_eq :
          (∑ k ∈ Finset.range (m + 2),
            ((qProb μ k : ℂ) * z ^ k) * ((rProb μ (m + 1 - k) : ℂ) * z ^ (m + 1 - k))) =
          ((∑ k ∈ Finset.Icc 1 (m + 1), qProb μ k * rProb μ (m + 1 - k) : ℝ) : ℂ) *
            z ^ (m + 1) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 2),
          hq0, Complex.ofReal_zero, zero_mul, zero_mul, zero_add]
        have hIcc : Finset.Ico 1 (m + 2) = Finset.Icc 1 (m + 1) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIcc, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : k ≤ m + 1 := (Finset.mem_Icc.1 hk).2
        rw [Complex.ofReal_mul]
        calc ((qProb μ k : ℂ) * z ^ k) * ((rProb μ (m + 1 - k) : ℂ) * z ^ (m + 1 - k))
            = (qProb μ k : ℂ) * (rProb μ (m + 1 - k) : ℂ) * (z ^ k * z ^ (m + 1 - k)) := by ring
          _ = (qProb μ k : ℂ) * (rProb μ (m + 1 - k) : ℂ) * z ^ (m + 1) := by
              rw [← pow_add, Nat.add_sub_of_le hk1]
      rw [hsum_eq, ← rProb_rec μ h0 (by omega : 1 ≤ m + 1)]
  simp_rw [hterm] at hmul
  have hr_sum : Summable fun n : ℕ => (rProb μ n : ℂ) * z ^ n :=
    (summable_norm_rGen μ hz).of_norm
  have hr_split : rGen μ z = 1 + ∑' n : ℕ, if n = 0 then 0 else (rProb μ n : ℂ) * z ^ n := by
    rw [rGen, hr_sum.tsum_eq_zero_add, rProb_zero]
    simp only [Complex.ofReal_one, pow_zero, mul_one]
    have hshift :
        (∑' n : ℕ, if n + 1 = 0 then (0 : ℂ) else (rProb μ (n + 1) : ℂ) * z ^ (n + 1)) =
        ∑' n : ℕ, (rProb μ (n + 1) : ℂ) * z ^ (n + 1) :=
      tsum_congr fun n => by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsum_ite : Summable fun n : ℕ =>
        if n = 0 then (0 : ℂ) else (rProb μ n : ℂ) * z ^ n :=
      Summable.of_norm (by
        refine (summable_norm_rGen μ hz).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        split_ifs
        · simp only [norm_zero, norm_mul, Complex.norm_real, norm_pow]; positivity
        · exact le_rfl)
    have h0_ite : (if (0 : ℕ) = 0 then (0 : ℂ) else (rProb μ 0 : ℂ) * z ^ 0) = 0 := by simp
    rw [hsum_ite.tsum_eq_zero_add, h0_ite, zero_add, hshift]
  have hprod : (1 - qGen μ z) * rGen μ z = 1 := by
    rw [sub_mul, one_mul, hmul]
    linear_combination hr_split
  have hne : 1 - qGen μ z ≠ 0 := by
    intro heq
    have hq1 : qGen μ z = 1 := (sub_eq_zero.1 heq).symm
    have := norm_qGen_le μ h0 hz
    rw [hq1, norm_one] at this
    linarith
  exact eq_inv_of_mul_eq_one_right hprod

/-! ### Parseval identity on `AddCircle (2 * π)` -/

private lemma fourier_two_pi_eq_exp_pow (n : ℕ) (θ : ℝ) :
    @fourier (2 * Real.pi) (n : ℤ) (θ : AddCircle (2 * Real.pi)) =
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ n := by
  rw [fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi
  calc 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
      = (n : ℂ) * ((θ : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) / (2 * (Real.pi : ℂ))) := by
        push_cast; ring
    _ = (n : ℂ) * ((θ : ℂ) * Complex.I) := by rw [div_self hpiC, mul_one]

private lemma tsum_rProb_mul_pow_sq_eq_integral (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    ∑' n : ℕ, (rProb μ n * ρ ^ n) ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖rGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  let T : ℝ := 2 * Real.pi
  have hT : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  let c : ℤ → ℂ := fun i =>
    if 0 ≤ i then ((rProb μ i.toNat * ρ ^ i.toNat : ℝ) : ℂ) else 0
  have hc_norm : Summable fun i : ℤ => ‖c i‖ := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one hρ_pos.le hρ_lt)
      simp only [c, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (rProb_nonneg μ n) (pow_nonneg hρ_pos.le n))]
      exact mul_le_of_le_one_left (pow_nonneg hρ_pos.le n) (rProb_le_one μ n)
    · have hzero : (fun n : ℕ => ‖c (-(n : ℤ))‖) = fun n => if n = 0 then rProb μ 0 else 0 := by
        ext n
        rcases n with _ | m
        · simp [c]
        · have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
          simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [ite_eq_right_iff.2 fun h => (hneg h).elim, norm_zero]
      rw [hzero]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
  let F : AddCircle T → ℂ := fun x => ∑' i : ℤ, fourier i x • c i
  have hF_cont : Continuous F := by
    refine continuous_tsum (fun i => (map_continuous (fourier i)).smul continuous_const)
      hc_norm fun i x => ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have hF_L2 : MemLp F 2 AddCircle.haarAddCircle := by
    refine MemLp.of_bound hF_cont.aestronglyMeasurable (∑' i : ℤ, ‖c i‖) (ae_of_all _ fun x => ?_)
    refine (norm_tsum_le_tsum_norm (by simpa [Circle.norm_coe] using hc_norm)).trans ?_
    simp [Circle.norm_coe]
  have hparseval := hasSum_sq_fourierCoeff (hF_L2.toLp F)
  have hcoeff : ∀ i : ℤ, fourierCoeff (hF_L2.toLp F) i = c i := fun i => by
    rw [fourierCoeff_congr_ae hF_L2.coeFn_toLp, fourierCoeff_tsum_fourier_smul hc_norm]
  simp_rw [hcoeff] at hparseval
  have hint_Lp : ∫ t : AddCircle T, ‖(hF_L2.toLp F) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ t : AddCircle T, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae (hF_L2.coeFn_toLp.mono fun t ht => ?_)
    simp [ht]
  rw [hint_Lp] at hparseval
  have hnat_sum : HasSum (fun n : ℕ => ‖c (n : ℤ)‖ ^ 2)
      (∫ t : AddCircle T, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    change HasSum ((fun i : ℤ => ‖c i‖ ^ 2) ∘ ((↑) : ℕ → ℤ)) _
    rw [Function.Injective.hasSum_iff Nat.cast_injective]
    · exact hparseval
    · intro i hi
      have hneg : ¬ 0 ≤ i := fun h0 => hi ⟨i.toNat, Int.toNat_of_nonneg h0⟩
      simp [c, hneg]
  have hLHS : ∑' n : ℕ, (rProb μ n * ρ ^ n) ^ 2 =
      ∫ t : AddCircle T, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← hnat_sum.tsum_eq]
    congr 1; ext n
    simp only [c, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (rProb_nonneg μ n) (pow_nonneg hρ_pos.le n))]
  rw [hLHS, AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.integral_preimage T (-Real.pi) (fun t => ‖F t‖ ^ 2)]
  have hpi_eq : -Real.pi + T = Real.pi := by dsimp [T]; ring
  rw [hpi_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  have hF_eval : F (θ : AddCircle T) =
      rGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hsum_F : Summable fun i : ℤ => fourier i (θ : AddCircle T) • c i := by
      refine hc_norm.of_norm_bounded fun i => ?_
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have hhas : HasSum (fun n : ℕ => fourier (n : ℤ) (θ : AddCircle T) • c (n : ℤ))
        (∑' i : ℤ, fourier i (θ : AddCircle T) • c i) := by
      change HasSum ((fun i : ℤ => fourier i (θ : AddCircle T) • c i) ∘ ((↑) : ℕ → ℤ)) _
      rw [Function.Injective.hasSum_iff Nat.cast_injective]
      · exact hsum_F.hasSum
      · intro i hi
        have hneg : ¬ 0 ≤ i := fun h0 => hi ⟨i.toNat, Int.toNat_of_nonneg h0⟩
        simp [c, hneg]
    change (∑' i : ℤ, fourier i (θ : AddCircle T) • c i) = _
    rw [← hhas.tsum_eq]
    dsimp [rGen]
    congr 1; ext n
    change @fourier (2 * Real.pi) (n : ℤ) (θ : AddCircle (2 * Real.pi)) * c (n : ℤ) = _
    rw [fourier_two_pi_eq_exp_pow]
    simp only [c, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    push_cast
    ring
  rw [hF_eval]

/-! ### Lower bound on `1 - Re Q(ρ e^{i θ})` and Pareto tail estimates -/

private noncomputable def qCosSum (μ : Measure ℕ) (θ : ℝ) : ℝ :=
  ∑' k : ℕ, qProb μ k * (1 - Real.cos ((k : ℝ) * θ))

private lemma summable_qCosSum (μ : Measure ℕ) [IsProbabilityMeasure μ] (θ : ℝ) :
    Summable fun k : ℕ => qProb μ k * (1 - Real.cos ((k : ℝ) * θ)) := by
  refine ((summable_qProb_pr μ).mul_left 2).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · exact mul_nonneg (qProb_nonneg μ k) (sub_nonneg.2 (Real.cos_le_one _))
  · have h1 := Real.neg_one_le_cos ((k : ℝ) * θ)
    nlinarith [qProb_nonneg μ k]

private lemma continuous_qCosSum (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Continuous (qCosSum μ) := by
  refine continuous_tsum (fun k => ?_) ((summable_qProb_pr μ).mul_left 2) fun k θ => ?_
  · exact continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))
  · rw [Real.norm_of_nonneg (mul_nonneg (qProb_nonneg μ k) (sub_nonneg.2 (Real.cos_le_one _)))]
    have h1 := Real.neg_one_le_cos ((k : ℝ) * θ)
    nlinarith [qProb_nonneg μ k]

private lemma qCosSum_neg (μ : Measure ℕ) (θ : ℝ) : qCosSum μ (-θ) = qCosSum μ θ := by
  dsimp [qCosSum]
  congr 1; ext k
  rw [mul_neg, Real.cos_neg]

private lemma qCosSum_le_one_sub_re_qGen (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (θ : ℝ) :
    (1 / 2 : ℝ) * qCosSum μ θ ≤
      1 - (qGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
  let z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ_lt
  have hsumC : Summable fun k : ℕ => (qProb μ k : ℂ) * z ^ k := (summable_norm_qGen μ hz).of_norm
  have hterm_re : ∀ k : ℕ, ((qProb μ k : ℂ) * z ^ k).re =
      qProb μ k * (ρ ^ k * Real.cos ((k : ℝ) * θ)) := fun k => by
    dsimp [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hcast : ((k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      sub_self, add_zero]
  have hre : (qGen μ z).re = ∑' k : ℕ, qProb μ k * (ρ ^ k * Real.cos ((k : ℝ) * θ)) := by
    rw [← Complex.reCLM_apply, qGen, Complex.reCLM.map_tsum hsumC]
    congr 1; ext k; exact hterm_re k
  have hsum_re : Summable fun k : ℕ => qProb μ k * (ρ ^ k * Real.cos ((k : ℝ) * θ)) :=
    (Complex.reCLM.summable hsumC).congr fun k => hterm_re k
  have hdiff : 1 - (qGen μ z).re =
      ∑' k : ℕ, qProb μ k * (1 - ρ ^ k * Real.cos ((k : ℝ) * θ)) := by
    rw [hre]
    have h1 := tsum_qProb_eq_one μ
    calc 1 - ∑' k : ℕ, qProb μ k * (ρ ^ k * Real.cos ((k : ℝ) * θ))
        = (∑' k : ℕ, qProb μ k) - ∑' k : ℕ, qProb μ k * (ρ ^ k * Real.cos ((k : ℝ) * θ)) := by
          rw [h1]
      _ = ∑' k : ℕ, (qProb μ k - qProb μ k * (ρ ^ k * Real.cos ((k : ℝ) * θ))) :=
          ((summable_qProb_pr μ).tsum_sub hsum_re).symm
      _ = ∑' k : ℕ, qProb μ k * (1 - ρ ^ k * Real.cos ((k : ℝ) * θ)) := by
          refine tsum_congr fun k => by ring
  rw [hdiff, qCosSum, ← tsum_mul_left]
  refine ((summable_qCosSum μ θ).mul_left (1 / 2)).tsum_le_tsum (fun k => ?_)
    (((summable_qProb_pr μ).sub hsum_re).congr fun k => by ring)
  have hterm : (1 / 2 : ℝ) * (1 - Real.cos ((k : ℝ) * θ)) ≤
      1 - ρ ^ k * Real.cos ((k : ℝ) * θ) := by
    have hρk0 : 0 ≤ ρ ^ k := pow_nonneg hρ_pos.le k
    have hρk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
    have hcm : -1 ≤ Real.cos ((k : ℝ) * θ) := Real.neg_one_le_cos _
    have hcp : Real.cos ((k : ℝ) * θ) ≤ 1 := Real.cos_le_one _
    rcases le_total (Real.cos ((k : ℝ) * θ)) 0 with hc | hc
    · have : ρ ^ k * Real.cos ((k : ℝ) * θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρk0 hc
      linarith
    · have : ρ ^ k * Real.cos ((k : ℝ) * θ) ≤ 1 * Real.cos ((k : ℝ) * θ) :=
        mul_le_mul_of_nonneg_right hρk1 hc
      linarith
  have := mul_le_mul_of_nonneg_left hterm (qProb_nonneg μ k)
  linarith

private lemma cos_lt_one_of_mem_Ioc_pi {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hne : θ ≠ 0) : Real.cos θ < 1 := by
  by_cases h0 : 0 ≤ θ
  · simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, hθ.2⟩
        (lt_of_le_of_ne h0 hne.symm)
  · have hlt : 0 < -θ := by linarith
    have hle : -θ ≤ Real.pi := by linarith [hθ.1]
    simpa [Real.cos_neg, Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hlt.le, hle⟩ hlt

private lemma qCosSum_pos_of_mem_Ioc_pi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {N : ℕ} (hqN : 0 < qProb μ N) (hqN1 : 0 < qProb μ (N + 1))
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hne : θ ≠ 0) :
    0 < qCosSum μ θ := by
  have hnonneg : ∀ k : ℕ, 0 ≤ qProb μ k * (1 - Real.cos ((k : ℝ) * θ)) := fun k =>
    mul_nonneg (qProb_nonneg μ k) (sub_nonneg.2 (Real.cos_le_one _))
  have hge0 : 0 ≤ qCosSum μ θ := tsum_nonneg hnonneg
  rcases lt_or_eq_of_le hge0 with hpos | heq0
  · exact hpos
  · exfalso
    dsimp [qCosSum] at heq0
    have hleN : qProb μ N * (1 - Real.cos ((N : ℝ) * θ)) = 0 := by
      have h1 := (summable_qCosSum μ θ).le_tsum N (fun _ _ => hnonneg _)
      have h0 := hnonneg N
      linarith [heq0]
    have hleN1 : qProb μ (N + 1) * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * θ)) = 0 := by
      have h1 := (summable_qCosSum μ θ).le_tsum (N + 1) (fun _ _ => hnonneg _)
      have h0 := hnonneg (N + 1)
      linarith [heq0]
    have h1 : Real.cos ((N : ℝ) * θ) = 1 := by
      rcases mul_eq_zero.1 hleN with hq | hc
      · linarith
      · linarith
    have h2 : Real.cos (((N + 1 : ℕ) : ℝ) * θ) = 1 := by
      rcases mul_eq_zero.1 hleN1 with hq | hc
      · linarith
      · linarith
    have hsin : Real.sin ((N : ℝ) * θ) = 0 := by
      have hsq := Real.sin_sq_add_cos_sq ((N : ℝ) * θ)
      rw [h1, one_pow] at hsq
      exact sq_eq_zero_iff.1 (by linarith)
    have hadd : (((N + 1 : ℕ) : ℝ) * θ) = (N : ℝ) * θ + θ := by push_cast; ring
    rw [hadd, Real.cos_add, h1, hsin, one_mul, zero_mul, sub_zero] at h2
    exact (cos_lt_one_of_mem_Ioc_pi hθ hne).ne h2

private lemma qCosSum_lower_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα_pos : 0 < α) (c₁ : ℝ) (N : ℕ) (hc₁ : 0 < c₁) (hN : 1 ≤ N)
    (hq_low : ∀ n, N ≤ n → c₁ * (n : ℝ) ^ (-(1 + α)) ≤ qProb μ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, θ ≠ 0 →
      c₀ * |θ| ^ α ≤ qCosSum μ θ := by
  have hqN : 0 < qProb μ N :=
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)) (hq_low N le_rfl)
  have hqN1 : 0 < qProb μ (N + 1) :=
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _))
      (hq_low (N + 1) (Nat.le_succ N))
  let δ : ℝ := min (1 / (4 * (N : ℝ))) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_pi : δ ≤ Real.pi := by
    calc δ ≤ 1 / 8 := min_le_right _ _
      _ ≤ 2 := by norm_num
      _ ≤ Real.pi := Real.two_le_pi
  have hcos_half : Real.cos (1 / 2) < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by norm_num, by linarith [Real.two_le_pi]⟩ (by norm_num)
  let A₁ : ℝ := c₁ * (1 - Real.cos (1 / 2)) / 4
  have hA₁ : 0 < A₁ := by
    dsimp [A₁]
    have : 0 < 1 - Real.cos (1 / 2) := sub_pos.2 hcos_half
    positivity
  have hcompact : IsCompact (Set.Icc δ Real.pi) := isCompact_Icc
  have hne_compact : (Set.Icc δ Real.pi).Nonempty := ⟨δ, le_rfl, hδ_le_pi⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
    hcompact.exists_isMinOn hne_compact (continuous_qCosSum μ).continuousOn
  have hm₀_pos : 0 < qCosSum μ θ₀ :=
    qCosSum_pos_of_mem_Ioc_pi μ hqN hqN1
      ⟨by linarith [hδ_pos, hθ₀_mem.1], hθ₀_mem.2⟩ (by linarith [hδ_pos, hθ₀_mem.1])
  let A₂ : ℝ := qCosSum μ θ₀ / Real.pi ^ α
  have hA₂ : 0 < A₂ := div_pos hm₀_pos (Real.rpow_pos_of_pos Real.pi_pos α)
  refine ⟨min A₁ A₂, lt_min hA₁ hA₂, fun θ hθ hne => ?_⟩
  have hpos_part : ∀ φ : ℝ, 0 < φ → φ ≤ Real.pi → min A₁ A₂ * φ ^ α ≤ qCosSum μ φ :=
      fun φ hφ_pos hφ_le => by
    by_cases hφ_lt : φ < δ
    · have hφ_le_N : φ ≤ 1 / (4 * (N : ℝ)) := le_trans hφ_lt.le (min_le_left _ _)
      have hφ_le_8 : φ ≤ 1 / 8 := le_trans hφ_lt.le (min_le_right _ _)
      have hinv1 : 4 * (N : ℝ) ≤ 1 / φ := by
        rw [le_div_iff₀ hφ_pos]
        rw [le_div_iff₀ (by positivity : 0 < 4 * (N : ℝ))] at hφ_le_N
        linarith
      have hinv8 : 8 ≤ 1 / φ := by
        rw [le_div_iff₀ hφ_pos]
        linarith
      let M₁ : ℕ := Nat.floor (1 / (2 * φ)) + 1
      let M₂ : ℕ := Nat.floor (1 / φ)
      have hM₁_gt : 1 / (2 * φ) < (M₁ : ℝ) := by
        simpa [M₁] using Nat.lt_floor_add_one (1 / (2 * φ))
      have hM₁_le : (M₁ : ℝ) ≤ 1 / (2 * φ) + 1 := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * φ))
        push_cast [M₁]; linarith
      have hM₂_le : (M₂ : ℝ) ≤ 1 / φ := Nat.floor_le (by positivity)
      have hM₂_gt : 1 / φ - 1 < (M₂ : ℝ) := by linarith [Nat.lt_floor_add_one (1 / φ)]
      have h1_le_qtr : 1 ≤ 1 / (4 * φ) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * φ)]
        linarith
      have hblock : (1 : ℝ) / (4 * φ) ≤ ((M₂ + 1 - M₁ : ℕ) : ℝ) := by
        have hhalf : 1 / (2 * φ) + 1 ≤ 1 / φ - 1 + 1 := by
          have h2 : 1 / φ - 1 / (2 * φ) = 1 / (2 * φ) := by field_simp; ring
          have h24 : 1 / (4 * φ) ≤ 1 / (2 * φ) := by
            have := div_le_div_of_nonneg_left (zero_le_one) (by positivity : 0 < 2 * φ)
              (by linarith : 2 * φ ≤ 4 * φ)
            exact this
          linarith
        have hcast : (M₁ : ℝ) ≤ (M₂ + 1 : ℕ) := by push_cast; linarith
        have hM_le_nat : M₁ ≤ M₂ + 1 := by exact_mod_cast hcast
        rw [Nat.cast_sub hM_le_nat, Nat.cast_add, Nat.cast_one]
        have hdiff : 1 / φ - 1 / (2 * φ) = 1 / (2 * φ) := by field_simp; ring
        have hsub : 1 / (2 * φ) - 1 / (4 * φ) = 1 / (4 * φ) := by field_simp; ring
        linarith
      have hsum_ge : A₁ * φ ^ α ≤
          ∑ k ∈ Finset.Icc M₁ M₂, qProb μ k * (1 - Real.cos ((k : ℝ) * φ)) := by
        have hterm : ∀ k ∈ Finset.Icc M₁ M₂,
            c₁ * φ ^ (1 + α) * (1 - Real.cos (1 / 2)) ≤
              qProb μ k * (1 - Real.cos ((k : ℝ) * φ)) := fun k hk => by
          rw [Finset.mem_Icc] at hk
          have hk_ge_half : 1 / (2 * φ) < (k : ℝ) := lt_of_lt_of_le hM₁_gt (by exact_mod_cast hk.1)
          have hk_le_inv : (k : ℝ) ≤ 1 / φ := le_trans (by exact_mod_cast hk.2) hM₂_le
          have hk_ge_N : N ≤ k := by
            have hN_real : (N : ℝ) ≤ (k : ℝ) := by
              have : (N : ℝ) ≤ 1 / (2 * φ) := by
                have h2 : 2 * (N : ℝ) ≤ 1 / (2 * φ) := by
                  have h4 : (4 * (N : ℝ)) / 2 = 2 * (N : ℝ) := by ring
                  calc 2 * (N : ℝ) = (4 * (N : ℝ)) / 2 := h4.symm
                    _ ≤ (1 / φ) / 2 := div_le_div_of_nonneg_right hinv1 (by norm_num)
                    _ = 1 / (2 * φ) := by ring
                linarith [show (N : ℝ) ≤ 2 * (N : ℝ) by linarith]
              linarith
            exact_mod_cast hN_real
          have hqk : c₁ * φ ^ (1 + α) ≤ qProb μ k := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_ge_half
            have hpow : φ ^ (1 + α) ≤ (k : ℝ) ^ (-(1 + α)) := by
              calc φ ^ (1 + α)
                  = (1 / φ) ^ (-(1 + α)) := by
                    rw [one_div, Real.inv_rpow hφ_pos.le, Real.rpow_neg hφ_pos.le, inv_inv]
                _ ≤ (k : ℝ) ^ (-(1 + α)) :=
                    Real.rpow_le_rpow_of_nonpos hk_pos hk_le_inv (by linarith)
            exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans (hq_low k hk_ge_N)
          have hkφ_ge : (1 / 2 : ℝ) ≤ (k : ℝ) * φ := by
            calc (1 / 2 : ℝ) = (1 / (2 * φ)) * φ := by field_simp [hφ_pos.ne']
              _ ≤ (k : ℝ) * φ := mul_le_mul_of_nonneg_right hk_ge_half.le hφ_pos.le
          have hkφ_le : (k : ℝ) * φ ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hk_le_inv hφ_pos.le
            rwa [div_mul_cancel₀ _ hφ_pos.ne'] at this
          have hcos_le : Real.cos ((k : ℝ) * φ) ≤ Real.cos (1 / 2) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
              (le_trans hkφ_le (by linarith [Real.two_le_pi])) hkφ_ge
          have hcos_diff : 1 - Real.cos (1 / 2) ≤ 1 - Real.cos ((k : ℝ) * φ) := by linarith
          exact mul_le_mul hqk hcos_diff (by linarith) (qProb_nonneg μ k)
        have hcard : (Finset.Icc M₁ M₂).card = M₂ + 1 - M₁ := Nat.card_Icc M₁ M₂
        have hsum_fin := Finset.sum_le_sum hterm
        rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_fin
        have hmul_lhs : A₁ * φ ^ α ≤
            ((M₂ + 1 - M₁ : ℕ) : ℝ) * (c₁ * φ ^ (1 + α) * (1 - Real.cos (1 / 2))) := by
          have hpow1 : φ ^ (1 + α) = φ * φ ^ α := by
            rw [Real.rpow_add hφ_pos, Real.rpow_one]
          have hnonneg : 0 ≤ c₁ * φ ^ (1 + α) * (1 - Real.cos (1 / 2)) :=
            mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hφ_pos.le _)) (by linarith)
          have hstep := mul_le_mul_of_nonneg_right hblock hnonneg
          have heq : (1 / (4 * φ)) * (c₁ * φ ^ (1 + α) * (1 - Real.cos (1 / 2))) =
              A₁ * φ ^ α := by
            rw [hpow1]
            dsimp [A₁]
            field_simp [hφ_pos.ne']
          linarith
        exact hmul_lhs.trans hsum_fin
      have htsum_ge : ∑ k ∈ Finset.Icc M₁ M₂, qProb μ k * (1 - Real.cos ((k : ℝ) * φ)) ≤
          qCosSum μ φ :=
        (summable_qCosSum μ φ).sum_le_tsum (Finset.Icc M₁ M₂) fun k _ =>
          mul_nonneg (qProb_nonneg μ k) (sub_nonneg.2 (Real.cos_le_one _))
      exact (mul_le_mul_of_nonneg_right (min_le_left A₁ A₂) (Real.rpow_nonneg hφ_pos.le _)).trans
        (hsum_ge.trans htsum_ge)
    · have hφ_mem : φ ∈ Set.Icc δ Real.pi := ⟨not_lt.1 hφ_lt, hφ_le⟩
      have hmin : qCosSum μ θ₀ ≤ qCosSum μ φ := hθ₀_min hφ_mem
      have hpow : φ ^ α ≤ Real.pi ^ α :=
        Real.rpow_le_rpow hφ_pos.le hφ_le hα_pos.le
      calc min A₁ A₂ * φ ^ α ≤ A₂ * φ ^ α :=
            mul_le_mul_of_nonneg_right (min_le_right A₁ A₂) (Real.rpow_nonneg hφ_pos.le _)
        _ ≤ A₂ * Real.pi ^ α := mul_le_mul_of_nonneg_left hpow hA₂.le
        _ = qCosSum μ θ₀ := by dsimp [A₂]; field_simp [(Real.rpow_pos_of_pos Real.pi_pos α).ne']
        _ ≤ qCosSum μ φ := hmin
  by_cases h0 : 0 ≤ θ
  · have hθ_pos : 0 < θ := lt_of_le_of_ne h0 hne.symm
    rw [abs_of_pos hθ_pos]
    exact hpos_part θ hθ_pos hθ.2
  · have hθ_neg : θ < 0 := not_le.1 h0
    have hneg_pos : 0 < -θ := neg_pos.2 hθ_neg
    have hneg_le : -θ ≤ Real.pi := by linarith [hθ.1]
    rw [abs_of_neg hθ_neg, ← qCosSum_neg]
    exact hpos_part (-θ) hneg_pos hneg_le

/-! ### Uniform `L²` bound and main square-summability theorem -/

private lemma intervalIntegrable_abs_rpow_neg_pi {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun θ : ℝ => |θ| ^ r) volume (-Real.pi) Real.pi := by
  have hright : IntervalIntegrable (fun θ : ℝ => |θ| ^ r) volume 0 Real.pi := by
    have hbase : IntervalIntegrable (fun θ : ℝ => θ ^ r) volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' hr
    refine (intervalIntegrable_congr fun θ hθ => ?_).1 hbase
    rw [Set.uIoc_of_le Real.pi_pos.le, Set.mem_Ioc] at hθ
    rw [abs_of_pos hθ.1]
  have hleft : IntervalIntegrable (fun θ : ℝ => |θ| ^ r) volume (-Real.pi) 0 := by
    have hneg := (IntervalIntegrable.iff_comp_neg (f := fun θ : ℝ => |θ| ^ r)
      (a := -Real.pi) (b := 0)).2
    refine hneg ?_
    simpa [neg_zero, abs_neg] using IntervalIntegrable.symm hright
  exact IntervalIntegrable.trans hleft hright

/-- When `μ {0} = 0` and `q_n ≥ c₁ n^{-(1 + α)}` eventually for `0 < α < 1 / 2`, the one-choice
renewal probabilities satisfy `∑_{n ≥ 0} r_n^2 < ∞` (`Surf2arXiv.tex:444-445`). -/
theorem summable_rProb_sq_of_pareto_lower (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (c₁ : ℝ) (N : ℕ) (hc₁ : 0 < c₁) (hN : 1 ≤ N)
    (hq_low : ∀ n, N ≤ n → c₁ * (n : ℝ) ^ (-(1 + α)) ≤ qProb μ n) :
    Summable (fun n : ℕ => (rProb μ n) ^ 2) := by
  obtain ⟨c₀, hc₀, hΦ⟩ := qCosSum_lower_bound μ hα_pos c₁ N hc₁ hN hq_low
  let B₀ : ℝ := ∫ θ in Set.Ioc (-Real.pi) Real.pi, (2 / c₀) ^ 2 * |θ| ^ (-2 * α)
  let B : ℝ := (2 * Real.pi)⁻¹ * B₀
  have hB_bound : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, (rProb μ n * ρ ^ n) ^ 2 ≤ B := by
    intro ρ hρ
    rw [tsum_rProb_mul_pow_sq_eq_integral μ hρ.1 hρ.2]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 Real.two_pi_pos.le)
    let f : ℝ → ℝ := fun θ => ‖rGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
    let g : ℝ → ℝ := fun θ => (2 / c₀) ^ 2 * |θ| ^ (-2 * α)
    have hf_cont : Continuous f := by
      have hq_cont : Continuous fun θ : ℝ =>
          qGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine continuous_tsum (fun k => continuous_const.mul ((Continuous.mul continuous_const
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).pow k))
          (summable_geometric_of_lt_one hρ.1.le hρ.2) fun k θ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qProb_nonneg μ k), norm_pow,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I,
          mul_one]
        have hq1 : qProb μ k ≤ 1 := by rw [qProb_def]; exact measureReal_le_one
        exact mul_le_of_le_one_left (pow_nonneg hρ.1.le k) hq1
      have hne : ∀ θ : ℝ,
          1 - qGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := fun θ => by
        intro heq
        have hz : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ.2
        have hq1 := norm_qGen_le μ h0 hz
        have hqeq : qGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 1 :=
          (sub_eq_zero.1 heq).symm
        rw [hqeq, norm_one] at hq1
        linarith [hρ.2]
      have hr_eq : ∀ θ : ℝ, rGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          (1 - qGen μ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))⁻¹ := fun θ => by
        refine rGen_eq_inv μ h0 ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ.2
      simp_rw [f, hr_eq]
      exact (((continuous_const.sub hq_cont).inv₀ hne).norm).pow 2
    have hf_int : IntegrableOn f (Set.Ioc (-Real.pi) Real.pi) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hg_int : IntegrableOn g (Set.Ioc (-Real.pi) Real.pi) := by
      have hi := (intervalIntegrable_abs_rpow_neg_pi (by linarith : -1 < (-2 * α))).const_mul
        ((2 / c₀) ^ 2)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by linarith [Real.pi_pos])).1 hi
    have hae_le : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), f θ ≤ g θ := by
      have hne0 : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), θ ≠ 0 := by
        rw [ae_iff, Measure.restrict_apply₀ (by simp)]
        have : ({θ : ℝ | ¬θ ≠ 0} ∩ Set.Ioc (-Real.pi) Real.pi) ⊆ ({0} : Set ℝ) := by
          intro θ hθ; simp_all
        exact measure_mono_null this Real.volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne0] with θ hθ hne
      let z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz : ‖z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ.2
      have hre_le : (c₀ / 2) * |θ| ^ α ≤ ‖1 - qGen μ z‖ := by
        have h1 := hΦ θ hθ hne
        have h2 := qCosSum_le_one_sub_re_qGen μ hρ.1 hρ.2 θ
        have h3 : (1 - qGen μ z).re ≤ ‖1 - qGen μ z‖ := Complex.re_le_norm _
        have h4 : (1 - qGen μ z).re = 1 - (qGen μ z).re := rfl
        linarith
      have hpos_lhs : 0 < (c₀ / 2) * |θ| ^ α :=
        mul_pos (half_pos hc₀) (Real.rpow_pos_of_pos (abs_pos.2 hne) α)
      have hinv : ‖1 - qGen μ z‖⁻¹ ≤ ((c₀ / 2) * |θ| ^ α)⁻¹ :=
        inv_anti₀ hpos_lhs hre_le
      have hsq : ‖1 - qGen μ z‖⁻¹ ^ 2 ≤ (((c₀ / 2) * |θ| ^ α)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) hinv 2
      have hf_eq : f θ = ‖1 - qGen μ z‖⁻¹ ^ 2 := by
        dsimp [f, z]
        rw [rGen_eq_inv μ h0 hz, norm_inv]
      have hg_eq : (((c₀ / 2) * |θ| ^ α)⁻¹) ^ 2 = g θ := by
        dsimp [g]
        rw [mul_inv, mul_pow, ← Real.rpow_neg (abs_nonneg θ), inv_pow,
          ← Real.rpow_natCast (|θ| ^ (-α)) 2, ← Real.rpow_mul (abs_nonneg θ)]
        ring_nf
      rw [hf_eq, ← hg_eq]
      exact hsq
    exact integral_mono_ae hf_int hg_int hae_le
  refine summable_of_sum_range_le (c := B) (fun n => sq_nonneg _) fun M => ?_
  have hρ_le : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∑ n ∈ Finset.range M, (rProb μ n * ρ ^ n) ^ 2 ≤ B := fun ρ hρ => by
    have hsum : Summable fun n : ℕ => (rProb μ n * ρ ^ n) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one (sq_nonneg ρ)
          (pow_lt_one₀ hρ.1.le hρ.2 (by norm_num : 2 ≠ 0)))
      have h0n : 0 ≤ rProb μ n * ρ ^ n := mul_nonneg (rProb_nonneg μ n) (pow_nonneg hρ.1.le n)
      have hle : rProb μ n * ρ ^ n ≤ ρ ^ n :=
        mul_le_of_le_one_left (pow_nonneg hρ.1.le n) (rProb_le_one μ n)
      calc (rProb μ n * ρ ^ n) ^ 2 ≤ (ρ ^ n) ^ 2 := pow_le_pow_left₀ h0n hle 2
        _ = (ρ ^ 2) ^ n := by ring
    exact (hsum.sum_le_tsum (Finset.range M) fun _ _ => sq_nonneg _).trans (hB_bound ρ hρ)
  have htend : ∀ K : ℕ, Tendsto (fun ρ : ℝ => ∑ n ∈ Finset.range K, (rProb μ n * ρ ^ n) ^ 2)
      (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range K, (rProb μ n) ^ 2)) := fun K => by
    induction K with
    | zero => simp
    | succ K ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add ?_
      have hc : Continuous (fun ρ : ℝ => (rProb μ K * ρ ^ K) ^ 2) :=
        (continuous_const.mul (continuous_pow K)).pow 2
      simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∑ n ∈ Finset.range M, (rProb μ n * ρ ^ n) ^ 2 ≤ B :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun ρ hρ => hρ_le ρ hρ
  exact le_of_tendsto (htend M) hev

/-- Version of `summable_rProb_sq_of_pareto_lower` without requiring `μ {0} = 0`. -/
theorem summable_rProb_sq_of_pareto_lower' (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (c₁ : ℝ) (N : ℕ) (hc₁ : 0 < c₁)
    (hq_low : ∀ n, N ≤ n → c₁ * (n : ℝ) ^ (-(1 + α)) ≤ qProb μ n) :
    Summable (fun n : ℕ => (rProb μ n) ^ 2) := by
  let ν : Measure ℕ := μ.map (max 1)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_from_top : Measurable (max 1 : ℕ → ℕ)).aemeasurable).2 ‹_›
  have hν0 : ν {0} = 0 := by
    rw [Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
    have : (max 1 : ℕ → ℕ) ⁻¹' {0} = ∅ := by ext k; simp
    rw [this, measure_empty]
  have hsum_ν := summable_rProb_sq_of_pareto_lower ν hν0 hα_pos hα_lt c₁ (max 2 N) hc₁
    (by omega) fun n hn => by
      rw [qProb_map_max_one_eq μ (le_trans (le_max_left 2 N) hn)]
      exact hq_low n (le_trans (le_max_right 2 N) hn)
  simpa only [ν, rProb_map_max_one] using hsum_ν

end Papers.arxiv_2405_10455

end

end
