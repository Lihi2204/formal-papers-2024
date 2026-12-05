module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.QNodeError

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poisson-jump compiler channel and density-matrix preservation

Analytical foundation for Algorithm 1 (`main.tex:181-199`) of Dubus–Cunningham–Roland
(`arXiv:2411.06485`, `main.tex`), establishing:

* Poisson weight identities (`hasSum_pow_div_factorial`, `hasSum_poisson_weight`,
  `hasSum_poisson_succ`) and closure of `Matrix.PosSemidef` under interval integrals and convergent
  series (`posSemidef_intervalIntegral`, `posSemidef_tsum`).
* `avgStep`, `poissonTerm`, and `compilerChannel`: recursive `n`-jump uniformized Poisson expansion
  and its convergent series `∑'_{n=0}^∞ poissonTerm Φ w λ n t` for any continuous contractive
  segment-channel family `Φ_k(τ)`.
* `isDensityMatrix_compilerChannelApply`: preservation of `Cslib.Quantum.IsDensityMatrix` by
  Algorithm 1 whenever each elementary segment channel preserves density matrices.
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set Filter
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm. -/
noncomputable local instance instPoisL2OpNormedAlgebraReal {n : Type*} [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### Poisson series identities, parametric integrals, and `PosSemidef` closure -/

section PoissonAndPosSemidef

/-- Real scalar multiplication on complex matrices agrees with complex coercion scaling. -/
theorem real_smul_eq_ofReal_smul {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- Exponential power series sum `∑' n, x ^ n / n! = exp x` over `ℝ`. -/
theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using NormedSpace.expSeries_div_hasSum_exp x

/-- Poisson distribution weights sum to `1`: `∑' n, exp (-x) * (x ^ n / n!) = 1`. -/
theorem hasSum_poisson_weight (x : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-x) * (x ^ n / (n.factorial : ℝ))) 1 := by
  have h := (hasSum_pow_div_factorial x).mul_left (Real.exp (-x))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

/-- First moment plus one of a Poisson(`x`) random variable:
`∑' n, (n + 1) * (exp (-x) * (x ^ n / n!)) = 1 + x`. -/
theorem hasSum_poisson_succ (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) * (Real.exp (-x) * (x ^ n / (n.factorial : ℝ)))))
      (1 + x) := by
  let p : ℕ → ℝ := fun n ↦ Real.exp (-x) * (x ^ n / (n.factorial : ℝ))
  have hp : HasSum p 1 := hasSum_poisson_weight x
  have hnp : HasSum (fun n : ℕ ↦ (n : ℝ) * p n) x := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * p (n + 1)) = fun n ↦ x * p n := by
      funext n
      dsimp only [p]
      rw [Nat.factorial_succ, pow_succ]
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    rw [hshift]
    simpa [mul_one] using hp.mul_left x
  have hadd := hp.add hnp
  refine hadd.congr_fun fun n ↦ ?_
  dsimp only [p]; ring

/-- Continuity of a parameter-dependent interval integral `t ↦ ∫ τ in 0..t, G t τ` for jointly
continuous `G : ℝ → ℝ → Matrix ι ι ℂ`. -/
theorem continuous_intervalIntegral_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℝ → ℝ → Matrix ι ι ℂ} (hG : Continuous (Function.uncurry G)) :
    Continuous fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, G t τ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r : ℝ := max (|t₀| + 1) 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_cpt : IsCompact (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) :=
    isCompact_Icc.prod isCompact_Icc
  have hG_uc : UniformContinuousOn (Function.uncurry G) (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) :=
    hK_cpt.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨M, hM_bound⟩ := hK_cpt.exists_bound_of_continuousOn hG.continuousOn
  have hM_nn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (-r) r ×ˢ Set.Icc (-r) r :=
      ⟨⟨by linarith, hr_pos.le⟩, ⟨by linarith, hr_pos.le⟩⟩
    exact (norm_nonneg _).trans (hM_bound _ h0)
  have hε1 : 0 < ε / (2 * r) := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hG_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hG_uc (ε / (2 * r)) hε1
  let δ : ℝ := min 1 (min δ₁ (ε / (2 * (M + 1))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hε (by positivity)))
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using ht
  have ht_lt1 : |t - t₀| < 1 := lt_of_lt_of_le ht_dist (min_le_left _ _)
  have ht_ltδ₁ : |t - t₀| < δ₁ :=
    lt_of_lt_of_le ht_dist ((min_le_right _ _).trans (min_le_left _ _))
  have ht_ltM : |t - t₀| < ε / (2 * (M + 1)) :=
    lt_of_lt_of_le ht_dist ((min_le_right _ _).trans (min_le_right _ _))
  have ht₀_mem : t₀ ∈ Set.Icc (-r) r := by
    have h1 : |t₀| ≤ r := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact abs_le.mp h1
  have ht_mem : t ∈ Set.Icc (-r) r := by
    have h1 : |t| ≤ r := by
      calc |t| = |(t - t₀) + t₀| := by ring_nf
        _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
        _ ≤ 1 + |t₀| := by linarith
        _ = |t₀| + 1 := by ring
        _ ≤ r := le_max_left _ _
    exact abs_le.mp h1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr_pos.le⟩
  have hG_t_cont : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  have hG_t₀_cont : Continuous (G t₀) := hG.comp (continuous_const.prodMk continuous_id)
  have hsplit : (∫ τ in (0 : ℝ)..t, G t τ) - ∫ τ in (0 : ℝ)..t₀, G t₀ τ =
      (∫ τ in (0 : ℝ)..t₀, (G t τ - G t₀ τ)) + ∫ τ in t₀..t, G t τ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hG_t_cont.intervalIntegrable (μ := volume) 0 t₀)
      (hG_t_cont.intervalIntegrable (μ := volume) t₀ t)
    have hsub := intervalIntegral.integral_sub
      (hG_t_cont.intervalIntegrable (μ := volume) 0 t₀)
      (hG_t₀_cont.intervalIntegrable (μ := volume) 0 t₀)
    rw [← hadj, hsub]; abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ τ in (0 : ℝ)..t₀, (G t τ - G t₀ τ)‖ ≤ (ε / (2 * r)) * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Icc (-r) r :=
      (Set.uIcc_subset_Icc h0_mem ht₀_mem) (Set.uIoc_subset_uIcc hτ)
    have hdist_pair : dist (t, τ) (t₀, τ) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      simpa [Real.dist_eq] using ht_ltδ₁
    have hlt := hδ₁ (t, τ) ⟨ht_mem, hτ_mem⟩ (t₀, τ) ⟨ht₀_mem, hτ_mem⟩ hdist_pair
    simpa [Function.uncurry, dist_eq_norm] using hlt.le
  have hterm1' : ‖∫ τ in (0 : ℝ)..t₀, (G t τ - G t₀ τ)‖ < ε / 2 := by
    have ht₀_lt : |t₀| < r := (lt_add_one _).trans_le (le_max_left _ _)
    calc ‖∫ τ in (0 : ℝ)..t₀, (G t τ - G t₀ τ)‖
        ≤ (ε / (2 * r)) * |t₀ - 0| := hterm1
      _ = (ε / (2 * r)) * |t₀| := by rw [sub_zero]
      _ < (ε / (2 * r)) * r := mul_lt_mul_of_pos_left ht₀_lt hε1
      _ = ε / 2 := by field_simp [hr_pos.ne']
  have hterm2 : ‖∫ τ in t₀..t, G t τ‖ ≤ M * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Icc (-r) r :=
      (Set.uIcc_subset_Icc ht₀_mem ht_mem) (Set.uIoc_subset_uIcc hτ)
    exact hM_bound (t, τ) ⟨ht_mem, hτ_mem⟩
  have hterm2' : ‖∫ τ in t₀..t, G t τ‖ < ε / 2 := by
    calc ‖∫ τ in t₀..t, G t τ‖ ≤ M * |t - t₀| := hterm2
      _ ≤ (M + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left ht_ltM (by positivity)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
  calc ‖(∫ τ in (0 : ℝ)..t₀, (G t τ - G t₀ τ)) + ∫ τ in t₀..t, G t τ‖
      ≤ ‖∫ τ in (0 : ℝ)..t₀, (G t τ - G t₀ τ)‖ + ‖∫ τ in t₀..t, G t τ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1' hterm2'
    _ = ε := add_halves ε

/-- Joint continuity of `(τ, σ) ↦ Φ τ σ` for any family of `ℂ`-linear superoperators `Φ τ`
varying continuously pointwise in `τ`. -/
theorem continuous_uncurry_linearMap {ι : Type*} [Finite ι]
    {Φ : ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hΦ : ∀ σ, Continuous fun τ ↦ Φ τ σ) :
    Continuous fun p : ℝ × Matrix ι ι ℂ ↦ Φ p.1 p.2 := by
  classical
  let _ := Fintype.ofFinite ι
  have hexpand : ∀ (τ : ℝ) (σ : Matrix ι ι ℂ),
      Φ τ σ = ∑ a : ι, ∑ b : ι, σ a b • Φ τ (Matrix.single a b (1 : ℂ)) := fun τ σ ↦ by
    have hσ : σ = ∑ a : ι, ∑ b : ι, σ a b • Matrix.single a b (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · simp
      · intro a _ hai
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
      · simp
    conv_lhs => rw [hσ]
    simp only [map_sum, map_smul]
  have hrew : (fun p : ℝ × Matrix ι ι ℂ ↦ Φ p.1 p.2) =
      fun p ↦ ∑ a : ι, ∑ b : ι, p.2 a b • Φ p.1 (Matrix.single a b (1 : ℂ)) := by
    funext ⟨τ, σ⟩; exact hexpand τ σ
  rw [hrew]
  refine continuous_finset_sum_of_continuous Finset.univ _ fun a _ ↦
    continuous_finset_sum_of_continuous Finset.univ _ fun b _ ↦ ?_
  have h1 : Continuous fun p : ℝ × Matrix ι ι ℂ ↦ p.2 a b :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
  have h2 : Continuous fun p : ℝ × Matrix ι ι ℂ ↦ Φ p.1 (Matrix.single a b (1 : ℂ)) :=
    (hΦ (Matrix.single a b (1 : ℂ))).comp continuous_fst
  exact h1.smul h2

/-- Positive semidefiniteness is preserved by interval integration over `[0, t]` (`0 ≤ t`). -/
theorem posSemidef_intervalIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} (hM_cont : Continuous M) {t : ℝ} (ht : 0 ≤ t)
    (hM_psd : ∀ τ ∈ Set.Icc 0 t, (M τ).PosSemidef) :
    (∫ τ in (0 : ℝ)..t, M τ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian]
    let conjCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      ({ toFun := Matrix.conjTranspose
         map_add' := Matrix.conjTranspose_add
         map_smul' := fun r A ↦ by
           simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, conjTranspose_smul,
             Complex.star_def, Complex.conj_ofReal] } :
        Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
    have hcomm := conjCLM.intervalIntegral_comp_comm
      (hM_cont.intervalIntegrable (μ := volume) 0 t)
    change conjCLM (∫ τ in (0 : ℝ)..t, M τ) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    exact (hM_psd τ hτ).isHermitian.eq
  · intro x
    let qx : Matrix ι ι ℂ →L[ℝ] ℂ :=
      ({ toFun := fun A ↦ star x ⬝ᵥ A *ᵥ x
         map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
         map_smul' := fun r A ↦ by
           simp only [RingHom.id_apply, real_smul_eq_ofReal_smul,
             Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.real_smul] } :
        Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hq_re : (star x ⬝ᵥ (∫ τ in (0 : ℝ)..t, M τ) *ᵥ x).re =
        ∫ τ in (0 : ℝ)..t, (star x ⬝ᵥ M τ *ᵥ x).re :=
      ((Complex.reCLM.comp qx).intervalIntegral_comp_comm
        (hM_cont.intervalIntegrable (μ := volume) 0 t)).symm
    have hq_im : (star x ⬝ᵥ (∫ τ in (0 : ℝ)..t, M τ) *ᵥ x).im =
        ∫ τ in (0 : ℝ)..t, (star x ⬝ᵥ M τ *ᵥ x).im :=
      ((Complex.imCLM.comp qx).intervalIntegral_comp_comm
        (hM_cont.intervalIntegrable (μ := volume) 0 t)).symm
    rw [Complex.le_def]
    constructor
    · rw [Complex.zero_re, hq_re]
      refine intervalIntegral.integral_nonneg ht fun τ hτ ↦ ?_
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd τ hτ)).2 x
      exact (Complex.le_def.mp h0).1
    · rw [Complex.zero_im, hq_im]
      symm
      calc ∫ τ in (0 : ℝ)..t, (star x ⬝ᵥ M τ *ᵥ x).im
          = ∫ _τ in (0 : ℝ)..t, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
            rw [Set.uIcc_of_le ht] at hτ
            have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd τ hτ)).2 x
            exact (Complex.le_def.mp h0).2.symm
        _ = 0 := intervalIntegral.integral_zero

/-- Positive semidefiniteness is preserved by convergent infinite series `∑' n, M n`. -/
theorem posSemidef_tsum {ι : Type*} [Finite ι]
    {M : ℕ → Matrix ι ι ℂ} (hsum : Summable M) (hpsd : ∀ n, (M n).PosSemidef) :
    (∑' n, M n).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian]
    let conjCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      ({ toFun := Matrix.conjTranspose
         map_add' := Matrix.conjTranspose_add
         map_smul' := fun r A ↦ by
           simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, conjTranspose_smul,
             Complex.star_def, Complex.conj_ofReal] } :
        Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
    have h := conjCLM.map_tsum hsum
    change conjCLM (∑' n, M n) = _
    rw [h]
    congr 1; funext n
    exact (hpsd n).isHermitian.eq
  · intro x
    let qx : Matrix ι ι ℂ →L[ℝ] ℂ :=
      ({ toFun := fun A ↦ star x ⬝ᵥ A *ᵥ x
         map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
         map_smul' := fun r A ↦ by
           simp only [RingHom.id_apply, real_smul_eq_ofReal_smul,
             Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.real_smul] } :
        Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hq_re : (star x ⬝ᵥ (∑' n, M n) *ᵥ x).re = ∑' n, (star x ⬝ᵥ M n *ᵥ x).re :=
      (Complex.reCLM.comp qx).map_tsum hsum
    have hq_im : (star x ⬝ᵥ (∑' n, M n) *ᵥ x).im = ∑' n, (star x ⬝ᵥ M n *ᵥ x).im :=
      (Complex.imCLM.comp qx).map_tsum hsum
    rw [Complex.le_def]
    constructor
    · rw [Complex.zero_re, hq_re]
      refine tsum_nonneg fun n ↦ ?_
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd n)).2 x
      exact (Complex.le_def.mp h0).1
    · rw [Complex.zero_im, hq_im]
      symm
      have hzero : (fun n ↦ (star x ⬝ᵥ M n *ᵥ x).im) = fun _ ↦ (0 : ℝ) := by
        funext n
        have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd n)).2 x
        exact (Complex.le_def.mp h0).2.symm
      rw [hzero, tsum_zero]

/-- Trace of an interval integral of a continuous matrix curve equals the integral of traces. -/
theorem trace_intervalIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} (hM : Continuous M) (a b : ℝ) :
    (∫ τ in a..b, M τ).trace = ∫ τ in a..b, (M τ).trace := by
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := fun r A ↦ by
         simp only [RingHom.id_apply, real_smul_eq_ofReal_smul,
           Matrix.trace_smul, smul_eq_mul, Complex.real_smul] } :
      Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact (trCLM.intervalIntegral_comp_comm (hM.intervalIntegrable (μ := volume) a b)).symm

/-- Trace of a convergent matrix series equals the series of traces. -/
theorem trace_tsum {ι : Type*} [Fintype ι]
    {M : ℕ → Matrix ι ι ℂ} (hsum : Summable M) :
    (∑' n, M n).trace = ∑' n, (M n).trace := by
  classical
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := fun r A ↦ by
         simp only [RingHom.id_apply, real_smul_eq_ofReal_smul,
           Matrix.trace_smul, smul_eq_mul, Complex.real_smul] } :
      Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact trCLM.map_tsum hsum

end PoissonAndPosSemidef

/-! ### Algorithm 1 Poisson-jump expansion and compiler channel -/

section AvgStep

variable {ι κ : Type*} [Fintype κ]

/-- Weighted single-segment average channel `∑_k w_k Φ_k(τ)` of Algorithm 1. -/
def avgStep (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (w : κ → ℝ) (τ : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ k : κ, (w k : ℂ) • Φ k τ

/-- Evaluation of `avgStep`. -/
@[simp]
theorem avgStep_apply (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (w : κ → ℝ) (τ : ℝ)
    (σ : Matrix ι ι ℂ) :
    avgStep Φ w τ σ = ∑ k : κ, (w k : ℂ) • Φ k τ σ := by
  simp [avgStep]

/-- Joint continuity of `(τ, X) ↦ avgStep Φ w τ X`. -/
private theorem continuous_avgStep_uncurry [Finite ι]
    {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hΦ : ∀ k σ, Continuous fun τ ↦ Φ k τ σ) (w : κ → ℝ) :
    Continuous fun p : ℝ × Matrix ι ι ℂ ↦ avgStep Φ w p.1 p.2 := by
  have hrew : (fun p : ℝ × Matrix ι ι ℂ ↦ avgStep Φ w p.1 p.2) =
      fun p ↦ ∑ k : κ, (w k : ℂ) • Φ k p.1 p.2 := by
    funext ⟨τ, X⟩; simp
  rw [hrew]
  exact continuous_finset_sum_of_continuous Finset.univ _ fun k _ ↦
    (continuous_uncurry_linearMap (hΦ k)).const_smul (w k : ℂ)

end AvgStep

section PoissonExpansion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Induced Schatten `p`-norm of `avgStep Φ w τ` is bounded by any uniform bound `B` on the
components `Φ k τ` (`0 ≤ w k`, `∑ w k = 1`). -/
theorem inducedSchattenNorm_avgStep_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {τ B : ℝ} (hB : 0 ≤ B) (hΦ : ∀ k, inducedSchattenNorm p (Φ k τ) ≤ B) :
    inducedSchattenNorm p (avgStep Φ w τ) ≤ B := by
  rw [inducedSchattenNorm_le_iff p _ hB]
  intro σ
  rw [avgStep_apply]
  calc schattenNorm p (∑ k : κ, (w k : ℂ) • Φ k τ σ)
      ≤ ∑ k : κ, schattenNorm p ((w k : ℂ) • Φ k τ σ) := schattenNorm_sum_le p _ _
    _ = ∑ k : κ, w k * schattenNorm p (Φ k τ σ) := Finset.sum_congr rfl fun k _ ↦ by
          rw [schattenNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg k)]
    _ ≤ ∑ k : κ, w k * (B * schattenNorm p σ) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            ((schattenNorm_apply_le_inducedSchattenNorm p (Φ k τ) σ).trans
              (mul_le_mul_of_nonneg_right (hΦ k) (schattenNorm_nonneg p σ))) (hw_nonneg k)
    _ = (∑ k : κ, w k) * (B * schattenNorm p σ) := (Finset.sum_mul ..).symm
    _ = B * schattenNorm p σ := by rw [hw_sum, one_mul]

/-- The `n`-jump contribution `T_n(t)(σ)` in the uniformized Poisson expansion of Algorithm 1:
* `T_0(t)(σ) = e^{-λ t} avgStep(t)(σ)`
* `T_{n+1}(t)(σ) = ∫_0^t λ e^{-λ(t-τ)} avgStep(t-τ)(T_n(τ)(σ)) dτ`. -/
noncomputable def poissonTerm (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (w : κ → ℝ) (lam : ℝ) : ℕ → ℝ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, t, σ => Real.exp (-lam * t) • avgStep Φ w t σ
  | n + 1, t, σ =>
      ∫ τ in (0 : ℝ)..t,
        (lam * Real.exp (-lam * (t - τ))) • avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)

/-- Zero-jump term of `poissonTerm`. -/
@[simp]
theorem poissonTerm_zero (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (w : κ → ℝ) (lam t : ℝ) (σ : Matrix ι ι ℂ) :
    poissonTerm Φ w lam 0 t σ = Real.exp (-lam * t) • avgStep Φ w t σ := by
  simp [poissonTerm]

/-- Recursive `(n + 1)`-jump step of `poissonTerm`. -/
@[simp]
theorem poissonTerm_succ (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (w : κ → ℝ) (lam : ℝ) (n : ℕ) (t : ℝ) (σ : Matrix ι ι ℂ) :
    poissonTerm Φ w lam (n + 1) t σ =
      ∫ τ in (0 : ℝ)..t,
        (lam * Real.exp (-lam * (t - τ))) • avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) := by
  simp [poissonTerm]

/-- Continuity of `t ↦ poissonTerm Φ w lam n t σ` for every `n : ℕ` and `σ`. -/
theorem continuous_poissonTerm {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hΦ : ∀ k σ, Continuous fun τ ↦ Φ k τ σ) (w : κ → ℝ) (lam : ℝ) (n : ℕ) (σ : Matrix ι ι ℂ) :
    Continuous fun t ↦ poissonTerm Φ w lam n t σ := by
  have havg_joint := continuous_avgStep_uncurry hΦ w
  induction n with
  | zero =>
    change Continuous fun t ↦ Real.exp (-lam * t) • avgStep Φ w t σ
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (havg_joint.comp (continuous_id.prodMk continuous_const))
  | succ n ih =>
    change Continuous fun t ↦ ∫ τ in (0 : ℝ)..t,
      (lam * Real.exp (-lam * (t - τ))) • avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)
    refine continuous_intervalIntegral_param (G := fun t τ ↦
      (lam * Real.exp (-lam * (t - τ))) • avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)) ?_
    have hscalar : Continuous fun p : ℝ × ℝ ↦ lam * Real.exp (-lam * (p.1 - p.2)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd)))
    have hmat : Continuous fun p : ℝ × ℝ ↦ avgStep Φ w (p.1 - p.2) (poissonTerm Φ w lam n p.2 σ) :=
      havg_joint.comp ((continuous_fst.sub continuous_snd).prodMk (ih.comp continuous_snd))
    exact hscalar.smul hmat

/-- Additivity of `poissonTerm Φ w lam n t` in `σ`. -/
theorem poissonTerm_add {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hΦ : ∀ k σ, Continuous fun τ ↦ Φ k τ σ) (w : κ → ℝ) (lam : ℝ) (n : ℕ) (t : ℝ)
    (σ₁ σ₂ : Matrix ι ι ℂ) :
    poissonTerm Φ w lam n t (σ₁ + σ₂) =
      poissonTerm Φ w lam n t σ₁ + poissonTerm Φ w lam n t σ₂ := by
  have havg_joint := continuous_avgStep_uncurry hΦ w
  induction n generalizing t with
  | zero => simp [poissonTerm, map_add, smul_add]
  | succ n ih =>
    simp only [poissonTerm]
    have hrew : (fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
          avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ (σ₁ + σ₂))) =
        fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
            avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ₁) +
          (lam * Real.exp (-lam * (t - τ))) •
            avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ₂) := by
      funext τ; rw [ih τ, map_add, smul_add]
    rw [hrew]
    have hc : ∀ σ, Continuous fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
        avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) := fun σ ↦
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        (havg_joint.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_poissonTerm hΦ w lam n σ)))
    exact intervalIntegral.integral_add ((hc σ₁).intervalIntegrable (μ := volume) 0 t)
      ((hc σ₂).intervalIntegrable (μ := volume) 0 t)

/-- Complex scalar homogeneity of `poissonTerm Φ w lam n t` in `σ`. -/
theorem poissonTerm_smul {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hΦ : ∀ k σ, Continuous fun τ ↦ Φ k τ σ) (w : κ → ℝ) (lam : ℝ) (n : ℕ) (t : ℝ)
    (c : ℂ) (σ : Matrix ι ι ℂ) :
    poissonTerm Φ w lam n t (c • σ) = c • poissonTerm Φ w lam n t σ := by
  have havg_joint := continuous_avgStep_uncurry hΦ w
  induction n generalizing t with
  | zero =>
    simp only [poissonTerm, map_smul, real_smul_eq_ofReal_smul]
    exact smul_comm _ c _
  | succ n ih =>
    simp only [poissonTerm]
    let smulC : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      ({ toFun := fun X ↦ c • X
         map_add' := fun _ _ ↦ smul_add _ _ _
         map_smul' := fun r X ↦ by
           simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, smul_comm c] } :
        Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
    have hc : Continuous fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
        avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        (havg_joint.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_poissonTerm hΦ w lam n σ)))
    have hrew : (fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
          avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ (c • σ))) =
        fun τ ↦ smulC ((lam * Real.exp (-lam * (t - τ))) •
          avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)) := by
      funext τ
      dsimp only [smulC]
      change (lam * Real.exp (-lam * (t - τ))) •
          avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ (c • σ)) =
        c • ((lam * Real.exp (-lam * (t - τ))) •
          avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ))
      rw [ih τ, map_smul, real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul, smul_comm _ c]
    rw [hrew]
    exact smulC.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)

/-- Schatten `p`-norm bound on `poissonTerm Φ w lam n t σ` for `0 ≤ t`, `0 ≤ lam`, and
contractive channels `Φ k τ` (`0 ≤ τ`):
`‖T_n(t)(σ)‖_p ≤ e^{-λ t} ((λ t)^n / n!) ‖σ‖_p`. -/
theorem schattenNorm_poissonTerm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ} {lam : ℝ}
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Φ k τ) ≤ 1)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (σ : Matrix ι ι ℂ) :
    schattenNorm p (poissonTerm Φ w lam n t σ) ≤
      Real.exp (-lam * t) * ((lam * t) ^ n / (n.factorial : ℝ)) * schattenNorm p σ := by
  have havg_joint := continuous_avgStep_uncurry hΦ_cont w
  induction n generalizing t with
  | zero =>
    simp only [poissonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      real_smul_eq_ofReal_smul, schattenNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have havg_le := inducedSchattenNorm_avgStep_le p hw_nonneg hw_sum zero_le_one
      (fun k ↦ hΦ_con k t ht)
    have h1 := (schattenNorm_apply_le_inducedSchattenNorm p (avgStep Φ w t) σ).trans
      (mul_le_mul_of_nonneg_right havg_le (schattenNorm_nonneg p σ))
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  | succ n ih =>
    simp only [poissonTerm]
    have hcont : Continuous fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
        avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        (havg_joint.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_poissonTerm hΦ_cont w lam n σ)))
    have hint := schattenNorm_intervalIntegral_le p hcont ht
    have hrhs_cont : Continuous fun τ ↦
        (Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) * schattenNorm p σ) * τ ^ n :=
      continuous_const.mul (continuous_pow n)
    have hmono : ∫ τ in (0 : ℝ)..t, schattenNorm p ((lam * Real.exp (-lam * (t - τ))) •
          avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)) ≤
        ∫ τ in (0 : ℝ)..t,
          (Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) * schattenNorm p σ) *
            τ ^ n := by
      refine intervalIntegral.integral_mono_on ht
        (((continuous_schattenNorm p).comp hcont).intervalIntegrable (μ := volume) 0 t)
        (hrhs_cont.intervalIntegrable (μ := volume) 0 t) fun τ hτ ↦ ?_
      have hsc_nn : 0 ≤ lam * Real.exp (-lam * (t - τ)) := mul_nonneg hlam (Real.exp_pos _).le
      rw [real_smul_eq_ofReal_smul, schattenNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg hsc_nn]
      have havg_le := inducedSchattenNorm_avgStep_le p hw_nonneg hw_sum zero_le_one
        (fun k ↦ hΦ_con k (t - τ) (sub_nonneg.mpr hτ.2))
      have hstep : schattenNorm p (avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)) ≤
          schattenNorm p (poissonTerm Φ w lam n τ σ) := by
        simpa [one_mul] using
          (schattenNorm_apply_le_inducedSchattenNorm p (avgStep Φ w (t - τ)) _).trans
            (mul_le_mul_of_nonneg_right havg_le (schattenNorm_nonneg p _))
      have hcomb := (mul_le_mul_of_nonneg_left (hstep.trans (ih hτ.1)) hsc_nn)
      refine hcomb.trans_eq ?_
      have hexp : Real.exp (-lam * (t - τ)) * Real.exp (-lam * τ) = Real.exp (-lam * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_pow, pow_succ]
      calc lam * Real.exp (-lam * (t - τ)) *
            (Real.exp (-lam * τ) * (lam ^ n * τ ^ n / (n.factorial : ℝ)) * schattenNorm p σ)
          = (Real.exp (-lam * (t - τ)) * Real.exp (-lam * τ)) *
              (lam ^ n * lam / (n.factorial : ℝ)) * schattenNorm p σ * τ ^ n := by ring
        _ = Real.exp (-lam * t) * (lam ^ n * lam / (n.factorial : ℝ)) *
              schattenNorm p σ * τ ^ n := by
              rw [hexp]
    calc schattenNorm p (∫ τ in (0 : ℝ)..t, (lam * Real.exp (-lam * (t - τ))) •
            avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ))
        ≤ ∫ τ in (0 : ℝ)..t,
            (Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) * schattenNorm p σ) *
              τ ^ n := hint.trans hmono
      _ = (Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) * schattenNorm p σ) *
            ∫ τ in (0 : ℝ)..t, τ ^ n := intervalIntegral.integral_const_mul _ _
      _ = (Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) * schattenNorm p σ) *
            (t ^ (n + 1) / (n + 1 : ℝ)) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      _ = Real.exp (-lam * t) * ((lam * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            schattenNorm p σ := by
            rw [Nat.factorial_succ, mul_pow]
            push_cast
            have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
            have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [h1, h2]

/-- Two-sided norm bound on `poissonTerm Φ w lam n t σ` for ALL `t : ℝ` when `Φ k τ` is
contractive for all `τ : ℝ` (such as `exactChannel`):
`‖T_n(t)(σ)‖_∞ ≤ e^{λ |t|} ((λ |t|)^n / n!) ‖σ‖_∞`. -/
theorem l2OpNorm_poissonTerm_le_all
    {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ} {lam : ℝ}
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΦ_con : ∀ k τ, inducedSchattenNorm ∞ (Φ k τ) ≤ 1)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (n : ℕ) (t : ℝ) (σ : Matrix ι ι ℂ) :
    ‖poissonTerm Φ w lam n t σ‖ ≤
      Real.exp (lam * |t|) * ((lam * |t|) ^ n / (n.factorial : ℝ)) * ‖σ‖ := by
  have havg_joint := continuous_avgStep_uncurry hΦ_cont w
  induction n generalizing t with
  | zero =>
    simp only [poissonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      real_smul_eq_ofReal_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have havg_le := inducedSchattenNorm_avgStep_le ∞ hw_nonneg hw_sum zero_le_one
      (fun k ↦ hΦ_con k t)
    have h1 : ‖avgStep Φ w t σ‖ ≤ ‖σ‖ := by
      have h := (schattenNorm_apply_le_inducedSchattenNorm ∞ (avgStep Φ w t) σ).trans
        (mul_le_mul_of_nonneg_right havg_le (schattenNorm_nonneg ∞ σ))
      simpa [schattenNorm_top_eq_l2OpNorm] using h
    have hexp : Real.exp (-lam * t) ≤ Real.exp (lam * |t|) :=
      Real.exp_le_exp.mpr (by
        have hneg : -t ≤ |t| := neg_le_abs t
        nlinarith)
    exact mul_le_mul hexp h1 (norm_nonneg _) (Real.exp_pos _).le
  | succ n ih =>
    simp only [poissonTerm]
    let f : ℝ → Matrix ι ι ℂ := fun τ ↦
      (lam * Real.exp (-lam * (t - τ))) • avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)
    have hf_cont : Continuous f :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        (havg_joint.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_poissonTerm hΦ_cont w lam n σ)))
    have hpt : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        ‖f τ‖ ≤
          (Real.exp (lam * |t|) * (lam ^ (n + 1) / (n.factorial : ℝ)) * ‖σ‖) * |τ| ^ n := by
      intro τ hτ
      have hsc_nn : 0 ≤ lam * Real.exp (-lam * (t - τ)) := mul_nonneg hlam (Real.exp_pos _).le
      dsimp only [f]
      rw [real_smul_eq_ofReal_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsc_nn]
      have havg_le := inducedSchattenNorm_avgStep_le ∞ hw_nonneg hw_sum zero_le_one
        (fun k ↦ hΦ_con k (t - τ))
      have hstep : ‖avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)‖ ≤
          ‖poissonTerm Φ w lam n τ σ‖ := by
        have h := (schattenNorm_apply_le_inducedSchattenNorm ∞ (avgStep Φ w (t - τ))
            (poissonTerm Φ w lam n τ σ)).trans
          (mul_le_mul_of_nonneg_right havg_le (schattenNorm_nonneg ∞ (poissonTerm Φ w lam n τ σ)))
        simpa [schattenNorm_top_eq_l2OpNorm] using h
      have hsum_abs : |t - τ| + |τ| = |t| := by
        rcases le_total 0 t with ht | ht
        · rw [Set.uIcc_of_le ht] at hτ
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg hτ.1, abs_of_nonneg ht]; ring
        · rw [Set.uIcc_of_ge ht] at hτ
          rw [abs_of_nonpos (sub_nonpos.mpr hτ.1), abs_of_nonpos hτ.2, abs_of_nonpos ht]; ring
      have hexp : Real.exp (-lam * (t - τ)) * Real.exp (lam * |τ|) ≤ Real.exp (lam * |t|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(t - τ) ≤ |t - τ| := neg_le_abs (t - τ)
        nlinarith
      have hcomb := mul_le_mul_of_nonneg_left (hstep.trans (ih τ)) hsc_nn
      calc lam * Real.exp (-lam * (t - τ)) * ‖avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ)‖
          ≤ lam * Real.exp (-lam * (t - τ)) *
              (Real.exp (lam * |τ|) * ((lam * |τ|) ^ n / (n.factorial : ℝ)) * ‖σ‖) := hcomb
        _ = (Real.exp (-lam * (t - τ)) * Real.exp (lam * |τ|)) *
              (lam ^ (n + 1) / (n.factorial : ℝ) * ‖σ‖ * |τ| ^ n) := by
              rw [mul_pow, pow_succ]; ring
        _ ≤ Real.exp (lam * |t|) * (lam ^ (n + 1) / (n.factorial : ℝ) * ‖σ‖ * |τ| ^ n) :=
              mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (Real.exp (lam * |t|) * (lam ^ (n + 1) / (n.factorial : ℝ)) * ‖σ‖) * |τ| ^ n := by
              ring
    let C0 : ℝ := Real.exp (lam * |t|) * (lam ^ (n + 1) / (n.factorial : ℝ)) * ‖σ‖
    have hfin_eq : C0 * (|t| ^ (n + 1) / (n + 1 : ℝ)) =
        Real.exp (lam * |t|) * ((lam * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖σ‖ := by
      dsimp only [C0]
      rw [Nat.factorial_succ, mul_pow]
      push_cast
      have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
    rcases le_total 0 t with ht | ht
    · have hint := schattenNorm_intervalIntegral_le ∞ hf_cont ht
      simp only [schattenNorm_top_eq_l2OpNorm] at hint
      have hmono : ∫ τ in (0 : ℝ)..t, ‖f τ‖ ≤ ∫ τ in (0 : ℝ)..t, C0 * τ ^ n := by
        refine intervalIntegral.integral_mono_on ht
          (hf_cont.norm.intervalIntegrable (μ := volume) 0 t)
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 t)
          fun τ hτ ↦ ?_
        have hτ' : τ ∈ Set.uIcc (0 : ℝ) t := by rwa [Set.uIcc_of_le ht]
        simpa [C0, abs_of_nonneg hτ.1] using hpt τ hτ'
      calc ‖∫ τ in (0 : ℝ)..t, f τ‖
          ≤ ∫ τ in (0 : ℝ)..t, C0 * τ ^ n := hint.trans hmono
        _ = C0 * ∫ τ in (0 : ℝ)..t, τ ^ n := intervalIntegral.integral_const_mul _ _
        _ = C0 * (|t| ^ (n + 1) / (n + 1 : ℝ)) := by
              rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, abs_of_nonneg ht]
        _ = Real.exp (lam * |t|) * ((lam * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖σ‖ :=
              hfin_eq
    · have hneg_t : 0 ≤ -t := neg_nonneg.mpr ht
      have hchg : ∫ τ in (0 : ℝ)..t, f τ = -(∫ u in (0 : ℝ)..(-t), f (-u)) := by
        rw [intervalIntegral.integral_symm t 0]
        congr 1
        simp [intervalIntegral.integral_comp_neg]
      rw [hchg, norm_neg]
      have hf_neg : Continuous fun u : ℝ ↦ f (-u) := hf_cont.comp continuous_neg
      have hint := schattenNorm_intervalIntegral_le ∞ hf_neg hneg_t
      simp only [schattenNorm_top_eq_l2OpNorm] at hint
      have hmono : ∫ u in (0 : ℝ)..(-t), ‖f (-u)‖ ≤ ∫ u in (0 : ℝ)..(-t), C0 * u ^ n := by
        refine intervalIntegral.integral_mono_on hneg_t
          (hf_neg.norm.intervalIntegrable (μ := volume) 0 (-t))
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 (-t))
          fun u hu ↦ ?_
        have hmem : -u ∈ Set.uIcc (0 : ℝ) t := by
          rw [Set.uIcc_of_ge ht]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
        simpa [C0, abs_neg, abs_of_nonneg hu.1] using hpt (-u) hmem
      calc ‖∫ u in (0 : ℝ)..(-t), f (-u)‖
          ≤ ∫ u in (0 : ℝ)..(-t), C0 * u ^ n := hint.trans hmono
        _ = C0 * ∫ u in (0 : ℝ)..(-t), u ^ n := intervalIntegral.integral_const_mul _ _
        _ = C0 * (|t| ^ (n + 1) / (n + 1 : ℝ)) := by
              rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, abs_of_nonpos ht]
        _ = Real.exp (lam * |t|) * ((lam * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖σ‖ :=
              hfin_eq

/-- Summability of `n ↦ poissonTerm Φ w lam n t σ` for `0 ≤ t`, `0 ≤ lam`, and contractive `Φ`. -/
theorem summable_poissonTerm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ} {lam : ℝ}
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Φ k τ) ≤ 1)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (σ : Matrix ι ι ℂ) :
    Summable fun n ↦ poissonTerm Φ w lam n t σ := by
  have hsum_g : Summable fun n : ℕ ↦
      Real.exp (-lam * t) * ((lam * t) ^ n / (n.factorial : ℝ)) * schattenNorm p σ := by
    have h := ((hasSum_poisson_weight (lam * t)).mul_right (schattenNorm p σ)).summable
    simpa only [neg_mul] using h
  refine Summable.of_norm_bounded hsum_g fun n ↦ ?_
  exact (l2OpNorm_le_schattenNorm p _).trans
    (schattenNorm_poissonTerm_le p hΦ_cont hΦ_con hw_nonneg hw_sum hlam n ht σ)

/-- Algorithm 1 expected compiler channel applied to `σ`: `∑' n, poissonTerm Φ w lam n t σ`. -/
noncomputable def compilerChannelApply (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (w : κ → ℝ) (lam t : ℝ) (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑' n, poissonTerm Φ w lam n t σ

/-- Series expansion of `compilerChannelApply`. -/
theorem compilerChannelApply_eq_tsum (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
    (w : κ → ℝ) (lam t : ℝ) (σ : Matrix ι ι ℂ) :
    compilerChannelApply Φ w lam t σ = ∑' n, poissonTerm Φ w lam n t σ := by
  simp [compilerChannelApply]

/-- Algorithm 1 expected compiler channel as a `ℂ`-linear superoperator on `Matrix ι ι ℂ`
for `0 ≤ t`, `0 ≤ lam`, and continuous `p`-contractive segment implementations `Φ`. -/
noncomputable def compilerChannel (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (w : κ → ℝ) (lam t : ℝ)
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Φ k τ) ≤ 1)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun σ := compilerChannelApply Φ w lam t σ
  map_add' σ₁ σ₂ := by
    unfold compilerChannelApply
    have h1 := summable_poissonTerm p hΦ_cont hΦ_con hw_nonneg hw_sum hlam ht σ₁
    have h2 := summable_poissonTerm p hΦ_cont hΦ_con hw_nonneg hw_sum hlam ht σ₂
    simp_rw [poissonTerm_add hΦ_cont w lam _ t σ₁ σ₂]
    exact h1.tsum_add h2
  map_smul' c σ := by
    unfold compilerChannelApply
    have h1 := summable_poissonTerm p hΦ_cont hΦ_con hw_nonneg hw_sum hlam ht σ
    simp only [RingHom.id_apply]
    simp_rw [poissonTerm_smul hΦ_cont w lam _ t c σ]
    let smulC : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      ({ toFun := fun X ↦ c • X
         map_add' := fun _ _ ↦ smul_add _ _ _
         map_smul' := fun r X ↦ by
           simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, smul_comm c] } :
        Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
    exact (smulC.map_tsum h1).symm

/-- Evaluation of `compilerChannel`. -/
@[simp]
theorem compilerChannel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) (w : κ → ℝ) (lam t : ℝ)
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Φ k τ) ≤ 1)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : Matrix ι ι ℂ) :
    compilerChannel p Φ w lam t hΦ_cont hΦ_con hw_nonneg hw_sum hlam ht σ =
      compilerChannelApply Φ w lam t σ := by
  simp [compilerChannel]

/-- **Density-matrix preservation of `compilerChannelApply`**: if each elementary segment channel
`Φ k τ` (`0 ≤ τ`) preserves `IsDensityMatrix` (and is continuous and contractive in Schatten
`1`-norm), then Algorithm 1's expected channel preserves `IsDensityMatrix` for all `0 ≤ lam, t`. -/
theorem isDensityMatrix_compilerChannelApply
    {Φ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ} {lam t : ℝ}
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm 1 (Φ k τ) ≤ 1)
    (hΦ_dm : ∀ k τ, 0 ≤ τ → ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (Φ k τ ρ))
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (compilerChannelApply Φ w lam t σ) := by
  have hpsd_zero_of_trace : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 0 → ρ = 0 := by
    intro ρ hρ htr
    have hdiag : ∀ i, ρ i i = 0 := by
      have hre_nn : ∀ i, 0 ≤ (ρ i i).re := fun i ↦ by
        have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single i 1)
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using (Complex.le_def.mp h0).1
      have him_0 : ∀ i, (ρ i i).im = 0 := fun i ↦ by
        have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single i 1)
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using (Complex.le_def.mp h0).2.symm
      have hsum_re : ∑ i : ι, (ρ i i).re = 0 := by
        have hre := congrArg Complex.re htr
        simpa [Matrix.trace, Matrix.diag_apply] using hre
      intro i
      exact Complex.ext
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hre_nn j).mp hsum_re i (Finset.mem_univ i))
        (him_0 i)
    ext i j
    have h0 : star (Pi.single j (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single j 1 = 0 := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdiag j
    have hi := congrFun ((Matrix.PosSemidef.dotProduct_mulVec_zero_iff hρ).mp h0) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hpsd_trace_pos : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace ≠ 0 →
      0 < ρ.trace.re ∧ (ρ.trace.re : ℂ) = ρ.trace := by
    intro ρ hρ htr
    have hre_nn : ∀ i, 0 ≤ (ρ i i).re := fun i ↦ by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using (Complex.le_def.mp h0).1
    have him_0 : ∀ i, (ρ i i).im = 0 := fun i ↦ by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using (Complex.le_def.mp h0).2.symm
    have htr_im : ρ.trace.im = 0 := by simp [Matrix.trace, Matrix.diag_apply, him_0]
    have htr_re_nn : 0 ≤ ρ.trace.re := by
      simpa [Matrix.trace, Matrix.diag_apply] using Finset.sum_nonneg fun i _ ↦ hre_nn i
    exact ⟨lt_of_le_of_ne htr_re_nn (Ne.symm fun h ↦ htr (Complex.ext h htr_im)),
      Complex.ext rfl htr_im.symm⟩
  have hΦ_psd_tr : ∀ k τ, 0 ≤ τ → ∀ ρ, ρ.PosSemidef →
      (Φ k τ ρ).PosSemidef ∧ (Φ k τ ρ).trace = ρ.trace := by
    intro k τ hτ ρ hρ
    by_cases htr : ρ.trace = 0
    · rw [hpsd_zero_of_trace ρ hρ htr, map_zero]
      exact ⟨Matrix.PosSemidef.zero, rfl⟩
    · obtain ⟨htr_pos, htr_eq⟩ := hpsd_trace_pos ρ hρ htr
      let ρ' : Matrix ι ι ℂ := ((ρ.trace.re)⁻¹ : ℝ) • ρ
      have hρ'_dm : IsDensityMatrix ρ' := by
        refine ⟨hρ.smul (inv_nonneg.mpr htr_pos.le), ?_⟩
        dsimp only [ρ']
        rw [real_smul_eq_ofReal_smul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_inv]
        calc ((ρ.trace.re : ℂ)⁻¹) * ρ.trace
            = ((ρ.trace.re : ℂ)⁻¹) * (ρ.trace.re : ℂ) := by rw [htr_eq]
          _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr htr_pos.ne')
      have hdm := hΦ_dm k τ hτ ρ' hρ'_dm
      have hback : ρ = ρ.trace.re • ρ' := by
        dsimp only [ρ']
        rw [smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]
      constructor
      · rw [hback, real_smul_eq_ofReal_smul, map_smul, ← real_smul_eq_ofReal_smul]
        exact hdm.posSemidef.smul htr_pos.le
      · conv_lhs => rw [hback]
        rw [real_smul_eq_ofReal_smul, map_smul, Matrix.trace_smul, hdm.trace_eq_one,
          smul_eq_mul, mul_one, htr_eq]
  have havg_psd : ∀ τ, 0 ≤ τ → ∀ ρ, ρ.PosSemidef → (avgStep Φ w τ ρ).PosSemidef := by
    intro τ hτ ρ hρ
    rw [avgStep_apply]
    classical
    induction (Finset.univ : Finset κ) using Finset.induction with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      refine Matrix.PosSemidef.add ?_ ih
      rw [← real_smul_eq_ofReal_smul]
      exact (hΦ_psd_tr k τ hτ ρ hρ).1.smul (hw_nonneg k)
  have havg_tr : ∀ τ, 0 ≤ τ → ∀ ρ, ρ.PosSemidef → (avgStep Φ w τ ρ).trace = ρ.trace := by
    intro τ hτ ρ hρ
    rw [avgStep_apply, Matrix.trace_sum]
    calc ∑ k : κ, ((w k : ℂ) • Φ k τ ρ).trace
        = ∑ k : κ, (w k : ℂ) * ρ.trace := Finset.sum_congr rfl fun k _ ↦ by
            rw [Matrix.trace_smul, smul_eq_mul, (hΦ_psd_tr k τ hτ ρ hρ).2]
      _ = (∑ k : κ, (w k : ℂ)) * ρ.trace := (Finset.sum_mul ..).symm
      _ = ρ.trace := by
            have hsumC : ∑ k : κ, (w k : ℂ) = 1 := by exact_mod_cast hw_sum
            rw [hsumC, one_mul]
  have havg_joint := continuous_avgStep_uncurry hΦ_cont w
  have hterm : ∀ n (s : ℝ), 0 ≤ s →
      (poissonTerm Φ w lam n s σ).PosSemidef ∧
        (poissonTerm Φ w lam n s σ).trace =
          ((Real.exp (-lam * s) * ((lam * s) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [poissonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      refine ⟨(havg_psd s hs σ hσ.posSemidef).smul (Real.exp_pos _).le, ?_⟩
      rw [real_smul_eq_ofReal_smul, Matrix.trace_smul, havg_tr s hs σ hσ.posSemidef,
        hσ.trace_eq_one, smul_eq_mul, mul_one]
    | succ n ih =>
      intro s hs
      simp only [poissonTerm]
      have hc : Continuous fun τ ↦ (lam * Real.exp (-lam * (s - τ))) •
          avgStep Φ w (s - τ) (poissonTerm Φ w lam n τ σ) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).smul
          (havg_joint.comp ((continuous_const.sub continuous_id).prodMk
            (continuous_poissonTerm hΦ_cont w lam n σ)))
      constructor
      · refine posSemidef_intervalIntegral hc hs fun τ hτ ↦ ?_
        exact (havg_psd (s - τ) (sub_nonneg.mpr hτ.2) _ (ih τ hτ.1).1).smul
          (mul_nonneg hlam (Real.exp_pos _).le)
      · rw [trace_intervalIntegral hc 0 s]
        let c : ℝ := Real.exp (-lam * s) * (lam ^ (n + 1) / (n.factorial : ℝ))
        have hcongr : ∫ τ in (0 : ℝ)..s, ((lam * Real.exp (-lam * (s - τ))) •
              avgStep Φ w (s - τ) (poissonTerm Φ w lam n τ σ)).trace =
            ∫ τ in (0 : ℝ)..s, ((c * τ ^ n : ℝ) : ℂ) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le hs] at hτ
          rw [real_smul_eq_ofReal_smul, Matrix.trace_smul,
            havg_tr (s - τ) (sub_nonneg.mpr hτ.2) _ (ih τ hτ.1).1, (ih τ hτ.1).2, smul_eq_mul,
            ← Complex.ofReal_mul]
          congr 1
          have hexp : Real.exp (-lam * (s - τ)) * Real.exp (-lam * τ) = Real.exp (-lam * s) := by
            rw [← Real.exp_add]; congr 1; ring
          dsimp only [c]
          rw [mul_pow, pow_succ]
          calc lam * Real.exp (-lam * (s - τ)) *
                (Real.exp (-lam * τ) * (lam ^ n * τ ^ n / (n.factorial : ℝ)))
              = (Real.exp (-lam * (s - τ)) * Real.exp (-lam * τ)) *
                  (lam ^ n * lam / (n.factorial : ℝ) * τ ^ n) := by ring
            _ = Real.exp (-lam * s) * (lam ^ n * lam / (n.factorial : ℝ)) * τ ^ n := by
                  rw [hexp]; ring
        rw [hcongr]
        have hc_real : Continuous fun τ : ℝ ↦ c * τ ^ n := continuous_const.mul (continuous_pow n)
        have hcoe : (∫ τ in (0 : ℝ)..s, Complex.ofRealCLM (c * τ ^ n)) =
            Complex.ofRealCLM (∫ τ in (0 : ℝ)..s, c * τ ^ n) :=
          Complex.ofRealCLM.intervalIntegral_comp_comm
            (hc_real.intervalIntegrable (μ := volume) 0 s)
        change ∫ τ in (0 : ℝ)..s, Complex.ofRealCLM (c * τ ^ n) = _
        rw [hcoe]
        change ((∫ τ in (0 : ℝ)..s, c * τ ^ n : ℝ) : ℂ) = _
        congr 1
        dsimp only [c]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ, mul_pow]
        push_cast
        have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
        have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1, h2]
  have hsum := summable_poissonTerm 1 hΦ_cont hΦ_con hw_nonneg hw_sum hlam ht σ
  refine ⟨posSemidef_tsum hsum fun n ↦ (hterm n t ht).1, ?_⟩
  unfold compilerChannelApply
  rw [trace_tsum hsum]
  simp_rw [(hterm _ t ht).2]
  have hhas : HasSum (fun n : ℕ ↦
      ((Real.exp (-lam * t) * ((lam * t) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ)) 1 := by
    have h := Complex.ofRealCLM.hasSum (hasSum_poisson_weight (lam * t))
    simpa only [neg_mul, Complex.ofRealCLM_apply, Complex.ofReal_one] using h
  exact hhas.tsum_eq

end PoissonExpansion

end Papers.arxiv_2411_06485
