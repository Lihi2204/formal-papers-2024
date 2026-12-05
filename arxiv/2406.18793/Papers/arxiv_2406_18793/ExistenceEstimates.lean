module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.ExistenceStepC

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step C Grönwall Estimates and Uniform Rothe Scheme Bounds (`arXiv:2406.18793`)

Uniform weighted `L²` estimates for `rotheW` at all steps `k ≥ 3` via `step_inhom_gronwall_bound`
and combined uniform `H³` bounds on `rotheU`, `rotheD`, and `rotheW` for the semi-implicit Rothe
scheme, verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section StepCFinal
variable {α₀ β₀ γ χ T Mγ ML Mη : ℝ} {α β : ℝ → ℝ}

private lemma secondDiff_reparam_bound {S M τ : ℝ} {N k : ℕ} (hS : 0 < S) (hN : 0 < N)
    (hk3 : 3 ≤ k) (hkN : k ≤ N) (hτ : τ = S / N) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 S))
    (hM : ∀ r ∈ Icc 0 S, |iteratedDerivWithin 2 f (Icc 0 S) r| ≤ M) :
    |(f (gridTime S N k) - 2 * f (gridTime S N (k - 1)) + f (gridTime S N (k - 2))) /
      τ ^ 2| ≤ M := by
  subst hτ
  have hτ_pos : 0 < S / N := div_pos hS (Nat.cast_pos.2 hN)
  have hsk := gridTime_eq_mul hS.le hN hkN
  have hskm := gridTime_eq_mul hS.le hN (by omega : k - 1 ≤ N)
  have hskmm := gridTime_eq_mul hS.le hN (by omega : k - 2 ≤ N)
  have hadd1 : gridTime S N (k - 2) + S / N = gridTime S N (k - 1) := by
    rw [hskm, hskmm, show (k - 1 : ℕ) = (k - 2) + 1 by omega]; push_cast; ring
  have hadd2 : gridTime S N (k - 2) + 2 * (S / N) = gridTime S N k := by
    rw [hsk, hskmm, show k = (k - 2) + 2 by omega]; push_cast; ring
  rw [← hadd1, ← hadd2]
  exact abs_secondDiff_le_of_contDiffOn hS hτ_pos (gridTime_mem hS.le N (k - 2))
    (hadd2.symm ▸ gridTime_mem hS.le N k) hf hM

private lemma sqrt_l2SqNorm_prod_le {C : ℝ} {f g : ℝ → ℂ} (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hpt : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ C * ‖g x‖) :
    √(l2SqNorm f) ≤ C * √(l2SqNorm g) := by
  have hl2 : l2SqNorm f ≤ C ^ 2 * l2SqNorm g := by
    rw [l2SqNorm_apply, l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hf.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (((hg.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul _)
      fun x hx ↦ (pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2).trans_eq (by ring)
  calc √(l2SqNorm f) ≤ √(C ^ 2 * l2SqNorm g) := Real.sqrt_le_sqrt hl2
    _ = C * √(l2SqNorm g) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

private lemma sqrt_l2SqNorm_eta_sq_mul_le {η Mη MD MU : ℝ} {D U : ℝ → ℂ}
    (hMη : 0 ≤ Mη) (hMD : 0 ≤ MD) (hMU : 0 ≤ MU)
    (hD : ContinuousOn D (Icc 0 1)) (hU : ContinuousOn U (Icc 0 1))
    (hη : |η| ≤ Mη) (hD_bd : ∀ x ∈ Icc 0 1, ‖D x‖ ≤ MD)
    (hU_bd : ∀ x ∈ Icc 0 1, ‖U x‖ ≤ MU) :
    √(l2SqNorm (fun x ↦ (η : ℂ) * ((‖D x‖ ^ 2 : ℝ) : ℂ) * U x)) ≤
      Mη * MU * MD * √(l2SqNorm D) := by
  refine sqrt_l2SqNorm_prod_le (by positivity)
    (((continuousOn_const (c := (η : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hD.norm.pow 2))).mul hU)
    hD fun x hx ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖D x‖)), sq]
  calc |η| * (‖D x‖ * ‖D x‖) * ‖U x‖
      ≤ Mη * (MD * ‖D x‖) * MU :=
        mul_le_mul (mul_le_mul hη (mul_le_mul_of_nonneg_right (hD_bd x hx) (norm_nonneg _))
          (by positivity) hMη) (hU_bd x hx) (norm_nonneg _) (by positivity)
    _ = Mη * MU * MD * ‖D x‖ := by ring

theorem rotheW_stepC_bounds (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hMη0 : 0 ≤ Mη)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hγ_d : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamGamma α β γ T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mγ)
    (hη_d : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamEta α β T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mη)
    (hL_d : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamL α β T x) (Icc 0 (reparamHorizon α β T)) s| ≤ ML)
    (hγ_d2 : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |iteratedDerivWithin 2 (reparamGamma α β γ T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mγ)
    (hη_d2 : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |iteratedDerivWithin 2 (reparamEta α β T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mη)
    (hL_d2 : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |iteratedDerivWithin 2 (reparamL α β T x) (Icc 0 (reparamHorizon α β T)) s| ≤ ML)
    {M₀ C_U C_B C_D3 C_W2 : ℝ} (hM₀ : 0 ≤ M₀) (hCU1 : 1 ≤ C_U) (hCB0 : 0 ≤ C_B)
    (hCD3 : 1 ≤ C_D3) (hCW2 : 0 ≤ C_W2) :
    ∃ (N₁ : ℕ) (C_W : ℝ), 2 ≤ N₁ ∧ 0 ≤ C_W ∧ ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ), N₁ ≤ N →
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 →
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ m ≤ N, (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀)) →
      (∀ m ≤ N, √(l2SqNorm (rotheD α β γ χ T u₀ N m)) ≤ C_B * B₀) →
      (∑ j ∈ Finset.Icc 1 N,
        (reparamHorizon α β T / N) * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)) ≤
        C_B ^ 2 * B₀ ^ 2) →
      (∀ k, 1 ≤ k → k ≤ N →
        √(l2SqNorm (iteratedDeriv 2 (rotheD α β γ χ T u₀ N k))) ≤
          C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N k))) ∧
        √(l2SqNorm (iteratedDeriv 3 (rotheD α β γ χ T u₀ N k))) ≤
          C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N k))) ∧
        √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N k))) ≤
          C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N k)))) →
      (√(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N 1)) ≤ C_W2 * B₀ ∧
        √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N 2)) ≤ C_W2 * B₀) →
      ∀ k, 1 ≤ k → k ≤ N →
        √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N k)) ≤ C_W * B₀ ∧
        √(l2SqNorm (rotheW α β γ χ T u₀ N k)) ≤ C_W * B₀ := by
  let S := reparamHorizon α β T
  have hS := reparamHorizon_pos hT hw hα hβ
  let K := rotheThreshold χ Mγ ML
  have hK := rotheThreshold_pos hχ Mγ ML
  let e1 := √(Real.exp 1)
  let b_W := e1 * (2 * Mγ * C_D3 + 2 * Mη * (C_U * M₀) ^ 2)
  let c_r0 := e1 * (2 * Mγ * C_D3 + Mγ * C_U + ML * C_U + 2 * Mη * (C_U * M₀) ^ 2 * C_B +
    4 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B + Mη * (C_U * M₀) ^ 2 * C_U +
    6 * Mη * C_U * M₀ ^ 2 * C_B ^ 2)
  let c_r1 := e1 * (2 * ML + 5 * Mη * C_U * M₀ ^ 2 * C_B)
  let c_r2 := e1 * (Mη * C_U * M₀ ^ 2 * C_B)
  have hbW_nn : 0 ≤ b_W := by dsimp [b_W]; positivity
  have hcr0_nn : 0 ≤ c_r0 := by dsimp [c_r0]; positivity
  have hcr1_nn : 0 ≤ c_r1 := by dsimp [c_r1]; positivity
  have hcr2_nn : 0 ≤ c_r2 := by dsimp [c_r2]; positivity
  obtain ⟨Nt, hNt⟩ := exists_nat_gt (2 * S * (K + b_W))
  let N₁ := max 2 Nt
  let C_W := Real.exp (2 * S * (K + b_W)) *
    (C_W2 + 2 * (S * c_r0 + (c_r1 + c_r2) * √S * C_B))
  have hCW_nn : 0 ≤ C_W := by dsimp [C_W]; positivity
  refine ⟨N₁, C_W, le_max_left _ _, hCW_nn,
    fun N u₀ B₀ hNN1 hsmall hu₀ hc0 hc1 hB₀ hBM hU_bd hD_l2 hD_sum hD3_bd hW12 k hk1 hkN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 Nt).trans hNN1
  have hN : 0 < N := by omega
  have hN_gt : 2 * S * (K + b_W) < (N : ℝ) :=
    hNt.trans_le (Nat.cast_le.2 ((le_max_right 2 Nt).trans hNN1))
  let τ := S / N
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hτ_ab : τ * (K + b_W) ≤ 1 / 2 := by
    have hmul : S * (K + b_W) ≤ (1 / 2) * N := by linarith
    calc τ * (K + b_W) = (S * (K + b_W)) / N := by dsimp [τ]; ring
      _ ≤ ((1 / 2) * N) / N := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg N)
      _ = 1 / 2 := by field_simp [Nat.cast_ne_zero.2 hN.ne']
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hbd s hs).1, (hbd s hs).2.2⟩
  let dD : ℕ → ℝ := fun i ↦ √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N i)))
  have hdD_nn : ∀ i, 0 ≤ dD i := fun _ ↦ Real.sqrt_nonneg _
  have hdD_sum : ∑ i ∈ Finset.Icc 1 N, τ * dD i ≤ √S * C_B * B₀ := by
    have hcs := sum_tau_sqrt_le hτ.le (fun j ↦ l2SqNorm_nonneg (deriv (rotheD α β γ χ T u₀ N j))) N
    have hNT : (N : ℝ) * τ = S := mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')
    rw [hNT] at hcs
    have hrt : √(∑ j ∈ Finset.Icc 1 N, τ * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j))) ≤
        C_B * B₀ :=
      (Real.sqrt_le_sqrt hD_sum).trans_eq
        (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hCB0 hB₀)])
    exact hcs.trans ((mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg S)).trans_eq (by ring))
  let y : ℕ → ℝ := fun m ↦ √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N (m + 2)))
  let r : ℕ → ℝ := fun j ↦ c_r0 * B₀ + c_r1 * dD (j + 1) + c_r2 * dD j
  have hW_step : ∀ j ∈ Finset.Icc 1 (N - 2),
      (1 - τ * K) * y j ≤ (1 + τ * b_W) * y (j - 1) + τ * r j := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hjN2 : j ≤ N - 2 := (Finset.mem_Icc.1 hj).2
    let p := j + 2
    have hp3 : 3 ≤ p := by omega
    have hpN : p ≤ N := by omega
    have hsol := rotheW_ge_three_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd_UL
      hsmall hp3
    dsimp only at hsol
    let sk := gridTime S N p; let skm := gridTime S N (p - 1); let skmm := gridTime S N (p - 2)
    let γk := reparamGamma α β γ T sk; let γkm := reparamGamma α β γ T skm
    let γkmm := reparamGamma α β γ T skmm
    let γ'k := (γk - γkm) / τ; let γ''k := (γk - 2 * γkm + γkmm) / τ ^ 2
    let Lk : ℝ → ℝ := fun x ↦ reparamL α β T x sk
    let Lkm : ℝ → ℝ := fun x ↦ reparamL α β T x skm
    let Lkmm : ℝ → ℝ := fun x ↦ reparamL α β T x skmm
    let L'k : ℝ → ℝ := fun x ↦ (Lk x - Lkm x) / τ
    let L''k : ℝ → ℝ := fun x ↦ (Lk x - 2 * Lkm x + Lkmm x) / τ ^ 2
    let ηk := reparamEta α β T sk; let ηkm := reparamEta α β T skm
    let ηkmm := reparamEta α β T skmm
    let η'k := (ηk - ηkm) / τ; let η''k := (ηk - 2 * ηkm + ηkmm) / τ ^ 2
    let Ukm := rotheU α β γ χ T u₀ N (p - 1); let Ukmm := rotheU α β γ χ T u₀ N (p - 2)
    let Ukmmm := rotheU α β γ χ T u₀ N (p - 3)
    let Dkm := rotheD α β γ χ T u₀ N (p - 1); let Dkmm := rotheD α β γ χ T u₀ N (p - 2)
    let Wkm := rotheW α β γ χ T u₀ N (p - 1)
    let Qk : ℝ → ℝ := fun x ↦ (Dkm x * star (Ukm x) + Ukmm x * star (Dkm x)).re
    let Qkm : ℝ → ℝ := fun x ↦ (Dkmm x * star (Ukmm x) + Ukmmm x * star (Dkmm x)).re
    let Rk : ℝ → ℝ := fun x ↦ 2 * (Wkm x * star (Ukmm x)).re + ‖Dkm x‖ ^ 2 + ‖Dkmm x‖ ^ 2
    let F_W : ℝ → ℂ := fun x ↦
      -2 * (γ'k : ℂ) * iteratedDeriv 2 Dkm x - (γ''k : ℂ) * iteratedDeriv 2 Ukmm x -
      2 * Complex.I * (L'k x : ℂ) * deriv Dkm x - Complex.I * (L''k x : ℂ) * deriv Ukmm x +
      2 * (η'k : ℂ) * ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) * Dkm x +
      2 * (η'k : ℂ) * (Qkm x : ℂ) * Ukmm x +
      (η''k : ℂ) * ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x +
      2 * (ηk : ℂ) * (Qk x : ℂ) * Dkm x + (ηk : ℂ) * (Rk x : ℂ) * Ukmm x
    have hsk_mem := gridTime_mem hS.le N p
    have hskm_mem := gridTime_mem hS.le N (p - 1)
    have hs_diff : |sk - skm| ≤ τ := by
      simpa only [sk, skm, p, show j + 2 - 1 = j + 1 by omega] using
        gridTime_succ_sub_le hS.le N (j + 1)
    have hγ'_bd : |γ'k| ≤ Mγ := by
      have hlip := abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le
        (by norm_num)) hγ_d hskm_mem hsk_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hMγ0)
    have hη'_bd : |η'k| ≤ Mη := by
      have hlip := abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamEta hT.le hw hα hβ).of_le
        (by norm_num)) hη_d hskm_mem hsk_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hMη0)
    have hL'_bd : ∀ x ∈ Icc 0 1, |L'k x| ≤ ML := fun x hx ↦ by
      have hlip := abs_sub_le_of_contDiffOn hS
        ((contDiffOn_reparamL_s hT.le hw hα hβ x).of_le (by norm_num)) (hL_d x hx) hskm_mem hsk_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hML0)
    have hγ''_bd : |γ''k| ≤ Mγ := secondDiff_reparam_bound hS hN hp3 hpN rfl
      ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le (by norm_num)) hγ_d2
    have hη''_bd : |η''k| ≤ Mη := secondDiff_reparam_bound hS hN hp3 hpN rfl
      ((contDiffOn_reparamEta hT.le hw hα hβ).of_le (by norm_num)) hη_d2
    have hL''_bd : ∀ x ∈ Icc 0 1, |L''k x| ≤ ML := fun x hx ↦
      secondDiff_reparam_bound hS hN hp3 hpN rfl (contDiffOn_reparamL_s hT.le hw hα hβ x)
        (hL_d2 x hx)
    have hUkm_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p - 1))
    have hUkmm_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p - 2))
    have hUkmmm_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p - 3))
    have hDkm_reg := c3_reg_of_contDiffOn_Ioo
      (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p - 1))
    have hDkmm_reg := c3_reg_of_contDiffOn_Ioo
      (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p - 2))
    have hWkm_reg := c3_reg_of_contDiffOn_Ioo
      (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p - 1))
    have hLkc := continuousOn_reparamL_x α β T sk
    have hL'c : ContinuousOn L'k (Icc 0 1) :=
      ((continuousOn_reparamL_x α β T sk).sub (continuousOn_reparamL_x α β T skm)).div_const τ
    have hL''c : ContinuousOn L''k (Icc 0 1) :=
      ((((continuousOn_reparamL_x α β T sk).sub ((continuousOn_const (c := (2 : ℝ))).mul
        (continuousOn_reparamL_x α β T skm))).add
        (continuousOn_reparamL_x α β T skmm))).div_const (τ ^ 2)
    have hQkc : ContinuousOn Qk (Icc 0 1) := Complex.reCLM.continuous.comp_continuousOn
      ((hDkm_reg.1.mul hUkm_reg.1.star).add (hUkmm_reg.1.mul hDkm_reg.1.star))
    have hQkmc : ContinuousOn Qkm (Icc 0 1) := Complex.reCLM.continuous.comp_continuousOn
      ((hDkmm_reg.1.mul hUkmm_reg.1.star).add (hUkmmm_reg.1.mul hDkmm_reg.1.star))
    have hRkc : ContinuousOn Rk (Icc 0 1) :=
      (((continuousOn_const (c := (2 : ℝ))).mul (Complex.reCLM.continuous.comp_continuousOn
        (hWkm_reg.1.mul hUkmm_reg.1.star))).add (hDkm_reg.1.norm.pow 2)).add
        (hDkmm_reg.1.norm.pow 2)
    have hc1' : ContinuousOn (fun x ↦ -2 * (γ'k : ℂ) * iteratedDeriv 2 Dkm x) (Icc 0 1) :=
      (continuousOn_const (c := -2 * (γ'k : ℂ))).mul hDkm_reg.2.2.1
    have hc2' : ContinuousOn (fun x ↦ (γ''k : ℂ) * iteratedDeriv 2 Ukmm x) (Icc 0 1) :=
      (continuousOn_const (c := (γ''k : ℂ))).mul hUkmm_reg.2.2.1
    have hc3' : ContinuousOn (fun x ↦ 2 * Complex.I * (L'k x : ℂ) * deriv Dkm x) (Icc 0 1) :=
      ((continuousOn_const (c := 2 * Complex.I)).mul
        (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul hDkm_reg.2.1
    have hc4' : ContinuousOn (fun x ↦ Complex.I * (L''k x : ℂ) * deriv Ukmm x) (Icc 0 1) :=
      ((continuousOn_const (c := Complex.I)).mul
        (Complex.continuous_ofReal.comp_continuousOn hL''c)).mul hUkmm_reg.2.1
    have hc5' : ContinuousOn (fun x ↦ 2 * (η'k : ℂ) * ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) * Dkm x)
        (Icc 0 1) := ((continuousOn_const (c := 2 * (η'k : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hUkmm_reg.1.norm.pow 2))).mul hDkm_reg.1
    have hc6' : ContinuousOn (fun x ↦ 2 * (η'k : ℂ) * (Qkm x : ℂ) * Ukmm x) (Icc 0 1) :=
      ((continuousOn_const (c := 2 * (η'k : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn hQkmc)).mul hUkmm_reg.1
    have hc7' : ContinuousOn (fun x ↦ (η''k : ℂ) * ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x)
        (Icc 0 1) := ((continuousOn_const (c := (η''k : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hUkmmm_reg.1.norm.pow 2))).mul hUkmm_reg.1
    have hc8' : ContinuousOn (fun x ↦ 2 * (ηk : ℂ) * (Qk x : ℂ) * Dkm x) (Icc 0 1) :=
      ((continuousOn_const (c := 2 * (ηk : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn hQkc)).mul hDkm_reg.1
    have hc9' : ContinuousOn (fun x ↦ (ηk : ℂ) * (Rk x : ℂ) * Ukmm x) (Icc 0 1) :=
      ((continuousOn_const (c := (ηk : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn hRkc)).mul hUkmm_reg.1
    have hFc : ContinuousOn F_W (Icc 0 1) :=
      ((((((hc1'.sub hc2').sub hc3').sub hc4').add hc5').add hc6').add hc7').add hc8' |>.add hc9'
    have hremc : ContinuousOn (fun x ↦ (τ : ℂ) * F_W x) (Icc 0 1) :=
      (continuousOn_const (c := (τ : ℂ))).mul hFc
    have hK_step : rotheThreshold χ γk ML ≤ K := by
      dsimp only [K]; rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs γk]
      linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (hbd sk hsk_mem).1 2) hχ.le]
    have hV_c : ContinuousOn (fun x ↦ ηk * ‖Ukm x‖ ^ 2) (Icc 0 1) :=
      (continuousOn_const (c := ηk)).mul (hUkm_reg.1.norm.pow 2)
    have hsplit := rotheStep_split_est (γs := γk) (Ls := Lk)
      (Vs := fun x ↦ ηk * ‖Ukm x‖ ^ 2) (prev := Wkm) (rem := fun x ↦ (τ : ℂ) * F_W x)
      (curr := rotheW α β γ χ T u₀ N p) hχ hτ hLkc hV_c hWkm_reg.1 hremc (hbd sk hsk_mem).2.2
      hsol
    have hy_prev : √(weightedL2SqNorm Real.exp Wkm) = y (j - 1) := by
      simp [y, Wkm, p, show j + 2 - 1 = j - 1 + 2 by omega]
    have hy_curr : √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N p)) = y j := rfl
    have hU_M : ∀ m ≤ N, ∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U * M₀ :=
      fun m hm x hx ↦ ((hU_bd m hm).1 x hx).trans
        (mul_le_mul_of_nonneg_left hBM (zero_le_one.trans hCU1))
    have hWkm_l2 : √(l2SqNorm Wkm) ≤ y (j - 1) := by
      rw [← hy_prev]; exact sqrt_l2SqNorm_le_weighted hWkm_reg.1
    have hDkm_linf : ∀ x ∈ Icc 0 1, ‖Dkm x‖ ≤ C_B * M₀ + dD (j + 1) := fun x hx ↦ by
      have hag := norm_le_sqrt_l2_add_deriv hDkm_reg.1 hDkm_reg.2.1
        (fun z hz ↦ (hDkm_reg.2.2.2.2 z (Ioo_subset_Icc_self hz)).1) hx
      have h1 : √(l2SqNorm Dkm) ≤ C_B * M₀ :=
        (hD_l2 (p - 1) (by omega)).trans (mul_le_mul_of_nonneg_left hBM hCB0)
      have h2 : √(l2SqNorm (deriv Dkm)) = dD (j + 1) := by
        simp [dD, Dkm, p, show j + 2 - 1 = j + 1 by omega]
      linarith only [hag, h1, h2]
    have hDkmm_linf : ∀ x ∈ Icc 0 1, ‖Dkmm x‖ ≤ C_B * M₀ + dD j := fun x hx ↦ by
      have hag := norm_le_sqrt_l2_add_deriv hDkmm_reg.1 hDkmm_reg.2.1
        (fun z hz ↦ (hDkmm_reg.2.2.2.2 z (Ioo_subset_Icc_self hz)).1) hx
      have h1 : √(l2SqNorm Dkmm) ≤ C_B * M₀ :=
        (hD_l2 (p - 2) (by omega)).trans (mul_le_mul_of_nonneg_left hBM hCB0)
      have h2 : √(l2SqNorm (deriv Dkmm)) = dD j := by
        simp [dD, Dkmm, p, show j + 2 - 2 = j by omega]
      linarith only [hag, h1, h2]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have ht1 : √(l2SqNorm (fun x ↦ -2 * (γ'k : ℂ) * iteratedDeriv 2 Dkm x)) ≤
        2 * Mγ * C_D3 * B₀ + (2 * Mγ * C_D3) * y (j - 1) := by
      rw [sqrt_l2SqNorm_const_mul, norm_mul, norm_neg, hn2, Complex.norm_real,
        Real.norm_eq_abs]
      have hle : √(l2SqNorm (iteratedDeriv 2 Dkm)) ≤ C_D3 * (B₀ + y (j - 1)) :=
        (hD3_bd (p - 1) (by omega) (by omega)).1.trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hWkm_l2) (zero_le_one.trans hCD3))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hγ'_bd (by norm_num)) hle
        (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : √(l2SqNorm (fun x ↦ (γ''k : ℂ) * iteratedDeriv 2 Ukmm x)) ≤ Mγ * C_U * B₀ := by
      rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg (zero_le_one.trans hCU1) hB₀)
        hUkmm_reg.2.2.1 (hU_bd (p - 2) (by omega)).2.2
      exact (mul_le_mul hγ''_bd h2 (Real.sqrt_nonneg _) hMγ0).trans_eq (by ring)
    have ht3 : √(l2SqNorm (fun x ↦ 2 * Complex.I * (L'k x : ℂ) * deriv Dkm x)) ≤
        2 * ML * dD (j + 1) := by
      have hw3 : ContinuousOn (fun x ↦ 2 * Complex.I * (L'k x : ℂ)) (Icc 0 1) :=
        (continuousOn_const (c := 2 * Complex.I)).mul
          (Complex.continuous_ofReal.comp_continuousOn hL'c)
      refine (sqrt_l2SqNorm_mul_le (M := 2 * ML) (by positivity) hw3 hDkm_reg.2.1
        fun x hx ↦ ?_).trans ?_
      · rw [norm_mul, norm_mul, hn2, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hL'_bd x hx) (by norm_num)
      · simp [dD, p, show j + 2 - 1 = j + 1 by omega, mul_assoc]
    have ht4 : √(l2SqNorm (fun x ↦ Complex.I * (L''k x : ℂ) * deriv Ukmm x)) ≤
        ML * C_U * B₀ := by
      have hw4 : ContinuousOn (fun x ↦ Complex.I * (L''k x : ℂ)) (Icc 0 1) :=
        (continuousOn_const (c := Complex.I)).mul
          (Complex.continuous_ofReal.comp_continuousOn hL''c)
      have h1 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg (zero_le_one.trans hCU1) hB₀)
        hUkmm_reg.2.1 (hU_bd (p - 2) (by omega)).2.1
      refine (sqrt_l2SqNorm_mul_le (M := ML) hML0 hw4 hUkmm_reg.2.1 fun x hx ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left h1 hML0).trans_eq (by ring))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hL''_bd x hx
    have ht5 : √(l2SqNorm (fun x ↦ 2 * (η'k : ℂ) * ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) * Dkm x)) ≤
        2 * Mη * (C_U * M₀) ^ 2 * C_B * B₀ := by
      have hw5 : ContinuousOn (fun x ↦ 2 * (η'k : ℂ) * ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ)) (Icc 0 1) :=
        (continuousOn_const (c := 2 * (η'k : ℂ))).mul
          (Complex.continuous_ofReal.comp_continuousOn (hUkmm_reg.1.norm.pow 2))
      refine (sqrt_l2SqNorm_mul_le (M := 2 * Mη * (C_U * M₀) ^ 2) (by positivity) hw5 hDkm_reg.1
        fun x hx ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left (hD_l2 (p - 1) (by omega)) (by positivity)).trans_eq (by ring))
      rw [norm_mul, norm_mul, hn2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖Ukmm x‖))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hη'_bd (by norm_num))
        (pow_le_pow_left₀ (norm_nonneg _) (hU_M (p - 2) (by omega) x hx) 2) (sq_nonneg _)
        (by positivity)
    have ht6 : √(l2SqNorm (fun x ↦ 2 * (η'k : ℂ) * (Qkm x : ℂ) * Ukmm x)) ≤
        4 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B * B₀ := by
      refine (sqrt_l2SqNorm_prod_le (C := 4 * Mη * C_U ^ 2 * M₀ ^ 2) (by positivity)
        hc6' hDkmm_reg.1 fun x hx ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left (hD_l2 (p - 2) (by omega)) (by positivity)).trans_eq (by ring))
      have hq : |Qkm x| ≤ 2 * C_U * M₀ * ‖Dkmm x‖ := by
        have h1 : |Qkm x| ≤ (‖Ukmm x‖ + ‖Ukmmm x‖) * ‖Dkmm x‖ := by
          dsimp [Qkm]; refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
          exact le_of_eq (by ring)
        have ha := hU_M (p - 2) (by omega) x hx; have hb := hU_M (p - 3) (by omega) x hx
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [ha, hb]) (norm_nonneg _))
      rw [norm_mul, norm_mul, norm_mul, hn2, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc 2 * |η'k| * |Qkm x| * ‖Ukmm x‖
          ≤ 2 * Mη * (2 * C_U * M₀ * ‖Dkmm x‖) * (C_U * M₀) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hη'_bd (by norm_num)) hq
              (abs_nonneg _) (by positivity)) (hU_M (p - 2) (by omega) x hx)
              (norm_nonneg _) (by positivity)
        _ = 4 * Mη * C_U ^ 2 * M₀ ^ 2 * ‖Dkmm x‖ := by ring
    have ht7 : √(l2SqNorm (fun x ↦ (η''k : ℂ) * ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x)) ≤
        Mη * (C_U * M₀) ^ 2 * C_U * B₀ := by
      have hw7 : ContinuousOn (fun x ↦ (η''k : ℂ) * ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ)) (Icc 0 1) :=
        (continuousOn_const (c := (η''k : ℂ))).mul
          (Complex.continuous_ofReal.comp_continuousOn (hUkmmm_reg.1.norm.pow 2))
      have h0 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg (zero_le_one.trans hCU1) hB₀)
        hUkmm_reg.1 (hU_bd (p - 2) (by omega)).1
      refine (sqrt_l2SqNorm_mul_le (M := Mη * (C_U * M₀) ^ 2) (by positivity) hw7 hUkmm_reg.1
        fun x hx ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring))
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (‖Ukmmm x‖))]
      exact mul_le_mul hη''_bd (pow_le_pow_left₀ (norm_nonneg _)
        (hU_M (p - 3) (by omega) x hx) 2) (sq_nonneg _) hMη0
    have ht8 : √(l2SqNorm (fun x ↦ 2 * (ηk : ℂ) * (Qk x : ℂ) * Dkm x)) ≤
        4 * Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ +
          (4 * Mη * C_U * M₀ ^ 2 * C_B) * dD (j + 1) := by
      have hw8 : ContinuousOn (fun x ↦ 2 * (ηk : ℂ) * (Qk x : ℂ)) (Icc 0 1) :=
        (continuousOn_const (c := 2 * (ηk : ℂ))).mul
          (Complex.continuous_ofReal.comp_continuousOn hQkc)
      have hd_nn : 0 ≤ 4 * Mη * C_U * M₀ * (C_B * M₀ + dD (j + 1)) :=
        mul_nonneg (by positivity) (add_nonneg (mul_nonneg hCB0 hM₀) (hdD_nn (j + 1)))
      have hmul := sqrt_l2SqNorm_mul_le (M := 4 * Mη * C_U * M₀ * (C_B * M₀ + dD (j + 1)))
        hd_nn hw8 hDkm_reg.1 fun x hx ↦ by
        have hq : |Qk x| ≤ 2 * C_U * M₀ * (C_B * M₀ + dD (j + 1)) := by
          have h1 : |Qk x| ≤ (‖Ukm x‖ + ‖Ukmm x‖) * ‖Dkm x‖ := by
            dsimp [Qk]; refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
            exact le_of_eq (by ring)
          have ha := hU_M (p - 1) (by omega) x hx; have hb := hU_M (p - 2) (by omega) x hx
          exact h1.trans (mul_le_mul (by linarith only [ha, hb]) (hDkm_linf x hx)
            (norm_nonneg _) (by positivity))
        rw [norm_mul, norm_mul, hn2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        calc 2 * |ηk| * |Qk x| ≤ 2 * Mη * (2 * C_U * M₀ * (C_B * M₀ + dD (j + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbd sk hsk_mem).2.1 (by norm_num)) hq
                (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hsq_bd := hmul.trans (mul_le_mul_of_nonneg_left (hD_l2 (p - 1) (by omega)) hd_nn)
      have hm_d : 4 * Mη * C_U * M₀ * C_B * B₀ * dD (j + 1) ≤
          4 * Mη * C_U * M₀ ^ 2 * C_B * dD (j + 1) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hBM
          (by positivity : 0 ≤ 4 * Mη * C_U * M₀ * C_B)).trans_eq (by ring)) (hdD_nn (j + 1))
      calc √(l2SqNorm (fun x ↦ 2 * (ηk : ℂ) * (Qk x : ℂ) * Dkm x))
          ≤ 4 * Mη * C_U * M₀ * (C_B * M₀ + dD (j + 1)) * (C_B * B₀) := hsq_bd
        _ = 4 * Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ +
              4 * Mη * C_U * M₀ * C_B * B₀ * dD (j + 1) := by ring
        _ ≤ 4 * Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ +
              (4 * Mη * C_U * M₀ ^ 2 * C_B) * dD (j + 1) := by linarith only [hm_d]
    let t9a : ℝ → ℂ := fun x ↦ (ηk : ℂ) * ((2 * (Wkm x * star (Ukmm x)).re : ℝ) : ℂ) * Ukmm x
    let t9b : ℝ → ℂ := fun x ↦ (ηk : ℂ) * ((‖Dkm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x
    let t9c : ℝ → ℂ := fun x ↦ (ηk : ℂ) * ((‖Dkmm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x
    have ht9_eq : (fun x ↦ (ηk : ℂ) * (Rk x : ℂ) * Ukmm x) = fun x ↦ t9a x + t9b x + t9c x := by
      ext x; dsimp [t9a, t9b, t9c, Rk]; push_cast; ring
    have ht9a_c : ContinuousOn t9a (Icc 0 1) := ((continuousOn_const (c := (ηk : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul
        (Complex.reCLM.continuous.comp_continuousOn (hWkm_reg.1.mul hUkmm_reg.1.star))))).mul
      hUkmm_reg.1
    have ht9b_c : ContinuousOn t9b (Icc 0 1) := ((continuousOn_const (c := (ηk : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hDkm_reg.1.norm.pow 2))).mul hUkmm_reg.1
    have ht9c_c : ContinuousOn t9c (Icc 0 1) := ((continuousOn_const (c := (ηk : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hDkmm_reg.1.norm.pow 2))).mul hUkmm_reg.1
    have ht9a : √(l2SqNorm t9a) ≤ 2 * Mη * (C_U * M₀) ^ 2 * y (j - 1) := by
      refine (sqrt_l2SqNorm_prod_le (C := 2 * Mη * (C_U * M₀) ^ 2) (by positivity)
        ht9a_c hWkm_reg.1 fun x hx ↦ ?_).trans
        (mul_le_mul_of_nonneg_left hWkm_l2 (by positivity))
      have hre : |2 * (Wkm x * star (Ukmm x)).re| ≤ 2 * (C_U * M₀) * ‖Wkm x‖ := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        have hr := Complex.abs_re_le_norm (Wkm x * star (Ukmm x))
        rw [norm_mul, norm_star] at hr
        have hm1 := mul_le_mul_of_nonneg_left (hU_M (p - 2) (by omega) x hx) (norm_nonneg (Wkm x))
        have hre1 : |(Wkm x * star (Ukmm x)).re| ≤ (C_U * M₀) * ‖Wkm x‖ :=
          (hr.trans hm1).trans_eq (mul_comm _ _)
        linarith only [hre1]
      dsimp [t9a]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |ηk| * |2 * (Wkm x * star (Ukmm x)).re| * ‖Ukmm x‖
          ≤ Mη * (2 * (C_U * M₀) * ‖Wkm x‖) * (C_U * M₀) :=
            mul_le_mul (mul_le_mul (hbd sk hsk_mem).2.1 hre (abs_nonneg _) hMη0)
              (hU_M (p - 2) (by omega) x hx) (norm_nonneg _) (by positivity)
        _ = 2 * Mη * (C_U * M₀) ^ 2 * ‖Wkm x‖ := by ring
    have ht9b : √(l2SqNorm t9b) ≤
        Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ + (Mη * C_U * M₀ ^ 2 * C_B) * dD (j + 1) := by
      have hm := sqrt_l2SqNorm_eta_sq_mul_le hMη0
        (add_nonneg (mul_nonneg hCB0 hM₀) (hdD_nn (j + 1))) (by positivity) hDkm_reg.1
        hUkmm_reg.1 (hbd sk hsk_mem).2.1 hDkm_linf (hU_M (p - 2) (by omega))
      have hsq : Mη * (C_U * M₀) * (C_B * M₀ + dD (j + 1)) * √(l2SqNorm Dkm) ≤
          Mη * C_U * M₀ * (C_B * M₀ + dD (j + 1)) * (C_B * B₀) :=
        (mul_le_mul_of_nonneg_left (hD_l2 (p - 1) (by omega))
          (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hCB0 hM₀) (hdD_nn (j + 1))))).trans_eq
            (by ring)
      have hm_d : Mη * C_U * M₀ * C_B * B₀ * dD (j + 1) ≤
          Mη * C_U * M₀ ^ 2 * C_B * dD (j + 1) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hBM
          (by positivity : 0 ≤ Mη * C_U * M₀ * C_B)).trans_eq (by ring)) (hdD_nn (j + 1))
      calc √(l2SqNorm t9b) ≤ Mη * (C_U * M₀) * (C_B * M₀ + dD (j + 1)) * √(l2SqNorm Dkm) := hm
        _ ≤ Mη * C_U * M₀ * (C_B * M₀ + dD (j + 1)) * (C_B * B₀) := hsq
        _ = Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ + Mη * C_U * M₀ * C_B * B₀ * dD (j + 1) := by ring
        _ ≤ Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ + (Mη * C_U * M₀ ^ 2 * C_B) * dD (j + 1) := by
            linarith only [hm_d]
    have ht9c : √(l2SqNorm t9c) ≤
        Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ + (Mη * C_U * M₀ ^ 2 * C_B) * dD j := by
      have hm := sqrt_l2SqNorm_eta_sq_mul_le hMη0
        (add_nonneg (mul_nonneg hCB0 hM₀) (hdD_nn j)) (by positivity) hDkmm_reg.1
        hUkmm_reg.1 (hbd sk hsk_mem).2.1 hDkmm_linf (hU_M (p - 2) (by omega))
      have hsq : Mη * (C_U * M₀) * (C_B * M₀ + dD j) * √(l2SqNorm Dkmm) ≤
          Mη * C_U * M₀ * (C_B * M₀ + dD j) * (C_B * B₀) :=
        (mul_le_mul_of_nonneg_left (hD_l2 (p - 2) (by omega))
          (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hCB0 hM₀) (hdD_nn j)))).trans_eq
            (by ring)
      have hm_d : Mη * C_U * M₀ * C_B * B₀ * dD j ≤ Mη * C_U * M₀ ^ 2 * C_B * dD j :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hBM
          (by positivity : 0 ≤ Mη * C_U * M₀ * C_B)).trans_eq (by ring)) (hdD_nn j)
      calc √(l2SqNorm t9c) ≤ Mη * (C_U * M₀) * (C_B * M₀ + dD j) * √(l2SqNorm Dkmm) := hm
        _ ≤ Mη * C_U * M₀ * (C_B * M₀ + dD j) * (C_B * B₀) := hsq
        _ = Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ + Mη * C_U * M₀ * C_B * B₀ * dD j := by ring
        _ ≤ Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ + (Mη * C_U * M₀ ^ 2 * C_B) * dD j := by
            linarith only [hm_d]
    have ht9 : √(l2SqNorm (fun x ↦ (ηk : ℂ) * (Rk x : ℂ) * Ukmm x)) ≤
        2 * Mη * (C_U * M₀) ^ 2 * y (j - 1) + 2 * Mη * C_U * M₀ ^ 2 * C_B ^ 2 * B₀ +
          (Mη * C_U * M₀ ^ 2 * C_B) * dD (j + 1) + (Mη * C_U * M₀ ^ 2 * C_B) * dD j := by
      rw [ht9_eq]
      have ha := sqrt_l2SqNorm_add_le (ht9a_c.add ht9b_c) ht9c_c
      have hb := sqrt_l2SqNorm_add_le ht9a_c ht9b_c
      exact (ha.trans (add_le_add hb le_rfl)).trans (by linarith only [ht9a, ht9b, ht9c])
    have hsum_terms : √(l2SqNorm F_W) ≤
        √(l2SqNorm (fun x ↦ -2 * (γ'k : ℂ) * iteratedDeriv 2 Dkm x)) +
        √(l2SqNorm (fun x ↦ (γ''k : ℂ) * iteratedDeriv 2 Ukmm x)) +
        √(l2SqNorm (fun x ↦ 2 * Complex.I * (L'k x : ℂ) * deriv Dkm x)) +
        √(l2SqNorm (fun x ↦ Complex.I * (L''k x : ℂ) * deriv Ukmm x)) +
        √(l2SqNorm (fun x ↦ 2 * (η'k : ℂ) * ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) * Dkm x)) +
        √(l2SqNorm (fun x ↦ 2 * (η'k : ℂ) * (Qkm x : ℂ) * Ukmm x)) +
        √(l2SqNorm (fun x ↦ (η''k : ℂ) * ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x)) +
        √(l2SqNorm (fun x ↦ 2 * (ηk : ℂ) * (Qk x : ℂ) * Dkm x)) +
        √(l2SqNorm (fun x ↦ (ηk : ℂ) * (Rk x : ℂ) * Ukmm x)) := by
      have ha8 := sqrt_l2SqNorm_add_le ((((((hc1'.sub hc2').sub hc3').sub hc4').add hc5').add
        hc6').add hc7' |>.add hc8') hc9'
      have ha7 := sqrt_l2SqNorm_add_le (((((hc1'.sub hc2').sub hc3').sub hc4').add hc5').add
        hc6' |>.add hc7') hc8'
      have ha6 := sqrt_l2SqNorm_add_le ((((hc1'.sub hc2').sub hc3').sub hc4').add hc5' |>.add hc6')
        hc7'
      have ha5 := sqrt_l2SqNorm_add_le (((hc1'.sub hc2').sub hc3').sub hc4' |>.add hc5') hc6'
      have ha4 := sqrt_l2SqNorm_add_le ((hc1'.sub hc2').sub hc3' |>.sub hc4') hc5'
      have ha3 := sqrt_l2SqNorm_sub_le ((hc1'.sub hc2').sub hc3') hc4'
      have ha2 := sqrt_l2SqNorm_sub_le (hc1'.sub hc2') hc3'
      have ha1 := sqrt_l2SqNorm_sub_le hc1' hc2'
      refine ha8.trans (add_le_add (ha7.trans (add_le_add (ha6.trans (add_le_add
        (ha5.trans (add_le_add (ha4.trans (add_le_add (ha3.trans (add_le_add
          (ha2.trans (add_le_add ha1 le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl))
        le_rfl)) le_rfl)
    have hF_bd : e1 * √(l2SqNorm F_W) ≤ b_W * y (j - 1) + r j := by
      have htot : √(l2SqNorm F_W) ≤
          (2 * Mγ * C_D3 + 2 * Mη * (C_U * M₀) ^ 2) * y (j - 1) +
          (2 * Mγ * C_D3 + Mγ * C_U + ML * C_U + 2 * Mη * (C_U * M₀) ^ 2 * C_B +
            4 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B + Mη * (C_U * M₀) ^ 2 * C_U +
            6 * Mη * C_U * M₀ ^ 2 * C_B ^ 2) * B₀ +
          (2 * ML + 5 * Mη * C_U * M₀ ^ 2 * C_B) * dD (j + 1) +
          (Mη * C_U * M₀ ^ 2 * C_B) * dD j := by
        have h1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9
        exact hsum_terms.trans (h1.trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left htot (Real.sqrt_nonneg (Real.exp 1))).trans_eq
        (by dsimp [b_W, r, c_r0, c_r1, c_r2, e1]; ring)
    have hE_rem : √(weightedL2SqNorm Real.exp (fun x ↦ (τ : ℂ) * F_W x)) ≤
        τ * (b_W * y (j - 1) + r j) := by
      have hm := sqrt_weighted_le_l2SqNorm hremc
      rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] at hm
      exact (hm.trans_eq (by dsimp [e1]; ring)).trans (mul_le_mul_of_nonneg_left hF_bd hτ.le)
    have hleft : (1 - τ * K) * y j ≤ (1 - τ * rotheThreshold χ γk ML) * y j :=
      mul_le_mul_of_nonneg_right
        (by have := mul_le_mul_of_nonneg_left hK_step hτ.le; linarith only [this])
        (Real.sqrt_nonneg _)
    have hs1 := hsplit.1
    rw [hy_prev, hy_curr] at hs1
    calc (1 - τ * K) * y j ≤ y (j - 1) + τ * (b_W * y (j - 1) + r j) :=
          (hleft.trans hs1).trans (add_le_add le_rfl hE_rem)
      _ = (1 + τ * b_W) * y (j - 1) + τ * r j := by ring
  have hgron := step_inhom_gronwall_bound (τ := τ) (a := fun _ ↦ K) (b := fun _ ↦ b_W)
    (r := r) (z := y) (n := N - 2) (fun _ _ ↦ mul_nonneg hτ.le hK.le)
    (fun _ _ ↦ mul_nonneg hτ.le hbW_nn) (fun _ _ ↦ hτ_ab)
    (fun j _ ↦ mul_nonneg hτ.le (add_nonneg (add_nonneg (mul_nonneg hcr0_nn hB₀)
      (mul_nonneg hcr1_nn (hdD_nn (j + 1)))) (mul_nonneg hcr2_nn (hdD_nn j))))
    (fun m _ ↦ Real.sqrt_nonneg _) hW_step
  have hy_bd : ∀ m ≤ N - 2, y m ≤ C_W * B₀ := fun m hm ↦ by
    have hexp_le : Real.exp (2 * ∑ j ∈ Finset.Icc 1 m, τ * (K + b_W)) ≤
        Real.exp (2 * S * (K + b_W)) := by
      refine Real.exp_le_exp.2 ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hmS : (m : ℝ) * τ ≤ S :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hτ.le).trans_eq
          (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne'))
      calc 2 * ((m : ℝ) * (τ * (K + b_W))) = 2 * ((m : ℝ) * τ) * (K + b_W) := by ring
        _ ≤ 2 * S * (K + b_W) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmS (by norm_num))
              (add_nonneg hK.le hbW_nn)
    have hr_sum : ∑ j ∈ Finset.Icc 1 m, τ * r j ≤
        (S * c_r0 + (c_r1 + c_r2) * √S * C_B) * B₀ := by
      have hs_eq : ∑ j ∈ Finset.Icc 1 m, τ * r j =
          ∑ j ∈ Finset.Icc 1 m, τ * (c_r0 * B₀) +
          c_r1 * ∑ j ∈ Finset.Icc 1 m, τ * dD (j + 1) +
          c_r2 * ∑ j ∈ Finset.Icc 1 m, τ * dD j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [r]; ring
      have hc0_sum : ∑ j ∈ Finset.Icc 1 m, τ * (c_r0 * B₀) ≤ S * c_r0 * B₀ := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hmS : (m : ℝ) * τ ≤ S :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hτ.le).trans_eq
            (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne'))
        calc (m : ℝ) * (τ * (c_r0 * B₀)) = ((m : ℝ) * τ) * (c_r0 * B₀) := by ring
          _ ≤ S * (c_r0 * B₀) := mul_le_mul_of_nonneg_right hmS (mul_nonneg hcr0_nn hB₀)
          _ = S * c_r0 * B₀ := by ring
      have hc1_sum : ∑ j ∈ Finset.Icc 1 m, τ * dD (j + 1) ≤ √S * C_B * B₀ := by
        rw [← Finset.sum_image (f := fun i ↦ τ * dD i) (g := (· + 1))
          (fun _ _ _ _ h ↦ Nat.succ.inj h)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          rcases Finset.mem_image.1 hi with ⟨a, ha, rfl⟩
          rw [Finset.mem_Icc] at ha ⊢; omega)
          fun i _ _ ↦ mul_nonneg hτ.le (hdD_nn i)).trans hdD_sum
      have hc2_sum : ∑ j ∈ Finset.Icc 1 m, τ * dD j ≤ √S * C_B * B₀ :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun i _ _ ↦ mul_nonneg hτ.le (hdD_nn i)).trans hdD_sum
      rw [hs_eq]
      have h1 := mul_le_mul_of_nonneg_left hc1_sum hcr1_nn
      have h2 := mul_le_mul_of_nonneg_left hc2_sum hcr2_nn
      linarith only [hc0_sum, h1, h2]
    have hy0 : y 0 ≤ C_W2 * B₀ := hW12.2
    have hr_nn : 0 ≤ y 0 + 2 * ∑ j ∈ Finset.Icc 1 m, τ * r j :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg hτ.le (add_nonneg (add_nonneg (mul_nonneg hcr0_nn hB₀)
          (mul_nonneg hcr1_nn (hdD_nn (i + 1)))) (mul_nonneg hcr2_nn (hdD_nn i)))))
    calc y m ≤ Real.exp (2 * ∑ j ∈ Finset.Icc 1 m, τ * (K + b_W)) *
          (y 0 + 2 * ∑ j ∈ Finset.Icc 1 m, τ * r j) := hgron m hm
      _ ≤ Real.exp (2 * S * (K + b_W)) *
            (C_W2 * B₀ + 2 * ((S * c_r0 + (c_r1 + c_r2) * √S * C_B) * B₀)) :=
          mul_le_mul hexp_le (by linarith only [hy0, hr_sum]) hr_nn (Real.exp_pos _).le
      _ = C_W * B₀ := by dsimp [C_W]; ring
  have hCW2_le : C_W2 ≤ C_W := by
    have h1 : 1 ≤ Real.exp (2 * S * (K + b_W)) := Real.one_le_exp (by positivity)
    have h2 : C_W2 ≤ C_W2 + 2 * (S * c_r0 + (c_r1 + c_r2) * √S * C_B) :=
      le_add_of_nonneg_right (by positivity)
    exact (one_mul C_W2).symm.trans_le (mul_le_mul h1 h2 hCW2 (Real.exp_pos _).le)
  have hWk_reg := c3_reg_of_contDiffOn_Ioo
    (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
  have hEw : √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N k)) ≤ C_W * B₀ := by
    rcases le_or_gt k 2 with hk2 | hk3
    · interval_cases k
      · exact hW12.1.trans (mul_le_mul_of_nonneg_right hCW2_le hB₀)
      · exact hW12.2.trans (mul_le_mul_of_nonneg_right hCW2_le hB₀)
    · simpa [y, show k - 2 + 2 = k by omega] using hy_bd (k - 2) (by omega)
  exact ⟨hEw, (sqrt_l2SqNorm_le_weighted hWk_reg.1).trans hEw⟩

theorem exists_rotheScheme_uniform_bounds (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (γ M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    ∃ (N₀ : ℕ) (Mγ ML Mη C_U C_D C_W : ℝ),
      2 ≤ N₀ ∧ 0 ≤ Mγ ∧ 0 ≤ ML ∧ 0 ≤ Mη ∧ 1 ≤ C_U ∧ 1 ≤ C_D ∧ 0 ≤ C_W ∧
      (∀ s ∈ Icc 0 (reparamHorizon α β T),
        |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
          ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML) ∧
      ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ), N₀ ≤ N →
        ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
        IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
        (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
        (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 ∧
        (∀ k ≤ N,
          (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N k x‖ ≤ C_U * B₀) ∧
          (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N k) x‖ ≤ C_U * B₀) ∧
          (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x‖ ≤ C_U * B₀) ∧
          √(l2SqNorm (iteratedDeriv 2 (rotheU α β γ χ T u₀ N k))) ≤ C_U * B₀ ∧
          √(l2SqNorm (iteratedDeriv 3 (rotheU α β γ χ T u₀ N k))) ≤ C_U * B₀) ∧
        (∀ k ≤ N,
          √(l2SqNorm (rotheD α β γ χ T u₀ N k)) ≤ C_D * B₀ ∧
          (∀ x ∈ Icc 0 1, ‖rotheD α β γ χ T u₀ N k x‖ ≤ C_D * B₀) ∧
          (∀ x ∈ Icc 0 1, ‖deriv (rotheD α β γ χ T u₀ N k) x‖ ≤ C_D * B₀) ∧
          (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheD α β γ χ T u₀ N k) x‖ ≤ C_D * B₀) ∧
          √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀ ∧
          √(l2SqNorm (iteratedDeriv 2 (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀ ∧
          √(l2SqNorm (iteratedDeriv 3 (rotheD α β γ χ T u₀ N k))) ≤ C_D * B₀) ∧
        (∀ k, 1 ≤ k → k ≤ N → √(l2SqNorm (rotheW α β γ χ T u₀ N k)) ≤ C_W * B₀) := by
  let S := reparamHorizon α β T
  have hS := reparamHorizon_pos hT hw hα hβ
  obtain ⟨Mγ, hMγ0, hγ_bd⟩ := exists_c2_bounds_reparamGamma hT hw hα hβ γ
  obtain ⟨Mη, hMη0, hη_bd⟩ := exists_c2_bounds_reparamEta hT hw hα hβ
  obtain ⟨ML, hML0, hL_bd⟩ := exists_c2_bounds_reparamL hT hw hα hβ
  have hbd_all : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hγ_bd s hs).1, (hη_bd s hs).1, fun x hx ↦ (hL_bd x hx s hs).1⟩
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hbd_all s hs).1, (hbd_all s hs).2.2⟩
  obtain ⟨C₀, hC₀, hV0_bd⟩ := rotheInitVel_norm_bounds α β γ χ M₀
  obtain ⟨C_A, hCA0, hstepA⟩ := rotheU_stepA_bounds hT hχ hw hα hβ hMγ0 hML0 hbd_UL
  obtain ⟨N_B, C_B, hNB_pos, hCB0, hstepB⟩ := rotheD_stepB_bounds hT hχ hw hα hβ γ M₀
  obtain ⟨C_U, hCU1, hUh3⟩ := rotheU_h3_bounds (γ := γ) hT hχ hw hα hβ hMγ0 hML0 hMη0 hbd_all
    hCA0 hCB0
  obtain ⟨C_D3, hCD3, hDh3⟩ := rotheD_h3_of_W (γ := γ) hT hχ hw hα hβ hMγ0 hML0 hMη0 hbd_all
    (fun s hs ↦ (hγ_bd s hs).2.1) (fun s hs ↦ (hη_bd s hs).2.1)
    (fun x hx s hs ↦ (hL_bd x hx s hs).2.1) hM₀ hCU1 hCB0
  obtain ⟨C_W2, hCW2, hW12⟩ := rotheW_one_two_bounds hT hχ hw hα hβ hMγ0 hML0 hMη0 hbd_all
    (fun s hs ↦ (hγ_bd s hs).2.1) (fun s hs ↦ (hη_bd s hs).2.1)
    (fun x hx s hs ↦ (hL_bd x hx s hs).2.1) hM₀ hC₀ hCU1 hCD3
  obtain ⟨N_C, C_W, hNC2, hCW0, hstepC⟩ := rotheW_stepC_bounds hT hχ hw hα hβ hMγ0 hML0 hMη0
    hbd_all (fun s hs ↦ (hγ_bd s hs).2.1) (fun s hs ↦ (hη_bd s hs).2.1)
    (fun x hx s hs ↦ (hL_bd x hx s hs).2.1) (fun s hs ↦ (hγ_bd s hs).2.2)
    (fun s hs ↦ (hη_bd s hs).2.2) (fun x hx s hs ↦ (hL_bd x hx s hs).2.2)
    hM₀ hCU1 hCB0 hCD3 hCW2
  obtain ⟨N_K, hNK⟩ := exists_nat_gt (2 * S * rotheThreshold χ Mγ ML)
  let N₀ := max (max N_B N_C) N_K
  let C_D := max 1 (max C₀ (max (C_B + C_D3 * (1 + C_W)) (2 * C_D3 * (1 + C_W))))
  refine ⟨N₀, Mγ, ML, Mη, C_U, C_D, C_W, le_trans hNC2 (le_trans (le_max_right _ _)
    (le_max_left _ _)), hMγ0, hML0, hMη0, hCU1, le_max_left _ _, hCW0, hbd_all,
    fun N u₀ B₀ hNN0 hu₀ hc0 hc1 hB₀ hBM hbd_u ↦ ?_⟩
  have hNNB : N_B ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNN0
  have hNNC : N_C ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNN0
  have hN : 0 < N := lt_of_lt_of_le hNB_pos hNNB
  have hsmall : (S / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 := by
    have hgt : 2 * S * rotheThreshold χ Mγ ML < (N : ℝ) :=
      hNK.trans_le (Nat.cast_le.2 ((le_max_right _ _).trans hNN0))
    have hmul : S * rotheThreshold χ Mγ ML ≤ (1 / 2) * N := by linarith
    calc (S / N) * rotheThreshold χ Mγ ML = (S * rotheThreshold χ Mγ ML) / N := by ring
      _ ≤ ((1 / 2) * N) / N := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg N)
      _ = 1 / 2 := by field_simp [Nat.cast_ne_zero.2 hN.ne']
  have hA := hstepA N u₀ B₀ hN hsmall hu₀ hB₀ hbd_u
  have hB := hstepB N u₀ B₀ hNNB hu₀ hc0 hc1 hB₀ hBM hbd_u
  have hU_full := hUh3 N u₀ B₀ hN hsmall hu₀ hB₀ hBM hbd_u (fun m hm ↦ (hA m hm).2.1)
    (fun m hm ↦ (hB m hm).2.1) (hB N le_rfl).2.2
  have hU_3 : ∀ m ≤ N, (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀) :=
    fun m hm ↦ ⟨(hU_full m hm).1, (hU_full m hm).2.1, (hU_full m hm).2.2.1⟩
  have hD3_inst := hDh3 N u₀ B₀ hN hsmall hu₀ hc0 hc1 hB₀ hBM hU_3 (fun m hm ↦ (hB m hm).2.1)
  have hW12_inst := hW12 N u₀ B₀ (le_trans hNC2 hNNC) hsmall hu₀ hc0 hc1 hB₀ hBM hbd_u
    (hV0_bd u₀ B₀ hu₀ hB₀ hBM hbd_u) hU_3 (fun m hm ↦ (hB m hm).2.1)
    (fun k hk1 hkN ↦ (hD3_inst k hk1 hkN).2)
  have hW_full := hstepC N u₀ B₀ hNNC hsmall hu₀ hc0 hc1 hB₀ hBM hU_3 (fun m hm ↦ (hB m hm).2.1)
    (hB N le_rfl).2.2 (fun k hk1 hkN ↦ (hD3_inst k hk1 hkN).2) hW12_inst
  have hC0_le : C₀ ≤ C_D := (le_max_left _ _).trans (le_max_right _ _)
  have hC1_le : C_B + C_D3 * (1 + C_W) ≤ C_D :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC2_le : 2 * C_D3 * (1 + C_W) ≤ C_D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCD3_le : C_D3 * (1 + C_W) ≤ C_D :=
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans_eq (by ring)).trans
      hC2_le
  refine ⟨hsmall, hU_full, fun k hkN ↦ ?_, fun k hk1 hkN ↦ (hW_full k hk1 hkN).2⟩
  have hDk_reg := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
  cases k with
  | zero =>
    rw [rotheD_zero] at hDk_reg ⊢
    have hv := fun j (hj : j ≤ 3) x hx ↦
      (hV0_bd u₀ B₀ hu₀ hB₀ hBM hbd_u j hj x hx).trans (mul_le_mul_of_nonneg_right hC0_le hB₀)
    have hV0c : ContinuousOn (rotheInitVel α β γ χ u₀) (Icc 0 1) :=
      (contDiff_rotheInitVel (α := α) (β := β) (γ := γ) (χ := χ) hu₀).continuous.continuousOn
    refine ⟨sqrt_l2SqNorm_le_of_pointwise (by positivity) hV0c (hv 0 (by norm_num)),
      hv 0 (by norm_num),
      fun x hx ↦ by simpa [iteratedDeriv_one] using hv 1 (by norm_num) x hx,
      hv 2 (by norm_num),
      sqrt_l2SqNorm_le_of_pointwise (by positivity) hDk_reg.2.1
        (fun x hx ↦ by simpa [iteratedDeriv_one] using hv 1 (by norm_num) x hx),
      sqrt_l2SqNorm_le_of_pointwise (by positivity) hDk_reg.2.2.1 (hv 2 (by norm_num)),
      sqrt_l2SqNorm_le_of_pointwise (by positivity) hDk_reg.2.2.2.1 (hv 3 (by norm_num))⟩
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hd3 := hD3_inst (m + 1) hm1 hkN
    have hw_bd := (hW_full (m + 1) hm1 hkN).2
    have hmul_bd : C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N (m + 1)))) ≤
        C_D3 * (1 + C_W) * B₀ :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw_bd) (zero_le_one.trans hCD3)).trans_eq
        (by ring)
    have hDl2 := (hB (m + 1) hkN).2.1
    have hCD_bd := mul_le_mul_of_nonneg_right hCD3_le hB₀
    have hD2_pt : ∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheD α β γ χ T u₀ N (m + 1)) x‖ ≤ C_D * B₀ :=
      fun x hx ↦ ((hd3.1 x hx).trans hmul_bd).trans hCD_bd
    have hD2_l2 := (hd3.2.1.trans hmul_bd).trans hCD_bd
    have hD3_l2 := (hd3.2.2.1.trans hmul_bd).trans hCD_bd
    have hD1_l2 := (hd3.2.2.2.trans hmul_bd).trans hCD_bd
    have hD0_pt : ∀ x ∈ Icc 0 1, ‖rotheD α β γ χ T u₀ N (m + 1) x‖ ≤ C_D * B₀ := fun x hx ↦ by
      have hag := norm_le_sqrt_l2_add_deriv hDk_reg.1 hDk_reg.2.1
        (fun z hz ↦ (hDk_reg.2.2.2.2 z (Ioo_subset_Icc_self hz)).1) hx
      exact (hag.trans (by linarith only [hDl2, hd3.2.2.2.trans hmul_bd])).trans
        (mul_le_mul_of_nonneg_right hC1_le hB₀)
    have hD1_pt : ∀ x ∈ Icc 0 1, ‖deriv (rotheD α β γ χ T u₀ N (m + 1)) x‖ ≤ C_D * B₀ :=
      fun x hx ↦ by
        have hd_eq : deriv (deriv (rotheD α β γ χ T u₀ N (m + 1))) =
            iteratedDeriv 2 (rotheD α β γ χ T u₀ N (m + 1)) := by
          ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hag := norm_le_sqrt_l2_add_deriv hDk_reg.2.1 (by rw [hd_eq]; exact hDk_reg.2.2.1)
          (fun z hz ↦ by rw [hd_eq]; exact (hDk_reg.2.2.2.2 z (Ioo_subset_Icc_self hz)).2.1) hx
        rw [hd_eq] at hag
        exact (hag.trans (by linarith only [hd3.2.1.trans hmul_bd, hd3.2.2.2.trans hmul_bd])).trans
          (mul_le_mul_of_nonneg_right hC2_le hB₀)
    have hCB_le : C_B ≤ C_D := by linarith only [hC1_le, show 0 ≤ C_D3 * (1 + C_W) by positivity]
    exact ⟨hDl2.trans (mul_le_mul_of_nonneg_right hCB_le hB₀),
      hD0_pt, hD1_pt, hD2_pt, hD1_l2, hD2_l2, hD3_l2⟩

end StepCFinal
end Papers.arxiv_2406_18793
