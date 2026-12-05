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

public import Papers.arxiv_2406_18793.ExistenceEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elliptic `H²` Coupling and Step B (`D_k`) Uniform Estimates (`arXiv:2406.18793`)

Elliptic control of `‖U_k''‖_{L²}` via `D_k` and `U_{k-1}'`, and uniform discrete `L²`/`H¹`
energy bounds for `rotheD` (Step B) via `step_inhom_gronwall_bound`, under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section StepBBounds
variable {α₀ β₀ γ χ T : ℝ} {α β : ℝ → ℝ}

private lemma sqrt_l2SqNorm_le_const {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContinuousOn f (Icc 0 1)) (hbd : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ M) :
    √(l2SqNorm f) ≤ M := by
  refine Real.sqrt_le_iff.2 ⟨hM, ?_⟩
  rw [l2SqNorm_apply]
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((hf.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    intervalIntegrable_const fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2
  simpa using hm

theorem rotheU_d2_by_D {Mγ ML Mη : ℝ} (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hMη0 : 0 ≤ Mη)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML) :
    ∃ C_u2 ≥ 1, ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ C_A : ℝ), 0 < N →
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 →
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ → 0 ≤ B₀ → 1 ≤ C_A →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      (∀ m ≤ N, √(l2SqNorm (rotheU α β γ χ T u₀ N m)) ≤ C_A * B₀) →
      ∀ k ≤ N,
        √(l2SqNorm (iteratedDeriv 2 (rotheU α β γ χ T u₀ N k))) ≤
          C_u2 * C_A ^ 2 * (B₀ + √(l2SqNorm (rotheD α β γ χ T u₀ N k)) +
            B₀ ^ 2 * √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N (k - 1))))) := by
  let E := √(ellipticAbsorbConst χ Mγ ML)
  let C_u2 := max 1 (E * (1 + 2 * Mη + 1))
  have hS := reparamHorizon_pos hT hw hα hβ
  refine ⟨C_u2, le_max_left _ _, fun N u₀ B₀ C_A hN hsmall hu₀ hc0 hB₀ hCA hbd_u hU_bd k hkN ↦ ?_⟩
  cases k with
  | zero =>
    rw [rotheU_zero]
    have hl2 : √(l2SqNorm (iteratedDeriv 2 u₀)) ≤ B₀ := sqrt_l2SqNorm_le_const hB₀
      (contDiff_iteratedDeriv_of_add (n := 2) (m := 4) hu₀).continuous.continuousOn
      fun x hx ↦ hbd_u 2 (by norm_num) x hx
    have h1 : 1 ≤ C_u2 * C_A ^ 2 := by have : 1 ≤ C_u2 := le_max_left _ _; nlinarith [sq_nonneg C_A]
    have hU0 := Real.sqrt_nonneg (l2SqNorm (deriv u₀))
    exact (hl2.trans (le_mul_of_one_le_left hB₀ h1)).trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.sqrt_nonneg (l2SqNorm (rotheD α β γ χ T u₀ N 0)),
        mul_nonneg (sq_nonneg B₀) hU0]) (by positivity))
  | succ m =>
    have hmN : m ≤ N := Nat.le_of_succ_le hkN
    have hbd' : ∀ s ∈ Icc 0 (reparamHorizon α β T),
        |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
      ⟨(hbd s hs).1, (hbd s hs).2.2⟩
    have hU_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd' hsmall (m + 1))
    have hU_sol := isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ hN hw hα hβ
      hu₀.continuous.continuousOn hMγ0 hML0 hbd' hsmall m)
    have hs := gridTime_mem hS.le N (m + 1)
    let U := rotheU α β γ χ T u₀ N (m + 1)
    let V := rotheU α β γ χ T u₀ N m
    let D := rotheD α β γ χ T u₀ N (m + 1)
    let s := gridTime (reparamHorizon α β T) N (m + 1)
    let G : ℝ → ℂ := fun x ↦
      -Complex.I * D x + (reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ) * U x
    have hD_reg := c3_reg_of_contDiffOn_Ioo
      (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd' hsmall (m + 1))
    have hV_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd' hsmall m)
    have hV_bc : V 0 = 0 := by
      cases m with
      | zero => dsimp [V]; rw [rotheU_zero]; exact (isThreeBCCompatible_iff.1 hc0).1
      | succ j =>
        exact (isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ hN hw hα hβ
          hu₀.continuous.continuousOn hMγ0 hML0 hbd' hsmall j)).2.2.2.2.2.1
    have hG1c : ContinuousOn (fun x ↦ -Complex.I * D x) (Icc 0 1) :=
      (continuousOn_const (c := -Complex.I)).mul hD_reg.1
    have hV2c : ContinuousOn (fun x ↦ (reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ))
        (Icc 0 1) := (continuousOn_const (c := (reparamEta α β T s : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hV_reg.1.norm.pow 2))
    have hG2c : ContinuousOn (fun x ↦
        ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x) (Icc 0 1) := hV2c.mul hU_reg.1
    have hGc : ContinuousOn G (Icc 0 1) :=
      (hG1c.add hG2c).congr fun x _ ↦ by dsimp [G]
    have hpde : ∀ x ∈ Icc 0 1, Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
        (reparamGamma α β γ T s : ℂ) * iteratedDeriv 2 U x =
        -Complex.I * (reparamL α β T x s : ℂ) * deriv U x + G x := fun x hx ↦ by
      have heq := rotheD_eq_pde hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd' hsmall (m + 1) hx
      rw [rotheV_succ] at heq
      dsimp only [G, U, V, D, s]; linear_combination heq
    have hell := elliptic_d2_absorption hχ (hbd s hs).1 (hbd s hs).2.2
      hU_reg.1 hU_reg.2.1 hU_reg.2.2.1 hU_reg.2.2.2.1 hU_reg.2.2.2.2
      hU_sol.2.2.2.2.2.1 hU_sol.2.2.2.2.2.2.1 hGc (fun _ _ ↦ rfl) hpde
    have hV_linf : ∀ x ∈ Icc 0 1,
        ‖V x‖ ^ 2 ≤ 2 * (C_A * B₀) * √(l2SqNorm (deriv V)) := fun x hx ↦ by
      have hag := norm_sq_le_two_mul_l2_deriv hV_reg.1 hV_reg.2.1
        (fun y hy ↦ (hV_reg.2.2.2.2 y (Ioo_subset_Icc_self hy)).1) (Or.inl hV_bc) hx
      exact hag.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hU_bd m hmN) (by norm_num)) (Real.sqrt_nonneg _))
    have hU_m1 : √(l2SqNorm U) ≤ C_A * B₀ := hU_bd (m + 1) hkN
    have hG_bd : √(l2SqNorm G) ≤
        √(l2SqNorm D) + 2 * Mη * C_A ^ 2 * B₀ ^ 2 * √(l2SqNorm (deriv V)) := by
      have ha := sqrt_l2SqNorm_add_le hG1c hG2c
      have hGeq : (fun x ↦ (-Complex.I * D x) +
          ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x) = G := by
        ext x; dsimp [G]
      change √(l2SqNorm (fun x ↦ (-Complex.I * D x) +
        ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x)) ≤ _ at ha
      rw [hGeq] at ha
      have h2 : √(l2SqNorm (fun x ↦ -Complex.I * D x)) = √(l2SqNorm D) := by
        rw [sqrt_l2SqNorm_const_mul]; simp
      have h3 : √(l2SqNorm (fun x ↦
            ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x)) ≤
          (2 * Mη * (C_A * B₀) * √(l2SqNorm (deriv V))) * √(l2SqNorm U) := by
        refine sqrt_l2SqNorm_mul_le (by positivity) hV2c hU_reg.1 fun x hx ↦ ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (‖V x‖))]
        calc |reparamEta α β T s| * ‖V x‖ ^ 2
            ≤ Mη * (2 * (C_A * B₀) * √(l2SqNorm (deriv V))) :=
              mul_le_mul (hbd s hs).2.1 (hV_linf x hx) (sq_nonneg _) hMη0
          _ = _ := by ring
      have hmul : (2 * Mη * (C_A * B₀) * √(l2SqNorm (deriv V))) * √(l2SqNorm U) ≤
          2 * Mη * C_A ^ 2 * B₀ ^ 2 * √(l2SqNorm (deriv V)) :=
        (mul_le_mul_of_nonneg_left hU_m1 (by positivity)).trans_eq (by ring)
      linarith
    have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
    have hCA2 : 1 ≤ C_A ^ 2 := by nlinarith
    have hCA_le : C_A ≤ C_A ^ 2 := by nlinarith
    have hD_nn := Real.sqrt_nonneg (l2SqNorm D)
    have hU_CA2 : √(l2SqNorm U) ≤ C_A ^ 2 * B₀ :=
      hU_m1.trans (mul_le_mul_of_nonneg_right hCA_le hB₀)
    have hD_CA2 : √(l2SqNorm D) ≤ C_A ^ 2 * √(l2SqNorm D) := le_mul_of_one_le_left hD_nn hCA2
    calc √(l2SqNorm (iteratedDeriv 2 U))
        ≤ E * (√(l2SqNorm U) + √(l2SqNorm G)) := hell.2.1
      _ ≤ E * (C_A ^ 2 * B₀ + C_A ^ 2 * √(l2SqNorm D) +
            2 * Mη * C_A ^ 2 * B₀ ^ 2 * √(l2SqNorm (deriv V))) :=
          mul_le_mul_of_nonneg_left (by linarith) hE_nn
      _ = (E * C_A ^ 2 * B₀ + E * C_A ^ 2 * √(l2SqNorm D)) +
            (2 * Mη) * (E * C_A ^ 2 * (B₀ ^ 2 * √(l2SqNorm (deriv V)))) := by ring
      _ ≤ (1 + 2 * Mη + 1) * (E * C_A ^ 2 * B₀ + E * C_A ^ 2 * √(l2SqNorm D)) +
            (1 + 2 * Mη + 1) * (E * C_A ^ 2 * (B₀ ^ 2 * √(l2SqNorm (deriv V)))) :=
          add_le_add (le_mul_of_one_le_left (by positivity) (by linarith))
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = (E * (1 + 2 * Mη + 1)) * C_A ^ 2 *
            (B₀ + √(l2SqNorm D) + B₀ ^ 2 * √(l2SqNorm (deriv V))) := by ring
      _ ≤ C_u2 * C_A ^ 2 * (B₀ + √(l2SqNorm D) + B₀ ^ 2 * √(l2SqNorm (deriv V))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (sq_nonneg C_A)) (by positivity)

private lemma rotheD_stepB_one_step {α₀ β₀ γ χ T Mγ ML Mη C_A C_u2 B₀ : ℝ}
    {α β : ℝ → ℝ} {N : ℕ} {u₀ : ℝ → ℂ} (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀))
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hMη0 : 0 ≤ Mη) (hCA1 : 1 ≤ C_A) (hB₀ : 0 ≤ B₀)
    (hCu2 : 1 ≤ C_u2)
    (hbd_all : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hγ' : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamGamma α β γ T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mγ)
    (hη' : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamEta α β T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mη)
    (hL' : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamL α β T x) (Icc 0 (reparamHorizon α β T)) s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    (hU_l2 : ∀ m ≤ N, √(l2SqNorm (rotheU α β γ χ T u₀ N m)) ≤ C_A * B₀)
    (hdu2 : ∀ k ≤ N, √(l2SqNorm (iteratedDeriv 2 (rotheU α β γ χ T u₀ N k))) ≤
      C_u2 * C_A ^ 2 * (B₀ + √(l2SqNorm (rotheD α β γ χ T u₀ N k)) +
        B₀ ^ 2 * √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N (k - 1))))))
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    let S := reparamHorizon α β T; let τ := S / N; let K := rotheThreshold χ Mγ ML
    let e1 := √(Real.exp 1)
    let dU : ℕ → ℝ := fun i ↦ √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N i)))
    let z : ℕ → ℝ := fun m ↦ √(weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N m))
    let b := e1 * Mγ * C_u2 * C_A ^ 2 + e1 * 4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2))
    let r := e1 * Mγ * C_u2 * C_A ^ 2 * B₀ +
      e1 * (Mγ * C_u2 * C_A ^ 2 + 2 * Mη * C_A ^ 2) * B₀ ^ 2 * dU (j - 2) + e1 * ML * dU (j - 1)
    (1 - τ * K) * z j ≤ (1 + τ * b) * z (j - 1) + τ * r ∧
      τ * χ * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)) ≤
        (1 / 2) * (z (j - 1) ^ 2 - z j ^ 2) + τ * K * z j ^ 2 +
        τ * (b * z (j - 1) + r) * z j := by
  intro S τ K e1 dU z b r
  have hS : 0 < S := reparamHorizon_pos hT hw hα hβ
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hK : 0 < K := rotheThreshold_pos hχ Mγ ML
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦ ⟨(hbd_all s hs).1, (hbd_all s hs).2.2⟩
  have hsol := rotheD_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd_UL hsmall hj1
  let sk := gridTime S N j; let skm := gridTime S N (j - 1)
  let Ukm := rotheU α β γ χ T u₀ N (j - 1)
  let Vk := rotheV α β γ χ T u₀ N j; let Vkm := rotheV α β γ χ T u₀ N (j - 1)
  let Dkm := rotheD α β γ χ T u₀ N (j - 1)
  let γ'k := (reparamGamma α β γ T sk - reparamGamma α β γ T skm) / τ
  let L'k : ℝ → ℝ := fun x ↦ (reparamL α β T x sk - reparamL α β T x skm) / τ
  let η'k := (reparamEta α β T sk - reparamEta α β T skm) / τ
  let Qk : ℝ → ℝ := fun x ↦ (‖Vk x‖ ^ 2 - ‖Vkm x‖ ^ 2) / τ
  let Fk : ℝ → ℂ := fun x ↦ -(γ'k : ℂ) * iteratedDeriv 2 Ukm x -
    Complex.I * (L'k x : ℂ) * deriv Ukm x + (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x +
    (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x
  have hsk_mem := gridTime_mem hS.le N j
  have hskm_mem := gridTime_mem hS.le N (j - 1)
  have hs_diff : |sk - skm| ≤ τ := by
    obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simpa only [sk, skm, hm, Nat.add_sub_cancel] using gridTime_succ_sub_le hS.le N m
  have hlip_div : ∀ {f : ℝ → ℝ} {M : ℝ}, 0 ≤ M → ContDiffOn ℝ 1 f (Icc 0 S) →
      (∀ s ∈ Icc 0 S, |derivWithin f (Icc 0 S) s| ≤ M) → |(f sk - f skm) / τ| ≤ M :=
    fun {f M} hM hf hm ↦ by
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact (abs_sub_le_of_contDiffOn hS hf hm hskm_mem hsk_mem).trans
        (mul_le_mul_of_nonneg_left hs_diff hM)
  have hγ'_bd : |γ'k| ≤ Mγ := hlip_div hMγ0
    ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le (by norm_num)) hγ'
  have hη'_bd : |η'k| ≤ Mη := hlip_div hMη0
    ((contDiffOn_reparamEta hT.le hw hα hβ).of_le (by norm_num)) hη'
  have hL'_bd : ∀ x ∈ Icc 0 1, |L'k x| ≤ ML := fun x hx ↦ hlip_div hML0
    ((contDiffOn_reparamL_s hT.le hw hα hβ x).of_le (by norm_num)) (hL' x hx)
  have hUkm_reg := c3_reg_of_contDiffOn_Ioo
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (j - 1))
  have hDkm_reg := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (j - 1))
  have hDj_reg := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall j)
  have hVkm_eq : Vkm = rotheU α β γ χ T u₀ N (j - 2) := by
    cases hj_case : j - 1 with
    | zero => simp [Vkm, hj_case, show j - 2 = 0 by omega, rotheV_zero, rotheU_zero]
    | succ p => simp [Vkm, hj_case, show j - 2 = p by omega, rotheV_succ]
  have hVk_eq : Vk = Ukm := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp [Vk, Ukm, rotheV_succ]
  have hVkm_reg := c3_reg_of_contDiffOn_Ioo
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (j - 2))
  have hVk_c : ContinuousOn Vk (Icc 0 1) := by rw [hVk_eq]; exact hUkm_reg.1
  have hVkm_c : ContinuousOn Vkm (Icc 0 1) := by rw [hVkm_eq]; exact hVkm_reg.1
  have hL'c : ContinuousOn L'k (Icc 0 1) :=
    ((continuousOn_reparamL_x α β T sk).sub (continuousOn_reparamL_x α β T skm)).div_const τ
  have hQc : ContinuousOn Qk (Icc 0 1) :=
    ((hVk_c.norm.pow 2).sub (hVkm_c.norm.pow 2)).div_const τ
  have hc1 : ContinuousOn (fun x ↦ -(γ'k : ℂ) * iteratedDeriv 2 Ukm x) (Icc 0 1) :=
    (continuousOn_const (c := -(γ'k : ℂ))).mul hUkm_reg.2.2.1
  have hc2 : ContinuousOn (fun x ↦ Complex.I * (L'k x : ℂ) * deriv Ukm x) (Icc 0 1) :=
    ((continuousOn_const (c := Complex.I)).mul
      (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul hUkm_reg.2.1
  have hc3' : ContinuousOn (fun x ↦ (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x) (Icc 0 1) :=
    ((continuousOn_const (c := (η'k : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hVkm_c.norm.pow 2))).mul hUkm_reg.1
  have hc4' : ContinuousOn (fun x ↦ (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x) (Icc 0 1) :=
    ((continuousOn_const (c := (reparamEta α β T sk : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn hQc)).mul hUkm_reg.1
  have hFc : ContinuousOn Fk (Icc 0 1) := ((hc1.sub hc2).add hc3').add hc4'
  have hremc : ContinuousOn (fun x ↦ (τ : ℂ) * Fk x) (Icc 0 1) := continuousOn_const.mul hFc
  have hL_cont := continuousOn_reparamL_x α β T sk
  have hV_cont : ContinuousOn (fun x ↦ reparamEta α β T sk * ‖Vk x‖ ^ 2) (Icc 0 1) :=
    continuousOn_const.mul (hVk_c.norm.pow 2)
  have hK_step : rotheThreshold χ (reparamGamma α β γ T sk) ML ≤ K := by
    dsimp only [K]
    rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs (reparamGamma α β γ T sk)]
    linarith only [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (hbd_all sk hsk_mem).1 2) hχ.le]
  have hsplit := rotheStep_split_est hχ hτ hL_cont hV_cont hDkm_reg.1 hremc
    (hbd_UL sk hsk_mem).2 hsol
  have hE_rem : √(weightedL2SqNorm Real.exp (fun x ↦ (τ : ℂ) * Fk x)) ≤
      τ * e1 * √(l2SqNorm Fk) := by
    have hm := sqrt_weighted_le_l2SqNorm hremc
    rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] at hm
    exact hm.trans_eq (by dsimp [e1]; ring)
  have hU_bc0 : ∀ m, rotheU α β γ χ T u₀ N m 0 = 0 := fun m ↦ by
    cases m with
    | zero => rw [rotheU_zero]; exact (isThreeBCCompatible_iff.1 hc0).1
    | succ p => exact (isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ hN hw hα hβ
        hu₀.continuous.continuousOn hMγ0 hML0 hbd_UL hsmall p)).2.2.2.2.2.1
  have hVkm_bc : Vkm 0 = 0 := hVkm_eq ▸ hU_bc0 _
  have hUkm_bc : Ukm 0 = 0 := hU_bc0 _
  have hVkm_linf : ∀ x ∈ Icc 0 1, ‖Vkm x‖ ^ 2 ≤ 2 * (C_A * B₀) * dU (j - 2) := fun x hx ↦ by
    rw [hVkm_eq]
    exact (norm_sq_le_two_mul_l2_deriv hVkm_reg.1 hVkm_reg.2.1
      (fun y hy ↦ (hVkm_reg.2.2.2.2 y (Ioo_subset_Icc_self hy)).1)
      (Or.inl (hVkm_eq ▸ hVkm_bc)) hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hU_l2 (j - 2) (by omega)) (by norm_num))
        (Real.sqrt_nonneg _))
  have hUkm_linf : ∀ x ∈ Icc 0 1, ‖Ukm x‖ ^ 2 ≤ 2 * (C_A * B₀) * dU (j - 1) := fun x hx ↦
    (norm_sq_le_two_mul_l2_deriv hUkm_reg.1 hUkm_reg.2.1
      (fun y hy ↦ (hUkm_reg.2.2.2.2 y (Ioo_subset_Icc_self hy)).1) (Or.inl hUkm_bc) hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU_l2 (j - 1) (by omega))
        (by norm_num)) (Real.sqrt_nonneg _))
  have ht1 : √(l2SqNorm (fun x ↦ -(γ'k : ℂ) * iteratedDeriv 2 Ukm x)) ≤
      Mγ * (C_u2 * C_A ^ 2 * (B₀ + z (j - 1) + B₀ ^ 2 * dU (j - 2))) := by
    rw [sqrt_l2SqNorm_const_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hdu := hdu2 (j - 1) (by omega)
    have hdz : √(l2SqNorm Dkm) ≤ z (j - 1) := sqrt_l2SqNorm_le_weighted hDkm_reg.1
    have hd2_eq : √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N (j - 1 - 1)))) = dU (j - 2) := by
      simp [dU, show j - 1 - 1 = j - 2 by omega]
    rw [hd2_eq] at hdu
    exact mul_le_mul hγ'_bd (hdu.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hdz]) (by positivity))) (Real.sqrt_nonneg _) hMγ0
  have ht2 : √(l2SqNorm (fun x ↦ Complex.I * (L'k x : ℂ) * deriv Ukm x)) ≤
      ML * dU (j - 1) := by
    rw [show (fun x ↦ Complex.I * (L'k x : ℂ) * deriv Ukm x) =
        fun x ↦ (Complex.I * (L'k x : ℂ)) * deriv Ukm x from rfl]
    refine sqrt_l2SqNorm_mul_le hML0 ((continuousOn_const (c := Complex.I)).mul
      (Complex.continuous_ofReal.comp_continuousOn hL'c)) hUkm_reg.2.1 fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hL'_bd x hx
  have ht3 : √(l2SqNorm (fun x ↦ (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x)) ≤
      2 * Mη * C_A ^ 2 * B₀ ^ 2 * dU (j - 2) := by
    have hw3 : ContinuousOn (fun x ↦ (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ)) (Icc 0 1) :=
      (continuousOn_const (c := (η'k : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn (hVkm_c.norm.pow 2))
    have hm := sqrt_l2SqNorm_mul_le (M := Mη * (2 * (C_A * B₀) * dU (j - 2)))
      (by positivity) hw3 hUkm_reg.1 fun x hx ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (‖Vkm x‖))]
      exact mul_le_mul hη'_bd (hVkm_linf x hx) (sq_nonneg _) hMη0
    calc √(l2SqNorm (fun x ↦ (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x))
        ≤ Mη * (2 * (C_A * B₀) * dU (j - 2)) * √(l2SqNorm Ukm) := hm
      _ ≤ Mη * (2 * (C_A * B₀) * dU (j - 2)) * (C_A * B₀) :=
          mul_le_mul_of_nonneg_left (hU_l2 (j - 1) (by omega)) (by positivity)
      _ = 2 * Mη * C_A ^ 2 * B₀ ^ 2 * dU (j - 2) := by ring
  have ht4 : √(l2SqNorm (fun x ↦ (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x)) ≤
      4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2)) * z (j - 1) := by
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have hQ0 : ∀ x, Qk x = 0 := fun x ↦ by
        dsimp [Qk, Vk, Vkm]; simp [rotheV_succ, rotheV_zero, rotheU_zero]
      simp only [hQ0, Complex.ofReal_zero, mul_zero, zero_mul]
      change √(l2SqNorm (0 : ℝ → ℂ)) ≤ _
      rw [show l2SqNorm (0 : ℝ → ℂ) = 0 by simp [l2SqNorm_apply], Real.sqrt_zero]; positivity
    · obtain ⟨p, hj_s⟩ : ∃ p, j = p + 2 := ⟨j - 2, by omega⟩
      have hQk_eq : ∀ x ∈ Icc 0 1, |Qk x * ‖Ukm x‖| ≤
          4 * C_A * B₀ * (dU (j - 1) + dU (j - 2)) * ‖Dkm x‖ := fun x hx ↦ by
        have hsub : Ukm x - Vkm x = (τ : ℂ) * Dkm x := by
          have hU_fn : Dkm = fun y ↦ (Ukm y - Vkm y) / (τ : ℂ) := by
            ext y; dsimp only [Dkm, Ukm, Vkm, τ, S]
            rw [hj_s, show p + 2 - 1 = p + 1 by omega, rotheD_succ, rotheV_succ]
          rw [hU_fn, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hτ.ne')]
        have hre := norm_sq_sub_norm_sq_eq_re (Ukm x) (Vkm x)
        rw [hsub, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at hre
        have h1re : ((τ : ℂ) * Dkm x * star (Ukm x)).re = τ * (Dkm x * star (Ukm x)).re := by
          rw [mul_assoc, Complex.re_ofReal_mul]
        have h2re : (Vkm x * (star (Dkm x) * (τ : ℂ))).re = τ * (Vkm x * star (Dkm x)).re := by
          rw [mul_comm (star (Dkm x)) (τ : ℂ), ← mul_assoc, mul_comm (Vkm x) (τ : ℂ),
            mul_assoc, Complex.re_ofReal_mul]
        rw [Complex.add_re, h1re, h2re, ← mul_add] at hre
        have hq' : Qk x = (Dkm x * star (Ukm x) + Vkm x * star (Dkm x)).re := by
          dsimp [Qk]; rw [hVk_eq, hre, mul_div_cancel_left₀ _ hτ.ne']
          simp only [Complex.star_def]
        have hq_bd : |Qk x| ≤ (‖Ukm x‖ + ‖Vkm x‖) * ‖Dkm x‖ := by
          rw [hq']
          refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
          rw [norm_mul, norm_mul, norm_star, norm_star]; linarith only
        have hprod_le : (‖Ukm x‖ + ‖Vkm x‖) * ‖Ukm x‖ ≤
            4 * C_A * B₀ * (dU (j - 1) + dU (j - 2)) := by
          have h1 : (‖Ukm x‖ + ‖Vkm x‖) * ‖Ukm x‖ ≤
              (3 / 2) * ‖Ukm x‖ ^ 2 + (1 / 2) * ‖Vkm x‖ ^ 2 := by
            linarith only [sq_nonneg (‖Ukm x‖ - ‖Vkm x‖)]
          have h2 := hUkm_linf x hx; have h3 := hVkm_linf x hx
          have hm1 : 0 ≤ C_A * B₀ * dU (j - 1) := by positivity
          have hm2 : 0 ≤ C_A * B₀ * dU (j - 2) := by positivity
          linarith only [h1, h2, h3, hm1, hm2]
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc |Qk x| * ‖Ukm x‖ ≤ (‖Ukm x‖ + ‖Vkm x‖) * ‖Dkm x‖ * ‖Ukm x‖ :=
              mul_le_mul_of_nonneg_right hq_bd (norm_nonneg _)
          _ = ((‖Ukm x‖ + ‖Vkm x‖) * ‖Ukm x‖) * ‖Dkm x‖ := by ring
          _ ≤ 4 * C_A * B₀ * (dU (j - 1) + dU (j - 2)) * ‖Dkm x‖ :=
              mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      have hl2_q : l2SqNorm (fun x ↦ (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x) ≤
          (4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2))) ^ 2 * l2SqNorm Dkm := by
        rw [l2SqNorm_apply, l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hc4'.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          (((hDkm_reg.1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume)
            zero_le_one).const_mul _) fun x hx ↦ ?_
        have hpt : ‖(reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x‖ ≤
            4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2)) * ‖Dkm x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_assoc, ← abs_of_nonneg (norm_nonneg (Ukm x)), ← abs_mul]
          exact (mul_le_mul (hbd_all sk hsk_mem).2.1 (hQk_eq x hx) (abs_nonneg _)
            hMη0).trans_eq (by ring)
        exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (by ring)
      calc √(l2SqNorm (fun x ↦ (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x))
          ≤ √((4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2))) ^ 2 * l2SqNorm Dkm) :=
            Real.sqrt_le_sqrt hl2_q
        _ = 4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2)) * √(l2SqNorm Dkm) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ 4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2)) * z (j - 1) :=
            mul_le_mul_of_nonneg_left (sqrt_l2SqNorm_le_weighted hDkm_reg.1) (by positivity)
  have hF_bd : √(l2SqNorm Fk) ≤
      (Mγ * C_u2 * C_A ^ 2 + 4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2))) * z (j - 1) +
      (Mγ * C_u2 * C_A ^ 2 * B₀ +
        (Mγ * C_u2 * C_A ^ 2 + 2 * Mη * C_A ^ 2) * B₀ ^ 2 * dU (j - 2) + ML * dU (j - 1)) := by
    have htri := (sqrt_l2SqNorm_add_le ((hc1.sub hc2).add hc3') hc4').trans
      (add_le_add ((sqrt_l2SqNorm_add_le (hc1.sub hc2) hc3').trans
        (add_le_add (sqrt_l2SqNorm_sub_le hc1 hc2) le_rfl)) le_rfl)
    exact (htri.trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)).trans_eq (by ring)
  have hF_br : e1 * √(l2SqNorm Fk) ≤ b * z (j - 1) + r :=
    (mul_le_mul_of_nonneg_left hF_bd (Real.sqrt_nonneg _)).trans_eq (by dsimp [b, r]; ring)
  have hrem_br : √(weightedL2SqNorm Real.exp (fun x ↦ (τ : ℂ) * Fk x)) ≤ τ * (b * z (j - 1) + r) :=
    (hE_rem.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hF_br hτ.le)
  refine ⟨?_, ?_⟩
  · have hz_j : z j = √(weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N j)) := rfl
    have hz_jm : z (j - 1) = √(weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N (j - 1))) := rfl
    rw [← hz_j, ← hz_jm] at hsplit
    have hleft : (1 - τ * K) * z j ≤
        (1 - τ * rotheThreshold χ (reparamGamma α β γ T sk) ML) * z j :=
      mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hK_step hτ.le])
        (Real.sqrt_nonneg _)
    exact ((hleft.trans hsplit.1).trans (add_le_add le_rfl hrem_br)).trans_eq (by ring)
  · have hEj : weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N j) = z j ^ 2 :=
      (Real.sq_sqrt (weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) _)).symm
    have hEjm : weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N (j - 1)) = z (j - 1) ^ 2 :=
      (Real.sq_sqrt (weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) _)).symm
    have hl2_le : τ * χ * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)) ≤
        τ * χ * weightedL2SqNorm Real.exp (deriv (rotheD α β γ χ T u₀ N j)) :=
      mul_le_mul_of_nonneg_left (l2SqNorm_le_weighted_exp hDj_reg.2.1) (mul_nonneg hτ.le hχ.le)
    have hK_le : τ * rotheThreshold χ (reparamGamma α β γ T sk) ML * z j ^ 2 ≤ τ * K * z j ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_step hτ.le) (sq_nonneg _)
    have hrm : √(weightedL2SqNorm Real.exp (fun x ↦ (τ : ℂ) * Fk x)) * z j ≤
        τ * (b * z (j - 1) + r) * z j := mul_le_mul_of_nonneg_right hrem_br (Real.sqrt_nonneg _)
    have h2 := hsplit.2
    change (1 / 2) * weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N j) +
        τ * χ * weightedL2SqNorm Real.exp (deriv (rotheD α β γ χ T u₀ N j)) ≤
        (1 / 2) * weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N (j - 1)) +
        τ * rotheThreshold χ (reparamGamma α β γ T sk) ML *
          weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N j) +
        √(weightedL2SqNorm Real.exp (fun x ↦ (τ : ℂ) * Fk x)) * z j at h2
    rw [hEj, hEjm] at h2; linarith only [h2, hl2_le, hK_le, hrm]

private lemma rotheD_stepB_coeff_sums
    {S τ K c_b0 c_b1 c_r0 c_r1 c_r2 A₁ A₂ sum_ab sum_r C_A M₀ B₀ : ℝ}
    {N : ℕ} {dU : ℕ → ℝ} (hS : 0 < S) (hN : 0 < N) (hτ : 0 < τ) (hτ_def : τ = S / N)
    (hCA1 : 1 ≤ C_A) (hB₀ : 0 ≤ B₀) (hBM : B₀ ≤ M₀)
    (hc_nn : 0 ≤ c_b0 ∧ 0 ≤ c_b1 ∧ 0 ≤ c_r0 ∧ 0 ≤ c_r1 ∧ 0 ≤ c_r2)
    (hA1 : A₁ = K + c_b0 + 2 * c_b1 * M₀ ^ 2 * C_A) (hA2 : A₂ = 2 * c_b1 * M₀ ^ 2 * C_A)
    (hsum_ab : sum_ab = S * (K + c_b0) + c_b1 * M₀ ^ 2 * (3 * S + 2 * √S * C_A))
    (hsum_r : sum_r = S * c_r0 + c_r1 * M₀ ^ 2 * (2 * S + √S * C_A) + c_r2 * (S + √S * C_A))
    (hτ_A1 : τ * A₁ ≤ 1 / 4) (hτ_A2 : A₂ * √τ ≤ 1 / 4) (hdU_nn : ∀ i, 0 ≤ dU i)
    (hdU0 : dU 0 ≤ B₀) (hdU_sum_N : ∑ i ∈ Finset.Icc 1 N, τ * dU i ≤ √S * C_A * B₀)
    (hdU_single : ∀ i ≤ N, τ * dU i ≤ (τ * C_A + √τ * C_A) * B₀) :
    let b : ℕ → ℝ := fun j ↦ c_b0 + c_b1 * B₀ * (dU (j - 1) + dU (j - 2))
    let r : ℕ → ℝ := fun j ↦ c_r0 * B₀ + c_r1 * B₀ ^ 2 * dU (j - 2) + c_r2 * dU (j - 1)
    (∀ j, 0 ≤ τ * b j) ∧ (∀ j, 0 ≤ τ * r j) ∧
      (∀ j ∈ Finset.Icc 1 N, τ * (K + b j) ≤ 1 / 2) ∧
      (∑ i ∈ Finset.Icc 1 N, τ * (K + b i) ≤ sum_ab) ∧
      (∑ i ∈ Finset.Icc 1 N, τ * r i ≤ sum_r * B₀) := by
  intro b r
  have hCA0 : 0 ≤ C_A := zero_le_one.trans hCA1
  have hM₀ : 0 ≤ M₀ := hB₀.trans hBM
  have hNT : (N : ℝ) * τ = S := by rw [hτ_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
  have h0S : τ * dU 0 ≤ S * B₀ := by
    rw [hτ_def]; exact mul_le_mul (div_le_self hS.le (by exact_mod_cast hN)) hdU0 (hdU_nn 0) hS.le
  have hsh1 := sum_tau_shift_one_le (fun i ↦ mul_nonneg hτ.le (hdU_nn i)) (le_rfl : N ≤ N)
  have hsh2 := sum_tau_shift_two_le (fun i ↦ mul_nonneg hτ.le (hdU_nn i)) (le_rfl : N ≤ N)
  have hsum1 : ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 1) ≤ (S + √S * C_A) * B₀ := by
    have : S * B₀ + √S * C_A * B₀ = (S + √S * C_A) * B₀ := by ring
    linarith only [hsh1, h0S, hdU_sum_N, this]
  have hsum2 : ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 2) ≤ (2 * S + √S * C_A) * B₀ := by
    have : 2 * (S * B₀) + √S * C_A * B₀ = (2 * S + √S * C_A) * B₀ := by ring
    linarith only [hsh2, h0S, hdU_sum_N, this]
  refine ⟨fun j ↦ mul_nonneg hτ.le (add_nonneg hc_nn.1
      (mul_nonneg (mul_nonneg hc_nn.2.1 hB₀) (add_nonneg (hdU_nn _) (hdU_nn _)))),
    fun j ↦ mul_nonneg hτ.le (add_nonneg (add_nonneg (mul_nonneg hc_nn.2.2.1 hB₀)
      (mul_nonneg (mul_nonneg hc_nn.2.2.2.1 (sq_nonneg B₀)) (hdU_nn _)))
      (mul_nonneg hc_nn.2.2.2.2 (hdU_nn _))),
    fun j hj ↦ ?_, ?_, ?_⟩
  · have hjN := (Finset.mem_Icc.1 hj).2
    have hsum := (add_le_add (hdU_single (j - 1) (by omega))
      (hdU_single (j - 2) (by omega))).trans_eq (by ring :
        (τ * C_A + √τ * C_A) * B₀ + (τ * C_A + √τ * C_A) * B₀ = 2 * (τ * C_A + √τ * C_A) * B₀)
    have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hc_nn.2.1 hB₀)
    have h2pos : 0 ≤ 2 * (τ * C_A + √τ * C_A) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hτ.le hCA0)
        (mul_nonneg (Real.sqrt_nonneg τ) hCA0))
    have hb_prod : c_b1 * B₀ * (τ * dU (j - 1) + τ * dU (j - 2)) ≤
        c_b1 * M₀ ^ 2 * (2 * (τ * C_A + √τ * C_A)) :=
      (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hBM 2) hc_nn.2.1) h2pos)
    calc τ * (K + b j) = τ * (K + c_b0) + c_b1 * B₀ * (τ * dU (j - 1) + τ * dU (j - 2)) := by
          dsimp [b]; ring
      _ ≤ τ * (K + c_b0) + c_b1 * M₀ ^ 2 * (2 * (τ * C_A + √τ * C_A)) := add_le_add le_rfl hb_prod
      _ = τ * A₁ + A₂ * √τ := by rw [hA1, hA2]; ring
      _ ≤ 1 / 2 := by linarith only [hτ_A1, hτ_A2]
  · have hs1 : ∑ i ∈ Finset.Icc 1 N, τ * (K + b i) = ∑ i ∈ Finset.Icc 1 N, τ * (K + c_b0) +
        c_b1 * B₀ * (∑ i ∈ Finset.Icc 1 N, τ * dU (i - 1) +
          ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [b]; ring
    have hs_const : ∑ i ∈ Finset.Icc 1 N, τ * (K + c_b0) = S * (K + c_b0) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, hNT]
    have hsum12 : ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 1) +
        ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 2) ≤ (3 * S + 2 * √S * C_A) * B₀ := by
      have : (S + √S * C_A) * B₀ + (2 * S + √S * C_A) * B₀ = (3 * S + 2 * √S * C_A) * B₀ := by
        ring
      linarith only [hsum1, hsum2, this]
    have h3pos : 0 ≤ 3 * S + 2 * √S * C_A := add_nonneg (mul_nonneg (by norm_num) hS.le)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg S)) hCA0)
    have hmul12 : c_b1 * B₀ * (∑ i ∈ Finset.Icc 1 N, τ * dU (i - 1) +
        ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 2)) ≤ c_b1 * M₀ ^ 2 * (3 * S + 2 * √S * C_A) :=
      ((mul_le_mul_of_nonneg_left hsum12 (mul_nonneg hc_nn.2.1 hB₀)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hBM 2)
          hc_nn.2.1) h3pos)
    rw [hs1, hs_const, hsum_ab]; exact add_le_add le_rfl hmul12
  · have hs1 : ∑ i ∈ Finset.Icc 1 N, τ * r i = ∑ i ∈ Finset.Icc 1 N, τ * (c_r0 * B₀) +
        c_r1 * B₀ ^ 2 * ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 2) +
        c_r2 * ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 1) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [r]; ring
    have hs_const : ∑ i ∈ Finset.Icc 1 N, τ * (c_r0 * B₀) = S * c_r0 * B₀ := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, hNT]; ring
    have h2pos : 0 ≤ 2 * S + √S * C_A := add_nonneg (mul_nonneg (by norm_num) hS.le)
      (mul_nonneg (Real.sqrt_nonneg S) hCA0)
    have ht_r1 : c_r1 * B₀ ^ 2 * ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 2) ≤
        c_r1 * M₀ ^ 2 * (2 * S + √S * C_A) * B₀ :=
      ((mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hc_nn.2.2.2.1 (sq_nonneg B₀))).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hBM 2) hc_nn.2.2.2.1) h2pos) hB₀)
    have ht_r2 : c_r2 * ∑ i ∈ Finset.Icc 1 N, τ * dU (i - 1) ≤ c_r2 * (S + √S * C_A) * B₀ :=
      (mul_le_mul_of_nonneg_left hsum1 hc_nn.2.2.2.2).trans_eq (by ring)
    rw [hs1, hs_const, hsum_r]
    exact (add_le_add (add_le_add le_rfl ht_r1) ht_r2).trans_eq (by ring)

private lemma rotheD_stepB_gronwall
    {S τ χ K e1 sum_ab sum_r C₀ C_D C_B B₀ : ℝ} {N k : ℕ} {b r z dD2 : ℕ → ℝ}
    (hS : 0 < S) (hχ : 0 < χ) (hN : 0 < N) (hτ : 0 < τ) (hτ_def : τ = S / N) (hkN : k ≤ N)
    (hK : 0 < K) (hB₀ : 0 ≤ B₀) (hsum_ab_nn : 0 ≤ sum_ab)
    (hsum_r_nn0 : 0 ≤ sum_r) (hCD_nn : 0 ≤ C_D)
    (hCD_eq : C_D = Real.exp (2 * sum_ab) * (e1 * C₀ + 2 * sum_r))
    (hCB_eq : C_B = max C_D (√(((1 / 2) * Real.exp 1 * C₀ ^ 2 +
      S * K * C_D ^ 2 + C_D * (C_D * sum_ab + sum_r)) / χ)))
    (hb_nn : ∀ j, 0 ≤ τ * b j) (hr_nn : ∀ j, 0 ≤ τ * r j)
    (hτ_ab : ∀ j ∈ Finset.Icc 1 N, τ * (K + b j) ≤ 1 / 2)
    (hsum_ab_bd : ∑ i ∈ Finset.Icc 1 N, τ * (K + b i) ≤ sum_ab)
    (hsum_r_bd : ∑ i ∈ Finset.Icc 1 N, τ * r i ≤ sum_r * B₀)
    (hz_nn : ∀ m, 0 ≤ z m) (hz0_bd : z 0 ≤ e1 * C₀ * B₀) (he1_sq : e1 ^ 2 = Real.exp 1)
    (hD_both : ∀ j ∈ Finset.Icc 1 N,
      (1 - τ * K) * z j ≤ (1 + τ * b j) * z (j - 1) + τ * r j ∧
        τ * χ * dD2 j ≤ (1 / 2) * (z (j - 1) ^ 2 - z j ^ 2) + τ * K * z j ^ 2 +
          τ * (b j * z (j - 1) + r j) * z j) :
    z k ≤ C_B * B₀ ∧ ∑ j ∈ Finset.Icc 1 k, τ * dD2 j ≤ C_B ^ 2 * B₀ ^ 2 := by
  have hS_bd_sum : ∀ m ≤ N, ∑ i ∈ Finset.Icc 1 m, τ * (K + b i) ≤ sum_ab := fun m hm ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm) fun i _ _ ↦ by
      rw [mul_add]; exact add_nonneg (mul_nonneg hτ.le hK.le) (hb_nn i)).trans hsum_ab_bd
  have hsum_r_m : ∀ m ≤ N, ∑ i ∈ Finset.Icc 1 m, τ * r i ≤ sum_r * B₀ := fun m hm ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
      fun i _ _ ↦ hr_nn i).trans hsum_r_bd
  have hgron := step_inhom_gronwall_bound (τ := τ) (a := fun _ ↦ K) (b := b) (r := r) (z := z)
    (n := N) (fun _ _ ↦ mul_nonneg hτ.le hK.le) (fun j _ ↦ hb_nn j) hτ_ab (fun j _ ↦ hr_nn j)
    (fun m _ ↦ hz_nn m) (fun j hj ↦ (hD_both j hj).1)
  have hz_bd : ∀ m ≤ N, z m ≤ C_D * B₀ := fun m hm ↦ by
    have h1 : Real.exp (2 * ∑ j ∈ Finset.Icc 1 m, τ * (K + b j)) ≤ Real.exp (2 * sum_ab) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS_bd_sum m hm) (by norm_num))
    have h2 : z 0 + 2 * ∑ j ∈ Finset.Icc 1 m, τ * r j ≤ (e1 * C₀ + 2 * sum_r) * B₀ :=
      (add_le_add hz0_bd (mul_le_mul_of_nonneg_left (hsum_r_m m hm) (by norm_num))).trans_eq
        (by ring)
    have hnn : 0 ≤ z 0 + 2 * ∑ j ∈ Finset.Icc 1 m, τ * r j := add_nonneg (hz_nn 0)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hr_nn i))
    exact ((hgron m hm).trans (mul_le_mul h1 h2 hnn (Real.exp_pos _).le)).trans_eq
      (by rw [hCD_eq]; ring)
  refine ⟨(hz_bd k hkN).trans (mul_le_mul_of_nonneg_right (hCB_eq ▸ le_max_left _ _) hB₀), ?_⟩
  have hstep_sum : ∀ j ∈ Finset.Icc 1 k, τ * χ * dD2 j ≤
      (1 / 2) * (z (j - 1) ^ 2 - z j ^ 2) + τ * K * (C_D * B₀) ^ 2 +
      ((C_D * B₀) ^ 2 * (τ * b j) + (C_D * B₀) * (τ * r j)) := fun j hj ↦ by
    have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2.trans hkN
    have h2 := (hD_both j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, hjN⟩)).2
    have hzj := hz_bd j hjN; have hzjm := hz_bd (j - 1) (by omega)
    have hK_bd : τ * K * z j ^ 2 ≤ τ * K * (C_D * B₀) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz_nn j) hzj 2) (mul_nonneg hτ.le hK.le)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hzjm (hb_nn j)) hzj (hz_nn j)
      (mul_nonneg (hb_nn j) (mul_nonneg hCD_nn hB₀))
    have h2' := mul_le_mul_of_nonneg_left hzj (hr_nn j)
    have hbr_bd : τ * (b j * z (j - 1) + r j) * z j ≤
        (C_D * B₀) ^ 2 * (τ * b j) + (C_D * B₀) * (τ * r j) := by linarith only [h1, h2']
    linarith only [h2, hK_bd, hbr_bd]
  have hkS : (k : ℝ) * τ ≤ S := by
    rw [hτ_def]; exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkN)
      (div_nonneg hS.le (Nat.cast_nonneg N))).trans_eq
      (mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne'))
  have htele : ∑ j ∈ Finset.Icc 1 k, (1 / 2) * (z (j - 1) ^ 2 - z j ^ 2) ≤
      (1 / 2) * Real.exp 1 * C₀ ^ 2 * B₀ ^ 2 := by
    rw [← Finset.mul_sum, sum_tau_sub_telescope (fun i ↦ z i ^ 2) k]
    have hz02 : z 0 ^ 2 ≤ Real.exp 1 * C₀ ^ 2 * B₀ ^ 2 := by
      calc z 0 ^ 2 ≤ (e1 * C₀ * B₀) ^ 2 := pow_le_pow_left₀ (hz_nn 0) hz0_bd 2
        _ = Real.exp 1 * C₀ ^ 2 * B₀ ^ 2 := by rw [mul_pow, mul_pow, he1_sq]
    linarith only [hz02, sq_nonneg (z k)]
  have hK_sum : ∑ j ∈ Finset.Icc 1 k, τ * K * (C_D * B₀) ^ 2 ≤ S * K * C_D ^ 2 * B₀ ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (k : ℝ) * (τ * K * (C_D * B₀) ^ 2) = ((k : ℝ) * τ) * (K * (C_D * B₀) ^ 2) := by ring
      _ ≤ S * (K * (C_D * B₀) ^ 2) :=
          mul_le_mul_of_nonneg_right hkS (mul_nonneg hK.le (sq_nonneg (C_D * B₀)))
      _ = S * K * C_D ^ 2 * B₀ ^ 2 := by ring
  have hsum_b : ∑ j ∈ Finset.Icc 1 k, τ * b j ≤ sum_ab :=
    (Finset.sum_le_sum fun j _ ↦ le_of_le_of_eq (le_add_of_nonneg_left (mul_nonneg hτ.le hK.le))
      (by ring : τ * K + τ * b j = τ * (K + b j))).trans (hS_bd_sum k hkN)
  have hbr_sum : ∑ j ∈ Finset.Icc 1 k, ((C_D * B₀) ^ 2 * (τ * b j) + (C_D * B₀) * (τ * r j)) ≤
      C_D * (C_D * sum_ab + sum_r) * B₀ ^ 2 := by
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.Icc 1 k, (C_D * B₀) ^ 2 * (τ * b j) ≤ (C_D * B₀) ^ 2 * sum_ab := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_b (sq_nonneg (C_D * B₀))
    have hs2 : ∑ j ∈ Finset.Icc 1 k, (C_D * B₀) * (τ * r j) ≤ (C_D * B₀) * (sum_r * B₀) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum_r_m k hkN) (mul_nonneg hCD_nn hB₀)
    linarith only [hs1, hs2, show (C_D * B₀) ^ 2 * sum_ab + C_D * B₀ * (sum_r * B₀) =
      C_D * (C_D * sum_ab + sum_r) * B₀ ^ 2 by ring]
  have hnum : 0 ≤ ((1 / 2) * Real.exp 1 * C₀ ^ 2 + S * K * C_D ^ 2 +
      C_D * (C_D * sum_ab + sum_r)) / χ := div_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) (sq_nonneg C₀))
    (mul_nonneg (mul_nonneg hS.le hK.le) (sq_nonneg C_D)))
    (mul_nonneg hCD_nn (add_nonneg (mul_nonneg hCD_nn hsum_ab_nn) hsum_r_nn0))) hχ.le
  have hsum_chi : ∑ j ∈ Finset.Icc 1 k, τ * dD2 j ≤
      (((1 / 2) * Real.exp 1 * C₀ ^ 2 + S * K * C_D ^ 2 +
        C_D * (C_D * sum_ab + sum_r)) / χ) * B₀ ^ 2 := by
    have hs_eq : χ * ∑ j ∈ Finset.Icc 1 k, τ * dD2 j = ∑ j ∈ Finset.Icc 1 k, τ * χ * dD2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have htot := Finset.sum_le_sum hstep_sum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hs_eq] at htot
    rw [div_mul_eq_mul_div, le_div_iff₀ hχ, mul_comm]
    exact (htot.trans (add_le_add (add_le_add htele hK_sum) hbr_sum)).trans_eq (by ring)
  have hCB_sq : ((1 / 2) * Real.exp 1 * C₀ ^ 2 + S * K * C_D ^ 2 +
      C_D * (C_D * sum_ab + sum_r)) / χ ≤ C_B ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hCB_eq ▸ le_max_right _ _) 2
    rwa [Real.sq_sqrt hnum] at hsq
  exact hsum_chi.trans (mul_le_mul_of_nonneg_right hCB_sq (sq_nonneg B₀))

theorem rotheD_stepB_bounds (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (γ M₀ : ℝ) :
    ∃ (N₀ : ℕ) (C_B : ℝ), 0 < N₀ ∧ 0 ≤ C_B ∧ ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ),
      N₀ ≤ N → ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      ∀ k ≤ N,
        √(weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N k)) ≤ C_B * B₀ ∧
        √(l2SqNorm (rotheD α β γ χ T u₀ N k)) ≤ C_B * B₀ ∧
        ∑ j ∈ Finset.Icc 1 k,
          (reparamHorizon α β T / N) * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)) ≤
          C_B ^ 2 * B₀ ^ 2 := by
  let S := reparamHorizon α β T
  have hS : 0 < S := reparamHorizon_pos hT hw hα hβ
  obtain ⟨Mγ, hMγ0, hγ_bd⟩ := exists_c2_bounds_reparamGamma hT hw hα hβ γ
  obtain ⟨Mη, hMη0, hη_bd⟩ := exists_c2_bounds_reparamEta hT hw hα hβ
  obtain ⟨ML, hML0, hL_bd⟩ := exists_c2_bounds_reparamL hT hw hα hβ
  have hbd_all : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hγ_bd s hs).1, (hη_bd s hs).1, fun x hx ↦ (hL_bd x hx s hs).1⟩
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦ ⟨(hbd_all s hs).1, (hbd_all s hs).2.2⟩
  obtain ⟨C₀, hC₀, hV0_bd⟩ := rotheInitVel_norm_bounds α β γ χ M₀
  obtain ⟨C_A', hCA'0, hstepA⟩ := rotheU_stepA_bounds hT hχ hw hα hβ hMγ0 hML0 hbd_UL
  let C_A := max 1 C_A'; have hCA1 : 1 ≤ C_A := le_max_left _ _
  have hCA0 : 0 ≤ C_A := zero_le_one.trans hCA1
  obtain ⟨C_u2, hCu2, hdu2⟩ := rotheU_d2_by_D (γ := γ) hT hχ hw hα hβ hMγ0 hML0 hMη0 hbd_all
  let K := rotheThreshold χ Mγ ML; have hK : 0 < K := rotheThreshold_pos hχ Mγ ML
  let e1 := √(Real.exp 1)
  let c_b0 := e1 * Mγ * C_u2 * C_A ^ 2; let c_b1 := e1 * 4 * Mη * C_A
  let c_r0 := e1 * Mγ * C_u2 * C_A ^ 2; let c_r1 := e1 * (Mγ * C_u2 * C_A ^ 2 + 2 * Mη * C_A ^ 2)
  let c_r2 := e1 * ML
  have hc_nn : 0 ≤ c_b0 ∧ 0 ≤ c_b1 ∧ 0 ≤ c_r0 ∧ 0 ≤ c_r1 ∧ 0 ≤ c_r2 :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  let A₁ := K + c_b0 + 2 * c_b1 * M₀ ^ 2 * C_A; let A₂ := 2 * c_b1 * M₀ ^ 2 * C_A
  have hA2_nn : 0 ≤ A₂ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc_nn.2.1)
    (sq_nonneg M₀)) hCA0
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (4 * S * A₁) (16 * S * A₂ ^ 2))
  let N₀ := max 1 N₁; have hN₀_pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨sum_ab, hsum_ab_nn, hsum_ab⟩ :
      ∃ x, 0 ≤ x ∧ x = S * (K + c_b0) + c_b1 * M₀ ^ 2 * (3 * S + 2 * √S * C_A) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨sum_r, hsum_r_nn0, hsum_r⟩ : ∃ x, 0 ≤ x ∧
      x = S * c_r0 + c_r1 * M₀ ^ 2 * (2 * S + √S * C_A) + c_r2 * (S + √S * C_A) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_D, hCD_nn, hCD_eq⟩ : ∃ x, 0 ≤ x ∧ x = Real.exp (2 * sum_ab) * (e1 * C₀ + 2 * sum_r) :=
    ⟨_, by positivity, rfl⟩
  let C_B := max C_D (√(((1 / 2) * Real.exp 1 * C₀ ^ 2 +
    S * K * C_D ^ 2 + C_D * (C_D * sum_ab + sum_r)) / χ))
  refine ⟨N₀, C_B, hN₀_pos, hCD_nn.trans (le_max_left _ _),
    fun N u₀ B₀ hNN₀ hu₀ hc0 hc1 hB₀ hBM hbd_u k hkN ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀_pos hNN₀
  have hN_gt : max (4 * S * A₁) (16 * S * A₂ ^ 2) < (N : ℝ) :=
    hN₁.trans_le (Nat.cast_le.2 ((le_max_right 1 N₁).trans hNN₀))
  let τ := S / N; have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hτ_A1 : τ * A₁ ≤ 1 / 4 := by
    rw [show τ * A₁ = (S * A₁) / N by dsimp [τ]; ring, div_le_iff₀ (Nat.cast_pos.2 hN)]
    linarith only [(le_max_left _ _).trans_lt hN_gt]
  have hτ_A2 : A₂ * √τ ≤ 1 / 4 := by
    have hsq : (A₂ * √τ) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hτ.le, show A₂ ^ 2 * τ = (S * A₂ ^ 2) / N by dsimp [τ]; ring,
        div_le_iff₀ (Nat.cast_pos.2 hN)]
      linarith only [(le_max_right _ _).trans_lt hN_gt]
    simpa only [Real.sqrt_sq (mul_nonneg hA2_nn (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using Real.sqrt_le_sqrt hsq
  have hsmall : τ * K ≤ 1 / 2 := by
    have hKA1 : K ≤ A₁ := by
      dsimp [A₁]
      linarith only [hc_nn.1, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        hc_nn.2.1) (sq_nonneg M₀)) hCA0]
    exact (mul_le_mul_of_nonneg_left hKA1 hτ.le).trans (hτ_A1.trans (by norm_num))
  have hU_step := hstepA N u₀ B₀ hN hsmall hu₀ hB₀ hbd_u
  have hU_l2 : ∀ m ≤ N, √(l2SqNorm (rotheU α β γ χ T u₀ N m)) ≤ C_A * B₀ := fun m hm ↦
    (hU_step m hm).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_A') hB₀)
  let dU : ℕ → ℝ := fun i ↦ √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N i)))
  have hdU_nn : ∀ i, 0 ≤ dU i := fun _ ↦ Real.sqrt_nonneg _
  have hdU0 : dU 0 ≤ B₀ := by
    dsimp [dU]; rw [rotheU_zero]
    have h1c : ContinuousOn (deriv u₀) (Icc 0 1) := by
      simpa only [iteratedDeriv_one] using
        (contDiff_iteratedDeriv_of_add (n := 1) (m := 5) hu₀).continuous.continuousOn
    exact sqrt_l2SqNorm_le_const hB₀ h1c fun x hx ↦ by
      simpa [iteratedDeriv_one] using hbd_u 1 (by norm_num) x hx
  have hCA_sq : C_A' ^ 2 ≤ C_A ^ 2 := pow_le_pow_left₀ hCA'0 (le_max_right 1 C_A') 2
  have hsum_CA : ∑ j ∈ Finset.Icc 1 N, τ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) ≤
      (C_A * B₀) ^ 2 :=
    ((hU_step N le_rfl).2.2.trans (mul_le_mul_of_nonneg_right hCA_sq (sq_nonneg B₀))).trans_eq
      (by ring)
  have hdU_sum_N : ∑ i ∈ Finset.Icc 1 N, τ * dU i ≤ √S * C_A * B₀ := by
    have hcs := sum_tau_sqrt_le hτ.le (fun j ↦ l2SqNorm_nonneg (deriv (rotheU α β γ χ T u₀ N j))) N
    rw [show (N : ℝ) * τ = S from mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')] at hcs
    have hrt := (Real.sqrt_le_sqrt hsum_CA).trans_eq (Real.sqrt_sq (mul_nonneg hCA0 hB₀))
    exact hcs.trans ((mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg S)).trans_eq (by ring))
  have hdU_single : ∀ i ≤ N, τ * dU i ≤ (τ * C_A + √τ * C_A) * B₀ := fun i hiN ↦ by
    cases i with
    | zero =>
      calc τ * dU 0 ≤ τ * B₀ := mul_le_mul_of_nonneg_left hdU0 hτ.le
        _ ≤ τ * C_A * B₀ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hτ.le hCA1) hB₀
        _ ≤ (τ * C_A + √τ * C_A) * B₀ := by
            linarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg τ) hCA0) hB₀]
    | succ m =>
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ τ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)))
        (fun j _ ↦ mul_nonneg hτ.le (l2SqNorm_nonneg _)) (Finset.mem_Icc.2 ⟨Nat.succ_pos m, hiN⟩)
      have hsq : (τ * dU (m + 1)) ^ 2 ≤ (√τ * C_A * B₀) ^ 2 := by
        calc (τ * dU (m + 1)) ^ 2 = τ * (τ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N (m + 1)))) := by
              rw [mul_pow, Real.sq_sqrt (l2SqNorm_nonneg _)]; ring
          _ ≤ τ * (C_A * B₀) ^ 2 := mul_le_mul_of_nonneg_left (hsingle.trans hsum_CA) hτ.le
          _ = (√τ * C_A * B₀) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
      have hle := (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg τ) hCA0) hB₀))
      rw [Real.sqrt_sq (mul_nonneg hτ.le (hdU_nn _))] at hle
      linarith only [hle, mul_nonneg (mul_nonneg hτ.le hCA0) hB₀]
  let z : ℕ → ℝ := fun m ↦ √(weightedL2SqNorm Real.exp (rotheD α β γ χ T u₀ N m))
  have hz0_bd : z 0 ≤ e1 * C₀ * B₀ := by
    dsimp [z]; rw [rotheD_zero]
    have hV0c : ContinuousOn (rotheInitVel α β γ χ u₀) (Icc 0 1) :=
      (contDiff_rotheInitVel hu₀).continuous.continuousOn
    have hl2 : √(l2SqNorm (rotheInitVel α β γ χ u₀)) ≤ C₀ * B₀ := sqrt_l2SqNorm_le_const
      (mul_nonneg hC₀ hB₀) hV0c fun x hx ↦ hV0_bd u₀ B₀ hu₀ hB₀ hBM hbd_u 0 (by norm_num) x hx
    exact (sqrt_weighted_le_l2SqNorm hV0c).trans
      ((mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)).trans_eq (by dsimp [e1]; ring))
  let b : ℕ → ℝ := fun j ↦ c_b0 + c_b1 * B₀ * (dU (j - 1) + dU (j - 2))
  let r : ℕ → ℝ := fun j ↦ c_r0 * B₀ + c_r1 * B₀ ^ 2 * dU (j - 2) + c_r2 * dU (j - 1)
  obtain ⟨hb_nn, hr_nn, hτ_ab, hsum_ab_bd, hsum_r_bd⟩ := rotheD_stepB_coeff_sums hS hN hτ rfl
    hCA1 hB₀ hBM hc_nn rfl rfl hsum_ab hsum_r hτ_A1 hτ_A2 hdU_nn hdU0 hdU_sum_N hdU_single
  have hD_both : ∀ j ∈ Finset.Icc 1 N,
      (1 - τ * K) * z j ≤ (1 + τ * b j) * z (j - 1) + τ * r j ∧
        τ * χ * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)) ≤
          (1 / 2) * (z (j - 1) ^ 2 - z j ^ 2) + τ * K * z j ^ 2 +
          τ * (b j * z (j - 1) + r j) * z j := fun j hj ↦ by
    have hstep := rotheD_stepB_one_step hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hMη0 hCA1 hB₀
      hCu2 hbd_all (fun s hs ↦ (hγ_bd s hs).2.1) (fun s hs ↦ (hη_bd s hs).2.1)
      (fun x hx s hs ↦ (hL_bd x hx s hs).2.1) hsmall hU_l2
      (hdu2 N u₀ B₀ C_A hN hsmall hu₀ hc0 hB₀ hCA1 hbd_u hU_l2)
      (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
    simpa only [show b j = e1 * Mγ * C_u2 * C_A ^ 2 +
        e1 * 4 * Mη * C_A * B₀ * (dU (j - 1) + dU (j - 2)) by dsimp [b, c_b0, c_b1],
      show r j = e1 * Mγ * C_u2 * C_A ^ 2 * B₀ +
        e1 * (Mγ * C_u2 * C_A ^ 2 + 2 * Mη * C_A ^ 2) * B₀ ^ 2 * dU (j - 2) +
        e1 * ML * dU (j - 1) by dsimp [r, c_r0, c_r1, c_r2]] using hstep
  have hgr := rotheD_stepB_gronwall (b := b) (r := r) (z := z)
    (dD2 := fun j ↦ l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)))
    hS hχ hN hτ rfl hkN hK hB₀ hsum_ab_nn hsum_r_nn0 hCD_nn hCD_eq rfl hb_nn hr_nn hτ_ab
    hsum_ab_bd hsum_r_bd (fun _ ↦ Real.sqrt_nonneg _) hz0_bd (Real.sq_sqrt (Real.exp_pos 1).le)
    hD_both
  have hDk_reg := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
  exact ⟨hgr.1, (sqrt_l2SqNorm_le_weighted hDk_reg.1).trans hgr.1, hgr.2⟩

end StepBBounds
end Papers.arxiv_2406_18793
