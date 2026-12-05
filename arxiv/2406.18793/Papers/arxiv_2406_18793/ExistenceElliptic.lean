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

public import Papers.arxiv_2406_18793.ExistenceStepB

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `H³` Elliptic Bounds for `U_k`, `D_k`, and Initial Step C Bounds `W₁`, `W₂` (`arXiv:2406.18793`)

Telescoping `L²` and `H³`/`L∞` bounds for `rotheU`, conditional elliptic `H³` bounds for `rotheD`
in terms of `rotheW`, and initial Step C estimates for `W₁` and `W₂`, under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section EllipticH3
variable {α₀ β₀ γ χ T Mγ ML Mη : ℝ} {α β : ℝ → ℝ}

theorem l2SqNorm_congr_Icc {f g : ℝ → ℂ} (h : ∀ x ∈ Icc 0 1, f x = g x) :
    l2SqNorm f = l2SqNorm g := by
  simp only [l2SqNorm_apply]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; rw [h x hx]

theorem sqrt_l2SqNorm_le_of_pointwise {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContinuousOn f (Icc 0 1)) (hbd : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ M) :
    √(l2SqNorm f) ≤ M := by
  refine Real.sqrt_le_iff.2 ⟨hM, ?_⟩
  rw [l2SqNorm_apply]
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((hf.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one) intervalIntegrable_const
    fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2
  simpa using hm

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1)) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) (Icc 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 1))
  | @insert a s has ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert has
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem sqrt_l2SqNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1)) :
    √(l2SqNorm (fun x ↦ ∑ i ∈ s, f i x)) ≤ ∑ i ∈ s, √(l2SqNorm (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2SqNorm_apply]
  | @insert a s has ih =>
    have hfc : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) (Icc 0 1) :=
      continuousOn_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha : ContinuousOn (f a) (Icc 0 1) := hf a (Finset.mem_insert_self a s)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert has
    rw [heq, Finset.sum_insert has]
    exact (sqrt_l2SqNorm_add_le ha hfc).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

theorem rotheU_deriv_telescope {u₀ : ℝ → ℂ} {N : ℕ} (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    deriv (rotheU α β γ χ T u₀ N k) x =
      deriv u₀ x + ∑ j ∈ Finset.Icc 1 k,
        ((reparamHorizon α β T / N : ℝ) : ℂ) * deriv (rotheD α β γ χ T u₀ N j) x := by
  induction k with
  | zero => simp [rotheU_zero]
  | succ k ih =>
    have hτ : ((reparamHorizon α β T / N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (div_pos (reparamHorizon_pos hT hw hα hβ) (Nat.cast_pos.2 hN)).ne'
    have hd := sub_div_derivs_on_Icc (c := ((reparamHorizon α β T / N : ℝ) : ℂ))
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (k + 1))
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k) hx
    have hfn : rotheD α β γ χ T u₀ N (k + 1) = fun y ↦
        (rotheU α β γ χ T u₀ N (k + 1) y - rotheU α β γ χ T u₀ N k y) /
          ((reparamHorizon α β T / N : ℝ) : ℂ) :=
      funext (rotheD_succ α β γ χ T u₀ N k)
    have hmul : ((reparamHorizon α β T / N : ℝ) : ℂ) *
        deriv (rotheD α β γ χ T u₀ N (k + 1)) x =
        deriv (rotheU α β γ χ T u₀ N (k + 1)) x - deriv (rotheU α β γ χ T u₀ N k) x := by
      rw [hfn, hd.1, mul_div_cancel₀ _ hτ]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ← add_assoc, ← ih, hmul]; ring

theorem rotheU_h3_bounds (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hMη0 : 0 ≤ Mη)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    {M₀ C_A C_B : ℝ} (hCA0 : 0 ≤ C_A) (hCB0 : 0 ≤ C_B) :
    ∃ C_U ≥ 1, ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ), 0 < N →
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 →
      ContDiff ℝ 6 u₀ → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      (∀ m ≤ N, √(l2SqNorm (rotheU α β γ χ T u₀ N m)) ≤ C_A * B₀) →
      (∀ m ≤ N, √(l2SqNorm (rotheD α β γ χ T u₀ N m)) ≤ C_B * B₀) →
      (∑ j ∈ Finset.Icc 1 N,
        (reparamHorizon α β T / N) * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j)) ≤
        C_B ^ 2 * B₀ ^ 2) →
      ∀ k ≤ N,
        (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N k x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N k) x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x‖ ≤ C_U * B₀) ∧
        √(l2SqNorm (iteratedDeriv 2 (rotheU α β γ χ T u₀ N k))) ≤ C_U * B₀ ∧
        √(l2SqNorm (iteratedDeriv 3 (rotheU α β γ χ T u₀ N k))) ≤ C_U * B₀ := by
  let S := reparamHorizon α β T
  have hS := reparamHorizon_pos hT hw hα hβ
  let C_U1 := 1 + √S * C_B
  let C_U0 := C_A + C_U1
  let E := √(ellipticAbsorbConst χ Mγ ML)
  let C_G := C_B + Mη * (C_U0 * M₀) ^ 2 * C_A
  let C_ell := E * (C_A + C_G)
  let C_U := max 1 (max C_U0 (max (C_U1 + C_ell) C_ell))
  refine ⟨C_U, le_max_left _ _,
    fun N u₀ B₀ hN hsmall hu₀ hB₀ hBM hbd_u hU_l2 hD_l2 hD_sum k hkN ↦ ?_⟩
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hbd s hs).1, (hbd s hs).2.2⟩
  let τ := S / N
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hU_d1 : ∀ m ≤ N, √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N m))) ≤ C_U1 * B₀ :=
    fun m hm ↦ by
      let g : ℝ → ℂ := fun x ↦ deriv u₀ x +
        ∑ j ∈ Finset.Icc 1 m, (τ : ℂ) * deriv (rotheD α β γ χ T u₀ N j) x
      rw [l2SqNorm_congr_Icc (f := deriv (rotheU α β γ χ T u₀ N m)) (g := g)
        fun x hx ↦ rotheU_deriv_telescope hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall m hx]
      have hu1c : ContinuousOn (deriv u₀) (Icc 0 1) := by
        simpa only [iteratedDeriv_one] using
          (contDiff_iteratedDeriv_of_add (n := 1) (m := 5) hu₀).continuous.continuousOn
      have hdc : ∀ j ∈ Finset.Icc 1 m,
          ContinuousOn (fun x ↦ (τ : ℂ) * deriv (rotheD α β γ χ T u₀ N j) x) (Icc 0 1) :=
        fun j _ ↦ continuousOn_const.mul (c3_reg_of_contDiffOn_Ioo
          (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall j)).2.1
      have hadd := sqrt_l2SqNorm_add_le hu1c (continuousOn_finset_sum' _ _ hdc)
      have hsum := sqrt_l2SqNorm_sum_le (Finset.Icc 1 m) _ hdc
      have hu1_bd : √(l2SqNorm (deriv u₀)) ≤ B₀ :=
        sqrt_l2SqNorm_le_of_pointwise hB₀ hu1c fun x hx ↦ by
          simpa [iteratedDeriv_one] using hbd_u 1 (by norm_num) x hx
      have hsub_sum : ∑ j ∈ Finset.Icc 1 m,
            √(l2SqNorm (fun x ↦ (τ : ℂ) * deriv (rotheD α β γ χ T u₀ N j) x)) ≤
          ∑ j ∈ Finset.Icc 1 N, τ * √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N j))) := by
        have hcongr : ∑ j ∈ Finset.Icc 1 m,
              √(l2SqNorm (fun x ↦ (τ : ℂ) * deriv (rotheD α β γ χ T u₀ N j) x)) =
            ∑ j ∈ Finset.Icc 1 m, τ * √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
          fun j _ _ ↦ mul_nonneg hτ.le (Real.sqrt_nonneg _)
      have hcs := sum_tau_sqrt_le hτ.le
        (fun j ↦ l2SqNorm_nonneg (deriv (rotheD α β γ χ T u₀ N j))) N
      have hNT : (N : ℝ) * τ = S := mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')
      rw [hNT] at hcs
      have hrt : √(∑ j ∈ Finset.Icc 1 N, τ * l2SqNorm (deriv (rotheD α β γ χ T u₀ N j))) ≤
          C_B * B₀ :=
        (Real.sqrt_le_sqrt (hD_sum.trans_eq (by ring))).trans_eq
          (Real.sqrt_sq (mul_nonneg hCB0 hB₀))
      have htail : ∑ j ∈ Finset.Icc 1 N, τ * √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N j))) ≤
          √S * (C_B * B₀) :=
        hcs.trans (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg S))
      calc √(l2SqNorm g) ≤ √(l2SqNorm (deriv u₀)) + _ := hadd
        _ ≤ B₀ + ∑ j ∈ Finset.Icc 1 m, _ := add_le_add hu1_bd hsum
        _ ≤ B₀ + √S * (C_B * B₀) := add_le_add le_rfl (hsub_sum.trans htail)
        _ = C_U1 * B₀ := by dsimp [C_U1]; ring
  have hU_linf : ∀ m ≤ N, ∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U0 * B₀ :=
    fun m hm x hx ↦ by
      have hm_reg := c3_reg_of_contDiffOn_Ioo
        (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall m)
      have hag := norm_le_sqrt_l2_add_deriv hm_reg.1 hm_reg.2.1
        (fun y hy ↦ (hm_reg.2.2.2.2 y (Ioo_subset_Icc_self hy)).1) hx
      calc ‖rotheU α β γ χ T u₀ N m x‖
          ≤ √(l2SqNorm (rotheU α β γ χ T u₀ N m)) +
              √(l2SqNorm (deriv (rotheU α β γ χ T u₀ N m))) := hag
        _ ≤ C_A * B₀ + C_U1 * B₀ := add_le_add (hU_l2 m hm) (hU_d1 m hm)
        _ = C_U0 * B₀ := by dsimp [C_U0]; ring
  have hCU1 : 1 ≤ C_U := le_max_left _ _
  have hCU0 : C_U0 ≤ C_U := (le_max_left _ _).trans (le_max_right _ _)
  have hCU1ell : C_U1 + C_ell ≤ C_U :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCell : C_ell ≤ C_U :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  cases k with
  | zero =>
    rw [rotheU_zero]
    have h2c : ContinuousOn (iteratedDeriv 2 u₀) (Icc 0 1) :=
      (contDiff_iteratedDeriv_of_add (n := 2) (m := 4) hu₀).continuous.continuousOn
    have h3c : ContinuousOn (iteratedDeriv 3 u₀) (Icc 0 1) :=
      (contDiff_iteratedDeriv_of_add (n := 3) (m := 3) hu₀).continuous.continuousOn
    refine ⟨fun x hx ↦ (hbd_u 0 (by norm_num) x hx).trans (le_mul_of_one_le_left hB₀ hCU1),
      fun x hx ↦ ?_,
      fun x hx ↦ (hbd_u 2 (by norm_num) x hx).trans (le_mul_of_one_le_left hB₀ hCU1),
      (sqrt_l2SqNorm_le_of_pointwise hB₀ h2c fun x hx ↦ hbd_u 2 (by norm_num) x hx).trans
        (le_mul_of_one_le_left hB₀ hCU1),
      (sqrt_l2SqNorm_le_of_pointwise hB₀ h3c fun x hx ↦ hbd_u 3 (by norm_num) x hx).trans
        (le_mul_of_one_le_left hB₀ hCU1)⟩
    simpa [iteratedDeriv_one] using
      (hbd_u 1 (by norm_num) x hx).trans (le_mul_of_one_le_left hB₀ hCU1)
  | succ m =>
    have hmN : m ≤ N := Nat.le_of_succ_le hkN
    let U := rotheU α β γ χ T u₀ N (m + 1)
    let V := rotheU α β γ χ T u₀ N m
    let D := rotheD α β γ χ T u₀ N (m + 1)
    let s := gridTime S N (m + 1)
    have hs := gridTime_mem hS.le N (m + 1)
    let G : ℝ → ℂ := fun x ↦
      -Complex.I * D x + (reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ) * U x
    have hU_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (m + 1))
    have hV_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall m)
    have hD_reg := c3_reg_of_contDiffOn_Ioo
      (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (m + 1))
    have hU_sol := isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ hN hw hα hβ
      hu₀.continuous.continuousOn hMγ0 hML0 hbd_UL hsmall m)
    have hGc : ContinuousOn G (Icc 0 1) := (continuousOn_const.mul hD_reg.1).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hV_reg.1.norm.pow 2))).mul hU_reg.1)
    have hpde : ∀ x ∈ Icc 0 1, Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
        (reparamGamma α β γ T s : ℂ) * iteratedDeriv 2 U x =
        -Complex.I * (reparamL α β T x s : ℂ) * deriv U x + G x := fun x hx ↦ by
      have heq := rotheD_eq_pde hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (m + 1) hx
      rw [rotheV_succ] at heq
      dsimp only [G, U, V, D, s]; linear_combination heq
    have hell := elliptic_d2_absorption hχ (hbd s hs).1 (hbd s hs).2.2
      hU_reg.1 hU_reg.2.1 hU_reg.2.2.1 hU_reg.2.2.2.1 hU_reg.2.2.2.2
      hU_sol.2.2.2.2.2.1 hU_sol.2.2.2.2.2.2.1 hGc (fun _ _ ↦ rfl) hpde
    have hG_bd : √(l2SqNorm G) ≤ C_G * B₀ := by
      have hG1c : ContinuousOn (fun x ↦ -Complex.I * D x) (Icc 0 1) :=
        (continuousOn_const (c := -Complex.I)).mul hD_reg.1
      have hV2c : ContinuousOn (fun x ↦ (reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ))
          (Icc 0 1) := (continuousOn_const (c := (reparamEta α β T s : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn (hV_reg.1.norm.pow 2))
      have hG2c : ContinuousOn (fun x ↦
          ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x) (Icc 0 1) := hV2c.mul hU_reg.1
      have h1 : √(l2SqNorm G) ≤ √(l2SqNorm (fun x ↦ -Complex.I * D x)) +
          √(l2SqNorm (fun x ↦
            ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x)) := by
        have ha := sqrt_l2SqNorm_add_le hG1c hG2c
        have hGeq : (fun x ↦ (-Complex.I * D x) +
            ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x) = G := by
          ext x; rfl
        change √(l2SqNorm (fun x ↦ (-Complex.I * D x) +
          ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x)) ≤ _ at ha
        rwa [hGeq] at ha
      have h2 : √(l2SqNorm (fun x ↦ -Complex.I * D x)) = √(l2SqNorm D) := by
        rw [sqrt_l2SqNorm_const_mul]; simp
      have hCU0_nn : 0 ≤ C_U0 := by dsimp [C_U0, C_U1]; positivity
      have h3 : √(l2SqNorm (fun x ↦
            ((reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ)) * U x)) ≤
          (Mη * (C_U0 * M₀) ^ 2) * √(l2SqNorm U) := by
        refine sqrt_l2SqNorm_mul_le (by positivity) hV2c hU_reg.1 fun x hx ↦ ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (‖V x‖))]
        have hV_sq : ‖V x‖ ^ 2 ≤ (C_U0 * M₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          ((hU_linf m hmN x hx).trans (mul_le_mul_of_nonneg_left hBM hCU0_nn)) 2
        exact mul_le_mul (hbd s hs).2.1 hV_sq (sq_nonneg _) hMη0
      have hU_m := hU_l2 (m + 1) hkN
      have hD_m := hD_l2 (m + 1) hkN
      calc √(l2SqNorm G) ≤ √(l2SqNorm D) + (Mη * (C_U0 * M₀) ^ 2) * √(l2SqNorm U) := by
            linarith
        _ ≤ C_B * B₀ + (Mη * (C_U0 * M₀) ^ 2) * (C_A * B₀) :=
            add_le_add hD_m (mul_le_mul_of_nonneg_left hU_m (by positivity))
        _ = C_G * B₀ := by dsimp [C_G]; ring
    have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
    have hsum_ell : E * (√(l2SqNorm U) + √(l2SqNorm G)) ≤ C_ell * B₀ := by
      calc E * (√(l2SqNorm U) + √(l2SqNorm G)) ≤ E * (C_A * B₀ + C_G * B₀) :=
            mul_le_mul_of_nonneg_left (add_le_add (hU_l2 (m + 1) hkN) hG_bd) hE_nn
        _ = C_ell * B₀ := by dsimp [C_ell]; ring
    refine ⟨fun x hx ↦ (hU_linf (m + 1) hkN x hx).trans (mul_le_mul_of_nonneg_right hCU0 hB₀),
      fun x hx ↦ ?_,
      fun x hx ↦ (hell.1 x hx).trans (hsum_ell.trans (mul_le_mul_of_nonneg_right hCell hB₀)),
      hell.2.1.trans (hsum_ell.trans (mul_le_mul_of_nonneg_right hCell hB₀)),
      hell.2.2.1.trans (hsum_ell.trans (mul_le_mul_of_nonneg_right hCell hB₀))⟩
    have hd_eq : deriv (deriv U) = iteratedDeriv 2 U := by
      ext y; rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hag1 := norm_le_sqrt_l2_add_deriv hU_reg.2.1
      (by rw [hd_eq]; exact hU_reg.2.2.1)
      (fun y hy ↦ by rw [hd_eq]; exact (hU_reg.2.2.2.2 y (Ioo_subset_Icc_self hy)).2.1) hx
    rw [hd_eq] at hag1
    calc ‖deriv U x‖ ≤ √(l2SqNorm (deriv U)) + √(l2SqNorm (iteratedDeriv 2 U)) := hag1
      _ ≤ C_U1 * B₀ + C_ell * B₀ := add_le_add (hU_d1 (m + 1) hkN) (hell.2.1.trans hsum_ell)
      _ = (C_U1 + C_ell) * B₀ := by ring
      _ ≤ C_U * B₀ := mul_le_mul_of_nonneg_right hCU1ell hB₀

private lemma sqrt_l2SqNorm_six_le {g₁ g₂ g₃ g₄ g₅ g₆ : ℝ → ℂ}
    (hg1 : ContinuousOn g₁ (Icc 0 1)) (hg2 : ContinuousOn g₂ (Icc 0 1))
    (hg3 : ContinuousOn g₃ (Icc 0 1)) (hg4 : ContinuousOn g₄ (Icc 0 1))
    (hg5 : ContinuousOn g₅ (Icc 0 1)) (hg6 : ContinuousOn g₆ (Icc 0 1)) :
    √(l2SqNorm (fun x ↦ g₁ x + g₂ x - g₃ x - g₄ x + g₅ x + g₆ x)) ≤
      √(l2SqNorm g₁) + √(l2SqNorm g₂) + √(l2SqNorm g₃) +
      √(l2SqNorm g₄) + √(l2SqNorm g₅) + √(l2SqNorm g₆) := by
  have s1 := sqrt_l2SqNorm_add_le hg1 hg2
  have s2 := sqrt_l2SqNorm_sub_le (hg1.add hg2) hg3
  have s3 := sqrt_l2SqNorm_sub_le ((hg1.add hg2).sub hg3) hg4
  have s4 := sqrt_l2SqNorm_add_le (((hg1.add hg2).sub hg3).sub hg4) hg5
  have s5 := sqrt_l2SqNorm_add_le ((((hg1.add hg2).sub hg3).sub hg4).add hg5) hg6
  exact s5.trans (add_le_add (s4.trans (add_le_add (s3.trans (add_le_add
    (s2.trans (add_le_add s1 le_rfl)) le_rfl)) le_rfl)) le_rfl)

private lemma rotheD_h3_t6_bound {τ ηs Mη C_U M₀ C_B B₀ : ℝ}
    {Vk Vkm Ukm Dkm : ℝ → ℂ} {Qk : ℝ → ℝ}
    (hτ : 0 < τ) (hMη : 0 ≤ Mη) (hCU : 0 ≤ C_U) (hM₀ : 0 ≤ M₀)
    (hη : |ηs| ≤ Mη) (hQk : ∀ x, Qk x = (‖Vk x‖ ^ 2 - ‖Vkm x‖ ^ 2) / τ)
    (hQc : ContinuousOn Qk (Icc 0 1))
    (hUkm_c : ContinuousOn Ukm (Icc 0 1)) (hDkm_c : ContinuousOn Dkm (Icc 0 1))
    (hsub : ∀ x ∈ Icc 0 1, Vk x - Vkm x = (τ : ℂ) * Dkm x)
    (hVk_M : ∀ x ∈ Icc 0 1, ‖Vk x‖ ≤ C_U * M₀)
    (hVkm_M : ∀ x ∈ Icc 0 1, ‖Vkm x‖ ≤ C_U * M₀)
    (hUkm_M : ∀ x ∈ Icc 0 1, ‖Ukm x‖ ≤ C_U * M₀)
    (hDkm_l2 : √(l2SqNorm Dkm) ≤ C_B * B₀) :
    √(l2SqNorm (fun x ↦ (ηs : ℂ) * (Qk x : ℂ) * Ukm x)) ≤
      2 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B * B₀ := by
  have hl2_q : l2SqNorm (fun x ↦ (ηs : ℂ) * (Qk x : ℂ) * Ukm x) ≤
      (2 * Mη * C_U ^ 2 * M₀ ^ 2) ^ 2 * l2SqNorm Dkm := by
    rw [l2SqNorm_apply, l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
    have hc_q : ContinuousOn (fun x ↦ (ηs : ℂ) * (Qk x : ℂ) * Ukm x) (Icc 0 1) :=
      ((continuousOn_const (c := (ηs : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn hQc)).mul hUkm_c
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hc_q.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (((hDkm_c.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul _)
      fun x hx ↦ ?_
    have hre := norm_sq_sub_norm_sq_eq_re (Vk x) (Vkm x)
    rw [hsub x hx, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at hre
    have hq_abs : |Qk x| ≤ (‖Vk x‖ + ‖Vkm x‖) * ‖Dkm x‖ := by
      have h1 : ((τ : ℂ) * Dkm x * star (Vk x)).re = τ * (Dkm x * star (Vk x)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      have h2 : (Vkm x * (star (Dkm x) * (τ : ℂ))).re = τ * (Vkm x * star (Dkm x)).re := by
        rw [mul_comm (star (Dkm x)) (τ : ℂ), ← mul_assoc, mul_comm (Vkm x) (τ : ℂ),
          mul_assoc, Complex.re_ofReal_mul]
      rw [Complex.add_re, h1, h2, ← mul_add] at hre
      have hq_eq : Qk x = (Dkm x * star (Vk x) + Vkm x * star (Dkm x)).re := by
        rw [hQk, hre, mul_div_cancel_left₀ _ hτ.ne', Complex.add_re]
      rw [hq_eq]
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, norm_star, norm_star]
      exact (add_le_add_right (mul_comm _ _).le _).trans_eq (by ring)
    have hpt : ‖(ηs : ℂ) * (Qk x : ℂ) * Ukm x‖ ≤
        (2 * Mη * C_U ^ 2 * M₀ ^ 2) * ‖Dkm x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hsum : ‖Vk x‖ + ‖Vkm x‖ ≤ 2 * (C_U * M₀) :=
        (add_le_add (hVk_M x hx) (hVkm_M x hx)).trans_eq (by ring)
      calc |ηs| * |Qk x| * ‖Ukm x‖
          ≤ Mη * ((‖Vk x‖ + ‖Vkm x‖) * ‖Dkm x‖) * (C_U * M₀) :=
            mul_le_mul (mul_le_mul hη hq_abs (abs_nonneg _) hMη)
              (hUkm_M x hx) (norm_nonneg _) (by positivity)
        _ ≤ Mη * ((2 * (C_U * M₀)) * ‖Dkm x‖) * (C_U * M₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)) hMη) (mul_nonneg hCU hM₀)
        _ = _ := by ring
    calc ‖(ηs : ℂ) * (Qk x : ℂ) * Ukm x‖ ^ 2
        ≤ ((2 * Mη * C_U ^ 2 * M₀ ^ 2) * ‖Dkm x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = (2 * Mη * C_U ^ 2 * M₀ ^ 2) ^ 2 * ‖Dkm x‖ ^ 2 := by ring
  calc √(l2SqNorm (fun x ↦ (ηs : ℂ) * (Qk x : ℂ) * Ukm x))
      ≤ √((2 * Mη * C_U ^ 2 * M₀ ^ 2) ^ 2 * l2SqNorm Dkm) := Real.sqrt_le_sqrt hl2_q
    _ = 2 * Mη * C_U ^ 2 * M₀ ^ 2 * √(l2SqNorm Dkm) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ 2 * Mη * C_U ^ 2 * M₀ ^ 2 * (C_B * B₀) :=
        mul_le_mul_of_nonneg_left hDkm_l2 (by positivity)
    _ = 2 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B * B₀ := by ring

private lemma rotheD_h3_GD_bound {γ'k ηs η'k Mγ ML Mη C_U M₀ C_B B₀ C_GD : ℝ}
    {Wk Dk Ukm Vk Vkm : ℝ → ℂ} {L'k Qk : ℝ → ℝ}
    (hMγ : 0 ≤ Mγ) (hML : 0 ≤ ML) (hMη : 0 ≤ Mη) (hCU : 0 ≤ C_U)
    (hB₀ : 0 ≤ B₀)
    (hγ' : |γ'k| ≤ Mγ) (hηs : |ηs| ≤ Mη) (hη' : |η'k| ≤ Mη)
    (hL' : ∀ x ∈ Icc 0 1, |L'k x| ≤ ML)
    (hWk_c : ContinuousOn Wk (Icc 0 1)) (hDk_c : ContinuousOn Dk (Icc 0 1))
    (hUkm_c : ContinuousOn Ukm (Icc 0 1)) (hUkm1_c : ContinuousOn (deriv Ukm) (Icc 0 1))
    (hUkm2_c : ContinuousOn (iteratedDeriv 2 Ukm) (Icc 0 1))
    (hVk_c : ContinuousOn Vk (Icc 0 1)) (hVkm_c : ContinuousOn Vkm (Icc 0 1))
    (hL'c : ContinuousOn L'k (Icc 0 1)) (hQc : ContinuousOn Qk (Icc 0 1))
    (hDk_l2 : √(l2SqNorm Dk) ≤ C_B * B₀)
    (hUkm0 : ∀ x ∈ Icc 0 1, ‖Ukm x‖ ≤ C_U * B₀)
    (hUkm1 : ∀ x ∈ Icc 0 1, ‖deriv Ukm x‖ ≤ C_U * B₀)
    (hUkm2 : ∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 Ukm x‖ ≤ C_U * B₀)
    (hVk_M : ∀ x ∈ Icc 0 1, ‖Vk x‖ ≤ C_U * M₀)
    (hVkm_M : ∀ x ∈ Icc 0 1, ‖Vkm x‖ ≤ C_U * M₀)
    (ht6 : √(l2SqNorm (fun x ↦ (ηs : ℂ) * (Qk x : ℂ) * Ukm x)) ≤
      2 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B * B₀)
    (hCGD : C_GD = Mη * (C_U * M₀) ^ 2 * C_B + Mγ * C_U + ML * C_U +
      Mη * (C_U * M₀) ^ 2 * C_U + 2 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B) :
    √(l2SqNorm (fun x ↦ -Complex.I * Wk x + ((ηs * ‖Vk x‖ ^ 2 : ℝ) : ℂ) * Dk x -
      (γ'k : ℂ) * iteratedDeriv 2 Ukm x - Complex.I * (L'k x : ℂ) * deriv Ukm x +
      (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x +
      (ηs : ℂ) * (Qk x : ℂ) * Ukm x)) ≤ √(l2SqNorm Wk) + C_GD * B₀ := by
  let f₁ : ℝ → ℂ := fun x ↦ -Complex.I * Wk x
  let f₂ : ℝ → ℂ := fun x ↦ ((ηs * ‖Vk x‖ ^ 2 : ℝ) : ℂ) * Dk x
  let f₃ : ℝ → ℂ := fun x ↦ (γ'k : ℂ) * iteratedDeriv 2 Ukm x
  let f₄ : ℝ → ℂ := fun x ↦ Complex.I * (L'k x : ℂ) * deriv Ukm x
  let f₅ : ℝ → ℂ := fun x ↦ (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x
  let f₆ : ℝ → ℂ := fun x ↦ (ηs : ℂ) * (Qk x : ℂ) * Ukm x
  have hc1' : ContinuousOn f₁ (Icc 0 1) := continuousOn_const.mul hWk_c
  have hc2' : ContinuousOn f₂ (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hVk_c.norm.pow 2))).mul
      hDk_c
  have hc3' : ContinuousOn f₃ (Icc 0 1) := continuousOn_const.mul hUkm2_c
  have hc4' : ContinuousOn f₄ (Icc 0 1) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul hUkm1_c
  have hc5' : ContinuousOn f₅ (Icc 0 1) := (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (hVkm_c.norm.pow 2))).mul hUkm_c
  have hc6' : ContinuousOn f₆ (Icc 0 1) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hQc)).mul hUkm_c
  have ht1 : √(l2SqNorm f₁) = √(l2SqNorm Wk) := by
    dsimp [f₁]; rw [sqrt_l2SqNorm_const_mul]; simp
  have ht2 : √(l2SqNorm f₂) ≤ Mη * (C_U * M₀) ^ 2 * C_B * B₀ := by
    have hw2 : ContinuousOn (fun x ↦ ((ηs * ‖Vk x‖ ^ 2 : ℝ) : ℂ)) (Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hVk_c.norm.pow 2))
    refine (sqrt_l2SqNorm_mul_le (M := Mη * (C_U * M₀) ^ 2) (by positivity) hw2 hDk_c
      fun x hx ↦ ?_).trans ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖Vk x‖))]
      exact mul_le_mul hηs (pow_le_pow_left₀ (norm_nonneg _) (hVk_M x hx) 2) (sq_nonneg _) hMη
    · calc Mη * (C_U * M₀) ^ 2 * √(l2SqNorm Dk) ≤ Mη * (C_U * M₀) ^ 2 * (C_B * B₀) :=
            mul_le_mul_of_nonneg_left hDk_l2 (by positivity)
        _ = Mη * (C_U * M₀) ^ 2 * C_B * B₀ := by ring
  have ht3 : √(l2SqNorm f₃) ≤ Mγ * C_U * B₀ := by
    dsimp [f₃]; rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg hCU hB₀) hUkm2_c hUkm2
    exact (mul_le_mul hγ' h2 (Real.sqrt_nonneg _) hMγ).trans_eq (by ring)
  have ht4 : √(l2SqNorm f₄) ≤ ML * C_U * B₀ := by
    have hw4 : ContinuousOn (fun x ↦ Complex.I * (L'k x : ℂ)) (Icc 0 1) :=
      (continuousOn_const (c := Complex.I)).mul (Complex.continuous_ofReal.comp_continuousOn hL'c)
    refine (sqrt_l2SqNorm_mul_le (M := ML) hML hw4 hUkm1_c fun x hx ↦ ?_).trans ?_
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hL' x hx
    · have h1 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg hCU hB₀) hUkm1_c hUkm1
      exact (mul_le_mul_of_nonneg_left h1 hML).trans_eq (by ring)
  have ht5 : √(l2SqNorm f₅) ≤ Mη * (C_U * M₀) ^ 2 * C_U * B₀ := by
    have hw5 : ContinuousOn (fun x ↦ (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ)) (Icc 0 1) :=
      (continuousOn_const (c := (η'k : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn (hVkm_c.norm.pow 2))
    refine (sqrt_l2SqNorm_mul_le (M := Mη * (C_U * M₀) ^ 2) (by positivity) hw5 hUkm_c
      fun x hx ↦ ?_).trans ?_
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (‖Vkm x‖))]
      exact mul_le_mul hη' (pow_le_pow_left₀ (norm_nonneg _) (hVkm_M x hx) 2) (sq_nonneg _) hMη
    · have h0 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg hCU hB₀) hUkm_c hUkm0
      exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring)
  have hsum := sqrt_l2SqNorm_six_le hc1' hc2' hc3' hc4' hc5' hc6'
  have h1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht1.le ht2) ht3) ht4)
    ht5) ht6
  exact hsum.trans (h1.trans_eq (by rw [hCGD]; ring))

private lemma add_sub_rearrange {a w l d D e f g h : ℂ}
    (heq : a = -Complex.I * w - Complex.I * l * D + d - e - f + g + h) :
    a = -Complex.I * l * D + (-Complex.I * w + d - e - f + g + h) := by rw [heq]; ring

theorem rotheD_h3_of_W (hT : 0 < T) (hχ : 0 < χ)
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
    {M₀ C_U C_B : ℝ} (hM₀ : 0 ≤ M₀) (hCU1 : 1 ≤ C_U) (hCB0 : 0 ≤ C_B) :
    ∃ C_D3 ≥ 1, ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ), 0 < N →
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 →
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ m ≤ N, (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀)) →
      (∀ m ≤ N, √(l2SqNorm (rotheD α β γ χ T u₀ N m)) ≤ C_B * B₀) →
      ∀ k : ℕ, 1 ≤ k → k ≤ N →
        let Wl2 := √(l2SqNorm (rotheW α β γ χ T u₀ N k))
        (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheD α β γ χ T u₀ N k) x‖ ≤ C_D3 * (B₀ + Wl2)) ∧
        √(l2SqNorm (iteratedDeriv 2 (rotheD α β γ χ T u₀ N k))) ≤ C_D3 * (B₀ + Wl2) ∧
        √(l2SqNorm (iteratedDeriv 3 (rotheD α β γ χ T u₀ N k))) ≤ C_D3 * (B₀ + Wl2) ∧
        √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N k))) ≤ C_D3 * (B₀ + Wl2) := by
  let S := reparamHorizon α β T
  have hS := reparamHorizon_pos hT hw hα hβ
  let E := √(ellipticAbsorbConst χ Mγ ML)
  let C_GD := Mη * (C_U * M₀) ^ 2 * C_B + Mγ * C_U + ML * C_U +
    Mη * (C_U * M₀) ^ 2 * C_U + 2 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B
  let C_D3 := max 1 (E * (1 + C_B + C_GD))
  refine ⟨C_D3, le_max_left _ _,
    fun N u₀ B₀ hN hsmall hu₀ hc0 hc1 hB₀ hBM hU_bd hD_l2 k hk1 hkN ↦ ?_⟩
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hbd s hs).1, (hbd s hs).2.2⟩
  let τ := S / N
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  let sk := gridTime S N k; let skm := gridTime S N (k - 1)
  let γ'k := (reparamGamma α β γ T sk - reparamGamma α β γ T skm) / τ
  let L'k : ℝ → ℝ := fun x ↦ (reparamL α β T x sk - reparamL α β T x skm) / τ
  let η'k := (reparamEta α β T sk - reparamEta α β T skm) / τ
  let Ukm := rotheU α β γ χ T u₀ N (k - 1)
  let Vk := rotheV α β γ χ T u₀ N k; let Vkm := rotheV α β γ χ T u₀ N (k - 1)
  let Dk := rotheD α β γ χ T u₀ N k; let Wk := rotheW α β γ χ T u₀ N k
  let Qk : ℝ → ℝ := fun x ↦ (‖Vk x‖ ^ 2 - ‖Vkm x‖ ^ 2) / τ
  let GD : ℝ → ℂ := fun x ↦ -Complex.I * Wk x +
    ((reparamEta α β T sk * ‖Vk x‖ ^ 2 : ℝ) : ℂ) * Dk x -
    (γ'k : ℂ) * iteratedDeriv 2 Ukm x - Complex.I * (L'k x : ℂ) * deriv Ukm x +
    (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x +
    (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x
  have hsk_mem := gridTime_mem hS.le N k
  have hskm_mem := gridTime_mem hS.le N (k - 1)
  have hs_diff : |sk - skm| ≤ τ := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simpa only [sk, skm, hm, Nat.add_sub_cancel] using gridTime_succ_sub_le hS.le N m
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
  have hVk_eq : Vk = Ukm := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [Vk, Ukm, rotheV_succ]
  have hVkm_eq : Vkm = rotheU α β γ χ T u₀ N (k - 2) := by
    cases hj : k - 1 with
    | zero => simp [Vkm, hj, show k - 2 = 0 by omega, rotheV_zero]
    | succ p => simp [Vkm, hj, show k - 2 = p by omega, rotheV_succ]
  have hDk_reg := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
  have hWk_reg := c3_reg_of_contDiffOn_Ioo
    (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall k)
  have hUkm_reg := c3_reg_of_contDiffOn_Ioo
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (k - 1))
  have hVkm_reg := c3_reg_of_contDiffOn_Ioo
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (k - 2))
  have hVk_c : ContinuousOn Vk (Icc 0 1) := by rw [hVk_eq]; exact hUkm_reg.1
  have hVkm_c : ContinuousOn Vkm (Icc 0 1) := by rw [hVkm_eq]; exact hVkm_reg.1
  have hDk_bc := isThreeBCCompatible_iff.1
    (rotheD_isThreeBCCompatible hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd_UL hsmall k)
  have hL'c : ContinuousOn L'k (Icc 0 1) :=
    ((continuousOn_reparamL_x α β T sk).sub (continuousOn_reparamL_x α β T skm)).div_const τ
  have hQc : ContinuousOn Qk (Icc 0 1) :=
    ((hVk_c.norm.pow 2).sub (hVkm_c.norm.pow 2)).div_const τ
  have hGD_c : ContinuousOn GD (Icc 0 1) :=
    (((((continuousOn_const.mul hWk_reg.1).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (hVk_c.norm.pow 2))).mul hDk_reg.1)).sub
      (continuousOn_const.mul hUkm_reg.2.2.1)).sub
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul
        hUkm_reg.2.1)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hVkm_c.norm.pow 2))).mul hUkm_reg.1)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hQc)).mul hUkm_reg.1)
  have hpde : ∀ x ∈ Icc 0 1, Complex.I * (χ : ℂ) * iteratedDeriv 3 Dk x +
      (reparamGamma α β γ T sk : ℂ) * iteratedDeriv 2 Dk x =
      -Complex.I * (reparamL α β T x sk : ℂ) * deriv Dk x + GD x := fun x hx ↦ by
    have heq := rotheD_elliptic_eq hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd_UL hsmall hk1 hx
    dsimp only at heq
    change Complex.I * (χ : ℂ) * iteratedDeriv 3 Dk x +
      (reparamGamma α β γ T sk : ℂ) * iteratedDeriv 2 Dk x =
      -Complex.I * Wk x - Complex.I * (reparamL α β T x sk : ℂ) * deriv Dk x +
        ((reparamEta α β T sk * ‖Vk x‖ ^ 2 : ℝ) : ℂ) * Dk x -
        (γ'k : ℂ) * iteratedDeriv 2 Ukm x - Complex.I * (L'k x : ℂ) * deriv Ukm x +
        (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x +
        (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x at heq
    exact add_sub_rearrange heq
  have hell := elliptic_d2_absorption hχ (hbd sk hsk_mem).1 (hbd sk hsk_mem).2.2
    hDk_reg.1 hDk_reg.2.1 hDk_reg.2.2.1 hDk_reg.2.2.2.1 hDk_reg.2.2.2.2
    hDk_bc.1 hDk_bc.2.1 hGD_c (fun _ _ ↦ rfl) hpde
  have hU_M0 : ∀ m ≤ N, ∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U * M₀ :=
    fun m hm x hx ↦ ((hU_bd m hm).1 x hx).trans
      (mul_le_mul_of_nonneg_left hBM (zero_le_one.trans hCU1))
  have ht6 : √(l2SqNorm (fun x ↦ (reparamEta α β T sk : ℂ) * (Qk x : ℂ) * Ukm x)) ≤
      2 * Mη * C_U ^ 2 * M₀ ^ 2 * C_B * B₀ := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hQ0 : ∀ x, Qk x = 0 := fun x ↦ by
        simp [Qk, Vk, Vkm, rotheV_succ, rotheV_zero, rotheU_zero]
      simp only [hQ0, Complex.ofReal_zero, mul_zero, zero_mul]
      have hz : l2SqNorm (0 : ℝ → ℂ) = 0 := by simp [l2SqNorm_apply]
      change √(l2SqNorm (0 : ℝ → ℂ)) ≤ _; rw [hz, Real.sqrt_zero]; positivity
    · obtain ⟨p, rfl⟩ : ∃ p, k = p + 2 := ⟨k - 2, by omega⟩
      let Dkm := rotheD α β γ χ T u₀ N (p + 1)
      have hDkm_reg := c3_reg_of_contDiffOn_Ioo
        (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall (p + 1))
      have hsub : ∀ x ∈ Icc 0 1, Vk x - Vkm x = (τ : ℂ) * Dkm x := fun x _ ↦ by
        have hfn : Dkm = fun y ↦ (Vk y - Vkm y) / (τ : ℂ) := by
          ext y
          simp only [Dkm, Vk, Vkm, rotheD_succ, show p + 2 - 1 = p + 1 by omega, rotheV_succ]
          dsimp only [τ, S]
        rw [hfn, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hτ.ne')]
      exact rotheD_h3_t6_bound hτ hMη0 (zero_le_one.trans hCU1) hM₀
        (hbd sk hsk_mem).2.1 (fun _ ↦ rfl) hQc hUkm_reg.1 hDkm_reg.1 hsub
        (fun x hx ↦ by
          rw [hVk_eq]; simpa only [Ukm, show p + 2 - 1 = p + 1 by omega] using
            hU_M0 (p + 1) (by omega) x hx)
        (fun x hx ↦ by
          rw [hVkm_eq]; simpa only [show p + 2 - 2 = p by omega] using
            hU_M0 p (by omega) x hx)
        (hU_M0 (p + 1) (by omega)) (hD_l2 (p + 1) (by omega))
  have hGD_bd : √(l2SqNorm GD) ≤ √(l2SqNorm Wk) + C_GD * B₀ :=
    rotheD_h3_GD_bound hMγ0 hML0 hMη0 (zero_le_one.trans hCU1) hB₀
      hγ'_bd (hbd sk hsk_mem).2.1 hη'_bd hL'_bd hWk_reg.1 hDk_reg.1 hUkm_reg.1
      hUkm_reg.2.1 hUkm_reg.2.2.1 hVk_c hVkm_c hL'c hQc (hD_l2 k hkN)
      (hU_bd (k - 1) (by omega)).1 (hU_bd (k - 1) (by omega)).2.1
      (hU_bd (k - 1) (by omega)).2.2
      (fun x hx ↦ by rw [hVk_eq]; exact hU_M0 (k - 1) (by omega) x hx)
      (fun x hx ↦ by rw [hVkm_eq]; exact hU_M0 (k - 2) (by omega) x hx)
      ht6 rfl
  have hfin : E * (√(l2SqNorm Dk) + √(l2SqNorm GD)) ≤ C_D3 * (B₀ + √(l2SqNorm Wk)) := by
    have hE0 : 0 ≤ E := Real.sqrt_nonneg _
    have hCGD : 0 ≤ C_GD := by dsimp [C_GD]; positivity
    have h1 : √(l2SqNorm Dk) + √(l2SqNorm GD) ≤
        (1 + C_B + C_GD) * (B₀ + √(l2SqNorm Wk)) := by
      have hB_le : (C_B + C_GD) * B₀ ≤ (1 + C_B + C_GD) * B₀ :=
        mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_left zero_le_one).trans_eq (by ring)) hB₀
      have hW_le : 1 * √(l2SqNorm Wk) ≤ (1 + C_B + C_GD) * √(l2SqNorm Wk) :=
        mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right (add_nonneg hCB0 hCGD)).trans_eq (by ring)) (Real.sqrt_nonneg _)
      calc √(l2SqNorm Dk) + √(l2SqNorm GD) ≤ C_B * B₀ + (√(l2SqNorm Wk) + C_GD * B₀) :=
            add_le_add (hD_l2 k hkN) hGD_bd
        _ = (C_B + C_GD) * B₀ + 1 * √(l2SqNorm Wk) := by ring
        _ ≤ (1 + C_B + C_GD) * B₀ + (1 + C_B + C_GD) * √(l2SqNorm Wk) := add_le_add hB_le hW_le
        _ = (1 + C_B + C_GD) * (B₀ + √(l2SqNorm Wk)) := by ring
    calc E * (√(l2SqNorm Dk) + √(l2SqNorm GD))
        ≤ E * ((1 + C_B + C_GD) * (B₀ + √(l2SqNorm Wk))) := mul_le_mul_of_nonneg_left h1 hE0
      _ = (E * (1 + C_B + C_GD)) * (B₀ + √(l2SqNorm Wk)) := by ring
      _ ≤ C_D3 * (B₀ + √(l2SqNorm Wk)) := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (add_nonneg hB₀ (Real.sqrt_nonneg _))
  exact ⟨fun x hx ↦ (hell.1 x hx).trans hfin, hell.2.1.trans hfin,
    hell.2.2.1.trans hfin, hell.2.2.2.trans hfin⟩

theorem weighted_rotheW_le_of_zero_prev {γs : ℝ} {rhs W : ℝ → ℂ} {LsR VsR : ℝ → ℝ}
    (hχ : 0 < χ) {τ : ℝ} (hτ : 0 < τ) (hL : ContinuousOn LsR (Icc 0 1))
    (hV : ContinuousOn VsR (Icc 0 1)) (hrhs : ContinuousOn rhs (Icc 0 1))
    (hLs : ∀ x ∈ Icc 0 1, |LsR x| ≤ ML) (hsmall : τ * rotheThreshold χ γs ML ≤ 1 / 2)
    (hsol : IsRotheStepSol χ τ γs LsR VsR rhs W) :
    √(weightedL2SqNorm Real.exp W) ≤ 2 * √(Real.exp 1) * √(l2SqNorm rhs) := by
  have hsol' : IsRotheStepSol χ τ γs LsR VsR (fun x ↦ Complex.I * (0 : ℂ) + rhs x) W := by
    simpa only [mul_zero, zero_add] using hsol
  have hsplit := rotheStep_split_est hχ hτ hL hV continuousOn_const hrhs hLs hsol'
  have hz0 : weightedL2SqNorm Real.exp (fun _ ↦ (0 : ℂ)) = 0 := by
    simp [weightedL2SqNorm_apply]
  have h1 := hsplit.1
  rw [hz0, Real.sqrt_zero, zero_add] at h1
  have hhalf : (1 / 2) * √(weightedL2SqNorm Real.exp W) ≤
      (1 - τ * rotheThreshold χ γs ML) * √(weightedL2SqNorm Real.exp W) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have he := sqrt_weighted_le_l2SqNorm hrhs
  linarith

end EllipticH3
end Papers.arxiv_2406_18793
