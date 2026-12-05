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

public import Papers.arxiv_2406_18793.ExistenceErrata
public import Papers.arxiv_2406_18793.NumericalFullConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Full-Grid Crank–Nicolson Boundary-Stencil Counterexamples (`arXiv:2406.18793`)

Compiling Lean counterexamples refuting full-grid `O(Δt + Δx²)` consistency of `cnFullResidual`
(Section 6.4) without higher-order boundary vanishing:
* `cnFullResidual_cubicCompat_not_consistent`: three-BC compatible `cubicCompat` exhibits
  `‖cnFullResidual ... 1‖ = (M + 1)² / 2` and `meshL2` blowup as `M → ∞`.
* `cnFullResidual_quarticBubble_not_consistent`: even eight-BC compatible `quarticBubble` incurs
  pointwise `5 / M` boundary-node error at `k = 0`, refuting `O(Δt + Δx²)` convergence at
  `Δt = M⁻²`.

Verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Set
open scoped ContDiff

section FullGridConvergenceErrata

/-- Full-grid consistency counterexample for general three-BC solutions (`cubicCompat`):
`cubicCompat` satisfies `IsC2TimeC5SpaceOn`, `IsThreeBCCompatible`, and the PDE with smooth
forcing, yet at `k = 1` the zero-extended third difference yields
`‖cnFullResidual ... 1‖ = (M + 1)² / 2` and `meshL2` blowup, refuting full-grid consistency. -/
theorem cnFullResidual_cubicCompat_not_consistent {T : ℝ} (hT : 0 < T) :
    let α : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ → ℂ := fun x _ ↦ cubicCompat x
    let J : ℝ → ℝ → ℂ := fun x _ ↦
      (6 : ℂ) + Complex.I * ((‖cubicCompat x‖ ^ 2 : ℝ) : ℂ) * cubicCompat x
    IsC2TimeC5SpaceOn u T ∧
      (∀ t ∈ Icc 0 T, IsThreeBCCompatible (fun x ↦ u x t)) ∧
      (∀ x ∈ Icc 0 1, ContDiffOn ℝ 1 (fun s ↦ J x s) (Icc 0 T)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      (∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β 0 1 u x s = Complex.I * J x s) ∧
      (∀ (M : ℕ) (hM : 4 ≤ M), ∀ t dtStep : ℝ, dtStep ≠ 0 →
        ‖cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J ⟨1, by omega⟩‖ =
          ((M : ℝ) + 1) ^ 2 / 2) ∧
      ¬ ∃ C : ℝ, ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
        Real.sqrt (meshL2Sq (1 / (M : ℝ))
          (cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J)) ≤
          C * (dtStep + (1 / (M : ℝ)) ^ 2) := by
  intro α β u J
  have hcg : ContDiff ℝ ⊤ cubicCompat := by
    rw [show cubicCompat = fun x : ℝ ↦ ((x * (1 - x) ^ 2 : ℝ) : ℂ) from
      funext fun x ↦ cubicCompat_apply x]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_id.mul ((contDiff_const.sub contDiff_id).pow 2))
  have hpoly : ∀ x : ℝ, cubicCompat x = (x : ℂ) - 2 * (x : ℂ) ^ 2 + (x : ℂ) ^ 3 := fun x ↦ by
    rw [cubicCompat_apply]; push_cast; ring
  have hd3 : ∀ x : ℝ, dxxx u x 0 = 6 := fun x ↦ by
    have hc : ∀ y : ℝ, HasDerivAt cubicCompat (1 - 4 * (y : ℂ) + 3 * (y : ℂ) ^ 2) y ∧
        HasDerivAt (fun z : ℝ ↦ 1 - 4 * (z : ℂ) + 3 * (z : ℂ) ^ 2) (-4 + 6 * (y : ℂ)) y ∧
        HasDerivAt (fun z : ℝ ↦ -4 + 6 * (z : ℂ)) 6 y := fun y ↦ by
      have hx : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id' y)).congr_deriv (by simp)
      refine ⟨((hx.sub ((hx.pow 2).const_mul (2 : ℂ))).add (hx.pow 3)).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly),
        (((hasDerivAt_const y (1 : ℂ)).sub (hx.const_mul 4)).add
          ((hx.pow 2).const_mul (3 : ℂ))).congr_deriv (by ring),
        ((hasDerivAt_const y (-4 : ℂ)).add (hx.const_mul 6)).congr_deriv (by ring)⟩
    rw [dxxx_apply, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv cubicCompat = fun y : ℝ ↦ 1 - 4 * (y : ℂ) + 3 * (y : ℂ) ^ 2 :=
      funext fun y ↦ (hc y).1.deriv
    have hd2 : deriv (deriv cubicCompat) = fun y : ℝ ↦ -4 + 6 * (y : ℂ) := by
      rw [hd1]; exact funext fun y ↦ (hc y).2.1.deriv
    change deriv (deriv (deriv cubicCompat)) x = 6
    rw [hd2]; exact (hc x).2.2.deriv
  have hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, hnlsOp α β 0 1 u x s = Complex.I * J x s := by
    intro x _ s _
    have hdt0 : dt u x s = 0 := by simp [u, dt_apply]
    have hdxxxs : dxxx u x s = 6 := by rw [dxxx_apply]; simpa [u, dxxx_apply] using hd3 x
    have hB1 : coeffB α β s = 1 := by simp [α, β, coeffB_apply, widthInv_apply]
    have hI0 : coeffI α β x s = 0 := by simp [α, β, coeffI_apply, coeffL_apply]
    rw [hnlsOp_apply, hdt0, hdxxxs, hB1, hI0, Complex.ofReal_zero, Complex.ofReal_one]
    dsimp only [u, J]
    linear_combination -((‖cubicCompat x‖ ^ 2 : ℝ) : ℂ) * cubicCompat x * Complex.I_sq
  have hnorm : ∀ (M : ℕ) (hM : 4 ≤ M), ∀ t dtStep : ℝ, dtStep ≠ 0 →
      ‖cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J ⟨1, by omega⟩‖ =
        ((M : ℝ) + 1) ^ 2 / 2 := fun M hM t dtStep _ ↦ by
    set h : ℝ := 1 / (M : ℝ)
    have hMpos : (0 : ℝ) < M := by positivity
    have hMh : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_div_pos.2 hMpos).ne'
    let k1 : Fin (M + 1) := ⟨1, by omega⟩
    have hk1Z : (k1 : ℤ) = 1 := rfl
    have hk0 : zeroExtendVec (sampleGrid M h cubicCompat) (1 + 2 : ℤ) = cubicCompat (3 * h) := by
      have := zeroExtendVec_sampleGrid_shift h cubicCompat k1 (δ := 2)
        (by rw [hk1Z]; omega) (by rw [hk1Z]; omega)
      simpa only [hk1Z, k1, Nat.cast_one, one_mul, Int.cast_ofNat,
        show h + 2 * h = 3 * h by ring] using this
    have hk2 : zeroExtendVec (sampleGrid M h cubicCompat) (1 + 1 : ℤ) = cubicCompat (2 * h) := by
      have := zeroExtendVec_sampleGrid_shift h cubicCompat k1 (δ := 1)
        (by rw [hk1Z]; omega) (by rw [hk1Z]; omega)
      simpa only [hk1Z, k1, Nat.cast_one, one_mul, Int.cast_one,
        show h + h = 2 * h by ring] using this
    have hk1m : zeroExtendVec (sampleGrid M h cubicCompat) (1 - 1 : ℤ) = 0 := by
      have := zeroExtendVec_sampleGrid_shift h cubicCompat k1 (δ := -1)
        (by rw [hk1Z]; omega) (by rw [hk1Z]; omega)
      rw [hk1Z, show (1 : ℤ) + (-1) = 1 - 1 by omega] at this
      simpa only [k1, Nat.cast_one, one_mul, Int.cast_neg, Int.cast_one, neg_mul, add_neg_cancel,
        cubicCompat_apply, sub_zero, mul_zero, one_pow, mul_one, Complex.ofReal_zero] using this
    have hk2m : zeroExtendVec (sampleGrid M h cubicCompat) (1 - 2 : ℤ) = 0 :=
      zeroExtendVec_sampleGrid_eq_zero_of_lt h cubicCompat (by omega)
    have hfd3_val : fdThird h (sampleGrid M h cubicCompat) k1 - 6 =
        -((((M : ℝ) + 1) ^ 2 / 2 : ℝ) : ℂ) := by
      rw [fdThird_apply]
      change ((1 / 2 : ℂ) * zeroExtendVec (sampleGrid M h cubicCompat) (1 + 2 : ℤ) -
          zeroExtendVec (sampleGrid M h cubicCompat) (1 + 1 : ℤ) +
          zeroExtendVec (sampleGrid M h cubicCompat) (1 - 1 : ℤ) -
          (1 / 2 : ℂ) * zeroExtendVec (sampleGrid M h cubicCompat) (1 - 2 : ℤ)) / (h : ℂ) ^ 3 -
          6 = _
      rw [hk0, hk2, hk1m, hk2m, hpoly, hpoly]
      have hMhC : (M : ℂ) * (h : ℂ) = 1 := by exact_mod_cast hMh
      rw [div_sub' (pow_ne_zero 3 hhC), div_eq_iff (pow_ne_zero 3 hhC)]
      push_cast
      linear_combination ((h : ℂ) / 2 * ((M : ℂ) * (h : ℂ) + 1) + (h : ℂ) ^ 2) * hMhC
    have hres_eq : cnFullResidual α β M h dtStep 1 0 t u J k1 =
        Complex.I * (fdThird h (sampleGrid M h cubicCompat) k1 - 6) := by
      have hmid_eq : midpointVec (sampleGrid M h cubicCompat) (sampleGrid M h cubicCompat) =
          sampleGrid M h cubicCompat := by ext j; simp [midpointVec_apply]
      have hB1 : widthInv α β t = 1 := by simp [α, β, widthInv_apply]
      have hI0 : coeffI α β ((k1 : ℕ) * h) t = 0 := by simp [α, β, coeffI_apply, coeffL_apply]
      rw [cnFullResidual_apply, hI0]
      simp only [u, J, sub_self, zero_div, mul_zero, zero_add, hB1, one_pow, Complex.ofReal_one,
        Complex.ofReal_zero, mul_one, hmid_eq, cubicVec_apply, midpointVec_apply, sampleGrid_apply]
      linear_combination -((‖cubicCompat ((k1 : ℕ) * h)‖ ^ 2 : ℝ) : ℂ) *
        cubicCompat ((k1 : ℕ) * h) * Complex.I_sq
    change ‖cnFullResidual α β M h dtStep 1 0 t u J k1‖ = ((M : ℝ) + 1) ^ 2 / 2
    rw [hres_eq, hfd3_val, norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hJcont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T) := by
    have h0 : ∀ p : ℝ × ℝ, derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2 = 0 := fun p ↦ by
      rw [show (fun τ ↦ J p.1 τ) = fun _ ↦ J p.1 0 from rfl, derivWithin_fun_const, Pi.zero_apply]
    exact (continuousOn_const :
      ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T)).congr fun p _ ↦ h0 p
  refine ⟨isC2TimeC5SpaceOn_timeConst hcg T, fun _ _ ↦ isThreeBCCompatible_cubicCompat,
    fun _ _ ↦ contDiffOn_const, hJcont, hpde, hnorm, ?_⟩
  rintro ⟨C, hC⟩
  let dtStep : ℝ := min (T / 2) 1
  have hdt : 0 < dtStep := lt_min (half_pos hT) zero_lt_one
  have ht_le : 0 + dtStep ≤ T := by linarith [min_le_left (T / 2) 1]
  let K : ℝ := max C 0 * (dtStep + 1)
  let M : ℕ := 4 + Nat.ceil (4 * K ^ 2)
  have hM : 4 ≤ M := by omega
  have hbound := hC M hM 0 dtStep le_rfl hdt ht_le
  have hMpos : (0 : ℝ) < M := by positivity
  have hK1 : 4 * K ^ 2 ≤ (M : ℝ) := by
    have := Nat.le_ceil (4 * K ^ 2)
    have h4 : (4 : ℝ) + Nat.ceil (4 * K ^ 2) = (M : ℝ) := by exact_mod_cast (by omega : 4 + _ = M)
    linarith
  have hm2 : (1 / (M : ℝ)) * (((M : ℝ) + 1) ^ 2 / 2) ^ 2 ≤
      meshL2Sq (1 / (M : ℝ)) (cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 0 u J) := by
    rw [meshL2Sq_apply, discreteL2Sq_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs := Finset.single_le_sum (f := fun k : Fin (M + 1) ↦
      ‖cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 0 u J k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨1, by omega⟩ : Fin (M + 1)))
    rwa [hnorm M hM 0 dtStep hdt.ne'] at hs
  have hrhs : C * (dtStep + (1 / (M : ℝ)) ^ 2) ≤ K := by
    have hdx1 : (1 / (M : ℝ)) ^ 2 ≤ 1 := by
      have : (1 : ℝ) / M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) hMpos.le
      nlinarith [show (0 : ℝ) ≤ 1 / M by positivity]
    calc C * (dtStep + (1 / (M : ℝ)) ^ 2) ≤ max C 0 * (dtStep + (1 / (M : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ max C 0 * (dtStep + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0)
      _ = K := rfl
  have hsq : Real.sqrt (meshL2Sq (1 / (M : ℝ))
      (cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 0 u J)) ≤ K := hbound.trans hrhs
  have hsq2 : meshL2Sq (1 / (M : ℝ))
      (cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 0 u J) ≤ K ^ 2 :=
    (Real.sqrt_le_iff.1 hsq).2
  have hpow : (M : ℝ) ^ 3 / 4 ≤ (1 / (M : ℝ)) * (((M : ℝ) + 1) ^ 2 / 2) ^ 2 := by
    have hge : (M : ℝ) ^ 4 ≤ ((M : ℝ) + 1) ^ 4 := by gcongr; linarith
    have heq : (1 / (M : ℝ)) * (((M : ℝ) + 1) ^ 2 / 2) ^ 2 = ((M : ℝ) + 1) ^ 4 / (4 * M) := by
      ring
    rw [heq, le_div_iff₀ (by positivity)]
    nlinarith [hge]
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (16 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hM3 : (M : ℝ) < (M : ℝ) ^ 3 := by nlinarith
  have hM_gt : K ^ 2 < (M : ℝ) ^ 3 / 4 := by linarith
  linarith

/-- Full-grid consistency counterexample showing even eight-BC solutions (`quarticBubble`,
vanishing up to order `3` at `0` and `1`) fail `O(Δt + Δx²)` full-grid consistency unless
fourth-order spatial derivatives also vanish at the endpoints. -/
theorem cnFullResidual_quarticBubble_not_consistent {T : ℝ} (hT : 0 < T) :
    let α : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ → ℂ := fun x _ ↦ quarticBubble x
    let J : ℝ → ℝ → ℂ := fun x _ ↦ -Complex.I * hnlsOp α β 0 1 u x 0
    IsC2TimeC5SpaceOn u T ∧ HasEightBC u T ∧
      (∀ x ∈ Icc 0 1, ContDiffOn ℝ 1 (fun s ↦ J x s) (Icc 0 T)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      (∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β 0 1 u x s = Complex.I * J x s) ∧
      (∀ M : ℕ, 32 ≤ M → ∀ t dtStep : ℝ, dtStep ≠ 0 →
        5 / (M : ℝ) ≤
          ‖cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J ⟨0, Nat.succ_pos M⟩‖) ∧
      ¬ ∃ C : ℝ, ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
        Real.sqrt (meshL2Sq (1 / (M : ℝ))
          (cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J)) ≤
          C * (dtStep + (1 / (M : ℝ)) ^ 2) := by
  intro α β u J
  have hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, hnlsOp α β 0 1 u x s = Complex.I * J x s := by
    intro x _ s _
    have hdt0 : ∀ τ, dt u x τ = 0 := fun τ ↦ by simp [u, dt_apply]
    have hB_eq : coeffB α β s = coeffB α β 0 := by simp [α, β, coeffB_apply, widthInv_apply]
    have hI_eq : coeffI α β x s = coeffI α β x 0 := by simp [α, β, coeffI_apply, coeffL_apply]
    have hdx_eq : dx u x s = dx u x 0 := by rw [dx_apply, dx_apply]
    have hdxxx_eq : dxxx u x s = dxxx u x 0 := by rw [dxxx_apply, dxxx_apply]
    have hu_eq : u x s = u x 0 := rfl
    dsimp only [J]
    rw [hnlsOp_apply, hnlsOp_apply, hdt0 s, hdt0 0, hB_eq, hI_eq, hdx_eq, hdxxx_eq, hu_eq,
      Complex.ofReal_zero, Complex.ofReal_one]
    linear_combination (Complex.I * (coeffB α β 0 : ℂ) * dxxx u x 0 +
      coeffI α β x 0 * dx u x 0 - ((‖u x 0‖ ^ 2 : ℝ) : ℂ) * u x 0) * Complex.I_sq
  have hnorm : ∀ M : ℕ, 32 ≤ M → ∀ t dtStep : ℝ, dtStep ≠ 0 →
      5 / (M : ℝ) ≤
        ‖cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J ⟨0, Nat.succ_pos M⟩‖ := by
    intro M hM t dtStep _
    set h : ℝ := 1 / (M : ℝ)
    let k0 : Fin (M + 1) := ⟨0, Nat.succ_pos M⟩
    have hk0Z : (k0 : ℤ) = 0 := rfl
    have hMpos : (0 : ℝ) < M := by positivity
    have hh_pos : 0 < h := one_div_pos.2 hMpos
    have hM32 : (32 : ℝ) ≤ M := by exact_mod_cast hM
    have hh32 : h ≤ 1 / 32 := by dsimp only [h]; rw [div_le_iff₀ hMpos]; linarith
    have hk2 : zeroExtendVec (sampleGrid M h quarticBubble) (0 + 2 : ℤ) =
        quarticBubble (2 * h) := by
      have := zeroExtendVec_sampleGrid_shift h quarticBubble k0 (δ := 2)
        (by rw [hk0Z]; omega) (by rw [hk0Z]; omega)
      simpa only [hk0Z, k0, Fin.val_zero, Nat.cast_zero, zero_mul, Int.cast_ofNat, zero_add] using
        this
    have hk1 : zeroExtendVec (sampleGrid M h quarticBubble) (0 + 1 : ℤ) =
        quarticBubble h := by
      have := zeroExtendVec_sampleGrid_shift h quarticBubble k0 (δ := 1)
        (by rw [hk0Z]; omega) (by rw [hk0Z]; omega)
      simpa only [hk0Z, k0, Fin.val_zero, Nat.cast_zero, zero_mul, Int.cast_one, one_mul,
        zero_add] using this
    have hk1m : zeroExtendVec (sampleGrid M h quarticBubble) (0 - 1 : ℤ) = 0 :=
      zeroExtendVec_sampleGrid_eq_zero_of_lt h quarticBubble (by omega)
    have hk2m : zeroExtendVec (sampleGrid M h quarticBubble) (0 - 2 : ℤ) = 0 :=
      zeroExtendVec_sampleGrid_eq_zero_of_lt h quarticBubble (by omega)
    have hJ0 : J 0 0 = 0 := by
      have hdt0 : dt u 0 0 = 0 := by simp [u, dt_apply]
      have hdx0 : dx u 0 0 = 0 := by simpa only [dx_apply] using deriv_quarticBubble_zero
      have hdxxx0 : dxxx u 0 0 = 0 := by
        simpa only [dxxx_apply] using iteratedDeriv_quarticBubble_zero (k := 3) le_rfl
      dsimp only [J]; rw [hnlsOp_apply, hdt0, hdx0, hdxxx0]; simp [u]
    have hres_eq : cnFullResidual α β M h dtStep 1 0 t u J k0 =
        Complex.I * fdThird h (sampleGrid M h quarticBubble) k0 := by
      have hmid_eq : midpointVec (sampleGrid M h quarticBubble) (sampleGrid M h quarticBubble) =
          sampleGrid M h quarticBubble := by ext j; simp [midpointVec_apply]
      have hB1 : widthInv α β t = 1 := by simp [α, β, widthInv_apply]
      have hI0 : coeffI α β ((k0 : ℕ) * h) t = 0 := by
        simp [α, β, coeffI_apply, coeffL_apply]
      rw [cnFullResidual_apply, hI0]
      simp only [u, J, hmid_eq, hB1, k0, Nat.cast_zero, zero_mul, sub_self, zero_div, mul_zero,
        zero_add, one_pow, Complex.ofReal_one, Complex.ofReal_zero, mul_one, add_zero,
        midpointVec_apply, sampleGrid_apply, cubicVec_apply, quarticBubble_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hJ0, sub_zero]
    have hfd_val : fdThird h (sampleGrid M h quarticBubble) k0 =
        (((8 * (1 - 2 * h) ^ 4 - (1 - h) ^ 4) * h : ℝ) : ℂ) := by
      rw [fdThird_apply]
      change ((1 / 2 : ℂ) * zeroExtendVec (sampleGrid M h quarticBubble) (0 + 2 : ℤ) -
          zeroExtendVec (sampleGrid M h quarticBubble) (0 + 1 : ℤ) +
          zeroExtendVec (sampleGrid M h quarticBubble) (0 - 1 : ℤ) -
          (1 / 2 : ℂ) * zeroExtendVec (sampleGrid M h quarticBubble) (0 - 2 : ℤ)) / (h : ℂ) ^ 3 = _
      rw [hk2, hk1, hk1m, hk2m, quarticBubble_apply, quarticBubble_apply]
      push_cast; field_simp [Complex.ofReal_ne_zero.2 hh_pos.ne']; ring
    have hge5 : 5 ≤ 8 * (1 - 2 * h) ^ 4 - (1 - h) ^ 4 := by
      have hb2 : (15 / 16 : ℝ) ≤ 1 - 2 * h := by linarith
      have hsq2 : (15 / 16 : ℝ) ^ 2 ≤ (1 - 2 * h) ^ 2 := by nlinarith
      have h12 : (3 / 4 : ℝ) ≤ (1 - 2 * h) ^ 4 := by
        nlinarith [show (1 - 2 * h) ^ 4 = ((1 - 2 * h) ^ 2) ^ 2 by ring]
      have ha : 0 ≤ 1 - h := by linarith
      have hb : 1 - h ≤ 1 := by linarith
      have h11 : (1 - h) ^ 4 ≤ 1 := pow_le_one₀ ha hb
      linarith
    change 5 / (M : ℝ) ≤ ‖cnFullResidual α β M h dtStep 1 0 t u J k0‖
    rw [hres_eq, hfd_val, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) hh_pos.le)]
    calc 5 / (M : ℝ) = 5 * h := by simp [h, div_eq_mul_inv]
      _ ≤ (8 * (1 - 2 * h) ^ 4 - (1 - h) ^ 4) * h := mul_le_mul_of_nonneg_right hge5 hh_pos.le
  have hJcont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T) := by
    have h0 : ∀ p : ℝ × ℝ, derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2 = 0 := fun p ↦ by
      rw [show (fun τ ↦ J p.1 τ) = fun _ ↦ J p.1 0 from rfl, derivWithin_fun_const, Pi.zero_apply]
    exact (continuousOn_const :
      ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T)).congr fun p _ ↦ h0 p
  have h8 : HasEightBC u T := hasEightBC_iff.2 fun _ _ ↦
    ⟨quarticBubble_zero,
      by simpa only [dx_apply] using deriv_quarticBubble_zero,
      by simpa only [dxx_apply] using iteratedDeriv_quarticBubble_zero (k := 2) (by decide),
      by simpa only [dxxx_apply] using iteratedDeriv_quarticBubble_zero (k := 3) le_rfl,
      quarticBubble_one,
      by simpa only [dx_apply] using deriv_quarticBubble_one,
      by simpa only [dxx_apply] using iteratedDeriv_quarticBubble_one (k := 2) (by decide),
      by simpa only [dxxx_apply] using iteratedDeriv_quarticBubble_one (k := 3) le_rfl⟩
  refine ⟨isC2TimeC5SpaceOn_timeConst contDiff_quarticBubble T, h8, fun _ _ ↦ contDiffOn_const,
    hJcont, hpde, hnorm, ?_⟩
  rintro ⟨C, hC⟩
  let M : ℕ := 32 + Nat.ceil (C ^ 2 + 2 / T)
  have hM32 : 32 ≤ M := by omega
  have hM4 : 4 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  set h : ℝ := 1 / (M : ℝ)
  have hh_pos : 0 < h := one_div_pos.2 hMpos
  have hM_ge : C ^ 2 + 2 / T ≤ M := by
    have := Nat.le_ceil (C ^ 2 + 2 / T)
    have h32 : (32 : ℝ) + Nat.ceil (C ^ 2 + 2 / T) = (M : ℝ) := by
      exact_mod_cast (by omega : 32 + _ = M)
    linarith
  have hM_ge_T : 2 / T ≤ M := by linarith [sq_nonneg C]
  have hh2_le : h ^ 2 ≤ T := by
    have hT_M : 1 ≤ (M : ℝ) * T := by
      calc (1 : ℝ) ≤ 2 := by norm_num
        _ = (2 / T) * T := by field_simp [hT.ne']
        _ ≤ (M : ℝ) * T := mul_le_mul_of_nonneg_right hM_ge_T hT.le
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have h1 : h ≤ 1 := by dsimp only [h]; rw [div_le_one hMpos]; exact hM1
    have hleT : h ≤ T := by dsimp only [h]; rw [div_le_iff₀ hMpos]; linarith
    calc h ^ 2 = h * h := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left h1 hh_pos.le
      _ ≤ T := by linarith
  have hbound := hC M hM4 0 (h ^ 2) le_rfl (pow_pos hh_pos 2) (by linarith)
  have hm2 : 25 * h ^ 3 ≤ meshL2Sq h (cnFullResidual α β M h (h ^ 2) 1 0 0 u J) := by
    rw [meshL2Sq_apply, discreteL2Sq_apply]
    have h0 := hnorm M hM32 0 (h ^ 2) (pow_pos hh_pos 2).ne'
    have h0' : 5 * h ≤ ‖cnFullResidual α β M h (h ^ 2) 1 0 0 u J ⟨0, Nat.succ_pos M⟩‖ := by
      simpa only [h, div_eq_mul_inv, one_mul] using h0
    have h0sq : (5 * h) ^ 2 ≤
        ‖cnFullResidual α β M h (h ^ 2) 1 0 0 u J ⟨0, Nat.succ_pos M⟩‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h0' 2
    have hsum := Finset.single_le_sum (f := fun k : Fin (M + 1) ↦
      ‖cnFullResidual α β M h (h ^ 2) 1 0 0 u J k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)))
    calc 25 * h ^ 3 = h * (5 * h) ^ 2 := by ring
      _ ≤ h * ∑ k : Fin (M + 1), ‖cnFullResidual α β M h (h ^ 2) 1 0 0 u J k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (h0sq.trans hsum) hh_pos.le
  have hrhs_le : C * (h ^ 2 + h ^ 2) ≤ 2 * |C| * h ^ 2 := by
    calc C * (h ^ 2 + h ^ 2) ≤ |C| * (2 * h ^ 2) := by
          rw [show h ^ 2 + h ^ 2 = 2 * h ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = 2 * |C| * h ^ 2 := by ring
  have hsq_le : meshL2Sq h (cnFullResidual α β M h (h ^ 2) 1 0 0 u J) ≤ (2 * |C| * h ^ 2) ^ 2 :=
    (Real.sqrt_le_iff.1 (hbound.trans hrhs_le)).2
  have h4h : (2 * |C| * h ^ 2) ^ 2 = 4 * C ^ 2 * h ^ 4 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  have h25 : 25 * h ^ 3 ≤ 4 * C ^ 2 * h ^ 4 := hm2.trans (hsq_le.trans_eq h4h)
  have h25_div : 25 ≤ 4 * C ^ 2 * h := by
    have := mul_le_mul_of_nonneg_right h25 (one_div_pos.2 (pow_pos hh_pos 3)).le
    have hid1 : 25 * h ^ 3 * (1 / h ^ 3) = 25 := by field_simp [hh_pos.ne']
    have hid2 : 4 * C ^ 2 * h ^ 4 * (1 / h ^ 3) = 4 * C ^ 2 * h := by field_simp [hh_pos.ne']
    linarith [hid1, hid2]
  have hC2_lt : 4 * C ^ 2 * h ≤ 4 := by
    calc 4 * C ^ 2 * h = 4 * (C ^ 2 / M) := by simp [h, div_eq_mul_inv]; ring
      _ ≤ 4 * 1 := by
          gcongr; rw [div_le_one hMpos]; linarith [show 0 ≤ 2 / T by positivity]
      _ = 4 := mul_one 4
  linarith

end FullGridConvergenceErrata

end Papers.arxiv_2406_18793
