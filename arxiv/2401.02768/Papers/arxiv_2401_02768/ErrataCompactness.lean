module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.Errata

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Paper Erratum 4: Non-Compactness of `linearCauchyMap`

Formalizes the constructive counterexample to the compactness claim in Section 3 of Jeffres &
Solanilla (`arXiv:2401.02768`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- `erratum_sec3_linearCauchyMap_not_compact`: on the unbounded domain `ℝ × (0, T)` with
  `f(x) = 2 + cos x`, `linearCauchyMap` sends a bounded sequence of spatial `2πn`-translates `v_n`
  to a sequence without any convergent subsequence in `TauCeti.ParabolicC1HolderSpace`.

## Source correspondence

* Section 3 (`main.tex` L176–179): non-compactness of `T : H_{1+β}(Ω) → H_{1+β}(Ω)` on `ℝ`.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (HolderSpace ParabolicC1HolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal BoundedContinuousFunction

/-! ### 4. Erratum 4: Non-Compactness of `linearCauchyMap` on `ℝ × (0, T)` (`main.tex` L176–179) -/

private lemma holderWith_of_deriv_le_and_abs_le_local {g : ℝ → ℝ} {L M : ℝ} {α : ℝ≥0}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hg : Differentiable ℝ g) (hd : ∀ x, |deriv g x| ≤ L)
    (hb : ∀ x, |g x| ≤ M) (hα : α ≤ 1) :
    HolderWith (⟨L, hL⟩ + 2 * ⟨M, hM⟩) α g := by
  let K : ℝ≥0 := ⟨L, hL⟩
  let M' : ℝ≥0 := ⟨M, hM⟩
  have hlip : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_deriv_le hg fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hd x
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq]
  rcases le_or_gt (dist x y) 1 with hd1 | hd1
  · have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdp
      · rw [← hd0]; exact Real.rpow_nonneg le_rfl _
      · calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y ^ (α : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hdp hd1 (by exact_mod_cast hα)
    calc |g x - g y| ≤ (K : ℝ) * dist x y := by simpa [Real.dist_eq] using hlip.dist_le_mul x y
      _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hL
      _ ≤ ((K + 2 * M' : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]; change L ≤ L + 2 * M; linarith
  · have hpow : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd1.le α.coe_nonneg
    have h2 : |g x - g y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hb x, hb y])
    calc |g x - g y| ≤ 2 * M := h2
      _ ≤ 2 * M * dist x y ^ (α : ℝ) := by nlinarith
      _ ≤ ((K + 2 * M' : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]; change 2 * M ≤ L + 2 * M; linarith

private lemma erratum4Init_exists (β : ℝ≥0) (hβ1 : β ≤ 1) :
    ∃ f : TauCeti.CkHolderSpace 2 β ℝ ℝ, ∀ x : ℝ, f x = 2 + Real.cos x := by
  let f₀ : ℝ → ℝ := fun x ↦ 2 + Real.cos x
  have hf₀_cd : ContDiff ℝ ∞ f₀ := contDiff_const.add Real.contDiff_cos
  have hd1 : deriv f₀ = fun x ↦ -Real.sin x := by
    ext x; exact ((Real.hasDerivAt_cos x).const_add 2).deriv
  have hd2 : deriv (deriv f₀) = fun x ↦ -Real.cos x := by
    ext x; rw [hd1]; exact (Real.hasDerivAt_sin x).neg.deriv
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f₀ x‖ ≤ C := by
    intro i hi
    refine ⟨3, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    interval_cases i
    · rw [iteratedDeriv_zero]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos two_pos]; linarith [Real.abs_cos_le_one x])
    · rw [iteratedDeriv_one, hd1, abs_neg]; exact (Real.abs_sin_le_one x).trans (by norm_num)
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2, abs_neg]
      exact (Real.abs_cos_le_one x).trans (by norm_num)
  have hnegcos : HolderWith (⟨1, zero_le_one⟩ + 2 * ⟨1, zero_le_one⟩) β
      (fun x : ℝ ↦ -Real.cos x) :=
    holderWith_of_deriv_le_and_abs_le_local zero_le_one zero_le_one Real.differentiable_cos.neg
      (fun x ↦ by
        rw [show deriv (fun y : ℝ ↦ -Real.cos y) x = Real.sin x from
          (Real.hasDerivAt_cos x).fun_neg.deriv.trans (neg_neg _)]
        exact Real.abs_sin_le_one x)
      (fun x ↦ by rw [abs_neg]; exact Real.abs_cos_le_one x) hβ1
  have hholder_hw : HolderWith (3 : ℝ≥0) β (_root_.iteratedFDeriv ℝ 2 f₀) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    rw [dist_eq_norm]
    have hcos_bd : |-Real.cos x - -Real.cos y| ≤ ((3 : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ) := by
      have h1 := hnegcos.dist_le x y
      have h3 : (⟨1, zero_le_one⟩ + 2 * ⟨1, zero_le_one⟩ : ℝ≥0) = 3 :=
        NNReal.eq (by change (1 : ℝ) + 2 * 1 = 3; norm_num)
      rw [Real.dist_eq, h3] at h1
      exact h1
    refine (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_).trans hcos_bd
    rw [sub_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, iteratedDeriv_one, hd2]
    simp only [smul_eq_mul, ← mul_sub, norm_mul, norm_prod, Real.norm_eq_abs]
    rw [mul_comm]
  have hholder : MemHolder β (_root_.iteratedFDeriv ℝ 2 f₀) := hholder_hw.memHolder
  let f := TauCeti.CkHolderSpace.ofContDiff f₀ (hf₀_cd.of_le (by simp)) hbdd hholder
  exact ⟨f, congrFun (TauCeti.CkHolderSpace.coe_ofContDiff _ _ _ _)⟩

private lemma erratum4_shift_solution {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℝ} (hT : 0 < T)
    (f : TauCeti.CkHolderSpace 2 β ℝ ℝ) (hf_eq : ∀ x : ℝ, f x = 2 + Real.cos x)
    (v₀ vₙ : ParabolicC1HolderSpace β ℝ ℝ 0 T) (n : ℕ)
    (hv_val : ∀ x (t : Set.Icc (0 : ℝ) T),
      vₙ (ParabolicSpaceTime.slabMk x t) =
        v₀ (ParabolicSpaceTime.slabMk (x - 2 * Real.pi * n) t))
    (hv_grad : ∀ x (t : Set.Icc (0 : ℝ) T),
      ParabolicC1HolderSpace.spatialFDerivL vₙ (ParabolicSpaceTime.slabMk x t) 1 =
        ParabolicC1HolderSpace.spatialFDerivL v₀
          (ParabolicSpaceTime.slabMk (x - 2 * Real.pi * n) t) 1) :
    ∀ x (t : Set.Icc (0 : ℝ) T),
      linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f vₙ (ParabolicSpaceTime.slabMk x t) =
        linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f v₀
          (ParabolicSpaceTime.slabMk (x - 2 * Real.pi * n) t) := by
  let u₀ := linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f v₀
  let uₙ := linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f vₙ
  let σ : ParabolicSpaceTime.slab (E := ℝ) 0 T → ParabolicSpaceTime.slab (E := ℝ) 0 T :=
    ParabolicSpaceTime.slabSpaceMap (fun x : ℝ ↦ x - 2 * Real.pi * n)
  have hσ_lip : LipschitzWith 1 σ := by
    have hsub : Isometry (fun x : ℝ ↦ x - 2 * Real.pi * n) :=
      Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
    simpa [σ] using ParabolicSpaceTime.lipschitzWith_slabSpaceMap (a := 0) (b := T)
      hsub.lipschitzWith
  let u_val : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ ℝ :=
    (ParabolicC2HolderSpace.valueL u₀).compContinuous ⟨σ, hσ_lip.continuous⟩
  let u_ux : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ (ℝ →L[ℝ] ℝ) :=
    (ParabolicC2HolderSpace.spatialFDerivL u₀).compContinuous ⟨σ, hσ_lip.continuous⟩
  let u_uxx : HolderSpace β (ParabolicSpaceTime.slab (E := ℝ) 0 T) (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
    HolderSpace.compLipschitzL σ hσ_lip (ParabolicC2HolderSpace.spatialSecondFDerivL u₀)
  let u_ut : HolderSpace β (ParabolicSpaceTime.slab (E := ℝ) 0 T) ℝ :=
    HolderSpace.compLipschitzL σ hσ_lip (ParabolicC2HolderSpace.timeDerivL u₀)
  have hlin_sub : ∀ x : ℝ,
      HasFDerivAt (fun y : ℝ ↦ y - 2 * Real.pi * n) (ContinuousLinearMap.id ℝ ℝ) x := fun x ↦ by
    simpa using (hasFDerivAt_id x).sub_const (2 * Real.pi * n)
  have h_hx : ∀ t x, HasFDerivAt (fun y ↦ u_val (ParabolicSpaceTime.slabMk y t))
      (u_ux (ParabolicSpaceTime.slabMk x t)) x := fun t x ↦ by
    have hcomp := (u₀.hasSpatialFDerivAt t (x - 2 * Real.pi * n)).comp x (hlin_sub x)
    simpa [u_val, u_ux, σ, ParabolicSpaceTime.slabSpaceMap_slabMk, Function.comp_def] using hcomp
  have h_hxx : ∀ t x, HasFDerivAt (fun y ↦ u_ux (ParabolicSpaceTime.slabMk y t))
      (u_uxx (ParabolicSpaceTime.slabMk x t)) x := fun t x ↦ by
    have hcomp := (u₀.hasSpatialSecondFDerivAt t (x - 2 * Real.pi * n)).comp x (hlin_sub x)
    simpa [u_ux, u_uxx, σ, HolderSpace.compLipschitzL_apply,
      ParabolicSpaceTime.slabSpaceMap_slabMk, Function.comp_def] using hcomp
  have h_ht : ∀ x (t : Set.Icc (0 : ℝ) T),
      HasDerivWithinAt (ParabolicC2HolderSpace.timeExtension hT.le u_val x)
        (u_ut (ParabolicSpaceTime.slabMk x t)) (Set.Icc 0 T) t := fun x t ↦ by
    have heq : ParabolicC2HolderSpace.timeExtension hT.le u_val x =
        ParabolicC2HolderSpace.timeExtension hT.le u₀ (x - 2 * Real.pi * n) := by
      ext s
      simp [ParabolicC2HolderSpace.timeExtension_def, u_val, σ,
        ParabolicSpaceTime.slabSpaceMap_slabMk]
    rw [heq]
    simpa [u_ut, σ, HolderSpace.compLipschitzL_apply,
      ParabolicSpaceTime.slabSpaceMap_slabMk] using
      u₀.hasTimeDerivWithinAt (x - 2 * Real.pi * n) t
  let w : ParabolicC2HolderSpace β ℝ ℝ hT :=
    ParabolicC2HolderSpace.mk u_val u_ux u_uxx u_ut h_hx h_hxx h_ht
  have hu₀_sol := linearCauchyC2Map_pde_and_init hβ0 hβ1 zero_lt_one hT f v₀
  have huₙ_sol := linearCauchyC2Map_pde_and_init hβ0 hβ1 zero_lt_one hT f vₙ
  let aMat : Fin 1 → Fin 1 →
      HolderSpace β (ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
    fun _ _ ↦ cauchyDiffusivityHolder hβ1.le zero_lt_one vₙ
  have h_inj : Function.Injective (ParabolicC2HolderSpace.euclideanCauchyDataL
      (ht := hT) hβ1.le aMat 0 0) := by
    refine ParabolicC2HolderSpace.injective_euclideanCauchyDataL hβ1.le fun p ξ ↦ ?_
    simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Fin.isValue, aMat, cauchyDiffusivityHolder_apply]
    rw [mul_left_comm, ← sq]
    exact mul_nonneg (modifiedDiffusivity_pos zero_lt_one _ _).le (sq_nonneg _)
  have heq_eucl : (parabolicC2ToFin1CLE hT) w = (parabolicC2ToFin1CLE hT) uₙ := by
    apply h_inj
    rw [ParabolicC2HolderSpace.euclideanCauchyDataL_apply,
      ParabolicC2HolderSpace.euclideanCauchyDataL_apply]
    have h_op_zero : ∀ (z : ParabolicC2HolderSpace β ℝ ℝ hT),
        (∀ x (t : Set.Icc (0 : ℝ) T),
          ParabolicC2HolderSpace.timeDerivL z (ParabolicSpaceTime.slabMk x t) =
            modifiedDiffusivity 1 (vₙ (ParabolicSpaceTime.slabMk x t))
              (ParabolicC1HolderSpace.spatialFDerivL vₙ (ParabolicSpaceTime.slabMk x t) 1) *
              ParabolicC2HolderSpace.spatialSecondFDerivL z
                (ParabolicSpaceTime.slabMk x t) 1 1) →
        ParabolicC2HolderSpace.euclideanParabolicOperatorL hβ1.le aMat 0 0
          ((parabolicC2ToFin1CLE hT) z) = 0 := by
      intro z hz
      ext p
      obtain ⟨x_e, t, rfl⟩ : ∃ x t, ParabolicSpaceTime.slabMk x t = p :=
        ⟨_, _, ParabolicSpaceTime.slabMk_space_slabTime p⟩
      rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, HolderSpace.zero_apply]
      simp only [Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, HolderSpace.zero_apply,
        zero_mul, add_zero, sub_eq_zero]
      have ha_eq : aMat 0 0 (ParabolicSpaceTime.slabMk x_e t) =
          modifiedDiffusivity 1 (vₙ (ParabolicSpaceTime.slabMk (x_e 0) t))
            (ParabolicC1HolderSpace.spatialFDerivL vₙ
              (ParabolicSpaceTime.slabMk (x_e 0) t) 1) := by
        simp [aMat, cauchyDiffusivityHolder_apply, ParabolicSpaceTime.slabSpaceMap_slabMk]
      have ht_eq : ParabolicC2HolderSpace.timeDerivL ((parabolicC2ToFin1CLE hT) z)
          (ParabolicSpaceTime.slabMk x_e t) =
          ParabolicC2HolderSpace.timeDerivL z (ParabolicSpaceTime.slabMk (x_e 0) t) := by
        simp [ParabolicSpaceTime.slabSpaceMap_slabMk, realToEuclFin1_symm_apply]
      have hxx_eq : ParabolicC2HolderSpace.spatialSecondFDerivL ((parabolicC2ToFin1CLE hT) z)
          (ParabolicSpaceTime.slabMk x_e t) (EuclideanSpace.single 0 1)
            (EuclideanSpace.single 0 1) =
          ParabolicC2HolderSpace.spatialSecondFDerivL z
            (ParabolicSpaceTime.slabMk (x_e 0) t) 1 1 := by
        simp [ParabolicSpaceTime.slabSpaceMap_slabMk, realToEuclFin1_symm_apply]
      rw [ht_eq, ha_eq, hxx_eq, hz (x_e 0) t]
    have hw_pde : ∀ x (t : Set.Icc (0 : ℝ) T),
        ParabolicC2HolderSpace.timeDerivL w (ParabolicSpaceTime.slabMk x t) =
          modifiedDiffusivity 1 (vₙ (ParabolicSpaceTime.slabMk x t))
            (ParabolicC1HolderSpace.spatialFDerivL vₙ (ParabolicSpaceTime.slabMk x t) 1) *
            ParabolicC2HolderSpace.spatialSecondFDerivL w
              (ParabolicSpaceTime.slabMk x t) 1 1 := by
      intro x t
      have h1 : ParabolicC2HolderSpace.timeDerivL w (ParabolicSpaceTime.slabMk x t) =
          ParabolicC2HolderSpace.timeDerivL u₀
            (ParabolicSpaceTime.slabMk (x - 2 * Real.pi * n) t) := by
        simp [w, u_ut, σ, HolderSpace.compLipschitzL_apply, ParabolicSpaceTime.slabSpaceMap_slabMk]
      have h2 : ParabolicC2HolderSpace.spatialSecondFDerivL w
          (ParabolicSpaceTime.slabMk x t) 1 1 =
          ParabolicC2HolderSpace.spatialSecondFDerivL u₀
            (ParabolicSpaceTime.slabMk (x - 2 * Real.pi * n) t) 1 1 := by
        simp [w, u_uxx, σ, HolderSpace.compLipschitzL_apply, ParabolicSpaceTime.slabSpaceMap_slabMk]
      rw [h1, h2, hv_val x t, hv_grad x t, hu₀_sol.1 (x - 2 * Real.pi * n) t]
    have hw_trace : ((parabolicC2ToFin1CLE hT) w).spatialTrace ⟨0, left_mem_Icc.mpr hT.le⟩ =
        ((parabolicC2ToFin1CLE hT) uₙ).spatialTrace ⟨0, left_mem_Icc.mpr hT.le⟩ := by
      ext x_e
      simp only [ParabolicC2HolderSpace.spatialTrace_apply, parabolicC2ToFin1CLE_apply,
        ParabolicSpaceTime.slabSpaceMap_slabMk, realToEuclFin1_symm_apply]
      have hw0 : w (ParabolicSpaceTime.slabMk (x_e 0) ⟨0, left_mem_Icc.mpr hT.le⟩) =
          f (x_e 0) := by
        have hw_eval : w (ParabolicSpaceTime.slabMk (x_e 0) ⟨0, left_mem_Icc.mpr hT.le⟩) =
            u₀ (ParabolicSpaceTime.slabMk (x_e 0 - 2 * Real.pi * n)
              ⟨0, left_mem_Icc.mpr hT.le⟩) := by
          simp [w, u_val, σ, ParabolicSpaceTime.slabSpaceMap_slabMk]
        rw [hw_eval, hu₀_sol.2 (x_e 0 - 2 * Real.pi * n), hf_eq, hf_eq,
          show x_e 0 - 2 * Real.pi * (n : ℝ) = x_e 0 - (n : ℝ) * (2 * Real.pi) by ring,
          Real.cos_sub_nat_mul_two_pi]
      rw [hw0, huₙ_sol.2 (x_e 0)]
    exact Prod.ext ((h_op_zero w hw_pde).trans (h_op_zero uₙ huₙ_sol.1).symm) hw_trace
  have hw_eq := (parabolicC2ToFin1CLE hT).injective heq_eucl
  intro x t
  have hw_pt := congrArg (fun z ↦ z (ParabolicSpaceTime.slabMk x t)) hw_eq
  dsimp only [uₙ] at hw_pt
  rw [← hw_pt]
  simp [w, u_val, u₀, σ, ParabolicSpaceTime.slabSpaceMap_slabMk]

private lemma erratum4_u0_exp_decay {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℝ} (hT : 0 < T)
    (f : TauCeti.CkHolderSpace 2 β ℝ ℝ) (hf_eq : ∀ x : ℝ, f x = 2 + Real.cos x)
    (v₀ : ParabolicC1HolderSpace β ℝ ℝ 0 T)
    (hv₀_out : ∀ x (t : Set.Icc (0 : ℝ) T), 1 ≤ |x| →
      v₀ (ParabolicSpaceTime.slabMk x t) = 2 ∧
        ParabolicC1HolderSpace.spatialFDerivL v₀ (ParabolicSpaceTime.slabMk x t) 1 = 0)
    (x₀ : ℝ) (hx₀ : 1 < x₀) (t₀ : Set.Icc (0 : ℝ) T) :
    let u₀ := linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f v₀
    let M₀ : ℝ := ‖ParabolicC2HolderSpace.valueL u₀‖ + 3
    |u₀ (ParabolicSpaceTime.slabMk x₀ t₀) - (2 + Real.exp (-(t₀ : ℝ) / 2) * Real.cos x₀)| ≤
      M₀ * Real.exp ((t₀ : ℝ) + 1 - x₀) + M₀ * Real.exp ((t₀ : ℝ) - x₀) := by
  intro u₀ M₀
  have hu₀_sol := linearCauchyC2Map_pde_and_init hβ0 hβ1 zero_lt_one hT f v₀
  let uc : ℝ → ℝ → ℝ := fun y s ↦ 2 + Real.exp (-s / 2) * Real.cos y
  let B : ℝ → ℝ → ℝ := fun y s ↦
    M₀ * Real.exp (s + 1 - y) + M₀ * Real.exp (s + y - 2 * x₀)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hc_bd : ∀ y s : ℝ, s ∈ Set.Icc 0 T →
      |ParabolicC2HolderSpace.timeExtension hT.le u₀ y s - uc y s| ≤ M₀ := fun y s hs ↦ by
    have h1 : |ParabolicC2HolderSpace.timeExtension hT.le u₀ y s| ≤
        ‖ParabolicC2HolderSpace.valueL u₀‖ := by
      simpa [Real.norm_eq_abs] using
        ParabolicC2HolderSpace.norm_timeExtension_le hT.le (ParabolicC2HolderSpace.valueL u₀) s y
    have h2 : |uc y s| ≤ 3 := by
      have hexp : |Real.exp (-s / 2)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hs.1]
      calc |2 + Real.exp (-s / 2) * Real.cos y|
          ≤ |2| + |Real.exp (-s / 2) * Real.cos y| := abs_add_le _ _
        _ ≤ 2 + 1 * 1 := by
            rw [abs_of_pos two_pos, abs_mul]
            exact add_le_add_right (mul_le_mul hexp (Real.abs_cos_le_one y) (abs_nonneg _)
              zero_le_one) 2
        _ = 3 := by norm_num
    exact (abs_sub _ _).trans (by dsimp only [M₀]; linarith)
  have hsign_le : ∀ sig : ℝ, |sig| ≤ 1 →
      ∀ y ∈ Set.Icc (1 : ℝ) (2 * x₀), ∀ s ∈ Set.Icc (0 : ℝ) T,
        sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ y s - uc y s) - B y s ≤ 0 := by
    intro sig hsig
    let w : ℝ → ℝ → ℝ := fun y s ↦
      sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ y s - uc y s) - B y s
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
        (Set.Icc 1 (2 * x₀) ×ˢ Set.Icc 0 T) := by
      have hu_c : Continuous
          (fun p : ℝ × ℝ ↦ ParabolicC2HolderSpace.timeExtension hT.le u₀ p.1 p.2) :=
        (ParabolicC2HolderSpace.continuous_timeExtension hT.le
          (ParabolicC2HolderSpace.valueL u₀).continuous).comp continuous_swap
      have huc_c : Continuous (fun p : ℝ × ℝ ↦ uc p.1 p.2) :=
        continuous_const.add ((Real.continuous_exp.comp (continuous_snd.neg.div_const 2)).mul
          (Real.continuous_cos.comp continuous_fst))
      have hB_c : Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2) :=
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_snd.add continuous_const).sub continuous_fst))).add
          (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_snd.add continuous_fst).sub continuous_const)))
      exact ((continuous_const.mul (hu_c.sub huc_c)).sub hB_c).continuousOn
    have hB_x_deriv : ∀ z s, HasDerivAt (fun r ↦ B r s)
        (-M₀ * Real.exp (s + 1 - z) + M₀ * Real.exp (s + z - 2 * x₀)) z := fun z s ↦ by
      have hd1 : HasDerivAt (fun r ↦ M₀ * Real.exp (s + 1 - r))
          (-M₀ * Real.exp (s + 1 - z)) z := by
        have hl : HasDerivAt (fun r : ℝ ↦ s + 1 - r) (-1) z := by
          simpa using (hasDerivAt_id' z).const_sub (s + 1)
        convert hl.exp.const_mul M₀ using 1; ring
      have hd2 : HasDerivAt (fun r ↦ M₀ * Real.exp (s + r - 2 * x₀))
          (M₀ * Real.exp (s + z - 2 * x₀)) z := by
        have hl : HasDerivAt (fun r : ℝ ↦ s + r - 2 * x₀) 1 z := by
          simpa using ((hasDerivAt_id' z).const_add s).sub_const (2 * x₀)
        convert hl.exp.const_mul M₀ using 1; ring
      exact hd1.fun_add hd2
    have hw_x_deriv : ∀ z s (hs : s ∈ Set.Icc 0 T), HasDerivAt (fun r ↦ w r s)
        (sig * (ParabolicC2HolderSpace.spatialFDerivL u₀ (ParabolicSpaceTime.slabMk z ⟨s, hs⟩) 1 -
          (-Real.exp (-s / 2) * Real.sin z)) -
          (-M₀ * Real.exp (s + 1 - z) + M₀ * Real.exp (s + z - 2 * x₀))) z :=
      fun z s hs ↦ by
        have hu_d : HasDerivAt (fun r ↦ ParabolicC2HolderSpace.timeExtension hT.le u₀ r s)
            (ParabolicC2HolderSpace.spatialFDerivL u₀
              (ParabolicSpaceTime.slabMk z ⟨s, hs⟩) 1) z := by
          have hfn : (fun r ↦ ParabolicC2HolderSpace.timeExtension hT.le u₀ r s) =
              fun r ↦ u₀ (ParabolicSpaceTime.slabMk r ⟨s, hs⟩) :=
            funext fun r ↦ ParabolicC2HolderSpace.timeExtension_of_mem hT.le u₀ r ⟨s, hs⟩
          rw [hfn]; exact (u₀.hasSpatialFDerivAt ⟨s, hs⟩ z).hasDerivAt
        have huc_d : HasDerivAt (fun r ↦ uc r s) (-Real.exp (-s / 2) * Real.sin z) z := by
          convert ((Real.hasDerivAt_cos z).const_mul (Real.exp (-s / 2))).const_add 2 using 1
          ring
        exact ((hu_d.sub huc_d).const_mul sig).sub (hB_x_deriv z s)
    have hw_xx_deriv : ∀ z s (hs : s ∈ Set.Icc 0 T), HasDerivAt (deriv (fun r ↦ w r s))
        (sig * (ParabolicC2HolderSpace.spatialSecondFDerivL u₀
            (ParabolicSpaceTime.slabMk z ⟨s, hs⟩) 1 1 -
          (-Real.exp (-s / 2) * Real.cos z)) - B z s) z := fun z s hs ↦ by
      rw [show deriv (fun r ↦ w r s) = fun y ↦
          sig * (ParabolicC2HolderSpace.spatialFDerivL u₀ (ParabolicSpaceTime.slabMk y ⟨s, hs⟩) 1 -
            (-Real.exp (-s / 2) * Real.sin y)) -
            (-M₀ * Real.exp (s + 1 - y) + M₀ * Real.exp (s + y - 2 * x₀)) from
        funext fun y ↦ (hw_x_deriv y s hs).deriv]
      have hu_xx : HasDerivAt
          (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u₀
            (ParabolicSpaceTime.slabMk y ⟨s, hs⟩) 1)
          (ParabolicC2HolderSpace.spatialSecondFDerivL u₀
            (ParabolicSpaceTime.slabMk z ⟨s, hs⟩) 1 1) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp z
          (u₀.hasSpatialSecondFDerivAt ⟨s, hs⟩ z)).hasDerivAt
      have huc_xx : HasDerivAt (fun y ↦ -Real.exp (-s / 2) * Real.sin y)
          (-Real.exp (-s / 2) * Real.cos z) z :=
        (Real.hasDerivAt_sin z).const_mul _
      have hB_xx : HasDerivAt
          (fun y ↦ -M₀ * Real.exp (s + 1 - y) + M₀ * Real.exp (s + y - 2 * x₀)) (B z s) z := by
        have hd1 : HasDerivAt (fun r ↦ -M₀ * Real.exp (s + 1 - r))
            (M₀ * Real.exp (s + 1 - z)) z := by
          have hl : HasDerivAt (fun r : ℝ ↦ s + 1 - r) (-1) z := by
            simpa using (hasDerivAt_id' z).const_sub (s + 1)
          convert hl.exp.const_mul (-M₀) using 1; ring
        have hd2 : HasDerivAt (fun r ↦ M₀ * Real.exp (s + r - 2 * x₀))
            (M₀ * Real.exp (s + z - 2 * x₀)) z := by
          have hl : HasDerivAt (fun r : ℝ ↦ s + r - 2 * x₀) 1 z := by
            simpa using ((hasDerivAt_id' z).const_add s).sub_const (2 * x₀)
          convert hl.exp.const_mul M₀ using 1; ring
        exact hd1.fun_add hd2
      exact ((hu_xx.sub huc_xx).const_mul sig).sub hB_xx
    refine finiteInterval_parabolic_le_of_subsolution (by linarith : (1 : ℝ) < 2 * x₀) hT
      (w := w) (A := fun _ _ ↦ 1 / 2) (B := fun _ _ ↦ 0)
      (wt := fun y s ↦
        if hs : s ∈ Set.Icc 0 T then
          sig * (ParabolicC2HolderSpace.timeDerivL u₀ (ParabolicSpaceTime.slabMk y ⟨s, hs⟩) -
            (-(1 / 2) * Real.exp (-s / 2) * Real.cos y)) - B y s
        else 0)
      hcont (fun _ _ _ _ ↦ by norm_num)
      (fun y _ s hs ↦ (hw_x_deriv y s (Set.Ioc_subset_Icc_self hs)).differentiableAt)
      (fun y _ s hs ↦ (hw_xx_deriv y s (Set.Ioc_subset_Icc_self hs)).differentiableAt)
      ?_ ?_ ?_ ?_ ?_
    · intro y _ s hs
      have hs' := Set.Ioc_subset_Icc_self hs
      simp only [hs', ↓reduceDIte]
      have hd_uc : HasDerivWithinAt (uc y) (-(1 / 2) * Real.exp (-s / 2) * Real.cos y)
          (Set.Icc 0 T) s := by
        have hl : HasDerivAt (fun r : ℝ ↦ -r / 2) (-(1 / 2)) s := by
          convert ((hasDerivAt_id' s).neg.div_const 2) using 1; norm_num
        exact ((hl.exp.mul_const (Real.cos y)).const_add (2 : ℝ)).congr_deriv
          (by ring) |>.hasDerivWithinAt
      have hd_B : HasDerivWithinAt (B y) (B y s) (Set.Icc 0 T) s := by
        have h1 : HasDerivAt (fun r ↦ M₀ * Real.exp (r + 1 - y))
            (M₀ * Real.exp (s + 1 - y)) s := by
          have hl : HasDerivAt (fun r : ℝ ↦ r + 1 - y) 1 s := by
            simpa using ((hasDerivAt_id' s).add_const 1).sub_const y
          convert hl.exp.const_mul M₀ using 1; ring
        have h2 : HasDerivAt (fun r ↦ M₀ * Real.exp (r + y - 2 * x₀))
            (M₀ * Real.exp (s + y - 2 * x₀)) s := by
          have hl : HasDerivAt (fun r : ℝ ↦ r + y - 2 * x₀) 1 s := by
            simpa using ((hasDerivAt_id' s).add_const y).sub_const (2 * x₀)
          convert hl.exp.const_mul M₀ using 1; ring
        exact (h1.fun_add h2).hasDerivWithinAt
      exact (((u₀.hasTimeDerivWithinAt y ⟨s, hs'⟩).sub hd_uc).const_mul sig).sub hd_B
    · intro y hy s hs
      have hs' := Set.Ioc_subset_Icc_self hs
      simp only [hs', ↓reduceDIte]
      have hy_ge1 : 1 ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1.le
      obtain ⟨hv_eq, hv_gr⟩ := hv₀_out y ⟨s, hs'⟩ hy_ge1
      have hdiff_eq : modifiedDiffusivity 1 (v₀ (ParabolicSpaceTime.slabMk y ⟨s, hs'⟩))
          (ParabolicC1HolderSpace.spatialFDerivL v₀ (ParabolicSpaceTime.slabMk y ⟨s, hs'⟩) 1) =
          1 / 2 := by
        rw [hv_eq, hv_gr, modifiedDiffusivity_def,
          smoothTruncG_eq_id zero_lt_one (by norm_num : (1 : ℝ) / 2 ≤ 2)]
        norm_num
      have hu_pde_y := hu₀_sol.1 y ⟨s, hs'⟩
      rw [hdiff_eq] at hu_pde_y
      rw [(hw_xx_deriv y s hs').deriv, hu_pde_y, zero_mul, add_zero]
      have hB_nn : 0 ≤ B y s := by dsimp only [B]; positivity
      have heq_alg : -(sig * (1 / 2 *
          ParabolicC2HolderSpace.spatialSecondFDerivL u₀
            (ParabolicSpaceTime.slabMk y ⟨s, hs'⟩) 1 1 -
          -(1 / 2) * Real.exp (-s / 2) * Real.cos y) - B y s) +
        1 / 2 * (sig * (ParabolicC2HolderSpace.spatialSecondFDerivL u₀
          (ParabolicSpaceTime.slabMk y ⟨s, hs'⟩) 1 1 - -Real.exp (-s / 2) * Real.cos y) -
          B y s) = (1 / 2) * B y s := by ring
      rw [heq_alg]; linarith
    · intro y _
      have heq_u : ParabolicC2HolderSpace.timeExtension hT.le u₀ y 0 = f y := by
        rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u₀ y ⟨0, left_mem_Icc.mpr hT.le⟩]
        exact hu₀_sol.2 y
      have huc0 : uc y 0 = f y := by simp [uc, hf_eq y]
      have hB_nn : 0 ≤ B y 0 := by dsimp only [B]; positivity
      dsimp only [w]; rw [heq_u, huc0, sub_self, mul_zero, zero_sub]; linarith
    · intro s hs
      have hbd := hc_bd 1 s hs
      have hexp : M₀ ≤ B 1 s := by
        have he1 : 1 ≤ Real.exp (s + 1 - 1) := Real.one_le_exp (by linarith [hs.1])
        have he2 : 0 ≤ M₀ * Real.exp (s + 1 - 2 * x₀) := by positivity
        dsimp only [B]; nlinarith
      have hmul : sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ 1 s - uc 1 s) ≤ M₀ := by
        calc sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ 1 s - uc 1 s)
            ≤ |sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ 1 s - uc 1 s)| := le_abs_self _
          _ = |sig| * |ParabolicC2HolderSpace.timeExtension hT.le u₀ 1 s - uc 1 s| := abs_mul _ _
          _ ≤ 1 * M₀ := mul_le_mul hsig hbd (abs_nonneg _) zero_le_one
          _ = M₀ := one_mul _
      dsimp only [w]; linarith
    · intro s hs
      have hbd := hc_bd (2 * x₀) s hs
      have hexp : M₀ ≤ B (2 * x₀) s := by
        have he2 : 1 ≤ Real.exp (s + 2 * x₀ - 2 * x₀) := Real.one_le_exp (by linarith [hs.1])
        have he1 : 0 ≤ M₀ * Real.exp (s + 1 - 2 * x₀) := by positivity
        dsimp only [B]; nlinarith
      have hmul :
          sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ (2 * x₀) s - uc (2 * x₀) s) ≤
            M₀ := by
        calc sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ (2 * x₀) s - uc (2 * x₀) s)
            ≤ |sig * (ParabolicC2HolderSpace.timeExtension hT.le u₀ (2 * x₀) s -
                uc (2 * x₀) s)| := le_abs_self _
          _ = |sig| * |ParabolicC2HolderSpace.timeExtension hT.le u₀ (2 * x₀) s -
                uc (2 * x₀) s| := abs_mul _ _
          _ ≤ 1 * M₀ := mul_le_mul hsig hbd (abs_nonneg _) zero_le_one
          _ = M₀ := one_mul _
      dsimp only [w]; linarith
  have hx_mem : x₀ ∈ Set.Icc (1 : ℝ) (2 * x₀) := ⟨hx₀.le, by linarith⟩
  have h1 := hsign_le 1 (by norm_num) x₀ hx_mem (t₀ : ℝ) t₀.2
  have h2 := hsign_le (-1) (by norm_num) x₀ hx_mem (t₀ : ℝ) t₀.2
  rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u₀ x₀ t₀] at h1 h2
  have hB_eq : B x₀ (t₀ : ℝ) =
      M₀ * Real.exp ((t₀ : ℝ) + 1 - x₀) + M₀ * Real.exp ((t₀ : ℝ) - x₀) := by
    dsimp only [B]; rw [show (t₀ : ℝ) + x₀ - 2 * x₀ = (t₀ : ℝ) - x₀ by ring]
  rw [hB_eq] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma erratum4_toC1L_not_compact
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℝ} (hT : 0 < T) :
    ∃ (f : TauCeti.CkHolderSpace 2 β ℝ ℝ) (C : ℝ)
      (v : ℕ → ParabolicC1HolderSpace β ℝ ℝ 0 T),
      0 < C ∧
      (∀ x : ℝ, f x = 2 + Real.cos x) ∧
      (∀ n : ℕ, v n ∈ Metric.closedBall (0 : ParabolicC1HolderSpace β ℝ ℝ 0 T) C) ∧
      ¬ IsCompact (closure
        ((fun w ↦ ParabolicC2HolderSpace.toC1L hβ1.le
            (linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f w)) ''
          Metric.closedBall (0 : ParabolicC1HolderSpace β ℝ ℝ 0 T) C)) := by
  obtain ⟨f, hf_eq⟩ := erratum4Init_exists β hβ1.le
  let φ : ℝ → ℝ := fun y ↦ 2 + flatIntervalCutoff (9 / 8) y
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_flatIntervalCutoff (9 / 8))
  have hφ_bd : ∀ y : ℝ, 2 ≤ φ y ∧ φ y ≤ 3 := fun y ↦ by
    have hchi := flatIntervalCutoff_mem_Icc (9 / 8) y
    dsimp only [φ]; exact ⟨by linarith [hchi.1], by linarith [hchi.2]⟩
  have hφ_out : ∀ y : ℝ, 1 ≤ |y| → φ y = 2 := fun y hy ↦ by
    dsimp only [φ]
    rw [flatIntervalCutoff_eq_zero (by linarith : 9 / 8 - 1 / 4 ≤ |y|), add_zero]
  obtain ⟨K₁, K₂, _, hK₁, hK₂, _, hflat_bd⟩ := flatIntervalCutoff_deriv_bounds
  have hdφ_bd : ∀ y : ℝ, |deriv φ y| ≤ K₁ ∧ |deriv (deriv φ) y| ≤ K₂ := fun y ↦ by
    have hd1 : deriv φ = deriv (flatIntervalCutoff (9 / 8)) :=
      funext fun z ↦ deriv_const_add 2
    rw [hd1]; exact ⟨(hflat_bd (9 / 8) y).1, (hflat_bd (9 / 8) y).2.1⟩
  let H₁ : ℝ≥0 := ⟨K₂, hK₂⟩ + 2 * ⟨K₁, hK₁⟩
  have hdφ_holder : HolderWith H₁ β (deriv φ) :=
    holderWith_of_deriv_le_and_abs_le_local hK₂ hK₁
      ((contDiff_infty_iff_deriv.mp hφ_cd).2.differentiable (by simp))
      (fun y ↦ (hdφ_bd y).2) (fun y ↦ (hdφ_bd y).1) hβ1.le
  let ux_fn : ℕ → ParabolicSpaceTime.slab (E := ℝ) 0 T → (ℝ →L[ℝ] ℝ) := fun n p ↦
    (deriv φ ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)) •
      ContinuousLinearMap.id ℝ ℝ
  have hux_holder : ∀ n : ℕ, HolderWith H₁ β (ux_fn n) := fun n ↦ by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hclm : dist (ux_fn n p) (ux_fn n q) =
        dist (deriv φ ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n))
          (deriv φ ((q : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)) := by
      have hsub : ux_fn n p - ux_fn n q =
          (deriv φ ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n) -
            deriv φ ((q : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)) •
            ContinuousLinearMap.id ℝ ℝ := by ext; simp [ux_fn]
      rw [Real.dist_eq, dist_eq_norm, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs]
    rw [hclm]
    have hw := hdφ_holder.dist_le
      ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
      ((q : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
    have hd_sub : dist ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
        ((q : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n) ≤ dist p q := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ParabolicSpaceTime.dist_space_le
        (p : ParabolicSpaceTime ℝ) (q : ParabolicSpaceTime ℝ)
    exact hw.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd_sub β.coe_nonneg) H₁.coe_nonneg)
  let v_fn : ℕ → ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun n p ↦
    φ ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
  have hv_cont : ∀ n : ℕ, Continuous (v_fn n) := fun n ↦ hφ_cd.continuous.comp
    (ParabolicSpaceTime.continuous_space.comp continuous_subtype_val |>.sub continuous_const)
  let v_u : ℕ → ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ ℝ := fun n ↦
    BoundedContinuousFunction.mkOfBound ⟨v_fn n, hv_cont n⟩ 6 fun p q ↦ by
      rw [Real.dist_eq, abs_le]
      have hp := hφ_bd ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
      have hq := hφ_bd ((q : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
      change -6 ≤ v_fn n p - v_fn n q ∧ v_fn n p - v_fn n q ≤ 6
      exact ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
  have hv_u_val : ∀ n p, v_u n p = v_fn n p := fun n p ↦ by
    simp [v_u, BoundedContinuousFunction.mkOfBound_coe]
  have hv_ux_cont : ∀ n : ℕ, Continuous (ux_fn n) := fun n ↦ (hux_holder n).continuous hβ0
  let v_ux_bcf : ℕ → ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ (ℝ →L[ℝ] ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfBound ⟨ux_fn n, hv_ux_cont n⟩ (2 * K₁) fun p q ↦ by
      rw [dist_eq_norm]
      have hn : ∀ r, ‖ux_fn n r‖ ≤ K₁ := fun r ↦ by
        dsimp only [ux_fn]
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
        exact (hdφ_bd _).1
      change ‖ux_fn n p - ux_fn n q‖ ≤ 2 * K₁
      exact (norm_sub_le _ _).trans (by linarith [hn p, hn q])
  let v_ux : ℕ → HolderSpace β (ParabolicSpaceTime.slab (E := ℝ) 0 T) (ℝ →L[ℝ] ℝ) := fun n ↦
    HolderSpace.ofBoundedContinuousFunction (v_ux_bcf n)
      (by simpa [v_ux_bcf] using (hux_holder n).memHolder)
  have hv_ux_val : ∀ n p, v_ux n p = ux_fn n p := fun n p ↦ by
    simp [v_ux, v_ux_bcf, BoundedContinuousFunction.mkOfBound_coe]
  have hv_xd : ∀ (n : ℕ) (t : Set.Icc (0 : ℝ) T) (x : ℝ),
      HasFDerivAt (fun y ↦ v_u n (ParabolicSpaceTime.slabMk y t))
        (v_ux n (ParabolicSpaceTime.slabMk x t)) x := fun n t x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ φ (y - 2 * Real.pi * n))
        (deriv φ (x - 2 * Real.pi * n)) x := by
      have hl : HasDerivAt (fun y : ℝ ↦ y - 2 * Real.pi * n) 1 x := by
        simpa using (hasDerivAt_id' x).sub_const (2 * Real.pi * n)
      have hφ_d := ((hφ_cd.differentiable (by simp)) (x - 2 * Real.pi * n)).hasDerivAt
      exact (hφ_d.comp x hl).congr_deriv (mul_one _)
    have heq_clm : ContinuousLinearMap.toSpanSingleton ℝ (deriv φ (x - 2 * Real.pi * n)) =
        v_ux n (ParabolicSpaceTime.slabMk x t) := by
      ext; simp [hv_ux_val, ux_fn]
    rw [← heq_clm]
    simpa [hv_u_val, v_fn] using hd1.hasFDerivAt
  have hv_ht : ∀ n : ℕ, ParabolicSpaceTime.timeEHolderNorm ((1 + β) / 2)
      (v_u n : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ) < (⊤ : ENNReal) := fun n ↦ by
    have h0 : ParabolicSpaceTime.timeEHolderNorm ((1 + β) / 2)
        (v_u n : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ) ≤ 0 :=
      ParabolicSpaceTime.timeEHolderNorm_le_iff.mpr fun x t s ↦ by
        have heq : v_u n (ParabolicSpaceTime.slabMk x t) =
            v_u n (ParabolicSpaceTime.slabMk x s) := by
          simp [hv_u_val, v_fn]
        rw [heq, edist_self]; simp
    exact lt_of_le_of_lt h0 (by simp)
  let v : ℕ → ParabolicC1HolderSpace β ℝ ℝ 0 T := fun n ↦
    ParabolicC1HolderSpace.mk (v_u n) (v_ux n) (hv_xd n) (hv_ht n)
  let C : ℝ := 6 + K₁ + (H₁ : ℝ) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hv_mem : ∀ n : ℕ, v n ∈ Metric.closedBall (0 : ParabolicC1HolderSpace β ℝ ℝ 0 T) C := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu_n : ‖v_u n‖ ≤ 3 := by
      refine (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_le, hv_u_val]
      have hb := hφ_bd ((p : ParabolicSpaceTime ℝ).space - 2 * Real.pi * n)
      exact ⟨by linarith [hb.1], hb.2⟩
    have hux_n : ‖v_ux n‖ ≤ K₁ + (H₁ : ℝ) := by
      refine HolderSpace.norm_le_of_norm_le_of_holderWith hK₁ (fun p ↦ ?_) fun p q ↦ ?_
      · rw [hv_ux_val]
        dsimp only [ux_fn]
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
        exact (hdφ_bd _).1
      · rw [hv_ux_val, hv_ux_val]
        exact hux_holder n p q
    have htime_0 : (ParabolicSpaceTime.timeEHolderNorm ((1 + β) / 2)
        (v_u n : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ)).toReal = 0 := by
      have h0 : ParabolicSpaceTime.timeEHolderNorm ((1 + β) / 2)
          (v_u n : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ) ≤ 0 :=
        ParabolicSpaceTime.timeEHolderNorm_le_iff.mpr fun x t s ↦ by
          have heq : v_u n (ParabolicSpaceTime.slabMk x t) =
              v_u n (ParabolicSpaceTime.slabMk x s) := by
            simp [hv_u_val, v_fn]
          rw [heq, edist_self]; simp
      rw [le_antisymm h0 (by positivity), ENNReal.toReal_zero]
    change ‖v n‖ ≤ C
    have hmk : ‖v n‖ ≤ 2 * ‖v_u n‖ + ‖v_ux n‖ +
        (ParabolicSpaceTime.timeEHolderNorm ((1 + β) / 2)
          (v_u n : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ)).toReal := by
      dsimp only [v]
      exact ParabolicC1HolderSpace.norm_mk_le (v_u n) (v_ux n) (hv_xd n) (hv_ht n)
    linarith [hmk, hu_n, hux_n, htime_0]
  refine ⟨f, C, v, hC_pos, hf_eq, hv_mem, fun hK ↦ ?_⟩
  let u₀ := linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f (v 0)
  have hu₀_sol := linearCauchyC2Map_pde_and_init hβ0 hβ1 zero_lt_one hT f (v 0)
  have hv₀_out : ∀ x (t : Set.Icc (0 : ℝ) T), 1 ≤ |x| →
      v 0 (ParabolicSpaceTime.slabMk x t) = 2 ∧
        ParabolicC1HolderSpace.spatialFDerivL (v 0) (ParabolicSpaceTime.slabMk x t) 1 = 0 := by
    intro x t hx
    have hv_eq : v 0 (ParabolicSpaceTime.slabMk x t) = φ x := by simp [v, hv_u_val, v_fn]
    have hgrad_eq : ParabolicC1HolderSpace.spatialFDerivL (v 0)
        (ParabolicSpaceTime.slabMk x t) 1 = deriv φ x := by simp [v, hv_ux_val, ux_fn]
    refine ⟨hv_eq.trans (hφ_out x hx), ?_⟩
    rw [hgrad_eq]
    have ho : IsOpen {y : ℝ | 7 / 8 < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ 2 := by
      filter_upwards [ho.mem_nhds (by linarith : (7 / 8 : ℝ) < |x|)] with y hy
      have hy' : 7 / 8 < |y| := hy
      dsimp only [φ]
      rw [flatIntervalCutoff_eq_zero (by linarith : 9 / 8 - 1 / 4 ≤ |y|), add_zero]
    rw [hev.deriv_eq, deriv_const]
  have ht₀_ex : ∃ t₀, ∃ ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T,
      u₀ (ParabolicSpaceTime.slabMk 0 ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩) ≠
        2 + Real.exp (-t₀ / 2) * Real.cos 0 := by
    by_contra! hall
    let t0_zero : Set.Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
    have heq_Ico : Set.EqOn (ParabolicC2HolderSpace.timeExtension hT.le u₀ 0)
        (fun s ↦ 2 + Real.exp (-s / 2)) (Set.Ico 0 T) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u₀ 0 t0_zero, hu₀_sol.2 0, hf_eq 0]
        norm_num
      · rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le u₀ 0
          ⟨s, Set.Ico_subset_Icc_self hs⟩]
        simpa using hall s ⟨hs_pos, hs.2⟩
    have hd_u₀ : HasDerivWithinAt (ParabolicC2HolderSpace.timeExtension hT.le u₀ 0)
        (ParabolicC2HolderSpace.timeDerivL u₀ (ParabolicSpaceTime.slabMk 0 t0_zero))
        (Set.Ico 0 T) 0 :=
      (u₀.hasTimeDerivWithinAt 0 t0_zero).mono Set.Ico_subset_Icc_self
    have hd_uc : HasDerivWithinAt (fun s : ℝ ↦ 2 + Real.exp (-s / 2)) (-1 / 2)
        (Set.Ico 0 T) 0 := by
      have hl : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).neg.div_const 2
      simpa using (hl.exp.const_add (2 : ℝ)).hasDerivWithinAt
    have hd_eq := (uniqueDiffOn_Ico 0 T |>.uniqueDiffWithinAt (left_mem_Ico.mpr hT)).eq_deriv _
      hd_u₀ (hd_uc.congr heq_Ico (heq_Ico (left_mem_Ico.mpr hT)))
    have hv0_0 : v 0 (ParabolicSpaceTime.slabMk 0 t0_zero) = 3 := by
      have : φ 0 = 3 := by
        dsimp only [φ]
        rw [flatIntervalCutoff_eq_one (by norm_num : |(0 : ℝ)| ≤ 9 / 8 - 1 / 2)]; norm_num
      simpa [v, hv_u_val, v_fn] using this
    have hv0_grad0 : ParabolicC1HolderSpace.spatialFDerivL (v 0)
        (ParabolicSpaceTime.slabMk 0 t0_zero) 1 = 0 := by
      have ho : IsOpen {y : ℝ | |y| < 5 / 8} := isOpen_lt continuous_abs continuous_const
      have hev : φ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 3 := by
        filter_upwards [ho.mem_nhds (by norm_num : (0 : ℝ) ∈ {y : ℝ | |y| < 5 / 8})] with y hy
        have hy' : |y| < 5 / 8 := hy
        dsimp only [φ]
        rw [flatIntervalCutoff_eq_one (by linarith : |y| ≤ 9 / 8 - 1 / 2)]; norm_num
      have hdv : deriv φ 0 = 0 := by rw [hev.deriv_eq, deriv_const]
      simpa [v, hv_ux_val, ux_fn] using hdv
    have huxx0 : ParabolicC2HolderSpace.spatialSecondFDerivL u₀
        (ParabolicSpaceTime.slabMk 0 t0_zero) 1 1 = -1 := by
      rw [← parabolicC2_secondSpatialDeriv_at_zero u₀ hu₀_sol.2 0]
      have hd1 : deriv f = fun y ↦ -Real.sin y := by
        ext y; rw [show (f : ℝ → ℝ) = fun z ↦ 2 + Real.cos z from funext hf_eq]
        exact ((Real.hasDerivAt_cos y).const_add 2).deriv
      rw [hd1, (Real.hasDerivAt_sin 0).fun_neg.deriv]; simp
    have hpde0 := hu₀_sol.1 0 t0_zero
    rw [hv0_0, hv0_grad0, huxx0, modifiedDiffusivity_def,
      smoothTruncG_eq_id zero_lt_one (by norm_num : (1 : ℝ) / 2 ≤ 3)] at hpde0
    linarith
  obtain ⟨t₀, ht₀, hne⟩ := ht₀_ex
  let ts₀ : Set.Icc (0 : ℝ) T := ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩
  let δ : ℝ := |u₀ (ParabolicSpaceTime.slabMk 0 ts₀) - (2 + Real.exp (-t₀ / 2) * Real.cos 0)|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  let T_op := fun w ↦ ParabolicC2HolderSpace.toC1L hβ1.le
    (linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f w)
  have hseq_mem : ∀ n : ℕ, T_op (v n) ∈
      closure (T_op '' Metric.closedBall (0 : ParabolicC1HolderSpace β ℝ ℝ 0 T) C) :=
    fun n ↦ subset_closure ⟨v n, hv_mem n, rfl⟩
  obtain ⟨_, _, ψ, hψ_mono, hψ_lim⟩ := hK.isSeqCompact hseq_mem
  obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.mp hψ_lim.cauchySeq (δ / 2) (by positivity)
  let M₀ : ℝ := ‖ParabolicC2HolderSpace.valueL u₀‖ + 3
  have htend_decay : Tendsto (fun k : ℕ ↦
      M₀ * Real.exp (t₀ + 1 - 2 * Real.pi * k) + M₀ * Real.exp (t₀ - 2 * Real.pi * k))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ -(2 * Real.pi) * (k : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
    have h2 : Tendsto (fun k : ℕ ↦ Real.exp (t₀ + 1 - 2 * Real.pi * k)) atTop (𝓝 0) := by
      have : (fun k : ℕ ↦ Real.exp (t₀ + 1 - 2 * Real.pi * k)) =
          fun k : ℕ ↦ Real.exp (t₀ + 1) * Real.exp (-(2 * Real.pi) * k) := by
        ext k; rw [← Real.exp_add]; ring_nf
      rw [this]; simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    have h3 : Tendsto (fun k : ℕ ↦ Real.exp (t₀ - 2 * Real.pi * k)) atTop (𝓝 0) := by
      have : (fun k : ℕ ↦ Real.exp (t₀ - 2 * Real.pi * k)) =
          fun k : ℕ ↦ Real.exp t₀ * Real.exp (-(2 * Real.pi) * k) := by
        ext k; rw [← Real.exp_add]; ring_nf
      rw [this]; simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    simpa using (tendsto_const_nhds.mul h2).add (tendsto_const_nhds.mul h3)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (htend_decay.eventually (Iic_mem_nhds (by positivity : 0 < δ / 2)))
  let k_gap : ℕ := max K₀ 1
  let j : ℕ := J + k_gap
  have hψ_lt : ψ J < ψ j := hψ_mono (by dsimp only [j, k_gap]; omega)
  let m_diff : ℕ := ψ j - ψ J
  have hm_ge : k_gap ≤ m_diff := by
    have hmono : ∀ a b : ℕ, a ≤ b → b - a ≤ ψ b - ψ a := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih =>
        have hlt := hψ_mono (Nat.lt_succ_self b)
        have hle := hψ_mono.monotone hab
        simp only [Nat.succ_eq_add_one] at *
        omega
    exact (by dsimp only [j]; omega : k_gap ≤ j - J).trans (hmono J j (by omega))
  have hm_ge1 : 1 ≤ m_diff := le_trans (le_max_right K₀ 1) hm_ge
  have hm_geK₀ : K₀ ≤ m_diff := le_trans (le_max_left K₀ 1) hm_ge
  let x_m : ℝ := 2 * Real.pi * m_diff
  have hx_m_gt1 : 1 < x_m := by
    have : (1 : ℝ) ≤ m_diff := by exact_mod_cast hm_ge1
    dsimp only [x_m]; nlinarith [Real.two_le_pi]
  have hdec := erratum4_u0_exp_decay hβ0 hβ1 hT f hf_eq (v 0) hv₀_out x_m hx_m_gt1 ts₀
  have hdec_le : M₀ * Real.exp (t₀ + 1 - x_m) + M₀ * Real.exp (t₀ - x_m) ≤ δ / 2 :=
    hK₀ m_diff hm_geK₀
  have hshift_j : linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f (v (ψ j))
      (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) =
      u₀ (ParabolicSpaceTime.slabMk 0 ts₀) := by
    have h := erratum4_shift_solution hβ0 hβ1 hT f hf_eq (v 0) (v (ψ j)) (ψ j)
      (fun x t ↦ by simp [v, hv_u_val, v_fn])
      (fun x t ↦ by simp [v, hv_ux_val, ux_fn]) (2 * Real.pi * ψ j) ts₀
    simpa [sub_self] using h
  have hshift_J : linearCauchyC2Map hβ0 hβ1 zero_lt_one hT f (v (ψ J))
      (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) =
      u₀ (ParabolicSpaceTime.slabMk x_m ts₀) := by
    have h := erratum4_shift_solution hβ0 hβ1 hT f hf_eq (v 0) (v (ψ J)) (ψ J)
      (fun x t ↦ by simp [v, hv_u_val, v_fn])
      (fun x t ↦ by simp [v, hv_ux_val, ux_fn]) (2 * Real.pi * ψ j) ts₀
    have heq : 2 * Real.pi * (ψ j : ℝ) - 2 * Real.pi * (ψ J : ℝ) = x_m := by
      dsimp only [x_m, m_diff]; rw [Nat.cast_sub hψ_lt.le]; ring
    simpa [heq] using h
  have huc_per : 2 + Real.exp (-t₀ / 2) * Real.cos x_m =
      2 + Real.exp (-t₀ / 2) * Real.cos 0 := by
    dsimp only [x_m]
    rw [show 2 * Real.pi * m_diff = 0 + m_diff * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hdiff_lb : δ / 2 ≤
      |T_op (v (ψ j)) (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) -
        T_op (v (ψ J)) (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀)| := by
    have hv1 : T_op (v (ψ j)) (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) =
        u₀ (ParabolicSpaceTime.slabMk 0 ts₀) := by
      dsimp only [T_op]; rw [ParabolicC2HolderSpace.toC1L_apply]; exact hshift_j
    have hv2 : T_op (v (ψ J)) (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) =
        u₀ (ParabolicSpaceTime.slabMk x_m ts₀) := by
      dsimp only [T_op]; rw [ParabolicC2HolderSpace.toC1L_apply]; exact hshift_J
    rw [hv1, hv2]
    have hstep : δ - |u₀ (ParabolicSpaceTime.slabMk x_m ts₀) -
        (2 + Real.exp (-t₀ / 2) * Real.cos x_m)| ≤
        |u₀ (ParabolicSpaceTime.slabMk 0 ts₀) - u₀ (ParabolicSpaceTime.slabMk x_m ts₀)| := by
      calc δ - |u₀ (ParabolicSpaceTime.slabMk x_m ts₀) -
            (2 + Real.exp (-t₀ / 2) * Real.cos x_m)|
          = |u₀ (ParabolicSpaceTime.slabMk 0 ts₀) - (2 + Real.exp (-t₀ / 2) * Real.cos 0)| -
              |u₀ (ParabolicSpaceTime.slabMk x_m ts₀) -
                (2 + Real.exp (-t₀ / 2) * Real.cos 0)| := by dsimp only [δ]; rw [huc_per]
        _ ≤ |(u₀ (ParabolicSpaceTime.slabMk 0 ts₀) - (2 + Real.exp (-t₀ / 2) * Real.cos 0)) -
              (u₀ (ParabolicSpaceTime.slabMk x_m ts₀) -
                (2 + Real.exp (-t₀ / 2) * Real.cos 0))| := abs_sub_abs_le_abs_sub _ _
        _ = |u₀ (ParabolicSpaceTime.slabMk 0 ts₀) - u₀ (ParabolicSpaceTime.slabMk x_m ts₀)| := by
            ring_nf
    linarith [hdec.trans hdec_le]
  have hnorm_ge : δ / 2 ≤ dist (T_op (v (ψ j))) (T_op (v (ψ J))) := by
    rw [dist_eq_norm]
    have hsub_val : (ParabolicC1HolderSpace.valueL (T_op (v (ψ j)) - T_op (v (ψ J))))
          (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) =
        (ParabolicC1HolderSpace.valueL (T_op (v (ψ j))))
          (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) -
        (ParabolicC1HolderSpace.valueL (T_op (v (ψ J))))
          (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀) := by
      rw [map_sub, sub_apply]
    have hp_le' := BoundedContinuousFunction.norm_coe_le_norm
      (ParabolicC1HolderSpace.valueL (T_op (v (ψ j)) - T_op (v (ψ J))))
      (ParabolicSpaceTime.slabMk (2 * Real.pi * ψ j) ts₀)
    rw [hsub_val, Real.norm_eq_abs] at hp_le'
    have h_nvl := ParabolicC1HolderSpace.norm_valueL_le (T_op (v (ψ j)) - T_op (v (ψ J)))
    linarith [hdiff_lb, hp_le', h_nvl]
  have hdist_lt := hJ j (by dsimp only [j]; omega) J le_rfl
  dsimp only [Function.comp_def] at hdist_lt
  linarith

/-- **Erratum 4 (`main.tex` L176–179)**: on `ℝ × (0, T)`, the linear Cauchy solution operator
`linearCauchyMap` sends a bounded sequence of spatial `2πn`-translates `v_n` to a sequence
without any convergent subsequence in `ParabolicC1HolderSpace`. -/
theorem erratum_sec3_linearCauchyMap_not_compact
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℝ} (hT : 0 < T) :
    ∃ (f : TauCeti.CkHolderSpace 2 β ℝ ℝ) (C : ℝ)
      (v : ℕ → ParabolicC1HolderSpace β ℝ ℝ 0 T),
      0 < C ∧
      (∀ x : ℝ, f x = 2 + Real.cos x) ∧
      (∀ n : ℕ, v n ∈ Metric.closedBall (0 : ParabolicC1HolderSpace β ℝ ℝ 0 T) C) ∧
      ¬ IsCompact (closure
        (linearCauchyMap hβ0 hβ1 zero_lt_one hT f ''
          Metric.closedBall (0 : ParabolicC1HolderSpace β ℝ ℝ 0 T) C)) := by
  obtain ⟨f, C, v, hC, hf, hv, hnc⟩ := erratum4_toC1L_not_compact hβ0 hβ1 hT
  refine ⟨f, C, v, hC, hf, hv, ?_⟩
  rw [linearCauchyMap_def]
  exact hnc

end

end Papers.arxiv_2401_02768
