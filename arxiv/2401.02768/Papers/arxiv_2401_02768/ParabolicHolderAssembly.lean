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

public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder

/-!
# Global Parabolic `C^{2,α}` Space Assembly

Packages globally bounded continuous functions `(U, ∂_x U, ∂_{xx} U, Ut)` on `ℝ × [0, T]` with
global parabolic `α`-Hölder bounds on `∂_{xx} U` and `Ut` into
`TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT` with an explicit norm bound
`M₀ + M₁ + (M₂ + C₂) + (M_t + C_t)`.

## Source correspondence

* Sections 2, 5, 6 (`main.tex` L60–74, L329–336, L465–474): packaging global `C^{2,α}` limits
  on `ℝ × (0, T)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (HolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal BoundedContinuousFunction

/-- Package globally bounded continuous `(U, ∂_x U, ∂_{xx} U, Ut)` satisfying global parabolic
`α`-Hölder bounds on `∂_{xx} U` and `Ut` into `TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT`
with explicit norm bound `M₀ + M₁ + (M₂ + C₂) + (M_t + C_t)`. -/
theorem parabolicC2HolderSpace_of_global_bounds {α : ℝ≥0} (hα₀ : 0 < α) {T : ℝ} (hT : 0 < T)
    {M₀ M₁ M₂ M_t C₂ C_t : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hMt : 0 ≤ M_t) (hC₂ : 0 ≤ C₂) (hCt : 0 ≤ C_t) {U Ut : ℝ → ℝ → ℝ}
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hUx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1)
      (Set.univ ×ˢ Set.Icc 0 T))
    (hx_deriv : ∀ x (t : ℝ), t ∈ Set.Icc 0 T →
      HasDerivAt (fun y ↦ U y t) (deriv (fun y ↦ U y t) x) x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ U z t) y) (deriv (deriv (fun z ↦ U z t)) x) x)
    (ht_deriv : ∀ x (t : Set.Icc 0 T),
      HasDerivWithinAt (fun s ↦ U x (Set.projIcc 0 T hT.le s)) (Ut x t) (Set.Icc 0 T) t)
    (hbd : ∀ x, ∀ t ∈ Set.Icc 0 T,
      |U x t| ≤ M₀ ∧ |deriv (fun y ↦ U y t) x| ≤ M₁ ∧
      |deriv (deriv (fun y ↦ U y t)) x| ≤ M₂ ∧ |Ut x t| ≤ M_t)
    (hhold : ∀ x₁, ∀ t₁ ∈ Set.Icc 0 T, ∀ x₂, ∀ t₂ ∈ Set.Icc 0 T,
      let d := dist (ParabolicSpaceTime.ofCoords x₁ t₁)
        (ParabolicSpaceTime.ofCoords x₂ t₂)
      |deriv (deriv (fun y ↦ U y t₁)) x₁ - deriv (deriv (fun y ↦ U y t₂)) x₂| ≤
        C₂ * d ^ (α : ℝ) ∧
      |Ut x₁ t₁ - Ut x₂ t₂| ≤ C_t * d ^ (α : ℝ)) :
    ∃ w : ParabolicC2HolderSpace α ℝ ℝ hT,
      (∀ x (t : Set.Icc 0 T), w (ParabolicSpaceTime.slabMk x t) = U x t) ∧
      (∀ x (t : Set.Icc 0 T),
        ParabolicC2HolderSpace.spatialFDerivL w (ParabolicSpaceTime.slabMk x t) 1 =
          deriv (fun y ↦ U y t) x) ∧
      (∀ x (t : Set.Icc 0 T),
        ParabolicC2HolderSpace.spatialSecondFDerivL w (ParabolicSpaceTime.slabMk x t) 1 1 =
          deriv (deriv (fun y ↦ U y t)) x) ∧
      (∀ x (t : Set.Icc 0 T),
        ParabolicC2HolderSpace.timeDerivL w (ParabolicSpaceTime.slabMk x t) = Ut x t) ∧
      ‖w‖ ≤ M₀ + M₁ + (M₂ + C₂) + (M_t + C_t) := by
  let toCoords : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ × ℝ := fun p ↦
    ((p : ParabolicSpaceTime ℝ).space, (p : ParabolicSpaceTime ℝ).time)
  have htoCoords_cont : Continuous toCoords :=
    (ParabolicSpaceTime.continuous_space.comp continuous_subtype_val).prodMk
      (ParabolicSpaceTime.continuous_time.comp continuous_subtype_val)
  have htoCoords_mem : ∀ p, toCoords p ∈ Set.univ ×ˢ Set.Icc 0 T := fun p ↦
    ⟨Set.mem_univ _, ParabolicSpaceTime.mem_slab.mp p.2⟩
  let u_bcf : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ U (toCoords p).1 (toCoords p).2,
        hU_cont.comp_continuous htoCoords_cont htoCoords_mem⟩
      (2 * M₀) (fun p q ↦ by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by
          linarith [(hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).1,
            (hbd (toCoords q).1 (toCoords q).2 (htoCoords_mem q).2).1]))
  let ux_scalar_bcf : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ deriv (fun y ↦ U y (toCoords p).2) (toCoords p).1,
        hUx_cont.comp_continuous htoCoords_cont htoCoords_mem⟩
      (2 * M₁) (fun p q ↦ by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by
          linarith [(hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).2.1,
            (hbd (toCoords q).1 (toCoords q).2 (htoCoords_mem q).2).2.1]))
  let ux_bcf : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).compLeftContinuousBounded _ ux_scalar_bcf
  let B₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hB₂_norm : ‖B₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by simp [B₂, Real.norm_eq_abs]
  have hB₂_smul_sub : ∀ r s : ℝ, r • B₂ - s • B₂ = (r - s) • B₂ := fun r s ↦ by
    apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro z; simp; ring
  let C₂_nn : ℝ≥0 := ⟨C₂, hC₂⟩
  let uxx_fn : ParabolicSpaceTime.slab (E := ℝ) 0 T → (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := fun p ↦
    deriv (deriv (fun y ↦ U y (toCoords p).2)) (toCoords p).1 • B₂
  have huxx_hold : HolderWith C₂_nn α uxx_fn := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    rw [dist_eq_norm, hB₂_smul_sub, norm_smul, Real.norm_eq_abs]
    have hd_eq : dist (ParabolicSpaceTime.ofCoords (toCoords p).1 (toCoords p).2)
        (ParabolicSpaceTime.ofCoords (toCoords q).1 (toCoords q).2) = dist p q := by
      simp [toCoords, Subtype.dist_eq]
    have hh := (hhold (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2
      (toCoords q).1 (toCoords q).2 (htoCoords_mem q).2).1
    rw [hd_eq, ← show (C₂_nn : ℝ) = C₂ from rfl] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg B₂)).trans (by
      nlinarith [hB₂_norm, show 0 ≤ (C₂_nn : ℝ) * dist p q ^ (α : ℝ) by positivity])
  let uxx_bcf : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfBound ⟨uxx_fn, huxx_hold.continuous hα₀⟩ (2 * M₂) fun p q ↦ by
      dsimp only [ContinuousMap.coe_mk, uxx_fn]
      rw [dist_eq_norm, hB₂_smul_sub, norm_smul, Real.norm_eq_abs]
      have h1 := (hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).2.2.1
      have h2 := (hbd (toCoords q).1 (toCoords q).2 (htoCoords_mem q).2).2.2.1
      have hab : |deriv (deriv (fun y ↦ U y (toCoords p).2)) (toCoords p).1 -
          deriv (deriv (fun y ↦ U y (toCoords q).2)) (toCoords q).1| ≤ 2 * M₂ :=
        (abs_sub _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_right hab (norm_nonneg B₂)).trans (by nlinarith [hB₂_norm])
  let uxx_H : HolderSpace α (ParabolicSpaceTime.slab (E := ℝ) 0 T) (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction uxx_bcf
      (by simpa [uxx_bcf, BoundedContinuousFunction.mkOfBound_coe] using huxx_hold.memHolder)
  let Ct_nn : ℝ≥0 := ⟨C_t, hCt⟩
  let ut_fn : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    Ut (toCoords p).1 (toCoords p).2
  have hut_hold : HolderWith Ct_nn α ut_fn := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    rw [Real.dist_eq]
    have hd_eq : dist (ParabolicSpaceTime.ofCoords (toCoords p).1 (toCoords p).2)
        (ParabolicSpaceTime.ofCoords (toCoords q).1 (toCoords q).2) = dist p q := by
      simp [toCoords, Subtype.dist_eq]
    have hh := (hhold (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2
      (toCoords q).1 (toCoords q).2 (htoCoords_mem q).2).2
    rwa [hd_eq] at hh
  let ut_bcf : ParabolicSpaceTime.slab (E := ℝ) 0 T →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨ut_fn, hut_hold.continuous hα₀⟩ (2 * M_t) fun p q ↦ by
      dsimp only [ContinuousMap.coe_mk, ut_fn]
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by
        linarith [(hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).2.2.2,
          (hbd (toCoords q).1 (toCoords q).2 (htoCoords_mem q).2).2.2.2])
  let ut_H : HolderSpace α (ParabolicSpaceTime.slab (E := ℝ) 0 T) ℝ :=
    HolderSpace.ofBoundedContinuousFunction ut_bcf
      (by simpa [ut_bcf, BoundedContinuousFunction.mkOfBound_coe] using hut_hold.memHolder)
  have hw_hx : ∀ (t : Set.Icc 0 T) (x : ℝ),
      HasFDerivAt (fun y ↦ u_bcf (ParabolicSpaceTime.slabMk y t))
        (ux_bcf (ParabolicSpaceTime.slabMk x t)) x := fun t x ↦ by
    have hfn : (fun y ↦ u_bcf (ParabolicSpaceTime.slabMk y t)) = fun y ↦ U y t.1 :=
      funext fun y ↦ by simp [u_bcf, BoundedContinuousFunction.mkOfBound_coe, toCoords]
    have hux_eq : ux_bcf (ParabolicSpaceTime.slabMk x t) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv (fun y ↦ U y t.1) x) := by
      apply ContinuousLinearMap.ext; intro v
      simp [ux_bcf, ux_scalar_bcf, BoundedContinuousFunction.mkOfBound_coe, toCoords, mul_comm]
    rw [hfn, hux_eq]
    exact (hx_deriv x t.1 t.2).1.hasFDerivAt
  have hw_hxx : ∀ (t : Set.Icc 0 T) (x : ℝ),
      HasFDerivAt (fun y ↦ ux_bcf (ParabolicSpaceTime.slabMk y t))
        (uxx_H (ParabolicSpaceTime.slabMk x t)) x := fun t x ↦ by
    have hfn : (fun y ↦ ux_bcf (ParabolicSpaceTime.slabMk y t)) =
        fun y ↦ deriv (fun z ↦ U z t.1) y • ContinuousLinearMap.id ℝ ℝ := funext fun y ↦ by
      apply ContinuousLinearMap.ext; intro v
      simp [ux_bcf, ux_scalar_bcf, BoundedContinuousFunction.mkOfBound_coe, toCoords]
    have huxx_eq : uxx_H (ParabolicSpaceTime.slabMk x t) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          (deriv (deriv (fun z ↦ U z t.1)) x • ContinuousLinearMap.id ℝ ℝ) := by
      apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro z
      simp [uxx_H, uxx_bcf, BoundedContinuousFunction.mkOfBound_coe, uxx_fn, B₂, toCoords]; ring
    rw [hfn, huxx_eq]
    exact ((hx_deriv x t.1 t.2).2.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
  have hw_ht : ∀ (x : ℝ) (t : Set.Icc 0 T),
      HasDerivWithinAt (ParabolicC2HolderSpace.timeExtension hT.le u_bcf x)
        (ut_H (ParabolicSpaceTime.slabMk x t)) (Set.Icc 0 T) t := fun x t ↦ by
    have hfn : ParabolicC2HolderSpace.timeExtension hT.le u_bcf x =
        fun s ↦ U x (Set.projIcc 0 T hT.le s) := funext fun s ↦ by
      simp [ParabolicC2HolderSpace.timeExtension_def, u_bcf,
        BoundedContinuousFunction.mkOfBound_coe, toCoords]
    have hut_eq : ut_H (ParabolicSpaceTime.slabMk x t) = Ut x t.1 := by
      simp [ut_H, ut_bcf, BoundedContinuousFunction.mkOfBound_coe, ut_fn, toCoords]
    rw [hfn, hut_eq]
    exact ht_deriv x t
  let w : ParabolicC2HolderSpace α ℝ ℝ hT :=
    ParabolicC2HolderSpace.mk u_bcf ux_bcf uxx_H ut_H hw_hx hw_hxx hw_ht
  have hu_norm : ‖ParabolicC2HolderSpace.valueL w‖ ≤ M₀ := by
    rw [ParabolicC2HolderSpace.valueL_mk]
    refine (BoundedContinuousFunction.norm_le hM₀).mpr fun p ↦ ?_
    simpa [u_bcf, BoundedContinuousFunction.mkOfBound_coe, Real.norm_eq_abs] using
      (hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).1
  have hux_norm : ‖ParabolicC2HolderSpace.spatialFDerivL w‖ ≤ M₁ := by
    rw [ParabolicC2HolderSpace.spatialFDerivL_mk]
    refine (BoundedContinuousFunction.norm_le hM₁).mpr fun p ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ hM₁ fun v ↦ ?_
    simp only [ux_bcf, ux_scalar_bcf, ContinuousLinearMap.compLeftContinuousBounded_apply,
      BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).2.1 (abs_nonneg v)
  have huxx_norm : ‖ParabolicC2HolderSpace.spatialSecondFDerivL w‖ ≤ M₂ + C₂ := by
    rw [ParabolicC2HolderSpace.spatialSecondFDerivL_mk]
    change ‖uxx_H‖ ≤ M₂ + (C₂_nn : ℝ)
    refine HolderSpace.norm_le_of_norm_le_of_holderWith (K := C₂_nn) hM₂ (fun p ↦ ?_) ?_
    · simp only [uxx_H, uxx_bcf, HolderSpace.ofBoundedContinuousFunction_apply,
        BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, uxx_fn, norm_smul,
        Real.norm_eq_abs]
      have hb := (hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).2.2.1
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg B₂)).trans (by nlinarith [hB₂_norm])
    · intro p q
      simpa [uxx_H, uxx_bcf, BoundedContinuousFunction.mkOfBound_coe] using huxx_hold p q
  have hut_norm : ‖ParabolicC2HolderSpace.timeDerivL w‖ ≤ M_t + C_t := by
    rw [ParabolicC2HolderSpace.timeDerivL_mk]
    change ‖ut_H‖ ≤ M_t + (Ct_nn : ℝ)
    refine HolderSpace.norm_le_of_norm_le_of_holderWith (K := Ct_nn) hMt (fun p ↦ ?_) ?_
    · simpa [ut_H, ut_bcf, BoundedContinuousFunction.mkOfBound_coe, ut_fn,
        Real.norm_eq_abs] using
        (hbd (toCoords p).1 (toCoords p).2 (htoCoords_mem p).2).2.2.2
    · intro p q
      simpa [ut_H, ut_bcf, BoundedContinuousFunction.mkOfBound_coe] using hut_hold p q
  refine ⟨w, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_, ?_⟩
  · simp [w, u_bcf, BoundedContinuousFunction.mkOfBound_coe, toCoords]
  · simp [w, ux_bcf, ux_scalar_bcf, BoundedContinuousFunction.mkOfBound_coe, toCoords]
  · simp [w, uxx_H, uxx_bcf, BoundedContinuousFunction.mkOfBound_coe, uxx_fn, B₂, toCoords]
  · simp [w, ut_H, ut_bcf, BoundedContinuousFunction.mkOfBound_coe, ut_fn, toCoords]
  · rw [ParabolicC2HolderSpace.norm_eq]
    linarith

end

end Papers.arxiv_2401_02768
