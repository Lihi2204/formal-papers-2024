module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v1),
   https://arxiv.org/abs/2405.15020v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.MeasureTheory.Integral.RiemannStieltjesBanach
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scheduled Conditional Information and Adjoint Sensitivity for Neural ODEs

This module formalizes (under standard Lean axioms) continuous-time adjoint sensitivity for neural
ODEs driven by time-scheduled conditional information `z : ℝ → Z` on complete real normed spaces
`X` and `Z`: `x'(t) = f_θ(x_t, z_t, t)`, `x(0) = x_0`, where `z` is piecewise-continuous càdlàg on
`P = {0 = t_0 < t_1 < ⋯ < t_n = T}` with right derivative `dz(t)` on `[0, T]`. Lifting to
`(x(t), z(t)) ∈ X × Z` via `f_aug(t, (x, z)) = (f_θ(x, z, t), dz(t))`, the bottom block row of the
spatial Fréchet Jacobian vanishes identically, decoupling the augmented adjoint into
`a_x'(t) = -a_x(t) ∘L D_x f_θ(x_t, z_t, t)` and `a_z(T) = 0`,
`a_z'(t) = -a_x(t) ∘L D_z f_θ(x_t, z_t, t)` (independent of `dz(t)`). We construct `(x, a_x, a_z)`
directly across `P` without assuming continuity of `z` at interior knots, and formalize knot
interpolation and the Riemann–Stieltjes neural CDE equivalence driven by `(z_s, s)`.

## Main declarations

- `Papers.arxiv_2405_15020.TimePartition`, `IsScheduledConditionOn`: time partitions and
  piecewise-continuous càdlàg schedules.
- `augmentedScheduledField`, `augmentedScheduledJacobian`, `snd_comp_augmentedScheduledJacobian`,
  `augmentedAdjoint_decouple_inl`, `augmentedAdjoint_decouple_inr`, `augmentedAdjoint_pullback_eq`:
  augmented dynamics and block decoupling.
- `scheduledForwardFlow`, `scheduledVJP`, `existsUnique_scheduledForwardFlow`,
  `existsUnique_subinterval_scheduledForwardFlow`, `norm_scheduledVJP_sub_le`: forward flows & VJP.
- `scheduledConditionAdjoint`, `existsUnique_scheduledConditionAdjoint`,
  `existsUnique_piecewise_scheduledConditionAdjoint`, `scheduledConditionAdjoint_sensitivity_traj`,
  `scheduledCondition_theorem`: conditional adjoint IVP and exact sensitivity.
- `piecewiseScheduledForwardFlow`, `piecewiseScheduledStateAdjoint`,
  `piecewiseScheduledCondition_main`, `benchmark_discontinuous_step_scheduledCondition`:
  zero-callback piecewise-càdlàg construction and uniqueness across discontinuous schedules.
- `InterpolatesAtKnots`, `neuralCDEDriver`, `riemannStieltjesSum_neuralCDEDriver_eq`,
  `scheduledODE_hasRiemannStieltjesIntegral_of_c1`,
  `scheduledODE_hasRiemannStieltjesIntegral_of_scheduledCondition`,
  `scheduledODE_iff_neuralCDE_integral`, `scheduledODE_iff_neuralCDE_integral_of_c1`,
  `exists_cdeDriver_not_from_scheduledODE`, `exists_neuralCDE_integral_not_scheduledODE`:
  knot interpolation and Riemann–Stieltjes neural CDE equivalence and strict inclusion.

## Source correspondence

- Section 2.3, Thm. 2.2 (`\label{thm:scheduled_z}`, ll. 480–501 of `neurips_2024.tex`):
  `TimePartition`, `IsScheduledConditionOn`, `scheduledConditionAdjoint`,
  `existsUnique_scheduledConditionAdjoint`, `scheduledCondition_theorem`,
  `piecewiseScheduledForwardFlow`, `piecewiseScheduledStateAdjoint`,
  `piecewiseScheduledCondition_main`, `benchmark_discontinuous_step_scheduledCondition`.
- Appendix D (`\label{app:scheduled_z}`, Eqs. (D.1)–(D.5), ll. 1319–1371):
  `augmentedScheduledField`, `augmentedScheduledJacobian`, `snd_comp_augmentedScheduledJacobian`,
  `augmentedAdjoint_decouple_inl`, `augmentedAdjoint_decouple_inr`, `norm_scheduledVJP_sub_le`.
- Appendix D.1–D.2 (Eqs. (D.6)–(D.7), ll. 1373–1394): `InterpolatesAtKnots`,
  `knotBasisPerturbation_sensitivity`, `augmentedControlPath`, `neuralCDEDriver`,
  `riemannStieltjesSum_neuralCDEDriver_eq`, `scheduledODE_hasRiemannStieltjesIntegral_of_c1`,
  `scheduledODE_hasRiemannStieltjesIntegral_of_scheduledCondition`,
  `scheduledODE_iff_neuralCDE_integral`, `scheduledODE_iff_neuralCDE_integral_of_c1`,
  `exists_cdeDriver_not_from_scheduledODE`, `exists_neuralCDE_integral_not_scheduledODE`.
-/

public section
open Filter Function intervalIntegral Metric PaperLib.MeasureTheory Real Set Topology
open MeasureTheory hiding HasRiemannStieltjesIntegral RiemannStieltjesIntegrableOn
  riemannStieltjesIntegral
namespace Papers.arxiv_2405_15020

/-! ### 1. Time Partitions and Piecewise-Continuous Càdlàg Conditional Schedules -/

section ScheduledCondition
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- A strictly increasing time partition `P = {0 = t_0 < t_1 < ⋯ < t_n = T}` of `[0, T]`. -/
structure TimePartition (T : ℝ) (n : ℕ) where
  /-- The `(n + 1)` partition knots `t_0, ..., t_n`. -/
  knot : Fin (n + 1) → ℝ
  /-- The initial knot is at `t_0 = 0`. -/
  knot_zero : knot 0 = 0
  /-- The terminal knot is at `t_n = T`. -/
  knot_last : knot (Fin.last n) = T
  /-- The partition knots are strictly increasing. -/
  strictMono : StrictMono knot
namespace TimePartition
variable {T : ℝ} {n : ℕ}
/-- The left endpoint `t_m` of the `m`-th subinterval `[t_m, t_{m+1}]`. -/
def leftEnd (P : TimePartition T n) (m : Fin n) : ℝ := P.knot m.castSucc
/-- The right endpoint `t_{m+1}` of the `m`-th subinterval `[t_m, t_{m+1}]`. -/
def rightEnd (P : TimePartition T n) (m : Fin n) : ℝ := P.knot m.succ
/-- Defining equality for `TimePartition.leftEnd`. -/
@[grind =] theorem leftEnd_def (P : TimePartition T n) (m : Fin n) :
    P.leftEnd m = P.knot m.castSucc := by rfl
/-- Defining equality for `TimePartition.rightEnd`. -/
@[grind =] theorem rightEnd_def (P : TimePartition T n) (m : Fin n) :
    P.rightEnd m = P.knot m.succ := by rfl
/-- Each partition subinterval has strictly ordered endpoints `t_m < t_{m+1}`. -/
theorem leftEnd_lt_rightEnd (P : TimePartition T n) (m : Fin n) : P.leftEnd m < P.rightEnd m :=
  P.strictMono Fin.castSucc_lt_succ
/-- Weak inequality `t_m ≤ t_{m+1}` on each partition subinterval. -/
theorem leftEnd_le_rightEnd (P : TimePartition T n) (m : Fin n) : P.leftEnd m ≤ P.rightEnd m :=
  (P.leftEnd_lt_rightEnd m).le
/-- Every knot of a time partition of `[0, T]` lies in `[0, T]`. -/
theorem knot_mem_Icc (P : TimePartition T n) (i : Fin (n + 1)) : P.knot i ∈ Icc 0 T :=
  ⟨P.knot_zero ▸ P.strictMono.monotone (Fin.zero_le i),
    (P.strictMono.monotone (Fin.le_last i)).trans_eq P.knot_last⟩
/-- The horizon `T` of any time partition `P : TimePartition T n` is nonnegative. -/
theorem nonneg_T (P : TimePartition T n) : 0 ≤ T :=
  (P.knot_mem_Icc (Fin.last n)).1.trans_eq P.knot_last
/-- Every closed partition subinterval `[t_m, t_{m+1}]` is contained in `[0, T]`. -/
theorem Icc_subinterval_subset (P : TimePartition T n) (m : Fin n) :
    Icc (P.leftEnd m) (P.rightEnd m) ⊆ Icc 0 T := fun _ hs ↦
  ⟨(P.knot_mem_Icc m.castSucc).1.trans hs.1, hs.2.trans (P.knot_mem_Icc m.succ).2⟩
/-- Every half-open partition subinterval `[t_m, t_{m+1})` is contained in `[0, T]`. -/
theorem Ico_subinterval_subset (P : TimePartition T n) (m : Fin n) :
    Ico (P.leftEnd m) (P.rightEnd m) ⊆ Icc 0 T :=
  Ico_subset_Icc_self.trans (P.Icc_subinterval_subset m)
/-- The canonical 1-interval partition `{0 = t_0 < t_1 = T}` of `[0, T]` for `0 < T`. -/
def single {T : ℝ} (hT : 0 < T) : TimePartition T 1 where
  knot i := if i = 0 then 0 else T
  knot_zero := rfl
  knot_last := by simp
  strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (not_lt_of_ge (by decide)) | simpa
/-- The two-interval partition `{0 < t_1 < T}` of `[0, T]` with breakpoint `t₁ ∈ (0, T)`. -/
def twoSubintervals {T t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) : TimePartition T 2 where
  knot i := match i.1 with | 0 => 0 | 1 => t₁ | _ => T
  knot_zero := rfl
  knot_last := rfl
  strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (not_lt_of_ge (by decide))
      | simpa using ht₁ | simpa using ht₁.trans ht₁T | simpa using ht₁T
end TimePartition
/-- A conditional trajectory `z : ℝ → Z` with right-derivative field `dz : ℝ → Z` is a
piecewise-continuous càdlàg scheduled condition on `P` if `z` is continuous on `[t_m, t_{m+1})`,
admits a left limit at each `t_{m+1}`, and has right derivative `dz t` on `[0, T]`. -/
structure IsScheduledConditionOn {T : ℝ} {n : ℕ}
    (P : TimePartition T n) (z dz : ℝ → Z) : Prop where
  /-- Continuity of `z` on each half-open subinterval `[t_m, t_{m+1})`. -/
  continuousOn_subinterval : ∀ m : Fin n, ContinuousOn z (Ico (P.leftEnd m) (P.rightEnd m))
  /-- Existence of a left limit of `z` at each upper partition node `t_{m+1}`. -/
  exists_leftLimit : ∀ m : Fin n, ∃ z_left : Z, Tendsto z (𝓝[<] (P.rightEnd m)) (𝓝 z_left)
  /-- Existence of the right derivative `dz t` at every `t ∈ [0, T]`. -/
  hasRightDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (dz t) (Ici t) t
namespace IsScheduledConditionOn
variable {T : ℝ} {n : ℕ} {P : TimePartition T n} {z dz : ℝ → Z}
/-- Every scheduled conditional trajectory is right-continuous at every `t ∈ [0, T]`. -/
theorem continuousWithinAt_Ici (h : IsScheduledConditionOn P z dz) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousWithinAt z (Ici t) t := (h.hasRightDeriv t ht).continuousWithinAt
/-- Any trajectory continuous on `[0, T]` with right derivatives `dz t` on `[0, T]` satisfies
`IsScheduledConditionOn P z dz`. -/
theorem of_continuousOn_hasRightDeriv (P : TimePartition T n) (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (dz t) (Ici t) t) :
    IsScheduledConditionOn P z dz where
  continuousOn_subinterval m := hz_cont.mono (P.Ico_subinterval_subset m)
  exists_leftLimit m := ⟨z (P.rightEnd m),
    (hz_cont (P.rightEnd m) (P.knot_mem_Icc m.succ)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (P.leftEnd_lt_rightEnd m))
        (Ioo_subset_Icc_self.trans (P.Icc_subinterval_subset m)))⟩
  hasRightDeriv := hz_deriv
/-- Any trajectory with two-sided derivative `dz t` on `[0, T]` is a scheduled condition. -/
theorem of_hasDerivAt (P : TimePartition T n) (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (dz t) t) :
    IsScheduledConditionOn P z dz :=
  of_continuousOn_hasRightDeriv P (fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ (hz t ht).hasDerivWithinAt
/-- Any constant conditional vector `z(t) = z₀` satisfies `IsScheduledConditionOn P`. -/
theorem const (P : TimePartition T n) (z₀ : Z) :
    IsScheduledConditionOn P (fun _ ↦ z₀) (fun _ ↦ 0) :=
  of_hasDerivAt P fun t _ ↦ hasDerivAt_const t z₀
/-- Any affine conditional schedule `z(t) = z₀ + t • v` satisfies `IsScheduledConditionOn P`. -/
theorem affine (P : TimePartition T n) (z₀ v : Z) :
    IsScheduledConditionOn P (fun t ↦ z₀ + t • v) (fun _ ↦ v) :=
  of_hasDerivAt P fun t _ ↦ by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add z₀
/-- The sum of two scheduled conditions on `P` is a scheduled condition. -/
theorem add {z₁ dz₁ z₂ dz₂ : ℝ → Z}
    (h₁ : IsScheduledConditionOn P z₁ dz₁) (h₂ : IsScheduledConditionOn P z₂ dz₂) :
    IsScheduledConditionOn P (fun t ↦ z₁ t + z₂ t) (fun t ↦ dz₁ t + dz₂ t) where
  continuousOn_subinterval m :=
    (h₁.continuousOn_subinterval m).add (h₂.continuousOn_subinterval m)
  exists_leftLimit m := by
    rcases h₁.exists_leftLimit m with ⟨L₁, hL₁⟩; rcases h₂.exists_leftLimit m with ⟨L₂, hL₂⟩
    exact ⟨L₁ + L₂, hL₁.add hL₂⟩
  hasRightDeriv t ht := (h₁.hasRightDeriv t ht).add (h₂.hasRightDeriv t ht)
/-- A discontinuous right-continuous step schedule `z(t) = if t < t₁ then z₀ else z₁` on
`{0 < t₁ < T}` satisfies `IsScheduledConditionOn` with `dz = 0`. -/
theorem stepTwoSubintervals {T t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) (z₀ z₁ : Z) :
    IsScheduledConditionOn (TimePartition.twoSubintervals ht₁ ht₁T)
      (fun t ↦ if t < t₁ then z₀ else z₁) (fun _ ↦ 0) where
  continuousOn_subinterval m := by
    fin_cases m
    · exact (continuousOn_const (c := z₀)).congr
        fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (show t < t₁ from ht.2) h
    · exact (continuousOn_const (c := z₁)).congr
        fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (show t₁ ≤ t from ht.1))
  exists_leftLimit m := by
    fin_cases m
    · exact ⟨z₀, tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun t (ht : t < t₁) ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)⟩
    · exact ⟨z₁, tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁T)
        fun t ht ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1.le)).symm)⟩
  hasRightDeriv t _ := by
    by_cases hlt : t < t₁
    · exact (hasDerivWithinAt_const t (Ici t) z₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
          fun _ hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        (ite_eq_left_iff.mpr fun h ↦ absurd hlt h)
    · exact (hasDerivWithinAt_const t (Ici t) z₁).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin
          fun _ hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ((not_lt.mp hlt).trans hs)))
        (ite_eq_right_iff.mpr fun h ↦ absurd h hlt)
end IsScheduledConditionOn
end ScheduledCondition

/-! ### 2. Augmented State Dynamics, Block Jacobian Vanishing, and Adjoint Decoupling -/
section AugmentedAdjointDecoupling
variable {X Z : Type*}
/-- The augmented vector field `f_aug(t, (x, z)) = (f_θ(x, z, t), dz(t))` on `X × Z`. -/
@[expose] def augmentedScheduledField (f_θ : X → Z → ℝ → X) (dz : ℝ → Z) (t : ℝ)
    (p : X × Z) : X × Z :=
  (f_θ p.1 p.2 t, dz t)
/-- Defining equality for `augmentedScheduledField`. -/
@[grind =] theorem augmentedScheduledField_apply (f_θ : X → Z → ℝ → X) (dz : ℝ → Z)
    (t : ℝ) (p : X × Z) : augmentedScheduledField f_θ dz t p = (f_θ p.1 p.2 t, dz t) := rfl
/-- First projection of `augmentedScheduledField`. -/
@[simp, grind =] theorem augmentedScheduledField_fst (f_θ : X → Z → ℝ → X) (dz : ℝ → Z)
    (t : ℝ) (p : X × Z) : (augmentedScheduledField f_θ dz t p).1 = f_θ p.1 p.2 t := rfl
/-- Second projection of `augmentedScheduledField`. -/
@[simp, grind =] theorem augmentedScheduledField_snd (f_θ : X → Z → ℝ → X) (dz : ℝ → Z)
    (t : ℝ) (p : X × Z) : (augmentedScheduledField f_θ dz t p).2 = dz t := rfl
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- Spatial block Jacobian of `augmentedScheduledField` on `X × Z` with zero bottom row. -/
@[expose] def augmentedScheduledJacobian (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) :
    (X × Z) →L[ℝ] (X × Z) :=
  (Jx.comp (ContinuousLinearMap.fst ℝ X Z) + Jz.comp (ContinuousLinearMap.snd ℝ X Z)).prod 0
/-- Defining formula for `augmentedScheduledJacobian` on a tangent pair `v : X × Z`. -/
@[simp, grind =] theorem augmentedScheduledJacobian_apply (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X)
    (v : X × Z) : augmentedScheduledJacobian Jx Jz v = (Jx v.1 + Jz v.2, 0) := rfl
/-- The bottom block row of `augmentedScheduledJacobian Jx Jz` vanishes identically. -/
@[simp, grind =] theorem snd_comp_augmentedScheduledJacobian (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) :
    (ContinuousLinearMap.snd ℝ X Z).comp (augmentedScheduledJacobian Jx Jz) = 0 := by
  ext v <;> rfl
/-- The top-left block `(1, 1)` of `augmentedScheduledJacobian Jx Jz` is `Jx`. -/
@[simp, grind =] theorem fst_comp_augmentedScheduledJacobian_comp_inl (Jx : X →L[ℝ] X)
    (Jz : Z →L[ℝ] X) : ((ContinuousLinearMap.fst ℝ X Z).comp
      (augmentedScheduledJacobian Jx Jz)).comp (ContinuousLinearMap.inl ℝ X Z) = Jx := by
  ext dx; simp [augmentedScheduledJacobian]
/-- The top-right block `(1, 2)` of `augmentedScheduledJacobian Jx Jz` is `Jz`. -/
@[simp, grind =] theorem fst_comp_augmentedScheduledJacobian_comp_inr (Jx : X →L[ℝ] X)
    (Jz : Z →L[ℝ] X) : ((ContinuousLinearMap.fst ℝ X Z).comp
      (augmentedScheduledJacobian Jx Jz)).comp (ContinuousLinearMap.inr ℝ X Z) = Jz := by
  ext dz; simp [augmentedScheduledJacobian]
/-- Spatial Fréchet derivative of `augmentedScheduledField f_θ dz t` at `p` is `J.prod 0`. -/
theorem hasFDerivAt_augmentedScheduledField {f_θ : X → Z → ℝ → X} (dz : ℝ → Z) {t : ℝ} {p : X × Z}
    {J : (X × Z) →L[ℝ] X} (hf : HasFDerivAt (fun q : X × Z ↦ f_θ q.1 q.2 t) J p) :
    HasFDerivAt (augmentedScheduledField f_θ dz t) (J.prod (0 : (X × Z) →L[ℝ] Z)) p :=
  hf.prodMk (hasFDerivAt_const (dz t) p)
/-- Explicit block-matrix Fréchet derivative of `augmentedScheduledField f_θ dz t`. -/
theorem hasFDerivAt_augmentedScheduledField_block {f_θ : X → Z → ℝ → X} (dz : ℝ → Z) {t : ℝ}
    {p : X × Z} {Jx : X →L[ℝ] X} {Jz : Z →L[ℝ] X}
    (hf : HasFDerivAt (fun q : X × Z ↦ f_θ q.1 q.2 t)
      (Jx.comp (ContinuousLinearMap.fst ℝ X Z) + Jz.comp (ContinuousLinearMap.snd ℝ X Z)) p) :
    HasFDerivAt (augmentedScheduledField f_θ dz t) (augmentedScheduledJacobian Jx Jz) p :=
  hasFDerivAt_augmentedScheduledField dz hf
/-- Spatial Fréchet derivative of `augmentedScheduledField f_θ dz t` is independent of `dz`. -/
theorem fderiv_augmentedScheduledField_eq (f_θ : X → Z → ℝ → X) (dz₁ dz₂ : ℝ → Z) (t : ℝ)
    (p : X × Z) : fderiv ℝ (augmentedScheduledField f_θ dz₁ t) p =
      fderiv ℝ (augmentedScheduledField f_θ dz₂ t) p := by
  have hdiff : augmentedScheduledField f_θ dz₁ t =
      fun q ↦ augmentedScheduledField f_θ dz₂ t q + (0, dz₁ t - dz₂ t) := by ext q <;> simp
  rw [hdiff, fderiv_add_const]
/-- Assembly of an augmented adjoint covector `a_aug : (X × Z) →L[ℝ] ℝ` from `a_x` and `a_z`. -/
def augmentedAdjointCovector (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ) : (X × Z) →L[ℝ] ℝ :=
  a_x.comp (ContinuousLinearMap.fst ℝ X Z) + a_z.comp (ContinuousLinearMap.snd ℝ X Z)
/-- Evaluation of `augmentedAdjointCovector a_x a_z` on a pair `(dx, dz) : X × Z`. -/
@[simp, grind =] theorem augmentedAdjointCovector_apply (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ)
    (v : X × Z) : augmentedAdjointCovector a_x a_z v = a_x v.1 + a_z v.2 := by rfl
/-- Extracting the `X`-component of `augmentedAdjointCovector a_x a_z` recovers `a_x`. -/
@[simp, grind =] theorem augmentedAdjointCovector_comp_inl (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ) :
    (augmentedAdjointCovector a_x a_z).comp (ContinuousLinearMap.inl ℝ X Z) = a_x := by
  ext dx; simp [augmentedAdjointCovector]
/-- Extracting the `Z`-component of `augmentedAdjointCovector a_x a_z` recovers `a_z`. -/
@[simp, grind =] theorem augmentedAdjointCovector_comp_inr (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ) :
    (augmentedAdjointCovector a_x a_z).comp (ContinuousLinearMap.inr ℝ X Z) = a_z := by
  ext dz; simp [augmentedAdjointCovector]
/-- **State-component adjoint decoupling**: `X`-component equals `-(a_aug ∘L inl) ∘L Jx`. -/
@[grind =] theorem augmentedAdjoint_decouple_inl (a_aug : (X × Z) →L[ℝ] ℝ)
    (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) :
    (-a_aug.comp (augmentedScheduledJacobian Jx Jz)).comp (ContinuousLinearMap.inl ℝ X Z) =
      -(a_aug.comp (ContinuousLinearMap.inl ℝ X Z)).comp Jx := by
  ext dx; simp [augmentedScheduledJacobian]
/-- **Condition-component adjoint decoupling**: `Z`-component equals `-(a_aug ∘L inl) ∘L Jz`. -/
@[grind =] theorem augmentedAdjoint_decouple_inr (a_aug : (X × Z) →L[ℝ] ℝ)
    (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) :
    (-a_aug.comp (augmentedScheduledJacobian Jx Jz)).comp (ContinuousLinearMap.inr ℝ X Z) =
      -(a_aug.comp (ContinuousLinearMap.inl ℝ X Z)).comp Jz := by
  ext dz; simp [augmentedScheduledJacobian]
/-- **Full augmented adjoint pullback identity** yielding `(-a_x.comp Jx, -a_x.comp Jz)`. -/
theorem augmentedAdjoint_pullback_eq (a_x : X →L[ℝ] ℝ) (a_z : Z →L[ℝ] ℝ)
    (Jx : X →L[ℝ] X) (Jz : Z →L[ℝ] X) :
    -(augmentedAdjointCovector a_x a_z).comp (augmentedScheduledJacobian Jx Jz) =
      augmentedAdjointCovector (-a_x.comp Jx) (-a_x.comp Jz) := by
  ext v <;> simp [augmentedAdjointCovector, augmentedScheduledJacobian]
end AugmentedAdjointDecoupling
/-! ### 3. Forward Trajectory Existence/Uniqueness and Vector-Jacobian Product Lipschitz Bounds -/
section ForwardAndVJPLipschitz
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Forward trajectory on `[a, b]` of `x'(t) = f_θ(x_t, z_t, t)`, `x(t₀) = x₀`. -/
noncomputable def scheduledForwardFlow (f_θ : X → Z → ℝ → X) (z : ℝ → Z)
    (a b t₀ : ℝ) (x₀ : X) : ℝ → X := ODE.nonautFlow (fun t x ↦ f_θ x (z t) t) a b t₀ x₀
/-- Defining equality for `scheduledForwardFlow`. -/
theorem scheduledForwardFlow_def (f_θ : X → Z → ℝ → X) (z : ℝ → Z) (a b t₀ : ℝ) (x₀ : X) :
    scheduledForwardFlow f_θ z a b t₀ x₀ =
      ODE.nonautFlow (fun t x ↦ f_θ x (z t) t) a b t₀ x₀ := by rfl
/-- Initial condition for `scheduledForwardFlow` at `t₀ ∈ [a, b]`. -/
@[simp, grind =] theorem scheduledForwardFlow_init (f_θ : X → Z → ℝ → X) (z : ℝ → Z)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : X) :
    scheduledForwardFlow f_θ z a b t₀ x₀ t₀ = x₀ := ODE.nonautFlow_init _ ht₀ x₀
/-- **Global Picard–Lindelöf existence and uniqueness of the forward trajectory on `[0, T]`**. -/
theorem existsUnique_scheduledForwardFlow [CompleteSpace X] {f_θ : X → Z → ℝ → X} {z : ℝ → Z}
    {T K : ℝ} (hT : 0 ≤ T)
    (h_cont : ContinuousOn (fun p : ℝ × X ↦ f_θ p.2 (z p.1) p.1) (Icc 0 T ×ˢ univ))
    (h_lip : ∀ t ∈ Icc 0 T, ∀ x y : X, ‖f_θ x (z t) t - f_θ y (z t) t‖ ≤ K * ‖x - y‖) (x₀ : X) :
    ContinuousOn (scheduledForwardFlow f_θ z 0 T 0 x₀) (Icc 0 T) ∧
      scheduledForwardFlow f_θ z 0 T 0 x₀ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (scheduledForwardFlow f_θ z 0 T 0 x₀)
        (f_θ (scheduledForwardFlow f_θ z 0 T 0 x₀ t) (z t) t) (Icc 0 T) t) ∧
      ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 T) → γ 0 = x₀ →
        (∀ t ∈ Ioo 0 T, HasDerivAt γ (f_θ (γ t) (z t) t) t) →
        EqOn γ (scheduledForwardFlow f_θ z 0 T 0 x₀) (Icc 0 T) :=
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  ⟨ODE.continuousOn_nonautFlow h0 h_cont h_lip x₀, ODE.nonautFlow_init _ h0 x₀,
    fun _ ht ↦ ODE.hasDerivWithinAt_nonautFlow h0 h_cont h_lip x₀ ht,
    fun _ hγ_cont hγ_init hγ_deriv ↦
      ODE.eq_nonautFlow_of_hasDerivAt h0 h_cont h_lip hγ_cont hγ_init hγ_deriv⟩
/-- Continuous extension of `z : ℝ → Z` to `[t_m, t_{m+1}]` via left limit `z_left`. -/
noncomputable def subintervalExtension {T : ℝ} {n : ℕ} (P : TimePartition T n) (m : Fin n)
    (z : ℝ → Z) (z_left : Z) : ℝ → Z := Function.update z (P.rightEnd m) z_left
variable [NormedAddCommGroup Z]
private lemma continuousOn_subintervalExtension {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (m : Fin n) {z : ℝ → Z} {z_left : Z}
    (hz_sub : ContinuousOn z (Ico (P.leftEnd m) (P.rightEnd m)))
    (hz_lim : Tendsto z (𝓝[<] (P.rightEnd m)) (𝓝 z_left)) :
    ContinuousOn (subintervalExtension P m z z_left) (Icc (P.leftEnd m) (P.rightEnd m)) := by
  intro t ht; rcases eq_or_lt_of_le ht.2 with rfl | hlt_t
  · have h_tendsto : Tendsto (subintervalExtension P m z z_left) (𝓝[<] (P.rightEnd m))
        (𝓝 (subintervalExtension P m z z_left (P.rightEnd m))) := by
      unfold subintervalExtension; rw [Function.update_self]
      exact hz_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : s < _) ↦
        (Function.update_of_ne hs.ne z_left z).symm)
    exact (ContinuousWithinAt.union h_tendsto continuousWithinAt_singleton).mono
      fun _ hs ↦ lt_or_eq_of_le hs.2
  · exact ((hz_sub.congr fun s hs ↦ Function.update_of_ne hs.2.ne z_left z) t
      ⟨ht.1, hlt_t⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt_t)))
        fun _ hs ↦ ⟨hs.1.1, hs.2⟩)
/-- **Subinterval Picard–Lindelöf existence and uniqueness across `P` for càdlàg schedules**. -/
theorem existsUnique_subinterval_scheduledForwardFlow [CompleteSpace X] {T K : ℝ} {n : ℕ}
    (P : TimePartition T n) (m : Fin n) {f_θ : X → Z → ℝ → X} {z : ℝ → Z} {z_left : Z}
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ f_θ q.1 q.2.1 q.2.2))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ w : Z, ∀ x y : X, ‖f_θ x w t - f_θ y w t‖ ≤ K * ‖x - y‖)
    (hz_sub : ContinuousOn z (Ico (P.leftEnd m) (P.rightEnd m)))
    (hz_lim : Tendsto z (𝓝[<] (P.rightEnd m)) (𝓝 z_left)) (x_m : X) :
    let z_ext := subintervalExtension P m z z_left
    let x := scheduledForwardFlow f_θ z_ext (P.leftEnd m) (P.rightEnd m) (P.leftEnd m) x_m
    ContinuousOn x (Icc (P.leftEnd m) (P.rightEnd m)) ∧ x (P.leftEnd m) = x_m ∧
      (∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt x (f_θ (x t) (z t) t) (Ico (P.leftEnd m) (P.rightEnd m)) t) ∧
      ∀ γ : ℝ → X, ContinuousOn γ (Icc (P.leftEnd m) (P.rightEnd m)) → γ (P.leftEnd m) = x_m →
        (∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m), HasDerivAt γ (f_θ (γ t) (z t) t) t) →
        EqOn γ x (Icc (P.leftEnd m) (P.rightEnd m)) := by
  dsimp only
  have ht₀ : P.leftEnd m ∈ Icc (P.leftEnd m) (P.rightEnd m) := ⟨le_rfl, P.leftEnd_le_rightEnd m⟩
  have hz_ext_eq : ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
      subintervalExtension P m z z_left t = z t := fun t ht ↦ by
    unfold subintervalExtension; exact Function.update_of_ne ht.2.ne z_left z
  have hz_ext_cont := continuousOn_subintervalExtension P m hz_sub hz_lim
  let S : Set (ℝ × X) := Icc (P.leftEnd m) (P.rightEnd m) ×ˢ univ
  have hF_cont : ContinuousOn
      (fun p : ℝ × X ↦ f_θ p.2 (subintervalExtension P m z z_left p.1) p.1) S :=
    hf_cont.comp_continuousOn (continuousOn_snd.prodMk
      ((hz_ext_cont.comp continuousOn_fst fun p (hp : p ∈ S) ↦ hp.1).prodMk continuousOn_fst))
  have hF_lip : ∀ t ∈ Icc (P.leftEnd m) (P.rightEnd m), ∀ u v : X,
      ‖f_θ u (subintervalExtension P m z z_left t) t -
        f_θ v (subintervalExtension P m z z_left t) t‖ ≤ K * ‖u - v‖ := fun t ht u v ↦
    hf_lip t (P.Icc_subinterval_subset m ht) (subintervalExtension P m z z_left t) u v
  refine ⟨ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip x_m, ODE.nonautFlow_init _ ht₀ x_m,
    fun t ht ↦ ?_, fun γ hγ_cont hγ_init hγ_deriv ↦
      ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip hγ_cont hγ_init fun t ht ↦ ?_⟩
  · have hderiv := (ODE.hasDerivWithinAt_nonautFlow ht₀ hF_cont hF_lip x_m
      (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self
    rwa [hz_ext_eq t ht] at hderiv
  · rw [hz_ext_eq t (Ioo_subset_Ico_self ht)]; exact hγ_deriv t ht
variable [NormedSpace ℝ Z]
/-- Scheduled VJP map `scheduledVJP Jx Jz t a_x = (-a_x ∘L Jx(t), -a_x ∘L Jz(t))`. -/
def scheduledVJP (Jx : ℝ → (X →L[ℝ] X)) (Jz : ℝ → (Z →L[ℝ] X)) (t : ℝ) (a_x : X →L[ℝ] ℝ) :
    (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) := (-a_x.comp (Jx t), -a_x.comp (Jz t))
/-- Defining equality for `scheduledVJP`. -/
@[grind =] theorem scheduledVJP_apply (Jx : ℝ → (X →L[ℝ] X)) (Jz : ℝ → (Z →L[ℝ] X))
    (t : ℝ) (a_x : X →L[ℝ] ℝ) :
    scheduledVJP Jx Jz t a_x = (-a_x.comp (Jx t), -a_x.comp (Jz t)) := by rfl
/-- Any continuous operator-valued family on `[a, b]` is bounded in norm by some `L > 0`. -/
theorem exists_pos_norm_bound_of_continuousOn_Icc {E : Type*} [SeminormedAddCommGroup E]
    {A : ℝ → E} {a b : ℝ} (hA : ContinuousOn A (Icc a b)) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc a b, ‖A t‖ ≤ L := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  exact ⟨max C 0 + 1, by positivity, fun t ht ↦
    (hC t ht).trans ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))⟩
/-- Joint positive operator-norm bound `L > 0` for continuous `Jx` and `Jz` on `[0, T]`. -/
theorem exists_pos_joint_jacobian_bound {Jx : ℝ → (X →L[ℝ] X)} {Jz : ℝ → (Z →L[ℝ] X)}
    {T : ℝ} (hJx : ContinuousOn Jx (Icc 0 T)) (hJz : ContinuousOn Jz (Icc 0 T)) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 T, ‖Jx t‖ ≤ L ∧ ‖Jz t‖ ≤ L := by
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := exists_pos_norm_bound_of_continuousOn_Icc hJx
  obtain ⟨L₂, _, hL₂⟩ := exists_pos_norm_bound_of_continuousOn_Icc hJz
  exact ⟨max L₁ L₂, lt_max_of_lt_left hL₁_pos, fun t ht ↦
    ⟨(hL₁ t ht).trans (le_max_left L₁ L₂), (hL₂ t ht).trans (le_max_right L₁ L₂)⟩⟩
private lemma opNorm_dual_comp_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : W →L[ℝ] X} {L : ℝ} (hL : ‖J‖ ≤ L) (a₁ a₂ : X →L[ℝ] ℝ) :
    ‖(-a₁.comp J) - (-a₂.comp J)‖ ≤ L * ‖a₁ - a₂‖ := by
  have hsub : (-a₁.comp J) - (-a₂.comp J) = -((a₁ - a₂).comp J) := by
    ext v; simp [sub_eq_add_neg, add_comm]
  rw [hsub, norm_neg, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le (a₁ - a₂) J).trans
    (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
/-- **Time-uniform Lipschitz bound on the state VJP** `a_x ↦ -a_x ∘L Jx(t)`. -/
theorem norm_stateVJP_sub_le {Jx : ℝ → (X →L[ℝ] X)} {L t : ℝ} (hL : ‖Jx t‖ ≤ L)
    (a₁ a₂ : X →L[ℝ] ℝ) : ‖(-a₁.comp (Jx t)) - (-a₂.comp (Jx t))‖ ≤ L * ‖a₁ - a₂‖ :=
  opNorm_dual_comp_sub_le hL a₁ a₂
/-- **Time-uniform Lipschitz bound on the conditional VJP** `a_x ↦ -a_x ∘L Jz(t)`. -/
theorem norm_conditionVJP_sub_le {Jz : ℝ → (Z →L[ℝ] X)} {L t : ℝ} (hL : ‖Jz t‖ ≤ L)
    (a₁ a₂ : X →L[ℝ] ℝ) : ‖(-a₁.comp (Jz t)) - (-a₂.comp (Jz t))‖ ≤ L * ‖a₁ - a₂‖ :=
  opNorm_dual_comp_sub_le hL a₁ a₂
/-- **Time-uniform Lipschitz bound on `scheduledVJP Jx Jz t`**. -/
theorem norm_scheduledVJP_sub_le {Jx : ℝ → (X →L[ℝ] X)} {Jz : ℝ → (Z →L[ℝ] X)}
    {L t : ℝ} (hJx : ‖Jx t‖ ≤ L) (hJz : ‖Jz t‖ ≤ L) (a₁ a₂ : X →L[ℝ] ℝ) :
    ‖scheduledVJP Jx Jz t a₁ - scheduledVJP Jx Jz t a₂‖ ≤ L * ‖a₁ - a₂‖ :=
  max_le (norm_stateVJP_sub_le hJx a₁ a₂) (norm_conditionVJP_sub_le hJz a₁ a₂)
end ForwardAndVJPLipschitz

/-! ### 4. Existence, Uniqueness, and Exact Sensitivity of the Scheduled Adjoint IVP -/

section ScheduledAdjointTheorem
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- The scheduled condition adjoint trajectory `a_z(t) = ∫ s in t..T, a_x(s) ∘L Jz(s)`. -/
noncomputable def scheduledConditionAdjoint (a_x : ℝ → (X →L[ℝ] ℝ)) (Jz : ℝ → (Z →L[ℝ] X))
    (T t : ℝ) : Z →L[ℝ] ℝ := ∫ s in t..T, (a_x s).comp (Jz s)
/-- Defining equality for `scheduledConditionAdjoint`. -/
theorem scheduledConditionAdjoint_def (a_x : ℝ → (X →L[ℝ] ℝ)) (Jz : ℝ → (Z →L[ℝ] X)) (T t : ℝ) :
    scheduledConditionAdjoint a_x Jz T t = ∫ s in t..T, (a_x s).comp (Jz s) := by rfl
/-- Terminal boundary condition `a_z(T) = 0` for `scheduledConditionAdjoint`. -/
@[simp, grind =] theorem scheduledConditionAdjoint_terminal (a_x : ℝ → (X →L[ℝ] ℝ))
    (Jz : ℝ → (Z →L[ℝ] X)) (T : ℝ) : scheduledConditionAdjoint a_x Jz T T = 0 := by
  simp [scheduledConditionAdjoint]
/-- Representation of `scheduledConditionAdjoint` as a negated integral anchored at `T`. -/
theorem scheduledConditionAdjoint_eq_neg_integral_from_terminal (a_x : ℝ → (X →L[ℝ] ℝ))
    (Jz : ℝ → (Z →L[ℝ] X)) (T t : ℝ) :
    scheduledConditionAdjoint a_x Jz T t = -∫ s in T..t, (a_x s).comp (Jz s) :=
  intervalIntegral.integral_symm T t
/-- Continuity of `scheduledConditionAdjoint a_x Jz T` on `[0, T]` when integrable. -/
theorem continuousOn_scheduledConditionAdjoint {a_x : ℝ → (X →L[ℝ] ℝ)} {Jz : ℝ → (Z →L[ℝ] X)}
    {T : ℝ} (hint : IntervalIntegrable (fun s ↦ (a_x s).comp (Jz s)) volume 0 T) :
    ContinuousOn (scheduledConditionAdjoint a_x Jz T) (Icc 0 T) :=
  ((intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc).mono
    Icc_subset_uIcc).neg.congr fun t _ ↦
    scheduledConditionAdjoint_eq_neg_integral_from_terminal a_x Jz T t
/-- Within-interval derivative `a_z'(t) = -a_x(t) ∘L Jz(t)` on `[0, T]`. -/
theorem hasDerivWithinAt_scheduledConditionAdjoint {a_x : ℝ → (X →L[ℝ] ℝ)} {Jz : ℝ → (Z →L[ℝ] X)}
    {T : ℝ} (hT : 0 ≤ T) (ha_x : ContinuousOn a_x (Icc 0 T)) (hJz : ContinuousOn Jz (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (scheduledConditionAdjoint a_x Jz T) (-(a_x t).comp (Jz t)) (Icc 0 T) t := by
  have hcomp : ContinuousOn (fun s ↦ (a_x s).comp (Jz s)) (Icc 0 T) :=
    (ContinuousLinearMap.compL ℝ Z X ℝ).continuous₂.comp_continuousOn (ha_x.prodMk hJz)
  let g : ℝ → (Z →L[ℝ] ℝ) := fun s ↦ (a_x (projIcc 0 T hT s)).comp (Jz (projIcc 0 T hT s))
  have hg : Continuous g := hcomp.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := hT))) fun s ↦ (projIcc 0 T hT s).2
  have h1 : HasDerivAt (fun r ↦ ∫ s in T..r, g s) ((a_x t).comp (Jz t)) t := by
    simpa only [g, projIcc_of_mem hT ht] using (hg.integral_hasStrictDerivAt T t).hasDerivAt
  have hEq : ∀ r ∈ Icc 0 T, scheduledConditionAdjoint a_x Jz T r = -∫ s in T..r, g s := fun r hr ↦
    (scheduledConditionAdjoint_eq_neg_integral_from_terminal a_x Jz T r).trans (congrArg Neg.neg
      (intervalIntegral.integral_congr fun s hs ↦ by
        simp only [g, projIcc_of_mem hT (uIcc_subset_Icc ⟨hT, le_rfl⟩ hr hs)]))
  exact h1.neg.hasDerivWithinAt.congr hEq (hEq t ht)
/-- Interior derivative `a_z'(t) = -a_x(t) ∘L Jz(t)` on `(0, T)`. -/
theorem hasDerivAt_scheduledConditionAdjoint {a_x : ℝ → (X →L[ℝ] ℝ)} {Jz : ℝ → (Z →L[ℝ] X)}
    {T : ℝ} (hT : 0 ≤ T) (ha_x : ContinuousOn a_x (Icc 0 T)) (hJz : ContinuousOn Jz (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (scheduledConditionAdjoint a_x Jz T) (-(a_x t).comp (Jz t)) t :=
  (hasDerivWithinAt_scheduledConditionAdjoint hT ha_x hJz (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
/-- Agreement of `scheduledConditionAdjoint` with `ODE.nonautFlow` anchored at `(T, 0)`. -/
theorem scheduledConditionAdjoint_eq_nonautFlow {a_x : ℝ → (X →L[ℝ] ℝ)} {Jz : ℝ → (Z →L[ℝ] X)}
    {T : ℝ} (hT : 0 ≤ T) (ha_x : ContinuousOn a_x (Icc 0 T)) (hJz : ContinuousOn Jz (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : scheduledConditionAdjoint a_x Jz T t =
      ODE.nonautFlow (fun s (_ : Z →L[ℝ] ℝ) ↦ -(a_x s).comp (Jz s)) 0 T T 0 t := by
  have hcomp : ContinuousOn (fun s ↦ (a_x s).comp (Jz s)) (Icc 0 T) :=
    (ContinuousLinearMap.compL ℝ Z X ℝ).continuous₂.comp_continuousOn (ha_x.prodMk hJz)
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt (F := fun s _ ↦ -(a_x s).comp (Jz s)) (K := 0)
    ⟨hT, le_rfl⟩ (hcomp.neg.comp continuousOn_fst fun p (hp : p ∈ Icc 0 T ×ˢ univ) ↦ hp.1)
    (fun _ _ _ _ ↦ by simp)
    (continuousOn_scheduledConditionAdjoint (hcomp.intervalIntegrable_of_Icc hT))
    (scheduledConditionAdjoint_terminal a_x Jz T)
    (fun s hs ↦ hasDerivWithinAt_scheduledConditionAdjoint hT ha_x hJz hs) ht
/-- **Existence and uniqueness of the scheduled condition adjoint IVP on `[0, T]`**:
`scheduledConditionAdjoint a_x Jz T` is the unique continuous solution on `[0, T]`. -/
theorem existsUnique_scheduledConditionAdjoint {a_x : ℝ → (X →L[ℝ] ℝ)} {Jz : ℝ → (Z →L[ℝ] X)}
    {T : ℝ} (hT : 0 ≤ T) (ha_x : ContinuousOn a_x (Icc 0 T)) (hJz : ContinuousOn Jz (Icc 0 T)) :
    ContinuousOn (scheduledConditionAdjoint a_x Jz T) (Icc 0 T) ∧
      scheduledConditionAdjoint a_x Jz T T = 0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (scheduledConditionAdjoint a_x Jz T)
        (-(a_x t).comp (Jz t)) (Icc 0 T) t) ∧
      ∀ a_z : ℝ → (Z →L[ℝ] ℝ), ContinuousOn a_z (Icc 0 T) → a_z T = 0 →
        (∀ t ∈ Ioo 0 T, HasDerivAt a_z (-(a_x t).comp (Jz t)) t) →
        EqOn a_z (scheduledConditionAdjoint a_x Jz T) (Icc 0 T) := by
  have hcomp : ContinuousOn (fun s ↦ (a_x s).comp (Jz s)) (Icc 0 T) :=
    (ContinuousLinearMap.compL ℝ Z X ℝ).continuous₂.comp_continuousOn (ha_x.prodMk hJz)
  refine ⟨continuousOn_scheduledConditionAdjoint (hcomp.intervalIntegrable_of_Icc hT),
    scheduledConditionAdjoint_terminal a_x Jz T,
    fun t ht ↦ hasDerivWithinAt_scheduledConditionAdjoint hT ha_x hJz ht,
    fun a_z ha_cont ha_T ha_deriv t ht ↦ ?_⟩
  rw [scheduledConditionAdjoint_eq_nonautFlow hT ha_x hJz ht]
  exact ODE.eq_nonautFlow_of_hasDerivAt (F := fun s _ ↦ -(a_x s).comp (Jz s)) (K := 0)
    ⟨hT, le_rfl⟩ (hcomp.neg.comp continuousOn_fst fun p (hp : p ∈ Icc 0 T ×ˢ univ) ↦ hp.1)
    (fun _ _ _ _ ↦ by simp) ha_cont ha_T ha_deriv ht
/-- **Piecewise subinterval existence and uniqueness of `a_z` for càdlàg schedules** on `P`. -/
theorem existsUnique_piecewise_scheduledConditionAdjoint {T : ℝ} {n : ℕ} (P : TimePartition T n)
    {a_x : ℝ → (X →L[ℝ] ℝ)} {Jz : ℝ → (Z →L[ℝ] X)}
    (hint : IntervalIntegrable (fun s ↦ (a_x s).comp (Jz s)) volume 0 T)
    (hsub_cont : ∀ m : Fin n,
      ContinuousOn (fun s ↦ (a_x s).comp (Jz s)) (Ico (P.leftEnd m) (P.rightEnd m))) :
    let a_z := scheduledConditionAdjoint a_x Jz T
    ContinuousOn a_z (Icc 0 T) ∧ a_z T = 0 ∧
      (∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt a_z (-(a_x t).comp (Jz t)) (Ici t) t) ∧
      (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
        HasDerivAt a_z (-(a_x t).comp (Jz t)) t) ∧
      ∀ m : Fin n, ∀ b₁ b₂ : ℝ → (Z →L[ℝ] ℝ),
        ContinuousOn b₁ (Icc (P.leftEnd m) (P.rightEnd m)) →
        ContinuousOn b₂ (Icc (P.leftEnd m) (P.rightEnd m)) →
        b₁ (P.rightEnd m) = b₂ (P.rightEnd m) →
        (∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
          HasDerivAt b₁ (-(a_x t).comp (Jz t)) t ∧ HasDerivAt b₂ (-(a_x t).comp (Jz t)) t) →
        EqOn b₁ b₂ (Icc (P.leftEnd m) (P.rightEnd m)) := by
  intro a_z; have hT_Icc : T ∈ Icc 0 T := ⟨P.nonneg_T, le_rfl⟩
  have h_deriv_Ico : ∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
      HasDerivWithinAt a_z (-(a_x t).comp (Jz t)) (Ici t) t := fun m t ht ↦ by
    have hIco_mem : Ico (P.leftEnd m) (P.rightEnd m) ∈ 𝓝[>] t := Filter.mem_of_superset
      (Ioo_mem_nhdsGT ht.2) (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left ht.1))
    exact intervalIntegral.integral_hasDerivWithinAt_left
      (hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (P.Ico_subinterval_subset m ht))
        (Icc_subset_uIcc hT_Icc)))
      (((hsub_cont m).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ico t).filter_mono
        (nhdsWithin_le_of_mem hIco_mem)) ((hsub_cont m t ht).mono_of_mem_nhdsWithin hIco_mem)
  refine ⟨continuousOn_scheduledConditionAdjoint hint,
    scheduledConditionAdjoint_terminal a_x Jz T, h_deriv_Ico, fun m t ht ↦ ?_,
    fun m b₁ b₂ hb₁ hb₂ hterm hderiv t ht ↦ ?_⟩
  · have ht_Ico : t ∈ Ico (P.leftEnd m) (P.rightEnd m) := Ioo_subset_Ico_self ht
    exact intervalIntegral.integral_hasDerivAt_left
      (hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (P.Ico_subinterval_subset m ht_Ico))
        (Icc_subset_uIcc hT_Icc)))
      (((hsub_cont m).mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      ((hsub_cont m t ht_Ico).continuousAt (Ico_mem_nhds ht.1 ht.2))
  · have h_end : P.rightEnd m ∈ Icc (P.leftEnd m) (P.rightEnd m) :=
      ⟨P.leftEnd_le_rightEnd m, le_rfl⟩
    have hdiff := ODE.eq_nonautFlow_of_hasDerivAt (F := fun _ _ ↦ (0 : Z →L[ℝ] ℝ)) (K := 0)
      h_end continuousOn_const (fun _ _ _ _ ↦ by simp) (hb₁.sub hb₂) (sub_eq_zero.mpr hterm)
      (fun s hs ↦ by simpa using (hderiv s hs).1.sub (hderiv s hs).2) ht
    exact sub_eq_zero.mp (hdiff.trans (ODE.eq_nonautFlow_of_hasDerivAt
      (F := fun _ _ ↦ (0 : Z →L[ℝ] ℝ)) (K := 0) (γ := fun _ ↦ (0 : Z →L[ℝ] ℝ)) h_end
      continuousOn_const (fun _ _ _ _ ↦ by simp) continuousOn_const rfl
      (fun s _ ↦ hasDerivAt_const s 0) ht).symm)
/-- **Adjoint-variational pairing derivative identity**: if `a_x'(t) = -a_x(t) ∘L Jx(t)` and
`δx'(t) = Jx(t)(δx(t)) + Jz(t)(δz(t))`, then `(a_x · δx)'(t) = a_x(t)(Jz(t)(δz(t)))`. -/
theorem hasDerivWithinAt_adjoint_variational_pairing {a_x : ℝ → (X →L[ℝ] ℝ)} {δx : ℝ → X}
    {Jx : ℝ → (X →L[ℝ] X)} {Jz : ℝ → (Z →L[ℝ] X)} {δz : ℝ → Z} {s : Set ℝ} {t : ℝ}
    (ha_x : HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) s t)
    (hδx : HasDerivWithinAt δx (Jx t (δx t) + Jz t (δz t)) s t) :
    HasDerivWithinAt (fun τ ↦ a_x τ (δx τ)) (a_x t (Jz t (δz t))) s t := by
  convert ha_x.clm_apply hδx using 1
  simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add]; ring
/-- **Fundamental adjoint-variational integral identity on `[t₀, T]`**:
`∫ t in t₀..T, a_x(t)(Jz(t)(δz(t))) = a_x(T)(δx(T)) - a_x(t₀)(δx(t₀))`. -/
theorem adjoint_variational_integral_eq {a_x : ℝ → (X →L[ℝ] ℝ)} {δx : ℝ → X}
    {Jx : ℝ → (X →L[ℝ] X)} {Jz : ℝ → (Z →L[ℝ] X)} {δz : ℝ → Z} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (ha_x_cont : ContinuousOn a_x (Icc t₀ T)) (hδx_cont : ContinuousOn δx (Icc t₀ T))
    (hJz_cont : ContinuousOn (fun t ↦ a_x t (Jz t (δz t))) (Icc t₀ T))
    (ha_x_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Icc t₀ T) t)
    (hδx_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt δx (Jx t (δx t) + Jz t (δz t)) (Icc t₀ T) t) :
    (∫ t in t₀..T, a_x t (Jz t (δz t))) = a_x T (δx T) - a_x t₀ (δx t₀) := by
  have hpair_cont : ContinuousOn (fun t ↦ a_x t (δx t)) (Icc t₀ T) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (ha_x_cont.prodMk hδx_cont)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₀T hpair_cont
    (fun t ht ↦ (hasDerivWithinAt_adjoint_variational_pairing
      (ha_x_deriv t (Ioo_subset_Icc_self ht)) (hδx_deriv t (Ioo_subset_Icc_self ht))
      ).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1.le))))
    (hJz_cont.intervalIntegrable_of_Icc ht₀T)
/-- **Exact directional sensitivity of the terminal loss under a trajectory perturbation `δz_t`**:
the derivative of `ε ↦ L(x(ε, T))` at `ε = 0` equals `∫ t in 0..T, a_x(t)(Jz(t)(δz(t)))`. -/
theorem scheduledConditionAdjoint_sensitivity_traj {L : X → ℝ} {dL : X →L[ℝ] ℝ}
    {x : ℝ → ℝ → X} {δx : ℝ → X} {a_x : ℝ → (X →L[ℝ] ℝ)} {Jx : ℝ → (X →L[ℝ] X)}
    {Jz : ℝ → (Z →L[ℝ] X)} {δz : ℝ → Z} {T : ℝ} (hT : 0 ≤ T) (hL : HasFDerivAt L dL (x 0 T))
    (hxT : HasDerivAt (fun ε ↦ x ε T) (δx T) 0) (hδx0 : δx 0 = 0) (ha_xT : a_x T = dL)
    (ha_x_cont : ContinuousOn a_x (Icc 0 T)) (hδx_cont : ContinuousOn δx (Icc 0 T))
    (hJz_cont : ContinuousOn (fun t ↦ a_x t (Jz t (δz t))) (Icc 0 T))
    (ha_x_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Icc 0 T) t)
    (hδx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt δx (Jx t (δx t) + Jz t (δz t)) (Icc 0 T) t) :
    HasDerivAt (fun ε ↦ L (x ε T)) (∫ t in 0..T, a_x t (Jz t (δz t))) 0 := by
  have hint := adjoint_variational_integral_eq hT ha_x_cont hδx_cont hJz_cont ha_x_deriv hδx_deriv
  rw [hδx0, map_zero, sub_zero, ha_xT] at hint; exact hint ▸ hL.comp_hasDerivAt 0 hxT
/-- Evaluation of `scheduledConditionAdjoint a_x Jz T t₀` on `v : Z`. -/
theorem scheduledConditionAdjoint_apply_eq_integral {a_x : ℝ → (X →L[ℝ] ℝ)}
    {Jz : ℝ → (Z →L[ℝ] X)} {t₀ T : ℝ}
    (hint : IntervalIntegrable (fun t ↦ (a_x t).comp (Jz t)) volume t₀ T) (v : Z) :
    scheduledConditionAdjoint a_x Jz T t₀ v = ∫ t in t₀..T, a_x t (Jz t v) :=
  ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hint).symm
/-- **Exact directional sensitivity of the terminal loss under a constant perturbation `v : Z` on
`[t₀, T]`**: `d/dε|_{ε=0} L(x(ε, T)) = scheduledConditionAdjoint a_x Jz T t₀ v`. -/
theorem scheduledConditionAdjoint_sensitivity_const_from {L : X → ℝ} {dL : X →L[ℝ] ℝ}
    {x : ℝ → ℝ → X} {δx : ℝ → X} {a_x : ℝ → (X →L[ℝ] ℝ)} {Jx : ℝ → (X →L[ℝ] X)}
    {Jz : ℝ → (Z →L[ℝ] X)} {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (v : Z) (hL : HasFDerivAt L dL (x 0 T))
    (hxT : HasDerivAt (fun ε ↦ x ε T) (δx T) 0) (hδx_init : δx t₀ = 0) (ha_xT : a_x T = dL)
    (ha_x_cont : ContinuousOn a_x (Icc t₀ T)) (hδx_cont : ContinuousOn δx (Icc t₀ T))
    (hJz_cont : ContinuousOn Jz (Icc t₀ T))
    (ha_x_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Icc t₀ T) t)
    (hδx_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt δx (Jx t (δx t) + Jz t v) (Icc t₀ T) t) :
    HasDerivAt (fun ε ↦ L (x ε T)) (scheduledConditionAdjoint a_x Jz T t₀ v) 0 := by
  have hcomp_cont : ContinuousOn (fun t ↦ (a_x t).comp (Jz t)) (Icc t₀ T) :=
    (ContinuousLinearMap.compL ℝ Z X ℝ).continuous₂.comp_continuousOn (ha_x_cont.prodMk hJz_cont)
  have hint := adjoint_variational_integral_eq (δz := fun _ ↦ v) ht₀T ha_x_cont hδx_cont
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hcomp_cont)
    ha_x_deriv hδx_deriv
  rw [hδx_init, map_zero, sub_zero, ha_xT] at hint
  rw [scheduledConditionAdjoint_apply_eq_integral (hcomp_cont.intervalIntegrable_of_Icc ht₀T) v,
    hint]; exact hL.comp_hasDerivAt 0 hxT
/-- **Exact directional sensitivity at `t₀ = 0`**: `d/dε|_{ε=0} L(x(ε, T)) = a_z(0) v`. -/
theorem scheduledConditionAdjoint_sensitivity_const {L : X → ℝ} {dL : X →L[ℝ] ℝ}
    {x : ℝ → ℝ → X} {δx : ℝ → X} {a_x : ℝ → (X →L[ℝ] ℝ)} {Jx : ℝ → (X →L[ℝ] X)}
    {Jz : ℝ → (Z →L[ℝ] X)} {T : ℝ} (hT : 0 ≤ T) (v : Z) (hL : HasFDerivAt L dL (x 0 T))
    (hxT : HasDerivAt (fun ε ↦ x ε T) (δx T) 0) (hδx0 : δx 0 = 0) (ha_xT : a_x T = dL)
    (ha_x_cont : ContinuousOn a_x (Icc 0 T)) (hδx_cont : ContinuousOn δx (Icc 0 T))
    (hJz_cont : ContinuousOn Jz (Icc 0 T))
    (ha_x_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Icc 0 T) t)
    (hδx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt δx (Jx t (δx t) + Jz t v) (Icc 0 T) t) :
    HasDerivAt (fun ε ↦ L (x ε T)) (scheduledConditionAdjoint a_x Jz T 0 v) 0 :=
  scheduledConditionAdjoint_sensitivity_const_from hT v hL hxT hδx0 ha_xT
    ha_x_cont hδx_cont hJz_cont ha_x_deriv hδx_deriv
/-- **Complete Scheduled Conditional Information Adjoint Theorem**: establishes time-uniform VJP
Lipschitz continuity, unique forward and conditional adjoint trajectories `x` and `a_z` on
`[0, T]`, and exact terminal-loss sensitivity `d/dε|_{ε=0} L(x(ε, T)) = a_z(t₀) v`. -/
theorem scheduledCondition_theorem [CompleteSpace X] {T K : ℝ} {n : ℕ} (P : TimePartition T n)
    {f_θ : X → Z → ℝ → X} {z dz : ℝ → Z} (hz : IsScheduledConditionOn P z dz)
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f_θ p.2 (z p.1) p.1) (Icc 0 T ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ u v : X, ‖f_θ u (z t) t - f_θ v (z t) t‖ ≤ K * ‖u - v‖)
    (x₀ : X) {Jx : ℝ → (X →L[ℝ] X)} {Jz : ℝ → (Z →L[ℝ] X)}
    (hJx_cont : ContinuousOn Jx (Icc 0 T)) (hJz_cont : ContinuousOn Jz (Icc 0 T))
    {L : X → ℝ} {dL : X →L[ℝ] ℝ} {a_x : ℝ → (X →L[ℝ] ℝ)} (ha_xT : a_x T = dL)
    (ha_x_cont : ContinuousOn a_x (Icc 0 T))
    (ha_x_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Icc 0 T) t) :
    let x := scheduledForwardFlow f_θ z 0 T 0 x₀; let a_z := scheduledConditionAdjoint a_x Jz T
    (∀ t ∈ Icc 0 T, HasDerivWithinAt z (dz t) (Ici t) t) ∧
      (∃ L_vjp > 0, ∀ t ∈ Icc 0 T, ∀ a₁ a₂ : X →L[ℝ] ℝ,
        ‖scheduledVJP Jx Jz t a₁ - scheduledVJP Jx Jz t a₂‖ ≤ L_vjp * ‖a₁ - a₂‖) ∧
      (ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f_θ (x t) (z t) t) (Icc 0 T) t) ∧
      (ContinuousOn a_z (Icc 0 T) ∧ a_z T = 0 ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt a_z (-(a_x t).comp (Jz t)) (Icc 0 T) t) ∧
        ∀ b : ℝ → (Z →L[ℝ] ℝ), ContinuousOn b (Icc 0 T) → b T = 0 →
          (∀ t ∈ Ioo 0 T, HasDerivAt b (-(a_x t).comp (Jz t)) t) → EqOn b a_z (Icc 0 T)) ∧
      ∀ t₀ ∈ Icc 0 T, ∀ (x_pert : ℝ → ℝ → X) (δx : ℝ → X) (v : Z),
        HasFDerivAt L dL (x_pert 0 T) → HasDerivAt (fun ε ↦ x_pert ε T) (δx T) 0 →
        δx t₀ = 0 → ContinuousOn δx (Icc t₀ T) →
        (∀ t ∈ Icc t₀ T, HasDerivWithinAt δx (Jx t (δx t) + Jz t v) (Icc t₀ T) t) →
        HasDerivAt (fun ε ↦ L (x_pert ε T)) (a_z t₀ v) 0 := by
  intro x a_z; have hT : 0 ≤ T := P.nonneg_T
  have hfwd := existsUnique_scheduledForwardFlow hT hf_cont hf_lip x₀
  obtain ⟨L_vjp, hL_pos, hL_bound⟩ := exists_pos_joint_jacobian_bound hJx_cont hJz_cont
  refine ⟨hz.hasRightDeriv, ⟨L_vjp, hL_pos, fun t ht a₁ a₂ ↦
      norm_scheduledVJP_sub_le (hL_bound t ht).1 (hL_bound t ht).2 a₁ a₂⟩,
    ⟨hfwd.1, hfwd.2.1, hfwd.2.2.1⟩, existsUnique_scheduledConditionAdjoint hT ha_x_cont hJz_cont,
    fun t₀ ht₀ x_pert δx v hL hxT hδx_init hδx_cont hδx_deriv ↦ ?_⟩
  have hsub : Icc t₀ T ⊆ Icc 0 T := fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2⟩
  exact scheduledConditionAdjoint_sensitivity_const_from ht₀.2 v hL hxT hδx_init ha_xT
    (ha_x_cont.mono hsub) hδx_cont (hJz_cont.mono hsub)
    (fun t ht ↦ (ha_x_deriv t (hsub ht)).mono hsub) hδx_deriv
end ScheduledAdjointTheorem

/-! ### 5. Zero-Callback Piecewise-Càdlàg Construction of Forward and Adjoint Flows -/

section PiecewiseCadlagMainTheorem
/-- Auxiliary `k`-step forward pasting of subinterval flows across `TimePartition T n`. -/
noncomputable def TimePartition.pasteForwardAux {E : Type*} {T : ℝ} {n : ℕ}
    (P : TimePartition T n) (Φ : Fin n → E → ℝ → E) (x₀ : E) : ∀ k : ℕ, k ≤ n → ℝ → E
  | 0, _ => fun _ ↦ x₀
  | k + 1, hk =>
    let m : Fin n := ⟨k, hk⟩; let prev := P.pasteForwardAux Φ x₀ k (Nat.le_of_succ_le hk)
    fun t ↦ if t ≤ P.leftEnd m then prev t else Φ m (prev (P.leftEnd m)) t
/-- Time-reversed partition `{0 = T - t_n < ⋯ < T - t_0 = T}` of `[0, T]`. -/
def TimePartition.reverse {T : ℝ} {n : ℕ} (P : TimePartition T n) : TimePartition T n where
  knot i := T - P.knot i.rev
  knot_zero := by simp [Fin.rev_zero, P.knot_last]
  knot_last := by simp [Fin.rev_last, P.knot_zero]
  strictMono _ _ hij := sub_lt_sub_left (P.strictMono (Fin.rev_lt_rev.mpr hij)) T
/-- Backward pasting of subinterval flows from `(T, u_T)` across `TimePartition T n`. -/
noncomputable def TimePartition.pasteBackward {E : Type*} {T : ℝ} {n : ℕ}
    (P : TimePartition T n) (Ψ : Fin n → E → ℝ → E) (u_T : E) (t : ℝ) : E :=
  P.reverse.pasteForwardAux (fun j u τ ↦ Ψ j.rev u (T - τ)) u_T n le_rfl (T - t)
private lemma reverse_leftEnd {T : ℝ} {n : ℕ} (P : TimePartition T n) (j : Fin n) :
    P.reverse.leftEnd j = T - P.rightEnd j.rev :=
  congrArg (T - P.knot ·) (Fin.ext (by simp [Fin.rev]; omega))
private lemma reverse_rightEnd {T : ℝ} {n : ℕ} (P : TimePartition T n) (j : Fin n) :
    P.reverse.rightEnd j = T - P.leftEnd j.rev :=
  congrArg (T - P.knot ·) (Fin.ext (by simp [Fin.rev]))
private lemma continuousOn_Icc_glue {E : Type*} [TopologicalSpace E] {f : ℝ → E} {a b c : ℝ}
    (hf₁ : ContinuousOn f (Icc a b)) (hf₂ : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) := fun t ht ↦ by
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · exact (hf₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
      fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩)
  · exact (ContinuousWithinAt.union (hf₁ t ⟨ht.1, le_rfl⟩) (hf₂ t ⟨le_rfl, ht.2⟩)).mono
      fun s hs ↦ (le_total s t).imp (fun h ↦ ⟨hs.1, h⟩) (fun h ↦ ⟨h, hs.2⟩)
  · exact (hf₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)))
      fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩)
private lemma intervalIntegrable_of_eqOn_Ico {E : Type*} [NormedAddCommGroup E] {f f_ext : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf_ext : ContinuousOn f_ext (Icc a b))
    (heq : ∀ s ∈ Ico a b, f s = f_ext s) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact ((hf_ext.intervalIntegrable_of_Icc hab).1.mono_set Ioo_subset_Ioc_self).congr_fun
    (fun s hs ↦ (heq s (Ioo_subset_Ico_self hs)).symm) measurableSet_Ioo
private lemma intervalIntegrable_of_cadlag_subintervals {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {n : ℕ} (P : TimePartition T n) {f : ℝ → E} {f_ext : Fin n → ℝ → E}
    (h_cont : ∀ m : Fin n, ContinuousOn (f_ext m) (Icc (P.leftEnd m) (P.rightEnd m)))
    (h_eq : ∀ m : Fin n, ∀ s ∈ Ico (P.leftEnd m) (P.rightEnd m), f s = f_ext m s) :
    IntervalIntegrable f volume 0 T := by
  let κ : ℕ → ℝ := fun k ↦ if hk : k ≤ n then P.knot ⟨k, Nat.lt_succ_of_le hk⟩ else T
  have h0 : κ 0 = 0 := by simp only [κ, Nat.zero_le, dite_true]; exact P.knot_zero
  have hn : κ n = T := by simp only [κ, le_rfl, dite_true]; exact P.knot_last
  rw [← h0, ← hn]; refine IntervalIntegrable.trans_iterate fun k hk ↦ ?_
  have hk0 : κ k = P.leftEnd ⟨k, hk⟩ := by simp [κ, Nat.le_of_succ_le hk, P.leftEnd_def]
  have hk1 : κ (k + 1) = P.rightEnd ⟨k, hk⟩ := by simp [κ, hk, P.rightEnd_def]
  rw [hk0, hk1]
  exact intervalIntegrable_of_eqOn_Ico (P.leftEnd_le_rightEnd ⟨k, hk⟩) (h_cont ⟨k, hk⟩)
    (h_eq ⟨k, hk⟩)
private lemma pasteForwardAux_succ_of_le {E : Type*} {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (Φ : Fin n → E → ℝ → E) (x₀ : E) {k : ℕ} (hk : k + 1 ≤ n) {t : ℝ}
    (ht : t ≤ P.leftEnd ⟨k, hk⟩) :
    P.pasteForwardAux Φ x₀ (k + 1) hk t = P.pasteForwardAux Φ x₀ k (Nat.le_of_succ_le hk) t := by
  dsimp only [TimePartition.pasteForwardAux]; split_ifs; rfl
private lemma pasteForwardAux_zero {E : Type*} {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (Φ : Fin n → E → ℝ → E) (x₀ : E) : ∀ (k : ℕ) (hk : k ≤ n), P.pasteForwardAux Φ x₀ k hk 0 = x₀
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pasteForwardAux_succ_of_le P Φ x₀ hk (P.knot_mem_Icc (⟨k, hk⟩ : Fin n).castSucc).1]
    exact pasteForwardAux_zero P Φ x₀ k (Nat.le_of_succ_le hk)
private lemma pasteForwardAux_succ_of_ge {E : Type*} {T : ℝ} {n : ℕ} (P : TimePartition T n)
    {Φ : Fin n → E → ℝ → E} (h_init : ∀ m u, Φ m u (P.leftEnd m) = u) (x₀ : E) {k : ℕ}
    (hk : k + 1 ≤ n) {t : ℝ} (ht : P.leftEnd ⟨k, hk⟩ ≤ t) :
    P.pasteForwardAux Φ x₀ (k + 1) hk t =
      Φ ⟨k, hk⟩ (P.pasteForwardAux Φ x₀ k (Nat.le_of_succ_le hk) (P.leftEnd ⟨k, hk⟩)) t := by
  dsimp only [TimePartition.pasteForwardAux]; split_ifs with hle
  · obtain rfl : t = P.leftEnd ⟨k, hk⟩ := le_antisymm hle ht; exact (h_init ⟨k, hk⟩ _).symm
  · rfl
private lemma pasteForwardAux_subinterval {E : Type*} {T : ℝ} {n : ℕ} (P : TimePartition T n)
    {Φ : Fin n → E → ℝ → E} (h_init : ∀ m u, Φ m u (P.leftEnd m) = u) (x₀ : E) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n), j.1 < k → EqOn (P.pasteForwardAux Φ x₀ k hk)
      (Φ j (P.pasteForwardAux Φ x₀ k hk (P.leftEnd j))) (Icc (P.leftEnd j) (P.rightEnd j))
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, j, hj => fun t ht ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hjm : P.rightEnd j ≤ P.leftEnd ⟨k, hk⟩ :=
        P.strictMono.monotone (show j.succ ≤ (⟨k, hk⟩ : Fin n).castSucc from hlt)
      rw [pasteForwardAux_succ_of_le P Φ x₀ hk (ht.2.trans hjm),
        pasteForwardAux_succ_of_le P Φ x₀ hk ((P.leftEnd_le_rightEnd j).trans hjm)]
      exact pasteForwardAux_subinterval P h_init x₀ k (Nat.le_of_succ_le hk) j hlt ht
    · have hm : j = ⟨k, hk⟩ := Fin.ext heq
      rw [hm, pasteForwardAux_succ_of_ge P h_init x₀ hk (hm ▸ ht.1),
        pasteForwardAux_succ_of_le P Φ x₀ hk le_rfl]
private lemma continuousOn_pasteForwardAux {E : Type*} [TopologicalSpace E] {T : ℝ} {n : ℕ}
    (P : TimePartition T n) {Φ : Fin n → E → ℝ → E} (h_init : ∀ m u, Φ m u (P.leftEnd m) = u)
    (h_cont : ∀ m u, ContinuousOn (Φ m u) (Icc (P.leftEnd m) (P.rightEnd m))) (x₀ : E) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ContinuousOn (P.pasteForwardAux Φ x₀ k hk) (Icc 0 (P.knot ⟨k, Nat.lt_succ_of_le hk⟩))
  | 0, _ => continuousOn_const
  | k + 1, hk => continuousOn_Icc_glue (b := P.leftEnd ⟨k, hk⟩)
      ((continuousOn_pasteForwardAux P h_init h_cont x₀ k (Nat.le_of_succ_le hk)).congr
        fun _ ht ↦ pasteForwardAux_succ_of_le P Φ x₀ hk ht.2)
      ((h_cont ⟨k, hk⟩ _).congr fun _ ht ↦ pasteForwardAux_succ_of_ge P h_init x₀ hk ht.1)
private lemma eqOn_of_zero_and_subintervals {E : Type*} {T : ℝ} {n : ℕ} (P : TimePartition T n)
    {f g : ℝ → E} (h0 : f 0 = g 0) (hsub : ∀ m : Fin n, f (P.leftEnd m) = g (P.leftEnd m) →
      EqOn f g (Icc (P.leftEnd m) (P.rightEnd m))) : EqOn f g (Icc 0 T) := by
  suffices ∀ (k : ℕ) (hk : k ≤ n), EqOn f g (Icc 0 (P.knot ⟨k, Nat.lt_succ_of_le hk⟩)) by
    have hlast : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    exact (hlast ▸ P.knot_last) ▸ this n le_rfl
  intro k hk; induction k with
  | zero => intro t ht; rw [le_antisymm ((P.knot_zero : P.knot ⟨0, _⟩ = 0) ▸ ht.2) ht.1, h0]
  | succ k ih =>
    intro t ht; have hk' := Nat.le_of_succ_le hk
    by_cases hle : t ≤ P.leftEnd ⟨k, hk⟩
    · exact ih hk' ⟨ht.1, hle⟩
    · exact hsub ⟨k, hk⟩ (ih hk' ⟨(P.knot_mem_Icc (⟨k, hk⟩ : Fin n).castSucc).1, le_rfl⟩)
        ⟨(not_le.mp hle).le, ht.2⟩
private lemma eqOn_of_terminal_and_subintervals {E : Type*} {T : ℝ} {n : ℕ}
    (P : TimePartition T n) {f g : ℝ → E} (hT : f T = g T)
    (hsub : ∀ m : Fin n, f (P.rightEnd m) = g (P.rightEnd m) →
      EqOn f g (Icc (P.leftEnd m) (P.rightEnd m))) : EqOn f g (Icc 0 T) := fun t ht ↦ by
  have hrev := eqOn_of_zero_and_subintervals P.reverse (f := fun τ ↦ f (T - τ))
    (g := fun τ ↦ g (T - τ)) (by simpa using hT) fun j hj τ hτ ↦ by
      rw [reverse_leftEnd] at hj hτ; rw [reverse_rightEnd] at hτ; rw [sub_sub_cancel] at hj
      exact hsub j.rev hj ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simpa only [sub_sub_cancel] using hrev ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
private lemma pasteBackward_spec {E : Type*} [TopologicalSpace E] {T : ℝ} {n : ℕ}
    (P : TimePartition T n) {Ψ : Fin n → E → ℝ → E} (h_term : ∀ m u, Ψ m u (P.rightEnd m) = u)
    (h_cont : ∀ m u, ContinuousOn (Ψ m u) (Icc (P.leftEnd m) (P.rightEnd m))) (u_T : E) :
    ContinuousOn (P.pasteBackward Ψ u_T) (Icc 0 T) ∧ P.pasteBackward Ψ u_T T = u_T ∧
      ∀ m : Fin n, EqOn (P.pasteBackward Ψ u_T)
        (Ψ m (P.pasteBackward Ψ u_T (P.rightEnd m))) (Icc (P.leftEnd m) (P.rightEnd m)) := by
  let Φ_rev : Fin n → E → ℝ → E := fun j u τ ↦ Ψ j.rev u (T - τ)
  have h_init : ∀ j u, Φ_rev j u (P.reverse.leftEnd j) = u := fun j u ↦ by
    simp only [Φ_rev, reverse_leftEnd, sub_sub_cancel, h_term]
  have h_cont_rev : ∀ j u, ContinuousOn (Φ_rev j u)
      (Icc (P.reverse.leftEnd j) (P.reverse.rightEnd j)) := fun j u ↦
    (h_cont j.rev u).comp (continuousOn_const.sub continuousOn_id) fun τ hτ ↦ by
      rw [reverse_leftEnd, reverse_rightEnd] at hτ; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hlast : P.reverse.knot ⟨n, Nat.lt_succ_of_le le_rfl⟩ = T := P.reverse.knot_last
  refine ⟨(hlast ▸ continuousOn_pasteForwardAux P.reverse h_init h_cont_rev u_T n le_rfl).comp
      (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩),
    by simp [TimePartition.pasteBackward, pasteForwardAux_zero], fun m t ht ↦ ?_⟩
  have hτ : T - t ∈ Icc (P.reverse.leftEnd m.rev) (P.reverse.rightEnd m.rev) := by
    rw [reverse_leftEnd, reverse_rightEnd, Fin.rev_rev]
    exact ⟨sub_le_sub_left ht.2 T, sub_le_sub_left ht.1 T⟩
  simpa only [TimePartition.pasteBackward, Φ_rev, reverse_leftEnd, Fin.rev_rev, sub_sub_cancel]
    using pasteForwardAux_subinterval P.reverse h_init u_T n le_rfl m.rev m.rev.2 hτ
section CadlagExt
variable {Z : Type*} [NormedAddCommGroup Z]
/-- Canonical left limit of `z : ℝ → Z` at `b : ℝ`, defaulting to `0` when none exists. -/
noncomputable def cadlagLeftLimit (z : ℝ → Z) (b : ℝ) : Z :=
  @dite _ (∃ z_left : Z, Tendsto z (𝓝[<] b) (𝓝 z_left))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
/-- Left-limit extension of a càdlàg trajectory `z : ℝ → Z` to `[t_m, t_{m+1}]`. -/
noncomputable def cadlagSubintervalExtension {T : ℝ} {n : ℕ} (P : TimePartition T n) (m : Fin n)
    (z : ℝ → Z) : ℝ → Z := subintervalExtension P m z (cadlagLeftLimit z (P.rightEnd m))
private lemma tendsto_cadlagLeftLimit {z : ℝ → Z} {b : ℝ}
    (h : ∃ z_left : Z, Tendsto z (𝓝[<] b) (𝓝 z_left)) :
    Tendsto z (𝓝[<] b) (𝓝 (cadlagLeftLimit z b)) := by
  simpa only [cadlagLeftLimit, h, dite_true] using Classical.choose_spec h
private lemma cadlagSubintervalExtension_eq_on_Ico {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (m : Fin n) (z : ℝ → Z) {t : ℝ} (ht : t ∈ Ico (P.leftEnd m) (P.rightEnd m)) :
    cadlagSubintervalExtension P m z t = z t := Function.update_of_ne ht.2.ne _ z
private lemma continuousOn_cadlagSubintervalExtension [NormedSpace ℝ Z] {T : ℝ} {n : ℕ}
    {P : TimePartition T n} {z dz : ℝ → Z} (hz : IsScheduledConditionOn P z dz) (m : Fin n) :
    ContinuousOn (cadlagSubintervalExtension P m z) (Icc (P.leftEnd m) (P.rightEnd m)) :=
  continuousOn_subintervalExtension P m (hz.continuousOn_subinterval m)
    (tendsto_cadlagLeftLimit (hz.exists_leftLimit m))
end CadlagExt
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- Forward trajectory `x : ℝ → X` on `[0, T]` of `x'(t) = f_θ(x_t, z_t, t)`, `x(0) = x₀` across
`P` for a càdlàg schedule `z`, pasted from subinterval Picard–Lindelöf flows. -/
noncomputable def piecewiseScheduledForwardFlow {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (f_θ : X → Z → ℝ → X) (z : ℝ → Z) (x₀ : X) : ℝ → X :=
  P.pasteForwardAux (fun m x_m ↦ scheduledForwardFlow f_θ (cadlagSubintervalExtension P m z)
    (P.leftEnd m) (P.rightEnd m) (P.leftEnd m) x_m) x₀ n le_rfl
/-- Backward state adjoint trajectory `a_x : ℝ → (X →L[ℝ] ℝ)` on `[0, T]` solving `a_x(T) = dL`
and `a_x'(t) = -a_x(t) ∘L D_x f_θ(x_t, z_t, t)` across `P`, pasted backward from `T` to `0`. -/
noncomputable def piecewiseScheduledStateAdjoint {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (f_θ : X → Z → ℝ → X) (z : ℝ → Z) (x : ℝ → X) (dL : X →L[ℝ] ℝ) : ℝ → (X →L[ℝ] ℝ) :=
  P.pasteBackward (fun m a_next ↦ ODE.nonautFlow (fun s (a : X →L[ℝ] ℝ) ↦
    -a.comp (fderiv ℝ (fun u ↦ f_θ u (cadlagSubintervalExtension P m z s) s) (x s)))
    (P.leftEnd m) (P.rightEnd m) (P.rightEnd m) a_next) dL
/-- **Global Picard–Lindelöf existence, integral equation, and uniqueness of the forward flow
across `P` for càdlàg schedules**: `piecewiseScheduledForwardFlow P f_θ z x₀` is the unique
continuous trajectory on `[0, T]` solving `x(0) = x₀` and `x'(t) = f_θ(x_t, z_t, t)` on each
`(t_m, t_{m+1})`. -/
theorem existsUnique_piecewiseScheduledForwardFlow [CompleteSpace X] {T K : ℝ} {n : ℕ}
    (P : TimePartition T n) {f_θ : X → Z → ℝ → X} {z dz : ℝ → Z}
    (hz : IsScheduledConditionOn P z dz)
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ f_θ q.1 q.2.1 q.2.2))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ w : Z, ∀ u v : X, ‖f_θ u w t - f_θ v w t‖ ≤ K * ‖u - v‖)
    (x₀ : X) :
    let x := piecewiseScheduledForwardFlow P f_θ z x₀
    ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt x (f_θ (x t) (z t) t) (Ico (P.leftEnd m) (P.rightEnd m)) t) ∧
      (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m), HasDerivAt x (f_θ (x t) (z t) t) t) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, f_θ (x s) (z s) s) ∧
      ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 T) → γ 0 = x₀ →
        (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
          HasDerivAt γ (f_θ (γ t) (z t) t) t) → EqOn γ x (Icc 0 T) := by
  intro x
  let Φ : Fin n → X → ℝ → X := fun m x_m ↦ scheduledForwardFlow f_θ
    (cadlagSubintervalExtension P m z) (P.leftEnd m) (P.rightEnd m) (P.leftEnd m) x_m
  have h_init : ∀ m u, Φ m u (P.leftEnd m) = u := fun m u ↦
    scheduledForwardFlow_init _ _ ⟨le_rfl, P.leftEnd_le_rightEnd m⟩ u
  have hsub := fun (m : Fin n) (u : X) ↦ existsUnique_subinterval_scheduledForwardFlow P m hf_cont
    hf_lip (hz.continuousOn_subinterval m) (tendsto_cadlagLeftLimit (hz.exists_leftLimit m)) u
  have hlast : P.knot ⟨n, Nat.lt_succ_of_le le_rfl⟩ = T := P.knot_last
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    hlast ▸ continuousOn_pasteForwardAux P h_init (fun m u ↦ (hsub m u).1) x₀ n le_rfl
  have hx_zero : x 0 = x₀ := pasteForwardAux_zero P Φ x₀ n le_rfl
  have hx_sub : ∀ m : Fin n, EqOn x (Φ m (x (P.leftEnd m))) (Icc (P.leftEnd m) (P.rightEnd m)) :=
    fun m ↦ pasteForwardAux_subinterval P h_init x₀ n le_rfl m m.2
  have hx_Ico : ∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
      HasDerivWithinAt x (f_θ (x t) (z t) t) (Ico (P.leftEnd m) (P.rightEnd m)) t :=
    fun m t ht ↦ by
      have h_eq := hx_sub m (Ico_subset_Icc_self ht)
      have hd : HasDerivWithinAt (Φ m (x (P.leftEnd m)))
          (f_θ (Φ m (x (P.leftEnd m)) t) (z t) t) (Ico (P.leftEnd m) (P.rightEnd m)) t :=
        (hsub m (x (P.leftEnd m))).2.2.1 t ht
      rw [← h_eq] at hd; exact hd.congr (fun s hs ↦ hx_sub m (Ico_subset_Icc_self hs)) h_eq
  have hx_Ioo : ∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
      HasDerivAt x (f_θ (x t) (z t) t) t := fun m t ht ↦
    (hx_Ico m t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hx_int : ∀ (k : ℕ) (hk : k ≤ n), ∀ t ∈ Icc 0 (P.knot ⟨k, Nat.lt_succ_of_le hk⟩),
      IntervalIntegrable (fun s ↦ f_θ (x s) (z s) s) volume 0 t ∧
        x t = x₀ + ∫ s in 0..t, f_θ (x s) (z s) s := by
    intro k hk; induction k with
    | zero =>
      intro t ht; have ht0 : t = 0 := le_antisymm (P.knot_zero ▸ ht.2) ht.1
      exact ⟨ht0 ▸ IntervalIntegrable.refl, by simp [ht0, hx_zero]⟩
    | succ k ih =>
      intro t ht; have hk' := Nat.le_of_succ_le hk; let m : Fin n := ⟨k, hk⟩
      by_cases hle : t ≤ P.leftEnd m
      · exact ih hk' t ⟨ht.1, hle⟩
      · have ht_sub : t ∈ Icc (P.leftEnd m) (P.rightEnd m) := ⟨(not_le.mp hle).le, ht.2⟩
        obtain ⟨hint₀, heq₀⟩ := ih hk' (P.leftEnd m) ⟨(P.knot_mem_Icc m.castSucc).1, le_rfl⟩
        have hint_sub : IntervalIntegrable (fun s ↦ f_θ (x s) (z s) s) volume (P.leftEnd m) t :=
          intervalIntegrable_of_eqOn_Ico ht_sub.1 ((hf_cont.comp_continuousOn
            ((hx_cont.mono (P.Icc_subinterval_subset m)).prodMk
              ((continuousOn_cadlagSubintervalExtension hz m).prodMk continuousOn_id))).mono
            (Icc_subset_Icc_right ht_sub.2)) fun s hs ↦ by
              simp only [Function.comp_apply, id_eq,
                cadlagSubintervalExtension_eq_on_Ico P m z ⟨hs.1, hs.2.trans_le ht_sub.2⟩]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht_sub.1
          (hx_cont.mono ((Icc_subset_Icc_right ht_sub.2).trans (P.Icc_subinterval_subset m)))
          (fun s hs ↦ (hx_Ioo m s ⟨hs.1, hs.2.trans_le ht_sub.2⟩).hasDerivWithinAt) hint_sub
        refine ⟨hint₀.trans hint_sub, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hint₀ hint_sub, hftc, ← add_assoc,
          ← heq₀, add_sub_cancel]
  exact ⟨hx_cont, hx_zero, hx_Ico, hx_Ioo, fun t ht ↦ (hx_int n le_rfl t (hlast.symm ▸ ht)).2,
    fun γ hγ_cont hγ0 hγ_deriv ↦ eqOn_of_zero_and_subintervals P (hγ0.trans hx_zero.symm)
      fun m hm ↦ ((hsub m (x (P.leftEnd m))).2.2.2 γ (hγ_cont.mono (P.Icc_subinterval_subset m))
        hm (hγ_deriv m)).trans (hx_sub m).symm⟩
/-- **Global Picard–Lindelöf existence and uniqueness of the backward state adjoint `a_x` across
`P` for càdlàg schedules**: `piecewiseScheduledStateAdjoint P f_θ z x dL` is the unique continuous
trajectory on `[0, T]` with `a_x(T) = dL` solving `a_x'(t) = -a_x(t) ∘L D_x f_θ(x_t, z_t, t)`. -/
theorem existsUnique_piecewiseScheduledStateAdjoint {T : ℝ} {n : ℕ} (P : TimePartition T n)
    {f_θ : X → Z → ℝ → X} {z dz : ℝ → Z} {x : ℝ → X} (hz : IsScheduledConditionOn P z dz)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hf_diff_x : ∀ u w t, t ∈ Icc 0 T → DifferentiableAt ℝ (fun u' ↦ f_θ u' w t) u)
    (hf_fderiv_x_cont : Continuous fun q : X × Z × ℝ ↦ fderiv ℝ (fun u' ↦ f_θ u' q.2.1 q.2.2) q.1)
    (dL : X →L[ℝ] ℝ) :
    let Jx : ℝ → (X →L[ℝ] X) := fun t ↦ fderiv ℝ (fun u' ↦ f_θ u' (z t) t) (x t)
    let a_x := piecewiseScheduledStateAdjoint P f_θ z x dL
    ContinuousOn a_x (Icc 0 T) ∧ a_x T = dL ∧
      (∀ t ∈ Icc 0 T, HasFDerivAt (fun u' ↦ f_θ u' (z t) t) (Jx t) (x t)) ∧
      (∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Ico (P.leftEnd m) (P.rightEnd m)) t) ∧
      (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
        HasDerivAt a_x (-(a_x t).comp (Jx t)) t) ∧
      ∀ b : ℝ → (X →L[ℝ] ℝ), ContinuousOn b (Icc 0 T) → b T = dL →
        (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
          HasDerivAt b (-(b t).comp (Jx t)) t) → EqOn b a_x (Icc 0 T) := by
  intro Jx a_x
  let Jx_ext : Fin n → ℝ → (X →L[ℝ] X) := fun m s ↦
    fderiv ℝ (fun u' ↦ f_θ u' (cadlagSubintervalExtension P m z s) s) (x s)
  let Ψ : Fin n → (X →L[ℝ] ℝ) → ℝ → (X →L[ℝ] ℝ) := fun m a_next ↦
    ODE.nonautFlow (fun s (a : X →L[ℝ] ℝ) ↦ -a.comp (Jx_ext m s))
      (P.leftEnd m) (P.rightEnd m) (P.rightEnd m) a_next
  have h_term : ∀ m u, Ψ m u (P.rightEnd m) = u := fun m u ↦
    ODE.nonautFlow_init _ ⟨P.leftEnd_le_rightEnd m, le_rfl⟩ u
  have hJx_ext_cont : ∀ m : Fin n, ContinuousOn (Jx_ext m) (Icc (P.leftEnd m) (P.rightEnd m)) :=
    fun m ↦ hf_fderiv_x_cont.comp_continuousOn ((hx_cont.mono (P.Icc_subinterval_subset m)).prodMk
      ((continuousOn_cadlagSubintervalExtension hz m).prodMk continuousOn_id))
  have hΨ_spec : ∀ (m : Fin n) (u : X →L[ℝ] ℝ),
      ContinuousOn (Ψ m u) (Icc (P.leftEnd m) (P.rightEnd m)) ∧
        (∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
          HasDerivWithinAt (Ψ m u) (-(Ψ m u t).comp (Jx t))
            (Ico (P.leftEnd m) (P.rightEnd m)) t) ∧
        ∀ b : ℝ → (X →L[ℝ] ℝ), ContinuousOn b (Icc (P.leftEnd m) (P.rightEnd m)) →
          b (P.rightEnd m) = u →
          (∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m), HasDerivAt b (-(b t).comp (Jx t)) t) →
          EqOn b (Ψ m u) (Icc (P.leftEnd m) (P.rightEnd m)) := fun m u ↦ by
    obtain ⟨L_m, _, hL_m⟩ := exists_pos_norm_bound_of_continuousOn_Icc (hJx_ext_cont m)
    let S : Set (ℝ × (X →L[ℝ] ℝ)) := Icc (P.leftEnd m) (P.rightEnd m) ×ˢ univ
    have hF_cont : ContinuousOn (uncurry fun s (a : X →L[ℝ] ℝ) ↦ -a.comp (Jx_ext m s)) S :=
      ((ContinuousLinearMap.compL ℝ X X ℝ).continuous₂.comp_continuousOn (continuousOn_snd.prodMk
        ((hJx_ext_cont m).comp continuousOn_fst fun p (hp : p ∈ S) ↦ hp.1))).neg
    have hF_lip : ∀ s ∈ Icc (P.leftEnd m) (P.rightEnd m), ∀ a₁ a₂ : X →L[ℝ] ℝ,
        ‖(-a₁.comp (Jx_ext m s)) - (-a₂.comp (Jx_ext m s))‖ ≤ L_m * ‖a₁ - a₂‖ :=
      fun s hs ↦ norm_stateVJP_sub_le (hL_m s hs)
    have ht_end : P.rightEnd m ∈ Icc (P.leftEnd m) (P.rightEnd m) :=
      ⟨P.leftEnd_le_rightEnd m, le_rfl⟩
    have hJ_eq : ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m), Jx_ext m t = Jx t := fun t ht ↦ by
      simp only [Jx_ext, Jx, cadlagSubintervalExtension_eq_on_Ico P m z ht]
    refine ⟨ODE.continuousOn_nonautFlow ht_end hF_cont hF_lip u, fun t ht ↦ ?_,
      fun b hb_cont hb_T hb_deriv ↦
        ODE.eq_nonautFlow_of_hasDerivAt ht_end hF_cont hF_lip hb_cont hb_T fun t ht ↦ ?_⟩
    · have hd := (ODE.hasDerivWithinAt_nonautFlow ht_end hF_cont hF_lip u
        (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self
      rwa [hJ_eq t ht] at hd
    · rw [hJ_eq t (Ioo_subset_Ico_self ht)]; exact hb_deriv t ht
  obtain ⟨ha_cont, ha_T, ha_sub⟩ := pasteBackward_spec P h_term (fun m u ↦ (hΨ_spec m u).1) dL
  have ha_sub' : ∀ m : Fin n,
      EqOn a_x (Ψ m (a_x (P.rightEnd m))) (Icc (P.leftEnd m) (P.rightEnd m)) := ha_sub
  have ha_Ico : ∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
      HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Ico (P.leftEnd m) (P.rightEnd m)) t :=
    fun m t ht ↦ by
      have h_eq := ha_sub' m (Ico_subset_Icc_self ht)
      have hd := (hΨ_spec m (a_x (P.rightEnd m))).2.1 t ht; rw [← h_eq] at hd
      exact hd.congr (fun s hs ↦ ha_sub' m (Ico_subset_Icc_self hs)) h_eq
  exact ⟨ha_cont, ha_T, fun t ht ↦ (hf_diff_x (x t) (z t) t ht).hasFDerivAt, ha_Ico,
    fun m t ht ↦ (ha_Ico m t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2),
    fun b hb_cont hb_T hb_deriv ↦ eqOn_of_terminal_and_subintervals P (hb_T.trans ha_T.symm)
      fun m hm ↦ ((hΨ_spec m (a_x (P.rightEnd m))).2.2 b
        (hb_cont.mono (P.Icc_subinterval_subset m)) hm (hb_deriv m)).trans (ha_sub' m).symm⟩
private lemma hasFDerivAt_prod_of_partial {g : X → Z → X} {x₀ : X} {z₀ : Z}
    (hx : ∀ u w, DifferentiableAt ℝ (fun u' ↦ g u' w) u)
    (hx_cont : ContinuousAt (fun p : X × Z ↦ fderiv ℝ (fun u' ↦ g u' p.2) p.1) (x₀, z₀))
    (hz : DifferentiableAt ℝ (fun w' ↦ g x₀ w') z₀) :
    HasFDerivAt (fun q : X × Z ↦ g q.1 q.2)
      ((fderiv ℝ (fun u' ↦ g u' z₀) x₀).comp (ContinuousLinearMap.fst ℝ X Z) +
        (fderiv ℝ (fun w' ↦ g x₀ w') z₀).comp (ContinuousLinearMap.snd ℝ X Z)) (x₀, z₀) := by
  set Jx := fderiv ℝ (fun u' ↦ g u' z₀) x₀
  have h_snd : HasFDerivAt (fun q : X × Z ↦ g x₀ q.2)
      ((fderiv ℝ (fun w' ↦ g x₀ w') z₀).comp (ContinuousLinearMap.snd ℝ X Z)) (x₀, z₀) :=
    hz.hasFDerivAt.comp (x₀, z₀) (ContinuousLinearMap.snd ℝ X Z).hasFDerivAt
  have h_fst : HasFDerivAt (fun q : X × Z ↦ g q.1 q.2 - g x₀ q.2)
      (Jx.comp (ContinuousLinearMap.fst ℝ X Z)) (x₀, z₀) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hx_cont c hc
    filter_upwards [Metric.ball_mem_nhds (x₀, z₀) hδ] with q hq
    have hq_dist : max (dist q.1 x₀) (dist q.2 z₀) < δ := by simpa [Prod.dist_eq] using hq
    have hbound := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := fun u' ↦ g u' q.2) (φ := Jx) (C := c) (fun u' _ ↦ hx u' q.2)
      (fun u' hu' ↦ by
        have huq : dist (u', q.2) (x₀, z₀) < δ := by
          rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hu') ((le_max_right _ _).trans_lt hq_dist)
        simpa only [dist_eq_norm] using (hball huq).le)
      (mem_ball_self hδ) (mem_ball.mpr ((le_max_left _ _).trans_lt hq_dist))
    have hproj : ‖q.1 - x₀‖ ≤ ‖q - (x₀, z₀)‖ := le_max_left ‖q.1 - x₀‖ ‖q.2 - z₀‖
    simpa [sub_zero, ContinuousLinearMap.comp_apply] using
      hbound.trans (mul_le_mul_of_nonneg_left hproj hc.le)
  exact (h_fst.add h_snd).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (sub_add_cancel (g q.1 q.2) (g x₀ q.2)).symm)
/-- **Scheduled Conditional Information Adjoint Theorem for Piecewise-Càdlàg Schedules
(Theorem 2.2, zero-callback formulation)**: constructs `(x, a_x, a_z)` directly from
`(P, f_θ, z, x₀, L)` across `P` without assuming continuity of `z` at interior knots. -/
theorem piecewiseScheduledCondition_main [CompleteSpace X] {T K : ℝ} {n : ℕ}
    (P : TimePartition T n) {f_θ : X → Z → ℝ → X} {z dz : ℝ → Z}
    (hz : IsScheduledConditionOn P z dz)
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ f_θ q.1 q.2.1 q.2.2))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ w : Z, ∀ u v : X, ‖f_θ u w t - f_θ v w t‖ ≤ K * ‖u - v‖)
    (hf_diff_x : ∀ u w t, t ∈ Icc 0 T → DifferentiableAt ℝ (fun u' ↦ f_θ u' w t) u)
    (hf_fderiv_x_cont : Continuous fun q : X × Z × ℝ ↦ fderiv ℝ (fun u' ↦ f_θ u' q.2.1 q.2.2) q.1)
    (hf_diff_z : ∀ u w t, t ∈ Icc 0 T → DifferentiableAt ℝ (fun w' ↦ f_θ u w' t) w)
    (hf_fderiv_z_cont : Continuous fun q : X × Z × ℝ ↦ fderiv ℝ (fun w' ↦ f_θ q.1 w' q.2.2) q.2.1)
    (x₀ : X) {L : X → ℝ}
    (hL_diff : DifferentiableAt ℝ L (piecewiseScheduledForwardFlow P f_θ z x₀ T)) :
    let x := piecewiseScheduledForwardFlow P f_θ z x₀
    let Jx : ℝ → (X →L[ℝ] X) := fun t ↦ fderiv ℝ (fun u' ↦ f_θ u' (z t) t) (x t)
    let Jz : ℝ → (Z →L[ℝ] X) := fun t ↦ fderiv ℝ (fun w' ↦ f_θ (x t) w' t) (z t)
    let a_x := piecewiseScheduledStateAdjoint P f_θ z x (fderiv ℝ L (x T))
    let a_z := scheduledConditionAdjoint a_x Jz T
    (ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt x (f_θ (x t) (z t) t) (Ico (P.leftEnd m) (P.rightEnd m)) t) ∧
      (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m), HasDerivAt x (f_θ (x t) (z t) t) t) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, f_θ (x s) (z s) s) ∧
      ∀ γ : ℝ → X, ContinuousOn γ (Icc 0 T) → γ 0 = x₀ →
        (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
          HasDerivAt γ (f_θ (γ t) (z t) t) t) → EqOn γ x (Icc 0 T)) ∧
    ((∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt (fun s ↦ (x s, z s))
          (augmentedScheduledField f_θ dz t (x t, z t)) (Ici t) t) ∧
      ∀ t ∈ Icc 0 T, HasFDerivAt (augmentedScheduledField f_θ dz t)
        (augmentedScheduledJacobian (Jx t) (Jz t)) (x t, z t)) ∧
    (ContinuousOn a_x (Icc 0 T) ∧ a_x T = fderiv ℝ L (x T) ∧ HasFDerivAt L (a_x T) (x T) ∧
      (∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Ico (P.leftEnd m) (P.rightEnd m)) t) ∧
      (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
        HasDerivAt a_x (-(a_x t).comp (Jx t)) t) ∧
      ∀ b : ℝ → (X →L[ℝ] ℝ), ContinuousOn b (Icc 0 T) → b T = fderiv ℝ L (x T) →
        (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
          HasDerivAt b (-(b t).comp (Jx t)) t) → EqOn b a_x (Icc 0 T)) ∧
    (ContinuousOn a_z (Icc 0 T) ∧ a_z T = 0 ∧
      (∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
        HasDerivWithinAt a_z (-(a_x t).comp (Jz t)) (Ici t) t) ∧
      (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
        HasDerivAt a_z (-(a_x t).comp (Jz t)) t) ∧
      ∀ b : ℝ → (Z →L[ℝ] ℝ), ContinuousOn b (Icc 0 T) → b T = 0 →
        (∀ m : Fin n, ∀ t ∈ Ioo (P.leftEnd m) (P.rightEnd m),
          HasDerivAt b (-(a_x t).comp (Jz t)) t) → EqOn b a_z (Icc 0 T)) := by
  intro x Jx Jz a_x a_z
  have hfwd := existsUnique_piecewiseScheduledForwardFlow P hz hf_cont hf_lip x₀
  have hstate := existsUnique_piecewiseScheduledStateAdjoint P hz hfwd.1 hf_diff_x
    hf_fderiv_x_cont (fderiv ℝ L (x T))
  have haT : a_x T = fderiv ℝ L (x T) := hstate.2.1
  have haug_deriv : ∀ m : Fin n, ∀ t ∈ Ico (P.leftEnd m) (P.rightEnd m),
      HasDerivWithinAt (fun s ↦ (x s, z s))
        (augmentedScheduledField f_θ dz t (x t, z t)) (Ici t) t := fun m t ht ↦
    ((hfwd.2.2.1 m t ht).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
      fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2⟩)).prodMk
      (hz.hasRightDeriv t (P.Ico_subinterval_subset m ht))
  have haug_fderiv : ∀ t ∈ Icc 0 T, HasFDerivAt (augmentedScheduledField f_θ dz t)
      (augmentedScheduledJacobian (Jx t) (Jz t)) (x t, z t) := fun t ht ↦
    hasFDerivAt_augmentedScheduledField_block dz
      (hasFDerivAt_prod_of_partial (fun u w ↦ hf_diff_x u w t ht)
        ((hf_fderiv_x_cont.comp (continuous_fst.prodMk
          (continuous_snd.prodMk (continuous_const (y := t))))).continuousAt)
        (hf_diff_z (x t) (z t) t ht))
  have hsub_Jz_ext : ∀ m : Fin n, ContinuousOn (fun s ↦ (a_x s).comp
      (fderiv ℝ (fun w' ↦ f_θ (x s) w' s) (cadlagSubintervalExtension P m z s)))
      (Icc (P.leftEnd m) (P.rightEnd m)) := fun m ↦
    (ContinuousLinearMap.compL ℝ Z X ℝ).continuous₂.comp_continuousOn
      ((hstate.1.mono (P.Icc_subinterval_subset m)).prodMk (hf_fderiv_z_cont.comp_continuousOn
        ((hfwd.1.mono (P.Icc_subinterval_subset m)).prodMk
          ((continuousOn_cadlagSubintervalExtension hz m).prodMk continuousOn_id))))
  have hsub_Jz_cont : ∀ m : Fin n,
      ContinuousOn (fun s ↦ (a_x s).comp (Jz s)) (Ico (P.leftEnd m) (P.rightEnd m)) :=
    fun m ↦ ((hsub_Jz_ext m).mono Ico_subset_Icc_self).congr fun s hs ↦ by
      simp only [Jz, cadlagSubintervalExtension_eq_on_Ico P m z hs]
  have hint_all : IntervalIntegrable (fun s ↦ (a_x s).comp (Jz s)) volume 0 T :=
    intervalIntegrable_of_cadlag_subintervals P hsub_Jz_ext fun m s hs ↦ by
      simp only [Jz, cadlagSubintervalExtension_eq_on_Ico P m z hs]
  have hadj_z := existsUnique_piecewise_scheduledConditionAdjoint P hint_all hsub_Jz_cont
  exact ⟨hfwd, ⟨haug_deriv, haug_fderiv⟩,
    ⟨hstate.1, haT, haT.symm ▸ hL_diff.hasFDerivAt, hstate.2.2.2.1, hstate.2.2.2.2.1,
      hstate.2.2.2.2.2⟩,
    ⟨hadj_z.1, hadj_z.2.1, hadj_z.2.2.1, hadj_z.2.2.2.1,
      fun b hb_cont hb_T hb_deriv ↦ eqOn_of_terminal_and_subintervals P
        (hb_T.trans hadj_z.2.1.symm) fun m hm ↦ hadj_z.2.2.2.2 m b a_z
          (hb_cont.mono (P.Icc_subinterval_subset m)) (hadj_z.1.mono (P.Icc_subinterval_subset m))
          hm fun s hs ↦ ⟨hb_deriv m s hs, hadj_z.2.2.2.1 m s hs⟩⟩⟩
end PiecewiseCadlagMainTheorem

/-! ### 6. Discrete Conditional Time Series Interpolation and Neural CDE Reduction -/

section InterpolationAndNeuralCDE
variable {X Z : Type*}
/-- A trajectory `z : ℝ → Z` interpolates `obs` at the knots of `P` if `z(t_i) = obs(i)`. -/
@[expose] def InterpolatesAtKnots {T : ℝ} {n : ℕ} (P : TimePartition T n) (obs : Fin (n + 1) → Z)
    (z : ℝ → Z) : Prop := ∀ i : Fin (n + 1), z (P.knot i) = obs i
/-- Defining equivalence for `InterpolatesAtKnots`. -/
@[grind =] theorem interpolatesAtKnots_iff {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (obs : Fin (n + 1) → Z) (z : ℝ → Z) :
    InterpolatesAtKnots P obs z ↔ ∀ i : Fin (n + 1), z (P.knot i) = obs i := Iff.rfl
/-- The augmented control path `s ↦ (z(s), s) ∈ Z × ℝ` driving the neural CDE representation. -/
@[expose] def augmentedControlPath (z : ℝ → Z) (s : ℝ) : Z × ℝ := (z s, s)
/-- Defining equality for `augmentedControlPath`. -/
@[grind =] theorem augmentedControlPath_apply (z : ℝ → Z) (s : ℝ) :
    augmentedControlPath z s = (z s, s) := rfl
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- Any `C^1` knot-interpolating extension `z : ℝ → Z` of `obs` satisfies
`InterpolatesAtKnots P obs z` and `IsScheduledConditionOn P z dz`. -/
theorem IsScheduledConditionOn.of_interpolating_c1 {T : ℝ} {n : ℕ} (P : TimePartition T n)
    (obs : Fin (n + 1) → Z) {z dz : ℝ → Z} (h_interp : ∀ i : Fin (n + 1), z (P.knot i) = obs i)
    (h_deriv : ∀ t ∈ Icc 0 T, HasDerivAt z (dz t) t) :
    InterpolatesAtKnots P obs z ∧ IsScheduledConditionOn P z dz :=
  ⟨h_interp, IsScheduledConditionOn.of_hasDerivAt P h_deriv⟩
/-- Linear knot interpolant on `[0, T]` for two endpoint observations `obs : Fin 2 → Z`. -/
noncomputable def singleLinearKnotInterpolant (T : ℝ) (obs : Fin 2 → Z) (t : ℝ) : Z :=
  obs 0 + (t / T) • (obs 1 - obs 0)
/-- The linear knot interpolant `singleLinearKnotInterpolant T obs` satisfies
`InterpolatesAtKnots (TimePartition.single hT) obs` and `IsScheduledConditionOn`. -/
theorem singleLinearKnotInterpolant_spec {T : ℝ} (hT : 0 < T) (obs : Fin 2 → Z) :
    InterpolatesAtKnots (TimePartition.single hT) obs (singleLinearKnotInterpolant T obs) ∧
      IsScheduledConditionOn (TimePartition.single hT) (singleLinearKnotInterpolant T obs)
        (fun _ ↦ T⁻¹ • (obs 1 - obs 0)) := by
  refine ⟨fun i ↦ ?_, IsScheduledConditionOn.of_hasDerivAt (TimePartition.single hT) fun t _ ↦ ?_⟩
  · fin_cases i
    · simp [TimePartition.single, singleLinearKnotInterpolant]
    · simp [TimePartition.single, singleLinearKnotInterpolant, div_self hT.ne']
  · unfold singleLinearKnotInterpolant; simpa only [one_div, id_eq] using
      (((hasDerivAt_id t).div_const T).smul_const (obs 1 - obs 0)).const_add (obs 0)
/-- **Gradient sensitivity with respect to a spline/basis knot coefficient**: a perturbation
`δz(t) = φ(t) • v` induces terminal-loss derivative `∫ t in 0..T, φ(t) * a_x(t)(Jz(t) v)`. -/
theorem knotBasisPerturbation_sensitivity {L : X → ℝ} {dL : X →L[ℝ] ℝ} {x : ℝ → ℝ → X}
    {δx : ℝ → X} {a_x : ℝ → (X →L[ℝ] ℝ)} {Jx : ℝ → (X →L[ℝ] X)} {Jz : ℝ → (Z →L[ℝ] X)}
    {φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (v : Z) (hL : HasFDerivAt L dL (x 0 T))
    (hxT : HasDerivAt (fun ε ↦ x ε T) (δx T) 0) (hδx0 : δx 0 = 0) (ha_xT : a_x T = dL)
    (ha_x_cont : ContinuousOn a_x (Icc 0 T)) (hδx_cont : ContinuousOn δx (Icc 0 T))
    (hJz_cont : ContinuousOn Jz (Icc 0 T)) (hφ_cont : ContinuousOn φ (Icc 0 T))
    (ha_x_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt a_x (-(a_x t).comp (Jx t)) (Icc 0 T) t)
    (hδx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt δx (Jx t (δx t) + Jz t (φ t • v)) (Icc 0 T) t) :
    HasDerivAt (fun ε ↦ L (x ε T)) (∫ t in 0..T, φ t * a_x t (Jz t v)) 0 := by
  have hprod_cont : ContinuousOn (fun t ↦ a_x t (Jz t (φ t • v))) (Icc 0 T) :=
    (hφ_cont.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ Z X ℝ).continuous₂.comp_continuousOn
        (ha_x_cont.prodMk hJz_cont)))).congr fun t _ ↦ by simp [map_smul, smul_eq_mul]
  convert scheduledConditionAdjoint_sensitivity_traj (δz := fun t ↦ φ t • v)
    hT hL hxT hδx0 ha_xT ha_x_cont hδx_cont hprod_cont ha_x_deriv hδx_deriv using 1
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [map_smul, smul_eq_mul]
/-- Derivative `(dz(s), 1)` of `augmentedControlPath z` at `s`. -/
theorem hasDerivAt_augmentedControlPath {z : ℝ → Z} {dz_s : Z} {s : ℝ}
    (hz : HasDerivAt z dz_s s) :
    HasDerivAt (augmentedControlPath z) (dz_s, 1) s := hz.prodMk (hasDerivAt_id s)
/-- Right derivative `(dz(s), 1)` of `augmentedControlPath z` at `s`. -/
theorem hasDerivWithinAt_augmentedControlPath {z : ℝ → Z} {dz_s : Z} {s : ℝ}
    (hz : HasDerivWithinAt z dz_s (Ici s) s) :
    HasDerivWithinAt (augmentedControlPath z) (dz_s, 1) (Ici s) s :=
  hz.prodMk (hasDerivWithinAt_id s (Ici s))
/-- Neural CDE driver `F_θ(x, (z, s)) : (Z × ℝ) →L[ℝ] X`, `(dz, ds) ↦ ds • h_θ(x, z, s)`. -/
@[expose] def neuralCDEDriver (h_θ : X → Z → ℝ → X) (x : X) (p : Z × ℝ) : (Z × ℝ) →L[ℝ] X :=
  (ContinuousLinearMap.snd ℝ Z ℝ).smulRight (h_θ x p.1 p.2)
/-- Evaluation of `neuralCDEDriver h_θ x (z, s)` on `(v, dt) : Z × ℝ`. -/
@[simp, grind =] theorem neuralCDEDriver_apply (h_θ : X → Z → ℝ → X) (x : X) (p w : Z × ℝ) :
    neuralCDEDriver h_θ x p w = w.2 • h_θ x p.1 p.2 := rfl
/-- Along `(dz(s), 1)`, `neuralCDEDriver` reduces to `h_θ (x s) (z s) s`. -/
@[grind =] theorem neuralCDEDriver_apply_deriv (h_θ : X → Z → ℝ → X) (x : X) (z : ℝ → Z)
    (dz_s : Z) (s : ℝ) :
    neuralCDEDriver h_θ x (augmentedControlPath z s) (dz_s, (1 : ℝ)) = h_θ x (z s) s := by
  simp [neuralCDEDriver, augmentedControlPath]
/-- Along `augmentedControlPath z`, the Riemann–Stieltjes sum of `neuralCDEDriver h_θ` over
any subdivision `P` and tags `ξ` equals the Riemann sum of `(id : ℝ →L[ℝ] ℝ).smulRight (h_θ ...)`
against `id`. -/
theorem riemannStieltjesSum_neuralCDEDriver_eq (h_θ : X → Z → ℝ → X) (x : ℝ → X) (z : ℝ → Z)
    {t : ℝ} (P : IntervalSubdivision 0 t) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
      (augmentedControlPath z) P ξ =
      riemannStieltjesSum
        (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (h_θ (x s) (z s) s)) id P ξ := by
  change ∑ i : Fin P.n,
      (neuralCDEDriver h_θ (x (ξ i)) (augmentedControlPath z (ξ i)))
        (augmentedControlPath z (P.pts i.succ) - augmentedControlPath z (P.pts i.castSucc)) =
    ∑ i : Fin P.n,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (h_θ (x (ξ i)) (z (ξ i)) (ξ i)))
        (id (P.pts i.succ) - id (P.pts i.castSucc))
  simp only [neuralCDEDriver_apply, augmentedControlPath_apply, Prod.snd_sub,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, id_eq]
/-- For a `C^1` conditional schedule `z` with continuous derivative `dz` on `[0, t]` (`0 ≤ t`),
continuous `h_θ`, and continuous `x` on `[0, t]`, `neuralCDEDriver h_θ` admits Riemann–Stieltjes
integral `∫ s in 0..t, h_θ (x s) (z s) s` against `augmentedControlPath z`. -/
theorem scheduledODE_hasRiemannStieltjesIntegral_of_c1 [CompleteSpace X]
    {h_θ : X → Z → ℝ → X} {x : ℝ → X} {z dz : ℝ → Z} {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ h_θ q.1 q.2.1 q.2.2))
    (hx_cont : ContinuousOn x (Icc 0 t)) (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (dz s) s)
    (hdz_cont : ContinuousOn dz (Icc 0 t)) :
    HasRiemannStieltjesIntegral
      (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
      (augmentedControlPath z) 0 t (∫ s in 0..t, h_θ (x s) (z s) s) := by
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn
      (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s)) (Icc 0 t) :=
    (ContinuousLinearMap.smulRightL ℝ (Z × ℝ) X
      (ContinuousLinearMap.snd ℝ Z ℝ)).continuous.comp_continuousOn
      (hf_cont.comp_continuousOn (hx_cont.prodMk (hz_cont.prodMk continuousOn_id)))
  simpa only [neuralCDEDriver_apply_deriv] using hasRiemannStieltjesIntegral_of_hasDerivAt ht
    hF_cont (fun s hs ↦ hasDerivAt_augmentedControlPath (hz_deriv s hs))
    (hdz_cont.prodMk continuousOn_const)
private lemma exists_mem_Ico_of_lt {T : ℝ} {n : ℕ} (P : TimePartition T n) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T) : ∃ m : Fin n, s ∈ Ico (P.leftEnd m) (P.rightEnd m) := by
  suffices ∀ (k : ℕ) (hk : k ≤ n), s ∈ Ico 0 (P.knot ⟨k, Nat.lt_succ_of_le hk⟩) →
      ∃ m : Fin n, s ∈ Ico (P.leftEnd m) (P.rightEnd m) from
    this n le_rfl ⟨hs0, ((Fin.ext rfl : (⟨n, _⟩ : Fin (n + 1)) = Fin.last n) ▸
      P.knot_last).symm ▸ hsT⟩
  intro k hk; induction k with
  | zero => intro hs; exfalso; linarith [hs.1, (P.knot_zero : P.knot ⟨0, _⟩ = 0) ▸ hs.2]
  | succ k ih =>
    intro hs; by_cases hlt : s < P.leftEnd ⟨k, hk⟩
    · exact ih (Nat.le_of_succ_le hk) ⟨hs.1, hlt⟩
    · exact ⟨⟨k, hk⟩, not_lt.mp hlt, hs.2⟩
/-- For any piecewise-continuous càdlàg scheduled condition `z` on `P_sched`, continuous `h_θ`,
continuous `x` on `[0, T]`, and `t ∈ [0, T]`, `s ↦ h_θ (x s) (z s) s` is interval-integrable on
`[0, t]` and `neuralCDEDriver h_θ` admits Riemann–Stieltjes integral
`∫ s in 0..t, h_θ (x s) (z s) s` against `augmentedControlPath z`. -/
theorem scheduledODE_hasRiemannStieltjesIntegral_of_scheduledCondition [CompleteSpace X]
    {T : ℝ} {n : ℕ} (P_sched : TimePartition T n) {h_θ : X → Z → ℝ → X} {x : ℝ → X}
    {z dz : ℝ → Z} {t : ℝ} (ht : t ∈ Icc 0 T) (hz : IsScheduledConditionOn P_sched z dz)
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ h_θ q.1 q.2.1 q.2.2))
    (hx_cont : ContinuousOn x (Icc 0 T)) :
    IntervalIntegrable (fun s ↦ h_θ (x s) (z s) s) volume 0 t ∧
      HasRiemannStieltjesIntegral
        (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
        (augmentedControlPath z) 0 t (∫ s in 0..t, h_θ (x s) (z s) s) := by
  classical
  let g : ℝ → X := fun s ↦ h_θ (x s) (z s) s
  let g_ext : Fin n → ℝ → X := fun m s ↦ h_θ (x s) (cadlagSubintervalExtension P_sched m z s) s
  have hg_ext_cont : ∀ m : Fin n,
      ContinuousOn (g_ext m) (Icc (P_sched.leftEnd m) (P_sched.rightEnd m)) := fun m ↦
    hf_cont.comp_continuousOn ((hx_cont.mono (P_sched.Icc_subinterval_subset m)).prodMk
      ((continuousOn_cadlagSubintervalExtension hz m).prodMk continuousOn_id))
  choose C hC using fun m : Fin n ↦ isCompact_Icc.exists_bound_of_continuousOn (hg_ext_cont m)
  let M : ℝ := (∑ m : Fin n, max (C m) 0) + ‖g T‖
  have hg_bdd : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ M := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun m _ ↦ le_max_right (C m) 0) le_rfl
    · obtain ⟨m, hm⟩ := exists_mem_Ico_of_lt P_sched hs.1 hlt
      rw [show g s = g_ext m s by
        simp [g, g_ext, cadlagSubintervalExtension_eq_on_Ico P_sched m z hm]]
      exact ((hC m s (Ico_subset_Icc_self hm)).trans (le_max_left (C m) 0)).trans
        ((Finset.single_le_sum (fun m' _ ↦ le_max_right (C m') 0) (Finset.mem_univ m)).trans
          (le_add_of_nonneg_right (norm_nonneg (g T))))
  have hint_t : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_of_cadlag_subintervals P_sched hg_ext_cont fun m s hs ↦ by
      simp only [g, g_ext, cadlagSubintervalExtension_eq_on_Ico P_sched m z hs]).mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc ⟨le_rfl, P_sched.nonneg_T⟩) (Icc_subset_uIcc ht))
  let S : Finset ℝ := Finset.univ.image P_sched.knot
  have hmem (i : Fin (n + 1)) : P_sched.knot i ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hg_cont_off_S : ∀ s ∈ Icc 0 t \ (S : Set ℝ), ContinuousWithinAt g (Icc 0 t) s := by
    intro s ⟨hs_Icc, hs_not_S⟩
    have hs_lt_T : s < T := lt_of_le_of_ne (hs_Icc.2.trans ht.2)
      fun h ↦ hs_not_S (h ▸ P_sched.knot_last ▸ hmem (Fin.last n))
    obtain ⟨m, hm⟩ := exists_mem_Ico_of_lt P_sched hs_Icc.1 hs_lt_T
    have hz_at : ContinuousAt z s := (hz.continuousOn_subinterval m).continuousAt
      (Ico_mem_nhds (lt_of_le_of_ne hm.1 fun h ↦ hs_not_S (h.symm ▸ hmem m.castSucc)) hm.2)
    exact hf_cont.continuousAt.comp_continuousWithinAt
      (((hx_cont.mono (Icc_subset_Icc_right ht.2)) s hs_Icc).prodMk
        (hz_at.continuousWithinAt.prodMk continuousWithinAt_id))
  have hrs_id := hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont ht.1
    ⟨M, fun s hs ↦ hg_bdd s (Icc_subset_Icc_right ht.2 hs)⟩ hg_cont_off_S hint_t
  exact ⟨hint_t, hrs_id.congr_sum fun P ξ _ ↦
    (riemannStieltjesSum_neuralCDEDriver_eq h_θ x z P ξ).symm⟩
/-- **Equivalence between scheduled neural ODE and Riemann–Stieltjes neural CDE integral
equations** on `[0, T]` under `IsScheduledConditionOn`. -/
theorem scheduledODE_iff_neuralCDE_integral [CompleteSpace X] {T : ℝ} {n : ℕ}
    (P_sched : TimePartition T n) (h_θ : X → Z → ℝ → X) (x : ℝ → X) (z dz : ℝ → Z)
    (x₀ : X) {t : ℝ} (ht : t ∈ Icc 0 T) (hz : IsScheduledConditionOn P_sched z dz)
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ h_θ q.1 q.2.1 q.2.2))
    (hx_cont : ContinuousOn x (Icc 0 T)) :
    RiemannStieltjesIntegrable (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
        (augmentedControlPath z) 0 t ∧
      IntervalIntegrable (fun s ↦ h_θ (x s) (z s) s) volume 0 t ∧
      ((x t = x₀ + ∫ s in 0..t, h_θ (x s) (z s) s) ↔ (x t = x₀ + riemannStieltjesIntegral
        (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
        (augmentedControlPath z) 0 t)) := by
  obtain ⟨hint, hrs⟩ :=
    scheduledODE_hasRiemannStieltjesIntegral_of_scheduledCondition P_sched ht hz hf_cont hx_cont
  exact ⟨hrs.riemannStieltjesIntegrable, hint, by rw [hrs.riemannStieltjesIntegral_eq]⟩
/-- **`C^1` variant of the scheduled neural ODE / Riemann–Stieltjes neural CDE equivalence**
on `[0, t]`. -/
theorem scheduledODE_iff_neuralCDE_integral_of_c1 [CompleteSpace X]
    (h_θ : X → Z → ℝ → X) (x : ℝ → X) (z dz : ℝ → Z) (x₀ : X) {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : Continuous (fun q : X × Z × ℝ ↦ h_θ q.1 q.2.1 q.2.2))
    (hx_cont : ContinuousOn x (Icc 0 t)) (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (dz s) s)
    (hdz_cont : ContinuousOn dz (Icc 0 t)) :
    RiemannStieltjesIntegrable (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
        (augmentedControlPath z) 0 t ∧
      IntervalIntegrable (fun s ↦ h_θ (x s) (z s) s) volume 0 t ∧
      ((x t = x₀ + ∫ s in 0..t, h_θ (x s) (z s) s) ↔ (x t = x₀ + riemannStieltjesIntegral
        (fun s ↦ neuralCDEDriver h_θ (x s) (augmentedControlPath z s))
        (augmentedControlPath z) 0 t)) := by
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt
  have hrs := scheduledODE_hasRiemannStieltjesIntegral_of_c1 ht hf_cont hx_cont hz_deriv hdz_cont
  exact ⟨hrs.riemannStieltjesIntegrable, (hf_cont.comp_continuousOn
    (hx_cont.prodMk (hz_cont.prodMk continuousOn_id))).intervalIntegrable_of_Icc ht,
    by rw [hrs.riemannStieltjesIntegral_eq]⟩
/-- **Strictness of the Neural ODE → Neural CDE inclusion ("the converse is not true")**:
any CDE driver `(dz, ds) ↦ A(dz)` with `A v ≠ 0` cannot arise as `neuralCDEDriver h_θ`. -/
theorem exists_cdeDriver_not_from_scheduledODE (A : Z →L[ℝ] X) {v : Z} (hv : A v ≠ 0) :
    ¬ ∃ h_θ : X → Z → ℝ → X, ∀ (x : X) (p : Z × ℝ) (dz_s : Z),
      A dz_s = neuralCDEDriver h_θ x p (dz_s, (1 : ℝ)) := by
  rintro ⟨h_θ, hEq⟩; have h0 := hEq 0 (0, 0) 0; rw [map_zero] at h0
  exact hv ((hEq 0 (0, 0) v).trans h0.symm)
end InterpolationAndNeuralCDE
private lemma not_continuousOn_step_half {a b : ℝ} (hab : a ≠ b) :
    ¬ ContinuousOn (fun t : ℝ ↦ if t < 1 / 2 then a else b) (Icc 0 1) := fun hc ↦ by
  let f : ℝ → ℝ := fun t ↦ if t < 1 / 2 then a else b
  have h1 : Tendsto f (𝓝[<] (1 / 2 : ℝ)) (𝓝 a) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ (ht : _ < 1 / 2) ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)
  have h2 : Tendsto f (𝓝[<] (1 / 2 : ℝ)) (𝓝 (f (1 / 2))) :=
    ((hc (1 / 2) (by norm_num)).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num))
      fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩)).tendsto
  have hval : f (1 / 2) = b := by norm_num [f]
  rw [hval] at h2; exact hab (tendsto_nhds_unique h1 h2)
/-- **Genuine integral-equation converse refutation ("the converse is not true")**: on `X = ℝ`,
`Z = ℝ`, with `z(t) = if t < 1 / 2 then 0 else 1` and `F _ := ContinuousLinearMap.id ℝ ℝ`,
`x = z` solves `x(t) = 0 + ∫_0^t F(s) dz(s)` on `[0, 1]`, yet no Bochner-integrable scheduled
neural ODE field `h_θ` satisfies `x(t) = 0 + ∫_0^t h_θ(x_s, z_s, s) ds` on `[0, 1]`. -/
theorem exists_neuralCDE_integral_not_scheduledODE :
    let z : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 0 else 1
    let F : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let x : ℝ → ℝ := z
    (∀ t ∈ Icc (0 : ℝ) 1,
      RiemannStieltjesIntegrable F z 0 t ∧ x t = 0 + riemannStieltjesIntegral F z 0 t) ∧
    ¬ ∃ h_θ : ℝ → ℝ → ℝ → ℝ, IntervalIntegrable (fun s ↦ h_θ (x s) (z s) s) volume 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 + ∫ s in 0..t, h_θ (x s) (z s) s := by
  intro z F x; have hz0 : z 0 = 0 := by norm_num [z]
  refine ⟨fun t ht ↦ ?_, fun ⟨h_θ, hint, heq⟩ ↦ not_continuousOn_step_half zero_ne_one ?_⟩
  · have hrs := hasRiemannStieltjesIntegral_const_integrand (ContinuousLinearMap.id ℝ ℝ) z ht.1
    rw [show (ContinuousLinearMap.id ℝ ℝ) (z t - z 0) = x t by simp [hz0, x]] at hrs
    exact ⟨hrs.riemannStieltjesIntegrable, by rw [hrs.riemannStieltjesIntegral_eq, zero_add]⟩
  · exact (continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval' hint
      left_mem_uIcc).mono Icc_subset_uIcc)).congr fun t ht ↦ heq t ht

/-! ### 7. Concrete Non-Vacuity Witnesses on `X = ℝ`, `Z = ℝ` -/

section ConcreteBenchmarkWitness
/-- Concrete benchmark conditional schedule `z(t) = t` on `[0, 1]`. -/
def benchmarkSchedule (t : ℝ) : ℝ := t
/-- Concrete benchmark neural ODE vector field `f_θ(x, z, t) = z` on `X = ℝ`, `Z = ℝ`. -/
def benchmarkField : ℝ → ℝ → ℝ → ℝ := fun _ z _ ↦ z
/-- Concrete benchmark forward trajectory family `x(ε, t) = t^2 / 2 + ε * v * t`. -/
noncomputable def benchmarkPerturbedTraj (v ε t : ℝ) : ℝ := t ^ 2 / 2 + ε * v * t
/-- **Non-vacuity verification of the Scheduled Conditional Information Adjoint Theorem on
`X = ℝ`, `Z = ℝ`, `T = 1`**: for `z(t) = t`, `f_θ(x, z, t) = z`, `x₀ = 0`, and `L(x) = x`,
`a_z(t) = (1 - t) • id` and `d/dε|_{ε=0} L(x(ε, 1)) = a_z(0) v = v`. -/
theorem benchmark_scheduledCondition_nonvacuous :
    let P := TimePartition.single zero_lt_one
    let Jz : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let a_x : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let a_z := scheduledConditionAdjoint a_x Jz 1
    IsScheduledConditionOn P benchmarkSchedule (fun _ ↦ 1) ∧
      (∀ t : ℝ, benchmarkField (benchmarkPerturbedTraj 1 0 t) (benchmarkSchedule t) t = t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a_z t = (1 - t) • ContinuousLinearMap.id ℝ ℝ) ∧
      a_z 0 1 = 1 ∧ ∀ v : ℝ, HasDerivAt (fun ε ↦ benchmarkPerturbedTraj v ε 1) (a_z 0 v) 0 := by
  intro P Jz a_x a_z
  have ha_z_eq : ∀ t : ℝ, a_z t = (1 - t) • ContinuousLinearMap.id ℝ ℝ := fun t ↦ by
    change (∫ _s in t..(1 : ℝ), ContinuousLinearMap.id ℝ ℝ) = _
    rw [intervalIntegral.integral_const]
  refine ⟨IsScheduledConditionOn.of_hasDerivAt P fun t _ ↦ hasDerivAt_id t, fun _ ↦ rfl,
    fun t _ ↦ ha_z_eq t, by simp [ha_z_eq 0], fun v ↦ ?_⟩
  rw [show a_z 0 v = v by simp [ha_z_eq 0]]; unfold benchmarkPerturbedTraj
  simpa only [one_mul, mul_one, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).mul_const v).mul_const 1).const_add ((1 : ℝ) ^ 2 / 2)
/-- Discontinuous càdlàg step schedule `z(t) = if t < 1 / 2 then 1 else 3` on `[0, 1]`. -/
noncomputable def benchmarkStepSchedule (t : ℝ) : ℝ := if t < 1 / 2 then 1 else 3
/-- **Discontinuous-step non-vacuity verification of `piecewiseScheduledCondition_main`**:
for `P = TimePartition.twoSubintervals (t₁ := 1 / 2) (T := 1)` and discontinuous step schedule
`z(t) = if t < 1 / 2 then 1 else 3` (`¬ ContinuousOn z (Icc 0 1)`), `f_θ(x, z, t) = z`, `x₀ = 0`,
and `L(x) = x`, we obtain `x(1) = 2` and `a_z(0) 1 = 1`. -/
theorem benchmark_discontinuous_step_scheduledCondition :
    let P := TimePartition.twoSubintervals (T := 1) (t₁ := 1 / 2) (by norm_num) (by norm_num)
    let x := piecewiseScheduledForwardFlow P benchmarkField benchmarkStepSchedule 0
    let Jz : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦
      fderiv ℝ (fun w' ↦ benchmarkField (x t) w' t) (benchmarkStepSchedule t)
    let a_x := piecewiseScheduledStateAdjoint P benchmarkField benchmarkStepSchedule x
      (fderiv ℝ (fun u : ℝ ↦ u) (x 1))
    let a_z := scheduledConditionAdjoint a_x Jz 1
    IsScheduledConditionOn P benchmarkStepSchedule (fun _ ↦ 0) ∧
      ¬ ContinuousOn benchmarkStepSchedule (Icc 0 1) ∧
      ContinuousOn x (Icc 0 1) ∧ ContinuousOn a_x (Icc 0 1) ∧ ContinuousOn a_z (Icc 0 1) ∧
      x 1 = 2 ∧ a_z 0 1 = 1 := by
  intro P x Jz a_x a_z
  have hz : IsScheduledConditionOn P benchmarkStepSchedule (fun _ ↦ 0) :=
    IsScheduledConditionOn.stepTwoSubintervals (by norm_num) (by norm_num) 1 3
  have hmain := piecewiseScheduledCondition_main (K := 0) P hz
    (continuous_fst.comp continuous_snd) (fun _ _ _ _ _ ↦ by simp)
    (fun _ w _ _ ↦ differentiableAt_const w)
    ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ →L[ℝ] ℝ)).congr
      fun q ↦ (hasFDerivAt_const q.2.1 q.1).fderiv.symm) (fun _ _ _ _ ↦ differentiableAt_id)
    ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ ↦ ContinuousLinearMap.id ℝ ℝ).congr
      fun _ ↦ fderiv_fun_id.symm) 0 (L := fun u : ℝ ↦ u) differentiableAt_id
  let γ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t else 3 * t - 1
  have hγ_cont : ContinuousOn γ (Icc 0 1) := continuousOn_Icc_glue (b := 1 / 2)
    (continuousOn_id.congr fun t ht ↦ by dsimp [γ]; split_ifs <;> linarith [ht.2])
    ((((continuousOn_const (c := (3 : ℝ))).mul continuousOn_id).sub
      (continuousOn_const (c := (1 : ℝ)))).congr fun t ht ↦ by
      dsimp [γ]; split_ifs with hle; · obtain rfl : t = 1 / 2 := le_antisymm hle ht.1; norm_num
      · rfl)
  have hγ_eq : EqOn γ x (Icc 0 1) :=
    hmain.1.2.2.2.2.2 γ hγ_cont (by norm_num [γ]) fun m t ht ↦ by
      fin_cases m
      · have hlt : t < 1 / 2 := ht.2
        rw [show benchmarkStepSchedule t = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact (hasDerivAt_id t).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Iio_mem_nhds hlt) fun _ (hs : _ < 1 / 2) ↦ by dsimp [γ]; split_ifs <;> linarith)
      · have hgt : 1 / 2 < t := ht.1
        rw [show benchmarkStepSchedule t = 3 from ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt]
        exact (by simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1 :
          HasDerivAt (fun s : ℝ ↦ 3 * s - 1) 3 t).congr_of_eventuallyEq (Filter.eventually_of_mem
            (Ioi_mem_nhds hgt) fun _ (hs : 1 / 2 < _) ↦ by dsimp [γ]; split_ifs <;> linarith)
  have ha_x_eq : EqOn (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) a_x (Icc 0 1) :=
    hmain.2.2.1.2.2.2.2.2 (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) continuousOn_const
      fderiv_fun_id.symm fun _ t _ ↦ by
        simpa [benchmarkField] using hasDerivAt_const t (ContinuousLinearMap.id ℝ ℝ)
  have haz0 : a_z 0 1 = 1 := by
    rw [show a_z 0 = ∫ _s in (0 : ℝ)..1, ContinuousLinearMap.id ℝ ℝ from
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hs
        simp [Jz, benchmarkField, (ha_x_eq hs').symm, fderiv_fun_id]]; simp
  exact ⟨hz, not_continuousOn_step_half (by norm_num), hmain.1.1, hmain.2.2.1.1, hmain.2.2.2.1,
    by have h1 := (hγ_eq ⟨zero_le_one, le_rfl⟩).symm; norm_num [γ] at h1; exact h1, haz0⟩
end ConcreteBenchmarkWitness
end Papers.arxiv_2405_15020
