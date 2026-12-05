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

public import Papers.arxiv_2406_18793.ExistenceLimit

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Rothe Scheme Convergence and Global Classical Three-BC Existence (`arXiv:2406.18793`)

Passage from the limit tuple `(w₀, w₁, w₂, w₃, w_t)` of `rothe_reparam_limit_system` to a global
classical solution `IsReparamClassicalThreeBCSol` via spatial/temporal `C³`–affine extension, and
pushforward to `IsClassicalCylThreeBCSol` with uniform linear-in-datum `C²` bounds, verified under
standard Lean axioms.

## Main declarations

* `exists_reparamClassicalThreeBCSol_bound`: existence of a global classical solution `w` to the
  time-reparametrized three-BC HNLS problem with `‖w‖, ‖∂_x w‖, ‖∂_x² w‖ ≤ C B₀`.
* `exists_classicalCylThreeBCSol_bound`: pushforward existence of `IsClassicalCylThreeBCSol` on
  `[0, 1] × [0, T]` with uniform `C * B₀` bounds.
* `exists_reparamClassicalThreeBCSol`, `exists_classicalCylThreeBCSol`: global existence theorems
  for arbitrary `C⁶` compatible data `u₀` with compatible initial velocity `rotheInitVel`.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section ExistenceConvergence

/-- Global existence of a classical solution `w` to the time-reparametrized three-BC HNLS problem
on `[0, 1] × [0, reparamHorizon α β T]` with uniform linear-in-`B₀` `C²`-spatial bounds. -/
theorem exists_reparamClassicalThreeBCSol_bound {α₀ β₀ γ χ T M₀ : ℝ} {α β : ℝ → ℝ}
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (hM₀ : 0 ≤ M₀) :
    ∃ C ≥ 0, ∀ (u₀ : ℝ → ℂ) (B₀ : ℝ),
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      ∃ w, IsReparamClassicalThreeBCSol α β γ χ T u₀ w ∧
        ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
          ‖w x s‖ ≤ C * B₀ ∧ ‖dx w x s‖ ≤ C * B₀ ∧ ‖dxx w x s‖ ≤ C * B₀ := by
  obtain ⟨C_U, hCU0, hsys⟩ := rothe_reparam_limit_system (γ := γ) hT hχ hw hα hβ hM₀
  refine ⟨C_U, hCU0, fun u₀ B₀ hu₀ hc0 hc1 hB₀ hBM hbd_u ↦ ?_⟩
  let S := reparamHorizon α β T
  have hS : 0 < S := reparamHorizon_pos hT hw hα hβ
  obtain ⟨w₀, w₁, w₂, w₃, w_t, hw0c, hw1c, hw2c, hw3c, hwtc, hw_bd, hw_int, hbc_w, hic_w,
    hpde_w⟩ := hsys u₀ B₀ hu₀ hc0 hc1 hB₀ hBM hbd_u
  let cx : ℝ → ℝ := fun x ↦ (Set.projIcc 0 1 zero_le_one x : ℝ)
  let cs : ℝ → ℝ := fun s ↦ (Set.projIcc 0 S hS.le s : ℝ)
  let F₃ : ℝ → ℝ → ℂ := fun x s ↦ w₃ (cx x) s
  let F₂ : ℝ → ℝ → ℂ := fun x s ↦ w₂ 0 s + ∫ y in (0 : ℝ)..x, F₃ y s
  let F₁ : ℝ → ℝ → ℂ := fun x s ↦ w₁ 0 s + ∫ y in (0 : ℝ)..x, F₂ y s
  let F₀ : ℝ → ℝ → ℂ := fun x s ↦ w₀ 0 s + ∫ y in (0 : ℝ)..x, F₁ y s
  let w : ℝ → ℝ → ℂ := fun x s ↦
    if s < 0 then F₀ x 0 + (s : ℂ) * w_t (cx x) 0
    else if s ≤ S then F₀ x s
    else F₀ x S + ((s - S : ℝ) : ℂ) * w_t (cx x) S
  have hint_deriv : ∀ (c : ℂ) (g : ℝ → ℂ), Continuous g →
      ∀ x : ℝ, HasDerivAt (fun y ↦ c + ∫ z in (0 : ℝ)..y, g z) (g x) x := fun c g hg x ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
    exact ((hasDerivAt_const x c).add hd).congr_deriv (zero_add _)
  have hF_derivs : ∀ s ∈ Icc 0 S, ∀ x : ℝ,
      HasDerivAt (fun y ↦ F₀ y s) (F₁ x s) x ∧
      HasDerivAt (fun y ↦ F₁ y s) (F₂ x s) x ∧
      HasDerivAt (fun y ↦ F₂ y s) (F₃ x s) x := fun s hs ↦ by
    have hw3_slice : ContinuousOn (fun y ↦ w₃ y s) (Icc 0 1) :=
      hw3c.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hs⟩
    have hF3c : Continuous (fun y ↦ F₃ y s) :=
      (continuousOn_iff_continuous_domRestrict.1 hw3_slice).comp continuous_projIcc
    have hF2d : ∀ y, HasDerivAt (fun z ↦ F₂ z s) (F₃ y s) y := hint_deriv (w₂ 0 s) _ hF3c
    have hF2c : Continuous (fun y ↦ F₂ y s) :=
      continuous_iff_continuousAt.2 fun y ↦ (hF2d y).continuousAt
    have hF1d : ∀ y, HasDerivAt (fun z ↦ F₁ z s) (F₂ y s) y := hint_deriv (w₁ 0 s) _ hF2c
    have hF1c : Continuous (fun y ↦ F₁ y s) :=
      continuous_iff_continuousAt.2 fun y ↦ (hF1d y).continuousAt
    have hF0d : ∀ y, HasDerivAt (fun z ↦ F₀ z s) (F₁ y s) y := hint_deriv (w₀ 0 s) _ hF1c
    exact fun x ↦ ⟨hF0d x, hF1d x, hF2d x⟩
  have hw_eq_F0 : ∀ s ∈ Icc 0 S, (fun y ↦ w y s) = fun y ↦ F₀ y s := fun s hs ↦ by
    ext y; dsimp only [w]; simp only [not_lt.2 hs.1, hs.2, ↓reduceIte]
  have hdx_F1 : ∀ s ∈ Icc 0 S, ∀ x : ℝ, dx w x s = F₁ x s := fun s hs x ↦ by
    rw [dx_apply, hw_eq_F0 s hs]; exact (hF_derivs s hs x).1.deriv
  have hdxx_F2 : ∀ s ∈ Icc 0 S, ∀ x : ℝ, dxx w x s = F₂ x s := fun s hs x ↦ by
    rw [dxx_eq_deriv_dx, show (fun y ↦ dx w y s) = fun y ↦ F₁ y s from funext (hdx_F1 s hs)]
    exact (hF_derivs s hs x).2.1.deriv
  have hdxxx_F3 : ∀ s ∈ Icc 0 S, ∀ x : ℝ, dxxx w x s = F₃ x s := fun s hs x ↦ by
    rw [dxxx_eq_deriv_dxx, show (fun y ↦ dxx w y s) = fun y ↦ F₂ y s from funext (hdxx_F2 s hs)]
    exact (hF_derivs s hs x).2.2.deriv
  have hF_agree : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
      F₃ x s = w₃ x s ∧ F₂ x s = w₂ x s ∧ F₁ x s = w₁ x s ∧ F₀ x s = w₀ x s := fun x hx s hs ↦ by
    have h3 : ∀ y ∈ Icc 0 1, F₃ y s = w₃ y s := fun y hy ↦ by
      dsimp only [F₃, cx]; rw [Set.projIcc_of_mem zero_le_one hy]
    have h2 : ∀ y ∈ Icc 0 1, F₂ y s = w₂ y s := fun y hy ↦ by
      have hcy : ∀ z ∈ uIcc (0 : ℝ) y, F₃ z s = w₃ z s := fun z hz ↦ by
        rw [uIcc_of_le hy.1] at hz; exact h3 z (Icc_subset_Icc_right hy.2 hz)
      dsimp only [F₂]
      rw [intervalIntegral.integral_congr hcy, ← (hw_int y hy s hs).2.2.1]; ring
    have h1 : ∀ y ∈ Icc 0 1, F₁ y s = w₁ y s := fun y hy ↦ by
      have hcy : ∀ z ∈ uIcc (0 : ℝ) y, F₂ z s = w₂ z s := fun z hz ↦ by
        rw [uIcc_of_le hy.1] at hz; exact h2 z (Icc_subset_Icc_right hy.2 hz)
      dsimp only [F₁]
      rw [intervalIntegral.integral_congr hcy, ← (hw_int y hy s hs).2.1]; ring
    have h0 : F₀ x s = w₀ x s := by
      have hcx' : ∀ z ∈ uIcc (0 : ℝ) x, F₁ z s = w₁ z s := fun z hz ↦ by
        rw [uIcc_of_le hx.1] at hz; exact h1 z (Icc_subset_Icc_right hx.2 hz)
      dsimp only [F₀]
      rw [intervalIntegral.integral_congr hcx', ← (hw_int x hx s hs).1]; ring
    exact ⟨h3 x hx, h2 x hx, h1 x hx, h0⟩
  have hwt_deriv : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
      HasDerivAt (fun τ ↦ w x τ) (w_t x s) s := fun x hx s hs ↦ by
    have hwt_slice : ContinuousOn (fun u ↦ w_t x u) (Icc 0 S) :=
      hwtc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨hx, hu⟩
    let gt : ℝ → ℂ := fun u ↦ w_t x (cs u)
    have hgtc : Continuous gt := (continuousOn_iff_continuous_domRestrict.1 hwt_slice).comp
      continuous_projIcc
    have hcx_x : cx x = x := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)
    have heq_int : (fun τ ↦ w x τ) = fun τ ↦ u₀ x + ∫ u in (0 : ℝ)..τ, gt u := by
      ext τ
      rcases lt_or_ge τ 0 with hτ0 | hτ0
      · have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
        have hcon : EqOn gt (fun _ ↦ w_t x 0) (uIcc 0 τ) := fun u hu ↦ by
          rw [uIcc_of_ge hτ0.le] at hu
          dsimp only [gt, cs]; rw [Set.projIcc_of_le_left hS.le hu.2]
        dsimp only [w]; simp only [hτ0, ↓reduceIte]
        rw [hcx_x, (hF_agree x hx 0 h0S).2.2.2, hic_w x hx,
          intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, sub_zero,
          Complex.real_smul]
      · rcases le_or_gt τ S with hτS | hτS
        · have hτmem : τ ∈ Icc 0 S := ⟨hτ0, hτS⟩
          have hcon : EqOn gt (fun u ↦ w_t x u) (uIcc 0 τ) := fun u hu ↦ by
            rw [uIcc_of_le hτ0] at hu
            dsimp only [gt, cs]; rw [Set.projIcc_of_mem hS.le (Icc_subset_Icc_right hτS hu)]
          dsimp only [w]; simp only [not_lt.2 hτ0, hτS, ↓reduceIte]
          rw [(hF_agree x hx τ hτmem).2.2.2, intervalIntegral.integral_congr hcon,
            ← (hw_int x hx τ hτmem).2.2.2]
          ring
        · have hSmem : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
          have hsplit : ∫ u in (0 : ℝ)..τ, gt u =
              (∫ u in (0 : ℝ)..S, gt u) + ∫ u in S..τ, gt u :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hgtc.intervalIntegrable 0 S) (hgtc.intervalIntegrable S τ)).symm
          have hcon1 : EqOn gt (fun u ↦ w_t x u) (uIcc 0 S) := fun u hu ↦ by
            rw [uIcc_of_le hS.le] at hu
            dsimp only [gt, cs]; rw [Set.projIcc_of_mem hS.le hu]
          have hcon2 : EqOn gt (fun _ ↦ w_t x S) (uIcc S τ) := fun u hu ↦ by
            rw [uIcc_of_le hτS.le] at hu
            dsimp only [gt, cs]; rw [Set.projIcc_of_right_le hS.le hu.1]
          dsimp only [w]; simp only [not_lt.2 hτ0, not_le.2 hτS, ↓reduceIte]
          rw [hcx_x, (hF_agree x hx S hSmem).2.2.2, hsplit, intervalIntegral.integral_congr hcon1,
            intervalIntegral.integral_congr hcon2, intervalIntegral.integral_const,
            Complex.real_smul, ← (hw_int x hx S hSmem).2.2.2]
          ring
    rw [heq_int]
    have hhd := hint_deriv (u₀ x) gt hgtc s
    have hgt_s : gt s = w_t x s := by
      dsimp only [gt, cs]; rw [Set.projIcc_of_mem hS.le hs]
    rwa [hgt_s] at hhd
  have hdt_eq : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S, dt w x s = w_t x s := fun x hx s hs ↦ by
    rw [dt_apply]; exact (hwt_deriv x hx s hs).deriv
  have hw_eq_rect : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 S, w x s = w₀ x s := fun x hx s hs ↦ by
    rw [congrFun (hw_eq_F0 s hs) x]; exact (hF_agree x hx s hs).2.2.2
  have hreg : IsClassicalReg w S := isClassicalReg_iff.2
    ⟨hw0c.congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ hw_eq_rect x hx s hs,
     hw1c.congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ by
       change dx w x s = w₁ x s
       rw [hdx_F1 s hs x]; exact (hF_agree x hx s hs).2.2.1,
     hw2c.congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ by
       change dxx w x s = w₂ x s
       rw [hdxx_F2 s hs x]; exact (hF_agree x hx s hs).2.1,
     hw3c.congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ by
       change dxxx w x s = w₃ x s
       rw [hdxxx_F3 s hs x]; exact (hF_agree x hx s hs).1,
     hwtc.congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ by
       change dt w x s = w_t x s
       exact hdt_eq x hx s hs,
     fun s hs x ↦ ⟨by rw [hw_eq_F0 s hs, hdx_F1 s hs x]; exact (hF_derivs s hs x).1,
       by rw [show (fun y ↦ dx w y s) = fun y ↦ F₁ y s from funext (hdx_F1 s hs),
             hdxx_F2 s hs x]; exact (hF_derivs s hs x).2.1,
       by rw [show (fun y ↦ dxx w y s) = fun y ↦ F₂ y s from funext (hdxx_F2 s hs),
             hdxxx_F3 s hs x]; exact (hF_derivs s hs x).2.2⟩,
     fun x hx s hs ↦ by rw [hdt_eq x hx s hs]; exact hwt_deriv x hx s hs⟩
  have hsol : IsReparamClassicalThreeBCSol α β γ χ T u₀ w := isReparamClassicalThreeBCSol_iff.2
    ⟨hreg, hasThreeBC_iff.2 fun s hs ↦ by
       rw [hw_eq_rect 0 (left_mem_Icc.2 zero_le_one) s hs,
         hw_eq_rect 1 (right_mem_Icc.2 zero_le_one) s hs,
         hdx_F1 s hs 1, (hF_agree 1 (right_mem_Icc.2 zero_le_one) s hs).2.2.1]
       exact hbc_w s hs,
     fun x hx ↦ by
       rw [hw_eq_rect x hx 0 (left_mem_Icc.2 hS.le)]; exact hic_w x hx,
     fun x hx s hs ↦ by
       have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
       have hsI : s ∈ Icc 0 S := Ioo_subset_Icc_self hs
       rw [hw_eq_rect x hxI s hsI, hdt_eq x hxI s hsI,
         hdx_F1 s hsI x, (hF_agree x hxI s hsI).2.2.1,
         hdxx_F2 s hsI x, (hF_agree x hxI s hsI).2.1,
         hdxxx_F3 s hsI x, (hF_agree x hxI s hsI).1]
       exact hpde_w x hxI s hsI⟩
  refine ⟨w, hsol, fun x hx s hs ↦ ?_⟩
  rw [hw_eq_rect x hx s hs, hdx_F1 s hs x, (hF_agree x hx s hs).2.2.1,
    hdxx_F2 s hs x, (hF_agree x hx s hs).2.1]
  exact hw_bd x hx s hs

/-- Global existence of a classical solution `u` to the cylindrical three-BC HNLS problem
on `[0, 1] × [0, T]` with uniform linear-in-`B₀` `C²`-spatial bounds. -/
theorem exists_classicalCylThreeBCSol_bound {α₀ β₀ γ χ T M₀ : ℝ} {α β : ℝ → ℝ}
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (hM₀ : 0 ≤ M₀) :
    ∃ C ≥ 0, ∀ (u₀ : ℝ → ℂ) (B₀ : ℝ),
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      ∃ u, IsClassicalCylThreeBCSol α β γ χ T u₀ u ∧
        ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T,
          ‖u x t‖ ≤ C * B₀ ∧ ‖dx u x t‖ ≤ C * B₀ ∧ ‖dxx u x t‖ ≤ C * B₀ := by
  obtain ⟨C, hC0, hrep⟩ := exists_reparamClassicalThreeBCSol_bound (γ := γ) hT hχ hw hα hβ hM₀
  refine ⟨C, hC0, fun u₀ B₀ hu₀ hc0 hc1 hB₀ hBM hbd_u ↦ ?_⟩
  obtain ⟨w, hw_sol, hw_bd⟩ := hrep u₀ B₀ hu₀ hc0 hc1 hB₀ hBM hbd_u
  let u : ℝ → ℝ → ℂ := fun x t ↦ w x (reparamTime α β t)
  refine ⟨u, isClassicalCylThreeBCSol_of_reparam hT hw hα hβ hw_sol, fun x hx t ht ↦ ?_⟩
  have hm := (strictMonoOn_reparamTime hw hα hβ T).monotoneOn
  have hs : reparamTime α β t ∈ Icc 0 (reparamHorizon α β T) :=
    ⟨by rw [← reparamTime_zero α β]; exact hm (left_mem_Icc.2 hT.le) ht ht.1,
     (hm ht (right_mem_Icc.2 hT.le) ht.2).trans_eq (reparamHorizon_apply α β T).symm⟩
  have hdx_eq : dx u x t = dx w x (reparamTime α β t) := by simp [u, dx_apply]
  have hdxx_eq : dxx u x t = dxx w x (reparamTime α β t) := by simp [u, dxx_apply]
  rw [hdx_eq, hdxx_eq]
  exact hw_bd x hx _ hs

private lemma exists_c6_bound_Icc {u₀ : ℝ → ℂ} (hu₀ : ContDiff ℝ 6 u₀) :
    ∃ B₀ ≥ 0, ∀ j ≤ 6, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀ := by
  have hbd : ∀ j ∈ Finset.range 7, ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j u₀ x‖ ≤ M :=
    fun j hj ↦ by
      have hj6 : j ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hcd : ContDiff ℝ (j + (6 - j) : ℕ) u₀ := by
        convert hu₀ using 2; norm_cast; omega
      have hc : ContinuousOn (iteratedDeriv j u₀) (Icc 0 1) :=
        (contDiff_iteratedDeriv_of_add hcd).continuous.continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨max 0 M, le_max_left _ _, fun x hx ↦ (hM x hx).trans (le_max_right _ _)⟩
  choose M hM0 hM_bd using fun j (hj : j ∈ Finset.range 7) ↦ hbd j hj
  let B₀ := ∑ j ∈ (Finset.range 7).attach, M j.1 j.2
  refine ⟨B₀, Finset.sum_nonneg fun j _ ↦ hM0 j.1 j.2, fun j hj x hx ↦ ?_⟩
  have hj7 : j ∈ Finset.range 7 := Finset.mem_range.2 (by omega)
  exact (hM_bd j hj7 x hx).trans (Finset.single_le_sum (fun i _ ↦ hM0 i.1 i.2)
    (Finset.mem_attach _ ⟨j, hj7⟩))

/-- Global classical existence for the time-reparametrized three-BC HNLS problem on
`[0, 1] × [0, reparamHorizon α β T]` for arbitrary `C⁶` compatible data `u₀` with
`IsThreeBCCompatible (rotheInitVel α β γ χ u₀)`. -/
theorem exists_reparamClassicalThreeBCSol {α₀ β₀ γ χ T : ℝ} {α β : ℝ → ℝ}
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {u₀ : ℝ → ℂ} (hu₀ : ContDiff ℝ 6 u₀)
    (hc0 : IsThreeBCCompatible u₀) (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) :
    ∃ w, IsReparamClassicalThreeBCSol α β γ χ T u₀ w := by
  obtain ⟨B₀, hB₀, hbd_u⟩ := exists_c6_bound_Icc hu₀
  obtain ⟨_, _, hex⟩ := exists_reparamClassicalThreeBCSol_bound (γ := γ) hT hχ hw hα hβ hB₀
  obtain ⟨w, hw_sol, _⟩ := hex u₀ B₀ hu₀ hc0 hc1 hB₀ le_rfl hbd_u
  exact ⟨w, hw_sol⟩

/-- Global classical existence for the cylindrical three-BC HNLS problem on `[0, 1] × [0, T]`
for arbitrary `C⁶` compatible data `u₀` with `IsThreeBCCompatible (rotheInitVel α β γ χ u₀)`. -/
theorem exists_classicalCylThreeBCSol {α₀ β₀ γ χ T : ℝ} {α β : ℝ → ℝ}
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {u₀ : ℝ → ℂ} (hu₀ : ContDiff ℝ 6 u₀)
    (hc0 : IsThreeBCCompatible u₀) (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) :
    ∃ u, IsClassicalCylThreeBCSol α β γ χ T u₀ u := by
  obtain ⟨B₀, hB₀, hbd_u⟩ := exists_c6_bound_Icc hu₀
  obtain ⟨_, _, hex⟩ := exists_classicalCylThreeBCSol_bound (γ := γ) hT hχ hw hα hβ hB₀
  obtain ⟨u, hu_sol, _⟩ := hex u₀ B₀ hu₀ hc0 hc1 hB₀ le_rfl hbd_u
  exact ⟨u, hu_sol⟩

end ExistenceConvergence
end Papers.arxiv_2406_18793
