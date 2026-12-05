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

public import Papers.arxiv_2401_02768.UnitBumpCutoff

import PaperLib.Analysis.ParabolicCauchyRegularity.GlobalSchauder
import PaperLib.Analysis.SpecialFunctions.IntervalClamp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Holder.Product

/-!
# Localized Spatial Cutoff Schauder Estimates for Gauss Curvature Flow

Formalizes the spatial localization and interval patching step of Sections 3, 5, 6 of Jeffres &
Solanilla (`arXiv:2401.02768`), building on `UnitBumpCutoff` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `finiteInterval_uniform_parabolicC2_cutoff_bound`: uniform `(R₀, r₀, T)`-independent
   `ParabolicC2HolderSpace` bound for `v(x, t) = χ_{r₀}(x) u(Real.clampIcc (r₀ - 1) (r₀ + 1) x, t)`
   via `TauCeti.ParabolicC2HolderSpace` global Schauder estimate
   (`exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global`).
2. `finiteInterval_uniform_c2alpha_on_interval`: `(R₀, R₀', T)`-independent parabolic `C^{2,α}`
   estimate for `u_t` and `u_{xx}` on `[-R₀', R₀'] × [0, T]` (`R₀' + 1 ≤ R₀`) by spatial patching.

## Source correspondence

* Sections 3, 5, 6 (`main.tex` L190, L329–336, L465–474): uniform finite-horizon `H_{2+α}`
  Schauder estimates on expanding intervals `[-R, R] × [0, T]` via localized spatial cutoffs.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (CkHolderSpace HolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal

/-! ### 1. Modular Localized Cutoff Construction and Bounds -/

private lemma cutoffProdParabolicC2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {R₀ r₀ T : ℝ} (hr₀ : |r₀| + 1 ≤ R₀) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R₀) R₀ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) :
    ∃ w : ParabolicC2HolderSpace α ℝ ℝ hT,
      (∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
        w (ParabolicSpaceTime.slabMk x t) =
          unitBumpInterval r₀ x * u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) t.1) ∧
      (∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
        ParabolicC2HolderSpace.timeDerivL w (ParabolicSpaceTime.slabMk x t) =
          unitBumpInterval r₀ x * deriv (u (Real.clampIcc (r₀ - 1) (r₀ + 1) x)) t.1) ∧
      (∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
        ParabolicC2HolderSpace.spatialSecondFDerivL w (ParabolicSpaceTime.slabMk x t) 1 1 =
          deriv (deriv (unitBumpInterval r₀)) x * u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) t.1 +
          2 * deriv (unitBumpInterval r₀) x *
            deriv (fun y ↦ u y t.1) (Real.clampIcc (r₀ - 1) (r₀ + 1) x) +
          unitBumpInterval r₀ x *
            deriv (deriv (fun y ↦ u y t.1)) (Real.clampIcc (r₀ - 1) (r₀ + 1) x)) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hχ_bd⟩ := unitBumpInterval_deriv_bounds
  have hsub_Icc : Set.Icc (r₀ - 1) (r₀ + 1) ⊆ Set.Icc (-R₀) R₀ := fun y hy ↦ by
    have ha := abs_le.mp (by linarith [hr₀] : |r₀| ≤ R₀ - 1)
    exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
  have hr1_le : r₀ - 1 ≤ r₀ + 1 := by linarith
  let χ : ℝ → ℝ := unitBumpInterval r₀
  let cl : ℝ → ℝ := Real.clampIcc (r₀ - 1) (r₀ + 1)
  have hcl_memR : ∀ x, cl x ∈ Set.Icc (-R₀) R₀ := fun x ↦
    hsub_Icc (Real.clampIcc_mem_Icc hr1_le x)
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_unitBumpInterval r₀
  have hχ1_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hχ2_cd : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ1_cd).2
  have hχ_abs : ∀ x, |χ x| ≤ 1 := fun x ↦
    abs_le.mpr
      ⟨by linarith [(unitBumpInterval_mem_Icc r₀ x).1], (unitBumpInterval_mem_Icc r₀ x).2⟩
  have hχ_lip := lipschitz_of_abs_deriv_le_loc hC₁ (hχ_cd.differentiable (by simp))
    fun z ↦ (hχ_bd r₀ z).1
  have hχ1_lip := lipschitz_of_abs_deriv_le_loc hC₂ (hχ1_cd.differentiable (by simp))
    fun z ↦ (hχ_bd r₀ z).2.1
  have hχ2_lip := lipschitz_of_abs_deriv_le_loc hC₃ (hχ2_cd.differentiable (by simp))
    fun z ↦ (hχ_bd r₀ z).2.2
  let wVal : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    χ (p : ParabolicSpaceTime ℝ).space * u (cl (p : ParabolicSpaceTime ℝ).space)
      (p : ParabolicSpaceTime ℝ).time
  let wDerivX : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    deriv χ (p : ParabolicSpaceTime ℝ).space *
        u (cl (p : ParabolicSpaceTime ℝ).space) (p : ParabolicSpaceTime ℝ).time +
      χ (p : ParabolicSpaceTime ℝ).space *
        deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time)
          (cl (p : ParabolicSpaceTime ℝ).space)
  let wDerivXX : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    deriv (deriv χ) (p : ParabolicSpaceTime ℝ).space *
        u (cl (p : ParabolicSpaceTime ℝ).space) (p : ParabolicSpaceTime ℝ).time +
      2 * deriv χ (p : ParabolicSpaceTime ℝ).space *
        deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time)
          (cl (p : ParabolicSpaceTime ℝ).space) +
      χ (p : ParabolicSpaceTime ℝ).space *
        deriv (deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time))
          (cl (p : ParabolicSpaceTime ℝ).space)
  let wDerivT : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    χ (p : ParabolicSpaceTime ℝ).space * deriv (u (cl (p : ParabolicSpaceTime ℝ).space))
      (p : ParabolicSpaceTime ℝ).time
  obtain ⟨B₀w, L₀w, hB₀w, hL₀w, hbd0w, hlip0w⟩ := slab_mul_clamp_euclLip hr1_le zero_le_one
    hC₁ hχ_abs hχ_lip (g := Function.uncurry u)
    fun z hz ↦ (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩).of_le (by norm_num)
  obtain ⟨wValH, hwValH⟩ := holderSpace_of_euclLipOnSlab hα₀ hα₁ hB₀w hL₀w wVal hbd0w hlip0w
  obtain ⟨B₁a, L₁a, hB₁a, hL₁a, hbd1a, hlip1a⟩ := slab_mul_clamp_euclLip hr1_le hC₁ hC₂
    (fun x ↦ (hχ_bd r₀ x).1) hχ1_lip (g := Function.uncurry u)
    fun z hz ↦ (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩).of_le (by norm_num)
  obtain ⟨B₁b, L₁b, hB₁b, hL₁b, hbd1b, hlip1b⟩ := slab_mul_clamp_euclLip hr1_le zero_le_one
    hC₁ hχ_abs hχ_lip (g := fun z ↦ deriv (fun y ↦ u y z.2) z.1)
    fun z hz ↦ (slice_deriv_x_contDiff_loc (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩)).of_le (by norm_num)
  obtain ⟨hB₁, hL₁, hbd1, hlip1⟩ :=
    slab_add_euclLip hB₁a hL₁a hB₁b hL₁b hbd1a hlip1a hbd1b hlip1b
  obtain ⟨wDerivXH, hwDerivXH⟩ := holderSpace_of_euclLipOnSlab hα₀ hα₁ hB₁ hL₁ wDerivX hbd1 hlip1
  obtain ⟨B₂a, L₂a, hB₂a, hL₂a, hbd2a, hlip2a⟩ := slab_mul_clamp_euclLip hr1_le hC₂ hC₃
    (fun x ↦ (hχ_bd r₀ x).2.1) hχ2_lip (g := Function.uncurry u)
    fun z hz ↦ (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩).of_le (by norm_num)
  obtain ⟨B₂b, L₂b, hB₂b, hL₂b, hbd2b, hlip2b⟩ := slab_mul_clamp_euclLip hr1_le (Bφ := 2 * C₁)
    (Lφ := 2 * C₂) (by positivity) (by positivity) (φ := fun x ↦ 2 * deriv χ x)
    (fun x ↦ by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hχ_bd r₀ x).1 zero_le_two)
    (fun x y ↦ by
      rw [show 2 * deriv χ x - 2 * deriv χ y = 2 * (deriv χ x - deriv χ y) by ring, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left (hχ1_lip x y) zero_le_two).trans_eq (by ring))
    (g := fun z ↦ deriv (fun y ↦ u y z.2) z.1)
    fun z hz ↦ (slice_deriv_x_contDiff_loc (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩)).of_le (by norm_num)
  obtain ⟨B₂c, L₂c, hB₂c, hL₂c, hbd2c, hlip2c⟩ := slab_mul_clamp_euclLip hr1_le zero_le_one
    hC₁ hχ_abs hχ_lip (g := fun z ↦ deriv (deriv (fun y ↦ u y z.2)) z.1)
    fun z hz ↦ slice_deriv_xx_contDiff_loc (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩)
  have hbd2b' : ∀ p : ParabolicSpaceTime.slab (E := ℝ) 0 T,
      |2 * deriv χ (p : ParabolicSpaceTime ℝ).space *
        deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time)
          (cl (p : ParabolicSpaceTime ℝ).space)| ≤ B₂b := fun p ↦ by
    simpa only [mul_assoc] using hbd2b p
  have hlip2b' : ∀ p q : ParabolicSpaceTime.slab (E := ℝ) 0 T,
      |2 * deriv χ (p : ParabolicSpaceTime ℝ).space *
          deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time)
            (cl (p : ParabolicSpaceTime ℝ).space) -
        2 * deriv χ (q : ParabolicSpaceTime ℝ).space *
          deriv (fun y ↦ u y (q : ParabolicSpaceTime ℝ).time)
            (cl (q : ParabolicSpaceTime ℝ).space)| ≤
        L₂b * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
          |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|) := fun p q ↦ by
    simpa only [mul_assoc] using hlip2b p q
  obtain ⟨hB₁₂, hL₁₂, hbd12, hlip12⟩ :=
    slab_add_euclLip hB₂a hL₂a hB₂b hL₂b hbd2a hlip2a hbd2b' hlip2b'
  obtain ⟨hB₂, hL₂, hbd2, hlip2⟩ :=
    slab_add_euclLip hB₁₂ hL₁₂ hB₂c hL₂c hbd12 hlip12 hbd2c hlip2c
  obtain ⟨wDerivXXH, hwDerivXXH⟩ := holderSpace_of_euclLipOnSlab hα₀ hα₁ hB₂ hL₂ wDerivXX
    hbd2 hlip2
  obtain ⟨Bt, Lt, hBt, hLt, hbdt, hlipt⟩ := slab_mul_clamp_euclLip hr1_le zero_le_one
    hC₁ hχ_abs hχ_lip (g := fun z ↦ deriv (u z.1) z.2)
    fun z hz ↦ (slice_deriv_t_contDiff_loc (hu_cd z ⟨hsub_Icc hz.1, hz.2⟩)).of_le (by norm_num)
  obtain ⟨wDerivTH, hwDerivTH⟩ := holderSpace_of_euclLipOnSlab hα₀ hα₁ hBt hLt wDerivT
    hbdt hlipt
  let lsmul1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let B₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hB₂_norm : ‖B₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
        simp [B₂, Real.norm_eq_abs]
  let w_bcf := wValH.toBoundedContinuousFunction
  let wx_bcf := lsmul1.compLeftContinuousBounded _ wDerivXH.toBoundedContinuousFunction
  let wxx_fn : ParabolicSpaceTime.slab (E := ℝ) 0 T → (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := fun p ↦
    wDerivXXH p • B₂
  have hwxx_hold : HolderWith ‖wDerivXXH‖₊ α wxx_fn := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have h1 := wDerivXXH.holderWith_nnnorm.dist_le p q
    rw [dist_eq_norm, show wxx_fn p - wxx_fn q = (wDerivXXH p - wDerivXXH q) • B₂ from
      smul_sub_smul_clm_loc, norm_smul, Real.norm_eq_abs]
    rw [Real.dist_eq] at h1
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg B₂)).trans (by
      nlinarith [hB₂_norm, show 0 ≤ (‖wDerivXXH‖₊ : ℝ) * dist p q ^ (α : ℝ) by positivity])
  let wxx_bcf := BoundedContinuousFunction.mkOfBound
    ⟨wxx_fn, wDerivXXH.continuous.smul continuous_const⟩ (2 * ‖wDerivXXH‖) fun p q ↦ by
      change dist (wxx_fn p) (wxx_fn q) ≤ 2 * ‖wDerivXXH‖
      rw [dist_eq_norm, show wxx_fn p - wxx_fn q = (wDerivXXH p - wDerivXXH q) • B₂ from
        smul_sub_smul_clm_loc, norm_smul, Real.norm_eq_abs]
      have hbd : |wDerivXXH p - wDerivXXH q| ≤ 2 * ‖wDerivXXH‖ := (abs_sub _ _).trans (by
        linarith [show |wDerivXXH p| ≤ ‖wDerivXXH‖ from wDerivXXH.norm_apply_le p,
          show |wDerivXXH q| ≤ ‖wDerivXXH‖ from wDerivXXH.norm_apply_le q])
      calc |wDerivXXH p - wDerivXXH q| * ‖B₂‖
          ≤ (2 * ‖wDerivXXH‖) * 1 := mul_le_mul hbd hB₂_norm (norm_nonneg B₂) (by positivity)
        _ = 2 * ‖wDerivXXH‖ := mul_one _
  let wxx_H : HolderSpace α (ParabolicSpaceTime.slab (E := ℝ) 0 T) (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction wxx_bcf
      (by simpa [wxx_bcf] using hwxx_hold.memHolder)
  have hw_hx : ∀ (t : Set.Icc 0 T) (x : ℝ),
      HasFDerivAt (fun y ↦ w_bcf (ParabolicSpaceTime.slabMk y t))
        (wx_bcf (ParabolicSpaceTime.slabMk x t)) x := by
    intro t x
    have heq_f : (fun y ↦ w_bcf (ParabolicSpaceTime.slabMk y t)) =
        fun y ↦ χ y * u (cl y) t.1 := funext fun y ↦ by simp [w_bcf, hwValH, wVal]
    rw [heq_f]
    have hwx_eq : wx_bcf (ParabolicSpaceTime.slabMk x t) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (wDerivX (ParabolicSpaceTime.slabMk x t)) := by
      apply ContinuousLinearMap.ext; intro v
      simp [wx_bcf, lsmul1, hwDerivXH, mul_comm]
    rw [hwx_eq]
    refine HasDerivAt.hasFDerivAt ?_
    rcases lt_or_ge |x - r₀| 1 with hx1 | hx1
    · have hx_oo : x ∈ Set.Ioo (r₀ - 1) (r₀ + 1) :=
        (abs_sub_lt_iff.mp hx1).elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
      have hcd := hu_cd (x, t.1) ⟨hsub_Icc (Set.Ioo_subset_Icc_self hx_oo), t.2⟩
      have hu_d : HasDerivAt (fun y ↦ u y t.1) (deriv (fun y ↦ u y t.1) x) x := by
        have hcomp : ContDiffAt ℝ 3 (fun y ↦ u y t.1) x :=
          hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)
        exact (hcomp.differentiableAt (by norm_num)).hasDerivAt
      have hχ_d : HasDerivAt χ (deriv χ x) x := (hχ_cd.differentiable (by simp) x).hasDerivAt
      have hev : (fun y ↦ χ y * u (cl y) t.1) =ᶠ[𝓝 x] (fun y ↦ χ y * u y t.1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_oo] with y hy
        dsimp only [cl]; rw [Real.clampIcc_of_mem_Icc (Set.Ioo_subset_Icc_self hy)]
      refine ((hχ_d.mul hu_d).congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp only [wDerivX, cl]
      simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
      rw [Real.clampIcc_of_mem_Icc (Set.Ioo_subset_Icc_self hx_oo)]
    · have hx_out : 7 / 8 < |x - r₀| := by linarith
      have hU_open : IsOpen {y : ℝ | 7 / 8 < |y - r₀|} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
      have hev_χ : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU_open.mem_nhds hx_out] with y hy
        exact unitBumpInterval_eq_zero (le_of_lt hy)
      have hw0 : wDerivX (ParabolicSpaceTime.slabMk x t) = 0 := by
        dsimp only [wDerivX]
        simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
        rw [hev_χ.eq_of_nhds, hev_χ.deriv_eq]; simp
      rw [hw0]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev_χ] with y hy; rw [hy]; simp
  have hw_hxx : ∀ (t : Set.Icc 0 T) (x : ℝ),
      HasFDerivAt (fun y ↦ wx_bcf (ParabolicSpaceTime.slabMk y t))
        (wxx_H (ParabolicSpaceTime.slabMk x t)) x := by
    intro t x
    have heq_f : (fun y ↦ wx_bcf (ParabolicSpaceTime.slabMk y t)) =
        fun y ↦ (wDerivX (ParabolicSpaceTime.slabMk y t)) • ContinuousLinearMap.id ℝ ℝ := by
      funext y; apply ContinuousLinearMap.ext; intro v
      simp [wx_bcf, lsmul1, hwDerivXH]
    rw [heq_f]
    have hwxx_eq : wxx_H (ParabolicSpaceTime.slabMk x t) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          (wDerivXX (ParabolicSpaceTime.slabMk x t) • ContinuousLinearMap.id ℝ ℝ) := by
      apply ContinuousLinearMap.ext; intro v
      apply ContinuousLinearMap.ext; intro z
      simp [wxx_H, wxx_bcf, wxx_fn, hwDerivXXH, B₂]; ring
    rw [hwxx_eq]
    refine HasDerivAt.hasFDerivAt ?_
    rcases lt_or_ge |x - r₀| 1 with hx1 | hx1
    · have hx_oo : x ∈ Set.Ioo (r₀ - 1) (r₀ + 1) :=
        (abs_sub_lt_iff.mp hx1).elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
      have hcd := hu_cd (x, t.1) ⟨hsub_Icc (Set.Ioo_subset_Icc_self hx_oo), t.2⟩
      have hu_d : HasDerivAt (fun y ↦ u y t.1) (deriv (fun y ↦ u y t.1) x) x := by
        have hcomp : ContDiffAt ℝ 3 (fun y ↦ u y t.1) x :=
          hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)
        exact (hcomp.differentiableAt (by norm_num)).hasDerivAt
      have hux_d : HasDerivAt (fun y ↦ deriv (fun z ↦ u z t.1) y)
          (deriv (deriv (fun z ↦ u z t.1)) x) x := by
        have hcomp : ContDiffAt ℝ 2 (fun y ↦ deriv (fun z ↦ u z t.1) y) x :=
          (slice_deriv_x_contDiff_loc hcd).comp x (contDiffAt_id.prodMk contDiffAt_const)
        exact (hcomp.differentiableAt (by norm_num)).hasDerivAt
      have hχ_d : HasDerivAt χ (deriv χ x) x := (hχ_cd.differentiable (by simp) x).hasDerivAt
      have hχ'_d : HasDerivAt (deriv χ) (deriv (deriv χ) x) x :=
        (hχ1_cd.differentiable (by simp) x).hasDerivAt
      have hscalar : HasDerivAt (fun y ↦ deriv χ y * u y t.1 + χ y * deriv (fun z ↦ u z t.1) y)
          (wDerivXX (ParabolicSpaceTime.slabMk x t)) x := by
        refine ((hχ'_d.mul hu_d).add (hχ_d.mul hux_d)).congr_deriv ?_
        dsimp only [wDerivXX, cl]
        simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
        rw [Real.clampIcc_of_mem_Icc (Set.Ioo_subset_Icc_self hx_oo)]
        ring
      have hev : (fun y ↦ wDerivX (ParabolicSpaceTime.slabMk y t)) =ᶠ[𝓝 x]
          fun y ↦ deriv χ y * u y t.1 + χ y * deriv (fun z ↦ u z t.1) y := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_oo] with y hy
        dsimp only [wDerivX, cl]
        simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
        rw [Real.clampIcc_of_mem_Icc (Set.Ioo_subset_Icc_self hy)]
      exact (hscalar.congr_of_eventuallyEq hev).smul_const (ContinuousLinearMap.id ℝ ℝ)
    · have hx_out : 7 / 8 < |x - r₀| := by linarith
      have hU_open : IsOpen {y : ℝ | 7 / 8 < |y - r₀|} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
      have hev_χ : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU_open.mem_nhds hx_out] with y hy
        exact unitBumpInterval_eq_zero (le_of_lt hy)
      have hev_χ' : deriv χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU_open.mem_nhds hx_out] with y hy
        have hloc : χ =ᶠ[𝓝 y] 0 := by
          filter_upwards [hU_open.mem_nhds hy] with z hz
          exact unitBumpInterval_eq_zero (le_of_lt hz)
        rw [hloc.deriv_eq]; simp
      have hw0 : wDerivXX (ParabolicSpaceTime.slabMk x t) = 0 := by
        dsimp only [wDerivXX]
        simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
        rw [hev_χ.eq_of_nhds, hev_χ'.eq_of_nhds, hev_χ'.deriv_eq]; simp
      rw [hw0, zero_smul]
      refine (hasDerivAt_const x (0 : ℝ →L[ℝ] ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev_χ, hev_χ'] with y hy1 hy2
      dsimp only [wDerivX]
      simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
      rw [hy1, hy2]; simp
  have hw_ht : ∀ (x : ℝ) (t : Set.Icc 0 T),
      HasDerivWithinAt (ParabolicC2HolderSpace.timeExtension hT.le w_bcf x)
        (wDerivTH (ParabolicSpaceTime.slabMk x t)) (Set.Icc 0 T) t := by
    intro x t
    have hcd := hu_cd (cl x, t.1) ⟨hcl_memR x, t.2⟩
    have hut_d : HasDerivAt (u (cl x)) (deriv (u (cl x)) t.1) t.1 := by
      have hcomp : ContDiffAt ℝ 3 (u (cl x)) t.1 :=
        hcd.comp t.1 (contDiffAt_const.prodMk contDiffAt_id)
      exact (hcomp.differentiableAt (by norm_num)).hasDerivAt
    have hprod := (hut_d.const_mul (χ x)).hasDerivWithinAt (s := Set.Icc 0 T)
    rw [hwDerivTH]; dsimp only [wDerivT]
    simp only [ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk]
    refine hprod.congr (fun s hs ↦ ?_) ?_
    · rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le _ x ⟨s, hs⟩]
      simp [w_bcf, hwValH, wVal]
    · rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le]
      simp [w_bcf, hwValH, wVal]
  let w1 : ParabolicC2HolderSpace α ℝ ℝ hT :=
    ParabolicC2HolderSpace.mk w_bcf wx_bcf wxx_H wDerivTH hw_hx hw_hxx hw_ht
  refine ⟨w1, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · simp [w1, w_bcf, hwValH, wVal, χ, cl]
  · simp [w1, hwDerivTH, wDerivT, χ, cl]
  · simp [w1, wxx_H, wxx_bcf, wxx_fn, hwDerivXXH, wDerivXX, B₂, χ, cl]

private lemma cutoffProdParabolicC2_trace_norm_le {α : ℝ≥0} (hα₁ : α < 1) {B₀ C_χ : ℝ}
    (hC_χ : 0 ≤ C_χ)
    (hχ_ck_ex : ∀ r₀ : ℝ, ∃ χ_ck : CkHolderSpace 2 α ℝ ℝ,
      (∀ x : ℝ, χ_ck x = unitBumpInterval r₀ x) ∧ ‖χ_ck‖ ≤ C_χ)
    {r₀ T : ℝ} (hT : 0 < T) (u₀ : CkHolderSpace 2 α ℝ ℝ) (hu₀_bd : ‖u₀‖ ≤ B₀)
    {u : ℝ → ℝ → ℝ} (hu_init : ∀ x ∈ Set.Icc (r₀ - 1) (r₀ + 1), u x 0 = u₀ x)
    (w1 : ParabolicC2HolderSpace α ℝ ℝ hT)
    (hw1_val : ∀ x (t : Set.Icc (0 : ℝ) T),
      w1 (ParabolicSpaceTime.slabMk x t) =
        unitBumpInterval r₀ x * u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) t.1) :
    let w_eucl := ParabolicC2HolderSpace.compSpatialL α ℝ hT
      realToEuclFin1.symm.toContinuousLinearMap w1
    ‖w_eucl.spatialTrace ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ 36 * C_χ * B₀ := by
  intro w_eucl
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
  obtain ⟨χ_ck, hχ_ck_eq, hχ_ck_norm⟩ := hχ_ck_ex r₀
  let prod0 : CkHolderSpace 2 α ℝ ℝ := (ContinuousLinearMap.mul ℝ ℝ).compCkHolder₂ hα₁.le χ_ck u₀
  have htr1_eq : w1.spatialTrace t0 = prod0 := by
    ext x
    rw [ParabolicC2HolderSpace.spatialTrace_apply, ContinuousLinearMap.compCkHolder₂_apply,
      ContinuousLinearMap.mul_apply', hχ_ck_eq x, hw1_val x t0]
    by_cases hx1 : x ∈ Set.Icc (r₀ - 1) (r₀ + 1)
    · rw [Real.clampIcc_of_mem_Icc hx1, show (t0 : ℝ) = 0 from rfl, hu_init x hx1]
    · have hx_out : 7 / 8 ≤ |x - r₀| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx1
        rcases hx1 with hlt | hlt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [unitBumpInterval_eq_zero hx_out]; simp
  have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
        simp [Real.norm_eq_abs]
  have htr1_bd : ‖w1.spatialTrace t0‖ ≤ 36 * C_χ * B₀ := by
    rw [htr1_eq]
    calc ‖prod0‖
        ≤ ((2 + 7 : ℝ) * 2 ^ 2 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖χ_ck‖ * ‖u₀‖) := by
          simpa using ContinuousLinearMap.norm_compCkHolder₂_apply_le
            (ContinuousLinearMap.mul ℝ ℝ) hα₁.le χ_ck u₀
      _ ≤ (2 + 7 : ℝ) * 2 ^ 2 * 1 * C_χ * B₀ := by gcongr
      _ = 36 * C_χ * B₀ := by norm_num
  have htr_eucl : w_eucl.spatialTrace t0 =
      CkHolderSpace.compLinearL realToEuclFin1.symm.toContinuousLinearMap
        (w1.spatialTrace t0) := by
    simp [w_eucl]
  have hsymm_norm : ‖realToEuclFin1.symm.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖realToEuclFin1.symm v‖ ≤ 1 * ‖v‖
      rw [realToEuclFin1.symm.norm_map, one_mul]
  have hcomp_le : ‖CkHolderSpace.compLinearL (k := 2) (α := α) (F := ℝ)
      realToEuclFin1.symm.toContinuousLinearMap‖ ≤ 1 := by
    refine (CkHolderSpace.norm_compLinearL_le _).trans ?_
    rw [max_eq_left hsymm_norm,
      max_eq_left (Real.rpow_le_one (norm_nonneg _) hsymm_norm α.coe_nonneg)]
    norm_num
  have hnorm_le := (CkHolderSpace.compLinearL _).le_of_opNorm_le hcomp_le (w1.spatialTrace t0)
  rw [← htr_eucl, one_mul] at hnorm_le
  exact hnorm_le.trans htr1_bd

private lemma cutoffProdParabolicC2_op_norm_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {m M M₁ M_t M₂ C₁ C₂ C₃ : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hM₁ : 0 ≤ M₁) (hMt : 0 ≤ M_t)
    (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hχ_bd : ∀ r₀ x, |deriv (unitBumpInterval r₀) x| ≤ C₁ ∧
      |deriv (deriv (unitBumpInterval r₀)) x| ≤ C₂ ∧
      |deriv (deriv (deriv (unitBumpInterval r₀))) x| ≤ C₃)
    {R₀ r₀ T : ℝ} (hR₀ : 1 ≤ R₀) (hr₀ : |r₀| + 1 ≤ R₀) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R₀) R₀ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_up : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, u x t ≤ M)
    (hux_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hut_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (u x) t| ≤ M_t)
    (huxx_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂)
    (hu_pde : ∀ x ∈ Set.Ioo (r₀ - 1) (r₀ + 1), ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0)
    (a : HolderSpace α (ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ)
    (ha_bd : ∀ p, 1 / (M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ)) ≤ a p ∧ a p ≤ 1 / m)
    (ha_eq : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t : Set.Icc 0 T,
      a (ParabolicSpaceTime.slabMk (realToEuclFin1 x) t) = gcfDiffusivity u x t)
    (ha_norm : ‖a‖ ≤ 1 / m + (1 / m ^ 2) * (2 * M + M₁ + M_t) +
      (3 / m) * (2 * M₁ + 2 * M_t + 3 * M₂))
    (w1 : ParabolicC2HolderSpace α ℝ ℝ hT)
    (hw1_t : ∀ x (t : Set.Icc (0 : ℝ) T),
      ParabolicC2HolderSpace.timeDerivL w1 (ParabolicSpaceTime.slabMk x t) =
        unitBumpInterval r₀ x * deriv (u (Real.clampIcc (r₀ - 1) (r₀ + 1) x)) t.1)
    (hw1_xx : ∀ x (t : Set.Icc (0 : ℝ) T),
      ParabolicC2HolderSpace.spatialSecondFDerivL w1 (ParabolicSpaceTime.slabMk x t) 1 1 =
        deriv (deriv (unitBumpInterval r₀)) x * u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) t.1 +
        2 * deriv (unitBumpInterval r₀) x *
          deriv (fun y ↦ u y t.1) (Real.clampIcc (r₀ - 1) (r₀ + 1) x) +
        unitBumpInterval r₀ x *
          deriv (deriv (fun y ↦ u y t.1)) (Real.clampIcc (r₀ - 1) (r₀ + 1) x)) :
    let w_eucl := ParabolicC2HolderSpace.compSpatialL α ℝ hT
      realToEuclFin1.symm.toContinuousLinearMap w1
    let aMat : Fin 1 → Fin 1 →
        HolderSpace α (ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
      fun _ _ ↦ a
    let K_a := 1 / m + (1 / m ^ 2) * (2 * M + M₁ + M_t) + (3 / m) * (2 * M₁ + 2 * M_t + 3 * M₂)
    let B_g := (2 * C₁) * M₁ + C₂ * M
    let K_g := ((2 * C₁) * (2 * M₁ + 2 * M_t + 3 * M₂) + M₁ * (2 * C₂ + 2 * (2 * C₁))) +
      (C₂ * (2 * M + M₁ + M_t) + M * (C₃ + 2 * C₂))
    ‖ParabolicC2HolderSpace.euclideanParabolicOperatorL hα₁.le aMat 0 0 w_eucl‖ ≤
      (1 / m) * B_g + ((1 / m) * K_g + B_g * K_a) := by
  intro w_eucl aMat K_a B_g K_g
  have hM_pos : 0 < M := hm.trans_le hmM
  have hsub_Icc : Set.Icc (r₀ - 1) (r₀ + 1) ⊆ Set.Icc (-R₀) R₀ := fun y hy ↦ by
    have ha := abs_le.mp (by linarith [hr₀] : |r₀| ≤ R₀ - 1)
    exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
  let χ : ℝ → ℝ := unitBumpInterval r₀
  let cl : ℝ → ℝ := Real.clampIcc (r₀ - 1) (r₀ + 1)
  have hcl_memR : ∀ x, cl x ∈ Set.Icc (-R₀) R₀ := fun x ↦
    hsub_Icc (Real.clampIcc_mem_Icc (by linarith : r₀ - 1 ≤ r₀ + 1) x)
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_unitBumpInterval r₀
  have hχ1_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hχ2_cd : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ1_cd).2
  have hcl_lip : ∀ x y, |cl x - cl y| ≤ |x - y| := fun x y ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Real.lipschitzWith_clampIcc (r₀ - 1) (r₀ + 1)).dist_le_mul x y
  let L_w := ParabolicC2HolderSpace.euclideanParabolicOperatorL hα₁.le aMat 0 0 w_eucl
  have hpde_ext := pde_on_Ioo_Icc_of_Ioo hT hr₀ hu_cd
    (fun x hx t ht ↦ hm.trans_le (hu_low x hx t ht)) hu_pde
  let g1 : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    2 * deriv χ (p : ParabolicSpaceTime ℝ).space *
        deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time)
          (cl (p : ParabolicSpaceTime ℝ).space) +
      deriv (deriv χ) (p : ParabolicSpaceTime ℝ).space *
        u (cl (p : ParabolicSpaceTime ℝ).space) (p : ParabolicSpaceTime ℝ).time
  have hLw_eq : ∀ p : ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      L_w p = -(a p * g1 (ParabolicSpaceTime.slabSpaceMap
        (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p)) := by
    intro p
    let x : ℝ := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0
    let t : Set.Icc 0 T := ParabolicSpaceTime.slabTime p
    have hp_mk : p = ParabolicSpaceTime.slabMk (realToEuclFin1 x) t := by
      apply Subtype.ext
      apply ParabolicSpaceTime.ext
      · ext i; fin_cases i; simp [x, realToEuclFin1_apply]
      · simp [t]
    have hL_eval : L_w p =
        ParabolicC2HolderSpace.timeDerivL w1 (ParabolicSpaceTime.slabMk x t) -
          a p * ParabolicC2HolderSpace.spatialSecondFDerivL w1
            (ParabolicSpaceTime.slabMk x t) 1 1 := by
      have ht_comp : ParabolicC2HolderSpace.timeDerivL w_eucl p =
          ParabolicC2HolderSpace.timeDerivL w1 (ParabolicSpaceTime.slabMk x t) := by
        rw [hp_mk]
        simp [w_eucl, ParabolicC2HolderSpace.timeDerivL_compSpatialL,
          realToEuclFin1.symm_apply_apply]
      have hxx_comp : ParabolicC2HolderSpace.spatialSecondFDerivL w_eucl p
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
          ParabolicC2HolderSpace.spatialSecondFDerivL w1
            (ParabolicSpaceTime.slabMk x t) 1 1 := by
        rw [hp_mk]
        simp [w_eucl, ParabolicC2HolderSpace.spatialSecondFDerivL_compSpatialL,
          realToEuclFin1.symm_apply_apply]
      dsimp only [L_w]
      rw [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, Fin.sum_univ_one,
        Fin.sum_univ_one]
      simp only [Fin.isValue, Pi.zero_apply, HolderSpace.zero_apply, zero_mul, add_zero, aMat,
        ht_comp, hxx_comp, Finset.sum_const_zero]
    rw [hL_eval, hw1_t x t, hw1_xx x t]
    have hg1_val : g1 (ParabolicSpaceTime.slabSpaceMap
        (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p) =
        2 * deriv χ x * deriv (fun y ↦ u y t.1) (cl x) +
          deriv (deriv χ) x * u (cl x) t.1 := by
      rw [hp_mk, ParabolicSpaceTime.slabSpaceMap_slabMk, realToEuclFin1.symm_apply_apply]
      simp [g1, t, χ, cl]
    rw [hg1_val]
    rcases lt_or_ge |x - r₀| 1 with hx1 | hx1
    · have hx_oo : x ∈ Set.Ioo (r₀ - 1) (r₀ + 1) :=
        (abs_sub_lt_iff.mp hx1).elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
      have ha_val : a p = gcfDiffusivity u x t.1 := by
        rw [hp_mk]; exact ha_eq x (hsub_Icc (Set.Ioo_subset_Icc_self hx_oo)) t
      have hut_eq : deriv (u x) t.1 =
          gcfDiffusivity u x t.1 * deriv (deriv (fun y ↦ u y t.1)) x := by
        linarith [hpde_ext x hx_oo t.1 t.2]
      dsimp only [χ, cl]
      rw [Real.clampIcc_of_mem_Icc (Set.Ioo_subset_Icc_self hx_oo), ha_val, hut_eq]; ring
    · have hx_out : 7 / 8 < |x - r₀| := by linarith
      have hU_open : IsOpen {y : ℝ | 7 / 8 < |y - r₀|} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
      have hev_χ : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU_open.mem_nhds hx_out] with y hy
        exact unitBumpInterval_eq_zero (le_of_lt hy)
      have hev_χ' : deriv χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU_open.mem_nhds hx_out] with y hy
        have hloc : χ =ᶠ[𝓝 y] 0 := by
          filter_upwards [hU_open.mem_nhds hy] with z hz
          exact unitBumpInterval_eq_zero (le_of_lt hz)
        rw [hloc.deriv_eq]; simp
      dsimp only [χ, cl] at hev_χ hev_χ' ⊢
      rw [hev_χ.eq_of_nhds, hev_χ'.eq_of_nhds, hev_χ'.deriv_eq]
      simp
  have hhyps := c21_hyps_of_contDiff3 hu_cd
  have hinterp := holderBound_val_grad_of_c21 hR₀ hT hα₀.le hα₁.le hhyps.1 hhyps.2.1 hhyps.2.2.1
    hhyps.2.2.2.1 hhyps.2.2.2.2.1 hhyps.2.2.2.2.2
    (fun x hx t ht ↦ abs_le.mpr ⟨by linarith [hu_low x hx t ht], hu_up x hx t ht⟩)
    hux_bd hut_bd huxx_bd
  have hd_clamp : ∀ p q : ParabolicSpaceTime.slab (E := ℝ) 0 T,
      dist (ParabolicSpaceTime.ofCoords (cl (p : ParabolicSpaceTime ℝ).space)
          (p : ParabolicSpaceTime ℝ).time)
        (ParabolicSpaceTime.ofCoords (cl (q : ParabolicSpaceTime ℝ).space)
          (q : ParabolicSpaceTime ℝ).time) ≤ dist p q := fun p q ↦ by
    rw [Subtype.dist_eq, ParabolicSpaceTime.dist_ofCoords, ParabolicSpaceTime.dist_eq]
    exact add_le_add (by simpa [Real.dist_eq] using hcl_lip _ _) le_rfl
  let H_u := 2 * M + M₁ + M_t
  let H_ux := 2 * M₁ + 2 * M_t + 3 * M₂
  let H_χ1 := 2 * C₂ + 2 * (2 * C₁)
  let H_χ2 := C₃ + 2 * C₂
  have hu_cl_hold : HolderWith ⟨H_u, by dsimp [H_u]; positivity⟩ α
      (fun p : ParabolicSpaceTime.slab (E := ℝ) 0 T ↦
        u (cl (p : ParabolicSpaceTime ℝ).space) (p : ParabolicSpaceTime ℝ).time) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hp := (hinterp (cl (p : ParabolicSpaceTime ℝ).space)
      (hcl_memR (p : ParabolicSpaceTime ℝ).space) (p : ParabolicSpaceTime ℝ).time
      (ParabolicSpaceTime.mem_slab.mp p.2) (cl (q : ParabolicSpaceTime ℝ).space)
      (hcl_memR (q : ParabolicSpaceTime ℝ).space) (q : ParabolicSpaceTime ℝ).time
      (ParabolicSpaceTime.mem_slab.mp q.2)).1
    have hpow := Real.rpow_le_rpow dist_nonneg (hd_clamp p q) α.coe_nonneg
    rw [Real.dist_eq]
    exact hp.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hux_cl_hold : HolderWith ⟨H_ux, by dsimp [H_ux]; positivity⟩ α
      (fun p : ParabolicSpaceTime.slab (E := ℝ) 0 T ↦
        deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time)
          (cl (p : ParabolicSpaceTime ℝ).space)) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hp := (hinterp (cl (p : ParabolicSpaceTime ℝ).space)
      (hcl_memR (p : ParabolicSpaceTime ℝ).space) (p : ParabolicSpaceTime ℝ).time
      (ParabolicSpaceTime.mem_slab.mp p.2) (cl (q : ParabolicSpaceTime ℝ).space)
      (hcl_memR (q : ParabolicSpaceTime ℝ).space) (q : ParabolicSpaceTime ℝ).time
      (ParabolicSpaceTime.mem_slab.mp q.2)).2
    have hpow := Real.rpow_le_rpow dist_nonneg (hd_clamp p q) α.coe_nonneg
    rw [Real.dist_eq]
    exact hp.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hχ1_hold : HolderWith ⟨H_χ1, by dsimp [H_χ1]; positivity⟩ α
      (fun p : ParabolicSpaceTime.slab (E := ℝ) 0 T ↦
        2 * deriv χ (p : ParabolicSpaceTime ℝ).space) := by
    have h1 : HolderWith ⟨H_χ1, by dsimp [H_χ1]; positivity⟩ α (fun x ↦ 2 * deriv χ x) :=
      holderWith_of_deriv_le_abs_le_loc (by positivity) (by positivity)
        ((hχ1_cd.differentiable (by simp)).const_mul 2)
        (fun x ↦ by
          rw [deriv_const_mul _ (hχ1_cd.differentiable (by simp) x), abs_mul,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hχ_bd r₀ x).2.1 zero_le_two)
        (fun x ↦ by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hχ_bd r₀ x).1 zero_le_two)
        hα₁.le
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hsp : dist (p : ParabolicSpaceTime ℝ).space (q : ParabolicSpaceTime ℝ).space ≤
        dist p q := by
      rw [Subtype.dist_eq]
      exact ParabolicSpaceTime.dist_space_le (p : ParabolicSpaceTime ℝ) q
    exact (h1.dist_le _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hsp α.coe_nonneg) (NNReal.coe_nonneg _))
  have hχ2_hold : HolderWith ⟨H_χ2, by dsimp [H_χ2]; positivity⟩ α
      (fun p : ParabolicSpaceTime.slab (E := ℝ) 0 T ↦
        deriv (deriv χ) (p : ParabolicSpaceTime ℝ).space) := by
    have h1 : HolderWith ⟨H_χ2, by dsimp [H_χ2]; positivity⟩ α (deriv (deriv χ)) :=
      holderWith_of_deriv_le_abs_le_loc hC₃ hC₂ (hχ2_cd.differentiable (by simp))
        (fun x ↦ (hχ_bd r₀ x).2.2) (fun x ↦ (hχ_bd r₀ x).2.1) hα₁.le
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hsp : dist (p : ParabolicSpaceTime ℝ).space (q : ParabolicSpaceTime ℝ).space ≤
        dist p q := by
      rw [Subtype.dist_eq]
      exact ParabolicSpaceTime.dist_space_le (p : ParabolicSpaceTime ℝ) q
    exact (h1.dist_le _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hsp α.coe_nonneg) (NNReal.coe_nonneg _))
  have hg1_hold : HolderWith ⟨K_g, by dsimp [K_g]; positivity⟩ α g1 := by
    have hp1 := holderWith_mul_of_bounds_loc (Ma := ⟨2 * C₁, by positivity⟩) (Mb := ⟨M₁, hM₁⟩)
      hχ1_hold hux_cl_hold
      (fun p ↦ by
        change |2 * deriv χ (p : ParabolicSpaceTime ℝ).space| ≤ 2 * C₁
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hχ_bd r₀ _).1 zero_le_two)
      (fun p ↦ hux_bd _ (hcl_memR _) _ (ParabolicSpaceTime.mem_slab.mp p.2))
    have hp2 := holderWith_mul_of_bounds_loc (Ma := ⟨C₂, hC₂⟩) (Mb := ⟨M, hM_pos.le⟩)
      hχ2_hold hu_cl_hold
      (fun p ↦ (hχ_bd r₀ _).2.1)
      (fun p ↦ by
        let xp := (p : ParabolicSpaceTime ℝ).space
        let tp := (p : ParabolicSpaceTime ℝ).time
        have hmem := hcl_memR xp
        have ht := ParabolicSpaceTime.mem_slab.mp p.2
        change |u (cl xp) tp| ≤ M
        exact abs_le.mpr ⟨by linarith [hm, hmM, hu_low (cl xp) hmem tp ht],
          hu_up (cl xp) hmem tp ht⟩)
    refine (holderWith_add_loc hp1 hp2).mono (NNReal.coe_le_coe.mp ?_)
    dsimp [K_g, H_u, H_ux, H_χ1, H_χ2]; rfl
  have hgeucl_hold : HolderWith ⟨K_g, by dsimp [K_g]; positivity⟩ α
      (fun p : ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T ↦
        g1 (ParabolicSpaceTime.slabSpaceMap
          (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p)) := by
    have hmap_lip := ParabolicSpaceTime.lipschitzWith_slabSpaceMap (a := 0) (b := T)
      realToEuclFin1.symm.isometry.lipschitzWith
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    have hsp := hmap_lip.dist_le_mul p q
    rw [max_self, NNReal.coe_one, one_mul] at hsp
    exact (hg1_hold.dist_le _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hsp α.coe_nonneg) (NNReal.coe_nonneg _))
  have hg1_bd : ∀ p, |g1 p| ≤ B_g := fun p ↦ by
    dsimp [g1, B_g]
    let x := (p : ParabolicSpaceTime ℝ).space
    let t := (p : ParabolicSpaceTime ℝ).time
    have hmem := hcl_memR x
    have ht := ParabolicSpaceTime.mem_slab.mp p.2
    have hux := hux_bd (cl x) hmem t ht
    have hu_bd : |u (cl x) t| ≤ M :=
      abs_le.mpr ⟨by linarith [hm, hmM, hu_low (cl x) hmem t ht], hu_up (cl x) hmem t ht⟩
    calc |2 * deriv χ x * deriv (fun y ↦ u y t) (cl x) + deriv (deriv χ) x * u (cl x) t|
        ≤ 2 * |deriv χ x| * |deriv (fun y ↦ u y t) (cl x)| +
            |deriv (deriv χ) x| * |u (cl x) t| := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_assoc]; rfl
      _ ≤ (2 * C₁) * M₁ + C₂ * M := by
        gcongr
        · exact (hχ_bd r₀ x).1
        · exact (hχ_bd r₀ x).2.1
  have hK_a : 0 ≤ K_a := by dsimp [K_a]; positivity
  have ha_hold : HolderWith ⟨K_a, hK_a⟩ α a :=
    a.holderWith_nnnorm.mono (by exact_mod_cast ha_norm)
  let K_L : ℝ≥0 := ⟨(1 / m) * K_g + B_g * K_a, by dsimp [B_g, K_g]; positivity⟩
  have hLw_hold : HolderWith K_L α L_w := by
    have h_lam_nn : 0 ≤ 1 / (M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ)) := by positivity
    have h_inv_nn : 0 ≤ 1 / m := by positivity
    have hmul := holderWith_mul_of_bounds_loc (Ma := ⟨1 / m, h_inv_nn⟩)
      (Mb := ⟨B_g, by dsimp [B_g]; positivity⟩) ha_hold hgeucl_hold
      (fun p ↦ by
        change |a p| ≤ 1 / m
        exact abs_le.mpr ⟨by linarith [(ha_bd p).1, h_lam_nn, h_inv_nn], (ha_bd p).2⟩)
      (fun p ↦ hg1_bd _)
    have hneg : HolderWith K_L α _ := (holderWith_neg_loc hmul).mono
      (NNReal.coe_le_coe.mp (by dsimp [K_L]; rfl))
    have heq_fun : (fun p ↦ -(a p * g1 (ParabolicSpaceTime.slabSpaceMap
        (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p))) = L_w :=
      funext fun p ↦ (hLw_eq p).symm
    rwa [heq_fun] at hneg
  have hLw_bd : ∀ p, ‖L_w p‖ ≤ (1 / m) * B_g := fun p ↦ by
    rw [hLw_eq p, Real.norm_eq_abs, abs_neg, abs_mul]
    have h_lam_nn : 0 ≤ 1 / (M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ)) := by positivity
    have h_inv_nn : 0 ≤ 1 / m := by positivity
    have ha_p : |a p| ≤ 1 / m :=
      abs_le.mpr ⟨by linarith [(ha_bd p).1, h_lam_nn, h_inv_nn], (ha_bd p).2⟩
    exact mul_le_mul ha_p (hg1_bd _) (abs_nonneg _) (by positivity)
  exact HolderSpace.norm_le_of_norm_le_of_holderWith (by dsimp [B_g]; positivity) hLw_bd hLw_hold

/-! ### 2. Main Localized Parabolic `C^{2,α}` Cutoff Estimate -/

/-- **Uniform localized parabolic `C^{2,α}` estimate**: multiplying
`u(Real.clampIcc (r₀ - 1) (r₀ + 1) x, t)` by `unitBumpInterval r₀ x` yields
`v ∈ ParabolicC2HolderSpace α ℝ ℝ hT` equal to `u` on `[r₀ - 5 / 8, r₀ + 5 / 8] × [0, T]` and `0`
for `|x - r₀| ≥ 7 / 8`, with `‖v‖ ≤ C_loc` where `C_loc` depends ONLY on
`(α, m, M, M₁, M_t, M₂, B₀)` (independent of `R₀, r₀, T`). -/
theorem finiteInterval_uniform_parabolicC2_cutoff_bound
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {m M M₁ M_t M₂ B₀ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hM₁ : 0 ≤ M₁) (hMt : 0 ≤ M_t) (hM₂ : 0 ≤ M₂) (hB₀ : 0 ≤ B₀) :
    ∃ C_loc : ℝ, 0 < C_loc ∧ ∀ {R₀ r₀ T : ℝ}, 1 ≤ R₀ → |r₀| + 1 ≤ R₀ → ∀ (hT : 0 < T)
      (u₀ : TauCeti.CkHolderSpace 2 α ℝ ℝ), ‖u₀‖ ≤ B₀ → ∀ {u : ℝ → ℝ → ℝ},
      (∀ z ∈ Set.Icc (-R₀) R₀ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, m ≤ u x t) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, u x t ≤ M) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (u x) t| ≤ M_t) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T,
        |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂) →
      (∀ x ∈ Set.Icc (r₀ - 1) (r₀ + 1), u x 0 = u₀ x) →
      (∀ x ∈ Set.Ioo (r₀ - 1) (r₀ + 1), ∀ t ∈ Set.Ioo 0 T,
        -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) →
      ∃ v : TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT,
        ‖v‖ ≤ C_loc ∧
        (∀ x ∈ Set.Icc (r₀ - 5 / 8) (r₀ + 5 / 8), ∀ t : Set.Icc 0 T,
          v (TauCeti.ParabolicSpaceTime.slabMk x t) = u x t) ∧
        (∀ x : ℝ, ∀ t : Set.Icc 0 T, |x - r₀| ≥ 7 / 8 →
          v (TauCeti.ParabolicSpaceTime.slabMk x t) = 0) := by
  have hM_pos : 0 < M := hm.trans_le hmM
  let lam : ℝ := 1 / (M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ))
  let Lam : ℝ := 1 / m
  let K_a : ℝ := 1 / m + (1 / m ^ 2) * (2 * M + M₁ + M_t) +
    (3 / m) * (2 * M₁ + 2 * M_t + 3 * M₂)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hK_a : 0 ≤ K_a := by dsimp [K_a]; positivity
  obtain ⟨C_sch, hC_sch, h_sch⟩ :=
    open PaperLib.Analysis.ParabolicCauchyRegularity in
    exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global
      (ι := Fin 1) (α := α) hα₀ hα₁ hlam_pos (Lam := Lam) hK_a
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hχ_bd⟩ := unitBumpInterval_deriv_bounds
  obtain ⟨C_χ, hC_χ, hχ_ck_ex⟩ := unitBumpInterval_ckHolder_exists hα₁.le
  let B_g : ℝ := (2 * C₁) * M₁ + C₂ * M
  let K_g : ℝ := ((2 * C₁) * (2 * M₁ + 2 * M_t + 3 * M₂) + M₁ * (2 * C₂ + 2 * (2 * C₁))) +
    (C₂ * (2 * M + M₁ + M_t) + M * (C₃ + 2 * C₂))
  let B_tr : ℝ := 36 * C_χ * B₀
  let C_loc : ℝ := C_sch * (((1 / m) * B_g + ((1 / m) * K_g + B_g * K_a)) + B_tr + M)
  have hC_loc_pos : 0 < C_loc := by
    have h1 : 0 ≤ (1 / m) * B_g := by dsimp [B_g]; positivity
    have h2 : 0 ≤ (1 / m) * K_g + B_g * K_a := by dsimp [K_g, B_g]; positivity
    have h3 : 0 ≤ B_tr := by dsimp [B_tr]; positivity
    dsimp [C_loc]; exact mul_pos hC_sch (by linarith)
  refine ⟨C_loc, hC_loc_pos, fun {R₀ r₀ T} hR₀ hr₀ hT u₀ hu₀_bd {u} hu_cd hu_low hu_up hux_bd
      hut_bd huxx_bd hu_init hu_pde ↦ ?_⟩
  obtain ⟨w1, hw1_val, hw1_t, hw1_xx⟩ := cutoffProdParabolicC2 hα₀ hα₁.le hr₀ hT hu_cd
  let w_eucl : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ hT :=
    ParabolicC2HolderSpace.compSpatialL α ℝ hT realToEuclFin1.symm.toContinuousLinearMap w1
  obtain ⟨a, ha_bd, ha_eq, ha_norm⟩ := clampedGcfDiffusivity_holder_exists hα₀ hα₁.le hR₀ hT hm
    hu_cd hu_low hu_up hux_bd hut_bd huxx_bd
  let aMat : Fin 1 → Fin 1 →
      HolderSpace α (ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
    fun _ _ ↦ a
  have ha_par : ParabolicC2HolderSpace.IsUniformlyParabolic aMat lam Lam := by
    rw [ParabolicC2HolderSpace.isUniformlyParabolic_iff]
    refine ⟨hlam_pos, fun p ξ ↦ ?_⟩
    have hquad : (Matrix.of fun i j ↦ aMat i j p).toQuadraticForm' ξ = a p * ‖ξ‖ ^ 2 := by
      simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply, Fin.isValue, aMat]
      have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]
      rw [hnorm]; ring
    rw [hquad]
    exact ⟨mul_le_mul_of_nonneg_right (ha_bd p).1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right (ha_bd p).2 (sq_nonneg _)⟩
  have h_eucl_bd := h_sch hT aMat 0 0 ha_par (fun _ _ ↦ ha_norm) (fun _ ↦ by simp [hK_a])
    (by simp [hK_a]) w_eucl
  have hval_bd : ‖ParabolicC2HolderSpace.valueL w_eucl‖ ≤ M := by
    refine (BoundedContinuousFunction.norm_le hM_pos.le).mpr fun p ↦ ?_
    rw [ParabolicC2HolderSpace.valueL_apply, Real.norm_eq_abs]
    let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0
    have hwe : w_eucl p = w1 (ParabolicSpaceTime.slabMk x (ParabolicSpaceTime.slabTime p)) := by
      simp only [w_eucl, ParabolicC2HolderSpace.compSpatialL_apply]
      congr 1
      nth_rw 1 [← ParabolicSpaceTime.slabMk_space_slabTime p]
      rw [ParabolicSpaceTime.slabSpaceMap_slabMk]
      congr 1
      exact realToEuclFin1_symm_apply _
    rw [hwe, hw1_val x (ParabolicSpaceTime.slabTime p)]
    have hsub_Icc : Set.Icc (r₀ - 1) (r₀ + 1) ⊆ Set.Icc (-R₀) R₀ := fun y hy ↦ by
      have ha := abs_le.mp (by linarith [hr₀] : |r₀| ≤ R₀ - 1)
      exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
    have hcl := hsub_Icc (Real.clampIcc_mem_Icc (by linarith : r₀ - 1 ≤ r₀ + 1) x)
    have hχ_abs : |unitBumpInterval r₀ x| ≤ 1 := abs_le.mpr
      ⟨by linarith [(unitBumpInterval_mem_Icc r₀ x).1], (unitBumpInterval_mem_Icc r₀ x).2⟩
    have hu_bd :
        |u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) (ParabolicSpaceTime.slabTime p).1| ≤ M :=
      abs_le.mpr ⟨by linarith [hm, hmM, hu_low _ hcl _ (ParabolicSpaceTime.slabTime p).2],
        hu_up _ hcl _ (ParabolicSpaceTime.slabTime p).2⟩
    calc |unitBumpInterval r₀ x * u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) _|
        = |unitBumpInterval r₀ x| * |u (Real.clampIcc (r₀ - 1) (r₀ + 1) x) _| := abs_mul _ _
      _ ≤ 1 * M := mul_le_mul hχ_abs hu_bd (abs_nonneg _) zero_le_one
      _ = M := one_mul _
  have htrace_bd :=
    cutoffProdParabolicC2_trace_norm_le hα₁ hC_χ hχ_ck_ex hT u₀ hu₀_bd hu_init w1 hw1_val
  have hop_bd := cutoffProdParabolicC2_op_norm_le hα₀ hα₁ hm hmM hM₁ hMt hM₂ hC₁ hC₂ hC₃ hχ_bd
    hR₀ hr₀ hT hu_cd hu_low hu_up hux_bd hut_bd huxx_bd hu_pde a ha_bd ha_eq ha_norm w1 hw1_t
    hw1_xx
  have hw_eucl_norm : ‖w_eucl‖ ≤ C_loc := by
    have h1 : ‖ParabolicC2HolderSpace.euclideanParabolicOperatorL hα₁.le aMat 0 0 w_eucl‖ +
        ‖w_eucl.spatialTrace ⟨0, left_mem_Icc.mpr hT.le⟩‖ +
        ‖ParabolicC2HolderSpace.valueL w_eucl‖ ≤
        ((1 / m) * B_g + ((1 / m) * K_g + B_g * K_a)) + B_tr + M :=
      add_le_add (add_le_add hop_bd htrace_bd) hval_bd
    exact h_eucl_bd.trans ((mul_le_mul_of_nonneg_left h1 hC_sch.le).trans_eq rfl)
  have hw1_le_weucl : ‖w1‖ ≤ ‖w_eucl‖ := by
    have hsymm_eq : w1 = ParabolicC2HolderSpace.compSpatialL α ℝ hT
        realToEuclFin1.toContinuousLinearMap w_eucl := by
      ext p; simp [w_eucl]
    have hnorm_e : ‖realToEuclFin1.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖realToEuclFin1 x‖ ≤ 1 * ‖x‖
        rw [realToEuclFin1.norm_map, one_mul]
    have hcomp_op := ParabolicC2HolderSpace.norm_compSpatialL_le_of_norm_le α ℝ hT
      (le_refl (1 : ℝ)) hnorm_e
    rw [one_pow, Real.one_rpow, mul_one] at hcomp_op
    rw [hsymm_eq]
    have hle := (ParabolicC2HolderSpace.compSpatialL α ℝ hT
      realToEuclFin1.toContinuousLinearMap).le_of_opNorm_le hcomp_op w_eucl
    rw [one_mul] at hle
    linarith [hle]
  refine ⟨w1, hw1_le_weucl.trans hw_eucl_norm, fun x hx t ↦ ?_, fun x t hx ↦ ?_⟩
  · have h_abs : |x - r₀| ≤ 5 / 8 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h_mem : x ∈ Set.Icc (r₀ - 1) (r₀ + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hw1_val x t, unitBumpInterval_eq_one h_abs, Real.clampIcc_of_mem_Icc h_mem, one_mul]
  · rw [hw1_val x t, unitBumpInterval_eq_zero hx, zero_mul]

/-! ### 3. Uniform `C^{2,α}` Patching Corollary on `[-R₀', R₀'] × [0, T]` -/

/-- **Uniform parabolic `C^{2,α}` patching corollary**: on `[-R₀', R₀'] × [0, T]` with `0 ≤ R₀'`
and `R₀' + 1 ≤ R₀`, `u_t` and `u_{xx}` satisfy `α`-Hölder estimates with a constant `C_glob > 0`
depending ONLY on `(α, m, M, M₁, M_t, M₂, B₀)`, completely independent of `(R₀, R₀', T)`. -/
theorem finiteInterval_uniform_c2alpha_on_interval
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {m M M₁ M_t M₂ B₀ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hM₁ : 0 ≤ M₁) (hMt : 0 ≤ M_t) (hM₂ : 0 ≤ M₂) (hB₀ : 0 ≤ B₀) :
    ∃ C_glob : ℝ, 0 < C_glob ∧ ∀ {R₀ R₀' T : ℝ}, 0 ≤ R₀' → R₀' + 1 ≤ R₀ → 0 < T →
      ∀ (u₀ : TauCeti.CkHolderSpace 2 α ℝ ℝ), ‖u₀‖ ≤ B₀ → ∀ {u : ℝ → ℝ → ℝ},
      (∀ z ∈ Set.Icc (-R₀) R₀ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, m ≤ u x t) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, u x t ≤ M) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (u x) t| ≤ M_t) →
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T,
        |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂) →
      (∀ x ∈ Set.Icc (-R₀) R₀, u x 0 = u₀ x) →
      (∀ x ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Ioo 0 T,
        -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) →
      ∀ x₁ ∈ Set.Icc (-R₀') R₀', ∀ t₁ ∈ Set.Icc 0 T,
        ∀ x₂ ∈ Set.Icc (-R₀') R₀', ∀ t₂ ∈ Set.Icc 0 T,
          |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤ C_glob *
            dist (ParabolicSpaceTime.ofCoords x₁ t₁)
              (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) ∧
          |deriv (deriv (fun y ↦ u y t₁)) x₁ - deriv (deriv (fun y ↦ u y t₂)) x₂| ≤ C_glob *
            dist (ParabolicSpaceTime.ofCoords x₁ t₁)
              (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := by
  obtain ⟨C_loc, hC_loc, hloc⟩ := finiteInterval_uniform_parabolicC2_cutoff_bound hα₀ hα₁ hm hmM
    hM₁ hMt hM₂ hB₀
  refine ⟨C_loc + 2 * M_t + 2 * M₂, by linarith, fun {R₀ R₀' T} hR₀' hR₀ hT u₀ hu₀_bd {u}
      hu_cd hu_low hu_up hux_bd hut_bd huxx_bd hu_init hu_pde x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦ ?_⟩
  have hR₀1 : 1 ≤ R₀ := by linarith
  have hR₀'sub : Set.Icc (-R₀') R₀' ⊆ Set.Icc (-R₀) R₀ := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set d := dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂)
  rcases le_or_gt |x₁ - x₂| 1 with hdx | hdx
  · let r₀ : ℝ := (x₁ + x₂) / 2
    have hr₀ : |r₀| + 1 ≤ R₀ := by
      have ha₁ : |x₁| ≤ R₀' := abs_le.mpr hx₁
      have ha₂ : |x₂| ≤ R₀' := abs_le.mpr hx₂
      have har : |r₀| ≤ R₀' := by
        dsimp [r₀]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [abs_add_le x₁ x₂]
      linarith
    have hr₀_sub_Icc : Set.Icc (r₀ - 1) (r₀ + 1) ⊆ Set.Icc (-R₀) R₀ := fun y hy ↦ by
      have ha := abs_le.mp (by linarith [hr₀] : |r₀| ≤ R₀ - 1)
      exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
    have hr₀_sub_Ioo : Set.Ioo (r₀ - 1) (r₀ + 1) ⊆ Set.Ioo (-R₀) R₀ := fun y hy ↦ by
      have ha := abs_le.mp (by linarith [hr₀] : |r₀| ≤ R₀ - 1)
      exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
    obtain ⟨v, hv_norm, hv_eq, -⟩ := hloc hR₀1 hr₀ hT u₀ hu₀_bd hu_cd hu_low hu_up hux_bd hut_bd
      huxx_bd (fun x hx ↦ hu_init x (hr₀_sub_Icc hx))
      (fun x hx t ht ↦ hu_pde x (hr₀_sub_Ioo hx) t ht)
    have hx₁_oo : x₁ ∈ Set.Ioo (r₀ - 5 / 8) (r₀ + 5 / 8) := by
      have hd' := abs_le.mp hdx; dsimp [r₀]; constructor <;> linarith
    have hx₂_oo : x₂ ∈ Set.Ioo (r₀ - 5 / 8) (r₀ + 5 / 8) := by
      have hd' := abs_le.mp hdx; dsimp [r₀]; constructor <;> linarith
    have hut_eq : ∀ x ∈ Set.Ioo (r₀ - 5 / 8) (r₀ + 5 / 8), ∀ (t : Set.Icc (0 : ℝ) T),
        deriv (u x) t.1 =
          ParabolicC2HolderSpace.timeDerivL v (ParabolicSpaceTime.slabMk x t) := by
      intro x hx t
      have hxR : x ∈ Set.Icc (-R₀) R₀ := hr₀_sub_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcd := hu_cd (x, t.1) ⟨hxR, t.2⟩
      have hu_d : HasDerivWithinAt (u x) (deriv (u x) t.1) (Set.Icc 0 T) t.1 := by
        have hcomp : ContDiffAt ℝ 3 (u x) t.1 :=
          hcd.comp t.1 (contDiffAt_const.prodMk contDiffAt_id)
        exact (hcomp.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
      have hv_d : HasDerivWithinAt (u x)
          (ParabolicC2HolderSpace.timeDerivL v (ParabolicSpaceTime.slabMk x t))
          (Set.Icc 0 T) t.1 := by
        refine (v.hasTimeDerivWithinAt x t).congr (fun s hs ↦ ?_) ?_
        · rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le _ x ⟨s, hs⟩,
            ParabolicC2HolderSpace.valueL_apply]
          exact (hv_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨s, hs⟩).symm
        · rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le,
            ParabolicC2HolderSpace.valueL_apply]
          exact (hv_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩ t).symm
      have huniq := uniqueDiffOn_Icc hT t.1 t.2
      rw [← hu_d.derivWithin huniq, ← hv_d.derivWithin huniq]
    have huxx_eq : ∀ x ∈ Set.Ioo (r₀ - 5 / 8) (r₀ + 5 / 8), ∀ (t : Set.Icc (0 : ℝ) T),
        deriv (deriv (fun y ↦ u y t.1)) x =
          ParabolicC2HolderSpace.spatialSecondFDerivL v (ParabolicSpaceTime.slabMk x t) 1 1 := by
      intro x hx t
      have hev2 : (fun y ↦ deriv (fun z ↦ u z t.1) y) =ᶠ[𝓝 x]
          fun y ↦ ParabolicC2HolderSpace.spatialFDerivL v (ParabolicSpaceTime.slabMk y t) 1 := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        have hev_y : (fun z ↦ u z t.1) =ᶠ[𝓝 y] fun z ↦ v (ParabolicSpaceTime.slabMk z t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          exact (hv_eq z ⟨by linarith [hz.1], by linarith [hz.2]⟩ t).symm
        rw [hev_y.deriv_eq]
        exact (v.hasSpatialFDerivAt t y).hasDerivAt.deriv
      have hd2 : HasDerivAt
          (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL v (ParabolicSpaceTime.slabMk y t) 1)
          (ParabolicC2HolderSpace.spatialSecondFDerivL v
            (ParabolicSpaceTime.slabMk x t) 1 1) x := by
        have h1 : HasDerivAt
            (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL v (ParabolicSpaceTime.slabMk y t))
            (ParabolicC2HolderSpace.spatialSecondFDerivL v
              (ParabolicSpaceTime.slabMk x t) 1) x :=
          (v.hasSpatialSecondFDerivAt t x).hasDerivAt
        simpa using h1.clm_apply (hasDerivAt_const x (1 : ℝ))
      rw [hev2.deriv_eq, hd2.deriv]
    let p₁ : ParabolicSpaceTime.slab (E := ℝ) 0 T := ParabolicSpaceTime.slabMk x₁ ⟨t₁, ht₁⟩
    let p₂ : ParabolicSpaceTime.slab (E := ℝ) 0 T := ParabolicSpaceTime.slabMk x₂ ⟨t₂, ht₂⟩
    have hdp : dist p₁ p₂ = d := by
      simp only [p₁, p₂, d, Subtype.dist_eq, ParabolicSpaceTime.dist_eq,
        ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk,
        ParabolicSpaceTime.space_ofCoords, ParabolicSpaceTime.time_ofCoords]
    have hdt : |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤ C_loc * d ^ (α : ℝ) := by
      rw [hut_eq x₁ hx₁_oo ⟨t₁, ht₁⟩, hut_eq x₂ hx₂_oo ⟨t₂, ht₂⟩, ← Real.dist_eq]
      have h1 := (ParabolicC2HolderSpace.timeDerivL v).holderWith_nnnorm.dist_le p₁ p₂
      have h2 : ‖ParabolicC2HolderSpace.timeDerivL v‖ ≤ C_loc :=
        (v.norm_timeDerivL_le).trans hv_norm
      rw [hdp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _))
    have hdxx : |deriv (deriv (fun y ↦ u y t₁)) x₁ - deriv (deriv (fun y ↦ u y t₂)) x₂| ≤
        C_loc * d ^ (α : ℝ) := by
      rw [huxx_eq x₁ hx₁_oo ⟨t₁, ht₁⟩, huxx_eq x₂ hx₂_oo ⟨t₂, ht₂⟩]
      let H₁ := ParabolicC2HolderSpace.spatialSecondFDerivL v p₁
      let H₂ := ParabolicC2HolderSpace.spatialSecondFDerivL v p₂
      have hop : |H₁ 1 1 - H₂ 1 1| ≤ ‖H₁ - H₂‖ := by
        rw [show H₁ 1 1 - H₂ 1 1 = (H₁ - H₂) 1 1 by simp, ← Real.norm_eq_abs]
        simpa [Real.norm_eq_abs] using (H₁ - H₂).le_opNorm₂ (1 : ℝ) (1 : ℝ)
      have h1 := (ParabolicC2HolderSpace.spatialSecondFDerivL v).holderWith_nnnorm.dist_le p₁ p₂
      rw [dist_eq_norm, hdp] at h1
      have h2 : ‖ParabolicC2HolderSpace.spatialSecondFDerivL v‖ ≤ C_loc :=
        (v.norm_spatialSecondFDerivL_le).trans hv_norm
      exact hop.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _)))
    have hpow_nn : 0 ≤ d ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    exact ⟨hdt.trans (mul_le_mul_of_nonneg_right (by linarith [hMt, hM₂]) hpow_nn),
      hdxx.trans (mul_le_mul_of_nonneg_right (by linarith [hMt, hM₂]) hpow_nn)⟩
  · have h1_le_d : 1 ≤ d := by
      rw [show d = |x₁ - x₂| + Real.sqrt |t₁ - t₂| by
        dsimp [d]; rw [ParabolicSpaceTime.dist_ofCoords, Real.dist_eq]]
      linarith [Real.sqrt_nonneg |t₁ - t₂|]
    have h1_pow : 1 ≤ d ^ (α : ℝ) := Real.one_le_rpow h1_le_d α.coe_nonneg
    have hdt : |deriv (u x₁) t₁ - deriv (u x₂) t₂| ≤ 2 * M_t := by
      have h1 := hut_bd x₁ (hR₀'sub hx₁) t₁ ht₁
      have h2 := hut_bd x₂ (hR₀'sub hx₂) t₂ ht₂
      exact (abs_sub _ _).trans (by linarith)
    have hdxx : |deriv (deriv (fun y ↦ u y t₁)) x₁ - deriv (deriv (fun y ↦ u y t₂)) x₂| ≤
        2 * M₂ := by
      have h1 := huxx_bd x₁ (hR₀'sub hx₁) t₁ ht₁
      have h2 := huxx_bd x₂ (hR₀'sub hx₂) t₂ ht₂
      exact (abs_sub _ _).trans (by linarith)
    refine ⟨hdt.trans ?_, hdxx.trans ?_⟩
    · calc 2 * M_t ≤ C_loc + 2 * M_t + 2 * M₂ := by linarith [hC_loc, hM₂]
        _ = (C_loc + 2 * M_t + 2 * M₂) * 1 := (mul_one _).symm
        _ ≤ (C_loc + 2 * M_t + 2 * M₂) * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left h1_pow (by linarith [hC_loc, hMt, hM₂])
    · calc 2 * M₂ ≤ C_loc + 2 * M_t + 2 * M₂ := by linarith [hC_loc, hMt]
        _ = (C_loc + 2 * M_t + 2 * M₂) * 1 := (mul_one _).symm
        _ ≤ (C_loc + 2 * M_t + 2 * M₂) * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left h1_pow (by linarith [hC_loc, hMt, hM₂])

end

end Papers.arxiv_2401_02768
