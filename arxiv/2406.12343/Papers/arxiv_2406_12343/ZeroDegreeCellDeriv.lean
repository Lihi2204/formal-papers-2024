module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v2,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.ZeroDegreeSecondDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Cellwise `C^2` Decomposition of $K (I - P_{n, 0}) x$ for Zero-Degree Superconvergence

This module establishes the cellwise second-derivative identity and Lipschitz/Taylor estimates
for $w := K (I - P_{n, 0}) x$ on each uniform subinterval $[t_k, t_{k+1}]$ needed in the $r = 0$
case of Proposition 3 of Rakshit, Shukla, and Rane (`arXiv:2406.12343v2`).

By decomposing $u := (I - P_{n, 0}) x$ into a continuous cell-truncated piece
`cellTruncContMap` supported near $[t_k, t_{k+1}]$ plus a residual vanishing a.e. on
$[t_k, t_{k+1}]$, we obtain the exact cellwise derivative of $w'$ inside $[t_k, t_{k+1}]$:
$$w''_{\mathrm{cell}}(t) = \bigl(\partial_s \kappa_1(t, t) - \partial_s \kappa_2(t, t)\bigr)
  \bigl(x(t) - x(m_k)\bigr) + \text{smooth second-derivative integral}.$$

## Main declarations

* `Papers.arxiv_2406_12343.greenJumpCoeff`: diagonal normal-derivative jump coefficient
  $\partial_s \kappa_1(t, t) - \partial_s \kappa_2(t, t)$.
* `Papers.arxiv_2406_12343.greenSecondDerivTerm`: smooth second-derivative integral of
  $K u$ at $t$.
* `Papers.arxiv_2406_12343.hasDerivWithinAt_derivWithin_greenFredholmFromLpCLM_cell`:
  cellwise `HasDerivWithinAt` formula for $w'$ on $[t_k, t_{k+1}]$.
* `Papers.arxiv_2406_12343.abs_greenJumpCoeff_le`,
  `Papers.arxiv_2406_12343.abs_greenJumpCoeff_sub_le`,
  `Papers.arxiv_2406_12343.abs_greenSecondDerivTerm_sub_le`,
  `Papers.arxiv_2406_12343.abs_iccExtend_sub_linear_le`: Lipschitz and Taylor bounds.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v2`), Section 3 (`\label{p3}`,
  lines 695--758): cellwise second-order regularity of $K (I - P_{n, 0}) x$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal Polynomial

namespace Papers.arxiv_2406_12343

private abbrev LpUnitIcc : Type := Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))

private def cellTruncContMap (a b m : ℝ) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun s := Set.IccExtend zero_le_one x (max a (min b s.1)) - Set.IccExtend zero_le_one x m
  continuous_toFun :=
    (x.continuous.Icc_extend'.comp
      (continuous_const.max (continuous_const.min continuous_subtype_val))).sub
      continuous_const

private lemma cellTruncContMap_iccExtend_of_mem {a b : ℝ} (m : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Set.IccExtend zero_le_one (cellTruncContMap a b m x) t =
      Set.IccExtend zero_le_one x t - Set.IccExtend zero_le_one x m := by
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
  rw [Set.IccExtend_of_mem zero_le_one _ ht01]
  change Set.IccExtend zero_le_one x (max a (min b t)) - Set.IccExtend zero_le_one x m = _
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Diagonal first-derivative jump coefficient
`partialDeriv2D 1 0 κ₁ lowerTriangle (t, t) - partialDeriv2D 1 0 κ₂ upperTriangle (t, t)`. -/
def greenJumpCoeff (κ₁ κ₂ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  partialDeriv2D 1 0 κ₁ lowerTriangle (t, t) - partialDeriv2D 1 0 κ₂ upperTriangle (t, t)

/-- Definitional formula for `Papers.arxiv_2406_12343.greenJumpCoeff`. -/
theorem greenJumpCoeff_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (t : ℝ) :
    greenJumpCoeff κ₁ κ₂ t =
      partialDeriv2D 1 0 κ₁ lowerTriangle (t, t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (t, t) := by
  rfl

/-- Smooth second-derivative integral term for `K u` evaluated at `t`:
`∫ z in [0, t], ∂_s^2 κ₁(t, z) u(z) + ∫ z in [t, 1], ∂_s^2 κ₂(t, z) u(z)`. -/
def greenSecondDerivTerm (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (u : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) (t : ℝ) : ℝ :=
  (∫ z in Set.Icc (0 : ℝ) t, partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * u z) +
    ∫ z in Set.Icc t 1, partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * u z

/-- Definitional formula for `Papers.arxiv_2406_12343.greenSecondDerivTerm`. -/
theorem greenSecondDerivTerm_def (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (u : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) (t : ℝ) :
    greenSecondDerivTerm κ₁ κ₂ u t =
      (∫ z in Set.Icc (0 : ℝ) t, partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * u z) +
        ∫ z in Set.Icc t 1, partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * u z := by
  rfl

private lemma integrableOn_partialDeriv2D_two_lower_mul {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (y : LpUnitIcc) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * y t)
      (Set.Icc (0 : ℝ) s) volume :=
  IntegrableOn.continuousOn_mul
    ((continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 2 + 0 ≤ α)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨ht.1, ht.2, hs.2⟩)
    ((integrableOn_icc_of_memLp y).mono_set
      fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2.trans hs.2⟩) isCompact_Icc

private lemma integrableOn_partialDeriv2D_two_upper_mul {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (y : LpUnitIcc) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * y t)
      (Set.Icc s 1) volume :=
  IntegrableOn.continuousOn_mul
    ((continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 2 + 0 ≤ α)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs.1, ht.1, ht.2⟩)
    ((integrableOn_icc_of_memLp y).mono_set
      fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1.trans ht.1, ht.2⟩) isCompact_Icc

private lemma setIntegral_Icc_mul_eq_zero_of_ae_zero {a b : ℝ} {Φ : ℝ → ℝ} {v : LpUnitIcc}
    (hv : ∀ᵐ z ∂(volume.restrict (Set.Icc a b)), v z = 0) :
    ∫ z in Set.Icc a b, Φ z * v z = 0 := by
  have h0 : (fun z ↦ Φ z * v z) =ᵐ[volume.restrict (Set.Icc a b)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hv] with z hz
    rw [hz, mul_zero]
  rw [integral_congr_ae h0, integral_zero]

/-- Cellwise second derivative of `w := K (I - P_{n, 0}) x` along `[t_k, t_{k+1}]` for
`2 ≤ α` and `x ∈ C([0, 1], ℝ)`. -/
theorem hasDerivWithinAt_derivWithin_greenFredholmFromLpCLM_cell
    {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hn : 0 < n)
    (k : Fin n) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (uniformGridNode n k.val) (uniformGridNode n (k.val + 1))) :
    let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
    let w := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u
    let m := uniformMidpoint n k
    HasDerivWithinAt
      (derivWithin (Set.IccExtend zero_le_one w) (Set.Icc (0 : ℝ) 1))
      (greenJumpCoeff κ₁ κ₂ t *
          (Set.IccExtend zero_le_one x t - Set.IccExtend zero_le_one x m) +
        greenSecondDerivTerm κ₁ κ₂ u t)
      (Set.Icc (uniformGridNode n k.val) (uniformGridNode n (k.val + 1))) t := by
  intro u w m
  let a := uniformGridNode n k.val
  let b := uniformGridNode n (k.val + 1)
  have ha0 : 0 ≤ a := uniformGridNode_nonneg n k.val
  have hab : a ≤ b := (uniformGridNode_lt_succ hn k.val).le
  have hb1 : b ≤ 1 := uniformGridNode_le_one (Nat.succ_le_of_lt k.isLt)
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n k
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := hsub_ab ht
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := cellTruncContMap a b m x
  let v : LpUnitIcc := u - continuousToLpInftyIcc g
  have huv : u = continuousToLpInftyIcc g + v := (add_sub_cancel _ _).symm
  have hv_ae : ∀ᵐ z ∂(volume.restrict (Set.Icc a b)), v z = 0 := by
    rw [← uniformSubinterval_def]
    have hsub := uniformSubinterval_subset_Icc n k
    have h1 := (Lp.coeFn_sub u (continuousToLpInftyIcc g)).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    have h2 := (coeFn_continuousToLpInftyIcc g).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hmem : ∀ᵐ z ∂(volume.restrict (uniformSubinterval n k)), z ∈ uniformSubinterval n k :=
      ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
    filter_upwards [h1, ae_eq_sub_piecewiseInterpProj_zero k x, h2, hmem]
      with z hsub_z hu_z hg_z hz_mem
    have hz_ab : z ∈ Set.Icc a b := mem_uniformSubinterval_iff.mp hz_mem
    rw [hsub_z, Pi.sub_apply, hu_z, hg_z,
      cellTruncContMap_iccExtend_of_mem m ha0 hb1 x hz_ab, sub_self]
  let wg := greenFredholmCLM κ₁ κ₂ hκ.of_ge g
  let wv := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge v
  have hw_eq_sum : w = wg + wv := by
    change greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u =
      greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge (continuousToLpInftyIcc g) +
        greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge v
    rw [← map_add, ← huv]
  let wg' := derivWithin (Set.IccExtend zero_le_one wg) (Set.Icc (0 : ℝ) 1)
  let wv' := derivWithin (Set.IccExtend zero_le_one wv) (Set.Icc (0 : ℝ) 1)
  have hw_deriv_on : ∀ s ∈ Set.Icc a b,
      derivWithin (Set.IccExtend zero_le_one w) (Set.Icc (0 : ℝ) 1) s = wg' s + wv' s :=
    fun s hs ↦ by
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub_ab hs
      have hfun : Set.IccExtend zero_le_one w =
          fun z ↦ Set.IccExtend zero_le_one wg z + Set.IccExtend zero_le_one wv z := by
        ext z
        simp only [hw_eq_sum, Set.IccExtend_apply, ContinuousMap.add_apply]
      rw [hfun]
      exact derivWithin_fun_add
        ((contDiffOn_one_greenFredholmCLM hκ (by omega) g).differentiableOn one_ne_zero s hs01)
        ((contDiffOn_one_greenFredholmFromLpCLM hκ (by omega) v).differentiableOn
          one_ne_zero s hs01)
  have hwg_deriv : HasDerivWithinAt wg'
      (greenJumpCoeff κ₁ κ₂ t *
          (Set.IccExtend zero_le_one x t - Set.IccExtend zero_le_one x m) +
        greenSecondDerivTerm κ₁ κ₂ (continuousToLpInftyIcc g) t) (Set.Icc a b) t := by
    have hd := (hasDerivWithinAt_derivWithin_greenFredholmCLM hκ hα g ht_Icc).mono hsub_ab
    have hg_val : g ⟨t, ht_Icc⟩ =
        Set.IccExtend zero_le_one x t - Set.IccExtend zero_le_one x m := by
      have h1 := cellTruncContMap_iccExtend_of_mem m ha0 hb1 x ht
      simpa [g, Set.IccExtend_of_mem zero_le_one _ ht_Icc] using h1
    have hi1 : (∫ z in (0 : ℝ)..t,
          partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * Set.IccExtend zero_le_one g z) =
        ∫ z in Set.Icc (0 : ℝ) t,
          partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * (continuousToLpInftyIcc g) z := by
      rw [intervalIntegral.integral_of_le ht_Icc.1, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hae := (ae_restrict_iff' measurableSet_Icc).mp (coeFn_continuousToLpInftyIcc g)
      filter_upwards [hae] with z hz hz_mem
      rw [hz ⟨hz_mem.1, hz_mem.2.trans ht_Icc.2⟩]
    have hi2 : (∫ z in t..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * Set.IccExtend zero_le_one g z) =
        ∫ z in Set.Icc t 1,
          partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * (continuousToLpInftyIcc g) z := by
      rw [intervalIntegral.integral_of_le ht_Icc.2, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hae := (ae_restrict_iff' measurableSet_Icc).mp (coeFn_continuousToLpInftyIcc g)
      filter_upwards [hae] with z hz hz_mem
      rw [hz ⟨ht_Icc.1.trans hz_mem.1, hz_mem.2⟩]
    simpa only [wg', greenJumpCoeff, greenSecondDerivTerm, hg_val, hi1, hi2, add_assoc] using hd
  let F₁ : ℝ → ℝ := fun s ↦ ∫ z in Set.Icc (0 : ℝ) a,
    partialDeriv2D 1 0 κ₁ lowerTriangle (s, z) * v z
  let F₂ : ℝ → ℝ := fun s ↦ ∫ z in Set.Icc b 1,
    partialDeriv2D 1 0 κ₂ upperTriangle (s, z) * v z
  have hwv_eq : ∀ s ∈ Set.Icc a b, wv' s = F₁ s + F₂ s := fun s hs ↦ by
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hsub_ab hs
    change derivWithin (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge v))
      (Set.Icc (0 : ℝ) 1) s = F₁ s + F₂ s
    rw [derivWithin_greenFredholmFromLpCLM hκ (by omega) v hs01]
    have hsp1 := split_setIntegral_Icc_left ha0 hs.1
      (integrableOn_partialDeriv2D_lower_mul hκ (by omega) v hs01)
    have hz1 : ∫ z in Set.Icc a s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, z) * v z = 0 :=
      setIntegral_Icc_mul_eq_zero_of_ae_zero
        (hv_ae.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hs.2) le_rfl)))
    have hsp2 := split_setIntegral_Icc_left hs.2 hb1
      (integrableOn_partialDeriv2D_upper_mul hκ (by omega) v hs01)
    have hz2 : ∫ z in Set.Icc s b, partialDeriv2D 1 0 κ₂ upperTriangle (s, z) * v z = 0 :=
      setIntegral_Icc_mul_eq_zero_of_ae_zero
        (hv_ae.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_left hs.1) le_rfl)))
    rw [hsp1, hz1, add_zero, hsp2, hz2, zero_add]
  have hF₁_deriv : HasDerivWithinAt F₁
      (∫ z in Set.Icc (0 : ℝ) a, partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * v z)
      (Set.Icc a b) t :=
    hasDerivWithinAt_setIntegral_Icc_mul_lp ha0 le_rfl (hab.trans hb1)
      ((continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 1 + 0 ≤ α)).mono
        fun p ⟨hp1, hp2⟩ ↦ ⟨hp2.1, hp2.2.trans hp1.1, (hsub_ab hp1).2⟩)
      ((continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 2 + 0 ≤ α)).mono
        fun p ⟨hp1, hp2⟩ ↦ ⟨hp2.1, hp2.2.trans hp1.1, (hsub_ab hp1).2⟩)
      (fun z hz s hs ↦
        (hasDerivWithinAt_partialDeriv2D_lowerTriangle_fst hκ.1 (j := 1) (k := 0) hα
          ⟨hz.1, hz.2.trans (hab.trans hb1)⟩ ⟨hz.2.trans hs.1, (hsub_ab hs).2⟩).mono
          fun u hu ↦ ⟨hz.2.trans hu.1, (hsub_ab hu).2⟩)
      v ht
  have hF₂_deriv : HasDerivWithinAt F₂
      (∫ z in Set.Icc b 1, partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * v z)
      (Set.Icc a b) t :=
    hasDerivWithinAt_setIntegral_Icc_mul_lp hb1 (ha0.trans hab) le_rfl
      ((continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 1 + 0 ≤ α)).mono
        fun p ⟨hp1, hp2⟩ ↦ ⟨(hsub_ab hp1).1, hp1.2.trans hp2.1, hp2.2⟩)
      ((continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 2 + 0 ≤ α)).mono
        fun p ⟨hp1, hp2⟩ ↦ ⟨(hsub_ab hp1).1, hp1.2.trans hp2.1, hp2.2⟩)
      (fun z hz s hs ↦
        (hasDerivWithinAt_partialDeriv2D_upperTriangle_fst hκ.2.1 (j := 1) (k := 0) hα
          ⟨(ha0.trans hab).trans hz.1, hz.2⟩ ⟨(hsub_ab hs).1, hs.2.trans hz.1⟩).mono
          fun u hu ↦ ⟨(hsub_ab hu).1, hu.2.trans hz.1⟩)
      v ht
  have hwv_deriv : HasDerivWithinAt wv' (greenSecondDerivTerm κ₁ κ₂ v t) (Set.Icc a b) t := by
    have hd := (hF₁_deriv.add hF₂_deriv).congr hwv_eq (hwv_eq t ht)
    have hsp1 := split_setIntegral_Icc_left ha0 ht.1
      (integrableOn_partialDeriv2D_two_lower_mul hκ hα v ht_Icc)
    have hz1 : ∫ z in Set.Icc a t, partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * v z = 0 :=
      setIntegral_Icc_mul_eq_zero_of_ae_zero
        (hv_ae.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl)))
    have hsp2 := split_setIntegral_Icc_left ht.2 hb1
      (integrableOn_partialDeriv2D_two_upper_mul hκ hα v ht_Icc)
    have hz2 : ∫ z in Set.Icc t b, partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * v z = 0 :=
      setIntegral_Icc_mul_eq_zero_of_ae_zero
        (hv_ae.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_left ht.1) le_rfl)))
    rwa [greenSecondDerivTerm, hsp1, hz1, add_zero, hsp2, hz2, zero_add]
  have hsum_deriv : HasDerivWithinAt (derivWithin (Set.IccExtend zero_le_one w) (Set.Icc (0 : ℝ) 1))
      ((greenJumpCoeff κ₁ κ₂ t *
          (Set.IccExtend zero_le_one x t - Set.IccExtend zero_le_one x m) +
        greenSecondDerivTerm κ₁ κ₂ (continuousToLpInftyIcc g) t) +
        greenSecondDerivTerm κ₁ κ₂ v t) (Set.Icc a b) t :=
    (hwg_deriv.add hwv_deriv).congr hw_deriv_on (hw_deriv_on t ht)
  have hsec_add : greenSecondDerivTerm κ₁ κ₂ (continuousToLpInftyIcc g) t +
      greenSecondDerivTerm κ₁ κ₂ v t = greenSecondDerivTerm κ₁ κ₂ u t := by
    have hg1 := integrableOn_partialDeriv2D_two_lower_mul hκ hα (continuousToLpInftyIcc g) ht_Icc
    have hv1 := integrableOn_partialDeriv2D_two_lower_mul hκ hα v ht_Icc
    have hg2 := integrableOn_partialDeriv2D_two_upper_mul hκ hα (continuousToLpInftyIcc g) ht_Icc
    have hv2 := integrableOn_partialDeriv2D_two_upper_mul hκ hα v ht_Icc
    have hae_add : (continuousToLpInftyIcc g + v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        u := by
      filter_upwards [Lp.coeFn_add (continuousToLpInftyIcc g) v] with z hz
      rw [← huv] at hz; exact hz.symm
    have hlow : (∫ z in Set.Icc (0 : ℝ) t,
          partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * (continuousToLpInftyIcc g) z) +
        ∫ z in Set.Icc (0 : ℝ) t, partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * v z =
        ∫ z in Set.Icc (0 : ℝ) t, partialDeriv2D 2 0 κ₁ lowerTriangle (t, z) * u z := by
      rw [← integral_add hg1.integrable hv1.integrable]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hsub_0t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht_Icc.2
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (hae_add.filter_mono (ae_mono (Measure.restrict_mono hsub_0t le_rfl)))] with z hz hz_mem
      rw [← mul_add, ← Pi.add_apply, hz hz_mem]
    have hupp : (∫ z in Set.Icc t 1,
          partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * (continuousToLpInftyIcc g) z) +
        ∫ z in Set.Icc t 1, partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * v z =
        ∫ z in Set.Icc t 1, partialDeriv2D 2 0 κ₂ upperTriangle (t, z) * u z := by
      rw [← integral_add hg2.integrable hv2.integrable]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hsub_t1 : Set.Icc t 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left ht_Icc.1
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (hae_add.filter_mono (ae_mono (Measure.restrict_mono hsub_t1 le_rfl)))] with z hz hz_mem
      rw [← mul_add, ← Pi.add_apply, hz hz_mem]
    dsimp [greenSecondDerivTerm]
    linear_combination hlow + hupp
  rwa [add_assoc, hsec_add] at hsum_deriv

/-- Pointwise bound `|greenJumpCoeff κ₁ κ₂ s| ≤ 2 * greenConstC13 κ₁ κ₂` on `[0, 1]`. -/
theorem abs_greenJumpCoeff_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |greenJumpCoeff κ₁ κ₂ s| ≤ 2 * greenConstC13 κ₁ κ₂ := by
  have h1 := abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
    (j := 1) (k := 0) (p := (s, s)) (by norm_num) (by norm_num) hα ⟨hs.1, le_rfl, hs.2⟩
  have h2 := abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
    (j := 1) (k := 0) (p := (s, s)) (by norm_num) (by norm_num) hα ⟨hs.1, le_rfl, hs.2⟩
  exact (abs_sub _ _).trans (by linarith)

/-- Lipschitz bound on `greenJumpCoeff κ₁ κ₂` on `[0, 1]` when `2 ≤ α`. -/
theorem abs_greenJumpCoeff_sub_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1) :
    |greenJumpCoeff κ₁ κ₂ s₁ - greenJumpCoeff κ₁ κ₂ s₂| ≤
      4 * greenConstC13 κ₁ κ₂ * |s₁ - s₂| := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm s₁ s₂, abs_sub_comm (greenJumpCoeff κ₁ κ₂ s₁)]
    exact this hs₂ hs₁ (le_of_not_ge hle)
  have hlow1 : |partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₁) -
      partialDeriv2D 1 0 κ₁ lowerTriangle (s₁, s₁)| ≤ greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by
    have hd := abs_sub_of_hasDerivWithinAt_Icc_le
      (g := fun u ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (u, s₁))
      (g' := fun u ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (u, s₁))
      (u := s₂) (v := s₁) (M := greenConstC13 κ₁ κ₂)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact (hasDerivWithinAt_partialDeriv2D_lowerTriangle_fst hκ.1 (j := 1) (k := 0) hα
          hs₁ ⟨hw.1, hw.2.trans hs₂.2⟩).mono fun u hu ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hu
            exact ⟨hu.1, hu.2.trans hs₂.2⟩)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
          (j := 2) (k := 0) (by norm_num) (by norm_num) hα ⟨hs₁.1, hw.1, hw.2.trans hs₂.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
  have hlow2 : |partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₂) -
      partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₁)| ≤ greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by
    have hd := abs_sub_of_hasDerivWithinAt_Icc_le
      (g := fun v ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, v))
      (g' := fun v ↦ partialDeriv2D 1 1 κ₁ lowerTriangle (s₂, v))
      (u := s₂) (v := s₁) (M := greenConstC13 κ₁ κ₂)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact (hasDerivWithinAt_partialDeriv2D_lowerTriangle_snd hκ.1 (j := 1) (k := 0) hα
          hs₂ ⟨hs₁.1.trans hw.1, hw.2⟩).mono fun u hu ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hu
            exact ⟨hs₁.1.trans hu.1, hu.2⟩)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
          (j := 1) (k := 1) (by norm_num) (by norm_num) hα ⟨hs₁.1.trans hw.1, hw.2, hs₂.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
  have hupp1 : |partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₂) -
      partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₁)| ≤ greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by
    have hd := abs_sub_of_hasDerivWithinAt_Icc_le
      (g := fun v ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s₁, v))
      (g' := fun v ↦ partialDeriv2D 1 1 κ₂ upperTriangle (s₁, v))
      (u := s₂) (v := s₁) (M := greenConstC13 κ₁ κ₂)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact (hasDerivWithinAt_partialDeriv2D_upperTriangle_snd hκ.2.1 (j := 1) (k := 0) hα
          hs₁ ⟨hw.1, hw.2.trans hs₂.2⟩).mono fun u hu ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hu
            exact ⟨hu.1, hu.2.trans hs₂.2⟩)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
          (j := 1) (k := 1) (by norm_num) (by norm_num) hα ⟨hs₁.1, hw.1, hw.2.trans hs₂.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
  have hupp2 : |partialDeriv2D 1 0 κ₂ upperTriangle (s₂, s₂) -
      partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₂)| ≤ greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by
    have hd := abs_sub_of_hasDerivWithinAt_Icc_le
      (g := fun u ↦ partialDeriv2D 1 0 κ₂ upperTriangle (u, s₂))
      (g' := fun u ↦ partialDeriv2D 2 0 κ₂ upperTriangle (u, s₂))
      (u := s₂) (v := s₁) (M := greenConstC13 κ₁ κ₂)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact (hasDerivWithinAt_partialDeriv2D_upperTriangle_fst hκ.2.1 (j := 1) (k := 0) hα
          hs₂ ⟨hs₁.1.trans hw.1, hw.2⟩).mono fun u hu ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hu
            exact ⟨hs₁.1.trans hu.1, hu.2⟩)
      (fun w hw ↦ by
        rw [min_eq_right hle, max_eq_left hle] at hw
        exact abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
          (j := 2) (k := 0) (by norm_num) (by norm_num) hα ⟨hs₁.1.trans hw.1, hw.2, hs₂.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
  have hlow : |partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₂) -
      partialDeriv2D 1 0 κ₁ lowerTriangle (s₁, s₁)| ≤ 2 * greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by
    calc |partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₂) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s₁, s₁)|
        = |(partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₂) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₁)) +
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₁) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s₁, s₁))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hlow2 hlow1)
      _ = 2 * greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by ring
  have hupp : |partialDeriv2D 1 0 κ₂ upperTriangle (s₂, s₂) -
      partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₁)| ≤ 2 * greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by
    calc |partialDeriv2D 1 0 κ₂ upperTriangle (s₂, s₂) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₁)|
        = |(partialDeriv2D 1 0 κ₂ upperTriangle (s₂, s₂) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₂)) +
          (partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₂) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₁))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hupp2 hupp1)
      _ = 2 * greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by ring
  rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
  calc |greenJumpCoeff κ₁ κ₂ s₂ - greenJumpCoeff κ₁ κ₂ s₁|
      = |(partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, s₂) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s₁, s₁)) -
        (partialDeriv2D 1 0 κ₂ upperTriangle (s₂, s₂) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s₁, s₁))| := by dsimp [greenJumpCoeff]; ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hlow hupp)
    _ = 4 * greenConstC13 κ₁ κ₂ * (s₂ - s₁) := by ring

/-- Lipschitz bound on `greenSecondDerivTerm κ₁ κ₂ u` on `[0, 1]` when `3 ≤ α`. -/
theorem abs_greenSecondDerivTerm_sub_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α)
    (u : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1) :
    |greenSecondDerivTerm κ₁ κ₂ u s₁ - greenSecondDerivTerm κ₁ κ₂ u s₂| ≤
      3 * greenConstC13 κ₁ κ₂ * ‖u‖ * |s₁ - s₂| := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm s₁ s₂, abs_sub_comm (greenSecondDerivTerm κ₁ κ₂ u s₁)]
    exact this hs₂ hs₁ (le_of_not_ge hle)
  have hC13 : 0 ≤ greenConstC13 κ₁ κ₂ := greenConstC13_nonneg κ₁ κ₂
  have hl1 := integrableOn_partialDeriv2D_two_lower_mul hκ (by omega) u hs₁
  have hl2 := integrableOn_partialDeriv2D_two_lower_mul hκ (by omega) u hs₂
  have hu1 := integrableOn_partialDeriv2D_two_upper_mul hκ (by omega) u hs₁
  have hu2 := integrableOn_partialDeriv2D_two_upper_mul hκ (by omega) u hs₂
  have hsp_l := split_setIntegral_Icc_left hs₁.1 hle hl2
  have hsp_u := split_setIntegral_Icc_left hle hs₂.2 hu1
  have hd_l : (∫ z in Set.Icc (0 : ℝ) s₁, partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) * u z) -
      ∫ z in Set.Icc (0 : ℝ) s₁, partialDeriv2D 2 0 κ₁ lowerTriangle (s₁, z) * u z =
      ∫ z in Set.Icc (0 : ℝ) s₁,
        (partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
          partialDeriv2D 2 0 κ₁ lowerTriangle (s₁, z)) * u z := by
    rw [← integral_sub (hl2.mono_set (Set.Icc_subset_Icc_right hle)).integrable hl1.integrable]
    exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by ring
  have hd_m : (∫ z in Set.Icc s₁ s₂, partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) * u z) -
      ∫ z in Set.Icc s₁ s₂, partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z) * u z =
      ∫ z in Set.Icc s₁ s₂,
        (partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z)) * u z := by
    rw [← integral_sub (hl2.mono_set (Set.Icc_subset_Icc_left hs₁.1)).integrable
      (hu1.mono_set (Set.Icc_subset_Icc_right hs₂.2)).integrable]
    exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by ring
  have hd_r : (∫ z in Set.Icc s₂ 1, partialDeriv2D 2 0 κ₂ upperTriangle (s₂, z) * u z) -
      ∫ z in Set.Icc s₂ 1, partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z) * u z =
      ∫ z in Set.Icc s₂ 1,
        (partialDeriv2D 2 0 κ₂ upperTriangle (s₂, z) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z)) * u z := by
    rw [← integral_sub hu2.integrable (hu1.mono_set (Set.Icc_subset_Icc_left hle)).integrable]
    exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by ring
  have hb_l : ‖∫ z in Set.Icc (0 : ℝ) s₁,
      (partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
        partialDeriv2D 2 0 κ₁ lowerTriangle (s₁, z)) * u z‖ ≤
      (greenConstC13 κ₁ κ₂ * (s₂ - s₁) * ‖u‖) * s₁ := by
    have hm := norm_setIntegral_Icc_le_of_ae_lp_le hs₁.1 le_rfl hs₁.2 u
      (f := fun z ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
        partialDeriv2D 2 0 κ₁ lowerTriangle (s₁, z))
      (fun z hz ↦ by
        have hd := abs_sub_of_hasDerivWithinAt_Icc_le
          (g := fun w ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (w, z))
          (g' := fun w ↦ partialDeriv2D 3 0 κ₁ lowerTriangle (w, z))
          (u := s₂) (v := s₁) (M := greenConstC13 κ₁ κ₂)
          (fun w hw ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hw
            exact (hasDerivWithinAt_partialDeriv2D_lowerTriangle_fst hκ.1 (j := 2) (k := 0) hα
              ⟨hz.1, hz.2.trans hs₁.2⟩ ⟨hz.2.trans hw.1, hw.2.trans hs₂.2⟩).mono
              fun q hq ↦ by
                rw [min_eq_right hle, max_eq_left hle] at hq
                exact ⟨hz.2.trans hq.1, hq.2.trans hs₂.2⟩)
          (fun w hw ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hw
            exact abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
              (j := 3) (k := 0) (by norm_num) (by norm_num) hα
              ⟨hz.1, hz.2.trans hw.1, hw.2.trans hs₂.2⟩)
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd)
      (mul_nonneg hC13 (sub_nonneg.mpr hle))
    rwa [sub_zero] at hm
  have hb_m : ‖∫ z in Set.Icc s₁ s₂,
      (partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
        partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z)) * u z‖ ≤
      (2 * greenConstC13 κ₁ κ₂ * ‖u‖) * (s₂ - s₁) :=
    norm_setIntegral_Icc_le_of_ae_lp_le hle hs₁.1 hs₂.2 u
      (f := fun z ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
        partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z))
      (fun z hz ↦ (abs_sub _ _).trans (add_le_add
        (abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
          (j := 2) (k := 0) (by norm_num) (by norm_num) (by omega) ⟨hs₁.1.trans hz.1, hz.2, hs₂.2⟩)
        (abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
          (j := 2) (k := 0) (by norm_num) (by norm_num) (by omega) ⟨hs₁.1, hz.1, hz.2.trans hs₂.2⟩))
        |>.trans_eq (two_mul _).symm)
      (by positivity)
  have hb_r : ‖∫ z in Set.Icc s₂ 1,
      (partialDeriv2D 2 0 κ₂ upperTriangle (s₂, z) -
        partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z)) * u z‖ ≤
      (greenConstC13 κ₁ κ₂ * (s₂ - s₁) * ‖u‖) * (1 - s₂) :=
    norm_setIntegral_Icc_le_of_ae_lp_le hs₂.2 (hs₁.1.trans hle) le_rfl u
      (f := fun z ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s₂, z) -
        partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z))
      (fun z hz ↦ by
        have hd := abs_sub_of_hasDerivWithinAt_Icc_le
          (g := fun w ↦ partialDeriv2D 2 0 κ₂ upperTriangle (w, z))
          (g' := fun w ↦ partialDeriv2D 3 0 κ₂ upperTriangle (w, z))
          (u := s₂) (v := s₁) (M := greenConstC13 κ₁ κ₂)
          (fun w hw ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hw
            exact (hasDerivWithinAt_partialDeriv2D_upperTriangle_fst hκ.2.1 (j := 2) (k := 0) hα
              ⟨hs₂.1.trans hz.1, hz.2⟩ ⟨hs₁.1.trans hw.1, hw.2.trans hz.1⟩).mono
              fun q hq ↦ by
                rw [min_eq_right hle, max_eq_left hle] at hq
                exact ⟨hs₁.1.trans hq.1, hq.2.trans hz.1⟩)
          (fun w hw ↦ by
            rw [min_eq_right hle, max_eq_left hle] at hw
            exact abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
              (j := 3) (k := 0) (by norm_num) (by norm_num) hα
              ⟨hs₁.1.trans hw.1, hw.2.trans hz.1, hz.2⟩)
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hd)
      (mul_nonneg hC13 (sub_nonneg.mpr hle))
  have heq : greenSecondDerivTerm κ₁ κ₂ u s₂ - greenSecondDerivTerm κ₁ κ₂ u s₁ =
      (∫ z in Set.Icc (0 : ℝ) s₁,
        (partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
          partialDeriv2D 2 0 κ₁ lowerTriangle (s₁, z)) * u z) +
      (∫ z in Set.Icc s₁ s₂,
        (partialDeriv2D 2 0 κ₁ lowerTriangle (s₂, z) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z)) * u z) +
      ∫ z in Set.Icc s₂ 1,
        (partialDeriv2D 2 0 κ₂ upperTriangle (s₂, z) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s₁, z)) * u z := by
    dsimp [greenSecondDerivTerm]
    rw [hsp_l, hsp_u]
    linear_combination hd_l + hd_m + hd_r
  rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm, heq, ← Real.norm_eq_abs]
  have hs_le : s₁ + (1 - s₂) ≤ 1 := by linarith
  calc ‖_‖ ≤ (‖_‖ + ‖_‖) + ‖_‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (greenConstC13 κ₁ κ₂ * (s₂ - s₁) * ‖u‖) * s₁ +
          (2 * greenConstC13 κ₁ κ₂ * ‖u‖) * (s₂ - s₁) +
          (greenConstC13 κ₁ κ₂ * (s₂ - s₁) * ‖u‖) * (1 - s₂) :=
        add_le_add (add_le_add hb_l hb_m) hb_r
    _ = (s₁ + (1 - s₂) + 2) * (greenConstC13 κ₁ κ₂ * ‖u‖ * (s₂ - s₁)) := by ring
    _ ≤ (1 + 2) * (greenConstC13 κ₁ κ₂ * ‖u‖ * (s₂ - s₁)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 3 * greenConstC13 κ₁ κ₂ * ‖u‖ * (s₂ - s₁) := by ring

/-- First-order Lipschitz bound and quadratic Taylor remainder bound on `[0, 1]` for `x ∈ C^2`. -/
theorem abs_iccExtend_sub_linear_le {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    {t m : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    let xExt := Set.IccExtend zero_le_one x
    let Cx := cNormIcc 2 xExt
    |xExt t - xExt m| ≤ Cx * |t - m| ∧
      |xExt t - xExt m - derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (t - m)| ≤ Cx * |t - m| ^ 2 := by
  intro xExt Cx
  have h2 : (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) := rfl
  obtain ⟨hF1, hF1'⟩ :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc zero_lt_one)).mp
      (h2 ▸ hx)
  rw [iteratedDerivWithin_one] at hF1'
  have hsub : Set.Icc (min t m) (max t m) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨(le_min ht.1 hm.1).trans hz.1, hz.2.trans (max_le ht.2 hm.2)⟩
  have h1 : |xExt t - xExt m| ≤ Cx * |t - m| :=
    abs_sub_of_hasDerivWithinAt_Icc_le (g := xExt) (g' := derivWithin xExt (Set.Icc (0 : ℝ) 1))
      (fun w hw ↦ ((hF1.differentiableOn one_ne_zero w (hsub hw)).hasDerivWithinAt).mono hsub)
      (fun w hw ↦ by
        have hb := abs_iteratedDerivWithin_le_cNormIcc hx (by omega : 1 ≤ 2) (hsub hw)
        rwa [iteratedDerivWithin_one] at hb)
  have hderiv_diff : ∀ w ∈ Set.Icc (min t m) (max t m),
      |derivWithin xExt (Set.Icc (0 : ℝ) 1) w - derivWithin xExt (Set.Icc (0 : ℝ) 1) m| ≤
        Cx * |t - m| := fun w hw ↦ by
    have hsub_w : Set.Icc (min w m) (max w m) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
      ⟨(le_min (hsub hw).1 hm.1).trans hz.1, hz.2.trans (max_le (hsub hw).2 hm.2)⟩
    have hd := abs_sub_of_hasDerivWithinAt_Icc_le
      (g := derivWithin xExt (Set.Icc (0 : ℝ) 1))
      (g' := iteratedDerivWithin 2 xExt (Set.Icc (0 : ℝ) 1))
      (u := w) (v := m) (M := Cx)
      (fun z hz ↦ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
        exact ((hF1'.differentiableOn one_ne_zero z (hsub_w hz)).hasDerivWithinAt).mono hsub_w)
      (fun z hz ↦ abs_iteratedDerivWithin_le_cNormIcc hx le_rfl (hsub_w hz))
    have hwm : |w - m| ≤ |t - m| := by
      rw [abs_le]
      rcases le_total t m with htm | hmt
      · rw [min_eq_left htm, max_eq_right htm] at hw
        rw [abs_of_nonpos (sub_nonpos.mpr htm)]
        exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · rw [min_eq_right hmt, max_eq_left hmt] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hmt)]
        exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact hd.trans (mul_le_mul_of_nonneg_left hwm (cNormIcc_nonneg 2 xExt))
  have h2_bd : |xExt t - xExt m - derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (t - m)| ≤
      Cx * |t - m| ^ 2 := by
    let ψ : ℝ → ℝ := fun z ↦ xExt z - xExt m - derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (z - m)
    have hm_zero : ψ m = 0 := by simp [ψ]
    have hd := abs_sub_of_hasDerivWithinAt_Icc_le
      (g := ψ) (g' := fun w ↦ derivWithin xExt (Set.Icc (0 : ℝ) 1) w -
        derivWithin xExt (Set.Icc (0 : ℝ) 1) m)
      (u := t) (v := m) (M := Cx * |t - m|)
      (fun w hw ↦ by
        have hdw := ((hF1.differentiableOn one_ne_zero w (hsub hw)).hasDerivWithinAt).mono hsub
        have hlin : HasDerivWithinAt
            (fun z ↦ xExt m + derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (z - m))
            (derivWithin xExt (Set.Icc (0 : ℝ) 1) m) (Set.Icc (min t m) (max t m)) w := by
          simpa using ((hasDerivWithinAt_id w _).sub_const m |>.const_mul _).const_add (xExt m)
        exact (hdw.sub hlin).congr (fun z _ ↦ by dsimp [ψ]; ring) (by dsimp [ψ]; ring))
      hderiv_diff
    rw [hm_zero, sub_zero] at hd
    exact hd.trans_eq (by ring)
  exact ⟨h1, h2_bd⟩

end Papers.arxiv_2406_12343
