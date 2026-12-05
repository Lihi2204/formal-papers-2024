module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.QuantitativeSemilinear
public import Papers.arxiv_2412_17733.FactoredBootstrap

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Dimer FPUT Quantitative Bifurcation Specialization

This module specializes `thm_quant_semilinear` under standard Lean axioms to the dimer
Fermi–Pasta–Ulam–Tsingou traveling-wave operator `Phib` on the closed zero-mean Hilbert scale
`XScale r hr ⊆ SobolevPair r`, proving `thm_quant_dimer_fput` (`arXiv:2412.17733v1`, Section 6.2).

## Main declarations

* `Papers.arxiv_2412_17733.thm_quant_dimer_fput`: uniform-in-`(ε, r)` bifurcation branch
  `ψ_r r hr ε a ∈ XcScale r hr` and `ξ ε a` for any supersonic wave-speed family `cFn` with
  `c_min ≤ |cFn ε| ≤ c_max` (`speedOfSound κ (1 / m) < c_min`) on `(0, ε₀)`.

## Source correspondence

* `arXiv:2412.17733v1`, Section 6.2 (`sec: app of abstract quant`): `thm_quant_dimer_fput`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Dimer FPUT Hilbert-scale helpers -/

section DimerFPUTScaleHelpers

private def DimerX (r : ℝ) : Type := XScale (max 0 r) (le_max_left 0 r)

private instance instNormedAddCommGroupDimerX (r : ℝ) : NormedAddCommGroup (DimerX r) :=
  inferInstanceAs (NormedAddCommGroup (XScale (max 0 r) (le_max_left 0 r)))

private instance instInnerProductSpaceDimerX (r : ℝ) : InnerProductSpace ℝ (DimerX r) :=
  inferInstanceAs (InnerProductSpace ℝ (XScale (max 0 r) (le_max_left 0 r)))

private instance instCompleteSpaceDimerX (r : ℝ) : CompleteSpace (DimerX r) :=
  inferInstanceAs (CompleteSpace (XScale (max 0 r) (le_max_left 0 r)))

private def mkDimer {r : ℝ} (v : SobolevPair (max 0 r))
    (hv : v ∈ XScale (max 0 r) (le_max_left 0 r)) : DimerX r := ⟨v, hv⟩

private def valDimer {r : ℝ} (x : DimerX r) : SobolevPair (max 0 r) := x.1

private theorem ext_dimer {r : ℝ} {x y : DimerX r} (h : valDimer x = valDimer y) : x = y :=
  Subtype.ext h

private def dimerIncl {r s : ℝ} (hrs : r ≤ s) : DimerX s →L[ℝ] DimerX r :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkDimer (pairInclusion (max_le_max_left 0 hrs) (valDimer x)) <| by
        rw [mem_XScale_iff, pairInclusion_pairInclusion]
        exact (mem_XScale_iff (le_max_left 0 s) x.1).1 x.2
      map_add' := fun x y ↦ ext_dimer (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ ext_dimer (map_smul _ c x.1) }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_pairInclusion_le (max_le_max_left 0 hrs) x.1

private def dimerHilbertScale : HilbertScale DimerX where
  incl {r s} hrs := dimerIncl hrs
  incl_refl r := ContinuousLinearMap.ext fun x ↦ ext_dimer <| by
    change pairInclusion _ x.1 = x.1; rw [pairInclusion_refl]
  incl_comp hrs hst := ContinuousLinearMap.ext fun x ↦ ext_dimer <| by
    change pairInclusion _ (pairInclusion _ x.1) = pairInclusion _ x.1
    rw [pairInclusion_pairInclusion]
  incl_injective hrt := fun _ _ h ↦
    ext_dimer (pairInclusion_injective (max_le_max_left 0 hrt) (congrArg valDimer h))

private def dimerToPair {r : ℝ} (hr : 0 ≤ r) : DimerX r →ₗᵢ[ℝ] SobolevPair r where
  toLinearMap :=
    { toFun := fun x ↦ pairInclusion (le_max_right 0 r) (valDimer x)
      map_add' := fun x y ↦ map_add _ x.1 y.1
      map_smul' := fun c x ↦ map_smul _ c x.1 }
  norm_map' x := le_antisymm (norm_pairInclusion_le (le_max_right 0 r) x.1) <| by
    change ‖x.1‖ ≤ _
    have h1 := norm_pairInclusion_le (max_le hr le_rfl) (pairInclusion (le_max_right 0 r) x.1)
    rwa [pairInclusion_pairInclusion, pairInclusion_refl] at h1

private theorem dimerToPair_apply {r : ℝ} (hr : 0 ≤ r) (x : DimerX r) :
    dimerToPair hr x = pairInclusion (le_max_right 0 r) (valDimer x) := rfl

private theorem dimerToPair_incl {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (x : DimerX s) :
    dimerToPair hr (dimerHilbertScale.incl hrs x) =
      pairInclusion hrs (dimerToPair (hr.trans hrs) x) :=
  ext_coeffPair fun n ↦ by
    change coeffPair (pairInclusion _ (pairInclusion _ x.1)) n =
      coeffPair (pairInclusion _ (pairInclusion _ x.1)) n
    simp

private theorem dimerToPair_mem_XScale {r : ℝ} (hr : 0 ≤ r) (x : DimerX r) :
    dimerToPair hr x ∈ XScale r hr := by
  rw [mem_XScale_iff, dimerToPair_apply, pairInclusion_pairInclusion]
  exact (mem_XScale_iff (le_max_left 0 r) x.1).1 x.2

private def pairToDimer {r : ℝ} (hr : 0 ≤ r) {x : SobolevPair r} (hx : x ∈ XScale r hr) :
    DimerX r :=
  mkDimer (pairInclusion (max_le hr le_rfl) x) <| by
    rw [mem_XScale_iff, pairInclusion_pairInclusion]
    exact (mem_XScale_iff hr x).1 hx

private theorem dimerToPair_pairToDimer {r : ℝ} (hr : 0 ≤ r) {x : SobolevPair r}
    (_hx : x ∈ XScale r hr) :
    dimerToPair hr (pairToDimer hr _hx) = x :=
  ext_coeffPair fun n ↦ by
    change coeffPair (pairInclusion _ (pairInclusion _ x)) n = coeffPair x n
    simp

private theorem nub1_mem_XScale {r : ℝ} (hr : 0 ≤ r) (κ m c : ℝ) :
    nub1 (s := r) κ m c ∈ XScale r hr :=
  ZcSpace_le_XScale r hr κ m c (nub1_mem_ZcSpace κ m c)

private theorem nub2_mem_XScale {r : ℝ} (hr : 0 ≤ r) (κ m c : ℝ) :
    nub2 (s := r) κ m c ∈ XScale r hr :=
  ZcSpace_le_XScale r hr κ m c (nub2_mem_ZcSpace κ m c)

private theorem inner_nub0_self : inner ℝ (nub0 (s := 0)) nub0 = 1 := by
  rw [nub0_def, inner_pairConstMode_pairConstMode, one_div, ← sq, inv_pow, Real.sq_sqrt zero_le_two]
  norm_num

private def projDimer0 : SobolevPair 0 →L[ℝ] DimerX 0 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        mkDimer (pairInclusion (max_le le_rfl le_rfl : max (0 : ℝ) 0 ≤ 0)
          (y - inner ℝ y nub0 • nub0)) <| by
          rw [mem_XScale_iff, pairInclusion_pairInclusion, map_sub, map_smul, pairInclusion_nub0,
            pairInclusion_refl, inner_sub_left, real_inner_smul_left, inner_nub0_self, mul_one,
            sub_self]
      map_add' := fun x y ↦ ext_dimer <| by
        change pairInclusion _ _ = pairInclusion _ _ + pairInclusion _ _
        rw [← map_add]; congr 1
        simp only [inner_add_left, add_smul]; abel
      map_smul' := fun c x ↦ ext_dimer <| by
        change pairInclusion _ _ = c • pairInclusion _ _
        rw [← map_smul]; congr 1
        simp only [real_inner_smul_left, smul_sub, smul_smul] }
    1 fun y ↦ by
      rw [one_mul]
      change ‖pairInclusion (max_le le_rfl le_rfl : max (0 : ℝ) 0 ≤ 0)
        (y - inner ℝ y nub0 • nub0)‖ ≤ ‖y‖
      refine (norm_pairInclusion_le _ _).trans ?_
      let c₀ : SobolevPair 0 := inner ℝ y nub0 • nub0
      have hperp : inner ℝ (y - c₀) c₀ = 0 := by
        dsimp only [c₀]
        rw [inner_smul_right, inner_sub_left, real_inner_smul_left, inner_nub0_self,
          mul_one, sub_self, mul_zero]
      have hsq : ‖y‖ ^ 2 = ‖y - c₀‖ ^ 2 + ‖c₀‖ ^ 2 := by
        conv_lhs => rw [show y = (y - c₀) + c₀ from (sub_add_cancel _ _).symm]
        rw [norm_add_sq_real, hperp, mul_zero, add_zero]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by linarith only [hsq, sq_nonneg ‖c₀‖])

private theorem dimerToPair_projDimer0_apply (y : SobolevPair 0) :
    dimerToPair le_rfl (projDimer0 y) = y - inner ℝ y nub0 • nub0 :=
  ext_coeffPair fun n ↦ by
    change coeffPair (pairInclusion _ (pairInclusion _ (y - inner ℝ y nub0 • nub0))) n =
      coeffPair (y - inner ℝ y nub0 • nub0) n
    simp

private theorem dimerToPair_projDimer0_eq {y : SobolevPair 0} (hy : inner ℝ y nub0 = 0) :
    dimerToPair le_rfl (projDimer0 y) = y := by
  rw [dimerToPair_projDimer0_apply, hy, zero_smul, sub_zero]

private theorem norm_projDimer0_le (y : SobolevPair 0) : ‖projDimer0 y‖ ≤ ‖y‖ :=
  (projDimer0.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private theorem inner_projDimer0_of_ortho {y z : SobolevPair 0} (hz : inner ℝ z nub0 = 0) :
    inner ℝ (dimerToPair le_rfl (projDimer0 y)) z = inner ℝ y z := by
  have hz' : inner ℝ (nub0 (s := 0)) z = 0 := by rw [real_inner_comm]; exact hz
  rw [dimerToPair_projDimer0_apply, inner_sub_left, real_inner_smul_left, hz', mul_zero, sub_zero]

private abbrev rk (k : ℕ) : ℝ := ((2 * k + 2 : ℕ) : ℝ)

private theorem rk_eq_scaleLevel (k : ℕ) : rk k = scaleLevel k 2 := by
  rw [rk, scaleLevel_def]; push_cast; ring

private theorem rk_nonneg (k : ℕ) : 0 ≤ rk k := by dsimp [rk]; positivity

private theorem rk_succ (k : ℕ) : rk (k + 1) = rk k + 2 := by dsimp [rk]; push_cast; ring

private def toRk (k : ℕ) : DimerX (scaleLevel k 2) →ₗᵢ[ℝ] SobolevPair (rk k) where
  toLinearMap :=
    { toFun := fun x ↦ pairInclusion ((rk_eq_scaleLevel k).le.trans (le_max_right 0 _)) (valDimer x)
      map_add' := fun x y ↦ map_add _ x.1 y.1
      map_smul' := fun c x ↦ map_smul _ c x.1 }
  norm_map' x := le_antisymm (norm_pairInclusion_le _ x.1) <| by
    change ‖x.1‖ ≤ _
    have h1 := norm_pairInclusion_le (max_le (rk_nonneg k) (rk_eq_scaleLevel k).symm.le)
      (pairInclusion ((rk_eq_scaleLevel k).le.trans (le_max_right 0 _)) x.1)
    rwa [pairInclusion_pairInclusion, pairInclusion_refl] at h1

private theorem toRk_apply (k : ℕ) (x : DimerX (scaleLevel k 2)) :
    toRk k x = pairInclusion ((rk_eq_scaleLevel k).le.trans (le_max_right 0 _)) (valDimer x) := rfl

private theorem toRk_zero_eq_dimerToPair (x : DimerX (scaleLevel 0 2)) :
    pairInclusion (by dsimp [rk]; norm_num : (2 : ℝ) ≤ rk 0) (toRk 0 x) =
      dimerToPair (by norm_num : (0 : ℝ) ≤ 2) x :=
  ext_coeffPair fun n ↦ by
    change coeffPair (pairInclusion _ (pairInclusion _ x.1)) n =
      coeffPair (pairInclusion _ x.1) n
    simp

private theorem toRk_incl (k : ℕ) (x : DimerX (scaleLevel (k + 1) 2)) :
    toRk k (dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) x) =
      pairInclusion (by rw [rk_succ]; linarith only : rk k ≤ rk (k + 1)) (toRk (k + 1) x) :=
  ext_coeffPair fun n ↦ by
    change coeffPair (pairInclusion _ (pairInclusion _ x.1)) n =
      coeffPair (pairInclusion _ (pairInclusion _ x.1)) n
    simp

private theorem inner_toRk_nub0 (k : ℕ) (x : DimerX (scaleLevel k 2)) :
    inner ℝ (pairInclusion (rk_nonneg k) (toRk k x)) nub0 = 0 := by
  rw [toRk_apply, pairInclusion_pairInclusion]
  exact (mem_XScale_iff (le_max_left 0 _) x.1).1 x.2

private def projRk (k : ℕ) : SobolevPair (rk k) →L[ℝ] DimerX (scaleLevel k 2) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        mkDimer (pairInclusion (max_le (rk_nonneg k) (rk_eq_scaleLevel k).symm.le)
          (y - inner ℝ (pairInclusion (rk_nonneg k) y) nub0 • nub0)) <| by
            rw [mem_XScale_iff, pairInclusion_pairInclusion, map_sub, map_smul,
              pairInclusion_nub0, inner_sub_left, real_inner_smul_left, inner_nub0_self,
              mul_one, sub_self]
      map_add' := fun x y ↦ ext_dimer <| by
        change pairInclusion _ _ = pairInclusion _ _ + pairInclusion _ _
        rw [← map_add]; congr 1
        simp only [map_add, inner_add_left, add_smul]; abel
      map_smul' := fun c x ↦ ext_dimer <| by
        change pairInclusion _ _ = c • pairInclusion _ _
        rw [← map_smul]; congr 1
        simp only [map_smul, real_inner_smul_left, smul_sub, smul_smul] }
    (1 + ‖(nub0 (s := rk k))‖) fun y ↦ by
      change ‖pairInclusion _ (y - inner ℝ (pairInclusion (rk_nonneg k) y) nub0 • nub0)‖ ≤
        (1 + ‖(nub0 (s := rk k))‖) * ‖y‖
      have hn0 : ‖(nub0 (s := 0))‖ = 1 :=
        (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 <| by
          rw [← real_inner_self_eq_norm_sq, inner_nub0_self, one_pow]
      have hsc : |inner ℝ (pairInclusion (rk_nonneg k) y) nub0| ≤ ‖y‖ :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [hn0, mul_one]; exact norm_pairInclusion_le (rk_nonneg k) y)
      refine (norm_pairInclusion_le _ _).trans ((norm_sub_le y _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc ‖y‖ + |inner ℝ (pairInclusion (rk_nonneg k) y) nub0| * ‖(nub0 (s := rk k))‖
          ≤ ‖y‖ + ‖y‖ * ‖(nub0 (s := rk k))‖ := by gcongr
        _ = (1 + ‖(nub0 (s := rk k))‖) * ‖y‖ := by ring

private theorem toRk_projRk_eq (k : ℕ) {y : SobolevPair (rk k)}
    (hy : inner ℝ (pairInclusion (rk_nonneg k) y) nub0 = 0) :
    toRk k (projRk k y) = y :=
  ext_coeffPair fun n ↦ by
    change coeffPair (pairInclusion _ (pairInclusion _
      (y - inner ℝ (pairInclusion (rk_nonneg k) y) nub0 • nub0))) n = coeffPair y n
    simp [hy]

private theorem linL_cast_eq {r₁ r₂ s₁ s₂ : ℝ} (hr : r₂ ≤ r₁) (hs : s₂ ≤ s₁)
    (h₁ : r₁ + 2 ≤ s₁) (h₂ : r₂ + 2 ≤ s₂) (κ m c ω : ℝ) (φ : SobolevPair s₁) :
    pairInclusion hr (linL r₁ s₁ h₁ κ m c ω φ) =
      linL r₂ s₂ h₂ κ m c ω (pairInclusion hs φ) :=
  ext_coeffPair fun n ↦ by simp

private theorem norm_pairInclusion_eq_of_eq {r s : ℝ} (h : r = s) (φ : SobolevPair s) :
    ‖pairInclusion h.le φ‖ = ‖φ‖ :=
  le_antisymm (norm_pairInclusion_le h.le φ) <| by
    simpa [pairInclusion_pairInclusion, pairInclusion_refl] using
      norm_pairInclusion_le h.symm.le (pairInclusion h.le φ)

private theorem inner_linL_nub0_eq_zero {r s : ℝ} (hr : 0 ≤ r) (h : r + 2 ≤ s)
    (κ m c ω : ℝ) (φ : SobolevPair s) :
    inner ℝ (pairInclusion hr (linL r s h κ m c ω φ)) nub0 = 0 := by
  have heq : pairInclusion hr (linL r s h κ m c ω φ) =
      linL 0 2 (by norm_num) κ m c ω (pairInclusion (by linarith : (2 : ℝ) ≤ s) φ) :=
    ext_coeffPair fun n ↦ by simp
  rw [heq]
  have h1 := inner_linL_eq 2 le_rfl κ m c ω (pairInclusion (by linarith : (2 : ℝ) ≤ s) φ) nub0
  rwa [pairInclusion_nub0, linL_nub0, inner_zero_right] at h1

private theorem inner_G_lvl_nub0_eq_zero {V₁ V₂ : ℝ → ℝ} (κ m : ℝ) (k : ℕ) (c : ℝ)
    (u : SobolevPair (rk k)) (ξ a : ℝ) :
    inner ℝ (pairInclusion (rk_nonneg k) (G_lvl V₁ V₂ κ m k c u ξ a)) nub0 = 0 := by
  let ω := criticalFreq κ m c + ξ
  let ff : SobolevPair (rk k) :=
    forceFactored (by dsimp [rk]; push_cast; linarith : (1 / 2 : ℝ) < rk k)
      V₁ V₂ a (DeltaPlus ω (nub1 κ m c + u))
  have h1 : inner ℝ (pairInclusion (rk_nonneg k) (DeltaMinus ω ff)) nub0 = 0 := by
    rw [pairInclusion_DeltaMinus, real_inner_comm, ← neg_eq_zero,
      ← inner_DeltaPlus_eq_neg_inner_DeltaMinus, DeltaPlus_nub0, inner_zero_left]
  have h2 := inner_linL_nub0_eq_zero (rk_nonneg k) le_rfl κ m c ω (nub1 κ m c)
  have h3 := inner_linL_nub0_eq_zero (rk_nonneg k) le_rfl κ m c (criticalFreq κ m c) (nub1 κ m c)
  rw [G_lvl_def, sourceG_def, map_sub, map_sub, inner_sub_left, inner_sub_left]
  change inner ℝ (pairInclusion (rk_nonneg k) (DeltaMinus ω ff)) nub0 -
    (inner ℝ (pairInclusion (rk_nonneg k) (linL _ _ le_rfl κ m c ω (nub1 κ m c))) nub0 -
      inner ℝ (pairInclusion (rk_nonneg k)
        (linL _ _ le_rfl κ m c (criticalFreq κ m c) (nub1 κ m c))) nub0) = 0
  rw [h1, h2, h3, sub_self, sub_zero]

private def conjDimer :
    (SobolevPair 2 →L[ℝ] SobolevPair 0) →L[ℝ] (DimerX 2 →L[ℝ] DimerX 0) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦
        (projDimer0.comp T).comp (dimerToPair (by norm_num : (0 : ℝ) ≤ 2)).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
    1 fun T ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun φ ↦ ?_
      change ‖projDimer0 (T (dimerToPair (by norm_num : (0 : ℝ) ≤ 2) φ))‖ ≤ ‖T‖ * ‖φ‖
      exact (norm_projDimer0_le _).trans ((T.le_opNorm _).trans_eq
        (by rw [(dimerToPair (by norm_num : (0 : ℝ) ≤ 2)).norm_map]))

private theorem conjDimer_apply (T : SobolevPair 2 →L[ℝ] SobolevPair 0) (φ : DimerX 2) :
    conjDimer T φ = projDimer0 (T (dimerToPair (by norm_num : (0 : ℝ) ≤ 2) φ)) := rfl

private theorem norm_conjDimer_le (T : SobolevPair 2 →L[ℝ] SobolevPair 0) :
    ‖conjDimer T‖ ≤ ‖T‖ :=
  (conjDimer.le_opNorm T).trans
    (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private def bilinDimer :
    (SobolevPair 2 →L[ℝ] SobolevPair 2 →L[ℝ] SobolevPair 0) →L[ℝ]
      (DimerX 2 →L[ℝ] DimerX 2 →L[ℝ] DimerX 0) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦
        (conjDimer.comp B).comp (dimerToPair (by norm_num : (0 : ℝ) ≤ 2)).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [conjDimer]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [conjDimer] }
    1 fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg B) fun u v ↦ ?_
      change ‖conjDimer (B (dimerToPair (by norm_num : (0 : ℝ) ≤ 2) u)) v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖
      exact ((conjDimer (B (dimerToPair (by norm_num : (0 : ℝ) ≤ 2) u))).le_opNorm v).trans
        (mul_le_mul (norm_conjDimer_le _) (le_rfl) (norm_nonneg _) (norm_nonneg _) |>.trans
          (mul_le_mul_of_nonneg_right ((B.le_opNorm _).trans_eq
            (by rw [(dimerToPair (by norm_num : (0 : ℝ) ≤ 2)).norm_map])) (norm_nonneg _)))

private theorem norm_bilinDimer_le (B : SobolevPair 2 →L[ℝ] SobolevPair 2 →L[ℝ] SobolevPair 0) :
    ‖bilinDimer B‖ ≤ ‖B‖ :=
  (bilinDimer.le_opNorm B).trans
    (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private theorem pairDeriv_nub0 {r s : ℝ} (h : r + 1 ≤ s) : pairDeriv h (nub0 (s := s)) = 0 :=
  ext_coeffPair fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · ext i; fin_cases i <;> simp [nub0_def, pairConstMode_def, hn]

private theorem dimer_sym_hyp {V₁ V₂ : ℝ → ℝ} (hV₁_3 : ContDiff ℝ 3 V₁)
    (hV₂_3 : ContDiff ℝ 3 V₂) (κ m c : ℝ) :
    let ι₂ : DimerX 2 →ₗᵢ[ℝ] SobolevPair 2 := dimerToPair (by norm_num : (0 : ℝ) ≤ 2)
    let ν₁ : DimerX 2 :=
      pairToDimer (by norm_num : (0 : ℝ) ≤ 2) (nub1_mem_XScale (by norm_num) κ m c)
    let ν₂ : DimerX 2 :=
      pairToDimer (by norm_num : (0 : ℝ) ≤ 2) (nub2_mem_XScale (by norm_num) κ m c)
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (iW : DimerX 2 →L[ℝ] W) (jW : W →L[ℝ] DimerX 0) (T : W →ₗ[ℝ] DimerX 0),
      jW.comp iW = dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ∧
      Function.Injective jW ∧
      (∀ (φ : DimerX 2) (ω : ℝ),
        inner ℝ (projDimer0 (Phib V₁ V₂ m c (ι₂ φ) ω)) (T (iW φ)) = 0) ∧
      (∀ φ : DimerX 2,
        inner ℝ (T (iW φ)) (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₁) =
          -inner ℝ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) φ) (T (iW ν₁)) ∧
        inner ℝ (T (iW φ)) (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₂) =
          -inner ℝ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) φ) (T (iW ν₂))) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
        T (iW ν₁) = (σ * τ) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₂ ∧
        T (iW ν₁) = (σ * τ) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₂ ∧
        T (iW ν₂) = -(σ * τ) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₁ := by
  let ι₂ : DimerX 2 →ₗᵢ[ℝ] SobolevPair 2 := dimerToPair (by norm_num : (0 : ℝ) ≤ 2)
  let ι₀ : DimerX 0 →ₗᵢ[ℝ] SobolevPair 0 := dimerToPair le_rfl
  let ν₁ : DimerX 2 :=
    pairToDimer (by norm_num : (0 : ℝ) ≤ 2) (nub1_mem_XScale (by norm_num) κ m c)
  let ν₂ : DimerX 2 :=
    pairToDimer (by norm_num : (0 : ℝ) ≤ 2) (nub2_mem_XScale (by norm_num) κ m c)
  have hι₂_ν₁ : ι₂ ν₁ = nub1 κ m c := dimerToPair_pairToDimer (by norm_num : (0 : ℝ) ≤ 2) _
  have hι₂_ν₂ : ι₂ ν₂ = nub2 κ m c := dimerToPair_pairToDimer (by norm_num : (0 : ℝ) ≤ 2) _
  have hι₀_incl_ν₁ :
      ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₁) = nub1 (s := 0) κ m c := by
    rw [dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), hι₂_ν₁, pairInclusion_nub1]
  have hι₀_incl_ν₂ :
      ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₂) = nub2 (s := 0) κ m c := by
    rw [dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), hι₂_ν₂, pairInclusion_nub2]
  let iW : DimerX 2 →L[ℝ] XScale 1 (by norm_num) :=
    ((pairInclusion (by norm_num : (1 : ℝ) ≤ 2)).comp ι₂.toContinuousLinearMap).codRestrict
      (XScale 1 (by norm_num)) fun φ ↦ by
        rw [mem_XScale_iff, ContinuousLinearMap.comp_apply, pairInclusion_pairInclusion]
        exact (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) (ι₂ φ)).1
          (dimerToPair_mem_XScale (by norm_num : (0 : ℝ) ≤ 2) φ)
  let jW : XScale 1 (by norm_num) →L[ℝ] DimerX 0 :=
    projDimer0.comp ((pairInclusion (by norm_num : (0 : ℝ) ≤ 1)).comp
      (XScale 1 (by norm_num)).subtypeL)
  let T : XScale 1 (by norm_num) →ₗ[ℝ] DimerX 0 :=
    (projDimer0.comp ((pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      (XScale 1 (by norm_num)).subtypeL)).toLinearMap
  have h_ι₀_T (φ : DimerX 2) :
      ι₀ (T (iW φ)) = pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (ι₂ φ) := by
    have hT_eq : T (iW φ) = projDimer0 (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (ι₂ φ)) := by
      change projDimer0 (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (pairInclusion (by norm_num : (1 : ℝ) ≤ 2) (ι₂ φ))) = _
      rw [pairDeriv_pairInclusion]
    have h0 : inner ℝ (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (ι₂ φ)) nub0 = 0 := by
      rw [← pairInclusion_nub0 (by norm_num : (0 : ℝ) ≤ 2),
        inner_pairDeriv_eq_neg (by norm_num : (0 : ℝ) + 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
        pairDeriv_nub0, inner_zero_right, neg_zero]
    rw [hT_eq, dimerToPair_projDimer0_eq h0]
  have hT1 : T (iW ν₁) =
      ((-1 : ℝ) * 1) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ν₂ := by
    apply ι₀.injective
    rw [h_ι₀_T, hι₂_ν₁, pairDeriv_nub1, map_smul, hι₀_incl_ν₂]; simp
  refine ⟨XScale 1 (by norm_num), inferInstance, inferInstance, inferInstance, iW, jW, T,
    ?_, ?_, ?_, ?_, -1, Or.inr rfl, 1, one_ne_zero, hT1, hT1, ?_⟩
  · refine ContinuousLinearMap.ext fun φ ↦ ι₀.injective ?_
    change ι₀ (projDimer0 (pairInclusion (by norm_num : (0 : ℝ) ≤ 1)
      (pairInclusion (by norm_num : (1 : ℝ) ≤ 2) (ι₂ φ)))) = _
    have hx0 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ι₂ φ)) nub0 = 0 :=
      (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) (ι₂ φ)).1
        (dimerToPair_mem_XScale (by norm_num : (0 : ℝ) ≤ 2) φ)
    rw [pairInclusion_pairInclusion, dimerToPair_projDimer0_eq hx0,
      dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2)]
  · intro w₁ w₂ h
    have h1 := congrArg ι₀ h
    change ι₀ (projDimer0 (pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₁.1)) =
      ι₀ (projDimer0 (pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₂.1)) at h1
    rw [dimerToPair_projDimer0_eq ((mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 1) w₁.1).1 w₁.2),
      dimerToPair_projDimer0_eq ((mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 1) w₂.1).1 w₂.2)] at h1
    exact Subtype.ext (pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 1) h1)
  · intro φ ω
    rw [← ι₀.inner_map_map, dimerToPair_projDimer0_eq (inner_Phib_nub0_eq_zero V₁ V₂ m c _ _),
      h_ι₀_T]
    exact inner_Phib_pairDeriv_eq_zero hV₁_3 hV₂_3 m c (ι₂ φ) ω
  · intro φ
    have h1 : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (nub1 κ m c) = ι₀ (T (iW ν₁)) := by
      rw [h_ι₀_T ν₁, hι₂_ν₁]
    have h2 : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (nub2 κ m c) = ι₀ (T (iW ν₂)) := by
      rw [h_ι₀_T ν₂, hι₂_ν₂]
    refine ⟨?_, ?_⟩
    · rw [← ι₀.inner_map_map, h_ι₀_T, hι₀_incl_ν₁, ← pairInclusion_nub1 (by norm_num : (0 : ℝ) ≤ 2),
        inner_pairDeriv_eq_neg (by norm_num : (0 : ℝ) + 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
        h1, ← dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), ι₀.inner_map_map]
    · rw [← ι₀.inner_map_map, h_ι₀_T, hι₀_incl_ν₂, ← pairInclusion_nub2 (by norm_num : (0 : ℝ) ≤ 2),
        inner_pairDeriv_eq_neg (by norm_num : (0 : ℝ) + 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
        h2, ← dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), ι₀.inner_map_map]
  · apply ι₀.injective
    rw [h_ι₀_T, hι₂_ν₂, pairDeriv_nub2, map_smul, hι₀_incl_ν₁]; simp

private theorem coerc_dimer_zero_two {κ m : ℝ} {C_coerc : ℝ}
    (h_co_unif : ∀ (r : ℝ) (hr : 0 ≤ r) (c : ℝ), speedOfSound κ (1 / m) < |c| →
      ∀ (ψ : SobolevPair (r + 2)) (η : SobolevPair r),
        linL r (r + 2) le_rfl κ m c (criticalFreq κ m c) ψ = η →
        inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) nub0 = 0 →
        inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) (nub1 κ m c) = 0 →
        inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) (nub2 κ m c) = 0 →
        inner ℝ (pairInclusion hr η) nub0 = 0 →
        inner ℝ (pairInclusion hr η) (nub1 κ m c) = 0 →
        inner ℝ (pairInclusion hr η) (nub2 κ m c) = 0 → ‖ψ‖ ≤ C_coerc * ‖η‖)
    {c : ℝ} (hc : speedOfSound κ (1 / m) < |c|) (ψ : SobolevPair 2) (η : SobolevPair 0)
    (hL : linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ψ = η)
    (hψ0 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) nub0 = 0)
    (hψ1 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) (nub1 κ m c) = 0)
    (hψ2 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) (nub2 κ m c) = 0)
    (hη0 : inner ℝ η nub0 = 0) (hη1 : inner ℝ η (nub1 κ m c) = 0)
    (hη2 : inner ℝ η (nub2 κ m c) = 0) : ‖ψ‖ ≤ C_coerc * ‖η‖ := by
  let ψ' : SobolevPair (0 + 2) := pairInclusion (by norm_num : (0 + 2 : ℝ) ≤ 2) ψ
  have hnorm : ‖ψ‖ = ‖ψ'‖ :=
    (norm_pairInclusion_eq_of_eq (by norm_num : (0 + 2 : ℝ) = 2) ψ).symm
  have hL' : linL 0 (0 + 2) le_rfl κ m c (criticalFreq κ m c) ψ' = η := by
    rw [← hL]; exact ext_coeffPair fun n ↦ by simp [ψ']
  have hinc : pairInclusion (by linarith : (0 : ℝ) ≤ 0 + 2) ψ' =
      pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ := by
    dsimp [ψ']; rw [pairInclusion_pairInclusion]
  rw [hnorm]
  exact h_co_unif 0 le_rfl c hc ψ' η hL' (by rwa [hinc]) (by rwa [hinc]) (by rwa [hinc])
    (by rwa [pairInclusion_refl]) (by rwa [pairInclusion_refl]) (by rwa [pairInclusion_refl])

end DimerFPUTScaleHelpers

/-! ### Dimer FPUT quantitative bifurcation specialization -/

section DimerFPUTQuant

/-- Uniform-in-`(ε, r)` quantitative bifurcation theorem specialized to the dimer FPUT periodic
traveling-wave problem `Phib V₁ V₂ m (cFn ε) φ ω = 0` on `{XScale r hr ⊆ SobolevPair r}_{r ≥ 0}`
(`arXiv:2412.17733v1`, Section 6.2 `sec: app of abstract quant`), for any supersonic wave-speed
family `c_min ≤ |cFn ε| ≤ c_max` (`speedOfSound κ (1 / m) < |cFn ε|`) on `(0, ε₀)`. -/
theorem thm_quant_dimer_fput {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ m : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    {ε₀ c_min c_max : ℝ} (hε₀ : 0 < ε₀) (hc_min : 0 < c_min) (cFn : ℝ → ℝ)
    (hcs : ∀ ε, 0 < ε → ε < ε₀ → speedOfSound κ (1 / m) < |cFn ε|)
    (hc_lo : ∀ ε, 0 < ε → ε < ε₀ → c_min ≤ |cFn ε|)
    (hc_hi : ∀ ε, 0 < ε → ε < ε₀ → |cFn ε| ≤ c_max) :
    ∃ a_star > 0, ∃ r₁ > 0,
      ∃ ψ_r : ∀ (r : ℝ), 0 ≤ r → ℝ → ℝ → SobolevPair r, ∃ ξ : ℝ → ℝ → ℝ,
        (∀ (r : ℝ) (hr : 0 ≤ r), ∃ C_r > 0, ∃ L_r > 0,
          ∀ ε, 0 < ε → ε < ε₀ →
            (∀ a : ℝ, |a| ≤ a_star → ‖ψ_r r hr ε a‖ + |ξ ε a| ≤ C_r * |a|) ∧
            (∀ a a' : ℝ, |a| ≤ a_star → |a'| ≤ a_star →
              ‖ψ_r r hr ε a - ψ_r r hr ε a'‖ + |ξ ε a - ξ ε a'| ≤ L_r * |a - a'|)) ∧
        (∀ ε, 0 < ε → ε < ε₀ →
          (∀ (r : ℝ) (hr : 0 ≤ r), ψ_r r hr ε 0 = 0) ∧ ξ ε 0 = 0 ∧
          (∀ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) (a : ℝ),
            pairInclusion hrs (ψ_r s hs ε a) = ψ_r r hr ε a) ∧
          (∀ a : ℝ, |a| ≤ a_star →
            Phib V₁ V₂ m (cFn ε) (a • (nub1 κ m (cFn ε) + ψ_r 2 (by norm_num) ε a))
              (criticalFreq κ m (cFn ε) + ξ ε a) = 0 ∧
            0 < criticalFreq κ m (cFn ε) + ξ ε a ∧
            ψ_r 2 (by norm_num) ε a ∈ XcInfty κ m (cFn ε) ∧
            (∀ (r : ℝ) (hr : 0 ≤ r), ψ_r r hr ε a ∈ XcScale r hr κ m (cFn ε)) ∧
            ‖ψ_r 2 (by norm_num) ε a‖ ≤ r₁ ∧ |ξ ε a| ≤ r₁) ∧
          (∀ (a : ℝ) (ψ' : SobolevPair 2) (ξ' : ℝ), |a| ≤ a_star → a ≠ 0 →
            ψ' ∈ XcInfty κ m (cFn ε) → ‖ψ'‖ ≤ r₁ → |ξ'| ≤ r₁ →
            Phib V₁ V₂ m (cFn ε) (a • (nub1 κ m (cFn ε) + ψ'))
              (criticalFreq κ m (cFn ε) + ξ') = 0 →
            ψ' = ψ_r 2 (by norm_num) ε a ∧ ξ' = ξ ε a)) := by
  have hc_max : c_min ≤ c_max :=
    (hc_lo (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)).trans
      (hc_hi (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀))
  have hc_max_pos : 0 < c_max := hc_min.trans_le hc_max
  have hV₁_4 : ContDiff ℝ 4 V₁ := hV₁.of_le (by simp)
  have hV₂_4 : ContDiff ℝ 4 V₂ := hV₂.of_le (by simp)
  have hV₁_3 : ContDiff ℝ 3 V₁ := hV₁.of_le (by simp)
  have hV₂_3 : ContDiff ℝ 3 V₂ := hV₂.of_le (by simp)
  let ι₂ : DimerX 2 →ₗᵢ[ℝ] SobolevPair 2 := dimerToPair (by norm_num : (0 : ℝ) ≤ 2)
  let ι₀ : DimerX 0 →ₗᵢ[ℝ] SobolevPair 0 := dimerToPair le_rfl
  let Φ : ℝ → DimerX 2 → ℝ → DimerX 0 := fun ε φ ω ↦
    projDimer0 (Phib V₁ V₂ m (cFn ε) (ι₂ φ) ω)
  let ω₀ : ℝ → ℝ := fun ε ↦ criticalFreq κ m (cFn ε)
  let ν₁ : ℝ → DimerX 2 := fun ε ↦
    pairToDimer (by norm_num : (0 : ℝ) ≤ 2) (nub1_mem_XScale (by norm_num) κ m (cFn ε))
  let ν₂ : ℝ → DimerX 2 := fun ε ↦
    pairToDimer (by norm_num : (0 : ℝ) ≤ 2) (nub2_mem_XScale (by norm_num) κ m (cFn ε))
  have hι₂_ν₁ (ε : ℝ) : ι₂ (ν₁ ε) = nub1 κ m (cFn ε) :=
    dimerToPair_pairToDimer (by norm_num : (0 : ℝ) ≤ 2) _
  have hι₂_ν₂ (ε : ℝ) : ι₂ (ν₂ ε) = nub2 κ m (cFn ε) :=
    dimerToPair_pairToDimer (by norm_num : (0 : ℝ) ≤ 2) _
  have hι₀_incl_ν₁ (ε : ℝ) :
      ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε)) =
        nub1 (s := 0) κ m (cFn ε) := by
    rw [dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), hι₂_ν₁, pairInclusion_nub1]
  have hι₀_incl_ν₂ (ε : ℝ) :
      ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)) =
        nub2 (s := 0) κ m (cFn ε) := by
    rw [dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), hι₂_ν₂, pairInclusion_nub2]
  have hι₀_Φ (ε : ℝ) (φ : DimerX 2) (ω : ℝ) :
      ι₀ (Φ ε φ ω) = Phib V₁ V₂ m (cFn ε) (ι₂ φ) ω :=
    dimerToPair_projDimer0_eq (inner_Phib_nub0_eq_zero V₁ V₂ m (cFn ε) (ι₂ φ) ω)
  have hι₀_linL (ε ω : ℝ) (φ : DimerX 2) :
      ι₀ (conjDimer (linL 0 2 (by norm_num) κ m (cFn ε) ω) φ) =
        linL 0 2 (by norm_num) κ m (cFn ε) ω (ι₂ φ) := by
    rw [conjDimer_apply]
    exact dimerToPair_projDimer0_eq (by
      simpa using inner_linL_nub0_eq_zero le_rfl (by norm_num) κ m (cFn ε) ω (ι₂ φ))
  have h_linOp (ε ω : ℝ) :
      quantLinOp Φ ε ω = conjDimer (linL 0 2 (by norm_num) κ m (cFn ε) ω) := by
    have hP0 := hasFDerivAt_Phib_zero hV₁_4 hV₂_4 hV₁'' hV₂'' m (cFn ε) ω
    rw [← map_zero ι₂] at hP0
    have h0 := (projDimer0.hasFDerivAt (x := Phib V₁ V₂ m (cFn ε) (ι₂ 0) ω)).comp (0 : DimerX 2)
      (hP0.comp (0 : DimerX 2) ι₂.toContinuousLinearMap.hasFDerivAt)
    have heq : projDimer0.comp
        ((linL 0 2 (by norm_num) κ m (cFn ε) ω).comp ι₂.toContinuousLinearMap) =
        conjDimer (linL 0 2 (by norm_num) κ m (cFn ε) ω) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have heq_fn : (fun ψ : DimerX 2 ↦ Φ ε ψ ω) =
        projDimer0 ∘ (fun φ ↦ Phib V₁ V₂ m (cFn ε) φ ω) ∘ ι₂ := rfl
    rw [quantLinOp_def, heq_fn, h0.fderiv, heq]
  have h_linDeriv_has (ε ω : ℝ) :
      HasDerivAt (fun ω' ↦ quantLinOp Φ ε ω')
        (conjDimer (linLPrime 0 2 (by norm_num) κ m (cFn ε) ω)) ω := by
    rw [show (fun ω' ↦ quantLinOp Φ ε ω') =
      fun ω' ↦ conjDimer (linL 0 2 (by norm_num) κ m (cFn ε) ω') from funext (h_linOp ε)]
    exact (conjDimer.hasFDerivAt (x := linL 0 2 (by norm_num) κ m (cFn ε) ω)).comp_hasDerivAt ω
      (hasDerivAt_linL 0 2 (by norm_num) κ m (cFn ε) ω)
  have h_linDeriv (ε ω : ℝ) :
      quantLinDeriv Φ ε ω = conjDimer (linLPrime 0 2 (by norm_num) κ m (cFn ε) ω) := by
    rw [quantLinDeriv_def, (h_linDeriv_has ε ω).deriv]
  have h_hess_has (ε : ℝ) (φ : DimerX 2) (ω : ℝ) :
      HasFDerivAt (fun ψ ↦ fderiv ℝ (fun χ ↦ Φ ε χ ω) ψ)
        (bilinDimer (PhibSecondFDeriv V₁ V₂ (ι₂ φ) ω)) φ := by
    have hf1 (ψ : DimerX 2) :
        fderiv ℝ (fun χ ↦ Φ ε χ ω) ψ =
          conjDimer (fderiv ℝ (fun ζ ↦ Phib V₁ V₂ m (cFn ε) ζ ω) (ι₂ ψ)) := by
      have hd := (projDimer0.hasFDerivAt (x := Phib V₁ V₂ m (cFn ε) (ι₂ ψ) ω)).comp ψ
        ((hasFDerivAt_Phib_fst hV₁_4 hV₂_4 m (cFn ε) (ι₂ ψ) ω).comp ψ
          ι₂.toContinuousLinearMap.hasFDerivAt)
      have heq_fn : (fun χ ↦ Φ ε χ ω) =
          projDimer0 ∘ (fun ζ ↦ Phib V₁ V₂ m (cFn ε) ζ ω) ∘ ι₂ := rfl
      rw [heq_fn, hd.fderiv, fderiv_Phib_fst hV₁_4 hV₂_4 m (cFn ε) (ι₂ ψ) ω]
      exact ContinuousLinearMap.ext fun _ ↦ rfl
    rw [show (fun ψ ↦ fderiv ℝ (fun χ ↦ Φ ε χ ω) ψ) =
      fun ψ ↦ conjDimer (fderiv ℝ (fun ζ ↦ Phib V₁ V₂ m (cFn ε) ζ ω) (ι₂ ψ)) from funext hf1]
    have h2 := (conjDimer.hasFDerivAt
      (x := fderiv ℝ (fun ζ ↦ Phib V₁ V₂ m (cFn ε) ζ ω) (ι₂ φ))).comp φ
      ((hasFDerivAt_fderiv_Phib_fst hV₁ hV₂ m (cFn ε) (ι₂ φ) ω).comp φ
        ι₂.toContinuousLinearMap.hasFDerivAt)
    exact h2.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl)
  have h_hess (ε : ℝ) (φ : DimerX 2) (ω : ℝ) :
      quantHessian Φ ε φ ω = bilinDimer (PhibSecondFDeriv V₁ V₂ (ι₂ φ) ω) := by
    rw [quantHessian_def, (h_hess_has ε φ ω).fderiv]
  let ω_star : ℝ := √(eigvalPlus κ (1 / m) (π / 2)) / c_max
  have hω_star : 0 < ω_star :=
    div_pos (Real.sqrt_pos.2 (eigvalPlus_pos hκ (one_div_pos.2 hm) (π / 2))) hc_max_pos
  let ω_min : ℝ := ω_star / 2
  have hω_min : 0 < ω_min := half_pos hω_star
  let b₀ : ℝ := min 1 (ω_star / 2)
  have hb₀ : 0 < b₀ := lt_min zero_lt_one (half_pos hω_star)
  let ω_max : ℝ := √((1 + κ) * (1 + 1 / m)) / c_min + b₀
  have hω₀_ge : ∀ ε, 0 < ε → ε < ε₀ → ω_star ≤ ω₀ ε := fun ε hε0 hε1 ↦
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (hc_min.trans_le (hc_lo ε hε0 hε1)) (hc_hi ε hε0 hε1)).trans
      (criticalFreq_ge hκ hm hhet (hcs ε hε0 hε1))
  have hω₀_le : ∀ ε, 0 < ε → ε < ε₀ → ω₀ ε ≤ √((1 + κ) * (1 + 1 / m)) / c_min :=
    fun ε hε0 hε1 ↦
      (criticalFreq_le hκ hm hhet (hcs ε hε0 hε1)).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc_min (hc_lo ε hε0 hε1))
  have hω_lb : ∀ {ε ω : ℝ}, 0 < ε → ε < ε₀ → |ω - ω₀ ε| ≤ b₀ / 4 → ω_min ≤ |ω| := by
    intro ε ω hε0 hε1 hω
    have hb1 : b₀ ≤ ω_star / 2 := min_le_right _ _
    have h1 := (abs_le.1 hω).1
    have h2 := hω₀_ge ε hε0 hε1
    exact (by dsimp [ω_min]; linarith : ω_min ≤ ω).trans (le_abs_self ω)
  have hω_ub : ∀ {ε ω : ℝ}, 0 < ε → ε < ε₀ → |ω - ω₀ ε| ≤ b₀ → |ω| ≤ ω_max := by
    intro ε ω hε0 hε1 hω
    have h1 := hω₀_le ε hε0 hε1
    have h2 : |ω₀ ε| = ω₀ ε :=
      abs_of_pos (criticalFreq_pos hκ hm hhet (hcs ε hε0 hε1))
    calc |ω| = |ω₀ ε + (ω - ω₀ ε)| := by ring_nf
      _ ≤ |ω₀ ε| + |ω - ω₀ ε| := abs_add_le _ _
      _ ≤ ω_max := by dsimp [ω_max]; linarith
  obtain ⟨δ_tr, hδ_tr, h_tr_unif⟩ := exists_pos_le_abs_inner_linLPrime_nub1 hκ hm hhet
  obtain ⟨C_coerc, hC_coerc, h_co_unif⟩ := coercive_estimate hκ hm hhet
  obtain ⟨K_B, hKB_pos, h_B_unif⟩ := norm_PhibSecondFDeriv_le hV₁ hV₂ hb₀.le
  obtain ⟨K_BLip, hKBLip_pos, h_BLip_unif⟩ := norm_PhibSecondFDeriv_sub_le hV₁ hV₂ hb₀.le
  let K_A : ℝ := 2 * c_max ^ 2 * ω_max * max 1 |m| + (1 + |κ|)
  let K_ALip : ℝ := 2 * c_max ^ 2 * max 1 |m| + (1 + |κ|)
  let L_base : ℝ → ℝ → DimerX 2 →L[ℝ] DimerX 0 :=
    fun ε ω ↦ conjDimer (linL 0 2 (by norm_num) κ m (cFn ε) ω)
  let L_step (k : ℕ) (ε ω : ℝ) :
      DimerX (scaleLevel (k + 1) 2) →L[ℝ] DimerX (scaleLevel k 2) :=
    (projRk k).comp ((linL (rk k) (rk (k + 1)) (by rw [rk_succ]) κ m (cFn ε) ω).comp
      (toRk (k + 1)).toContinuousLinearMap)
  have h_toRk_Lstep (k : ℕ) (ε ω : ℝ) (u : DimerX (scaleLevel (k + 1) 2)) :
      toRk k (L_step k ε ω u) =
        linL (rk k) (rk (k + 1)) (by rw [rk_succ]) κ m (cFn ε) ω (toRk (k + 1) u) :=
    toRk_projRk_eq k (inner_linL_nub0_eq_zero (rk_nonneg k) (by rw [rk_succ]) κ m (cFn ε) ω _)
  let G (k : ℕ) (ε : ℝ) (u : DimerX (scaleLevel k 2)) (ξ a : ℝ) :
      DimerX (scaleLevel k 2) :=
    projRk k (G_lvl V₁ V₂ κ m k (cFn ε) (toRk k u) ξ a)
  have h_toRk_G (k : ℕ) (ε : ℝ) (u : DimerX (scaleLevel k 2)) (ξ a : ℝ) :
      toRk k (G k ε u ξ a) = G_lvl V₁ V₂ κ m k (cFn ε) (toRk k u) ξ a :=
    toRk_projRk_eq k (inner_G_lvl_nub0_eq_zero κ m k (cFn ε) (toRk k u) ξ a)
  have h_triv : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω, Φ ε 0 ω = 0 := fun ε _ _ ω ↦ by
    apply ι₀.injective; rw [hι₀_Φ, map_zero, map_zero, Phib_zero hV₁' hV₂']
  have hd1 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : DimerX 2) (ω : ℝ),
      DifferentiableAt ℝ (fun χ ↦ Φ ε χ ω) φ := fun ε _ _ φ ω ↦
    ((projDimer0.hasFDerivAt (x := Phib V₁ V₂ m (cFn ε) (ι₂ φ) ω)).comp φ
      ((hasFDerivAt_Phib_fst hV₁_4 hV₂_4 m (cFn ε) (ι₂ φ) ω).comp φ
        ι₂.toContinuousLinearMap.hasFDerivAt)).differentiableAt
  have hd2 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : DimerX 2) (ω : ℝ),
      DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φ ε ζ ω) χ) φ := fun ε _ _ φ ω ↦
    (h_hess_has ε φ ω).differentiableAt
  have hc2 : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun p : DimerX 2 × ℝ ↦ quantHessian Φ ε p.1 p.2) :=
    fun ε _ _ ↦ by
      rw [show (fun p : DimerX 2 × ℝ ↦ quantHessian Φ ε p.1 p.2) =
          fun p ↦ bilinDimer (PhibSecondFDeriv V₁ V₂ (ι₂ p.1) p.2) from
        funext fun p ↦ h_hess ε p.1 p.2]
      exact bilinDimer.continuous.comp
        ((continuous_PhibSecondFDeriv hV₁ hV₂).comp (ι₂.continuous.prodMap continuous_id))
  have hdω : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φ ε ω') ω :=
    fun ε _ _ ω ↦ (h_linDeriv_has ε ω).differentiableAt
  have hcω : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun ω : ℝ ↦ quantLinDeriv Φ ε ω) :=
    fun ε _ _ ↦ by
      rw [show (fun ω : ℝ ↦ quantLinDeriv Φ ε ω) =
        fun ω ↦ conjDimer (linLPrime 0 2 (by norm_num) κ m (cFn ε) ω) from funext (h_linDeriv ε)]
      refine Metric.continuous_iff.2 fun ω₁ δ hδ ↦ ?_
      let K := 2 * cFn ε ^ 2 * max 1 |m| + (1 + |κ|)
      have hK : 0 < K := by positivity
      refine ⟨δ / K, div_pos hδ hK, fun ω₂ hω₂ ↦ ?_⟩
      rw [dist_eq_norm, ← map_sub]
      refine (norm_conjDimer_le _).trans_lt
        ((norm_linLPrime_sub_le 0 2 (by norm_num) κ m (cFn ε) ω₂ ω₁).trans_lt ?_)
      rw [Real.dist_eq, lt_div_iff₀ hK] at hω₂
      simpa [K, mul_comm] using hω₂
  have hker : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (quantLinOp Φ ε (ω₀ ε)).toLinearMap =
        Submodule.span ℝ ({ν₁ ε, ν₂ ε} : Set (DimerX 2)) := by
    intro ε hε0 hε1
    have hcs_c : speedOfSound κ (1 / m) < |cFn ε| := hcs ε hε0 hε1
    ext φ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h_linOp]
    rw [← ι₀.injective.eq_iff, map_zero, hι₀_linL]
    have hmemX : ι₂ φ ∈ XSpace := by
      rw [XSpace_def]; exact dimerToPair_mem_XScale (by norm_num : (0 : ℝ) ≤ 2) φ
    have hk_iff : linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) (ι₂ φ) = 0 ↔
        ι₂ φ ∈ ZcSpace κ m (cFn ε) := by
      rw [← ker_linL_inter_XSpace_eq_ZcSpace hκ hm hhet hcs_c, Submodule.mem_inf,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact ⟨fun h ↦ ⟨h, hmemX⟩, fun h ↦ h.1⟩
    rw [hk_iff, mem_ZcSpace_iff, ← hι₂_ν₁ ε, ← hι₂_ν₂ ε]
    constructor
    · intro hsp; obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hsp
      have hφ : φ = a • ν₁ ε + b • ν₂ ε :=
        ι₂.injective (by simpa [map_add, map_smul] using hab.symm)
      rw [hφ]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    · intro hsp; obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hsp
      rw [← hab, map_add, map_smul, map_smul]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
  have hcoker : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ ε (ω₀ ε))).toLinearMap =
        Submodule.span ℝ ({dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε),
          dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)} : Set (DimerX 0)) := by
    intro ε hε0 hε1
    have hcs_c : speedOfSound κ (1 / m) < |cFn ε| := hcs ε hε0 hε1
    ext η
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hadj_iff : ContinuousLinearMap.adjoint (quantLinOp Φ ε (ω₀ ε)) η = 0 ↔
        ∀ ψ : SobolevPair 2, inner ℝ (linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) ψ) (ι₀ η) = 0 := by
      constructor
      · intro hadj ψ
        let ψ_X : SobolevPair 2 :=
          ψ - inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) nub0 • nub0
        have hψ_X : ψ_X ∈ XScale 2 (by norm_num) := by
          rw [mem_XScale_iff, map_sub, map_smul, pairInclusion_nub0, inner_sub_left,
            real_inner_smul_left, inner_nub0_self, mul_one, sub_self]
        let φ : DimerX 2 := pairToDimer (by norm_num : (0 : ℝ) ≤ 2) hψ_X
        have hlin : linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) ψ =
            linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) (ι₂ φ) := by
          rw [dimerToPair_pairToDimer]; dsimp [ψ_X]
          rw [map_sub, map_smul, linL_nub0, smul_zero, sub_zero]
        rw [hlin, ← hι₀_linL, ← h_linOp, ι₀.inner_map_map,
          ← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
      · intro hall
        refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
        rw [ContinuousLinearMap.adjoint_inner_right, h_linOp, ← ι₀.inner_map_map, hι₀_linL]
        exact hall _
    have hker_adj :
        (∀ ψ : SobolevPair 2, inner ℝ (linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) ψ) (ι₀ η) = 0) ↔
          ContinuousLinearMap.adjoint (linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε)) (ι₀ η) = 0 :=
      ⟨fun h ↦ (inner_self_eq_zero (𝕜 := ℝ) |>.1 (by
        rw [ContinuousLinearMap.adjoint_inner_right]; exact h _)),
       fun h ψ ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]⟩
    have hmemY : ι₀ η ∈ YSpace := by rw [YSpace_def]; exact dimerToPair_mem_XScale le_rfl η
    have h_eq_span :
        ContinuousLinearMap.adjoint (linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε)) (ι₀ η) = 0 ↔
          ι₀ η ∈ ZcSpace κ m (cFn ε) := by
      rw [← ker_adjoint_linL_inter_YSpace_eq_ZcSpace hκ hm hhet hcs_c, Submodule.mem_inf,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact ⟨fun h ↦ ⟨h, hmemY⟩, fun h ↦ h.1⟩
    rw [hadj_iff, hker_adj, h_eq_span, mem_ZcSpace_iff, ← hι₀_incl_ν₁ ε, ← hι₀_incl_ν₂ ε]
    constructor
    · intro hsp; obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hsp
      have hη : η = a • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε) +
          b • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε) :=
        ι₀.injective (by simpa [map_add, map_smul] using hab.symm)
      rw [hη]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    · intro hsp; obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hsp
      rw [← hab, map_add, map_smul, map_smul]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
  have h_ortho_basis : ∀ ε, 0 < ε → ε < ε₀ →
      ‖dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε)‖ = 1 ∧
      inner ℝ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε))
        (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)) = 0 ∧
      ‖dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)‖ = 1 := by
    intro ε hε0 hε1
    obtain ⟨_, h11, h22, _, _, h12⟩ :=
      nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet (hcs ε hε0 hε1)).ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [← ι₀.norm_map, hι₀_incl_ν₁]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1
        (by rw [← real_inner_self_eq_norm_sq, h11, one_pow])
    · rw [← ι₀.inner_map_map, hι₀_incl_ν₁, hι₀_incl_ν₂]; exact h12
    · rw [← ι₀.norm_map, hι₀_incl_ν₂]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1
        (by rw [← real_inner_self_eq_norm_sq, h22, one_pow])
  have hν₁_bound : ∀ ε, 0 < ε → ε < ε₀ → ‖ν₁ ε‖ ≤ (2 : ℝ) ^ (2 : ℝ) := fun ε hε0 hε1 ↦ by
    rw [← ι₂.norm_map, hι₂_ν₁]
    exact norm_nub1_le 2 hκ hm hhet (hcs ε hε0 hε1)
  have h_transv : ∀ ε, 0 < ε → ε < ε₀ →
      δ_tr ≤ |inner ℝ (quantLinDeriv Φ ε (ω₀ ε) (ν₁ ε))
        (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε))| := by
    intro ε hε0 hε1
    have hcs_c : speedOfSound κ (1 / m) < |cFn ε| := hcs ε hε0 hε1
    obtain ⟨_, _, _, h01, _, _⟩ :=
      nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hcs_c).ne'
    rw [h_linDeriv, conjDimer_apply, hι₂_ν₁, ← ι₀.inner_map_map, hι₀_incl_ν₁]
    change δ_tr ≤ |inner ℝ (dimerToPair le_rfl (projDimer0
      (linLPrime 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) (nub1 κ m (cFn ε)))))
      (nub1 (s := 0) κ m (cFn ε))|
    rw [inner_projDimer0_of_ortho (by rw [real_inner_comm]; exact h01)]
    exact h_tr_unif (cFn ε) hcs_c
  have hcoerc : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ψ ∈ quantXInfty (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2))
        (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε))
        (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)),
        ‖ψ‖ ≤ C_coerc * ‖quantLinOp Φ ε (ω₀ ε) ψ‖ := by
    intro ε hε0 hε1 ψ hψ
    have hcs_c : speedOfSound κ (1 / m) < |cFn ε| := hcs ε hε0 hε1
    rw [mem_quantXInfty] at hψ
    have hψ0 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ι₂ ψ)) nub0 = 0 :=
      (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) (ι₂ ψ)).1
        (dimerToPair_mem_XScale (by norm_num : (0 : ℝ) ≤ 2) ψ)
    have hψ1 :
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ι₂ ψ)) (nub1 κ m (cFn ε)) = 0 := by
      rw [← hι₀_incl_ν₁ ε, ← dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2)]
      change inner ℝ (ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ψ))
        (ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε))) = 0
      rw [ι₀.inner_map_map]; exact hψ.1
    have hψ2 :
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ι₂ ψ)) (nub2 κ m (cFn ε)) = 0 := by
      rw [← hι₀_incl_ν₂ ε, ← dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2)]
      change inner ℝ (ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ψ))
        (ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε))) = 0
      rw [ι₀.inner_map_map]; exact hψ.2
    let η := linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε) (ι₂ ψ)
    have hη_mem := (mem_YcInfty_iff κ m (cFn ε) η).1 (linL_mem_YcInfty κ m (cFn ε) (ι₂ ψ))
    rw [← ι₂.norm_map, show ‖quantLinOp Φ ε (ω₀ ε) ψ‖ = ‖η‖ from by
      rw [← ι₀.norm_map, h_linOp, hι₀_linL]]
    exact coerc_dimer_zero_two h_co_unif hcs_c (ι₂ ψ) η rfl hψ0 hψ1 hψ2
      (by simpa [pairInclusion_refl] using hη_mem.1)
      (by simpa [pairInclusion_refl] using hη_mem.2.1)
      (by simpa [pairInclusion_refl] using hη_mem.2.2)
  have hA0 : ∀ ε, 0 < ε → ε < ε₀ → ‖quantLinDeriv Φ ε (ω₀ ε)‖ ≤ K_A := by
    intro ε hε0 hε1; rw [h_linDeriv]
    refine (norm_conjDimer_le _).trans ((norm_linLPrime_le 0 2 (by norm_num) κ m (cFn ε)
      (ω₀ ε)).trans ?_)
    have hc2 : cFn ε ^ 2 ≤ c_max ^ 2 := by
      rw [← sq_abs (cFn ε)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_hi ε hε0 hε1) 2
    have hω : |ω₀ ε| ≤ ω_max := hω_ub hε0 hε1 (by simp [hb₀.le])
    dsimp [K_A]; gcongr
  have hALip : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀ ε| < b₀ → |ω₂ - ω₀ ε| < b₀ →
      ‖quantLinDeriv Φ ε ω₁ - quantLinDeriv Φ ε ω₂‖ ≤ K_ALip * |ω₁ - ω₂| := by
    intro ε hε0 hε1 ω₁ ω₂ _ _
    rw [h_linDeriv, h_linDeriv, ← map_sub]
    refine (norm_conjDimer_le _).trans
      ((norm_linLPrime_sub_le 0 2 (by norm_num) κ m (cFn ε) ω₁ ω₂).trans ?_)
    have hc2 : cFn ε ^ 2 ≤ c_max ^ 2 := by
      rw [← sq_abs (cFn ε)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_hi ε hε0 hε1) 2
    dsimp [K_ALip]; gcongr
  have hB : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : DimerX 2) (ω : ℝ), ‖φ‖ + |ω - ω₀ ε| < b₀ →
      ‖quantHessian Φ ε φ ω‖ ≤ K_B := fun ε _ _ φ ω hφω ↦ by
    rw [h_hess]
    refine (norm_bilinDimer_le _).trans (h_B_unif (ι₂ φ) ω ?_)
    rw [ι₂.norm_map]; linarith [abs_nonneg (ω - ω₀ ε)]
  have hBLip : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ₁ φ₂ : DimerX 2) (ω₁ ω₂ : ℝ),
      ‖φ₁‖ + |ω₁ - ω₀ ε| < b₀ → ‖φ₂‖ + |ω₂ - ω₀ ε| < b₀ →
      ‖quantHessian Φ ε φ₁ ω₁ - quantHessian Φ ε φ₂ ω₂‖ ≤
        K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) := by
    intro ε _ _ φ₁ φ₂ ω₁ ω₂ h1 h2
    rw [h_hess, h_hess, ← map_sub]
    refine (norm_bilinDimer_le _).trans ?_
    have hsub := h_BLip_unif (φ₁ := ι₂ φ₁) (φ₂ := ι₂ φ₂) (ω₁ := ω₁) (ω₂ := ω₂)
      (by rw [ι₂.norm_map]; linarith [abs_nonneg (ω₁ - ω₀ ε)])
      (by rw [ι₂.norm_map]; linarith [abs_nonneg (ω₂ - ω₀ ε)])
    rwa [← map_sub ι₂, ι₂.norm_map] at hsub
  have h_sym : ∀ ε, 0 < ε → ε < ε₀ → ν₂ ε ≠ 0 →
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
        (iW : DimerX 2 →L[ℝ] W) (jW : W →L[ℝ] DimerX 0) (T : W →ₗ[ℝ] DimerX 0),
        jW.comp iW = dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) ∧
        Function.Injective jW ∧
        (∀ (φ : DimerX 2) (ω : ℝ), inner ℝ (Φ ε φ ω) (T (iW φ)) = 0) ∧
        (∀ φ : DimerX 2,
          inner ℝ (T (iW φ)) (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε)) =
            -inner ℝ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) φ) (T (iW (ν₁ ε))) ∧
          inner ℝ (T (iW φ)) (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)) =
            -inner ℝ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) φ) (T (iW (ν₂ ε)))) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
          T (iW (ν₁ ε)) =
            (σ * τ) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε) ∧
          T (iW (ν₁ ε)) =
            (σ * τ) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε) ∧
          T (iW (ν₂ ε)) =
            -(σ * τ) • dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε) :=
    fun ε _ _ _ ↦ dimer_sym_hyp hV₁_3 hV₂_3 κ m (cFn ε)
  have hG_coh : ∀ k ε, 0 < ε → ε < ε₀ → ∀ (u : DimerX (scaleLevel (k + 1) 2)) (ξ a : ℝ),
      dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) (G (k + 1) ε u ξ a) =
        G k ε (dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) u) ξ a := by
    intro k ε _ _ u ξ a
    apply (toRk k).injective
    rw [toRk_incl, h_toRk_G, h_toRk_G]
    rw [show pairInclusion (by rw [rk_succ]; linarith : rk k ≤ rk (k + 1))
        (G_lvl V₁ V₂ κ m (k + 1) (cFn ε) (toRk (k + 1) u) ξ a) =
        G_lvl V₁ V₂ κ m k (cFn ε)
          (pairInclusion (by rw [rk_succ]; linarith : rk k ≤ rk (k + 1)) (toRk (k + 1) u)) ξ a
      from pairInclusion_G_lvl (Nat.le_succ k) hV₁ hV₂ κ m (cFn ε) (toRk (k + 1) u) ξ a,
      toRk_incl]
  have hL_eq0 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (ψ : DimerX 2) (ξ a : ℝ), a ≠ 0 →
      Φ ε (a • (ν₁ ε + ψ)) (ω₀ ε + ξ) = 0 →
      L_base ε (ω₀ ε + ξ) ψ = dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (G 0 ε ψ ξ a) := by
    intro ε _ _ ψ ξ a ha hΦ
    apply ι₀.injective
    have hP : Phib V₁ V₂ m (cFn ε) (a • (nub1 κ m (cFn ε) + ι₂ ψ))
        (criticalFreq κ m (cFn ε) + ξ) = 0 := by
      have h0 := congrArg ι₀ hΦ
      rwa [hι₀_Φ, map_smul, map_add, hι₂_ν₁, map_zero] at h0
    have hL := linL_eq_G_lvl_of_Phib_eq_zero hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' ha
      (toRk_zero_eq_dimerToPair ψ) hP
    have h1 : ι₀ (L_base ε (ω₀ ε + ξ) ψ) = linL 0 2 (by norm_num) κ m (cFn ε) (ω₀ ε + ξ) (ι₂ ψ) :=
      hι₀_linL ε (ω₀ ε + ξ) ψ
    have h2 : ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (G 0 ε ψ ξ a)) =
        pairInclusion (by dsimp [rk]; norm_num : (0 : ℝ) ≤ rk 0)
          (G_lvl V₁ V₂ κ m 0 (cFn ε) (toRk 0 ψ) ξ a) := by
      rw [← h_toRk_G 0 ε (ψ : DimerX (scaleLevel 0 2)) ξ a]
      erw [dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), ← toRk_zero_eq_dimerToPair]
    rw [h1, h2]; exact hL
  have hL_boot0 : ∃ C_b0 > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (φ rhs : DimerX 2),
        L_base ε ω φ = dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) rhs →
        ∃ u₁ : DimerX (scaleLevel 1 2),
          dimerHilbertScale.incl (le_scaleLevel_succ 0 (by norm_num)) u₁ = φ ∧
            L_step 0 ε ω u₁ = rhs ∧ ‖u₁‖ ≤ C_b0 * (‖rhs‖ + ‖φ‖) := by
    obtain ⟨C_b0, hCb0, hboot0⟩ :=
      linL_bootstrapping_bound (r := 2) (by norm_num) κ hm.ne' hc_min hω_min
    refine ⟨C_b0, hCb0, fun ε hε0 hε1 ω hω φ rhs hL ↦ ?_⟩
    have hL0 : linL 0 2 (by norm_num) κ m (cFn ε) ω (ι₂ φ) =
        pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ι₂ rhs) := by
      have h' := congrArg ι₀ hL
      rwa [hι₀_linL, dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2)] at h'
    obtain ⟨u₁_p, hu₁_inc, hu₁_L, hu₁_norm⟩ :=
      hboot0 (hc_lo ε hε0 hε1) (hω_lb hε0 hε1 hω) (ι₂ φ) (ι₂ rhs) hL0
    let u₁_rk : SobolevPair (rk 1) :=
      pairInclusion (by dsimp [rk]; norm_num : rk 1 ≤ 2 + 2) u₁_p
    have hu₁_ortho : inner ℝ (pairInclusion (rk_nonneg 1) u₁_rk) nub0 = 0 := by
      dsimp [u₁_rk]
      rw [pairInclusion_pairInclusion, ← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) ≤ 2 + 2), hu₁_inc]
      exact (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) (ι₂ φ)).1
        (dimerToPair_mem_XScale (by norm_num : (0 : ℝ) ≤ 2) φ)
    let u₁ : DimerX (scaleLevel 1 2) := projRk 1 u₁_rk
    have h_toRk_u₁ : toRk 1 u₁ = u₁_rk := toRk_projRk_eq 1 hu₁_ortho
    refine ⟨u₁, ?_, ?_, ?_⟩
    · apply (toRk 0).injective; rw [toRk_incl, h_toRk_u₁]; dsimp [u₁_rk]
      rw [pairInclusion_pairInclusion, ← pairInclusion_pairInclusion
        (by dsimp [rk]; norm_num : rk 0 ≤ 2) (by norm_num : (2 : ℝ) ≤ 2 + 2), hu₁_inc]
      exact ext_coeffPair fun n ↦ by
        change coeffPair (pairInclusion _ (pairInclusion _ (valDimer φ))) n =
          coeffPair (pairInclusion _ (valDimer φ)) n
        simp only [pairInclusion_refl]
    · apply (toRk 0).injective; rw [h_toRk_Lstep, h_toRk_u₁]; dsimp [u₁_rk]
      have hc := linL_cast_eq (by dsimp [rk]; norm_num : rk 0 ≤ 2)
        (by dsimp [rk]; norm_num : rk 1 ≤ 2 + 2) le_rfl (by rw [rk_succ])
        κ m (cFn ε) ω u₁_p
      rw [← hc, hu₁_L]
      exact ext_coeffPair fun n ↦ by
        change coeffPair (pairInclusion _ (pairInclusion _ (valDimer rhs))) n =
          coeffPair (pairInclusion _ (valDimer rhs)) n
        simp only [pairInclusion_refl]
    · rw [← (toRk 1).norm_map u₁, h_toRk_u₁]
      calc ‖u₁_rk‖ ≤ ‖u₁_p‖ := norm_pairInclusion_le _ u₁_p
        _ ≤ C_b0 * (‖ι₂ rhs‖ + ‖ι₂ φ‖) := hu₁_norm
        _ = C_b0 * (‖rhs‖ + ‖φ‖) := by rw [ι₂.norm_map rhs, ι₂.norm_map φ]
  have hL_step_boot : ∀ k : ℕ, ∃ E > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (u rhs : DimerX (scaleLevel (k + 1) 2)),
        L_step k ε ω u = dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) rhs →
        ∃ u_next : DimerX (scaleLevel (k + 2) 2),
          dimerHilbertScale.incl (le_scaleLevel_succ (k + 1) (by norm_num)) u_next = u ∧
            L_step (k + 1) ε ω u_next = rhs ∧ ‖u_next‖ ≤ E * (‖rhs‖ + ‖u‖) := by
    obtain ⟨E, hE, hboot⟩ := linL_step_bootstrapping_bound κ hm.ne' hc_min hω_min
    refine fun k ↦ ⟨E, hE, fun ε hε0 hε1 ω hω u rhs hL ↦ ?_⟩
    have hL_rk : linL (rk k) (rk (k + 1)) (by rw [rk_succ]) κ m (cFn ε) ω (toRk (k + 1) u) =
        pairInclusion (by rw [rk_succ]; linarith : rk k ≤ rk (k + 1)) (toRk (k + 1) rhs) := by
      have h' := congrArg (toRk k) hL; rwa [h_toRk_Lstep, toRk_incl] at h'
    let u_c : SobolevPair (rk k + 2) :=
      pairInclusion (by rw [rk_succ] : rk k + 2 ≤ rk (k + 1)) (toRk (k + 1) u)
    let rhs_c : SobolevPair (rk k + 2) :=
      pairInclusion (by rw [rk_succ] : rk k + 2 ≤ rk (k + 1)) (toRk (k + 1) rhs)
    have hL_c : linL (rk k) (rk k + 2) le_rfl κ m (cFn ε) ω u_c =
        pairInclusion (by linarith : rk k ≤ rk k + 2) rhs_c := by
      have hc := linL_cast_eq le_rfl (by rw [rk_succ] : rk k + 2 ≤ rk (k + 1))
        (by rw [rk_succ]) le_rfl κ m (cFn ε) ω (toRk (k + 1) u)
      rw [← hc, hL_rk]; exact ext_coeffPair fun n ↦ by simp [rhs_c]
    obtain ⟨u_next_p, hun_inc, hun_L, hun_norm⟩ :=
      hboot (rk_nonneg k) (hc_lo ε hε0 hε1) (hω_lb hε0 hε1 hω) u_c rhs_c hL_c
    let u_next_rk : SobolevPair (rk (k + 2)) :=
      pairInclusion (by rw [rk_succ, rk_succ]; linarith : rk (k + 2) ≤ rk k + 4) u_next_p
    have hun_incl_rk :
        pairInclusion (by rw [rk_succ (k + 1)]; linarith : rk (k + 1) ≤ rk (k + 2)) u_next_rk =
          toRk (k + 1) u := by
      dsimp [u_next_rk]
      rw [pairInclusion_pairInclusion, ← pairInclusion_pairInclusion
        (by rw [rk_succ] : rk (k + 1) ≤ rk k + 2) (by linarith : rk k + 2 ≤ rk k + 4), hun_inc]
      exact ext_coeffPair fun n ↦ by simp [u_c]
    have hun_ortho : inner ℝ (pairInclusion (rk_nonneg (k + 2)) u_next_rk) nub0 = 0 := by
      rw [← pairInclusion_pairInclusion (rk_nonneg (k + 1))
        (by rw [rk_succ (k + 1)]; linarith : rk (k + 1) ≤ rk (k + 2)), hun_incl_rk]
      exact inner_toRk_nub0 (k + 1) u
    let u_next : DimerX (scaleLevel (k + 2) 2) := projRk (k + 2) u_next_rk
    have h_toRk_un : toRk (k + 2) u_next = u_next_rk := toRk_projRk_eq (k + 2) hun_ortho
    refine ⟨u_next, ?_, ?_, ?_⟩
    · apply (toRk (k + 1)).injective; rw [toRk_incl, h_toRk_un, hun_incl_rk]
    · apply (toRk (k + 1)).injective; rw [h_toRk_Lstep, h_toRk_un]; dsimp [u_next_rk]
      have hc := linL_cast_eq (by rw [rk_succ] : rk (k + 1) ≤ rk k + 2)
        (by rw [rk_succ, rk_succ]; linarith : rk (k + 2) ≤ rk k + 4)
        (by linarith) (by rw [rk_succ (k + 1)]) κ m (cFn ε) ω u_next_p
      rw [← hc, hun_L]; exact ext_coeffPair fun n ↦ by simp [rhs_c]
    · rw [← (toRk (k + 2)).norm_map u_next, h_toRk_un]
      calc ‖u_next_rk‖ ≤ ‖u_next_p‖ := norm_pairInclusion_le _ u_next_p
        _ ≤ E * (‖rhs_c‖ + ‖u_c‖) := hun_norm
        _ ≤ E * (‖toRk (k + 1) rhs‖ + ‖toRk (k + 1) u‖) := by
              gcongr <;> exact norm_pairInclusion_le _ _
        _ = E * (‖rhs‖ + ‖u‖) := by
          rw [(toRk (k + 1)).norm_map rhs, (toRk (k + 1)).norm_map u]
  have hG_bound : ∀ (k : ℕ) {Ξ_max A_max R_u : ℝ},
      0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u →
      ∃ C_G > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ (u : DimerX (scaleLevel k 2)) (ξ a : ℝ),
        |ξ| ≤ Ξ_max → |a| ≤ A_max → ‖u‖ ≤ R_u → ‖G k ε u ξ a‖ ≤ C_G * (|a| + |ξ|) := by
    intro k Ξ_max A_max R_u hΞ hA hR
    obtain ⟨C_G, hCG, hGb⟩ :=
      norm_G_lvl_le k hκ hm hhet hV₁ hV₂ hc_min hc_max hΞ hA hR
    refine ⟨C_G, hCG, fun ε hε0 hε1 u ξ a hξ ha hu ↦ ?_⟩
    rw [← (toRk k).norm_map (G k ε u ξ a), h_toRk_G]
    exact hGb (hcs ε hε0 hε1) (hc_lo ε hε0 hε1) (hc_hi ε hε0 hε1) hξ ha
      (by rwa [(toRk k).norm_map])
  have hG_lip : ∀ (k : ℕ) {Ξ_max A_max R_u R_next : ℝ},
      0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u → 0 ≤ R_next →
      ∃ L_G > 0, ∀ ε, 0 < ε → ε < ε₀ →
        ∀ (u₁ : DimerX (scaleLevel k 2)) (u₂_next : DimerX (scaleLevel (k + 1) 2))
          (ξ₁ ξ₂ a₁ a₂ : ℝ),
          |ξ₁| ≤ Ξ_max → |ξ₂| ≤ Ξ_max → |a₁| ≤ A_max → |a₂| ≤ A_max →
          ‖u₁‖ ≤ R_u → ‖u₂_next‖ ≤ R_next →
          ‖G k ε u₁ ξ₁ a₁ -
              G k ε (dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) u₂_next) ξ₂ a₂‖ ≤
            L_G * (‖u₁ - dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) u₂_next‖ +
              |ξ₁ - ξ₂| + |a₁ - a₂|) := by
    intro k Ξ_max A_max R_u R_next hΞ hA hRu hRn
    obtain ⟨L_G, hLG, hGlip⟩ :=
      norm_G_lvl_sub_le k hκ hm hhet hV₁ hV₂ hc_min hc_max hΞ hA hRu hRn
    refine ⟨L_G, hLG, fun ε hε0 hε1 u₁ u₂_next ξ₁ ξ₂ a₁ a₂ hξ₁ hξ₂ ha₁ ha₂ hu₁ hu₂ ↦ ?_⟩
    rw [← (toRk k).norm_map (_ - _), map_sub, h_toRk_G, h_toRk_G, toRk_incl]
    have hdiff := hGlip (u₁ := toRk k u₁) (u₂_next := toRk (k + 1) u₂_next)
      (hcs ε hε0 hε1) (hc_lo ε hε0 hε1) (hc_hi ε hε0 hε1) hξ₁ hξ₂ ha₁ ha₂
      (by rwa [(toRk k).norm_map]) (by rwa [(toRk (k + 1)).norm_map])
    refine hdiff.trans_eq ?_
    rw [← toRk_incl, ← map_sub, (toRk k).norm_map]
  have hL_step_lip : ∀ k : ℕ, ∃ K_L > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ,
      |ω₁ - ω₀ ε| ≤ b₀ / 4 → |ω₂ - ω₀ ε| ≤ b₀ / 4 →
      ‖L_step k ε ω₁ - L_step k ε ω₂‖ ≤ K_L * |ω₁ - ω₂| := by
    intro k
    let K_L : ℝ := c_max ^ 2 * (2 * ω_max) * max 1 |m| + (1 + |κ|)
    refine ⟨K_L, by positivity, fun ε hε0 hε1 ω₁ ω₂ hω₁ hω₂ ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [sub_apply, ← (toRk k).norm_map (_ - _), map_sub, h_toRk_Lstep, h_toRk_Lstep, ← sub_apply]
    have hl := (linL (rk k) (rk (k + 1)) (by rw [rk_succ]) κ m (cFn ε) ω₁ -
        linL (rk k) (rk (k + 1)) (by rw [rk_succ]) κ m (cFn ε) ω₂).le_opNorm (toRk (k + 1) u)
    have hsub := norm_linL_sub_le (by rw [rk_succ] : rk k + 2 ≤ rk (k + 1)) κ m (cFn ε) ω₁ ω₂
    have hc2 : cFn ε ^ 2 ≤ c_max ^ 2 := by
      rw [← sq_abs (cFn ε)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_hi ε hε0 hε1) 2
    have hω12 : |ω₁| + |ω₂| ≤ 2 * ω_max := by
      linarith [hω_ub hε0 hε1 (hω₁.trans (div_le_self hb₀.le (by norm_num))),
        hω_ub hε0 hε1 (hω₂.trans (div_le_self hb₀.le (by norm_num)))]
    have hKL_bd : cFn ε ^ 2 * (|ω₁| + |ω₂|) * max 1 |m| + (1 + |κ|) ≤ K_L := by
      dsimp [K_L]; gcongr
    exact hl.trans ((mul_le_mul_of_nonneg_right
      (hsub.trans (mul_le_mul_of_nonneg_right hKL_bd (abs_nonneg _))) (norm_nonneg _)).trans_eq
      (by rw [(toRk (k + 1)).norm_map]))
  have hL_step_norm_le : ∀ k : ℕ, ∃ C_hi > 0, ∃ C_lo > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (u : DimerX (scaleLevel (k + 1) 2)) (η : DimerX (scaleLevel k 2)),
        L_step k ε ω u = η →
        ‖u‖ ≤ C_hi * ‖η‖ + C_lo *
          ‖dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) u‖ := by
    obtain ⟨C_hi, hChi, C_lo, hClo, hnorm⟩ := linL_step_norm_le_of_eq κ hm.ne' hc_min hω_min
    refine fun k ↦ ⟨C_hi, hChi, C_lo, hClo, fun ε hε0 hε1 ω hω u η hL ↦ ?_⟩
    have hL_rk : linL (rk k) (rk (k + 1)) (by rw [rk_succ]) κ m (cFn ε) ω (toRk (k + 1) u) =
        toRk k η := by
      have h' := congrArg (toRk k) hL; rwa [h_toRk_Lstep] at h'
    let u_c : SobolevPair (rk k + 2) :=
      pairInclusion (by rw [rk_succ] : rk k + 2 ≤ rk (k + 1)) (toRk (k + 1) u)
    have hL_c : linL (rk k) (rk k + 2) le_rfl κ m (cFn ε) ω u_c = toRk k η := by
      have hc := linL_cast_eq le_rfl (by rw [rk_succ] : rk k + 2 ≤ rk (k + 1))
        (by rw [rk_succ]) le_rfl κ m (cFn ε) ω (toRk (k + 1) u)
      rw [← hc, hL_rk, pairInclusion_refl]
    have hbd := hnorm (rk_nonneg k) (hc_lo ε hε0 hε1) (hω_lb hε0 hε1 hω) u_c (toRk k η) hL_c
    have hu_eq : ‖u‖ = ‖u_c‖ := by
      rw [← (toRk (k + 1)).norm_map u]
      exact (norm_pairInclusion_eq_of_eq (rk_succ k).symm (toRk (k + 1) u)).symm
    have hinc_eq : pairInclusion (by linarith : rk k ≤ rk k + 2) u_c =
        toRk k (dimerHilbertScale.incl (le_scaleLevel_succ k (by norm_num)) u) := by
      dsimp [u_c]; rw [pairInclusion_pairInclusion, toRk_incl]
    rw [hu_eq]; exact hbd.trans_eq (by rw [hinc_eq, (toRk k).norm_map, (toRk k).norm_map])
  obtain ⟨a_star, ha_star, r₁, hr₁, ψ_raw, ξ, hr₁_le, hbounds, hsol⟩ :=
    thm_quant_semilinear dimerHilbertScale hε₀ (by norm_num : (0 : ℝ) < 2) Φ ω₀ ν₁ ν₂ ν₁ ν₂
      h_triv hd1 hd2 hc2 hdω hcω hker hcoker
      (fun ε hε0 hε1 ↦ (h_ortho_basis ε hε0 hε1).1)
      (fun ε hε0 hε1 ↦ (h_ortho_basis ε hε0 hε1).1)
      (fun ε hε0 hε1 ↦ (h_ortho_basis ε hε0 hε1).2.1)
      (fun ε hε0 hε1 ↦ Or.inr (h_ortho_basis ε hε0 hε1).2.2)
      hb₀ (by norm_num) hδ_tr hC_coerc (by positivity) (by positivity) hKB_pos.le hKBLip_pos.le
      hν₁_bound h_transv hcoerc hA0 hALip hB hBLip h_sym
      L_base L_step G hG_coh hL_eq0 hL_boot0 hL_step_boot hG_bound hG_lip hL_step_lip
      hL_step_norm_le
  let ψ_r : ∀ (r : ℝ), 0 ≤ r → ℝ → ℝ → SobolevPair r := fun r hr ε a ↦
    dimerToPair hr (ψ_raw r hr ε a)
  refine ⟨a_star, ha_star, r₁, hr₁, ψ_r, ξ, ?_, ?_⟩
  · intro r hr
    obtain ⟨C_r, hCr, L_r, hLr, hbd⟩ := hbounds r hr
    refine ⟨C_r, hCr, L_r, hLr, fun ε hε0 hε1 ↦ ⟨fun a ha ↦ ?_, fun a a' ha ha' ↦ ?_⟩⟩
    · simpa only [ψ_r, (dimerToPair hr).norm_map] using (hbd ε hε0 hε1).1 a ha
    · simpa only [ψ_r, ← map_sub, (dimerToPair hr).norm_map] using (hbd ε hε0 hε1).2 a a' ha ha'
  · intro ε hε0 hε1
    obtain ⟨h0_ψ, h0_ξ, hcoh, ha_sol, huniq⟩ := hsol ε hε0 hε1
    refine ⟨fun r hr ↦ by dsimp [ψ_r]; rw [h0_ψ r hr, map_zero], h0_ξ,
      fun r s hr hs hrs a ↦ ?_, fun a ha ↦ ?_, fun a ψ' ξ' ha ha_ne hψ' hψn hξn hP' ↦ ?_⟩
    · dsimp [ψ_r]; rw [← dimerToPair_incl hr hrs (ψ_raw s hs ε a), hcoh r s hr hs hrs a]
    · obtain ⟨hΦ_a, _, hq_r, hnorm_a, hξ_a⟩ := ha_sol a ha
      have hPhib : Phib V₁ V₂ m (cFn ε) (a • (nub1 κ m (cFn ε) + ψ_r 2 (by norm_num) ε a))
          (criticalFreq κ m (cFn ε) + ξ ε a) = 0 := by
        have h' := congrArg ι₀ hΦ_a
        rwa [hι₀_Φ, map_smul, map_add, hι₂_ν₁, map_zero] at h'
      have hω_pos : 0 < criticalFreq κ m (cFn ε) + ξ ε a := by
        have h1 : |ξ ε a| ≤ ω_star / 8 := hξ_a.trans (hr₁_le.trans
          (div_le_div_of_nonneg_right (min_le_right 1 (ω_star / 2)) (by norm_num) |>.trans_eq
            (by ring)))
        have h2 := hω₀_ge ε hε0 hε1
        linarith [(abs_le.1 h1).1]
      have hmem_r : ∀ (r : ℝ) (hr : 0 ≤ r), ψ_r r hr ε a ∈ XcScale r hr κ m (cFn ε) := by
        intro r hr
        have hx0 : inner ℝ (pairInclusion hr (ψ_r r hr ε a)) nub0 = 0 :=
          (mem_XScale_iff hr (ψ_r r hr ε a)).1 (dimerToPair_mem_XScale hr (ψ_raw r hr ε a))
        have hqi := (mem_quantXInfty _ _ _ _).1 (hq_r r hr)
        have hx1 : inner ℝ (pairInclusion hr (ψ_r r hr ε a)) (nub1 κ m (cFn ε)) = 0 := by
          rw [← hι₀_incl_ν₁ ε, ← dimerToPair_incl le_rfl hr]
          change inner ℝ (ι₀ (dimerHilbertScale.incl hr (ψ_raw r hr ε a)))
            (ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε))) = 0
          rw [ι₀.inner_map_map]; exact hqi.1
        have hx2 : inner ℝ (pairInclusion hr (ψ_r r hr ε a)) (nub2 κ m (cFn ε)) = 0 := by
          rw [← hι₀_incl_ν₂ ε, ← dimerToPair_incl le_rfl hr]
          change inner ℝ (ι₀ (dimerHilbertScale.incl hr (ψ_raw r hr ε a)))
            (ι₀ (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε))) = 0
          rw [ι₀.inner_map_map]; exact hqi.2
        exact (mem_XcScale_iff hr κ m (cFn ε) (ψ_r r hr ε a)).2 ⟨hx0, hx1, hx2⟩
      have hmem2 : ψ_r 2 (by norm_num) ε a ∈ XcInfty κ m (cFn ε) := by
        rw [XcInfty_def]; exact hmem_r 2 (by norm_num)
      refine ⟨hPhib, hω_pos, hmem2, hmem_r, ?_, hξ_a⟩
      dsimp only [ψ_r]; rw [ι₂.norm_map]; exact hnorm_a
    · have hψ'_mem := (mem_XcInfty_iff κ m (cFn ε) ψ').1 hψ'
      have hψ'_X : ψ' ∈ XScale 2 (by norm_num) :=
        (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) ψ').2 hψ'_mem.1
      let ψ_d : DimerX 2 := pairToDimer (by norm_num : (0 : ℝ) ≤ 2) hψ'_X
      have hψ_d_eq : ι₂ ψ_d = ψ' := dimerToPair_pairToDimer (by norm_num : (0 : ℝ) ≤ 2) hψ'_X
      have hψ_d_q : ψ_d ∈ quantXInfty (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2))
          (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₁ ε))
          (dimerHilbertScale.incl (by norm_num : (0 : ℝ) ≤ 2) (ν₂ ε)) := by
        rw [mem_quantXInfty, ← ι₀.inner_map_map, ← ι₀.inner_map_map,
          dimerToPair_incl le_rfl (by norm_num : (0 : ℝ) ≤ 2), hψ_d_eq, hι₀_incl_ν₁, hι₀_incl_ν₂]
        exact ⟨hψ'_mem.2.1, hψ'_mem.2.2⟩
      have hΦ_d : Φ ε (a • (ν₁ ε + ψ_d)) (ω₀ ε + ξ') = 0 := by
        apply ι₀.injective
        rw [hι₀_Φ, map_smul, map_add, hι₂_ν₁, hψ_d_eq, map_zero]
        exact hP'
      obtain ⟨hψu, hξu⟩ := huniq a ψ_d ξ' ha ha_ne hψ_d_q
        (by rwa [← ι₂.norm_map, hψ_d_eq]) hξn hΦ_d
      refine ⟨?_, hξu⟩
      calc ψ' = ι₂ ψ_d := hψ_d_eq.symm
        _ = ι₂ (ψ_raw 2 (by norm_num) ε a) := congrArg ι₂ hψu

end DimerFPUTQuant

end Papers.arxiv_2412_17733
