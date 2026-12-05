module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.NoiseAndMainBounds
public import Papers.arxiv_2410_03041.LocalBiasLowerBound
public import PaperLib.NumericalAnalysis.Approximation.BSplineHolder

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Adaptivity, Local Rates, and Risk Curves (`arXiv:2410.03041v4`)

Formalization of Section 6 (`localrates_new.tex`) and its proof appendix (`locrateproofs.tex`)
from `arXiv:2410.03041v4`, proved purely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Hölder classes and local Taylor approximation**: `HasZeroHolderOn`, `IsLocallyHolderOn`,
  `abs_sub_poly_le_of_isLocallyHolderOn`, `IsLocallyHolderOn.mono`, `gridRealLeft`,
  `gridRealRight`, `mem_Icc_gridReal_of_mem_symmInterval`.
- **Local bias control (`lem:bias`)**: `lem_bias_family`, `lem_bias`.
- **Local adaptive risk bound (`thm:mainada`)**: `localAdaBn`, `symmInterval_card_two_mul_le`,
  `thm_mainada_of_effNoise_le`, `thm_mainada_of_symm`, `thm_mainada_mtf`, `thm_mainada_dsmtf`.
- **Proxy risk curves and oversmoothing comparison (`lem:oversmooth_compare`)**: `proxyRiskMTF`,
  `proxyRiskLP`, `proxyOptLam`, `proxyRiskMTF_optLam_eq`, `proxyRiskMTF_optLam_le`,
  `proxyRiskLP_optLam_eq`, `lem_oversmooth_compare_lt`, `lem_oversmooth_compare_eq`,
  `lem_oversmooth_compare_gt`, `lem_oversmooth_compare`.

## Source correspondence

- Section 6 (`localrates_new.tex`) and its proof appendix (`locrateproofs.tex`) of
  `arXiv:2410.03041v4`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal BigOperators Polynomial

/-! ### 1. Hölder Classes, Local Taylor Bounds, and Grid Intervals -/

section HolderAndGrid

/-- Degenerate `α = 0` Hölder smoothness class `C^{r, 0}([a, b])`: `a < b`, `0 ≤ L`, `f` is `C^r`
on `Set.Icc a b`, and its `r`-th within-interval derivative has oscillation at most `L` on
`Set.Icc a b`. -/
def HasZeroHolderOn (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) (L : ℝ) : Prop :=
  a < b ∧ 0 ≤ L ∧ ContDiffOn ℝ r f (Set.Icc a b) ∧
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t| ≤ L

theorem hasZeroHolderOn_def (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) (L : ℝ) :
    HasZeroHolderOn f a b r L =
      (a < b ∧ 0 ≤ L ∧ ContDiffOn ℝ r f (Set.Icc a b) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
          |iteratedDerivWithin r f (Set.Icc a b) s -
            iteratedDerivWithin r f (Set.Icc a b) t| ≤ L) := by
  rw [HasZeroHolderOn]

theorem hasZeroHolderOn_iff {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {L : ℝ} :
    HasZeroHolderOn f a b r L ↔
      a < b ∧ 0 ≤ L ∧ ContDiffOn ℝ r f (Set.Icc a b) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
          |iteratedDerivWithin r f (Set.Icc a b) s -
            iteratedDerivWithin r f (Set.Icc a b) t| ≤ L :=
  Iff.rfl

/-- Local Hölder class `C^{r, α}([a, b])` for `α ∈ [0, 1] ∪ {⊤}` (`\label{def:holder}`),
supporting both nondegenerate intervals `a < b` and singleton intervals `a = b`. -/
def IsLocallyHolderOn (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) (α : WithTop ℝ) (L : ℝ) : Prop :=
  match α with
  | ⊤ => a ≤ b ∧ 0 ≤ L ∧ ∃ q : ℝ[X], q.natDegree ≤ r ∧ ∀ x ∈ Set.Icc a b, f x = q.eval x
  | (α₀ : ℝ) =>
    0 ≤ α₀ ∧ α₀ ≤ 1 ∧
      if a < b then
        if α₀ = 0 then HasZeroHolderOn f a b r L
        else BSpline.HasHolderSmoothDerivOn f a b r α₀ L
      else a = b ∧ 0 ≤ L

theorem isLocallyHolderOn_def (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) (α : WithTop ℝ) (L : ℝ) :
    IsLocallyHolderOn f a b r α L =
      (match α with
      | ⊤ => a ≤ b ∧ 0 ≤ L ∧ ∃ q : ℝ[X], q.natDegree ≤ r ∧ ∀ x ∈ Set.Icc a b, f x = q.eval x
      | (α₀ : ℝ) =>
        0 ≤ α₀ ∧ α₀ ≤ 1 ∧
          if a < b then
            if α₀ = 0 then HasZeroHolderOn f a b r L
            else BSpline.HasHolderSmoothDerivOn f a b r α₀ L
          else a = b ∧ 0 ≤ L) := by
  cases α with
  | top => rfl
  | coe α₀ => rfl

theorem isLocallyHolderOn_top_iff {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {L : ℝ} :
    IsLocallyHolderOn f a b r ⊤ L ↔
      a ≤ b ∧ 0 ≤ L ∧ ∃ q : ℝ[X], q.natDegree ≤ r ∧ ∀ x ∈ Set.Icc a b, f x = q.eval x :=
  Iff.rfl

theorem isLocallyHolderOn_coe_iff {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α₀ L : ℝ} :
    IsLocallyHolderOn f a b r (α₀ : ℝ) L ↔
      0 ≤ α₀ ∧ α₀ ≤ 1 ∧
        if a < b then
          if α₀ = 0 then HasZeroHolderOn f a b r L
          else BSpline.HasHolderSmoothDerivOn f a b r α₀ L
        else a = b ∧ 0 ≤ L :=
  Iff.rfl

theorem isLocallyHolderOn_of_hasHolderSmoothDerivOn {f : ℝ → ℝ} {a b : ℝ} {r : ℕ}
    {α₀ L : ℝ} (h : BSpline.HasHolderSmoothDerivOn f a b r α₀ L) :
    IsLocallyHolderOn f a b r (α₀ : ℝ) L := by
  rw [isLocallyHolderOn_coe_iff]
  refine ⟨h.alpha_pos.le, h.alpha_le_one, ?_⟩
  rw [ite_eq_left h.lt, ite_eq_right h.alpha_pos.ne']
  exact h

theorem IsLocallyHolderOn.le {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α : WithTop ℝ} {L : ℝ}
    (h : IsLocallyHolderOn f a b r α L) : a ≤ b := by
  cases α with
  | top => exact (isLocallyHolderOn_top_iff.mp h).1
  | coe α₀ =>
    obtain ⟨_, _, hbody⟩ := isLocallyHolderOn_coe_iff.mp h
    by_cases hab : a < b
    · exact hab.le
    · rw [ite_eq_right hab] at hbody
      exact hbody.1.le

theorem IsLocallyHolderOn.nonneg {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α : WithTop ℝ} {L : ℝ}
    (h : IsLocallyHolderOn f a b r α L) : 0 ≤ L := by
  cases α with
  | top => exact (isLocallyHolderOn_top_iff.mp h).2.1
  | coe α₀ =>
    obtain ⟨_, _, hbody⟩ := isLocallyHolderOn_coe_iff.mp h
    by_cases hab : a < b
    · rw [ite_eq_left hab] at hbody
      by_cases h0 : α₀ = 0
      · rw [ite_eq_left h0] at hbody; exact hbody.2.1
      · rw [ite_eq_right h0] at hbody; exact hbody.nonneg
    · rw [ite_eq_right hab] at hbody
      exact hbody.2

theorem IsLocallyHolderOn.exponent_nonneg {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α : WithTop ℝ}
    {L : ℝ} (h : IsLocallyHolderOn f a b r α L) : 0 ≤ (r : ℝ) + α.untopD 0 := by
  cases α with
  | top => simp only [WithTop.untopD_top, add_zero]; exact Nat.cast_nonneg r
  | coe α₀ =>
    obtain ⟨hα0, _⟩ := isLocallyHolderOn_coe_iff.mp h
    simp only [WithTop.untopD_coe]
    linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma iteratedDerivWithin_subset_Icc {f : ℝ → ℝ} {a b u v : ℝ} {m : ℕ}
    (huv : u < v) (hab : a < b) (hsub : Set.Icc u v ⊆ Set.Icc a b)
    (hf : ContDiffOn ℝ m f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    iteratedDerivWithin m f (Set.Icc u v) x = iteratedDerivWithin m f (Set.Icc a b) x := by
  rw [iteratedDerivWithin_eq_equiv_comp, iteratedDerivWithin_eq_equiv_comp,
    Function.comp_apply, Function.comp_apply,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc huv) (uniqueDiffOn_Icc hab) hf hx]

private lemma taylorWithinEval_subset_Icc {f : ℝ → ℝ} {a b u v x₀ x : ℝ} {m : ℕ}
    (huv : u < v) (hab : a < b) (hsub : Set.Icc u v ⊆ Set.Icc a b)
    (hf : ContDiffOn ℝ m f (Set.Icc a b)) (hx₀ : x₀ ∈ Set.Icc u v) :
    taylorWithinEval f m (Set.Icc u v) x₀ x = taylorWithinEval f m (Set.Icc a b) x₀ x := by
  simp only [taylor_within_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDerivWithin_subset_Icc huv hab hsub (hf.of_le (mod_cast hjle)) hx₀]

private theorem abs_sub_taylorWithinEval_le_of_hasZeroHolderOn {f : ℝ → ℝ} {a b : ℝ} {r : ℕ}
    {L : ℝ} (hf : HasZeroHolderOn f a b r L) {x₀ t : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    |f t - taylorWithinEval f r (Set.Icc a b) x₀ t| ≤
      (L / (r.factorial : ℝ)) * |t - x₀| ^ ((r : ℝ) + 0) := by
  rcases hf with ⟨hab, hL, hcd, hbound⟩
  rcases eq_or_ne x₀ t with rfl | hne
  · rw [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  · cases r with
    | zero =>
      rw [taylor_within_zero_eval, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
        zero_add, Real.rpow_zero, mul_one]
      simpa only [iteratedDerivWithin_zero] using hbound t ht x₀ hx₀
    | succ m =>
      have huv : min x₀ t < max x₀ t := min_lt_max.mpr hne
      have hsub : Set.uIcc x₀ t ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ ht
      have hf_u : ContDiffOn ℝ (m + 1 : ℕ) f (Set.uIcc x₀ t) := hcd.mono hsub
      have hu : UniqueDiffOn ℝ (Set.uIcc x₀ t) := uniqueDiffOn_uIcc hne
      have hd : DifferentiableOn ℝ (iteratedDerivWithin m f (Set.uIcc x₀ t))
          (Set.uIcc x₀ t) :=
        hf_u.differentiableOn_iteratedDerivWithin (mod_cast m.lt_succ_self) hu
      obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange hne hf_u.of_succ
        (hd.mono Set.Ioo_subset_Icc_self)
      have hξ_u : ξ ∈ Set.uIcc x₀ t := Set.Ioo_subset_Icc_self hξ
      have hξ_ab : ξ ∈ Set.Icc a b := hsub hξ_u
      have htay_eq : taylorWithinEval f m (Set.uIcc x₀ t) x₀ t =
          taylorWithinEval f m (Set.Icc a b) x₀ t :=
        taylorWithinEval_subset_Icc huv hab hsub hcd.of_succ Set.left_mem_uIcc
      have hder_eq : iteratedDerivWithin (m + 1) f (Set.uIcc x₀ t) ξ =
          iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ :=
        iteratedDerivWithin_subset_Icc huv hab hsub hcd hξ_u
      rw [htay_eq, hder_eq] at hlag
      have hdiff : f t - taylorWithinEval f (m + 1) (Set.Icc a b) x₀ t =
          (iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ -
            iteratedDerivWithin (m + 1) f (Set.Icc a b) x₀) *
            (t - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [taylorWithinEval_succ, smul_eq_mul, sub_add_eq_sub_sub, hlag, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
          show (m : ℝ) + 1 ≠ 0 by positivity]
      rw [hdiff, abs_div, abs_mul, abs_pow, Nat.abs_cast, add_zero, Real.rpow_natCast]
      have hb := hbound ξ hξ_ab x₀ hx₀
      calc |iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ -
              iteratedDerivWithin (m + 1) f (Set.Icc a b) x₀| *
              |t - x₀| ^ (m + 1) / ((m + 1).factorial : ℝ)
          ≤ L * |t - x₀| ^ (m + 1) / ((m + 1).factorial : ℝ) := by gcongr
        _ = (L / ((m + 1).factorial : ℝ)) * |t - x₀| ^ (m + 1) := by ring

/-- Restriction of `IsLocallyHolderOn` to a subinterval `[a, b] ⊆ [a', b']`. -/
theorem IsLocallyHolderOn.mono {f : ℝ → ℝ} {a' b' a b : ℝ} {r : ℕ}
    {α : WithTop ℝ} {L : ℝ} (hf : IsLocallyHolderOn f a' b' r α L)
    (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b') :
    IsLocallyHolderOn f a b r α L := by
  have hsub : Set.Icc a b ⊆ Set.Icc a' b' := Set.Icc_subset_Icc ha hb
  cases α with
  | top =>
    obtain ⟨_, hL, q, hdeg, hq⟩ := isLocallyHolderOn_top_iff.mp hf
    exact isLocallyHolderOn_top_iff.mpr ⟨hab, hL, q, hdeg, fun x hx ↦ hq x (hsub hx)⟩
  | coe α₀ =>
    obtain ⟨hα0, hα1, hbody⟩ := isLocallyHolderOn_coe_iff.mp hf
    rw [isLocallyHolderOn_coe_iff]
    refine ⟨hα0, hα1, ?_⟩
    by_cases hlt : a < b
    · have hlt' : a' < b' := lt_of_le_of_lt ha (hlt.trans_le hb)
      rw [ite_eq_left hlt]
      rw [ite_eq_left hlt'] at hbody
      by_cases h0 : α₀ = 0
      · rw [ite_eq_left h0] at hbody ⊢
        rcases hbody with ⟨_, hL, hcd, hbound⟩
        refine ⟨hlt, hL, hcd.mono hsub, fun s hs t ht ↦ ?_⟩
        rw [iteratedDerivWithin_subset_Icc hlt hlt' hsub hcd hs,
          iteratedDerivWithin_subset_Icc hlt hlt' hsub hcd ht]
        exact hbound s (hsub hs) t (hsub ht)
      · rw [ite_eq_right h0] at hbody ⊢
        rw [BSpline.hasHolderSmoothDerivOn_iff]
        refine ⟨hlt, hbody.alpha_pos, hbody.alpha_le_one, hbody.nonneg,
          hbody.contDiffOn.mono hsub, fun s hs t ht ↦ ?_⟩
        rw [iteratedDerivWithin_subset_Icc hlt hlt' hsub hbody.contDiffOn hs,
          iteratedDerivWithin_subset_Icc hlt hlt' hsub hbody.contDiffOn ht]
        exact hbody.bound (hsub hs) (hsub ht)
    · rw [ite_eq_right hlt]
      exact ⟨le_antisymm hab (le_of_not_gt hlt), hf.nonneg⟩

/-- Local polynomial Taylor approximation bound on `IsLocallyHolderOn` covering all cases
`α₀ ∈ (0, 1]`, `α₀ = 0`, `α = ⊤`, and `a = b`. -/
theorem abs_sub_poly_le_of_isLocallyHolderOn {f : ℝ → ℝ} {a b : ℝ} {r : ℕ}
    {α : WithTop ℝ} {L : ℝ} (hf : IsLocallyHolderOn f a b r α L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    ∃ q : ℝ[X], q.natDegree ≤ r ∧
      ∀ t ∈ Set.Icc a b,
        |f t - q.eval t| ≤
          ((if α = ⊤ then 0 else L) / (r.factorial : ℝ)) *
            |t - x₀| ^ ((r : ℝ) + α.untopD 0) := by
  cases α with
  | top =>
    obtain ⟨_, _, q, hdeg, hq⟩ := isLocallyHolderOn_top_iff.mp hf
    refine ⟨q, hdeg, fun t ht ↦ ?_⟩
    rw [hq t ht, sub_self, abs_zero, ite_eq_left rfl, zero_div, zero_mul]
  | coe α₀ =>
    simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
    obtain ⟨_, _, hbody⟩ := isLocallyHolderOn_coe_iff.mp hf
    by_cases hab : a < b
    · rw [ite_eq_left hab] at hbody
      by_cases h0 : α₀ = 0
      · subst h0
        rw [ite_eq_left rfl] at hbody
        refine ⟨BSpline.taylorWithinPoly f r (Set.Icc a b) x₀,
          BSpline.natDegree_taylorWithinPoly_le f r (Set.Icc a b) x₀, fun t ht ↦ ?_⟩
        rw [BSpline.eval_taylorWithinPoly]
        exact abs_sub_taylorWithinEval_le_of_hasZeroHolderOn hbody hx₀ ht
      · rw [ite_eq_right h0] at hbody
        refine ⟨BSpline.taylorWithinPoly f r (Set.Icc a b) x₀,
          BSpline.natDegree_taylorWithinPoly_le f r (Set.Icc a b) x₀, fun t ht ↦ ?_⟩
        rw [BSpline.eval_taylorWithinPoly]
        exact BSpline.abs_sub_taylorWithinEval_le_of_hasHolderSmoothDerivOn hbody hx₀ ht
    · rw [ite_eq_right hab] at hbody
      obtain ⟨rfl, hL⟩ := hbody
      refine ⟨Polynomial.C (f x₀), by simp [Polynomial.natDegree_C], fun t ht ↦ ?_⟩
      have hta : t = a := le_antisymm ht.2 ht.1
      have hx₀a : x₀ = a := le_antisymm hx₀.2 hx₀.1
      subst hta
      subst hx₀a
      simp only [Polynomial.eval_C, sub_self, abs_zero]
      exact mul_nonneg (div_nonneg hL (Nat.cast_nonneg _)) (Real.rpow_nonneg le_rfl _)

/-- Left real endpoint of the grid neighborhood `[i₀ ± s₀]/n` clamped to `[1/n, 1]`. -/
noncomputable def gridRealLeft {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) : ℝ :=
  max ((i₀.val + 1 : ℝ) - s₀) 1 / (n : ℝ)

/-- Right real endpoint of the grid neighborhood `[i₀ ± s₀]/n` clamped to `[1/n, 1]`. -/
noncomputable def gridRealRight {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) : ℝ :=
  min ((i₀.val + 1 : ℝ) + s₀) (n : ℝ) / (n : ℝ)

theorem gridRealLeft_def {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) :
    gridRealLeft i₀ s₀ = max ((i₀.val + 1 : ℝ) - s₀) 1 / (n : ℝ) := by
  rw [gridRealLeft]

theorem gridRealRight_def {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) :
    gridRealRight i₀ s₀ = min ((i₀.val + 1 : ℝ) + s₀) (n : ℝ) / (n : ℝ) := by
  rw [gridRealRight]

theorem one_div_le_gridRealLeft {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) :
    1 / (n : ℝ) ≤ gridRealLeft i₀ s₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  rw [gridRealLeft_def]
  exact div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le

theorem gridRealRight_le_one {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) :
    gridRealRight i₀ s₀ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  rw [gridRealRight_def]
  exact (div_le_one hn_pos).mpr (min_le_right _ _)

theorem gridRealLeft_le_gridRealRight {n : ℕ} (i₀ : Fin n) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    gridRealLeft i₀ s₀ ≤ gridRealRight i₀ s₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  rw [gridRealLeft_def, gridRealRight_def]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have h1 : (1 : ℝ) ≤ (i₀.val + 1 : ℝ) := by
    have : (0 : ℝ) ≤ (i₀.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hn_ge : (i₀.val + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i₀.isLt
  exact (max_le (by linarith) h1).trans (le_min (by linarith) hn_ge)

/-- Grid coordinates in `symmInterval i₀ (Nat.floor s₀)` map into
`Set.Icc (gridRealLeft i₀ s₀) (gridRealRight i₀ s₀)`. -/
theorem mem_Icc_gridReal_of_mem_symmInterval {n : ℕ} {i₀ t : Fin n} {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (ht : t ∈ symmInterval i₀ (Nat.floor s₀)) :
    ((t.val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (gridRealLeft i₀ s₀) (gridRealRight i₀ s₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  have ht_mem := mem_symmInterval.mp ht
  have hfloor : ((Nat.floor s₀ : ℕ) : ℝ) ≤ s₀ := Nat.floor_le hs₀
  rw [Set.mem_Icc, gridRealLeft_def, gridRealRight_def]
  refine ⟨div_le_div_of_nonneg_right (max_le ?_ ?_) hn_pos.le,
    div_le_div_of_nonneg_right (le_min ?_ ?_) hn_pos.le⟩
  · have hnat : i₀.val ≤ t.val + Nat.floor s₀ := by omega
    have hcast : (i₀.val : ℝ) ≤ (t.val : ℝ) + (Nat.floor s₀ : ℝ) := by exact_mod_cast hnat
    push_cast
    linarith
  · exact_mod_cast (Nat.succ_pos t.val : 1 ≤ t.val + 1)
  · have hnat : t.val ≤ i₀.val + Nat.floor s₀ := by omega
    have hcast : (t.val : ℝ) ≤ (i₀.val : ℝ) + (Nat.floor s₀ : ℝ) := by exact_mod_cast hnat
    push_cast
    linarith
  · exact_mod_cast Nat.succ_le_of_lt t.isLt

end HolderAndGrid

/-! ### 2. Local Bias Control (`lem:bias`) -/

section LocalBiasControl

private theorem sum_fin_euclidean_apply {m ι : ℕ} (f : Fin ι → EuclideanSpace ℝ (Fin m))
    (t : Fin m) : (∑ j : Fin ι, f j) t = ∑ j : Fin ι, f j t := by
  simp

private theorem poly_eval_mem_polyOnInterval {n r : ℕ} (I : Finset (Fin n)) {q : ℝ[X]}
    (hq : q.natDegree ≤ r) :
    (WithLp.toLp 2 fun t : Fin n ↦
      if t ∈ I then q.eval (((t.val + 1 : ℕ) : ℝ) / (n : ℝ)) else 0) ∈
        polyOnInterval n r I := by
  have heq : (WithLp.toLp 2 fun t : Fin n ↦
      if t ∈ I then q.eval (((t.val + 1 : ℕ) : ℝ) / (n : ℝ)) else 0) =
      ∑ k : Fin (r + 1),
        (q.coeff k.val / (n : ℝ) ^ k.val) • intervalMonomialVec n I k.val := by
    ext t
    rw [sum_fin_euclidean_apply]
    by_cases ht : t ∈ I
    · simp only [ht, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        intervalMonomialVec_apply]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow]
      ring
    · rw [PiLp.toLp_apply, ite_eq_right ht]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      rw [PiLp.smul_apply, smul_eq_mul, intervalMonomialVec_apply, ite_eq_right ht, mul_zero]
  rw [heq]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  rw [polyOnInterval_def]
  exact Submodule.subset_span ⟨k, rfl⟩

private theorem abs_grid_sub_le_card_div {n : ℕ} {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) {s t : Fin n} (hs : s ∈ J) (ht : t ∈ J) :
    |((s.val + 1 : ℕ) : ℝ) / (n : ℝ) - ((t.val + 1 : ℕ) : ℝ) / (n : ℝ)| ≤
      (J.card : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos s)
  have hJeq := eq_Icc_min'_max' hJ
  let hne := nonempty_of_mem_discreteIntervals hJ
  let a := J.min' hne
  let b := J.max' hne
  have hs_icc : s ∈ Finset.Icc a b := hJeq ▸ hs
  have ht_icc : t ∈ Finset.Icc a b := hJeq ▸ ht
  rw [Finset.mem_Icc] at hs_icc ht_icc
  have hab : a ≤ b := hs_icc.1.trans hs_icc.2
  have hcard : J.card = b.val - a.val + 1 := by
    conv_lhs => rw [hJeq]
    exact card_Icc_fin hab
  have hs_nat : a.val ≤ s.val ∧ s.val ≤ b.val := hs_icc
  have ht_nat : a.val ≤ t.val ∧ t.val ≤ b.val := ht_icc
  have hdiff_nat : |(s.val : ℝ) - (t.val : ℝ)| ≤ (J.card : ℝ) := by
    have ha_s : (a.val : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hs_nat.1
    have hs_b : (s.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hs_nat.2
    have ha_t : (a.val : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast ht_nat.1
    have ht_b : (t.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast ht_nat.2
    have hcard_real : (b.val : ℝ) - (a.val : ℝ) + 1 = (J.card : ℝ) := by
      have hab_val : a.val ≤ b.val := hab
      have hnat : b.val + 1 = J.card + a.val := by omega
      have hcast : (b.val : ℝ) + 1 = (J.card : ℝ) + (a.val : ℝ) := by exact_mod_cast hnat
      linarith
    rw [abs_le]
    constructor <;> linarith
  have heq : ((s.val + 1 : ℕ) : ℝ) / (n : ℝ) - ((t.val + 1 : ℕ) : ℝ) / (n : ℝ) =
      ((s.val : ℝ) - (t.val : ℝ)) / (n : ℝ) := by
    push_cast
    ring
  rw [heq, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hdiff_nat hn_pos.le

/-- At singleton `{i}`, both general-family biases vanish whenever `{i} ∈ S_i` and every member
of `S_i` contains `i`. -/
theorem familyBias_singleton_zero {n r : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n}
    (hS_mem : ∀ I ∈ S_i, I ∈ discreteIntervals n ∧ i ∈ I) (hsing : ({i} : Finset (Fin n)) ∈ S_i)
    (θstar : EuclideanSpace ℝ (Fin n)) :
    familyBiasPos S_i r i {i} θstar = 0 ∧ familyBiasNeg S_i r i {i} θstar = 0 := by
  have hterm : ∀ I ∈ familySubintervals S_i {i}, localPolyProj r I θstar i - θstar i = 0 := by
    intro I hI
    obtain ⟨hI_S, hsub⟩ := mem_familySubintervals.mp hI
    have hiI : i ∈ I := (hS_mem I hI_S).2
    have hIeq : I = {i} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hiI)
    subst hIeq
    simp [localPolyProj_singleton]
  constructor
  · rw [familyBiasPos_def, dite_eq_left hsing]
    refine le_antisymm (Finset.sup'_le _ _ fun I hI ↦ (hterm I hI).le) ?_
    have hmem : ({i} : Finset (Fin n)) ∈ familySubintervals S_i {i} :=
      mem_familySubintervals.mpr ⟨hsing, Finset.Subset.rfl⟩
    exact (hterm {i} hmem).symm.trans_le
      (Finset.le_sup' (fun I ↦ localPolyProj r I θstar i - θstar i) hmem)
  · rw [familyBiasNeg_def, dite_eq_left hsing]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun I hI ↦ (hterm I hI).ge)
    have hmem : ({i} : Finset (Fin n)) ∈ familySubintervals S_i {i} :=
      mem_familySubintervals.mpr ⟨hsing, Finset.Subset.rfl⟩
    exact (Finset.inf'_le (fun I ↦ localPolyProj r I θstar i - θstar i) hmem).trans
      (hterm {i} hmem).le

/-- General-family Local Bias Control (`\label{lem:bias}`): if `f` is locally `(r₀, α₀)`-Hölder on
`[a, b]` covering the real grid span of `J ∈ S_i` (`r₀ ≤ r`), then the positive and negative
local biases at `i` are bounded by `C_r * L_eff * (|J| / n)^{r₀ + α₀}`. -/
theorem lem_bias_family (r : ℕ) :
    ∃ C_r > 0, ∀ {n : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n} {J : Finset (Fin n)},
      (∀ I ∈ S_i, I ∈ discreteIntervals n ∧ i ∈ I) → J ∈ S_i →
      ∀ (f : ℝ → ℝ) {a b : ℝ} {r₀ : ℕ} {α₀ : WithTop ℝ} {L : ℝ},
        r₀ ≤ r → IsLocallyHolderOn f a b r₀ α₀ L →
        (∀ t ∈ J, ((t.val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc a b) →
        ∀ (θstar : EuclideanSpace ℝ (Fin n)),
          (∀ t ∈ J, θstar t = f (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))) →
          max |familyBiasPos S_i r i J θstar| |familyBiasNeg S_i r i J θstar| ≤
            C_r * (if α₀ = ⊤ then 0 else L) *
              ((J.card : ℝ) / (n : ℝ)) ^ ((r₀ : ℝ) + α₀.untopD 0) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := abs_localPolyProj_le_sup r
  refine ⟨C₁ + 1, by positivity,
    fun {n} {S_i} {i} {J} hS_mem hJ f {a} {b} {r₀} {α₀} {L} hr₀ hf hcov θstar hθ ↦ ?_⟩
  let L_eff : ℝ := if α₀ = ⊤ then 0 else L
  let β : ℝ := (r₀ : ℝ) + α₀.untopD 0
  let B : ℝ := (C₁ + 1) * L_eff * ((J.card : ℝ) / (n : ℝ)) ^ β
  have hLeff_nonneg : 0 ≤ L_eff := by
    dsimp [L_eff]
    split_ifs
    · exact le_rfl
    · exact hf.nonneg
  have hβ_nonneg : 0 ≤ β := hf.exponent_nonneg
  have hJ_int : J ∈ discreteIntervals n := (hS_mem J hJ).1
  have hiJ : i ∈ J := (hS_mem J hJ).2
  have hI_bound : ∀ I ∈ familySubintervals S_i J,
      |localPolyProj r I θstar i - θstar i| ≤ B := by
    intro I hI
    obtain ⟨hI_S, hIJ⟩ := mem_familySubintervals.mp hI
    obtain ⟨hI_int, hiI⟩ := hS_mem I hI_S
    let hIne := nonempty_of_mem_discreteIntervals hI_int
    let x₀ : ℝ := ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)
    have hx₀ : x₀ ∈ Set.Icc a b := hcov i hiJ
    obtain ⟨q, hq_deg, hq_bound⟩ := abs_sub_poly_le_of_isLocallyHolderOn hf hx₀
    let pVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun t : Fin n ↦ if t ∈ I then q.eval (((t.val + 1 : ℕ) : ℝ) / (n : ℝ)) else 0
    have hpVec_mem : pVec ∈ polyOnInterval n r I :=
      poly_eval_mem_polyOnInterval I (hq_deg.trans hr₀)
    have hpVec_eq : localPolyProj r I pVec i = pVec i :=
      localPolyProj_eq_self_of_mem hpVec_mem i
    have hdiff : localPolyProj r I θstar i - θstar i =
        localPolyProj r I (θstar - pVec) i - (θstar i - pVec i) := by
      rw [localPolyProj_sub, hpVec_eq]
      ring
    have hsup_le : (I.sup' hIne fun t ↦ |(θstar - pVec) t|) ≤
        L_eff * ((J.card : ℝ) / (n : ℝ)) ^ β := by
      refine Finset.sup'_le _ _ fun t ht ↦ ?_
      rw [PiLp.sub_apply, hθ t (hIJ ht)]
      have hpVec_t : pVec t = q.eval (((t.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        dsimp only [pVec]
        exact ite_eq_left ht
      rw [hpVec_t]
      have htb := hq_bound (((t.val + 1 : ℕ) : ℝ) / (n : ℝ)) (hcov t (hIJ ht))
      have hfac_ge : (1 : ℝ) ≤ (r₀.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r₀)
      have hcoef_le : L_eff / (r₀.factorial : ℝ) ≤ L_eff := div_le_self hLeff_nonneg hfac_ge
      have hdist_le : |((t.val + 1 : ℕ) : ℝ) / (n : ℝ) - x₀| ≤ (J.card : ℝ) / (n : ℝ) :=
        abs_grid_sub_le_card_div hJ_int (hIJ ht) hiJ
      have hrpow_le : |((t.val + 1 : ℕ) : ℝ) / (n : ℝ) - x₀| ^ β ≤
          ((J.card : ℝ) / (n : ℝ)) ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) hdist_le hβ_nonneg
      exact htb.trans (mul_le_mul hcoef_le hrpow_le (Real.rpow_nonneg (abs_nonneg _) _)
        hLeff_nonneg)
    have hproj_le : |localPolyProj r I (θstar - pVec) i| ≤
        C₁ * (L_eff * ((J.card : ℝ) / (n : ℝ)) ^ β) :=
      (hC₁ hI_int (θstar - pVec) hiI).trans (mul_le_mul_of_nonneg_left hsup_le hC₁pos.le)
    have hi_le : |θstar i - pVec i| ≤ L_eff * ((J.card : ℝ) / (n : ℝ)) ^ β := by
      have h1 : |(θstar - pVec) i| ≤ I.sup' hIne fun t ↦ |(θstar - pVec) t| :=
        Finset.le_sup' (fun t ↦ |(θstar - pVec) t|) hiI
      rw [PiLp.sub_apply] at h1
      exact h1.trans hsup_le
    rw [hdiff]
    calc |localPolyProj r I (θstar - pVec) i - (θstar i - pVec i)|
        ≤ |localPolyProj r I (θstar - pVec) i| + |θstar i - pVec i| := abs_sub _ _
      _ ≤ C₁ * (L_eff * ((J.card : ℝ) / (n : ℝ)) ^ β) +
            L_eff * ((J.card : ℝ) / (n : ℝ)) ^ β := add_le_add hproj_le hi_le
      _ = B := by dsimp [B]; ring
  have hJ_sub : J ∈ familySubintervals S_i J :=
    mem_familySubintervals.mpr ⟨hJ, Finset.Subset.rfl⟩
  have hpos_abs : |familyBiasPos S_i r i J θstar| ≤ B := by
    rw [familyBiasPos_def, dite_eq_left hJ, abs_le]
    refine ⟨?_, Finset.sup'_le _ _ fun I hI ↦ (abs_le.mp (hI_bound I hI)).2⟩
    have h1 := (abs_le.mp (hI_bound J hJ_sub)).1
    have h2 := Finset.le_sup' (fun I ↦ localPolyProj r I θstar i - θstar i) hJ_sub
    linarith
  have hneg_abs : |familyBiasNeg S_i r i J θstar| ≤ B := by
    rw [familyBiasNeg_def, dite_eq_left hJ, abs_le]
    refine ⟨Finset.le_inf' _ _ fun I hI ↦ (abs_le.mp (hI_bound I hI)).1, ?_⟩
    have h1 := Finset.inf'_le (fun I ↦ localPolyProj r I θstar i - θstar i) hJ_sub
    have h2 := (abs_le.mp (hI_bound J hJ_sub)).2
    linarith
  exact max_le hpos_abs hneg_abs

/-- Local Bias Control for full MTF (`\label{lem:bias}`). -/
theorem lem_bias (r : ℕ) :
    ∃ C_r > 0, ∀ {n : ℕ} {i : Fin n} {J : Finset (Fin n)},
      J ∈ intervalsContaining i →
      ∀ (f : ℝ → ℝ) {a b : ℝ} {r₀ : ℕ} {α₀ : WithTop ℝ} {L : ℝ},
        r₀ ≤ r → IsLocallyHolderOn f a b r₀ α₀ L →
        (∀ t ∈ J, ((t.val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc a b) →
        ∀ (θstar : EuclideanSpace ℝ (Fin n)),
          (∀ t ∈ J, θstar t = f (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))) →
          max |biasPos r i J θstar| |biasNeg r i J θstar| ≤
            C_r * (if α₀ = ⊤ then 0 else L) *
              ((J.card : ℝ) / (n : ℝ)) ^ ((r₀ : ℝ) + α₀.untopD 0) := by
  obtain ⟨C_r, hC_r, hfam⟩ := lem_bias_family r
  refine ⟨C_r, hC_r, fun {n} {i} {J} hJ f {a} {b} {r₀} {α₀} {L} hr₀ hf hcov θstar hθ ↦ ?_⟩
  have hJ_int := (mem_intervalsContaining.mp hJ).1
  have hres := hfam (S_i := intervalsContaining i) (fun _ hI ↦ mem_intervalsContaining.mp hI)
    hJ f hr₀ hf hcov θstar hθ
  rwa [familyBiasPos_intervalsContaining r i hJ_int,
    familyBiasNeg_intervalsContaining r i hJ_int] at hres

end LocalBiasControl

/-! ### 3. Local Adaptive Risk Bound (`thm:mainada`) -/

section LocalRiskBound

/-- Adaptive local scale `B_n` appearing in Theorem `thm:mainada` (`localrates_new.tex:56-68`). -/
noncomputable def localAdaBn (n : ℕ) (i₀ : Fin n) (s₀ : ℝ) (r₀ : ℕ) (α₀ : WithTop ℝ)
    (L σtilde : ℝ) : ℝ :=
  let l₀ : ℝ := ((symmInterval i₀ (Nat.floor s₀)).card : ℝ)
  let β : ℝ := (r₀ : ℝ) + α₀.untopD 0
  if α₀ = ⊤ ∨ L ≤ 0 then l₀
  else
    min (σtilde ^ (2 / (2 * β + 1)) * L ^ (-(2 : ℝ) / (2 * β + 1)) *
      (n : ℝ) ^ (2 * β / (2 * β + 1))) l₀

theorem localAdaBn_def (n : ℕ) (i₀ : Fin n) (s₀ : ℝ) (r₀ : ℕ) (α₀ : WithTop ℝ)
    (L σtilde : ℝ) :
    localAdaBn n i₀ s₀ r₀ α₀ L σtilde =
      let l₀ : ℝ := ((symmInterval i₀ (Nat.floor s₀)).card : ℝ)
      let β : ℝ := (r₀ : ℝ) + α₀.untopD 0
      if α₀ = ⊤ ∨ L ≤ 0 then l₀
      else
        min (σtilde ^ (2 / (2 * β + 1)) * L ^ (-(2 : ℝ) / (2 * β + 1)) *
          (n : ℝ) ^ (2 * β / (2 * β + 1))) l₀ := by
  rw [localAdaBn]

theorem localAdaBn_le_card (n : ℕ) (i₀ : Fin n) (s₀ : ℝ) (r₀ : ℕ) (α₀ : WithTop ℝ)
    (L σtilde : ℝ) :
    localAdaBn n i₀ s₀ r₀ α₀ L σtilde ≤ ((symmInterval i₀ (Nat.floor s₀)).card : ℝ) := by
  rw [localAdaBn_def]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem localAdaBn_pos {n : ℕ} (i₀ : Fin n) (s₀ : ℝ) (r₀ : ℕ) (α₀ : WithTop ℝ)
    {L σtilde : ℝ} (hσ : 0 < σtilde) :
    0 < localAdaBn n i₀ s₀ r₀ α₀ L σtilde := by
  have hl₀ : (0 : ℝ) < ((symmInterval i₀ (Nat.floor s₀)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, self_mem_symmInterval i₀ (Nat.floor s₀)⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  rw [localAdaBn_def]
  split_ifs with h
  · exact hl₀
  · push Not at h
    refine lt_min ?_ hl₀
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hσ _) (Real.rpow_pos_of_pos h.2 _))
      (Real.rpow_pos_of_pos hn_pos _)

/-- Doubling the discrete radius of a symmetric interval at most doubles its cardinality. -/
theorem symmInterval_card_two_mul_le {n : ℕ} (i : Fin n) (h : ℕ) :
    (symmInterval i (2 * h)).card ≤ 2 * (symmInterval i h).card := by
  rw [symmInterval_def, symmInterval_def,
    card_Icc_fin (Fin.mk_le_mk.mpr (by have := i.isLt; omega)),
    card_Icc_fin (Fin.mk_le_mk.mpr (by have := i.isLt; omega))]
  dsimp only
  omega

private theorem exists_symmInterval_scale {n : ℕ} {S_i : Finset (Finset (Fin n))} {i₀ : Fin n}
    (hS : ({i₀} : Finset (Fin n)) ∈ S_i ∧ ∀ j : ℕ, symmInterval i₀ (2 ^ j) ∈ S_i)
    {s₀ B : ℝ} (hB1 : 1 ≤ B) (hB2 : B ≤ ((symmInterval i₀ (Nat.floor s₀)).card : ℝ)) :
    ∃ h : ℕ, symmInterval i₀ h ∈ S_i ∧ symmInterval i₀ h ⊆ symmInterval i₀ (Nat.floor s₀) ∧
      B / 3 ≤ ((symmInterval i₀ h).card : ℝ) ∧ ((symmInterval i₀ h).card : ℝ) ≤ B := by
  let m : ℕ := Nat.floor s₀
  by_cases hm0 : m = 0
  · refine ⟨0, by rw [symmInterval_zero]; exact hS.1, ?_, ?_, ?_⟩
    · rw [symmInterval_zero, Finset.singleton_subset_iff]
      exact self_mem_symmInterval i₀ m
    · have hl1 : ((symmInterval i₀ m).card : ℝ) = 1 := by
        rw [show m = 0 from hm0, symmInterval_zero, Finset.card_singleton, Nat.cast_one]
      rw [symmInterval_zero, Finset.card_singleton, Nat.cast_one]
      linarith
    · rw [symmInterval_zero, Finset.card_singleton, Nat.cast_one]
      exact hB1
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hlt1 : B < ((symmInterval i₀ 1).card : ℝ)
    · have hcard1 : (symmInterval i₀ 1).card ≤ 3 := by
        rw [symmInterval_def, card_Icc_fin (Fin.mk_le_mk.mpr (by have := i₀.isLt; omega))]
        dsimp only
        omega
      have hB3 : B < 3 := lt_of_lt_of_le hlt1 (by exact_mod_cast hcard1)
      refine ⟨0, by rw [symmInterval_zero]; exact hS.1, ?_, ?_, ?_⟩
      · rw [symmInterval_zero, Finset.singleton_subset_iff]
        exact self_mem_symmInterval i₀ m
      · rw [symmInterval_zero, Finset.card_singleton, Nat.cast_one]
        linarith
      · rw [symmInterval_zero, Finset.card_singleton, Nat.cast_one]
        exact hB1
    · push Not at hlt1
      let T : Finset ℕ := (Finset.range (m + 1)).filter fun j ↦
        2 ^ j ≤ m ∧ ((symmInterval i₀ (2 ^ j)).card : ℝ) ≤ B
      have h0_mem : 0 ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos m),
          ⟨by norm_num; exact hm_pos, by simpa only [pow_zero] using hlt1⟩⟩
      have hTne : T.Nonempty := ⟨0, h0_mem⟩
      let j : ℕ := T.max' hTne
      have hj_mem : j ∈ T := Finset.max'_mem T hTne
      obtain ⟨_, h2j_le, hcard_le⟩ := Finset.mem_filter.mp hj_mem
      refine ⟨2 ^ j, hS.2 j, symmInterval_mono i₀ h2j_le, ?_, hcard_le⟩
      have hB_le_two : B ≤ 2 * ((symmInterval i₀ (2 ^ j)).card : ℝ) := by
        by_cases hnext : 2 ^ (j + 1) ≤ m
        · have hj1_lt : j + 1 < 2 ^ (j + 1) := (j + 1).lt_two_pow_self
          have hj1_range : j + 1 ∈ Finset.range (m + 1) :=
            Finset.mem_range.mpr (by omega)
          have hj1_not : j + 1 ∉ T := fun h ↦
            Nat.not_succ_le_self j (Finset.le_max' T (j + 1) h)
          have hbig : B < ((symmInterval i₀ (2 ^ (j + 1))).card : ℝ) := by
            by_contra hle
            exact hj1_not (Finset.mem_filter.mpr ⟨hj1_range, hnext, not_lt.mp hle⟩)
          have htwo : ((symmInterval i₀ (2 ^ (j + 1))).card : ℝ) ≤
              2 * ((symmInterval i₀ (2 ^ j)).card : ℝ) := by
            rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring]
            exact_mod_cast symmInterval_card_two_mul_le i₀ (2 ^ j)
          exact hbig.le.trans htwo
        · have hm_le : m ≤ 2 * 2 ^ j := by
            have : m < 2 ^ (j + 1) := not_le.mp hnext
            rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring] at this
            omega
          have hsub_le : ((symmInterval i₀ m).card : ℝ) ≤
              ((symmInterval i₀ (2 * 2 ^ j)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (symmInterval_mono i₀ hm_le)
          have htwo : ((symmInterval i₀ (2 * 2 ^ j)).card : ℝ) ≤
              2 * ((symmInterval i₀ (2 ^ j)).card : ℝ) := by
            exact_mod_cast symmInterval_card_two_mul_le i₀ (2 ^ j)
          exact hB2.trans (hsub_le.trans htwo)
      linarith

private theorem two_mul_div_sqrt_le {s lam B : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) (hB : 0 < B) :
    2 * (s / Real.sqrt B) ≤ s ^ 2 / lam + lam / B := by
  have hsq : (2 * (s / Real.sqrt B)) ^ 2 ≤ (s ^ 2 / lam + lam / B) ^ 2 := by
    have hlhs : (2 * (s / Real.sqrt B)) ^ 2 = 4 * (s ^ 2 / lam) * (lam / B) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hB.le]
      calc (2 : ℝ) ^ 2 * (s ^ 2 / B)
          = 4 * (s ^ 2 / B) * (lam / lam) := by rw [div_self hlam.ne']; ring
        _ = 4 * (s ^ 2 / lam) * (lam / B) := by ring
    have hid : (s ^ 2 / lam + lam / B) ^ 2 - 4 * (s ^ 2 / lam) * (lam / B) =
        (s ^ 2 / lam - lam / B) ^ 2 := by
      ring
    rw [hlhs]
    linarith [sq_nonneg (s ^ 2 / lam - lam / B)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private theorem sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  rw [Real.sqrt_le_iff]
  norm_num

private theorem holder_balance_eq {σtilde L n β : ℝ}
    (hσ : 0 < σtilde) (hL : 0 < L) (hn : 0 < n) (hβ : 0 ≤ β) :
    let d : ℝ := 2 * β + 1
    let B : ℝ := σtilde ^ (2 / d) * L ^ (-(2 : ℝ) / d) * n ^ (2 * β / d)
    L * (B / n) ^ β = σtilde / Real.sqrt B := by
  intro d B
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hB_pos : 0 < B := by
    dsimp [B]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hσ _) (Real.rpow_pos_of_pos hL _))
      (Real.rpow_pos_of_pos hn _)
  have hBd : B ^ d = σtilde ^ 2 * L ^ (-(2 : ℝ)) * n ^ (2 * β) := by
    dsimp [B]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg hL.le _))
        (Real.rpow_nonneg hn.le _),
      Real.mul_rpow (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul hσ.le, ← Real.rpow_mul hL.le, ← Real.rpow_mul hn.le,
      div_mul_cancel₀ _ hd_ne, div_mul_cancel₀ _ hd_ne, div_mul_cancel₀ _ hd_ne, Real.rpow_two]
  have hsq : (L * (B / n) ^ β * Real.sqrt B) ^ 2 = σtilde ^ 2 := by
    calc (L * (B / n) ^ β * Real.sqrt B) ^ 2
        = L ^ 2 * (((B / n) ^ β) ^ 2) * (Real.sqrt B) ^ 2 := by ring
      _ = L ^ 2 * ((B / n) ^ (2 * β)) * B := by
          rw [Real.sq_sqrt hB_pos.le, ← Real.rpow_ofNat ((B / n) ^ β) 2,
            ← Real.rpow_mul (div_nonneg hB_pos.le hn.le), mul_comm β (2 : ℝ)]
      _ = L ^ 2 * (B ^ (2 * β) / n ^ (2 * β)) * B := by
          rw [Real.div_rpow hB_pos.le hn.le]
      _ = L ^ 2 * (B ^ (2 * β) * B) / n ^ (2 * β) := by ring
      _ = L ^ 2 * B ^ d / n ^ (2 * β) := by
          rw [← Real.rpow_add_one hB_pos.ne' (2 * β)]
      _ = L ^ 2 * (σtilde ^ 2 * L ^ (-(2 : ℝ)) * n ^ (2 * β)) / n ^ (2 * β) := by rw [hBd]
      _ = L ^ 2 * (σtilde ^ 2 * (L ^ 2)⁻¹ * n ^ (2 * β)) / n ^ (2 * β) := by
          rw [Real.rpow_neg hL.le, Real.rpow_two]
      _ = σtilde ^ 2 := by
          have hn2β : n ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
          rw [show L ^ 2 * (σtilde ^ 2 * (L ^ 2)⁻¹ * n ^ (2 * β)) / n ^ (2 * β) =
              σtilde ^ 2 * (L ^ 2 * (L ^ 2)⁻¹) * (n ^ (2 * β) / n ^ (2 * β)) by ring,
            mul_inv_cancel₀ (pow_ne_zero 2 hL.ne'), div_self hn2β, mul_one, mul_one]
  have hprod : L * (B / n) ^ β * Real.sqrt B = σtilde :=
    (sq_eq_sq₀ (by positivity) hσ.le).mp hsq
  exact (eq_div_iff (Real.sqrt_pos.mpr hB_pos).ne').mpr hprod

private theorem variance_bound_of_card_ge_div_three {C₀ σtilde lam B_n card : ℝ}
    (hC₀ : 0 < C₀) (hσ : 0 ≤ σtilde) (hlam : 0 < lam) (hB : 0 < B_n)
    (hcard : B_n / 3 ≤ card) :
    2 * (C₀ * σtilde) / Real.sqrt card + (C₀ * σtilde) ^ 2 / (4 * lam) + 2 * lam / card ≤
      (2 * C₀ + C₀ ^ 2 / 4 + 6) * (σtilde ^ 2 / lam + lam / B_n) := by
  have hcard_pos : 0 < card := by linarith
  have hsqrt_card_pos : 0 < Real.sqrt card := Real.sqrt_pos.mpr hcard_pos
  have hsqrt_B_pos : 0 < Real.sqrt B_n := Real.sqrt_pos.mpr hB
  have hsqrt_rel : Real.sqrt B_n ≤ 2 * Real.sqrt card := by
    calc Real.sqrt B_n
        ≤ Real.sqrt (3 * card) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 3 * Real.sqrt card := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt card := mul_le_mul_of_nonneg_right sqrt_three_le_two (Real.sqrt_nonneg _)
  have hdiv_sqrt : σtilde / Real.sqrt card ≤ 2 * (σtilde / Real.sqrt B_n) := by
    rw [div_le_iff₀ hsqrt_card_pos]
    calc σtilde = (σtilde / Real.sqrt B_n) * Real.sqrt B_n :=
          (div_mul_cancel₀ σtilde hsqrt_B_pos.ne').symm
      _ ≤ (σtilde / Real.sqrt B_n) * (2 * Real.sqrt card) :=
          mul_le_mul_of_nonneg_left hsqrt_rel (by positivity)
      _ = 2 * (σtilde / Real.sqrt B_n) * Real.sqrt card := by ring
  have hterm1 : 2 * (C₀ * σtilde) / Real.sqrt card ≤ 2 * C₀ * (σtilde ^ 2 / lam + lam / B_n) := by
    calc 2 * (C₀ * σtilde) / Real.sqrt card
        = 2 * C₀ * (σtilde / Real.sqrt card) := by ring
      _ ≤ 2 * C₀ * (2 * (σtilde / Real.sqrt B_n)) :=
          mul_le_mul_of_nonneg_left hdiv_sqrt (by positivity)
      _ ≤ 2 * C₀ * (σtilde ^ 2 / lam + lam / B_n) :=
          mul_le_mul_of_nonneg_left (two_mul_div_sqrt_le hσ hlam hB) (by positivity)
  have hterm2 : (C₀ * σtilde) ^ 2 / (4 * lam) ≤ (C₀ ^ 2 / 4) * (σtilde ^ 2 / lam + lam / B_n) := by
    have h1 : (C₀ * σtilde) ^ 2 / (4 * lam) = (C₀ ^ 2 / 4) * (σtilde ^ 2 / lam) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hterm3 : 2 * lam / card ≤ 6 * (σtilde ^ 2 / lam + lam / B_n) := by
    have h1 : 2 * lam / card ≤ 2 * lam / (B_n / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcard
    have h2 : 2 * lam / (B_n / 3) = 6 * (lam / B_n) := by ring
    have h3 : 6 * (lam / B_n) ≤ 6 * (σtilde ^ 2 / lam + lam / B_n) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
    linarith
  linarith

/-- Deterministic version of `thm:mainada` on any noise realization satisfying
`effNoise r eps ≤ C₀ * σ * √(log n)`, simultaneously over all symmetric closed interval families,
regression functions `fstar`, tuning parameters `lam > 0`, and local Hölder parameters
`(i₀, s₀, r₀, α₀)`. -/
theorem thm_mainada_of_effNoise_le (r : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C_r > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 < σ →
      ∀ {eps : EuclideanSpace ℝ (Fin n)},
        effNoise r eps ≤ C₀ * σ * Real.sqrt (Real.log (n : ℝ)) →
        ∀ (S : Fin n → Finset (Finset (Fin n))), IsClosedIntervalFamily S →
          (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ S i ∧
            ∀ j : ℕ, symmInterval i (2 ^ j) ∈ S i) →
          ∀ (fstar : ℝ → ℝ) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsFamilyMinmaxTrendFilter S r lam
                ((WithLp.toLp 2 fun t : Fin n ↦
                  fstar (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))) + eps) θhat →
              ∀ (i₀ : Fin n) {s₀ : ℝ}, 0 < s₀ →
                ∀ {r₀ : ℕ} {α₀ : WithTop ℝ} {L : ℝ}, r₀ ≤ r →
                  IsLocallyHolderOn fstar (gridRealLeft i₀ s₀) (gridRealRight i₀ s₀) r₀ α₀ L →
                  let σtilde : ℝ := σ * Real.sqrt (Real.log (n : ℝ))
                  |θhat i₀ - fstar (((i₀.val + 1 : ℕ) : ℝ) / (n : ℝ))| ≤
                    C_r * (σtilde ^ 2 / lam + lam / localAdaBn n i₀ s₀ r₀ α₀ L σtilde) := by
  obtain ⟨C_bias, hC_bias, hbias⟩ := lem_bias_family r
  refine ⟨C_bias / 2 + 2 * C₀ + C₀ ^ 2 / 4 + 6, by positivity,
    fun {n} hn {σ} hσ {eps} heff S hS hS_symm fstar {lam} hlam θhat hhat i₀ {s₀} hs₀
      {r₀} {α₀} {L} hr₀ hhold ↦ ?_⟩
  dsimp only
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let σtilde : ℝ := σ * Real.sqrt (Real.log (n : ℝ))
  have hσtilde_pos : 0 < σtilde := mul_pos hσ (Real.sqrt_pos.mpr hlog_pos)
  let M : ℝ := C₀ * σtilde
  have heff_M : effNoise r eps ≤ M := by
    simpa only [M, σtilde, mul_assoc] using heff
  let θstar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun t : Fin n ↦ fstar (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))
  have hS_mem : ∀ I ∈ S i₀, I ∈ discreteIntervals n ∧ i₀ ∈ I :=
    (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i₀)).2.1
  let B_n : ℝ := localAdaBn n i₀ s₀ r₀ α₀ L σtilde
  have hBn_pos : 0 < B_n := localAdaBn_pos i₀ s₀ r₀ α₀ hσtilde_pos
  have hBn_le : B_n ≤ ((symmInterval i₀ (Nat.floor s₀)).card : ℝ) :=
    localAdaBn_le_card n i₀ s₀ r₀ α₀ L σtilde
  have hl₀_ge : 1 ≤ ((symmInterval i₀ (Nat.floor s₀)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, self_mem_symmInterval i₀ (Nat.floor s₀)⟩
  let R : ℝ := σtilde ^ 2 / lam + lam / B_n
  have hR_nonneg : 0 ≤ R := by positivity
  change |θhat i₀ - θstar i₀| ≤ (C_bias / 2 + 2 * C₀ + C₀ ^ 2 / 4 + 6) * R
  by_cases htriv : α₀ = ⊤ ∨ L ≤ 0
  · have hBn_eq : B_n = ((symmInterval i₀ (Nat.floor s₀)).card : ℝ) := by
      dsimp only [B_n]
      rw [localAdaBn_def, ite_eq_left htriv]
    have hB1 : 1 ≤ B_n := hBn_eq ▸ hl₀_ge
    obtain ⟨h, hh_mem, hh_sub, hh_low, _⟩ :=
      exists_symmInterval_scale (hS_symm i₀) hB1 hBn_le
    obtain ⟨hlo, hhi⟩ := forall_symmInterval_bound_of_effNoise_le heff_M hS hlam hhat hh_mem
    have hbias_le := hbias hS_mem hh_mem fstar hr₀ hhold
      (fun t ht ↦ mem_Icc_gridReal_of_mem_symmInterval hs₀.le (hh_sub ht)) θstar (fun _ _ ↦ rfl)
    have hLeff0 : (if α₀ = ⊤ then 0 else L) = 0 := by
      rcases htriv with rfl | hL0
      · simp
      · split_ifs
        · rfl
        · exact le_antisymm hL0 hhold.nonneg
    rw [hLeff0, mul_zero, zero_mul] at hbias_le
    have hpos0 : familyBiasPos (S i₀) r i₀ (symmInterval i₀ h) θstar ≤ 0 :=
      (le_abs_self _).trans ((le_max_left _ _).trans hbias_le)
    have hneg0 : 0 ≤ familyBiasNeg (S i₀) r i₀ (symmInterval i₀ h) θstar := by
      have h1 : |familyBiasNeg (S i₀) r i₀ (symmInterval i₀ h) θstar| ≤ 0 :=
        (le_max_right _ _).trans hbias_le
      linarith [(abs_le.mp h1).1]
    have hvar := variance_bound_of_card_ge_div_three hC₀ hσtilde_pos.le hlam hBn_pos hh_low
    have hfin : |θhat i₀ - θstar i₀| ≤ (2 * C₀ + C₀ ^ 2 / 4 + 6) * R := by
      rw [abs_le]
      constructor <;> linarith
    have hcb : (2 * C₀ + C₀ ^ 2 / 4 + 6) * R ≤ (C_bias / 2 + 2 * C₀ + C₀ ^ 2 / 4 + 6) * R :=
      mul_le_mul_of_nonneg_right (by linarith [hC_bias]) hR_nonneg
    exact hfin.trans hcb
  · by_cases hsmall : B_n < 1
    · have hh0_mem : symmInterval i₀ 0 ∈ S i₀ := by
        rw [symmInterval_zero]
        exact (hS_symm i₀).1
      obtain ⟨hlo, hhi⟩ := forall_symmInterval_bound_of_effNoise_le heff_M hS hlam hhat hh0_mem
      have hzero := familyBias_singleton_zero (r := r) hS_mem (hS_symm i₀).1 θstar
      rw [symmInterval_zero, hzero.2, Finset.card_singleton, Nat.cast_one, Real.sqrt_one,
        div_one, div_one] at hlo
      rw [symmInterval_zero, hzero.1, Finset.card_singleton, Nat.cast_one, Real.sqrt_one,
        div_one, div_one] at hhi
      have hsqrt_lt : Real.sqrt B_n < 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hBn_pos.le hsmall
      have hterm1 : 2 * M ≤ C₀ * R := by
        have h1 : σtilde ≤ σtilde / Real.sqrt B_n :=
          (le_div_iff₀ (Real.sqrt_pos.mpr hBn_pos)).mpr
            (mul_le_of_le_one_right hσtilde_pos.le hsqrt_lt.le)
        calc 2 * M = C₀ * (2 * σtilde) := by dsimp [M]; ring
          _ ≤ C₀ * (2 * (σtilde / Real.sqrt B_n)) :=
              mul_le_mul_of_nonneg_left (by linarith) hC₀.le
          _ ≤ C₀ * R := mul_le_mul_of_nonneg_left (two_mul_div_sqrt_le hσtilde_pos.le hlam hBn_pos)
              hC₀.le
      have hterm2 : M ^ 2 / (4 * lam) ≤ (C₀ ^ 2 / 4) * R := by
        have h1 : M ^ 2 / (4 * lam) = (C₀ ^ 2 / 4) * (σtilde ^ 2 / lam) := by dsimp [M]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      have hterm3 : 2 * lam ≤ 2 * R := by
        have h1 : lam ≤ lam / B_n :=
          (le_div_iff₀ hBn_pos).mpr (mul_le_of_le_one_right hlam.le hsmall.le)
        have h2 : lam / B_n ≤ R := le_add_of_nonneg_left (by positivity)
        linarith
      have hfin : |θhat i₀ - θstar i₀| ≤ (C₀ + C₀ ^ 2 / 4 + 2) * R := by
        rw [abs_le]
        constructor <;> linarith
      have hcb : (C₀ + C₀ ^ 2 / 4 + 2) * R ≤ (C_bias / 2 + 2 * C₀ + C₀ ^ 2 / 4 + 6) * R :=
        mul_le_mul_of_nonneg_right (by linarith [hC_bias, hC₀]) hR_nonneg
      exact hfin.trans hcb
    · have hB1 : 1 ≤ B_n := not_lt.mp hsmall
      push Not at htriv
      obtain ⟨hα_ne, hL_pos⟩ := htriv
      obtain ⟨h, hh_mem, hh_sub, hh_low, hh_upp⟩ :=
        exists_symmInterval_scale (hS_symm i₀) hB1 hBn_le
      obtain ⟨hlo, hhi⟩ := forall_symmInterval_bound_of_effNoise_le heff_M hS hlam hhat hh_mem
      have hbias_le := hbias hS_mem hh_mem fstar hr₀ hhold
        (fun t ht ↦ mem_Icc_gridReal_of_mem_symmInterval hs₀.le (hh_sub ht)) θstar (fun _ _ ↦ rfl)
      rw [ite_eq_right hα_ne] at hbias_le
      let β : ℝ := (r₀ : ℝ) + α₀.untopD 0
      let B_opt : ℝ := σtilde ^ (2 / (2 * β + 1)) * L ^ (-(2 : ℝ) / (2 * β + 1)) *
        (n : ℝ) ^ (2 * β / (2 * β + 1))
      have hBn_le_opt : B_n ≤ B_opt := by
        dsimp only [B_n]
        rw [localAdaBn_def, ite_eq_right (not_or.mpr ⟨hα_ne, not_le.mpr hL_pos⟩)]
        exact min_le_left _ _
      have hβ_nonneg : 0 ≤ β := hhold.exponent_nonneg
      have hratio_le : ((symmInterval i₀ h).card : ℝ) / (n : ℝ) ≤ B_opt / (n : ℝ) :=
        div_le_div_of_nonneg_right (hh_upp.trans hBn_le_opt) hn_real_pos.le
      have hrpow_le : (((symmInterval i₀ h).card : ℝ) / (n : ℝ)) ^ β ≤ (B_opt / (n : ℝ)) ^ β :=
        Real.rpow_le_rpow (by positivity) hratio_le hβ_nonneg
      have hbal : L * (B_opt / (n : ℝ)) ^ β = σtilde / Real.sqrt B_opt :=
        holder_balance_eq hσtilde_pos hL_pos hn_real_pos hβ_nonneg
      have hsqrt_le : σtilde / Real.sqrt B_opt ≤ σtilde / Real.sqrt B_n :=
        div_le_div_of_nonneg_left hσtilde_pos.le (Real.sqrt_pos.mpr hBn_pos)
          (Real.sqrt_le_sqrt hBn_le_opt)
      have hbias_R : C_bias * L * (((symmInterval i₀ h).card : ℝ) / (n : ℝ)) ^ β ≤
          (C_bias / 2) * R := by
        calc C_bias * L * (((symmInterval i₀ h).card : ℝ) / (n : ℝ)) ^ β
            ≤ C_bias * (L * (B_opt / (n : ℝ)) ^ β) := by
              rw [mul_assoc C_bias L]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrpow_le hL_pos.le) hC_bias.le
          _ = C_bias * (σtilde / Real.sqrt B_opt) := by rw [hbal]
          _ ≤ C_bias * (σtilde / Real.sqrt B_n) :=
              mul_le_mul_of_nonneg_left hsqrt_le hC_bias.le
          _ ≤ C_bias * (R / 2) := by
              have hhalf : σtilde / Real.sqrt B_n ≤ R / 2 := by
                linarith [two_mul_div_sqrt_le hσtilde_pos.le hlam hBn_pos]
              exact mul_le_mul_of_nonneg_left hhalf hC_bias.le
          _ = (C_bias / 2) * R := by ring
      have hpos_bound : familyBiasPos (S i₀) r i₀ (symmInterval i₀ h) θstar ≤ (C_bias / 2) * R :=
        (le_abs_self _).trans ((le_max_left _ _).trans (hbias_le.trans hbias_R))
      have hneg_bound : -(C_bias / 2 * R) ≤
          familyBiasNeg (S i₀) r i₀ (symmInterval i₀ h) θstar := by
        have h1 : |familyBiasNeg (S i₀) r i₀ (symmInterval i₀ h) θstar| ≤ (C_bias / 2) * R :=
          (le_max_right _ _).trans (hbias_le.trans hbias_R)
        linarith [(abs_le.mp h1).1]
      have hvar := variance_bound_of_card_ge_div_three hC₀ hσtilde_pos.le hlam hBn_pos hh_low
      rw [abs_le]
      constructor <;> linarith

/-- Simultaneous Local Risk Bound (`\label{thm:mainada}`) for every closed interval family `S`
containing all singletons and power-of-two symmetric intervals, holding with probability at least
`1 - n^(-c)` on the `prop_noise` event. -/
theorem thm_mainada_of_symm (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 < σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (S : Fin n → Finset (Finset (Fin n))), IsClosedIntervalFamily S →
            (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ S i ∧
              ∀ j : ℕ, symmInterval i (2 ^ j) ∈ S i) →
            ∀ (fstar : ℝ → ℝ) {lam : ℝ}, 0 < lam →
              ∀ θhat : EuclideanSpace ℝ (Fin n),
                IsFamilyMinmaxTrendFilter S r lam
                  ((WithLp.toLp 2 fun t : Fin n ↦
                    fstar (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))) +
                    WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
                ∀ (i₀ : Fin n) {s₀ : ℝ}, 0 < s₀ →
                  ∀ {r₀ : ℕ} {α₀ : WithTop ℝ} {L : ℝ}, r₀ ≤ r →
                    IsLocallyHolderOn fstar (gridRealLeft i₀ s₀) (gridRealRight i₀ s₀) r₀ α₀ L →
                    let σtilde : ℝ := σ * Real.sqrt (Real.log (n : ℝ))
                    |θhat i₀ - fstar (((i₀.val + 1 : ℕ) : ℝ) / (n : ℝ))| ≤
                      C_r * (σtilde ^ 2 / lam + lam / localAdaBn n i₀ s₀ r₀ α₀ L σtilde)} := by
  obtain ⟨C₀, hC₀, hnoise⟩ := prop_noise r hc
  obtain ⟨C_r, hC_r, hdet⟩ := thm_mainada_of_effNoise_le r hC₀
  refine ⟨C_r, hC_r, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (hnoise (by omega) hσ.le hindep hsub).trans
    (measureReal_mono (fun ω heff ↦ hdet hn hσ heff) (measure_ne_top P _))

/-- Local Risk Bound (`\label{thm:mainada}`) specialized to full Minmax Trend Filtering. -/
theorem thm_mainada_mtf (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 < σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (fstar : ℝ → ℝ) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter r lam
                ((WithLp.toLp 2 fun t : Fin n ↦
                  fstar (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))) +
                  WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ (i₀ : Fin n) {s₀ : ℝ}, 0 < s₀ →
                ∀ {r₀ : ℕ} {α₀ : WithTop ℝ} {L : ℝ}, r₀ ≤ r →
                  IsLocallyHolderOn fstar (gridRealLeft i₀ s₀) (gridRealRight i₀ s₀) r₀ α₀ L →
                  let σtilde : ℝ := σ * Real.sqrt (Real.log (n : ℝ))
                  |θhat i₀ - fstar (((i₀.val + 1 : ℕ) : ℝ) / (n : ℝ))| ≤
                    C_r * (σtilde ^ 2 / lam + lam / localAdaBn n i₀ s₀ r₀ α₀ L σtilde)} := by
  obtain ⟨C_r, hC_r, hsymm⟩ := thm_mainada_of_symm r hc
  refine ⟨C_r, hC_r, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (hsymm hn hσ hindep hsub).trans (measureReal_mono
    (fun ω hω fstar {lam} hlam θhat hhat i₀ {s₀} hs₀ {r₀} {α₀} {L} hr₀ hhold ↦ ?_)
    (measure_ne_top P _))
  have hfam := (isFamilyMinmaxTrendFilter_intervalsContaining_iff r lam _ θhat).mpr hhat
  have hmem : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ intervalsContaining i ∧
      ∀ j : ℕ, symmInterval i (2 ^ j) ∈ intervalsContaining i := fun i ↦
    ⟨mem_intervalsContaining.mpr ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i⟩,
      fun j ↦ mem_intervalsContaining.mpr
        ⟨symmInterval_mem_discreteIntervals i (2 ^ j), self_mem_symmInterval i (2 ^ j)⟩⟩
  exact hω intervalsContaining (isClosedIntervalFamily_intervalsContaining n) hmem
    fstar hlam θhat hfam i₀ hs₀ hr₀ hhold

private theorem isClosedIntervalFamily_dsmtfIntervals (n : ℕ) :
    IsClosedIntervalFamily (dsmtfIntervals (n := n)) := by
  rw [isClosedIntervalFamily_iff]
  intro i
  rw [isClosedIntervalAt_iff]
  refine ⟨⟨{i}, singleton_mem_dsmtfIntervals i⟩, fun I hI ↦ ?_, fun J₁ h₁ J₂ h₂ ↦ ?_⟩
  · rcases mem_dsmtfIntervals_iff.mp hI with rfl | ⟨j, rfl⟩
    · exact ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i⟩
    · exact ⟨symmInterval_mem_discreteIntervals i (2 ^ j), self_mem_symmInterval i (2 ^ j)⟩
  · rcases mem_dsmtfIntervals_iff.mp h₁ with rfl | ⟨j₁, rfl⟩
    · have hi₂ : i ∈ J₂ := by
        rcases mem_dsmtfIntervals_iff.mp h₂ with rfl | ⟨j₂, rfl⟩
        · exact Finset.mem_singleton_self i
        · exact self_mem_symmInterval i (2 ^ j₂)
      rw [Finset.singleton_inter_of_mem hi₂]
      exact singleton_mem_dsmtfIntervals i
    · rcases mem_dsmtfIntervals_iff.mp h₂ with rfl | ⟨j₂, rfl⟩
      · rw [Finset.inter_singleton_of_mem (self_mem_symmInterval i (2 ^ j₁))]
        exact singleton_mem_dsmtfIntervals i
      · rcases le_total j₁ j₂ with h12 | h21
        · have hsub : symmInterval i (2 ^ j₁) ⊆ symmInterval i (2 ^ j₂) :=
            symmInterval_mono i (Nat.pow_le_pow_right two_pos h12)
          rw [Finset.inter_eq_left.mpr hsub]
          exact symmInterval_two_pow_mem_dsmtfIntervals i j₁
        · have hsub : symmInterval i (2 ^ j₂) ⊆ symmInterval i (2 ^ j₁) :=
            symmInterval_mono i (Nat.pow_le_pow_right two_pos h21)
          rw [Finset.inter_eq_right.mpr hsub]
          exact symmInterval_two_pow_mem_dsmtfIntervals i j₂

/-- Local Risk Bound (`\label{thm:mainada}`) specialized to Dyadic Symmetric Minmax Trend
Filtering (`dsmtfIntervals`). -/
theorem thm_mainada_dsmtf (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 < σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (fstar : ℝ → ℝ) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsFamilyMinmaxTrendFilter dsmtfIntervals r lam
                ((WithLp.toLp 2 fun t : Fin n ↦
                  fstar (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))) +
                  WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ (i₀ : Fin n) {s₀ : ℝ}, 0 < s₀ →
                ∀ {r₀ : ℕ} {α₀ : WithTop ℝ} {L : ℝ}, r₀ ≤ r →
                  IsLocallyHolderOn fstar (gridRealLeft i₀ s₀) (gridRealRight i₀ s₀) r₀ α₀ L →
                  let σtilde : ℝ := σ * Real.sqrt (Real.log (n : ℝ))
                  |θhat i₀ - fstar (((i₀.val + 1 : ℕ) : ℝ) / (n : ℝ))| ≤
                    C_r * (σtilde ^ 2 / lam + lam / localAdaBn n i₀ s₀ r₀ α₀ L σtilde)} := by
  obtain ⟨C_r, hC_r, hsymm⟩ := thm_mainada_of_symm r hc
  refine ⟨C_r, hC_r, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (hsymm hn hσ hindep hsub).trans (measureReal_mono
    (fun ω hω fstar {lam} hlam θhat hhat i₀ {s₀} hs₀ {r₀} {α₀} {L} hr₀ hhold ↦ ?_)
    (measure_ne_top P _))
  exact hω dsmtfIntervals (isClosedIntervalFamily_dsmtfIntervals n)
    (fun i ↦ ⟨singleton_mem_dsmtfIntervals i, fun j ↦ symmInterval_two_pow_mem_dsmtfIntervals i j⟩)
    fstar hlam θhat hhat i₀ hs₀ hr₀ hhold

end LocalRiskBound

/-! ### 4. Proxy Risk Curves and Oversmoothing Comparison (`lem:oversmooth_compare`) -/

section ProxyRiskCurves

/-- Proxy pointwise risk curve for MTF (`\label{eq:risk_mtf}`):
`R^{MTF}_n(lam) = 1 / lam + lam / n^{2β / (2β + 1)}`. -/
noncomputable def proxyRiskMTF (n : ℕ) (β lam : ℝ) : ℝ :=
  1 / lam + lam / (n : ℝ) ^ (2 * β / (2 * β + 1))

theorem proxyRiskMTF_def (n : ℕ) (β lam : ℝ) :
    proxyRiskMTF n β lam = 1 / lam + lam / (n : ℝ) ^ (2 * β / (2 * β + 1)) := by
  rw [proxyRiskMTF]

/-- Reparametrized proxy pointwise risk curve for local polynomial regression
(`\label{eq:risk_lp}`): `R^{LP}_n(lam) = 1 / lam + (lam^2 / n)^β`. -/
noncomputable def proxyRiskLP (n : ℕ) (β lam : ℝ) : ℝ :=
  1 / lam + (lam ^ 2 / (n : ℝ)) ^ β

theorem proxyRiskLP_def (n : ℕ) (β lam : ℝ) :
    proxyRiskLP n β lam = 1 / lam + (lam ^ 2 / (n : ℝ)) ^ β := by
  rw [proxyRiskLP]

/-- Locally optimal proxy tuning parameter `lam^* = n^{β / (2β + 1)}` (`\label{eq:lambda_star}`).
-/
noncomputable def proxyOptLam (n : ℕ) (β : ℝ) : ℝ :=
  (n : ℝ) ^ (β / (2 * β + 1))

theorem proxyOptLam_def (n : ℕ) (β : ℝ) :
    proxyOptLam n β = (n : ℝ) ^ (β / (2 * β + 1)) := by
  rw [proxyOptLam]

private theorem proxyOptLam_pos {n : ℕ} (hn : 0 < n) (β : ℝ) : 0 < proxyOptLam n β := by
  rw [proxyOptLam_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private theorem proxyOptLam_sq_eq {n : ℕ} (_hn : 0 < n) (β : ℝ) :
    (proxyOptLam n β) ^ 2 = (n : ℝ) ^ (2 * β / (2 * β + 1)) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [proxyOptLam_def, ← Real.rpow_ofNat ((n : ℝ) ^ (β / (2 * β + 1))) 2,
    ← Real.rpow_mul hn_nonneg]
  congr 1
  ring

private theorem proxyRiskLP_second_term_eq {n : ℕ} (hn : 0 < n) {β lam : ℝ} (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) :
    (lam ^ 2 / (n : ℝ)) ^ β = (lam / proxyOptLam n β) ^ (2 * β) * (1 / proxyOptLam n β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu_pos : 0 < proxyOptLam n β := proxyOptLam_pos hn β
  have hd_ne : 2 * β + 1 ≠ 0 := by linarith
  have h1 : (proxyOptLam n β) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-1 / (2 * β + 1)) := by
    rw [proxyOptLam_sq_eq hn β]
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos]
    congr 1
    conv_lhs => rhs; rw [← div_self hd_ne]
    rw [← sub_div]
    congr 1
    ring
  have h2 : ((proxyOptLam n β) ^ 2 / (n : ℝ)) ^ β = 1 / proxyOptLam n β := by
    rw [h1, ← Real.rpow_mul hn_pos.le,
      show (-1 / (2 * β + 1) : ℝ) * β = -(β / (2 * β + 1)) by ring,
      Real.rpow_neg hn_pos.le, ← proxyOptLam_def, one_div]
  have hsplit : lam ^ 2 / (n : ℝ) =
      (lam / proxyOptLam n β) ^ 2 * ((proxyOptLam n β) ^ 2 / (n : ℝ)) := by
    rw [div_pow, show (lam ^ 2 / (proxyOptLam n β) ^ 2) * ((proxyOptLam n β) ^ 2 / (n : ℝ)) =
        (lam ^ 2 / (n : ℝ)) * ((proxyOptLam n β) ^ 2 / (proxyOptLam n β) ^ 2) by ring,
      div_self (pow_ne_zero 2 hu_pos.ne'), mul_one]
  rw [hsplit, Real.mul_rpow (sq_nonneg _) (div_nonneg (sq_nonneg _) hn_pos.le), h2,
    ← Real.rpow_ofNat (lam / proxyOptLam n β) 2,
    ← Real.rpow_mul (div_nonneg hlam hu_pos.le), mul_comm (2 : ℝ) β]

theorem proxyRiskMTF_optLam_eq {n : ℕ} (hn : 0 < n) (β : ℝ) :
    proxyRiskMTF n β (proxyOptLam n β) = 2 * (n : ℝ) ^ (-β / (2 * β + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu_pos : 0 < proxyOptLam n β := proxyOptLam_pos hn β
  rw [proxyRiskMTF_def, ← proxyOptLam_sq_eq hn β]
  have hu_div : proxyOptLam n β / (proxyOptLam n β) ^ 2 = 1 / proxyOptLam n β := by
    rw [sq]
    conv_lhs => lhs; rw [← mul_one (proxyOptLam n β)]
    rw [mul_div_mul_left _ _ hu_pos.ne']
  rw [hu_div, show 1 / proxyOptLam n β + 1 / proxyOptLam n β = 2 / proxyOptLam n β by ring,
    proxyOptLam_def, show (-β / (2 * β + 1) : ℝ) = -(β / (2 * β + 1)) by ring,
    Real.rpow_neg hn_pos.le]
  ring

/-- Optimality of `proxyOptLam` for the MTF proxy risk curve `proxyRiskMTF`. -/
theorem proxyRiskMTF_optLam_le {n : ℕ} (hn : 0 < n) (β : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    proxyRiskMTF n β (proxyOptLam n β) ≤ proxyRiskMTF n β lam := by
  have hu_pos : 0 < proxyOptLam n β := proxyOptLam_pos hn β
  let u : ℝ := proxyOptLam n β
  rw [proxyRiskMTF_def, proxyRiskMTF_def, ← proxyOptLam_sq_eq hn β]
  change 1 / u + u / u ^ 2 ≤ 1 / lam + lam / u ^ 2
  have hu_div : u / u ^ 2 = 1 / u := by
    rw [sq]
    conv_lhs => lhs; rw [← mul_one u]
    rw [mul_div_mul_left _ _ hu_pos.ne']
  rw [hu_div]
  have hden : 0 < lam * u ^ 2 := mul_pos hlam (pow_pos hu_pos 2)
  refine le_of_mul_le_mul_right ?_ hden
  have hlhs : (1 / u + 1 / u) * (lam * u ^ 2) = 2 * lam * u := by
    rw [show (1 / u + 1 / u) * (lam * u ^ 2) = 2 * lam * (u * (u / u)) by rw [sq]; ring,
      div_self hu_pos.ne', mul_one]
  have hrhs : (1 / lam + lam / u ^ 2) * (lam * u ^ 2) = u ^ 2 + lam ^ 2 := by
    rw [show (1 / lam + lam / u ^ 2) * (lam * u ^ 2) =
        u ^ 2 * (lam / lam) + lam ^ 2 * (u ^ 2 / u ^ 2) by ring,
      div_self hlam.ne', div_self (pow_ne_zero 2 hu_pos.ne'), mul_one, mul_one]
  have hid : u ^ 2 + lam ^ 2 - 2 * lam * u = (lam - u) ^ 2 := by ring
  rw [hlhs, hrhs]
  linarith [sq_nonneg (lam - u)]

theorem proxyRiskLP_optLam_eq {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) :
    proxyRiskLP n β (proxyOptLam n β) = 2 * (n : ℝ) ^ (-β / (2 * β + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu_pos : 0 < proxyOptLam n β := proxyOptLam_pos hn β
  rw [proxyRiskLP_def, proxyRiskLP_second_term_eq hn hβ hu_pos.le, div_self hu_pos.ne',
    Real.one_rpow, one_mul, show 1 / proxyOptLam n β + 1 / proxyOptLam n β =
      2 / proxyOptLam n β by ring, proxyOptLam_def,
    show (-β / (2 * β + 1) : ℝ) = -(β / (2 * β + 1)) by ring, Real.rpow_neg hn_pos.le]
  ring

/-- Oversmoothing comparison (`\label{lem:oversmooth_compare}`), rough regime `β < 1 / 2`. -/
theorem lem_oversmooth_compare_lt {n : ℕ} (hn : 0 < n) {β lam : ℝ} (hβ : 0 ≤ β)
    (hβ_lt : β < 1 / 2) (hlam : proxyOptLam n β < lam) :
    proxyRiskLP n β lam < proxyRiskMTF n β lam := by
  have hu_pos : 0 < proxyOptLam n β := proxyOptLam_pos hn β
  have hratio : 1 < lam / proxyOptLam n β := (one_lt_div hu_pos).mpr hlam
  have hmtf : proxyRiskMTF n β lam =
      1 / lam + (lam / proxyOptLam n β) ^ (1 : ℝ) * (1 / proxyOptLam n β) := by
    rw [proxyRiskMTF_def, ← proxyOptLam_sq_eq hn β, Real.rpow_one, sq]
    ring
  have hlp : proxyRiskLP n β lam =
      1 / lam + (lam / proxyOptLam n β) ^ (2 * β) * (1 / proxyOptLam n β) := by
    rw [proxyRiskLP_def, proxyRiskLP_second_term_eq hn hβ (hu_pos.trans hlam).le]
  rw [hmtf, hlp]
  have hpow : (lam / proxyOptLam n β) ^ (2 * β) < (lam / proxyOptLam n β) ^ (1 : ℝ) :=
    (Real.rpow_lt_rpow_left_iff hratio).mpr (by linarith)
  have hmul := mul_lt_mul_of_pos_right hpow (one_div_pos.mpr hu_pos)
  linarith

/-- Oversmoothing comparison (`\label{lem:oversmooth_compare}`), critical regime `β = 1 / 2`. -/
theorem lem_oversmooth_compare_eq {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) :
    proxyRiskLP n (1 / 2) lam = proxyRiskMTF n (1 / 2) lam := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [proxyRiskLP_def, proxyRiskMTF_def]
  have hexp : 2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.div_rpow (sq_nonneg lam) hn_pos.le,
    ← Real.rpow_ofNat lam 2, ← Real.rpow_mul hlam,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Oversmoothing comparison (`\label{lem:oversmooth_compare}`), smooth regime `1 / 2 < β`. -/
theorem lem_oversmooth_compare_gt {n : ℕ} (hn : 0 < n) {β lam : ℝ} (hβ_gt : 1 / 2 < β)
    (hlam : proxyOptLam n β < lam) :
    proxyRiskMTF n β lam < proxyRiskLP n β lam := by
  have hu_pos : 0 < proxyOptLam n β := proxyOptLam_pos hn β
  have hratio : 1 < lam / proxyOptLam n β := (one_lt_div hu_pos).mpr hlam
  have hmtf : proxyRiskMTF n β lam =
      1 / lam + (lam / proxyOptLam n β) ^ (1 : ℝ) * (1 / proxyOptLam n β) := by
    rw [proxyRiskMTF_def, ← proxyOptLam_sq_eq hn β, Real.rpow_one, sq]
    ring
  have hlp : proxyRiskLP n β lam =
      1 / lam + (lam / proxyOptLam n β) ^ (2 * β) * (1 / proxyOptLam n β) := by
    rw [proxyRiskLP_def, proxyRiskLP_second_term_eq hn (by linarith) (hu_pos.trans hlam).le]
  rw [hmtf, hlp]
  have hpow : (lam / proxyOptLam n β) ^ (1 : ℝ) < (lam / proxyOptLam n β) ^ (2 * β) :=
    (Real.rpow_lt_rpow_left_iff hratio).mpr (by linarith)
  have hmul := mul_lt_mul_of_pos_right hpow (one_div_pos.mpr hu_pos)
  linarith

/-- Oversmoothing comparison (`\label{lem:oversmooth_compare}`) across all three smoothness regimes
`β < 1 / 2`, `β = 1 / 2`, and `1 / 2 < β`. -/
theorem lem_oversmooth_compare {n : ℕ} (hn : 0 < n) {β lam : ℝ} (hβ : 0 ≤ β)
    (hlam : proxyOptLam n β < lam) :
    (β < 1 / 2 → proxyRiskLP n β lam < proxyRiskMTF n β lam) ∧
      (β = 1 / 2 → proxyRiskLP n β lam = proxyRiskMTF n β lam) ∧
      (1 / 2 < β → proxyRiskMTF n β lam < proxyRiskLP n β lam) := by
  refine ⟨fun h ↦ lem_oversmooth_compare_lt hn hβ h hlam, ?_,
    fun h ↦ lem_oversmooth_compare_gt hn h hlam⟩
  rintro rfl
  exact lem_oversmooth_compare_eq hn ((proxyOptLam_pos hn (1 / 2)).trans hlam).le

end ProxyRiskCurves

end Papers.arxiv_2410_03041

end
