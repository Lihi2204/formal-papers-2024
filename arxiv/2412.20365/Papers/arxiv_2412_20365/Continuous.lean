module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs
public import Papers.arxiv_2412_20365.DiscreteFriction

import Papers.arxiv_2412_20365.Regularizers
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuous-Time Accelerated Regularized Learning Dynamics

This module formalizes the continuous-time convergence analysis of accelerated regularized
learning `(FTXL-D)` with vanishing friction $r/t$ ($r \ge 0$) and non-vanishing friction $r > 0$
for Kyriakos Lotidis, Angeliki Giannou, Panayotis Mertikopoulos, and Nicholas Bambos,
*Accelerated regularized learning in finite N-person games* (`arXiv:2412.20365v1`), under standard
Lean axioms.

## Main results

- `Papers.«arxiv-2412.20365».continuousFtxlOrbit_singlePlayerGapGame_exists` and
  `Papers.«arxiv-2412.20365».continuousFtxlConstFrictionOrbit_singlePlayerGapGame_exists`:
  explicit global ODE orbit witnesses on `singlePlayerGapGame`.
- `Papers.«arxiv-2412.20365».ex_single`: exact score-difference solution, exact logit distance
  formula, and asymptotic ratio $\to 1$ for every vanishing-friction orbit on
  `singlePlayerGapGame`.
- `Papers.«arxiv-2412.20365».thm_FTXL_cont`, `Papers.«arxiv-2412.20365».thm_FTXL_cont_of_strict`,
  and `Papers.«arxiv-2412.20365».thm_FTXL_cont_logit`: local convergence to strict Nash
  equilibria and superlinear $\exp(C - c t^2 / (2(r+1)))$ logit rate under vanishing friction
  $r/t$ ($r \ge 0$).
- `Papers.«arxiv-2412.20365».thm_ftxl_cont_const`,
  `Papers.«arxiv-2412.20365».thm_ftxl_cont_const_of_strict`, and
  `Papers.«arxiv-2412.20365».thm_ftxl_cont_const_logit`: local convergence and exponential
  $\exp(C - (c/r) t - (c/r^2) e^{-rt} + c/r^2)$ logit rate under constant friction $r > 0$.
-/

namespace Papers.arxiv_2412_20365

open Filter Topology
open scoped BigOperators

public section

/-! ## Private Calculus, Integrating-Factor, and Barrier Helpers -/

section Helpers

private lemma hasDerivAt_coord {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Finite (A i)]
    {f : ℝ → ∀ i, A i → ℝ} {f' : ∀ i, A i → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : ι) (β : A i) :
    HasDerivAt (fun s ↦ f s i β) (f' i β) t := by
  have := Fintype.ofFinite ι
  have := fun j ↦ Fintype.ofFinite (A j)
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) β

private lemma continuousOn_coord {ι : Type*} {A : ι → Type*}
    {f : ℝ → ∀ i, A i → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (i : ι) (β : A i) :
    ContinuousOn (fun t ↦ f t i β) s :=
  (continuous_apply β).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma continuousOn_coord_sub {ι : Type*} {A : ι → Type*}
    {f : ℝ → ∀ i, A i → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Ici 0)) (i : ι) (α β : A i) :
    ContinuousOn (fun s ↦ f s i α - f s i β) (Set.Icc 0 T) :=
  ((continuousOn_coord hf i α).sub (continuousOn_coord hf i β)).mono Set.Icc_subset_Ici_self

private lemma hasDerivAt_exp_neg_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-r * t)).comp t harg

private lemma le_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt g (g' s) s)
    (hnonpos : ∀ s ∈ Set.Ioo a b, g' s ≤ 0) :
    g b ≤ g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hderiv
    have hslope : (g b - g a) / (b - a) ≤ 0 := hc_eq ▸ hnonpos c hc_mem
    have hsub : g b - g a ≤ 0 := (div_nonpos_iff.mp hslope).elim
      (fun h ↦ absurd (sub_pos.mpr hlt) (not_lt.mpr h.2)) (fun h ↦ h.1)
    linarith

private lemma continuousOn_rpow_Ici {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun s : ℝ ↦ s ^ r) (Set.Ici 0) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simpa using (continuousOn_const (c := (1 : ℝ)) (s := Set.Ici (0 : ℝ)))
  · exact fun _ _ ↦ (continuousAt_id.rpow_const (Or.inr hr_pos.le)).continuousWithinAt

private lemma vanishing_ode_le {z v d : ℝ → ℝ} {r c T : ℝ} (hr : 0 ≤ r)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv0 : v 0 = 0)
    (hz_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt z (v s) s)
    (hv_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt v (d s - (r / s) * v s) s)
    (hd_le : ∀ s ∈ Set.Ioo 0 T, d s ≤ -c) :
    ∀ t ∈ Set.Icc 0 T, z t ≤ z 0 - c * t ^ 2 / (2 * (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  let g₁ : ℝ → ℝ := fun s ↦ s ^ r * v s + (c / (r + 1)) * s ^ (r + 1)
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 T) :=
    (((continuousOn_rpow_Ici hr).mono Set.Icc_subset_Ici_self).mul hv_cont).add
      (continuousOn_const.mul ((continuousOn_rpow_Ici hr1.le).mono Set.Icc_subset_Ici_self))
  have hg₁0 : g₁ 0 = 0 := by simp only [g₁, hv0, mul_zero, Real.zero_rpow hr1.ne', add_zero]
  have hg₁_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt g₁ (s ^ r * (d s + c)) s := fun s hs ↦ by
    have hp1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hs.1.ne')
    have hp2 := Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl hs.1.ne')
    refine ((hp1.mul (hv_deriv s hs)).add (hp2.const_mul (c / (r + 1)))).congr_deriv ?_
    rw [Real.rpow_sub hs.1, Real.rpow_one, add_sub_cancel_right]
    field_simp [hs.1.ne', hr1.ne']
    ring
  have hv_le : ∀ s ∈ Set.Ioo 0 T, v s ≤ -(c / (r + 1)) * s := fun s hs ↦ by
    have hg₁_le : g₁ s ≤ g₁ 0 :=
      le_of_hasDerivAt_nonpos hs.1.le (hg₁_cont.mono (Set.Icc_subset_Icc_right hs.2.le))
        (fun u hu ↦ hg₁_deriv u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.1.le r)
          (by linarith [hd_le u ⟨hu.1, hu.2.trans hs.2⟩]))
    rw [hg₁0] at hg₁_le
    have hfac : s ^ r * (v s + (c / (r + 1)) * s) ≤ 0 := by
      have : s ^ r * (v s + (c / (r + 1)) * s) = g₁ s := by
        simp only [g₁, Real.rpow_add_one hs.1.ne' r]; ring
      linarith
    linarith [nonpos_of_mul_nonpos_right hfac (Real.rpow_pos_of_pos hs.1 r)]
  let g₂ : ℝ → ℝ := fun s ↦ z s + (c / (2 * (r + 1))) * s ^ 2
  have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 T) :=
    hz_cont.add (continuousOn_const.mul (continuousOn_pow 2))
  have hg₂_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt g₂ (v s + (c / (r + 1)) * s) s := fun s hs ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine ((hz_deriv s hs).add (hsq.const_mul (c / (2 * (r + 1))))).congr_deriv ?_
    field_simp [hr1.ne']
  intro t ht
  have hg₂_le : g₂ t ≤ g₂ 0 :=
    le_of_hasDerivAt_nonpos ht.1 (hg₂_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hg₂_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs ↦ by linarith [hv_le s ⟨hs.1, hs.2.trans_le ht.2⟩])
  simp only [g₂, zero_pow two_ne_zero, mul_zero, add_zero] at hg₂_le
  have hrew : (c / (2 * (r + 1))) * t ^ 2 = c * t ^ 2 / (2 * (r + 1)) := by ring
  linarith

private lemma vanishing_ode_eq {z v d : ℝ → ℝ} {r c T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv0 : v 0 = 0)
    (hz_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt z (v s) s)
    (hv_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt v (d s - (r / s) * v s) s)
    (hd_eq : ∀ s ∈ Set.Ioo 0 T, d s = -c) :
    z T = z 0 - c * T ^ 2 / (2 * (r + 1)) := by
  have hle := vanishing_ode_le hr hz_cont hv_cont hv0 hz_deriv hv_deriv
    (fun s hs ↦ (hd_eq s hs).le) T ⟨hT, le_rfl⟩
  have hge := vanishing_ode_le (z := fun s ↦ -z s) (v := fun s ↦ -v s) (d := fun s ↦ -d s)
    hr hz_cont.neg hv_cont.neg (by simp [hv0]) (fun s hs ↦ (hz_deriv s hs).neg)
    (fun s hs ↦ (hv_deriv s hs).neg.congr_deriv (by ring))
    (fun s hs ↦ by rw [hd_eq s hs]) T ⟨hT, le_rfl⟩
  have hneg : (-c) * T ^ 2 / (2 * (r + 1)) = -(c * T ^ 2 / (2 * (r + 1))) := by ring
  linarith

private lemma constFriction_ode_le {z v d : ℝ → ℝ} {r c T : ℝ} (hr : 0 < r)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv0 : v 0 = 0)
    (hz_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt z (v s) s)
    (hv_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt v (d s - r * v s) s)
    (hd_le : ∀ s ∈ Set.Ioo 0 T, d s ≤ -c) :
    ∀ t ∈ Set.Icc 0 T,
      z t ≤ z 0 - (c / r) * t - (c / r ^ 2) * Real.exp (-r * t) + c / r ^ 2 := by
  let g₁ : ℝ → ℝ := fun s ↦ Real.exp (r * s) * v s + (c / r) * Real.exp (r * s)
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (r * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 T) :=
    (hexp_cont.continuousOn.mul hv_cont).add (continuousOn_const.mul hexp_cont.continuousOn)
  have hg₁0 : g₁ 0 = c / r := by simp [g₁, hv0]
  have hg₁_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt g₁ (Real.exp (r * s) * (d s + c)) s :=
    fun s hs ↦ by
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_exp (r * s)).comp s (by simpa using (hasDerivAt_id s).const_mul r)
      refine ((he.mul (hv_deriv s hs)).add (he.const_mul (c / r))).congr_deriv ?_
      field_simp [hr.ne']
      ring
  have hv_le : ∀ s ∈ Set.Ioo 0 T, v s ≤ -(c / r) + (c / r) * Real.exp (-r * s) := fun s hs ↦ by
    have hg₁_le : g₁ s ≤ g₁ 0 :=
      le_of_hasDerivAt_nonpos hs.1.le (hg₁_cont.mono (Set.Icc_subset_Icc_right hs.2.le))
        (fun u hu ↦ hg₁_deriv u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [hd_le u ⟨hu.1, hu.2.trans hs.2⟩]))
    rw [hg₁0] at hg₁_le
    have hmul := mul_le_mul_of_nonneg_left hg₁_le (Real.exp_pos (-r * s)).le
    have he_inv : Real.exp (-r * s) * Real.exp (r * s) = 1 := by rw [← Real.exp_add]; simp
    have hlhs : Real.exp (-r * s) * g₁ s = v s + c / r := by
      simp only [g₁]; linear_combination (v s + c / r) * he_inv
    linarith
  let g₂ : ℝ → ℝ := fun s ↦ z s + (c / r) * s + (c / r ^ 2) * Real.exp (-r * s)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 T) :=
    (hz_cont.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hg₂_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt g₂ (v s + c / r - (c / r) * Real.exp (-r * s)) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (c / r) * u) (c / r) s := by
      simpa using (hasDerivAt_id s).const_mul (c / r)
    refine (((hz_deriv s hs).add hlin).add
      ((hasDerivAt_exp_neg_mul r s).const_mul (c / r ^ 2))).congr_deriv ?_
    field_simp [hr.ne']; ring
  intro t ht
  have hg₂_le : g₂ t ≤ g₂ 0 :=
    le_of_hasDerivAt_nonpos ht.1 (hg₂_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hg₂_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs ↦ by linarith [hv_le s ⟨hs.1, hs.2.trans_le ht.2⟩])
  simp only [g₂, mul_zero, add_zero, Real.exp_zero, mul_one] at hg₂_le
  linarith

private lemma profileDist_lt_mem_nhds {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (xStar : ∀ i, Convexity.StdSimplex ℝ (A i)) {δ : ℝ} (hδ : 0 < δ) :
    {x : ∀ i, Convexity.StdSimplex ℝ (A i) | profileDist x xStar < δ} ∈ 𝓝 xStar := by
  have hpw : Continuous (profileWeights (ι := ι) (A := A)) :=
    continuous_pi fun i ↦ continuous_pi fun α ↦ by
      rw [show (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦ profileWeights x i α) =
        fun x ↦ (x i).weights α from funext fun x ↦ profileWeights_apply x i α]
      exact (Convexity.StdSimplex.continuous_weights_apply ℝ α).comp (continuous_apply i)
  have hcont : Continuous (fun x ↦ profileDist x xStar) := by
    rw [show (fun x ↦ profileDist x xStar) = fun x ↦ ‖profileWeights x - profileWeights xStar‖
      from funext fun x ↦ profileDist_def x xStar]
    exact (hpw.sub continuous_const).norm
  exact (isOpen_lt hcont continuous_const).mem_nhds
    (by simp only [Set.mem_ofPred_eq, profileDist_def, sub_self, norm_zero]; exact hδ)

private lemma score_barrier_forever {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, Finite (A i)]
    (aStar : ∀ i, A i) {M : ℝ} {y : ℝ → ∀ i, A i → ℝ}
    (hy_cont : ContinuousOn y (Set.Ici 0))
    (hy0 : ∀ i, ∀ β ≠ aStar i, y 0 i β - y 0 i (aStar i) < -M)
    (hstep : ∀ T ≥ 0,
      (∀ s ∈ Set.Ioo 0 T, ∀ i, ∀ β ≠ aStar i, y s i β - y s i (aStar i) < -M) →
      ∀ i, ∀ β ≠ aStar i, y T i β - y T i (aStar i) ≤ y 0 i β - y 0 i (aStar i)) :
    ∀ t ≥ 0, ∀ i, ∀ β ≠ aStar i, y t i β - y t i (aStar i) < -M := by
  classical
  have := Fintype.ofFinite ι
  have := fun j ↦ Fintype.ofFinite (A j)
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ i, ∃ β ≠ aStar i, -M ≤ y t i β - y t i (aStar i)}
  have hS_empty : S = ∅ := by
    by_contra hne
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
    let T₀ : ℝ := sInf S
    have hT₀_nonneg : 0 ≤ T₀ := le_csInf hS_ne fun t ht ↦ ht.1
    have hlt_T₀ : ∀ s ∈ Set.Ioo 0 T₀, ∀ i, ∀ β ≠ aStar i, y s i β - y s i (aStar i) < -M := by
      intro s hs i β hβ
      by_contra hge
      push Not at hge
      exact (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨hs.1.le, i, β, hβ, hge⟩)
    have hT₀_lt : ∀ i, ∀ β ≠ aStar i, y T₀ i β - y T₀ i (aStar i) < -M := fun i β hβ ↦
      (hstep T₀ hT₀_nonneg hlt_T₀ i β hβ).trans_lt (hy0 i β hβ)
    have hV_mem :
        {t : ℝ | ∀ i, ∀ β ≠ aStar i, y t i β - y t i (aStar i) < -M} ∈ 𝓝[Set.Ici 0] T₀ := by
      have hset : {t : ℝ | ∀ i, ∀ β ≠ aStar i, y t i β - y t i (aStar i) < -M} =
          ⋂ p : nonEqPairs aStar,
            {t : ℝ | y t p.1.1 p.1.2 - y t p.1.1 (aStar p.1.1) < -M} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, mem_nonEqPairs_iff,
          Sigma.forall]
      rw [hset]
      refine Filter.iInter_mem.mpr fun p ↦ ?_
      have hc := ((continuousOn_coord hy_cont p.1.1 p.1.2).sub
        (continuousOn_coord hy_cont p.1.1 (aStar p.1.1))) T₀ hT₀_nonneg
      exact hc.preimage_mem_nhdsWithin (Iio_mem_nhds
        (hT₀_lt p.1.1 p.1.2 ((mem_nonEqPairs_iff aStar p.1).mp p.2)))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV_mem
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right T₀ hε)
    have hdist : dist t T₀ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd htS))]
      linarith
    obtain ⟨ht0, i, β, hβ, hge⟩ := htS
    exact not_lt_of_ge hge (hball ⟨hdist, ht0⟩ i β hβ)
  intro t ht i β hβ
  by_contra hge
  exact (Set.eq_empty_iff_forall_notMem.mp hS_empty t) ⟨ht, i, β, hβ, not_lt.mp hge⟩

private lemma mirrorProfile_converge_and_logit_rate {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (aStar : ∀ i, A i) (y : ℝ → ∀ i, A i → ℝ) (φ : ℝ → ℝ)
    (hφ : Tendsto φ atTop atTop)
    (hbound : ∀ t ≥ 0, ∀ i, ∀ β ≠ aStar i,
      y t i β - y t i (aStar i) ≤ (y 0 i β - y 0 i (aStar i)) - φ t) :
    Tendsto (fun t ↦ mirrorProfile K (y t)) atTop
      (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
    ((∀ i, K i = negEntropyKernel) →
      ∃ C > 0, ∀ t ≥ 0,
        profileDist (mirrorProfile K (y t))
          (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤ Real.exp (C - φ t)) := by
  classical
  refine ⟨tendsto_mirrorProfile_pure K y aStar fun i β hβ ↦ ?_, fun hK ↦ ?_⟩
  · have htop : Tendsto (fun t : ℝ ↦ (y 0 i β - y 0 i (aStar i)) - φ t) atTop atBot := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hφ)
    exact tendsto_atBot_mono' atTop
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hbound t ht i β hβ) htop
  · have hK_eq : K = fun _ ↦ negEntropyKernel := funext hK
    subst hK_eq
    let B : ι → ℝ := fun i ↦
      ∑ β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (y 0 i β - y 0 i (aStar i))
    have hB_nonneg : ∀ i, 0 ≤ B i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hS_pos : 0 < 1 + ∑ i : ι, B i := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hB_nonneg i]
    let C : ℝ := max 1 (Real.log (1 + ∑ i : ι, B i))
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
    rw [mirrorProfile_negEntropyKernel_eq_logitProfile,
      profileDist_pure_le_iff _ _ (Real.exp_pos _).le]
    intro i
    rw [logitProfile_apply]
    have hBi_le : B i ≤ Real.exp C := by
      have h1 : B i ≤ ∑ j : ι, B j :=
        Finset.single_le_sum (fun j _ ↦ hB_nonneg j) (Finset.mem_univ i)
      have h2 : 1 + ∑ j : ι, B j ≤ Real.exp C := by
        rw [← Real.exp_log hS_pos]; exact Real.exp_le_exp.mpr (le_max_right _ _)
      linarith
    refine (one_sub_weights_logitSimplex_le (y t i) (aStar i)).trans ?_
    calc ∑ β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (y t i β - y t i (aStar i))
        ≤ ∑ β ∈ Finset.univ.filter (· ≠ aStar i),
            Real.exp (y 0 i β - y 0 i (aStar i)) * Real.exp (-φ t) :=
          Finset.sum_le_sum fun β hβ ↦ by
            rw [← Real.exp_add, ← sub_eq_add_neg]
            exact Real.exp_le_exp.mpr (hbound t ht i β (Finset.mem_filter.mp hβ).2)
      _ = B i * Real.exp (-φ t) := by rw [← Finset.sum_mul]
      _ ≤ Real.exp C * Real.exp (-φ t) := mul_le_mul_of_nonneg_right hBi_le (Real.exp_pos _).le
      _ = Real.exp (C - φ t) := by rw [← Real.exp_add, ← sub_eq_add_neg]

end Helpers

/-! ## Explicit Continuous-Time Orbit Witnesses on `singlePlayerGapGame` -/

section SinglePlayerWitnesses

/-- Explicit global solution orbit of continuous-time vanishing-friction `(FTXL-D)` on
`singlePlayerGapGame` for any regularizer `K`, friction `r ≥ 0`, and initial score `y₀`. -/
theorem continuousFtxlOrbit_singlePlayerGapGame_exists
    (K : Unit → DecomposableKernel) {r : ℝ} (hr : 0 ≤ r) (y₀ : Unit → Bool → ℝ) :
    ∃ y p : ℝ → Unit → Bool → ℝ,
      y 0 = y₀ ∧ IsContinuousFtxlOrbit singlePlayerGapGame K r y p := by
  have hr1 : 0 < r + 1 := by linarith
  let y : ℝ → Unit → Bool → ℝ := fun t _ b ↦
    if b then y₀ () true + t ^ 2 / (2 * (r + 1)) else y₀ () false
  let p : ℝ → Unit → Bool → ℝ := fun t _ b ↦ if b then t / (r + 1) else 0
  refine ⟨y, p, by ext i b; cases i; cases b <;> simp [y], ?_⟩
  rw [isContinuousFtxlOrbit_iff]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (p t) t := fun t ↦
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun b ↦ by
      cases b
      · simpa [y, p] using hasDerivAt_const t (y₀ () false)
      · have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hdiv : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (r + 1))) (t / (r + 1)) t :=
          (hsq.div_const (2 * (r + 1))).congr_deriv (by field_simp [hr1.ne'])
        simpa [y, p] using hdiv.const_add (y₀ () true)
  have hp_deriv : ∀ t > 0, HasDerivAt p
      (payoffField singlePlayerGapGame (mirrorProfile K (y t)) - (r / t) • p t) t := fun t ht ↦
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun b ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, payoffField_apply,
        payoffVector_singlePlayerGapGame]
      cases b
      · simpa [p] using hasDerivAt_const t (0 : ℝ)
      · have hlin : HasDerivAt (fun s ↦ p s i true) (1 / (r + 1)) t := by
          simpa [p] using (hasDerivAt_id t).div_const (r + 1)
        refine hlin.congr_deriv ?_
        simp only [p, ↓reduceIte]; field_simp [ht.ne', hr1.ne']; ring
  refine ⟨?_, ?_, by ext i b; cases b <;> simp [p],
    fun t _ ↦ (hy_deriv t).hasDerivWithinAt, hp_deriv⟩
  · exact (continuous_pi fun _ ↦ continuous_pi fun b ↦ by
      cases b
      · simpa [y] using continuous_const
      · exact continuous_const.add ((continuous_pow 2).div_const _)).continuousOn
  · exact (continuous_pi fun _ ↦ continuous_pi fun b ↦ by
      cases b
      · simpa [p] using continuous_const
      · exact continuous_id.div_const _).continuousOn

/-- Explicit global solution orbit of continuous-time constant-friction `(FTXL-D)` on
`singlePlayerGapGame` for any regularizer `K`, friction `r > 0`, and initial score `y₀`. -/
theorem continuousFtxlConstFrictionOrbit_singlePlayerGapGame_exists
    (K : Unit → DecomposableKernel) {r : ℝ} (hr : 0 < r) (y₀ : Unit → Bool → ℝ) :
    ∃ y p : ℝ → Unit → Bool → ℝ,
      y 0 = y₀ ∧ IsContinuousFtxlConstFrictionOrbit singlePlayerGapGame K r y p := by
  let y : ℝ → Unit → Bool → ℝ := fun t _ b ↦
    if b then y₀ () true + (1 / r) * t + (1 / r ^ 2) * Real.exp (-r * t) - 1 / r ^ 2
    else y₀ () false
  let p : ℝ → Unit → Bool → ℝ := fun t _ b ↦ if b then (1 / r) * (1 - Real.exp (-r * t)) else 0
  refine ⟨y, p, by ext i b; cases i; cases b <;> simp [y], ?_⟩
  rw [isContinuousFtxlConstFrictionOrbit_iff]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (p t) t := fun t ↦
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun b ↦ by
      cases b
      · simpa [y, p] using hasDerivAt_const t (y₀ () false)
      · have h1 : HasDerivAt (fun s : ℝ ↦ y₀ () true + (1 / r) * s) (1 / r) t := by
          simpa using ((hasDerivAt_id t).const_mul (1 / r)).const_add (y₀ () true)
        have h3 : HasDerivAt (fun s ↦ y s i true)
            (1 / r + (1 / r ^ 2) * (Real.exp (-r * t) * (-r))) t := by
          simpa only [y, ↓reduceIte, Pi.add_apply] using
            (h1.add ((hasDerivAt_exp_neg_mul r t).const_mul (1 / r ^ 2))).sub_const (1 / r ^ 2)
        refine h3.congr_deriv ?_
        simp only [p, ↓reduceIte]; field_simp [hr.ne']; ring
  have hp_deriv : ∀ t > 0, HasDerivAt p
      (payoffField singlePlayerGapGame (mirrorProfile K (y t)) - r • p t) t := fun t _ ↦
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun b ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, payoffField_apply,
        payoffVector_singlePlayerGapGame]
      cases b
      · simpa [p] using hasDerivAt_const t (0 : ℝ)
      · have h1 : HasDerivAt (fun s ↦ p s i true)
            ((1 / r) * (-(Real.exp (-r * t) * (-r)))) t := by
          simpa [p] using ((hasDerivAt_exp_neg_mul r t).const_sub 1).const_mul (1 / r)
        refine h1.congr_deriv ?_
        simp only [p, ↓reduceIte]; field_simp [hr.ne']; ring
  have hexp : Continuous (fun s : ℝ ↦ Real.exp (-r * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine ⟨?_, ?_, by ext i b; cases b <;> simp [p],
    fun t _ ↦ (hy_deriv t).hasDerivWithinAt, hp_deriv⟩
  · exact (continuous_pi fun _ ↦ continuous_pi fun b ↦ by
      cases b
      · simpa [y] using continuous_const
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).add
          (continuous_const.mul hexp)).sub continuous_const).continuousOn
  · exact (continuous_pi fun _ ↦ continuous_pi fun b ↦ by
      cases b
      · simpa [p] using continuous_const
      · exact continuous_const.mul (continuous_const.sub hexp)).continuousOn

end SinglePlayerWitnesses

/-! ## Single-Player Exact Rate Example -/

section SinglePlayerExample

private lemma profileDist_logitProfile_single_true_eq_div (w : Unit → Bool → ℝ) :
    profileDist (logitProfile w) (fun _ ↦ Convexity.StdSimplex.single true) =
      1 / (1 + Real.exp (w () true - w () false)) := by
  have hge : (logitProfile w ()).weights false ≤
      profileDist (logitProfile w) (fun _ ↦ Convexity.StdSimplex.single true) := by
    have h := abs_weights_sub_le_profileDist (logitProfile w)
      (fun _ ↦ Convexity.StdSimplex.single true) () false
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne (by decide), sub_zero,
      abs_of_nonneg ((logitProfile w ()).weights_nonneg false)] at h
    exact h
  have hle : profileDist (logitProfile w) (fun _ ↦ Convexity.StdSimplex.single true) ≤
      (logitProfile w ()).weights false := by
    rw [profileDist_pure_le_iff _ _ ((logitProfile w ()).weights_nonneg false)]
    intro i; cases i
    have htot : (logitProfile w ()).weights true + (logitProfile w ()).weights false = 1 := by
      simpa [Fintype.sum_bool] using (logitProfile w ()).total_of_fintype
    linarith
  rw [le_antisymm hle hge, weights_logitProfile, PaperLib.InformationTheory.softmax_def,
    Fintype.sum_bool, Real.exp_sub]
  field_simp [(Real.exp_pos (w () false)).ne']
  ring

/-- Exact continuous-time single-player benchmark (`ex:single`): for every vanishing-friction
`(FTXL-D)` orbit on `singlePlayerGapGame` (`r ≥ 0`), the score difference satisfies
$y_{\mathrm{false}}(t) - y_{\mathrm{true}}(t) = (y_{\mathrm{false}}(0) - y_{\mathrm{true}}(0))
- t^2 / (2(r + 1))$ for all $t \ge 0$, the logit equilibrium distance equals
$(1 + \exp(y_{\mathrm{true}}(t) - y_{\mathrm{false}}(t)))^{-1}$, and its ratio to
$\exp(-(y_{\mathrm{true}}(0) - y_{\mathrm{false}}(0)) - t^2 / (2(r + 1)))$ tends to `1`. -/
theorem ex_single (K : Unit → DecomposableKernel) {r : ℝ} (hr : 0 ≤ r)
    {y p : ℝ → Unit → Bool → ℝ}
    (hOrb : IsContinuousFtxlOrbit singlePlayerGapGame K r y p) :
    (∀ t ≥ 0, y t () false - y t () true =
      (y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1))) ∧
    (∀ t ≥ 0, profileDist (logitProfile (y t)) (fun _ ↦ Convexity.StdSimplex.single true) =
      1 / (1 + Real.exp (y t () true - y t () false))) ∧
    Tendsto (fun t : ℝ ↦
      profileDist (logitProfile (y t)) (fun _ ↦ Convexity.StdSimplex.single true) /
        Real.exp (-(y 0 () true - y 0 () false) - t ^ 2 / (2 * (r + 1))))
      atTop (𝓝 1) := by
  obtain ⟨hy_cont, hp_cont, hp0, hy_deriv, hp_deriv⟩ :=
    (isContinuousFtxlOrbit_iff _ _ _ _ _).mp hOrb
  have hdiff : ∀ t ≥ 0, y t () false - y t () true =
      (y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1)) := fun t ht ↦ by
    let z : ℝ → ℝ := fun s ↦ y s () false - y s () true
    let v : ℝ → ℝ := fun s ↦ p s () false - p s () true
    simpa only [z, one_mul] using vanishing_ode_eq (z := z) (v := v) (d := fun _ ↦ (-1 : ℝ))
      (c := 1) hr ht (continuousOn_coord_sub hy_cont () false true)
      (continuousOn_coord_sub hp_cont () false true) (by simp [v, hp0])
      (fun s hs ↦ by
        have hd := (hy_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        exact (hasDerivAt_coord hd () false).sub (hasDerivAt_coord hd () true))
      (fun s hs ↦ by
        refine ((hasDerivAt_coord (hp_deriv s hs.1) () false).sub
          (hasDerivAt_coord (hp_deriv s hs.1) () true)).congr_deriv ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, payoffField_apply,
          payoffVector_singlePlayerGapGame, Bool.false_eq_true, ↓reduceIte, v]; ring)
      (fun _ _ ↦ rfl)
  refine ⟨hdiff, fun t _ ↦ profileDist_logitProfile_single_true_eq_div (y t), ?_⟩
  have hsq_tend : Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * (r + 1))) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by linarith)
  have hexp0 : Tendsto (fun t : ℝ ↦
      Real.exp ((y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hsq_tend))
  have hden : Tendsto (fun t : ℝ ↦
      1 + Real.exp ((y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1)))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp0
  have hratio : Tendsto (fun t : ℝ ↦
      (1 : ℝ) / (1 + Real.exp ((y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1)))))
      atTop (𝓝 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  refine Tendsto.congr' ?_ hratio
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [profileDist_logitProfile_single_true_eq_div]
  have hneg : y t () true - y t () false =
      -((y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1))) := by linarith [hdiff t ht]
  have harg : -(y 0 () true - y 0 () false) - t ^ 2 / (2 * (r + 1)) =
      (y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1)) := by ring
  rw [hneg, harg, Real.exp_neg]
  field_simp [(Real.exp_pos ((y 0 () false - y 0 () true) - t ^ 2 / (2 * (r + 1)))).ne']
  ring

end SinglePlayerExample

/-! ## Theorems `thm:FTXL-cont` and `thm:ftxl-cont-const` -/

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

private lemma continuousFtxlOrbit_score_bound
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {aStar : ∀ i, A i}
    {r c M : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hdom : ∀ y' : ∀ i, A i → ℝ,
      (∀ i, ∀ β ≠ aStar i, M < y' i (aStar i) - y' i β) →
      ∀ i, ∀ β ≠ aStar i,
        c < payoffVector u i (mirrorProfile K y') (aStar i) -
          payoffVector u i (mirrorProfile K y') β)
    {y p : ℝ → ∀ i, A i → ℝ} (hOrb : IsContinuousFtxlOrbit u K r y p)
    (hy0 : ∀ i, ∀ β ≠ aStar i, y 0 i β - y 0 i (aStar i) < -M) :
    ∀ t ≥ 0, ∀ i, ∀ β ≠ aStar i,
      y t i β - y t i (aStar i) ≤ (y 0 i β - y 0 i (aStar i)) - c * t ^ 2 / (2 * (r + 1)) := by
  obtain ⟨hy_cont, hp_cont, hp0, hy_deriv, hp_deriv⟩ :=
    (isContinuousFtxlOrbit_iff _ _ _ _ _).mp hOrb
  have hode : ∀ T ≥ 0,
      (∀ s ∈ Set.Ioo 0 T, ∀ i, ∀ β ≠ aStar i, y s i β - y s i (aStar i) < -M) →
      ∀ i, ∀ β ≠ aStar i,
        y T i β - y T i (aStar i) ≤ (y 0 i β - y 0 i (aStar i)) - c * T ^ 2 / (2 * (r + 1)) := by
    intro T hT hstay i β hβ
    let z : ℝ → ℝ := fun s ↦ y s i β - y s i (aStar i)
    let v : ℝ → ℝ := fun s ↦ p s i β - p s i (aStar i)
    let d : ℝ → ℝ := fun s ↦
      payoffVector u i (mirrorProfile K (y s)) β -
        payoffVector u i (mirrorProfile K (y s)) (aStar i)
    exact vanishing_ode_le (z := z) (v := v) (d := d) hr
      (continuousOn_coord_sub hy_cont i β (aStar i))
      (continuousOn_coord_sub hp_cont i β (aStar i)) (by simp [v, hp0])
      (fun s hs ↦ by
        have hd := (hy_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        exact (hasDerivAt_coord hd i β).sub (hasDerivAt_coord hd i (aStar i)))
      (fun s hs ↦ ((hasDerivAt_coord (hp_deriv s hs.1) i β).sub
        (hasDerivAt_coord (hp_deriv s hs.1) i (aStar i))).congr_deriv (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, payoffField_apply, d, v]; ring))
      (fun s hs ↦ by
        have hgt := hdom (y s) (fun j γ hγ ↦ by linarith [hstay s hs j γ hγ]) i β hβ
        dsimp only [d]; linarith) T ⟨hT, le_rfl⟩
  have hforever := score_barrier_forever aStar hy_cont hy0 fun T hT hstay i β hβ ↦ by
    have : 0 ≤ c * T ^ 2 / (2 * (r + 1)) := by positivity
    linarith [hode T hT hstay i β hβ]
  exact fun t ht ↦ hode t ht (fun s hs ↦ hforever s hs.1.le)

/-- Continuous-time convergence of `(FTXL-D)` with vanishing friction $r/t$ ($r \ge 0$) to a
strict Nash equilibrium `fun i ↦ .single (aStar i)` (`thm:FTXL-cont`), together with the
superlinear exponential rate bound $\exp(C - c t^2 / (2(r+1)))$ under logit best responses. -/
theorem thm_FTXL_cont [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u
      (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (R := ℝ) (aStar i)),
      ∀ y p : ℝ → ∀ i, A i → ℝ,
        IsContinuousFtxlOrbit u K r y p →
        mirrorProfile K (y 0) ∈ U →
        Tendsto (fun t ↦ mirrorProfile K (y t)) atTop
          (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
        ((∀ i, K i = negEntropyKernel) →
          ∃ C > 0, ∀ t ≥ 0,
            profileDist (mirrorProfile K (y t))
              (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
              Real.exp (C - eqDrift u aStar * t ^ 2 / (2 * (r + 1)))) := by
  have hc_pos : 0 < eqDrift u aStar := eqDrift_pos hStrict hnt
  have hc_lt : eqDrift u aStar < eqGap u aStar := by
    rw [eqDrift_def]; linarith [eqGap_pos hStrict hnt]
  obtain ⟨M, _, hdom⟩ := score_dom_of_strictNE u K hnt hc_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_score_diff_lt K aStar M
  refine ⟨{x | profileDist x (fun i ↦ Convexity.StdSimplex.single (aStar i)) < δ},
    profileDist_lt_mem_nhds _ hδ_pos, fun y p hOrb hy0U ↦ ?_⟩
  exact mirrorProfile_converge_and_logit_rate K aStar y
    (fun t ↦ eqDrift u aStar * t ^ 2 / (2 * (r + 1)))
    (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc_pos).atTop_div_const (by linarith))
    (continuousFtxlOrbit_score_bound u K hr hc_pos hdom hOrb (hδ (y 0) hy0U))

/-- General strict-Nash-equilibrium formulation of `thm_FTXL_cont` starting from an arbitrary
mixed strategy profile `xStar` satisfying `IsStrictMixedNashEquilibrium u xStar`. -/
theorem thm_FTXL_cont_of_strict [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {xStar : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hStrict : IsStrictMixedNashEquilibrium u xStar)
    (hnt : ∃ i, Nontrivial (A i)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ aStar : ∀ i, A i,
      xStar = (fun i ↦ Convexity.StdSimplex.single (aStar i)) ∧
      ∃ U ∈ 𝓝 xStar,
        ∀ y p : ℝ → ∀ i, A i → ℝ,
          IsContinuousFtxlOrbit u K r y p →
          mirrorProfile K (y 0) ∈ U →
          Tendsto (fun t ↦ mirrorProfile K (y t)) atTop (𝓝 xStar) ∧
          ((∀ i, K i = negEntropyKernel) →
            ∃ C > 0, ∀ t ≥ 0,
              profileDist (mirrorProfile K (y t)) xStar ≤
                Real.exp (C - eqDrift u aStar * t ^ 2 / (2 * (r + 1)))) := by
  obtain ⟨aStar, rfl, _⟩ := hStrict.exists_pure
  exact ⟨aStar, rfl, thm_FTXL_cont u K hStrict hnt hr⟩

/-- Specialized logit formulation of `thm_FTXL_cont` directly in terms of `logitProfile`. -/
theorem thm_FTXL_cont_logit [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u
      (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (R := ℝ) (aStar i)),
      ∀ y p : ℝ → ∀ i, A i → ℝ,
        IsContinuousFtxlOrbit u (fun _ ↦ negEntropyKernel) r y p →
        logitProfile (y 0) ∈ U →
        Tendsto (fun t ↦ logitProfile (y t)) atTop
          (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
        ∃ C > 0, ∀ t ≥ 0,
          profileDist (logitProfile (y t))
            (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
            Real.exp (C - eqDrift u aStar * t ^ 2 / (2 * (r + 1))) := by
  obtain ⟨U, hU, hmain⟩ := thm_FTXL_cont u (fun _ ↦ negEntropyKernel) hStrict hnt hr
  refine ⟨U, hU, fun y p hOrb hy0 ↦ ?_⟩
  obtain ⟨htend, hrate⟩ := hmain y p hOrb
    (by rwa [mirrorProfile_negEntropyKernel_eq_logitProfile])
  obtain ⟨C, hC_pos, hC⟩ := hrate (fun _ ↦ rfl)
  exact ⟨htend.congr fun t ↦ mirrorProfile_negEntropyKernel_eq_logitProfile (y t),
    C, hC_pos, fun t ht ↦ by
      simpa only [mirrorProfile_negEntropyKernel_eq_logitProfile] using hC t ht⟩

private lemma continuousFtxlConstFrictionOrbit_score_bound
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {aStar : ∀ i, A i}
    {r c M : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hdom : ∀ y' : ∀ i, A i → ℝ,
      (∀ i, ∀ β ≠ aStar i, M < y' i (aStar i) - y' i β) →
      ∀ i, ∀ β ≠ aStar i,
        c < payoffVector u i (mirrorProfile K y') (aStar i) -
          payoffVector u i (mirrorProfile K y') β)
    {y p : ℝ → ∀ i, A i → ℝ} (hOrb : IsContinuousFtxlConstFrictionOrbit u K r y p)
    (hy0 : ∀ i, ∀ β ≠ aStar i, y 0 i β - y 0 i (aStar i) < -M) :
    ∀ t ≥ 0, ∀ i, ∀ β ≠ aStar i,
      y t i β - y t i (aStar i) ≤
        (y 0 i β - y 0 i (aStar i)) - (c / r) * t -
          (c / r ^ 2) * Real.exp (-r * t) + c / r ^ 2 := by
  obtain ⟨hy_cont, hp_cont, hp0, hy_deriv, hp_deriv⟩ :=
    (isContinuousFtxlConstFrictionOrbit_iff _ _ _ _ _).mp hOrb
  have hode : ∀ T ≥ 0,
      (∀ s ∈ Set.Ioo 0 T, ∀ i, ∀ β ≠ aStar i, y s i β - y s i (aStar i) < -M) →
      ∀ i, ∀ β ≠ aStar i,
        y T i β - y T i (aStar i) ≤
          (y 0 i β - y 0 i (aStar i)) - (c / r) * T -
            (c / r ^ 2) * Real.exp (-r * T) + c / r ^ 2 := by
    intro T hT hstay i β hβ
    let z : ℝ → ℝ := fun s ↦ y s i β - y s i (aStar i)
    let v : ℝ → ℝ := fun s ↦ p s i β - p s i (aStar i)
    let d : ℝ → ℝ := fun s ↦
      payoffVector u i (mirrorProfile K (y s)) β -
        payoffVector u i (mirrorProfile K (y s)) (aStar i)
    exact constFriction_ode_le (z := z) (v := v) (d := d) hr
      (continuousOn_coord_sub hy_cont i β (aStar i))
      (continuousOn_coord_sub hp_cont i β (aStar i)) (by simp [v, hp0])
      (fun s hs ↦ by
        have hd := (hy_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        exact (hasDerivAt_coord hd i β).sub (hasDerivAt_coord hd i (aStar i)))
      (fun s hs ↦ ((hasDerivAt_coord (hp_deriv s hs.1) i β).sub
        (hasDerivAt_coord (hp_deriv s hs.1) i (aStar i))).congr_deriv (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, payoffField_apply, d, v]; ring))
      (fun s hs ↦ by
        have hgt := hdom (y s) (fun j γ hγ ↦ by linarith [hstay s hs j γ hγ]) i β hβ
        dsimp only [d]; linarith) T ⟨hT, le_rfl⟩
  have hforever := score_barrier_forever aStar hy_cont hy0 fun T hT hstay i β hβ ↦ by
    have hexp : -r * T + 1 ≤ Real.exp (-r * T) := Real.add_one_le_exp (-r * T)
    have hnonneg : 0 ≤ (c / r ^ 2) * (r * T + Real.exp (-r * T) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hrew : (c / r) * T + (c / r ^ 2) * Real.exp (-r * T) - c / r ^ 2 =
        (c / r ^ 2) * (r * T + Real.exp (-r * T) - 1) := by field_simp [hr.ne']
    linarith [hode T hT hstay i β hβ]
  exact fun t ht ↦ hode t ht (fun s hs ↦ hforever s hs.1.le)

/-- Continuous-time convergence of `(FTXL-D)` with constant friction $r > 0$ to a strict Nash
equilibrium `fun i ↦ .single (aStar i)` (`thm:ftxl-cont-const`), together with the exponential
rate bound $\exp(C - (c/r) t - (c/r^2) e^{-rt} + c/r^2)$ under logit best responses. -/
theorem thm_ftxl_cont_const [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u
      (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {r : ℝ} (hr : 0 < r) :
    ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (R := ℝ) (aStar i)),
      ∀ y p : ℝ → ∀ i, A i → ℝ,
        IsContinuousFtxlConstFrictionOrbit u K r y p →
        mirrorProfile K (y 0) ∈ U →
        Tendsto (fun t ↦ mirrorProfile K (y t)) atTop
          (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
        ((∀ i, K i = negEntropyKernel) →
          ∃ C > 0, ∀ t ≥ 0,
            profileDist (mirrorProfile K (y t))
              (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
              Real.exp (C - (eqDrift u aStar / r) * t -
                (eqDrift u aStar / r ^ 2) * Real.exp (-r * t) +
                eqDrift u aStar / r ^ 2)) := by
  have hc_pos : 0 < eqDrift u aStar := eqDrift_pos hStrict hnt
  have hc_lt : eqDrift u aStar < eqGap u aStar := by
    rw [eqDrift_def]; linarith [eqGap_pos hStrict hnt]
  obtain ⟨M, _, hdom⟩ := score_dom_of_strictNE u K hnt hc_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_score_diff_lt K aStar M
  refine ⟨{x | profileDist x (fun i ↦ Convexity.StdSimplex.single (aStar i)) < δ},
    profileDist_lt_mem_nhds _ hδ_pos, fun y p hOrb hy0U ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦
    (eqDrift u aStar / r) * t + (eqDrift u aStar / r ^ 2) * Real.exp (-r * t) -
      eqDrift u aStar / r ^ 2
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun t ↦ by
    have : 0 ≤ (eqDrift u aStar / r ^ 2) * Real.exp (-r * t) := by positivity
    simp only [φ, id]; linarith)
    ((tendsto_id.const_mul_atTop (div_pos hc_pos hr)).atTop_add
      (tendsto_const_nhds (x := -(eqDrift u aStar / r ^ 2))))
  have hscore := continuousFtxlConstFrictionOrbit_score_bound u K hr hc_pos hdom hOrb
    (hδ (y 0) hy0U)
  obtain ⟨htend, hrate⟩ := mirrorProfile_converge_and_logit_rate K aStar y φ hφ
    (fun t ht i β hβ ↦ by have h := hscore t ht i β hβ; simp only [φ]; linarith)
  refine ⟨htend, fun hK ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hrate hK
  exact ⟨C, hC_pos, fun t ht ↦ by convert hC t ht using 2; simp only [φ]; ring⟩

/-- General strict-Nash-equilibrium formulation of `thm_ftxl_cont_const` starting from an
arbitrary mixed strategy profile `xStar` satisfying `IsStrictMixedNashEquilibrium u xStar`. -/
theorem thm_ftxl_cont_const_of_strict [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {xStar : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hStrict : IsStrictMixedNashEquilibrium u xStar)
    (hnt : ∃ i, Nontrivial (A i)) {r : ℝ} (hr : 0 < r) :
    ∃ aStar : ∀ i, A i,
      xStar = (fun i ↦ Convexity.StdSimplex.single (aStar i)) ∧
      ∃ U ∈ 𝓝 xStar,
        ∀ y p : ℝ → ∀ i, A i → ℝ,
          IsContinuousFtxlConstFrictionOrbit u K r y p →
          mirrorProfile K (y 0) ∈ U →
          Tendsto (fun t ↦ mirrorProfile K (y t)) atTop (𝓝 xStar) ∧
          ((∀ i, K i = negEntropyKernel) →
            ∃ C > 0, ∀ t ≥ 0,
              profileDist (mirrorProfile K (y t)) xStar ≤
                Real.exp (C - (eqDrift u aStar / r) * t -
                  (eqDrift u aStar / r ^ 2) * Real.exp (-r * t) +
                  eqDrift u aStar / r ^ 2)) := by
  obtain ⟨aStar, rfl, _⟩ := hStrict.exists_pure
  exact ⟨aStar, rfl, thm_ftxl_cont_const u K hStrict hnt hr⟩

/-- Specialized logit formulation of `thm_ftxl_cont_const` directly in terms of
`logitProfile`. -/
theorem thm_ftxl_cont_const_logit [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u
      (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) {r : ℝ} (hr : 0 < r) :
    ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (R := ℝ) (aStar i)),
      ∀ y p : ℝ → ∀ i, A i → ℝ,
        IsContinuousFtxlConstFrictionOrbit u (fun _ ↦ negEntropyKernel) r y p →
        logitProfile (y 0) ∈ U →
        Tendsto (fun t ↦ logitProfile (y t)) atTop
          (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
        ∃ C > 0, ∀ t ≥ 0,
          profileDist (logitProfile (y t))
            (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
            Real.exp (C - (eqDrift u aStar / r) * t -
              (eqDrift u aStar / r ^ 2) * Real.exp (-r * t) +
              eqDrift u aStar / r ^ 2) := by
  obtain ⟨U, hU, hmain⟩ := thm_ftxl_cont_const u (fun _ ↦ negEntropyKernel) hStrict hnt hr
  refine ⟨U, hU, fun y p hOrb hy0 ↦ ?_⟩
  obtain ⟨htend, hrate⟩ := hmain y p hOrb
    (by rwa [mirrorProfile_negEntropyKernel_eq_logitProfile])
  obtain ⟨C, hC_pos, hC⟩ := hrate (fun _ ↦ rfl)
  exact ⟨htend.congr fun t ↦ mirrorProfile_negEntropyKernel_eq_logitProfile (y t),
    C, hC_pos, fun t ht ↦ by
      simpa only [mirrorProfile_negEntropyKernel_eq_logitProfile] using hC t ht⟩

end MainTheorems

end

end Papers.arxiv_2412_20365
