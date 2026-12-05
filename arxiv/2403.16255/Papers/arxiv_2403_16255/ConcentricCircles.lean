module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Papers.arxiv_2403_16255.NevanlinnaAndBlaschke

import PaperLib.Analysis.Complex.InnerFunction.Radial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2403_16255.InnerOuterFactorization

/-!
# Phase Retrieval on Two Concentric Circles and Finite Blaschke Parametrization

Parametrization of holomorphic functions on the open unit disc having equal modulus on an interior
concentric circle $r\mathbb{T}$ ($0 < r < 1$) via scaled finite Blaschke products, and phase
retrieval up to a unimodular constant on $\mathbb{T} \cup r\mathbb{T}$ for $H^1(\mathbb{D})$ and
the Nevanlinna class $\mathcal{N}(\mathbb{D})$, formalizing results from Subsection 2.2 of
I. Chalendar and J. R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.16255».exists_blaschkeProduct_param_on_closedBall`: holomorphic functions
  `f, g` on `Metric.ball (0 : ℂ) 1` with `‖f z‖ = ‖g z‖` on `Metric.sphere (0 : ℂ) r`
  (`0 < r < 1`) admit finite Blaschke products $B_1, B_2$ satisfying
  $B_1(z / r) f(z) = B_2(z / r) g(z)$ on `Metric.closedBall (0 : ℂ) r` and away from exterior
  poles on `Metric.ball (0 : ℂ) 1`.
- `Papers.«arxiv-2403.16255».eq_circle_mul_of_eqOn_norm_circle_diskHardyOne`: functions
  `f, g : Complex.DiskHardySpace 1` with equal boundary modulus almost everywhere on $\mathbb{T}$
  and equal modulus on `Metric.sphere (0 : ℂ) r` (`0 < r < 1`) satisfy `f z = (c : ℂ) * g z` on
  `Metric.ball (0 : ℂ) 1` for some `c : Circle`.
- `Papers.«arxiv-2403.16255».eq_circle_smul_of_eqOn_norm_circle_diskHardyOne`: space-equality form
  `f = (c : ℂ) • g` in `Complex.DiskHardySpace 1` of phase retrieval on
  $\mathbb{T} \cup r\mathbb{T}$.
- `Papers.«arxiv-2403.16255».eq_circle_mul_of_eqOn_norm_circle_nevanlinna`: Nevanlinna-class
  extension of phase retrieval on $\mathbb{T} \cup r\mathbb{T}$.

## Source correspondence

- Theorem 2.6 (`\label{thm:twoircles}`, `phase_mar27.tex`, lines 320–346) and its Nevanlinna-class
  extension (lines 348–349): `eq_circle_mul_of_eqOn_norm_circle_diskHardyOne`,
  `eq_circle_smul_of_eqOn_norm_circle_diskHardyOne`, and
  `eq_circle_mul_of_eqOn_norm_circle_nevanlinna`.
- Theorem 2.12 (`\label{thm:paramrt}`, `phase_mar27.tex`, lines 475–492):
  `exists_blaschkeProduct_param_on_closedBall`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2403_16255

/-! ### Circle-Sequence, Multiset, and Analytic Product Helpers -/

section SharedHelpers

private lemma sphere_subset_ball_of_lt_one {r : ℝ} (hr : r < 1) :
    sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ by
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr

private lemma mul_mem_ball_one {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / r)) :
    (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.le]
  simpa [mul_inv_cancel₀ hr.ne'] using
    (mul_lt_mul_iff_of_pos_left hr).mpr (mem_ball_zero_iff.mp hw : ‖w‖ < 1 / r)

private lemma conj_eq_inv_of_mem_sphere_one {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    starRingEnd ℂ ξ = ξ⁻¹ := by
  have h1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1; exact zero_ne_one h1
  apply mul_left_cancel₀ hne; rw [mul_conj', h1, mul_inv_cancel₀ hne]; norm_num

private lemma norm_sq_ofReal_eq_mul_conj (z : ℂ) :
    (((‖z‖ : ℝ) : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]

private lemma infinite_ball_zero_one : (ball (0 : ℂ) 1).Infinite := by
  refine (infinite_range_of_injective (f := fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ))
    fun _ _ hmn ↦ Nat.cast_injective (add_right_cancel (inv_injective (ofReal_injective hmn)))
    ).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma exp_ofReal_mul_I_eq_iff_of_lt_two_pi {x y : ℝ}
    (hx0 : 0 ≤ x) (hx : x < 2 * Real.pi) (hy0 : 0 ≤ y) (hy : y < 2 * Real.pi) :
    exp ((x : ℂ) * I) = exp ((y : ℂ) * I) ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.mp h; have him := congrArg Complex.im hj
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_im, I_re, intCast_im, intCast_re, re_ofNat,
    im_ofNat, add_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
  have hj0 : j = 0 := by
    rcases lt_trichotomy j 0 with hjneg | rfl | hjpos
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hjneg
      nlinarith [Real.pi_pos]
    · rfl
    · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
      nlinarith [Real.pi_pos]
  subst hj0; simpa using him

private def circleRotSeq (w₀ : ℂ) (n : ℕ) : ℂ :=
  w₀ * exp (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)

private lemma norm_circleRotSeq (w₀ : ℂ) (n : ℕ) : ‖circleRotSeq w₀ n‖ = ‖w₀‖ := by
  dsimp [circleRotSeq]; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

private lemma inv_nat_add_one_lt_two_pi (k : ℕ) : ((k : ℝ) + 1)⁻¹ < 2 * Real.pi := by
  have : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith [Real.two_le_pi]

private lemma circleRotSeq_injective {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    Function.Injective (circleRotSeq w₀) := fun _ _ hmn ↦
  Nat.cast_injective (add_right_cancel (inv_injective
    ((exp_ofReal_mul_I_eq_iff_of_lt_two_pi (by positivity) (inv_nat_add_one_lt_two_pi _)
      (by positivity) (inv_nat_add_one_lt_two_pi _)).mp (mul_left_cancel₀ hw₀ hmn))))

private lemma circleRotSeq_ne {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (n : ℕ) :
    circleRotSeq w₀ n ≠ w₀ := fun h ↦
  absurd ((exp_ofReal_mul_I_eq_iff_of_lt_two_pi (by positivity) (inv_nat_add_one_lt_two_pi n)
    le_rfl (by positivity)).mp
    (by simpa using mul_left_cancel₀ hw₀ (h.trans (mul_one w₀).symm))).symm (by positivity)

private lemma tendsto_circleRotSeq (w₀ : ℂ) : Tendsto (circleRotSeq w₀) atTop (𝓝 w₀) := by
  unfold circleRotSeq
  have harg : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 0) := by
    simpa [one_div] using
      (continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
  simpa [one_div] using
    (tendsto_const_nhds (x := w₀)).mul (continuous_exp.continuousAt.tendsto.comp harg)

private lemma norm_multiset_prod_map {α : Type*} (A : Multiset α) (f : α → ℂ) :
    ‖(A.map f).prod‖ = (A.map fun a ↦ ‖f a‖).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma analyticAt_multiset_prod (A : Multiset ℂ) (p : ℂ → ℂ → ℂ) (w : ℂ)
    (hp : ∀ a ∈ A, AnalyticAt ℂ (p a) w) :
    AnalyticAt ℂ (fun z : ℂ ↦ (A.map fun a ↦ p a z).prod) w := by
  induction A using Multiset.induction_on with
  | empty => simp [analyticAt_const]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hp a (Multiset.mem_cons_self a s)).mul
      (ih fun b hb ↦ hp b (Multiset.mem_cons_of_mem hb))

private lemma exists_one_lt_ball_subset_open_of_closedBall {U : Set ℂ} (hU : IsOpen U)
    (hcl : closedBall (0 : ℂ) 1 ⊆ U) : ∃ R : ℝ, 1 < R ∧ ball (0 : ℂ) R ⊆ U := by
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU hcl
  refine ⟨1 + δ / 2, by linarith, fun z hz ↦ hδ_sub ?_⟩
  rcases le_or_gt ‖z‖ 1 with hle | hgt
  · exact self_subset_thickening hδ _ (mem_closedBall_zero_iff.mpr hle)
  · have hpos : 0 < ‖z‖ := zero_lt_one.trans hgt
    have hne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    refine mem_thickening_iff.mpr ⟨z / (‖z‖ : ℂ), by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hpos.le,
        div_self hpos.ne'], ?_⟩
    rw [dist_eq_norm, show z - z / (‖z‖ : ℂ) = ((‖z‖ - 1 : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) by
        push_cast; field_simp [hne], norm_mul, norm_real, Real.norm_of_nonneg (by linarith),
      norm_div, Complex.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
    linarith [mem_ball_zero_iff.mp hz]

private lemma analyticOrderAt_id_sub_self (w : ℂ) :
    analyticOrderAt (fun z : ℂ ↦ z - w) w = 1 := by
  rw [show (fun z : ℂ ↦ z - w) = fun z ↦ (z - w) ^ 1 • (1 : ℂ) from
    _root_.funext fun _ ↦ by simp]
  exact ((analyticAt_id.sub (analyticAt_const (v := w))).pow 1 |>.smul
    (analyticAt_const (v := (1 : ℂ)))).analyticOrderAt_eq_natCast.mpr
    ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩

end SharedHelpers

/-! ### Finite Blaschke Parametrization on $r\mathbb{T}$ -/

section BlaschkeParametrization

private lemma exists_analyticOnNhd_eq_prod_sub_mul {U : Set ℂ} (hU : IsOpen U)
    (A : Multiset ℂ) (hAU : ∀ a ∈ A, a ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hvan : ∀ w ∈ U, (A.count w : ℕ∞) ≤ analyticOrderAt f w) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z : ℂ, f z = (A.map fun a ↦ z - a).prod * g z := by
  classical
  induction A using Multiset.induction_on generalizing f with
  | empty => exact ⟨f, hf, fun _ ↦ by simp⟩
  | cons a s ih =>
    have haU : a ∈ U := hAU a (Multiset.mem_cons_self a s)
    have hfa : f a = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf a haU)).mp
        ((Nat.cast_le.mpr (by rw [Multiset.count_cons_self]; omega)).trans
          (hvan a haU)) 0 zero_lt_one
    have hf₁ : AnalyticOnNhd ℂ (dslope f a) U :=
      ((differentiableOn_dslope (hU.mem_nhds haU)).mpr hf.differentiableOn).analyticOnNhd hU
    have hfac : ∀ z : ℂ, f z = (z - a) * dslope f a z := fun z ↦ by
      have h := sub_smul_dslope f a z; rw [smul_eq_mul, hfa, sub_zero] at h; exact h.symm
    obtain ⟨g, hg, hg_eq⟩ := ih (fun b hb ↦ hAU b (Multiset.mem_cons_of_mem hb)) hf₁ fun w hw ↦ by
      have hord := hvan w hw
      have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
      rw [(_root_.funext hfac : f = (fun z ↦ z - a) * dslope f a),
        analyticOrderAt_mul hlin (hf₁ w hw)] at hord
      by_cases hwa : w = a
      · subst hwa; rw [analyticOrderAt_id_sub_self w, Multiset.count_cons_self, Nat.cast_add,
          Nat.cast_one, add_comm] at hord
        exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top 1)).mp hord
      · rw [(hlin.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr hwa), zero_add,
          Multiset.count_cons_of_ne hwa] at hord; exact hord
    exact ⟨g, hg, fun z ↦ by rw [hfac z, hg_eq z, Multiset.map_cons, Multiset.prod_cons]; ring⟩

private lemma analyticOrderAt_prod_sub (A : Multiset ℂ) (w : ℂ) :
    analyticOrderAt (fun z : ℂ ↦ (A.map fun a ↦ z - a).prod) w = (A.count w : ℕ∞) := by
  classical
  induction A using Multiset.induction_on with
  | empty => simp [(analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
  | cons a s ih =>
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) w := analyticAt_id.sub analyticAt_const
    rw [show (fun z : ℂ ↦ ((a ::ₘ s).map fun b ↦ z - b).prod) =
        ((fun z : ℂ ↦ z - a) * fun z : ℂ ↦ (s.map fun b ↦ z - b).prod) from
      _root_.funext fun _ ↦ by simp, analyticOrderAt_mul hlin
        (analyticAt_multiset_prod s (fun b z ↦ z - b) w
          fun _ _ ↦ analyticAt_id.sub analyticAt_const), ih]
    by_cases hwa : w = a
    · subst hwa; rw [analyticOrderAt_id_sub_self w, Multiset.count_cons_self, Nat.cast_add,
        Nat.cast_one, add_comm]
    · rw [(hlin.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr hwa), zero_add,
        Multiset.count_cons_of_ne hwa]

private lemma analyticOrderAt_blaschkeProduct_ge {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (A.count w : ℕ∞) ≤ analyticOrderAt (blaschkeProduct 1 A) w := by
  have hfac : blaschkeProduct 1 A = (fun z : ℂ ↦ (A.map fun a ↦ z - a).prod) *
      (fun z : ℂ ↦ (A.map fun a ↦ (1 - starRingEnd ℂ a * z)⁻¹).prod) := _root_.funext fun z ↦ by
    simp only [blaschkeProduct_def, Circle.coe_one, one_mul, blaschkeFactor_def, div_eq_mul_inv,
      Pi.mul_apply]
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [ih fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)]; ring
  rw [← analyticOrderAt_prod_sub A w, hfac, analyticOrderAt_mul
    (analyticAt_multiset_prod A (fun a z ↦ z - a) w fun _ _ ↦ analyticAt_id.sub analyticAt_const)
    (analyticAt_multiset_prod A (fun a z ↦ (1 - starRingEnd ℂ a * z)⁻¹) w fun a ha ↦
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
        (one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha (ball_subset_closedBall hw)))]
  exact le_self_add

private lemma quotient_ne_zero_of_order_eq {f g : ℂ → ℂ} {A : Multiset ℂ} {w : ℂ}
    (hg : AnalyticAt ℂ g w) (hfac : ∀ z : ℂ, f z = (A.map fun a ↦ z - a).prod * g z)
    (hord : (A.count w : ℕ∞) = analyticOrderAt f w) : g w ≠ 0 := fun hgw ↦ by
  have hsum : (A.count w : ℕ∞) = (A.count w : ℕ∞) + analyticOrderAt g w := by
    calc (A.count w : ℕ∞) = analyticOrderAt f w := hord
      _ = analyticOrderAt ((fun z : ℂ ↦ (A.map fun a ↦ z - a).prod) * g) w := by
        rw [(_root_.funext hfac : f = (fun z : ℂ ↦ (A.map fun a ↦ z - a).prod) * g)]
      _ = (A.count w : ℕ∞) + analyticOrderAt g w := by
        rw [analyticOrderAt_mul (analyticAt_multiset_prod A (fun a z ↦ z - a) w fun _ _ ↦
          analyticAt_id.sub analyticAt_const) hg, analyticOrderAt_prod_sub]
  have hg_ne := mt (AnalyticAt.analyticOrderAt_eq_zero hg).mp (not_not.mpr hgw)
  have hg_ntop : analyticOrderAt g w ≠ ⊤ := fun htop ↦ by
    rw [htop, add_top] at hsum; exact ENat.natCast_ne_top _ hsum
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hg_ntop
  rw [← hk] at hsum hg_ne; norm_cast at hsum hg_ne; omega

private lemma divisorMultisetOnClosedBall {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hf_ord : ∀ w ∈ ball (0 : ℂ) R, analyticOrderAt f w ≠ ⊤) :
    ∃ A : Multiset ℂ, ∀ w ∈ closedBall (0 : ℂ) 1, (A.count w : ℕ∞) = analyticOrderAt f w := by
  let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) 1)
  let S : Finset ℂ := (D.finiteSupport (isCompact_closedBall 0 1)).toFinset
  refine ⟨S.val.bind fun a ↦ Multiset.replicate (D a).toNat a, fun w hw ↦ ?_⟩
  have hcount : (S.val.bind fun a ↦ Multiset.replicate (D a).toNat a).count w = (D w).toNat := by
    rw [Multiset.count_bind]
    change ∑ b ∈ S, Multiset.count w (Multiset.replicate (D b).toNat b) = (D w).toNat
    by_cases hwS : w ∈ S
    · rw [Finset.sum_eq_single w (fun b _ hbw ↦ Multiset.count_eq_zero.mpr fun hm ↦
        hbw (Multiset.eq_of_mem_replicate hm).symm) (fun hnot ↦ absurd hwS hnot),
        Multiset.count_replicate_self]
    · have hDw0 : D w = 0 := by
        by_contra hne
        exact hwS ((D.finiteSupport (isCompact_closedBall 0 1)).mem_toFinset.mpr hne)
      rw [hDw0, Int.toNat_zero]; exact Finset.sum_eq_zero fun b hbS ↦
        Multiset.count_eq_zero.mpr fun hm ↦ hwS (Multiset.eq_of_mem_replicate hm ▸ hbS)
  rw [hcount, MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono (closedBall_subset_ball hR))
    hw, ← ENat.natCast_toNat (hf_ord w (closedBall_subset_ball hR hw))]; simp

private lemma analyticOrderAt_le_of_norm_eqOn_sphere {f g : ℂ → ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ sphere (0 : ℂ) 1) (hf : AnalyticAt ℂ f w₀) (hg : AnalyticAt ℂ g w₀)
    (hg_ne : analyticOrderAt g w₀ ≠ ⊤) (hnorm : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ = ‖g w‖) :
    analyticOrderAt g w₀ ≤ analyticOrderAt f w₀ := by
  by_cases hf_top : analyticOrderAt f w₀ = ⊤
  · rw [hf_top]; exact le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hf_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hg_ne
  rw [← hk, ← hm]; norm_cast; by_contra hlt; push Not at hlt
  obtain ⟨f₁, hf₁_an, hf₁_ne, hf_eq⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  obtain ⟨g₁, hg₁_an, hg₁_ne, hg_eq⟩ := hg.analyticOrderAt_eq_natCast.mp hm.symm
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw₀; exact zero_ne_one hw₀
  have hw_lim := tendsto_circleRotSeq w₀
  have hev_rel : ∀ᶠ n in atTop, ‖f₁ (circleRotSeq w₀ n)‖ =
      ‖circleRotSeq w₀ n - w₀‖ ^ (m - k) * ‖g₁ (circleRotSeq w₀ n)‖ := by
    filter_upwards [hw_lim.eventually hf_eq, hw_lim.eventually hg_eq] with n hfn hgn
    have hmod := hnorm (circleRotSeq w₀ n)
      (by rw [mem_sphere_zero_iff_norm, norm_circleRotSeq, mem_sphere_zero_iff_norm.mp hw₀])
    simp only [smul_eq_mul] at hfn hgn
    rw [hfn, hgn, norm_mul, norm_mul, norm_pow, norm_pow,
      show ‖circleRotSeq w₀ n - w₀‖ ^ m = ‖circleRotSeq w₀ n - w₀‖ ^ k *
        ‖circleRotSeq w₀ n - w₀‖ ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le hlt.le],
      mul_assoc] at hmod
    exact mul_left_cancel₀ (pow_ne_zero k
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (circleRotSeq_ne hw₀_ne n)))) hmod
  have hlim0 : Tendsto
      (fun n ↦ ‖circleRotSeq w₀ n - w₀‖ ^ (m - k) * ‖g₁ (circleRotSeq w₀ n)‖)
      atTop (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
      (((hw_lim.sub (tendsto_const_nhds (x := w₀))).norm).pow (m - k)).mul
        (hg₁_an.continuousAt.tendsto.comp hw_lim).norm
  exact hf₁_ne (norm_eq_zero.mp (tendsto_nhds_unique
    (hf₁_an.continuousAt.tendsto.comp hw_lim).norm
    (hlim0.congr' (hev_rel.mono fun _ h ↦ h.symm))))

private def blaschkeNumScaled (u : Circle) (A : Multiset ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (u : ℂ) * (A.map fun a ↦ z / (r : ℂ) - a).prod

private def blaschkeDenScaled (A : Multiset ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (A.map fun a ↦ 1 - starRingEnd ℂ a * (z / (r : ℂ))).prod

private lemma analyticOnNhd_blaschkeNumScaled (u : Circle) (A : Multiset ℂ) {r : ℝ}
    (hr : (r : ℂ) ≠ 0) : AnalyticOnNhd ℂ (blaschkeNumScaled u A r) univ := fun z _ ↦
  (analyticAt_const (v := (u : ℂ))).mul (analyticAt_multiset_prod A (fun a w ↦ w / (r : ℂ) - a) z
    fun _ _ ↦ (analyticAt_id.div analyticAt_const hr).sub analyticAt_const)

private lemma analyticOnNhd_blaschkeDenScaled (A : Multiset ℂ) {r : ℝ} (hr : (r : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (blaschkeDenScaled A r) univ := fun z _ ↦
  analyticAt_multiset_prod A (fun a w ↦ 1 - starRingEnd ℂ a * (w / (r : ℂ))) z
    fun _ _ ↦ analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.div analyticAt_const hr))

private lemma blaschkeDenScaled_ne_zero {A : Multiset ℂ} {r : ℝ} {z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * (z / (r : ℂ)) ≠ 1) : blaschkeDenScaled A r z ≠ 0 :=
  Multiset.prod_ne_zero fun h0 ↦ by
    rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩; exact hden a ha (sub_eq_zero.mp ha0).symm

private lemma blaschkeProduct_mul_denScaled (u : Circle) (A : Multiset ℂ) (r : ℝ) {z : ℂ}
    (hden : ∀ a ∈ A, starRingEnd ℂ a * (z / (r : ℂ)) ≠ 1) :
    blaschkeProduct u A (z / (r : ℂ)) * blaschkeDenScaled A r z = blaschkeNumScaled u A r z := by
  dsimp [blaschkeNumScaled, blaschkeDenScaled]; rw [blaschkeProduct_def, mul_assoc]; congr 1
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_mul_mul_comm, blaschkeFactor_def, div_mul_cancel₀ _
      (sub_ne_zero.mpr (Ne.symm (hden a (Multiset.mem_cons_self a s)))),
      ih fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb)]

private lemma exists_blaschkePoly_param_on_ball {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hnorm : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ = ‖g z‖) :
    ∃ (u₁ u₂ : Circle) (A₁ A₂ : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A₁ ∧ IsUnitDiscBlaschkeZeros A₂ ∧
      (∀ z ∈ closedBall (0 : ℂ) r,
        blaschkeProduct u₁ A₁ (z / (r : ℂ)) * f z =
          blaschkeProduct u₂ A₂ (z / (r : ℂ)) * g z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, blaschkeNumScaled u₁ A₁ r z * blaschkeDenScaled A₂ r z * f z =
        blaschkeNumScaled u₂ A₂ r z * blaschkeDenScaled A₁ r z * g z) := by
  classical
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  by_cases hg0 : ∀ z ∈ ball (0 : ℂ) 1, g z = 0
  · have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    have hf0 : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 := fun z hz ↦
      hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected hrb
        (by by_contra hnot
            rcases (hf (r : ℂ) hrb).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
            · exact hnot h0
            · obtain ⟨N, hN⟩ := eventually_atTop.mp
                ((tendsto_circleRotSeq (r : ℂ)).eventually (eventually_nhdsWithin_iff.mp hne))
              have hs : circleRotSeq (r : ℂ) N ∈ sphere (0 : ℂ) r := by
                rw [mem_sphere_zero_iff_norm, norm_circleRotSeq, Complex.norm_of_nonneg hr.1.le]
              exact hN N le_rfl (circleRotSeq_ne hr_ne N) (norm_eq_zero.mp (by
                rw [hnorm _ hs, hg0 _ (sphere_subset_ball_of_lt_one hr.2 hs), norm_zero]))) hz
    exact ⟨1, 1, 0, 0, isUnitDiscBlaschkeZeros_zero, isUnitDiscBlaschkeZeros_zero,
      fun z hz ↦ by simp [hf0 z (closedBall_subset_ball hr.2 hz),
        hg0 z (closedBall_subset_ball hr.2 hz)], fun z hz ↦ by simp [hf0 z hz, hg0 z hz]⟩
  · push Not at hg0; obtain ⟨z_ne, hz_ball, hz_g⟩ := hg0
    let R₀ : ℝ := 1 / r; have hR₀ : 1 < R₀ := one_lt_one_div hr.1 hr.2
    let fr : ℂ → ℂ := fun w ↦ f ((r : ℂ) * w); let gr : ℂ → ℂ := fun w ↦ g ((r : ℂ) * w)
    have hsc : ∀ {φ : ℂ → ℂ}, AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) →
        AnalyticOnNhd ℂ (fun w ↦ φ ((r : ℂ) * w)) (ball (0 : ℂ) R₀) := fun hφ w hw ↦
      (hφ _ (mul_mem_ball_one hr.1 hw)).comp ((analyticAt_const (v := (r : ℂ))).mul analyticAt_id)
    have hgr_ord : ∀ w ∈ ball (0 : ℂ) R₀, analyticOrderAt gr w ≠ ⊤ := fun w hw ht ↦ hz_g (by
      have h := (hsc hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) R₀).isPreconnected hw (analyticOrderAt_eq_top.mp ht)
        (show z_ne / (r : ℂ) ∈ ball (0 : ℂ) R₀ by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr.1.le]
          exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hz_ball) hr.1)
      dsimp [gr] at h; rwa [mul_div_cancel₀ _ hr_ne] at h)
    have hnormr : ∀ w ∈ sphere (0 : ℂ) 1, ‖fr w‖ = ‖gr w‖ := fun w hw ↦ hnorm _ (by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_of_nonneg hr.1.le,
        mem_sphere_zero_iff_norm.mp hw, mul_one])
    obtain ⟨A_all, hA_cnt⟩ := divisorMultisetOnClosedBall hR₀ (hsc hg) hgr_ord
    let A_sph := A_all.filter (fun w ↦ w ∈ sphere (0 : ℂ) 1)
    let A₁ := A_all.filter (fun w ↦ w ∈ ball (0 : ℂ) 1)
    have hA₁_z : IsUnitDiscBlaschkeZeros A₁ := fun _ ha ↦
      mem_ball_zero_iff.mp (Multiset.mem_filter.mp ha).2
    have hvan_g : ∀ w ∈ ball (0 : ℂ) R₀, (A_sph.count w : ℕ∞) ≤ analyticOrderAt gr w :=
      fun w _ ↦ by
        by_cases hs : w ∈ sphere (0 : ℂ) 1
        · dsimp [A_sph]
          rw [Multiset.count_filter_of_pos hs, hA_cnt w (sphere_subset_closedBall hs)]
        · dsimp [A_sph]; rw [Multiset.count_filter_of_neg hs]; simp
    obtain ⟨f₀, hf₀_an, hfr_fac⟩ := exists_analyticOnNhd_eq_prod_sub_mul isOpen_ball A_sph
      (fun _ ha ↦
        closedBall_subset_ball hR₀ (sphere_subset_closedBall (Multiset.mem_filter.mp ha).2))
      (hsc hf) fun w hw ↦ by
        by_cases hs : w ∈ sphere (0 : ℂ) 1
        · exact (hvan_g w hw).trans (analyticOrderAt_le_of_norm_eqOn_sphere hs
            (hsc hf w hw) (hsc hg w hw) (hgr_ord w hw) hnormr)
        · dsimp [A_sph]; rw [Multiset.count_filter_of_neg hs]; simp
    obtain ⟨g₀, hg₀_an, hgr_fac⟩ := exists_analyticOnNhd_eq_prod_sub_mul isOpen_ball A_sph
      (fun _ ha ↦
        closedBall_subset_ball hR₀ (sphere_subset_closedBall (Multiset.mem_filter.mp ha).2))
      (hsc hg) hvan_g
    have hord_g₀ : ∀ w ∈ ball (0 : ℂ) 1, (A₁.count w : ℕ∞) = analyticOrderAt g₀ w :=
      fun w hw ↦ by
        have ho : analyticOrderAt gr w = 0 + analyticOrderAt g₀ w := by
          rw [(_root_.funext hgr_fac : gr = (fun z ↦ (A_sph.map fun a ↦ z - a).prod) * g₀),
            analyticOrderAt_mul (analyticAt_multiset_prod A_sph (fun a z ↦ z - a) w
              fun _ _ ↦ analyticAt_id.sub analyticAt_const)
              (hg₀_an w (closedBall_subset_ball hR₀ (ball_subset_closedBall hw))),
            ((analyticAt_multiset_prod A_sph (fun a z ↦ z - a) w
              fun _ _ ↦ analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero).mpr
              (Multiset.prod_ne_zero fun h0 ↦ by
                rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
                have h1 := mem_sphere_zero_iff_norm.mp (Multiset.mem_filter.mp ha).2
                rw [← sub_eq_zero.mp ha0] at h1; exact (mem_ball_zero_iff.mp hw).ne h1)]
        rw [zero_add, ← hA_cnt w (ball_subset_closedBall hw)] at ho
        dsimp [A₁]; rw [Multiset.count_filter_of_pos hw, ho]
    obtain ⟨R₁, hR₁, hR₁_sub⟩ := exists_one_lt_ball_subset_open_of_closedBall
      (isOpen_ball.inter (isOpen_setOf_conj_mul_ne_one A₁)) fun z hz ↦
        ⟨closedBall_subset_ball hR₀ hz, closedBall_subset_setOf_conj_mul_ne_one hA₁_z hz⟩
    have hR₁_le : R₁ ≤ R₀ := le_of_not_gt fun hgt ↦ by
      have h1 := (hR₁_sub (by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]; exact hgt :
        ((R₀ : ℝ) : ℂ) ∈ ball (0 : ℂ) R₁)).1
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)] at h1; exact lt_irrefl R₀ h1
    obtain ⟨H₁, hH₁_an, hBf_fac⟩ := exists_analyticOnNhd_eq_prod_sub_mul isOpen_ball A₁
      (fun _ ha ↦ ball_subset_ball hR₁.le (mem_ball_zero_iff.mpr (hA₁_z _ ha)))
      (fun w hw ↦ (analyticOnNhd_blaschkeProduct 1 A₁ w (hR₁_sub hw).2).mul
        (hf₀_an w (hR₁_sub hw).1)) fun w hw ↦ by
        by_cases hb : w ∈ ball (0 : ℂ) 1
        · change (A₁.count w : ℕ∞) ≤ analyticOrderAt (blaschkeProduct 1 A₁ * f₀) w
          rw [analyticOrderAt_mul (analyticOnNhd_blaschkeProduct 1 A₁ w (hR₁_sub hw).2)
            (hf₀_an w (hR₁_sub hw).1)]
          exact (analyticOrderAt_blaschkeProduct_ge hA₁_z hb).trans le_self_add
        · rw [Multiset.count_eq_zero.mpr fun hm ↦ hb (mem_ball_zero_iff.mpr (hA₁_z w hm))]; simp
    obtain ⟨H₂, hH₂_an, hg₀_fac⟩ := exists_analyticOnNhd_eq_prod_sub_mul isOpen_ball A₁
      (fun _ ha ↦ ball_subset_ball hR₁.le (mem_ball_zero_iff.mpr (hA₁_z _ ha)))
      (hg₀_an.mono (ball_subset_ball hR₁_le)) fun w _ ↦ by
        by_cases hb : w ∈ ball (0 : ℂ) 1
        · rw [hord_g₀ w hb]
        · rw [Multiset.count_eq_zero.mpr fun hm ↦ hb (mem_ball_zero_iff.mpr (hA₁_z w hm))]; simp
    have hH₂_ne : ∀ w ∈ closedBall (0 : ℂ) 1, H₂ w ≠ 0 := fun w hw ↦ by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq1
      · exact quotient_ne_zero_of_order_eq (hH₂_an w (closedBall_subset_ball hR₁ hw)) hg₀_fac
          (hord_g₀ w (mem_ball_zero_iff.mpr hlt))
      · exact fun hH ↦ quotient_ne_zero_of_order_eq
          (hg₀_an w (closedBall_subset_ball hR₀ hw)) hgr_fac
          (by dsimp [A_sph]; rw [Multiset.count_filter_of_pos (mem_sphere_zero_iff_norm.mpr heq1),
            hA_cnt w hw]) (by rw [hg₀_fac w, hH, mul_zero])
    let h : ℂ → ℂ := fun w ↦ H₁ w / H₂ w
    have hh_an : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) 1) := fun w hw ↦
      (hH₁_an w (closedBall_subset_ball hR₁ hw)).div
        (hH₂_an w (closedBall_subset_ball hR₁ hw)) (hH₂_ne w hw)
    have hh_sph : ∀ w ∈ sphere (0 : ℂ) 1, ‖h w‖ = 1 := by
      have hnz : ∀ w ∈ sphere (0 : ℂ) 1, (A_sph.map fun a ↦ w - a).prod ≠ 0 → ‖h w‖ = 1 :=
        fun w hw hPw ↦ by
          have hQw : (A₁.map fun a ↦ w - a).prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
            rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
            exact (sub_eq_zero.mp ha0 ▸ hA₁_z a ha).ne (mem_sphere_zero_iff_norm.mp hw)
          have hm := hnormr w hw; dsimp [fr, gr] at hm
          rw [hfr_fac w, hgr_fac w, norm_mul, norm_mul] at hm
          have hQH : ‖(A₁.map fun a ↦ w - a).prod‖ * ‖H₁ w‖ =
              ‖(A₁.map fun a ↦ w - a).prod‖ * ‖H₂ w‖ := by
            rw [← norm_mul, ← hBf_fac w, Pi.mul_apply, norm_mul,
              norm_blaschkeProduct_eq_one 1 hA₁_z hw, one_mul,
              mul_left_cancel₀ (norm_ne_zero_iff.mpr hPw) hm, hg₀_fac w, norm_mul]
          dsimp [h]; rw [norm_div, mul_left_cancel₀ (norm_ne_zero_iff.mpr hQw) hQH,
            div_self (norm_ne_zero_iff.mpr (hH₂_ne w (sphere_subset_closedBall hw)))]
      intro w hw; by_cases hPw : (A_sph.map fun a ↦ w - a).prod ≠ 0
      · exact hnz w hw hPw
      · push Not at hPw
        rcases (A_sph.toFinset.finite_toSet.preimage
          (circleRotSeq_injective (w₀ := w) fun h0 ↦ by
            rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw; exact zero_ne_one hw).injOn
          ).bddAbove with ⟨N, hN⟩
        have hev_nz : ∀ᶠ n in atTop, (A_sph.map fun a ↦ circleRotSeq w n - a).prod ≠ 0 :=
          eventually_atTop.mpr ⟨N + 1, fun n hn h0 ↦ Nat.not_succ_le_self N ((hN (by
            rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨a, ha, ha0⟩
            rw [sub_eq_zero] at ha0; subst ha0
            exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ha))).trans' hn)⟩
        exact tendsto_nhds_unique
          (((hh_an w (sphere_subset_closedBall hw)).continuousAt.tendsto.comp
            (tendsto_circleRotSeq w)).norm)
          (tendsto_const_nhds.congr' (hev_nz.mono fun n hn ↦
            (hnz _ (by rw [mem_sphere_zero_iff_norm, norm_circleRotSeq,
              mem_sphere_zero_iff_norm.mp hw]) hn).symm))
    obtain ⟨u₂, A₂, hA₂_z, hh_eq⟩ :=
      exists_blaschkeProduct_eq_of_analyticOnNhd_closedBall_of_norm_eq_one hh_an hh_sph
    have hcl : ∀ z ∈ closedBall (0 : ℂ) r, blaschkeProduct 1 A₁ (z / (r : ℂ)) * f z =
        blaschkeProduct u₂ A₂ (z / (r : ℂ)) * g z := fun z hz ↦ by
      have hw : z / (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hr.1.le]
        exact (div_le_one hr.1).mpr (mem_closedBall_zero_iff.mp hz)
      have h1 : blaschkeProduct 1 A₁ (z / (r : ℂ)) * fr (z / (r : ℂ)) =
          blaschkeProduct u₂ A₂ (z / (r : ℂ)) * gr (z / (r : ℂ)) := by
        have hBf : blaschkeProduct 1 A₁ (z / (r : ℂ)) * f₀ (z / (r : ℂ)) =
            (A₁.map fun a ↦ z / (r : ℂ) - a).prod * H₁ (z / (r : ℂ)) := hBf_fac (z / (r : ℂ))
        have hHg : blaschkeProduct u₂ A₂ (z / (r : ℂ)) * g₀ (z / (r : ℂ)) =
            (A₁.map fun a ↦ z / (r : ℂ) - a).prod * H₁ (z / (r : ℂ)) := by
          rw [← hh_eq _ hw, hg₀_fac (z / (r : ℂ))]
          dsimp [h]
          rw [mul_left_comm, div_mul_cancel₀ _ (hH₂_ne _ hw)]
        dsimp [fr, gr]
        rw [hfr_fac _, hgr_fac _]
        linear_combination (A_sph.map fun a ↦ z / (r : ℂ) - a).prod * (hBf.trans hHg.symm)
      dsimp [fr, gr] at h1; rwa [mul_div_cancel₀ _ hr_ne] at h1
    refine ⟨1, u₂, A₁, A₂, hA₁_z, hA₂_z, hcl, fun z hz ↦ ?_⟩
    have hL_an : AnalyticOnNhd ℂ
        (fun w ↦ blaschkeNumScaled 1 A₁ r w * blaschkeDenScaled A₂ r w * f w)
        (ball (0 : ℂ) 1) := fun w hw ↦
      ((analyticOnNhd_blaschkeNumScaled 1 A₁ hr_ne w trivial).mul
        (analyticOnNhd_blaschkeDenScaled A₂ hr_ne w trivial)).mul (hf w hw)
    have hR_an : AnalyticOnNhd ℂ
        (fun w ↦ blaschkeNumScaled u₂ A₂ r w * blaschkeDenScaled A₁ r w * g w)
        (ball (0 : ℂ) 1) := fun w hw ↦
      ((analyticOnNhd_blaschkeNumScaled u₂ A₂ hr_ne w trivial).mul
        (analyticOnNhd_blaschkeDenScaled A₁ hr_ne w trivial)).mul (hg w hw)
    refine hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) ?_ hz
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr.1)] with w hw
    have hw_cl : w / (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hr.1.le]
      exact (div_le_one hr.1).mpr (mem_ball_zero_iff.mp hw).le
    rw [← blaschkeProduct_mul_denScaled 1 A₁ r
          (closedBall_subset_setOf_conj_mul_ne_one hA₁_z hw_cl),
      ← blaschkeProduct_mul_denScaled u₂ A₂ r
          (closedBall_subset_setOf_conj_mul_ne_one hA₂_z hw_cl)]
    linear_combination (blaschkeDenScaled A₁ r w * blaschkeDenScaled A₂ r w) *
      hcl w (ball_subset_closedBall hw)

/-- Holomorphic functions `f, g` on `Metric.ball (0 : ℂ) 1` satisfying `‖f z‖ = ‖g z‖` on the
circle `Metric.sphere (0 : ℂ) r` (`0 < r < 1`) admit finite Blaschke products $B_1, B_2$ such that
$B_1(z / r) f(z) = B_2(z / r) g(z)$ on `Metric.closedBall (0 : ℂ) r` and away from the exterior
poles of $B_1(z / r)$ and $B_2(z / r)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_blaschkeProduct_param_on_closedBall {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ = ‖g z‖) :
    ∃ (u₁ u₂ : Circle) (A₁ A₂ : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A₁ ∧ Complex.IsUnitDiscBlaschkeZeros A₂ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r,
        Complex.blaschkeProduct u₁ A₁ (z / (r : ℂ)) * f z =
          Complex.blaschkeProduct u₂ A₂ (z / (r : ℂ)) * g z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (∀ a ∈ A₁, starRingEnd ℂ a * (z / (r : ℂ)) ≠ 1) →
        (∀ b ∈ A₂, starRingEnd ℂ b * (z / (r : ℂ)) ≠ 1) →
        Complex.blaschkeProduct u₁ A₁ (z / (r : ℂ)) * f z =
          Complex.blaschkeProduct u₂ A₂ (z / (r : ℂ)) * g z) := by
  obtain ⟨u₁, u₂, A₁, A₂, hA₁, hA₂, hcl, hpoly⟩ :=
    exists_blaschkePoly_param_on_ball hf hg hr hnorm
  refine ⟨u₁, u₂, A₁, A₂, hA₁, hA₂, hcl, fun z hz hden₁ hden₂ ↦ ?_⟩
  have h1 := hpoly z hz
  rw [← blaschkeProduct_mul_denScaled u₁ A₁ r hden₁,
    ← blaschkeProduct_mul_denScaled u₂ A₂ r hden₂] at h1
  exact mul_right_cancel₀
    (mul_ne_zero (blaschkeDenScaled_ne_zero hden₁) (blaschkeDenScaled_ne_zero hden₂))
    (by linear_combination h1)

end BlaschkeParametrization

/-! ### Phase Retrieval on Two Concentric Circles -/

section TwoConcentricCircles

private lemma infinite_of_ae_unitCircleMeasure {P : ℂ → Prop}
    (hP : ∀ᵐ ξ ∂unitCircleMeasure, P ξ) : {ξ : ℂ | ξ ∈ sphere (0 : ℂ) 1 ∧ P ξ}.Infinite := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  intro hfin
  have hzero_set : ∀ ξ : ℂ, unitCircleMeasure {ξ} = 0 := fun ξ ↦ by
    refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right (measure_ne_top _ _)
    rw [← Measure.real_def, ← mul_one (unitCircleMeasure.real {ξ}), ← smul_eq_mul,
      ← setIntegral_const, ← integral_indicator (MeasurableSet.singleton ξ),
      integral_unitCircleMeasure_eq_circleAverage, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity), integral_eq_zero_of_ae ?_, mul_zero]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff]
    have hsub : Set.Subsingleton
        {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ circleMap 0 1 θ = ξ} := by
      intro θ₁ hθ₁ θ₂ hθ₂; rw [mem_ofPred_eq, mem_Ioc] at hθ₁ hθ₂
      simp only [circleMap, zero_add, ofReal_one, one_mul] at hθ₁ hθ₂
      have hexp := hθ₁.2.trans hθ₂.2.symm
      have h2pi : exp (((2 * Real.pi : ℝ) : ℂ) * I) = exp (((0 : ℝ) : ℂ) * I) := by simp
      rcases lt_or_eq_of_le hθ₁.1.2 with h1lt | rfl <;>
        rcases lt_or_eq_of_le hθ₂.1.2 with h2lt | rfl
      · exact (exp_ofReal_mul_I_eq_iff_of_lt_two_pi hθ₁.1.1.le h1lt hθ₂.1.1.le h2lt).mp hexp
      · linarith [(exp_ofReal_mul_I_eq_iff_of_lt_two_pi hθ₁.1.1.le h1lt le_rfl (by positivity)).mp
          (hexp.trans h2pi), hθ₁.1.1]
      · linarith [(exp_ofReal_mul_I_eq_iff_of_lt_two_pi le_rfl (by positivity) hθ₂.1.1.le h2lt).mp
          (h2pi.symm.trans hexp), hθ₂.1.1]
      · rfl
    refine measure_mono_null (fun θ hθ ↦ ?_) (hsub.finite.measure_zero volume)
    rw [mem_ofPred_eq] at hθ ⊢; push Not at hθ
    exact ⟨hθ.1, by_contra fun hne ↦
      hθ.2 (Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne) _)⟩
  have hmeas0 : unitCircleMeasure {ξ : ℂ | ξ ∈ sphere (0 : ℂ) 1 ∧ P ξ} = 0 :=
    nonpos_iff_eq_zero.mp (by
      rw [show {ξ : ℂ | ξ ∈ sphere (0 : ℂ) 1 ∧ P ξ} = ⋃ ξ ∈ hfin.toFinset, ({ξ} : Set ℂ) by
        ext z; simp]
      exact (measure_biUnion_finset_le hfin.toFinset _).trans (by simp [hzero_set]))
  have hae_sph : ∀ᵐ ξ ∂unitCircleMeasure, ξ ∈ sphere (0 : ℂ) 1 ∧ P ξ :=
    (ae_mem_unitCircleSet.and hP).mono fun ξ ⟨hξ, hPξ⟩ ↦
      ⟨mem_sphere_zero_iff_norm.mpr (mem_unitCircleSet_iff.mp hξ), hPξ⟩
  have hsum := measure_add_measure_compl (μ := unitCircleMeasure) hfin.measurableSet
  rw [hmeas0, compl_ofPred, ae_iff.mp hae_sph, add_zero, measure_univ] at hsum
  exact zero_ne_one hsum

private lemma norm_blaschkeNumScaled_on_sphere (u : Circle) (A : Multiset ℂ)
    {r : ℝ} (hr : 0 < r) (ξ : ℂ) :
    ‖blaschkeNumScaled u A r ξ‖ = r⁻¹ ^ A.card * (A.map fun a ↦ ‖ξ - (r : ℂ) * a‖).prod := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  dsimp [blaschkeNumScaled]; rw [norm_mul, Circle.norm_coe, one_mul, norm_multiset_prod_map]
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']; rw [ih]
    rw [show ‖ξ / (r : ℂ) - a‖ = r⁻¹ * ‖ξ - (r : ℂ) * a‖ by
      rw [show ξ / (r : ℂ) - a = ((r : ℂ))⁻¹ * (ξ - (r : ℂ) * a) by field_simp [hr_ne],
        norm_mul, norm_inv, Complex.norm_of_nonneg hr.le]]; ring

private lemma norm_blaschkeDenScaled_on_sphere (A : Multiset ℂ) (r : ℝ)
    {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    ‖blaschkeDenScaled A r ξ‖ = (A.map fun a ↦ ‖ξ - a / (r : ℂ)‖).prod := by
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ_unit : starRingEnd ℂ ξ * ξ = 1 := by rw [conj_mul', hξ_norm]; norm_num
  dsimp [blaschkeDenScaled]; rw [norm_multiset_prod_map]
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]; rw [ih]; congr 1
    have hconj : starRingEnd ℂ ξ * (1 - starRingEnd ℂ a * (ξ / (r : ℂ))) =
        starRingEnd ℂ (ξ - a / (r : ℂ)) := by
      rw [map_sub, map_div₀, conj_ofReal]
      calc starRingEnd ℂ ξ * (1 - starRingEnd ℂ a * (ξ / (r : ℂ)))
          = starRingEnd ℂ ξ - starRingEnd ℂ a * ((starRingEnd ℂ ξ * ξ) / (r : ℂ)) := by ring
        _ = starRingEnd ℂ ξ - starRingEnd ℂ a / (r : ℂ) := by rw [hξ_unit, one_div, div_eq_mul_inv]
    rw [← one_mul ‖1 - _‖, ← hξ_norm, ← norm_conj ξ, ← norm_mul, hconj, norm_conj]

private def reflectionPoly (M : Multiset ℂ) : ℂ[X] :=
  (M.map fun x ↦ (X - C x) * (1 - C (starRingEnd ℂ x) * X)).prod

private lemma reflectionPoly_ne_zero (M : Multiset ℂ) : reflectionPoly M ≠ 0 :=
  Multiset.prod_ne_zero fun h0 ↦ by
    rcases Multiset.mem_map.mp h0 with ⟨x, _, hx0⟩
    rcases mul_eq_zero.mp hx0 with h1 | h2
    · exact X_sub_C_ne_zero x h1
    · have h3 := congrArg (fun q : ℂ[X] ↦ q.eval 0) h2; simp at h3

private lemma eval_reflectionPoly_on_sphere (M : Multiset ℂ) {ξ : ℂ}
    (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    (reflectionPoly M).eval ξ =
      ξ ^ M.card * (((M.map fun x ↦ ‖ξ - x‖).prod : ℝ) : ℂ) ^ 2 := by
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ_norm; exact zero_ne_one hξ_norm
  have hξ_conj := conj_eq_inv_of_mem_sphere_one hξ; dsimp [reflectionPoly]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, eval_one,
      Multiset.card_cons, pow_succ', ofReal_mul]
    rw [ih, show (ξ - x) * (1 - starRingEnd ℂ x * ξ) = ξ * (((‖ξ - x‖ : ℝ) : ℂ) ^ 2) by
      rw [norm_sq_ofReal_eq_mul_conj, map_sub, hξ_conj]; field_simp [hξ_ne]]; ring

private lemma roots_reflectionPoly_mem (M : Multiset ℂ) {w : ℂ}
    (hw : w ∈ (reflectionPoly M).roots) :
    w ∈ M ∨ ∃ x ∈ M, x ≠ 0 ∧ w = (starRingEnd ℂ x)⁻¹ := by
  rw [mem_roots (reflectionPoly_ne_zero M), IsRoot.def] at hw; dsimp [reflectionPoly] at hw
  induction M using Multiset.induction_on with
  | empty => simp at hw
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, eval_one,
      mul_eq_zero] at hw
    rcases hw with (h1 | h2) | h3
    · exact Or.inl (sub_eq_zero.mp h1 ▸ Multiset.mem_cons_self x s)
    · by_cases hx0 : x = 0
      · subst hx0; simp at h2
      · right; refine ⟨x, Multiset.mem_cons_self x s, hx0, ?_⟩
        have hcx : starRingEnd ℂ x ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hx0
        exact mul_left_cancel₀ hcx ((sub_eq_zero.mp h2).symm.trans (mul_inv_cancel₀ hcx).symm)
    · rcases ih h3 with hm | ⟨y, hy, hy0, hwy⟩
      · exact Or.inl (Multiset.mem_cons_of_mem hm)
      · exact Or.inr ⟨y, Multiset.mem_cons_of_mem hy, hy0, hwy⟩

private lemma eq_of_blaschke_reflectionPoly_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {A₁ A₂ : Multiset ℂ} (hA₁ : IsUnitDiscBlaschkeZeros A₁) (hA₂ : IsUnitDiscBlaschkeZeros A₂)
    (hpoly : C (((r⁻¹ : ℝ) : ℂ) ^ (2 * A₁.card)) *
        reflectionPoly (A₁.map (fun a ↦ (r : ℂ) * a) + A₂.map (fun b ↦ b / (r : ℂ))) =
      C (((r⁻¹ : ℝ) : ℂ) ^ (2 * A₂.card)) *
        reflectionPoly (A₂.map (fun b ↦ (r : ℂ) * b) + A₁.map (fun a ↦ a / (r : ℂ)))) :
    A₁ = A₂ := by
  classical
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  let cPow (n : ℕ) : ℂ[X] := C (((r⁻¹ : ℝ) : ℂ) ^ (2 * n))
  let K : Multiset ℂ := A₁ ∩ A₂; let B₁ : Multiset ℂ := A₁ - K; let B₂ : Multiset ℂ := A₂ - K
  have hdisj : Disjoint B₁ B₂ := Multiset.disjoint_left.mpr fun {x} hx₁ hx₂ ↦ by
    have h1 := Multiset.count_pos.mpr hx₁; have h2 := Multiset.count_pos.mpr hx₂
    dsimp [B₁, B₂, K] at h1 h2; rw [Multiset.count_sub, Multiset.count_inter] at h1 h2; omega
  have hA₁_eq : A₁ = K + B₁ := Multiset.ext.mpr fun x ↦ by
    dsimp [K, B₁]; rw [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]; omega
  have hA₂_eq : A₂ = K + B₂ := Multiset.ext.mpr fun x ↦ by
    dsimp [K, B₂]; rw [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]; omega
  let M_K : Multiset ℂ := K.map (fun a ↦ (r : ℂ) * a) + K.map (fun a ↦ a / (r : ℂ))
  let M₁ : Multiset ℂ := B₁.map (fun a ↦ (r : ℂ) * a) + B₂.map (fun b ↦ b / (r : ℂ))
  let M₂ : Multiset ℂ := B₂.map (fun b ↦ (r : ℂ) * b) + B₁.map (fun a ↦ a / (r : ℂ))
  have hrefl_add (P Q : Multiset ℂ) :
      reflectionPoly (P + Q) = reflectionPoly P * reflectionPoly Q := by
    simp [reflectionPoly]
  have hcPow_add (n : ℕ) : cPow (K.card + n) = cPow K.card * cPow n := by
    dsimp [cPow]; rw [← map_mul, ← pow_add]; congr 2; omega
  change cPow A₁.card * _ = cPow A₂.card * _ at hpoly
  rw [show A₁.map (fun a ↦ (r : ℂ) * a) + A₂.map (fun b ↦ b / (r : ℂ)) = M_K + M₁ by
      rw [hA₁_eq, hA₂_eq, Multiset.map_add, Multiset.map_add]; dsimp [M_K, M₁]; ac_rfl,
    show A₂.map (fun b ↦ (r : ℂ) * b) + A₁.map (fun a ↦ a / (r : ℂ)) = M_K + M₂ by
      rw [hA₁_eq, hA₂_eq, Multiset.map_add, Multiset.map_add]; dsimp [M_K, M₂]; ac_rfl,
    hrefl_add M_K M₁, hrefl_add M_K M₂,
    hA₁_eq, hA₂_eq, Multiset.card_add, Multiset.card_add,
    hcPow_add B₁.card, hcPow_add B₂.card] at hpoly
  have hpolyB := mul_left_cancel₀ (mul_ne_zero (by dsimp [cPow]; simp [hr.1.ne'])
      (reflectionPoly_ne_zero M_K) : cPow K.card * reflectionPoly M_K ≠ 0)
    (by linear_combination hpoly :
      (cPow K.card * reflectionPoly M_K) * (cPow B₁.card * reflectionPoly M₁) =
      (cPow K.card * reflectionPoly M_K) * (cPow B₂.card * reflectionPoly M₂))
  suffices hB : B₁ = 0 ∧ B₂ = 0 by rw [hA₁_eq, hA₂_eq, hB.1, hB.2]
  by_contra hnot
  let S_nz : Finset ℝ := ((B₁ + B₂).filter (fun x : ℂ ↦ x ≠ 0)).toFinset.image norm
  by_cases hSnz_empty : S_nz = ∅
  · have hall0 : ∀ x ∈ B₁ + B₂, x = 0 := fun x hx ↦ by_contra fun hx0 ↦ by
      have hmem : ‖x‖ ∈ S_nz := Finset.mem_image_of_mem norm (Multiset.mem_toFinset.mpr
        ((Multiset.mem_filter (p := fun y : ℂ ↦ y ≠ 0)).mpr ⟨hx, hx0⟩))
      rw [hSnz_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hrefl_X : ∀ M : Multiset ℂ, (∀ y ∈ M, y = 0) → reflectionPoly M = X ^ M.card := by
      intro M hM; dsimp [reflectionPoly]
      induction M using Multiset.induction_on with
      | empty => simp
      | cons y s ih =>
        simp [hM y (Multiset.mem_cons_self y s),
          ih fun z hz ↦ hM z (Multiset.mem_cons_of_mem hz), pow_succ']
    have hM0 : ∀ {P Q : Multiset ℂ}, (∀ x ∈ P, x = 0) → (∀ x ∈ Q, x = 0) →
        ∀ y ∈ P.map (fun a ↦ (r : ℂ) * a) + Q.map (fun b ↦ b / (r : ℂ)), y = 0 := by
      rintro P Q hP hQ y hy; rcases Multiset.mem_add.mp hy with h1 | h2
      · rcases Multiset.mem_map.mp h1 with ⟨a, ha, rfl⟩; simp [hP a ha]
      · rcases Multiset.mem_map.mp h2 with ⟨b, hb, rfl⟩; simp [hQ b hb]
    rw [hrefl_X M₁ (hM0 (fun x hx ↦ hall0 x (Multiset.mem_add.mpr (Or.inl hx)))
          (fun x hx ↦ hall0 x (Multiset.mem_add.mpr (Or.inr hx)))),
      hrefl_X M₂ (hM0 (fun x hx ↦ hall0 x (Multiset.mem_add.mpr (Or.inr hx)))
          (fun x hx ↦ hall0 x (Multiset.mem_add.mpr (Or.inl hx)))),
      show M₁.card = B₁.card + B₂.card by simp [M₁],
      show M₂.card = B₁.card + B₂.card by simp [M₂]; omega] at hpolyB
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (B₁.card + B₂.card)) hpolyB
    dsimp [cPow] at hcoeff
    simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, ← ofReal_pow, ofReal_inj] at hcoeff
    have hcard_eq : B₁.card = B₂.card := by
      by_contra hne; have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right₀ hrinv (by omega : 2 * B₁.card < 2 * B₂.card)).ne hcoeff
      · exact (pow_lt_pow_right₀ hrinv (by omega : 2 * B₂.card < 2 * B₁.card)).ne hcoeff.symm
    have hB₁_0 : B₁ = 0 := by_contra fun hB₁ne ↦ by
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hB₁ne
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (s := B₂) fun h0 ↦
        hB₁ne (Multiset.card_eq_zero.mp (hcard_eq.trans (by simp [h0])))
      exact Multiset.disjoint_left.mp hdisj ha (hall0 a (Multiset.mem_add.mpr (Or.inl ha)) ▸
        hall0 b (Multiset.mem_add.mpr (Or.inr hb)) ▸ hb)
    exact hnot ⟨hB₁_0, Multiset.card_eq_zero.mp (hcard_eq.symm.trans (by simp [hB₁_0]))⟩
  · have hSnz_ne : S_nz.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSnz_empty
    let R_min : ℝ := S_nz.min' hSnz_ne
    rcases Finset.mem_image.mp (Finset.min'_mem S_nz hSnz_ne) with ⟨a₀, ha₀_mem, ha₀_norm⟩
    have ha₀_filt := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha₀_mem)
    have hRmin_pos : 0 < R_min := by
      change 0 < S_nz.min' hSnz_ne; rw [← ha₀_norm]; exact norm_pos_iff.mpr ha₀_filt.2
    have hRmin_lt1 : R_min < 1 := by
      change S_nz.min' hSnz_ne < 1; rw [← ha₀_norm]
      rcases Multiset.mem_add.mp ha₀_filt.1 with h | h
      · exact hA₁ _ (hA₁_eq ▸ Multiset.mem_add.mpr (Or.inr h))
      · exact hA₂ _ (hA₂_eq ▸ Multiset.mem_add.mpr (Or.inr h))
    have hRmin_le : ∀ x ∈ B₁ + B₂, x ≠ 0 → R_min ≤ ‖x‖ := fun x hx hx0 ↦
      Finset.min'_le S_nz ‖x‖ (Finset.mem_image_of_mem norm (Multiset.mem_toFinset.mpr
        ((Multiset.mem_filter (p := fun y : ℂ ↦ y ≠ 0)).mpr ⟨hx, hx0⟩)))
    have hstep : ∀ {P₁ P₂ : Multiset ℂ},
        IsUnitDiscBlaschkeZeros P₁ → IsUnitDiscBlaschkeZeros P₂ → Disjoint P₁ P₂ →
        (∀ x ∈ P₁ + P₂, x ≠ 0 → R_min ≤ ‖x‖) → ∀ a ∈ P₁, ‖a‖ = R_min →
        ∀ (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
        C (c₁ : ℂ) * reflectionPoly (P₁.map (fun x ↦ (r : ℂ) * x) + P₂.map (fun y ↦ y / (r : ℂ))) ≠
        C (c₂ : ℂ) *
          reflectionPoly (P₂.map (fun y ↦ (r : ℂ) * y) + P₁.map (fun x ↦ x / (r : ℂ))) := by
      intro P₁ P₂ hP₁ hP₂ hdisjP hminP a ha ha_norm c₁ c₂ _ hc₂ heq
      have hroot_R : (r : ℂ) * a ∈ (reflectionPoly
          (P₂.map (fun y ↦ (r : ℂ) * y) + P₁.map (fun x ↦ x / (r : ℂ)))).roots := by
        have hev0 : (C (c₁ : ℂ) * reflectionPoly
            (P₁.map (fun x ↦ (r : ℂ) * x) + P₂.map (fun y ↦ y / (r : ℂ)))).eval ((r : ℂ) * a) =
            0 := by
          rw [eval_mul, eval_C]; apply mul_eq_zero_of_right; dsimp [reflectionPoly]
          rw [eval_multiset_prod, Multiset.map_map]
          exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
            ⟨(r : ℂ) * a, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)),
              by simp⟩)
        rw [heq, eval_mul, eval_C, mul_eq_zero] at hev0
        exact (mem_roots (reflectionPoly_ne_zero _)).mpr
          (IsRoot.def.mpr (hev0.resolve_left (by simp [hc₂.ne'])))
      rcases roots_reflectionPoly_mem _ hroot_R with hm | ⟨w, hw, hw0, hinv⟩
      · rcases Multiset.mem_add.mp hm with h1 | h2
        · rcases Multiset.mem_map.mp h1 with ⟨b, hb, hba⟩
          exact Multiset.disjoint_left.mp hdisjP ha (mul_left_cancel₀ hr_ne hba ▸ hb)
        · rcases Multiset.mem_map.mp h2 with ⟨x, hx, hxa⟩
          have hx_ne : x ≠ 0 := fun h0 ↦ by
            rw [h0, zero_div] at hxa; exact mul_ne_zero hr_ne (fun ha0 ↦ by
              rw [ha0, norm_zero] at ha_norm; linarith) hxa.symm
          have hnorm_eq := congrArg norm hxa
          rw [norm_div, Complex.norm_of_nonneg hr.1.le, norm_mul,
            Complex.norm_of_nonneg hr.1.le, ha_norm] at hnorm_eq
          have := hminP x (Multiset.mem_add.mpr (Or.inl hx)) hx_ne
          have h2 : R_min ≤ r ^ 2 * R_min := by
            calc R_min ≤ ‖x‖ := this
              _ = r * (‖x‖ / r) := by field_simp [hr.1.ne']
              _ = r ^ 2 * R_min := by rw [hnorm_eq]; ring
          have hr_sq : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
          nlinarith [hr_sq, hRmin_pos]
      · have hnorm_eq := congrArg norm hinv
        rw [norm_inv, norm_conj, norm_mul, Complex.norm_of_nonneg hr.1.le, ha_norm] at hnorm_eq
        rcases Multiset.mem_add.mp hw with h1 | h2
        · rcases Multiset.mem_map.mp h1 with ⟨b, hb, rfl⟩
          rw [norm_mul, Complex.norm_of_nonneg hr.1.le] at hnorm_eq
          have h1 : (r * ‖b‖) * (r * R_min) = 1 := by
            rw [hnorm_eq, mul_inv_cancel₀ (mul_ne_zero hr.1.ne' (norm_ne_zero_iff.mpr fun h0 ↦
              hw0 (by simp [h0])))]
          have hrb_lt : r * ‖b‖ < 1 := by nlinarith [hr.1, hr.2, hP₂ b hb, norm_nonneg b]
          have hra_lt : r * R_min < 1 := by nlinarith [hr.1, hr.2, hRmin_lt1, hRmin_pos]
          have hrb_nn : 0 ≤ r * ‖b‖ := mul_nonneg hr.1.le (norm_nonneg b)
          have hra_pos : 0 < r * R_min := mul_pos hr.1 hRmin_pos
          nlinarith [hrb_lt, hra_lt, hrb_nn, hra_pos]
        · rcases Multiset.mem_map.mp h2 with ⟨x, hx, rfl⟩
          rw [norm_div, Complex.norm_of_nonneg hr.1.le] at hnorm_eq
          have h1 : ‖x‖ * R_min = 1 := by
            have h2 : (‖x‖ / r) * (r * R_min) = 1 := by
              rw [hnorm_eq, mul_inv_cancel₀ (div_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
                hw0 (by simp [h0])) hr.1.ne')]
            rwa [show (‖x‖ / r) * (r * R_min) = ‖x‖ * R_min by field_simp [hr.1.ne']] at h2
          nlinarith [hP₁ x hx, hRmin_lt1, norm_nonneg x, hRmin_pos]
    have hpolyB' : C ((r⁻¹ ^ (2 * B₁.card) : ℝ) : ℂ) * reflectionPoly M₁ =
        C ((r⁻¹ ^ (2 * B₂.card) : ℝ) : ℂ) * reflectionPoly M₂ := by
      dsimp [cPow] at hpolyB; simpa [ofReal_pow] using hpolyB
    rcases Multiset.mem_add.mp ha₀_filt.1 with ha₁ | ha₂
    · exact hstep (fun a ha ↦ hA₁ a (hA₁_eq ▸ Multiset.mem_add.mpr (Or.inr ha)))
        (fun b hb ↦ hA₂ b (hA₂_eq ▸ Multiset.mem_add.mpr (Or.inr hb))) hdisj hRmin_le a₀ ha₁
        ha₀_norm (r⁻¹ ^ (2 * B₁.card)) (r⁻¹ ^ (2 * B₂.card))
        (pow_pos (inv_pos.mpr hr.1) _) (pow_pos (inv_pos.mpr hr.1) _) hpolyB'
    · exact hstep (fun b hb ↦ hA₂ b (hA₂_eq ▸ Multiset.mem_add.mpr (Or.inr hb)))
        (fun a ha ↦ hA₁ a (hA₁_eq ▸ Multiset.mem_add.mpr (Or.inr ha))) hdisj.symm
        (fun x hx hx0 ↦ hRmin_le x (add_comm B₂ B₁ ▸ hx) hx0) a₀ ha₂ ha₀_norm
        (r⁻¹ ^ (2 * B₂.card)) (r⁻¹ ^ (2 * B₁.card))
        (pow_pos (inv_pos.mpr hr.1) _) (pow_pos (inv_pos.mpr hr.1) _) hpolyB'.symm

private lemma exists_mem_ball_blaschkePoly_ne_zero (u : Circle) (A : Multiset ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∃ z₀ ∈ ball (0 : ℂ) 1, blaschkeNumScaled u A r z₀ * blaschkeDenScaled A r z₀ ≠ 0 := by
  classical
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  obtain ⟨z₀, hz₀_ball, hz₀_not⟩ := infinite_ball_zero_one.exists_notMem_finset
    ((A.map fun a ↦ (r : ℂ) * a).toFinset ∪
      (A.map fun a ↦ (r : ℂ) / starRingEnd ℂ a).toFinset)
  refine ⟨z₀, hz₀_ball, mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero u) ?_) ?_⟩
  · refine Multiset.prod_ne_zero fun h0 ↦ ?_
    rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
    exact hz₀_not (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨a, ha, by
        rw [show (r : ℂ) * a = (z₀ / (r : ℂ)) * (r : ℂ) by rw [sub_eq_zero.mp ha0, mul_comm],
          div_mul_cancel₀ _ hr_ne]⟩)))
  · refine blaschkeDenScaled_ne_zero fun a ha h1 ↦ ?_
    have hca : starRingEnd ℂ a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact hz₀_not (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨a, ha, by
        calc (r : ℂ) / starRingEnd ℂ a
            = (starRingEnd ℂ a * (z₀ / (r : ℂ))) * ((r : ℂ) / starRingEnd ℂ a) := by
              rw [h1, one_mul]
          _ = z₀ := by field_simp [hr_ne, hca]⟩)))

-- Note: on line 341 of `phase_mar27.tex`, the proof prose writes `B₂(rz) / B₁(rz)` where the
-- scaling `B₂(z / r) / B₁(z / r)` from lines 337–338 and Theorem 2.12 (line 480) is intended.
/-- Inner-function case of Theorem 2.6: inner functions `I₁, I₂` on `Metric.ball (0 : ℂ) 1` having
equal modulus on `Metric.sphere (0 : ℂ) r` (`0 < r < 1`) satisfy `I₁ z = (c : ℂ) * I₂ z` on
`Metric.ball (0 : ℂ) 1` for some unimodular constant `c : Circle`. -/
theorem eq_circle_mul_of_isInnerFunction_eqOn_norm_sphere {I₁ I₂ : ℂ → ℂ}
    (hI₁ : IsInnerFunction I₁) (hI₂ : IsInnerFunction I₂)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hnorm : ∀ z ∈ sphere (0 : ℂ) r, ‖I₁ z‖ = ‖I₂ z‖) :
    ∃ c : Circle, ∀ z ∈ ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  obtain ⟨u₁, u₂, A₁, A₂, hA₁, hA₂, _, hpoly⟩ := exists_blaschkePoly_param_on_ball
    (hI₁.differentiableOn.analyticOnNhd isOpen_ball)
    (hI₂.differentiableOn.analyticOnNhd isOpen_ball) hr hnorm
  have hae_bdry : ∀ᵐ ξ ∂unitCircleMeasure,
      ‖blaschkeNumScaled u₁ A₁ r ξ‖ * ‖blaschkeDenScaled A₂ r ξ‖ =
        ‖blaschkeNumScaled u₂ A₂ r ξ‖ * ‖blaschkeDenScaled A₁ r ξ‖ := by
    filter_upwards [ae_mem_unitCircleSet, hI₁.ae_radial_limit, hI₂.ae_radial_limit]
      with ξ hξ ⟨w₁, hw₁_mem, hw₁⟩ ⟨w₂, hw₂_mem, hw₂⟩
    have hpath : Tendsto (fun s : ℝ ↦ (s : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (s : ℂ) * ξ).tendsto' 1 ξ (by simp)).mono_left
        nhdsWithin_le_nhds
    have hlimL :=
      (((analyticOnNhd_blaschkeNumScaled u₁ A₁ hr_ne ξ trivial).continuousAt.tendsto.comp
        hpath).mul ((analyticOnNhd_blaschkeDenScaled A₂ hr_ne ξ trivial).continuousAt.tendsto.comp
          hpath)).mul hw₁
    have hlimR : Tendsto (fun s : ℝ ↦ blaschkeNumScaled u₁ A₁ r ((s : ℂ) * ξ) *
        blaschkeDenScaled A₂ r ((s : ℂ) * ξ) * I₁ ((s : ℂ) * ξ))
        (𝓝[<] (1 : ℝ)) (𝓝 (blaschkeNumScaled u₂ A₂ r ξ * blaschkeDenScaled A₁ r ξ * w₂)) := by
      refine ((((analyticOnNhd_blaschkeNumScaled u₂ A₂ hr_ne ξ trivial).continuousAt.tendsto.comp
        hpath).mul ((analyticOnNhd_blaschkeDenScaled A₁ hr_ne ξ trivial).continuousAt.tendsto.comp
        hpath)).mul hw₂).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact (hpoly _ (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le,
          mem_unitCircleSet_iff.mp hξ, mul_one]; exact hs.2)).symm
    have hnorm_eq := congrArg norm (tendsto_nhds_unique hlimL hlimR)
    rwa [norm_mul, norm_mul, norm_mul, norm_mul, mem_unitCircleSet_iff.mp hw₁_mem,
      mem_unitCircleSet_iff.mp hw₂_mem, mul_one, mul_one] at hnorm_eq
  let M₁ : Multiset ℂ := A₁.map (fun a ↦ (r : ℂ) * a) + A₂.map (fun b ↦ b / (r : ℂ))
  let M₂ : Multiset ℂ := A₂.map (fun b ↦ (r : ℂ) * b) + A₁.map (fun a ↦ a / (r : ℂ))
  let P_diff : ℂ[X] := C (((r⁻¹ : ℝ) : ℂ) ^ (2 * A₁.card)) * reflectionPoly M₁ -
    C (((r⁻¹ : ℝ) : ℂ) ^ (2 * A₂.card)) * reflectionPoly M₂
  have hP_zero : P_diff = 0 := by
    by_contra hne
    refine (infinite_of_ae_unitCircleMeasure hae_bdry)
      (P_diff.roots.toFinset.finite_toSet.subset fun ξ ⟨hξ_sph, hmod⟩ ↦ Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (IsRoot.def.mpr ?_))))
    rw [norm_blaschkeNumScaled_on_sphere u₁ A₁ hr.1,
      norm_blaschkeDenScaled_on_sphere A₂ r hξ_sph,
      norm_blaschkeNumScaled_on_sphere u₂ A₂ hr.1,
      norm_blaschkeDenScaled_on_sphere A₁ r hξ_sph] at hmod
    have hM_prod : ∀ B₁ B₂ : Multiset ℂ,
        ((B₁.map (fun a ↦ (r : ℂ) * a) + B₂.map (fun b ↦ b / (r : ℂ))).map fun x ↦ ‖ξ - x‖).prod =
        (B₁.map fun a ↦ ‖ξ - (r : ℂ) * a‖).prod * (B₂.map fun b ↦ ‖ξ - b / (r : ℂ)‖).prod :=
      fun B₁ B₂ ↦ by rw [Multiset.map_add, Multiset.prod_add]; simp [Multiset.map_map]
    have hsq : r⁻¹ ^ (2 * A₁.card) * (M₁.map fun x ↦ ‖ξ - x‖).prod ^ 2 =
        r⁻¹ ^ (2 * A₂.card) * (M₂.map fun x ↦ ‖ξ - x‖).prod ^ 2 := by
      dsimp [M₁, M₂]; rw [hM_prod A₁ A₂, hM_prod A₂ A₁]
      have hsq2 := congrArg (fun x : ℝ ↦ x ^ 2) hmod
      simp only [mul_pow, ← pow_mul, mul_comm _ 2] at hsq2; linarith
    have hsq_c := congrArg (fun x : ℝ ↦ (x : ℂ)) hsq; simp only [ofReal_mul, ofReal_pow] at hsq_c
    dsimp [P_diff]; rw [eval_sub, eval_mul, eval_mul, eval_C, eval_C,
      eval_reflectionPoly_on_sphere M₁ hξ_sph, eval_reflectionPoly_on_sphere M₂ hξ_sph,
      show M₁.card = M₂.card by simp [M₁, M₂]; omega]
    linear_combination congrArg (fun z : ℂ ↦ ξ ^ M₂.card * z) hsq_c
  have hA_eq : A₁ = A₂ := eq_of_blaschke_reflectionPoly_eq hr hA₁ hA₂ (sub_eq_zero.mp hP_zero)
  subst hA_eq
  let c : Circle := u₁⁻¹ * u₂
  have hc_val : (c : ℂ) = (u₁ : ℂ)⁻¹ * (u₂ : ℂ) := rfl
  refine ⟨c, fun z hz ↦ ?_⟩
  have hnum_rel (w : ℂ) :
      blaschkeNumScaled u₂ A₁ r w = (c : ℂ) * blaschkeNumScaled u₁ A₁ r w := by
    dsimp [blaschkeNumScaled]; rw [hc_val]; field_simp [Circle.coe_ne_zero u₁]
  obtain ⟨z₀, hz₀_ball, hGz₀⟩ := exists_mem_ball_blaschkePoly_ne_zero u₁ A₁ hr.1
  have hev_z₀ : I₁ =ᶠ[𝓝 z₀] fun w : ℂ ↦ (c : ℂ) * I₂ w := by
    filter_upwards [isOpen_ball.mem_nhds hz₀_ball,
      ((analyticOnNhd_blaschkeNumScaled u₁ A₁ hr_ne z₀ trivial).mul
        (analyticOnNhd_blaschkeDenScaled A₁ hr_ne z₀ trivial)).continuousAt.eventually_ne hGz₀]
      with w hw hGw
    dsimp only [Pi.mul_apply] at hGw
    have hrel := hpoly w hw; rw [hnum_rel w] at hrel
    exact mul_left_cancel₀ hGw (by linear_combination hrel)
  exact (hI₁.differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (fun w hw ↦ (analyticAt_const (v := (c : ℂ))).mul
      (hI₂.differentiableOn.analyticOnNhd isOpen_ball w hw))
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ball hev_z₀ hz

private lemma eq_circle_mul_of_inner_reduction {f g : ℂ → ℂ} {X : Set ℂ}
    (hred : (∀ z ∈ ball (0 : ℂ) 1, f z = 0 ∧ g z = 0) ∨
      ∃ I₁ I₂ : ℂ → ℂ, IsInnerFunction I₁ ∧ IsInnerFunction I₂ ∧
        (∀ z ∈ X, ‖I₁ z‖ = ‖I₂ z‖) ∧
        ∀ c : Circle, (∀ z ∈ ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z) →
          ∀ z ∈ ball (0 : ℂ) 1, f z = (c : ℂ) * g z)
    (hinner : ∀ {I₁ I₂ : ℂ → ℂ}, IsInnerFunction I₁ → IsInnerFunction I₂ →
      (∀ z ∈ X, ‖I₁ z‖ = ‖I₂ z‖) → ∃ c : Circle, ∀ z ∈ ball (0 : ℂ) 1, I₁ z = (c : ℂ) * I₂ z) :
    ∃ c : Circle, ∀ z ∈ ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  rcases hred with hzero | ⟨I₁, I₂, hI₁, hI₂, hI_norm, hI_imp⟩
  · exact ⟨1, fun z hz ↦ by rw [(hzero z hz).1, (hzero z hz).2, mul_zero]⟩
  · obtain ⟨c, hc⟩ := hinner hI₁ hI₂ hI_norm; exact ⟨c, hI_imp c hc⟩

/-- Functions `f, g : Complex.DiskHardySpace 1` having equal boundary modulus almost everywhere on
the unit circle and equal modulus on the interior concentric circle `Metric.sphere (0 : ℂ) r`
(`0 < r < 1`) satisfy `f z = (c : ℂ) * g z` for all `z ∈ Metric.ball (0 : ℂ) 1` for some
unimodular constant `c : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_circle_diskHardyOne (f g : Complex.DiskHardySpace 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hcircle : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z :=
  eq_circle_mul_of_inner_reduction
    (exists_inner_reduction_diskHardyOne (sphere_subset_ball_of_lt_one hr.2) hbdry hcircle)
    fun hI₁ hI₂ hI_norm ↦ eq_circle_mul_of_isInnerFunction_eqOn_norm_sphere hI₁ hI₂ hr hI_norm

/-- Space-equality form of phase retrieval on concentric circles: functions
`f, g : Complex.DiskHardySpace 1` having equal boundary modulus almost everywhere on the unit
circle and equal modulus on `Metric.sphere (0 : ℂ) r` (`0 < r < 1`) satisfy `f = (c : ℂ) • g` for
some `c : Circle`. -/
theorem eq_circle_smul_of_eqOn_norm_circle_diskHardyOne (f g : Complex.DiskHardySpace 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hcircle : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, f = (c : ℂ) • g := by
  obtain ⟨c, hc⟩ := eq_circle_mul_of_eqOn_norm_circle_diskHardyOne f g hr hbdry hcircle
  exact ⟨c, DiskHardySpace.ext fun z hz ↦ by rw [hc z hz, DiskHardySpace.smul_apply (c : ℂ) g z]⟩

/-- Functions `f, g` in the Nevanlinna class `IsInNevanlinnaClass` having equal boundary modulus
almost everywhere on the unit circle and equal modulus on the interior concentric circle
`Metric.sphere (0 : ℂ) r` (`0 < r < 1`) satisfy `f z = (c : ℂ) * g z` for all
`z ∈ Metric.ball (0 : ℂ) 1` for some unimodular constant `c : Circle`. -/
theorem eq_circle_mul_of_eqOn_norm_circle_nevanlinna {f g : ℂ → ℂ}
    (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖)
    (hcircle : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z :=
  eq_circle_mul_of_inner_reduction
    (exists_inner_reduction_nevanlinna hf hg (sphere_subset_ball_of_lt_one hr.2) hbdry hcircle)
    fun hI₁ hI₂ hI_norm ↦ eq_circle_mul_of_isInnerFunction_eqOn_norm_sphere hI₁ hI₂ hr hI_norm

end TwoConcentricCircles

end Papers.arxiv_2403_16255
