module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Papers.arxiv_2410_05003.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sturm Disconjugacy, Jacobi Derivative Shifts, Polynomial Wronskians, and `L²` Orthogonality

Analytic and algebraic spectral tools for `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101):

1. **Sturm disconjugacy & simple-root nodelessness**:
   `schrodinger_at_most_one_zero_and_simple_of_lt_energy`,
   `poly_ne_zeroOn_Icc_iff_mul_endpoint_pos`, and `poly_nodeless_Icc_of_wronskian_factor`.
2. **Iterated Jacobi derivative shift formula (Eqs. (4.5) & (6.36))**:
   `jacobiPoly_mul_pow_iteratedDeriv`.
3. **Polynomial Wronskians, Vandermonde reduction & exact degree bounds**:
   `polyWronskian`, `eval_polyWronskian`, `det_eval_monic_eq_vandermonde`, and
   `natDegree_and_leadingCoeff_polyWronskian`.
4. **General `L²((-1, 1), μ)` orthogonality and strict norm positivity**:
   `orthogonality_on_Ioo_neg_one_one`, `normSq_pos_and_memLp_on_Ioo_neg_one_one`, and
   `l2_inner_eq_zero_and_norm_pos`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101):
  - Secs. IV–VI (Sturm disconjugacy and simple-root nodelessness):
    `schrodinger_at_most_one_zero_and_simple_of_lt_energy`,
    `poly_ne_zeroOn_Icc_iff_mul_endpoint_pos`, `poly_nodeless_Icc_of_wronskian_factor`.
  - Eq. (4.5) & Eq. (6.36):
    `jacobiPoly_mul_pow_iteratedDeriv`.
  - Eqs. (4.9), (5.34), & (6.43): `orthogonality_on_Ioo_neg_one_one`,
    `normSq_pos_and_memLp_on_Ioo_neg_one_one`, `l2_inner_eq_zero_and_norm_pos`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. Sturm Disconjugacy, Simple-Root Nodelessness, and Wronskian Factor Transfer -/

private lemma isSturmLiouvilleSolOn_of_schrodingerOp {V u : ℝ → ℝ} {E a b : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo 0 (π / 2)))
    (hode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp V u x = E * u x)
    (ha : 0 < a) (hb : b < π / 2) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ E - V t) u (deriv u) (Icc a b) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  rw [Set.mem_Icc] at ht
  have ht_ioo : t ∈ Ioo 0 (π / 2) := Set.mem_Ioo.mpr
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hcd := hu.contDiffAt (isOpen_Ioo.mem_nhds ht_ioo)
  have hd1 : HasDerivAt u (deriv u t) t := (hcd.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    ((hcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hode_t := hode t ht_ioo
  rw [ODE.schrodingerOp_def] at hode_t
  refine ⟨one_pos, ?_, ?_⟩
  · simpa only [div_one] using hd1.hasDerivWithinAt
  · exact hd2.hasDerivWithinAt.congr_deriv (by linarith)

/-- Sturm disconjugacy and zero simplicity on `(0, π/2)`: if `u` solves `-u'' + V u = E_u u`
strictly below a nodeless eigenfunction `g` of energy `E_g` (`E_u < E_g`), then every zero of
`u` in `(0, π/2)` is simple (`deriv u x₀ ≠ 0`) and `u` has at most one zero in `(0, π/2)`. -/
theorem schrodinger_at_most_one_zero_and_simple_of_lt_energy
    {V g u : ℝ → ℝ} {Eg Eu : ℝ} (hlt : Eu < Eg)
    (hV : ContinuousOn V (Ioo 0 (π / 2)))
    (hg : ContDiffOn ℝ 2 g (Ioo 0 (π / 2)))
    (hu : ContDiffOn ℝ 2 u (Ioo 0 (π / 2)))
    (hg_ode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp V g x = Eg * g x)
    (hu_ode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp V u x = Eu * u x)
    (hg_nz : ∀ x ∈ Ioo 0 (π / 2), g x ≠ 0)
    (hu_nz : ∃ x ∈ Ioo 0 (π / 2), u x ≠ 0) :
    (∀ x ∈ Ioo 0 (π / 2), u x = 0 → deriv u x ≠ 0) ∧
      Set.Subsingleton {x ∈ Ioo 0 (π / 2) | u x = 0} := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hu_nz
  obtain ⟨hx₀_lo, hx₀_hi⟩ := Set.mem_Ioo.mp hx₀
  have hnot_eqOn : ∀ a b, 0 < a → a < b → b < π / 2 → ¬ EqOn u 0 (Ioo a b) := by
    intro a b ha hab hb heq
    set c := min a (x₀ / 2)
    set d := max b ((x₀ + π / 2) / 2)
    have hc_pos : 0 < c := lt_min ha (by linarith)
    have hd_lt : d < π / 2 := max_lt hb (by linarith)
    have hsl := isSturmLiouvilleSolOn_of_schrodingerOp hu hu_ode hc_pos hd_lt
    have hm_ioo : (a + b) / 2 ∈ Ioo a b := Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
    have hm_cd : (a + b) / 2 ∈ Icc c d := Set.mem_Icc.mpr
      ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
    have hum : u ((a + b) / 2) = 0 := heq hm_ioo
    have hdum : deriv u ((a + b) / 2) = 0 := by
      have hev : u =ᶠ[𝓝 ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hm_ioo) heq
      rw [hev.deriv_eq, deriv_const]
    have hx₀_cd : x₀ ∈ Icc c d := Set.mem_Icc.mpr
      ⟨le_trans (min_le_right _ _) (by linarith),
       le_trans (by linarith) (le_max_right _ _)⟩
    have hq_cont : ContinuousOn (fun t ↦ Eu - V t) (Icc c d) :=
      continuousOn_const.sub (hV.mono fun t ht ↦ by
        rw [Set.mem_Icc] at ht
        exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩)
    have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hq_cont hsl
      hm_cd hum hdum
    exact hux₀ (hzero x₀ hx₀_cd).1
  refine ⟨?_, ?_⟩
  · intro x hx hux
    obtain ⟨hx_lo, hx_hi⟩ := Set.mem_Ioo.mp hx
    have hc_pos : 0 < x / 2 := by linarith
    have hd_lt : (x + π / 2) / 2 < π / 2 := by linarith
    have hcd : x / 2 < (x + π / 2) / 2 := by linarith
    have hsl := isSturmLiouvilleSolOn_of_schrodingerOp hu hu_ode hc_pos hd_lt
    have hq_cont : ContinuousOn (fun t ↦ Eu - V t) (Icc (x / 2) ((x + π / 2) / 2)) :=
      continuousOn_const.sub (hV.mono fun t ht ↦ by
        rw [Set.mem_Icc] at ht
        exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩)
    have hne_cd : ∃ t ∈ Icc (x / 2) ((x + π / 2) / 2), u t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot_eqOn (x / 2) ((x + π / 2) / 2) hc_pos hcd hd_lt
        fun t ht ↦ hall t (Ioo_subset_Icc_self ht)
    exact ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const hq_cont hsl hne_cd
      (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩ |> Ioo_subset_Icc_self) hux
  · intro a ha b hb
    rw [Set.mem_sep_iff, Set.mem_Ioo] at ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hsl_u := isSturmLiouvilleSolOn_of_schrodingerOp hu hu_ode ha.1.1 hb.1.2
      have hsl_g := isSturmLiouvilleSolOn_of_schrodingerOp hg hg_ode ha.1.1 hb.1.2
      have hsub_ioo : Icc a b ⊆ Ioo 0 (π / 2) := fun t ht ↦ by
        rw [Set.mem_Icc] at ht
        exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le ha.1.1 ht.1, lt_of_le_of_lt ht.2 hb.1.2⟩
      have hqu_cont : ContinuousOn (fun t ↦ Eu - V t) (Icc a b) :=
        continuousOn_const.sub (hV.mono hsub_ioo)
      have hqg_cont : ContinuousOn (fun t ↦ Eg - V t) (Icc a b) :=
        continuousOn_const.sub (hV.mono hsub_ioo)
      have hu_ex : ∃ t ∈ Icc a b, u t ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnot_eqOn a b ha.1.1 hab hb.1.2 fun t ht ↦ hall t (Ioo_subset_Icc_self ht)
      obtain ⟨t₀, ht₀, hut₀⟩ := hu_ex
      obtain ⟨t, ht, hgt⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hab
        continuousOn_const hqu_cont continuousOn_const hqg_cont
        (fun _ _ ↦ le_rfl) (fun t _ ↦ (sub_lt_sub_right hlt (V t)).le)
        hsl_u hsl_g ha.2 hb.2 ⟨t₀, ht₀, sub_lt_sub_right hlt (V t₀), hut₀⟩
      exact False.elim (hg_nz t (hsub_ioo (Ioo_subset_Icc_self ht)) hgt)
    · rfl
    · have hsl_u := isSturmLiouvilleSolOn_of_schrodingerOp hu hu_ode hb.1.1 ha.1.2
      have hsl_g := isSturmLiouvilleSolOn_of_schrodingerOp hg hg_ode hb.1.1 ha.1.2
      have hsub_ioo : Icc b a ⊆ Ioo 0 (π / 2) := fun t ht ↦ by
        rw [Set.mem_Icc] at ht
        exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hb.1.1 ht.1, lt_of_le_of_lt ht.2 ha.1.2⟩
      have hqu_cont : ContinuousOn (fun t ↦ Eu - V t) (Icc b a) :=
        continuousOn_const.sub (hV.mono hsub_ioo)
      have hqg_cont : ContinuousOn (fun t ↦ Eg - V t) (Icc b a) :=
        continuousOn_const.sub (hV.mono hsub_ioo)
      have hu_ex : ∃ t ∈ Icc b a, u t ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnot_eqOn b a hb.1.1 hba ha.1.2 fun t ht ↦ hall t (Ioo_subset_Icc_self ht)
      obtain ⟨t₀, ht₀, hut₀⟩ := hu_ex
      obtain ⟨t, ht, hgt⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hba
        continuousOn_const hqu_cont continuousOn_const hqg_cont
        (fun _ _ ↦ le_rfl) (fun t _ ↦ (sub_lt_sub_right hlt (V t)).le)
        hsl_u hsl_g hb.2 ha.2 ⟨t₀, ht₀, sub_lt_sub_right hlt (V t₀), hut₀⟩
      exact False.elim (hg_nz t (hsub_ioo (Ioo_subset_Icc_self ht)) hgt)

private lemma sign_const_on_Icc_of_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hnz : ∀ z ∈ Icc a b, f z ≠ 0) :
    (0 < f a ∧ 0 < f b) ∨ (f a < 0 ∧ f b < 0) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  rcases lt_or_gt_of_ne (hnz a ha_mem) with ha_neg | ha_pos
  · right
    refine ⟨ha_neg, lt_of_le_of_ne ?_ (hnz b hb_mem)⟩
    by_contra! hb_pos
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo hab hf ⟨ha_neg, hb_pos⟩
    exact hnz z (Ioo_subset_Icc_self hz) hfz
  · left
    refine ⟨ha_pos, lt_of_le_of_ne ?_ (hnz b hb_mem).symm⟩
    by_contra! hb_neg
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' hab hf ⟨hb_neg, ha_pos⟩
    exact hnz z (Ioo_subset_Icc_self hz) hfz

/-- Simple-root subsingleton nodelessness criterion on `[-1, 1]`:
if `P : ℝ[X]` has at most one root in `(-1, 1)` and every root in `(-1, 1)` is simple, then `P`
has no roots in `[-1, 1]` iff `0 < P.eval (-1) * P.eval 1`. -/
theorem poly_ne_zeroOn_Icc_iff_mul_endpoint_pos {P : ℝ[X]}
    (hsimp : ∀ z ∈ Ioo (-1 : ℝ) 1, P.eval z = 0 → P.derivative.eval z ≠ 0)
    (hsub : Set.Subsingleton {z ∈ Ioo (-1 : ℝ) 1 | P.eval z = 0}) :
    (∀ z ∈ Icc (-1 : ℝ) 1, P.eval z ≠ 0) ↔ 0 < P.eval (-1) * P.eval 1 := by
  constructor
  · intro hnz
    rcases sign_const_on_Icc_of_ne_zero (by norm_num : (-1 : ℝ) ≤ 1)
        P.continuous.continuousOn hnz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos h1 h2
    · exact mul_pos_of_neg_of_neg h1 h2
  · intro hpos z hz hPz
    rw [Set.mem_Icc] at hz
    have hm1_ne : P.eval (-1) ≠ 0 := fun h ↦ by simp [h] at hpos
    have hp1_ne : P.eval 1 ≠ 0 := fun h ↦ by simp [h] at hpos
    have hz_lo : -1 < z := lt_of_le_of_ne hz.1 (fun h ↦ hm1_ne (h ▸ hPz))
    have hz_hi : z < 1 := lt_of_le_of_ne hz.2 (fun h ↦ hp1_ne (h ▸ hPz))
    have hz_ioo : z ∈ Ioo (-1 : ℝ) 1 := Set.mem_Ioo.mpr ⟨hz_lo, hz_hi⟩
    set d := P.derivative.eval z
    have hd_ne : d ≠ 0 := hsimp z hz_ioo hPz
    have htend : Tendsto (slope (fun t ↦ P.eval t) z) (𝓝[≠] z) (𝓝 d) :=
      hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt z)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (|d| / 2)
      (half_pos (abs_pos.mpr hd_ne))
    set η := min (δ / 2) (min ((z + 1) / 2) ((1 - z) / 2))
    have hη_pos : 0 < η :=
      lt_min (half_pos hδ_pos) (lt_min (by linarith) (by linarith))
    have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hzm_gt : -1 < z - η := by
      have : η ≤ (z + 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hzp_lt : z + η < 1 := by
      have : η ≤ (1 - z) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    have hslope_m : |(P.eval (z - η) - P.eval z) / ((z - η) - z) - d| < |d| / 2 := by
      have h := hδ (x := z - η) (by simp [hη_pos.ne'])
        (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt_δ)
      rwa [slope_def_field, Real.dist_eq] at h
    have hslope_p : |(P.eval (z + η) - P.eval z) / ((z + η) - z) - d| < |d| / 2 := by
      have h := hδ (x := z + η) (by simp [hη_pos.ne'])
        (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt_δ)
      rwa [slope_def_field, Real.dist_eq] at h
    have hno_left : ∀ w ∈ Icc (-1 : ℝ) (z - η), P.eval w ≠ 0 := by
      intro w hw hPw
      rw [Set.mem_Icc] at hw
      have hne_m1 : -1 < w := lt_of_le_of_ne hw.1 (fun h ↦ hm1_ne (h ▸ hPw))
      have hw_ioo : w ∈ Ioo (-1 : ℝ) 1 := Set.mem_Ioo.mpr ⟨hne_m1, by linarith [hw.2]⟩
      have heq := hsub ⟨hw_ioo, hPw⟩ ⟨hz_ioo, hPz⟩
      linarith
    have hno_right : ∀ w ∈ Icc (z + η) 1, P.eval w ≠ 0 := by
      intro w hw hPw
      rw [Set.mem_Icc] at hw
      have hne_p1 : w < 1 := lt_of_le_of_ne hw.2 (fun h ↦ hp1_ne (h ▸ hPw))
      have hw_ioo : w ∈ Ioo (-1 : ℝ) 1 := Set.mem_Ioo.mpr ⟨by linarith [hw.1], hne_p1⟩
      have heq := hsub ⟨hw_ioo, hPw⟩ ⟨hz_ioo, hPz⟩
      linarith
    have hsign_L := sign_const_on_Icc_of_ne_zero hzm_gt.le P.continuous.continuousOn hno_left
    have hsign_R := sign_const_on_Icc_of_ne_zero hzp_lt.le P.continuous.continuousOn hno_right
    rw [hPz, sub_zero, show (z - η) - z = -η by ring] at hslope_m
    rw [hPz, sub_zero, show (z + η) - z = η by ring] at hslope_p
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · have had : |d| = -d := abs_of_neg hd_neg
      have hqm : P.eval (z - η) / (-η) < 0 := by linarith [(abs_lt.mp hslope_m).2]
      have hqp : P.eval (z + η) / η < 0 := by linarith [(abs_lt.mp hslope_p).2]
      have hvm : 0 < P.eval (z - η) := by
        have := mul_pos_of_neg_of_neg hqm (neg_neg_of_pos hη_pos)
        rwa [div_mul_cancel₀ _ (neg_ne_zero.mpr hη_pos.ne')] at this
      have hvp : P.eval (z + η) < 0 := by
        have := mul_neg_of_neg_of_pos hqp hη_pos
        rwa [div_mul_cancel₀ _ hη_pos.ne'] at this
      have hm1_pos : 0 < P.eval (-1) := by
        rcases hsign_L with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact False.elim (lt_asymm hvm h2)
      have hp1_neg : P.eval 1 < 0 := by
        rcases hsign_R with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (lt_asymm h1 hvp)
        · exact h2
      linarith [mul_neg_of_pos_of_neg hm1_pos hp1_neg]
    · have had : |d| = d := abs_of_pos hd_pos
      have hqm : 0 < P.eval (z - η) / (-η) := by linarith [(abs_lt.mp hslope_m).1]
      have hqp : 0 < P.eval (z + η) / η := by linarith [(abs_lt.mp hslope_p).1]
      have hvm : P.eval (z - η) < 0 := by
        have := mul_neg_of_pos_of_neg hqm (neg_neg_of_pos hη_pos)
        rwa [div_mul_cancel₀ _ (neg_ne_zero.mpr hη_pos.ne')] at this
      have hvp : 0 < P.eval (z + η) := by
        have := mul_pos hqp hη_pos
        rwa [div_mul_cancel₀ _ hη_pos.ne'] at this
      have hm1_neg : P.eval (-1) < 0 := by
        rcases hsign_L with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact False.elim (lt_asymm hvm h2)
        · exact h1
      have hp1_pos : 0 < P.eval 1 := by
        rcases hsign_R with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact False.elim (lt_asymm h1 hvp)
      linarith [mul_neg_of_neg_of_pos hm1_neg hp1_pos]

/-- Transfers nodelessness, simple-root, and subsingleton properties from an analytic function
`W(x) = c(x) * P.eval (cos 2x)` on `(0, π/2)` to the polynomial `P` on `[-1, 1]`. -/
theorem poly_nodeless_Icc_of_wronskian_factor {W c : ℝ → ℝ} {P : ℝ[X]}
    (hW_eq : ∀ x ∈ Ioo 0 (π / 2), W x = c x * P.eval (Real.cos (2 * x)))
    (hc_cd : ∀ x ∈ Ioo 0 (π / 2), DifferentiableAt ℝ c x)
    (hsimp_x : ∀ x ∈ Ioo 0 (π / 2), W x = 0 → deriv W x ≠ 0)
    (hsub_x : Set.Subsingleton {x ∈ Ioo 0 (π / 2) | W x = 0}) :
    (∀ z ∈ Icc (-1 : ℝ) 1, P.eval z ≠ 0) ↔ 0 < P.eval (-1) * P.eval 1 := by
  refine poly_ne_zeroOn_Icc_iff_mul_endpoint_pos ?_ ?_
  · intro z hz hPz
    obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
    have hWx : W x = 0 := by rw [hW_eq x hx, hPz, mul_zero]
    have hderiv_W : deriv W x =
        c x * (P.derivative.eval (Real.cos (2 * x)) * (-2 * Real.sin (2 * x))) := by
      have hev : W =ᶠ[𝓝 x] fun t ↦ c t * P.eval (Real.cos (2 * t)) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hx) hW_eq
      have hP_d : HasDerivAt (fun t ↦ P.eval (Real.cos (2 * t)))
          (P.derivative.eval (Real.cos (2 * x)) * (-2 * Real.sin (2 * x))) x := by
        simpa [Function.comp_def, deriv_cos2] using (P.hasDerivAt (Real.cos (2 * x))).comp x
          ((contDiffAt_cos2 x).differentiableAt (by norm_num)).hasDerivAt
      rw [hev.deriv_eq, ((hc_cd x hx).hasDerivAt.fun_mul hP_d).deriv, hPz]
      ring
    have hne := hsimp_x x hx hWx
    rw [hderiv_W] at hne
    intro hPd
    exact hne (by simp [hPd])
  · intro z₁ hz₁ z₂ hz₂
    rw [Set.mem_sep_iff] at hz₁ hz₂
    obtain ⟨hz₁, hP1⟩ := hz₁
    obtain ⟨hz₂, hP2⟩ := hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz₁
    obtain ⟨x₂, hx₂, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz₂
    have hx_eq := hsub_x ⟨hx₁, by rw [hW_eq x₁ hx₁, hP1, mul_zero]⟩
      ⟨hx₂, by rw [hW_eq x₂ hx₂, hP2, mul_zero]⟩
    rw [hx_eq]

/-! ### 2. Iterated Derivatives of `(1 - X)^N (1 + X)^M P_k^{(N,M)}` (Eqs. (4.5) & (6.36)) -/

private lemma iterate_derivative_C_mul {K : Type*} [CommRing K] (c : K) (P : K[X]) :
    ∀ k : ℕ, derivative^[k] (C c * P) = C c * derivative^[k] P
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_derivative_C_mul c P k, derivative_C_mul]

private lemma jacobiPoly_mul_pow_derivative_one (N M k : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ((1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
        Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k).derivative =
      C (-2 * ((k : ℝ) + 1)) * (1 - X : ℝ[X]) ^ (N - 1) * (1 + X : ℝ[X]) ^ (M - 1) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  set Q := Polynomial.jacobiPoly ℝ (N' : ℝ) (M' : ℝ) (k + 1)
  set P := Polynomial.jacobiPoly ℝ ((N' + 1 : ℕ) : ℝ) ((M' + 1 : ℕ) : ℝ) k
  have hQ_der : Q.derivative = C (((k : ℝ) + (N' : ℝ) + (M' : ℝ) + 2) / 2) * P := by
    have hd := Polynomial.derivative_jacobiPoly_succ ℝ (N' : ℝ) (M' : ℝ) k
    simpa [Q, P, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hd
  have hQ_ode := Polynomial.jacobiPoly_ode ℝ (N' : ℝ) (M' : ℝ) (k + 1)
  change (1 - X ^ 2) * Q.derivative.derivative +
    (C ((M' : ℝ) - (N' : ℝ)) - C ((N' : ℝ) + (M' : ℝ) + 2) * X) * Q.derivative +
    C (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (N' : ℝ) + (M' : ℝ) + 1)) * Q = 0 at hQ_ode
  set c : ℝ := ((k : ℝ) + (N' : ℝ) + (M' : ℝ) + 2) / 2
  have hc_ne : c ≠ 0 := by positivity
  have hQ_dd : Q.derivative.derivative = C c * P.derivative := by
    rw [hQ_der, derivative_C_mul]
  rw [hQ_dd, hQ_der] at hQ_ode
  have hcleared : C c * ((1 - X ^ 2) * P.derivative +
      (C ((M' : ℝ) - (N' : ℝ)) - C ((N' : ℝ) + (M' : ℝ) + 2) * X) * P +
      C (2 * ((k : ℝ) + 1)) * Q) = 0 := by
    have hmul : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (N' : ℝ) + (M' : ℝ) + 1)) =
        c * (2 * ((k : ℝ) + 1)) := by
      dsimp only [c]
      push_cast
      ring
    rw [hmul, map_mul] at hQ_ode
    linear_combination hQ_ode
  have hP_rel : (1 - X ^ 2) * P.derivative +
      (C ((M' : ℝ) - (N' : ℝ)) - C ((N' : ℝ) + (M' : ℝ) + 2) * X) * P =
      C (-2 * ((k : ℝ) + 1)) * Q := by
    have h0 := (mul_eq_zero.mp hcleared).resolve_left (C_ne_zero.mpr hc_ne)
    simp only [map_neg, map_mul, map_ofNat] at h0 ⊢
    linear_combination h0
  have hd1 : ((1 - X : ℝ[X]) ^ (N' + 1)).derivative =
      -C ((N' + 1 : ℕ) : ℝ) * (1 - X : ℝ[X]) ^ N' := by
    rw [derivative_pow, show (1 - X : ℝ[X]).derivative = -1 by simp, Nat.add_sub_cancel]
    ring
  have hd2 : ((1 + X : ℝ[X]) ^ (M' + 1)).derivative =
      C ((M' + 1 : ℕ) : ℝ) * (1 + X : ℝ[X]) ^ M' := by
    rw [derivative_pow, show (1 + X : ℝ[X]).derivative = 1 by simp, Nat.add_sub_cancel]
    ring
  have h1X : (1 - X : ℝ[X]) ^ (N' + 1) = (1 - X : ℝ[X]) ^ N' * (1 - X) := by rw [pow_succ]
  have h2X : (1 + X : ℝ[X]) ^ (M' + 1) = (1 + X : ℝ[X]) ^ M' * (1 + X) := by rw [pow_succ]
  rw [derivative_mul, derivative_mul, hd1, hd2, h1X, h2X]
  have hfac : (-C ((N' + 1 : ℕ) : ℝ) * (1 - X) ^ N' * ((1 + X) ^ M' * (1 + X)) +
      (1 - X) ^ N' * (1 - X) * (C ((M' + 1 : ℕ) : ℝ) * (1 + X) ^ M')) * P +
      (1 - X) ^ N' * (1 - X) * ((1 + X) ^ M' * (1 + X)) * P.derivative =
      (1 - X) ^ N' * (1 + X) ^ M' *
        ((1 - X ^ 2) * P.derivative +
          (C ((M' : ℝ) - (N' : ℝ)) - C ((N' : ℝ) + (M' : ℝ) + 2) * X) * P) := by
    simp only [map_sub, map_add, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [hfac, hP_rel]
  ring

/-- Koekoek–Swarttouw / GGM iterated derivative formula (Eqs. (4.5) & (6.36)):
`d^l/dX^l ((1 - X)^N (1 + X)^M P_k^{(N,M)}(X)) =`
`(-2)^l (k + l)_l (1 - X)^{N - l} (1 + X)^{M - l} P_{k + l}^{(N - l, M - l)}(X)`. -/
theorem jacobiPoly_mul_pow_iteratedDeriv (l N M k : ℕ) (hlN : l ≤ N) (hlM : l ≤ M) :
    derivative^[l] ((1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
        Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k) =
      C ((-2 : ℝ) ^ l * Polynomial.paraJacobiFalling ℝ (k + l) l) *
        (1 - X : ℝ[X]) ^ (N - l) * (1 + X : ℝ[X]) ^ (M - l) *
        Polynomial.jacobiPoly ℝ ((N - l : ℕ) : ℝ) ((M - l : ℕ) : ℝ) (k + l) := by
  induction l generalizing N M k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, Polynomial.paraJacobiFalling_def]
    simp
  | succ l ih =>
    rw [Function.iterate_succ_apply,
      jacobiPoly_mul_pow_derivative_one N M k (by omega) (by omega)]
    simp only [mul_assoc]
    rw [iterate_derivative_C_mul]
    simp only [← mul_assoc]
    rw [ih (N - 1) (M - 1) (k + 1) (by omega) (by omega),
      show N - 1 - l = N - (l + 1) by omega,
      show M - 1 - l = M - (l + 1) by omega,
      show k + 1 + l = k + (l + 1) by omega]
    simp only [← mul_assoc]
    rw [← map_mul]
    congr 3
    rw [Polynomial.paraJacobiFalling_def, Polynomial.paraJacobiFalling_def]
    simp only [Nat.descFactorial_succ, pow_succ]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : l ≤ k + (l + 1))]
    push_cast
    ring

/-! ### 3. Polynomial Wronskians, Exact Degrees, and `L²((-1, 1), μ)` Orthogonality -/

/-- The `m × m` polynomial Wronskian matrix of `Q : Fin m → K[X]`, with `(i, j)` entry
`derivative^[i.val] (Q j)`. -/
def polyWronskianMatrix {K : Type*} [CommRing K] {m : ℕ} (Q : Fin m → K[X]) :
    Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i j ↦ derivative^[i.val] (Q j)

/-- Definitional formula for `polyWronskianMatrix`. -/
theorem polyWronskianMatrix_def {K : Type*} [CommRing K] {m : ℕ} (Q : Fin m → K[X]) :
    polyWronskianMatrix Q = Matrix.of fun i j ↦ derivative^[i.val] (Q j) :=
  rfl

/-- Polynomial Wronskian `W(Q₀, ..., Q_{m-1}) ∈ K[X]`. -/
def polyWronskian {K : Type*} [CommRing K] {m : ℕ} (Q : Fin m → K[X]) : K[X] :=
  (polyWronskianMatrix Q).det

/-- Definitional formula for `polyWronskian`. -/
theorem polyWronskian_def {K : Type*} [CommRing K] {m : ℕ} (Q : Fin m → K[X]) :
    polyWronskian Q = (polyWronskianMatrix Q).det :=
  rfl

private lemma iterate_deriv_poly_eval (P : ℝ[X]) :
    ∀ (k : ℕ) (z : ℝ), deriv^[k] (fun t : ℝ ↦ P.eval t) z = (derivative^[k] P).eval z
  | 0, _ => rfl
  | k + 1, z => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show deriv (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.derivative.eval t from
        funext (deriv_poly_eval P),
      iterate_deriv_poly_eval P.derivative k z]

/-- Pointwise evaluation of `polyWronskian Q` at `z : ℝ` equals `ODE.analyticWronskian`. -/
theorem eval_polyWronskian {m : ℕ} (Q : Fin m → ℝ[X]) (z : ℝ) :
    (polyWronskian Q).eval z = ODE.analyticWronskian (fun j t ↦ (Q j).eval t) z := by
  rw [polyWronskian_def, ODE.analyticWronskian_def]
  have hdet : (polyWronskianMatrix Q).det.eval z =
      ((polyWronskianMatrix Q).map (evalRingHom z)).det :=
    RingHom.map_det (evalRingHom z) (polyWronskianMatrix Q)
  rw [hdet]
  congr 1
  ext i j
  simp [polyWronskianMatrix_def, iterate_deriv_poly_eval]

private lemma natDegree_and_leadingCoeff_iterate_derivative {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (k : ℕ) (hk : k ≤ P.natDegree) :
    (derivative^[k] P).natDegree = P.natDegree - k ∧
      (derivative^[k] P).leadingCoeff =
        P.leadingCoeff * ((Nat.descFactorial P.natDegree k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hdeg, hlc⟩ := ih (by omega)
    have hpos : 0 < (derivative^[k] P).natDegree := by omega
    rw [Function.iterate_succ_apply', natDegree_derivative, hdeg,
      show P.natDegree - k - 1 = P.natDegree - (k + 1) by omega]
    refine ⟨rfl, ?_⟩
    rw [leadingCoeff_derivative, hlc, hdeg, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega)]
    ring

/-- Polynomial representation of falling factorial `(X)_k = X (X - 1) ⋯ (X - k + 1)`. -/
def fallingPoly (K : Type*) [CommRing K] : ℕ → K[X]
  | 0 => 1
  | k + 1 => fallingPoly K k * (X - C (k : K))

/-- Evaluation of `fallingPoly K k` at a natural number `n` equals the descending factorial
`Nat.descFactorial n k`. -/
theorem eval_fallingPoly_nat {K : Type*} [CommRing K] (n k : ℕ) :
    (fallingPoly K k).eval (n : K) = ((Nat.descFactorial n k : ℕ) : K) := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
    rcases le_or_gt k n with hkn | hnk
    · rw [Nat.cast_mul, Nat.cast_sub hkn]
      ring
    · have h0 : Nat.descFactorial n k = 0 := Nat.descFactorial_of_lt hnk
      simp [h0]

/-- `fallingPoly K k` is monic of exact degree `k` over any nontrivial commutative ring `K`. -/
theorem natDegree_fallingPoly {K : Type*} [CommRing K] [Nontrivial K] (k : ℕ) :
    (fallingPoly K k).natDegree = k ∧ (fallingPoly K k).Monic := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly]
    have hm : (X - C (k : K)).Monic := monic_X_sub_C _
    refine ⟨?_, ih.2.mul hm⟩
    rw [ih.2.natDegree_mul' hm.ne_zero, ih.1, natDegree_X_sub_C]

/-- Determinant of a matrix whose `(i, j)` entries are `P_i.eval (x_j)` for monic degree-`i`
polynomials `P_i` equals the Vandermonde determinant `∏_{i < j} (x_j - x_i)`. -/
theorem det_eval_monic_eq_vandermonde {K : Type*} [CommRing K] {m : ℕ}
    (P : Fin m → K[X]) (hdeg : ∀ i : Fin m, (P i).natDegree = i.val)
    (hmon : ∀ i : Fin m, (P i).Monic) (x : Fin m → K) :
    (Matrix.of fun i j : Fin m ↦ (P i).eval (x j)).det =
      (Matrix.vandermonde x).det := by
  let L : Matrix (Fin m) (Fin m) K := Matrix.of fun i r : Fin m ↦
    if r.val ≤ i.val then (P i).coeff r.val else 0
  have hmul : Matrix.transpose (Matrix.of fun i j : Fin m ↦ (P i).eval (x j)) =
      Matrix.vandermonde x * Matrix.transpose L := by
    ext j i
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.vandermonde_apply,
      Matrix.of_apply, L]
    rw [eval_eq_sum_range, hdeg i, ← sum_fin_filter_eq_range i]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · ring
    · ring
  have htri : L.BlockTriangular OrderDual.toDual := by
    intro i r hir
    have hlt : i.val < r.val := OrderDual.toDual_lt_toDual.mp hir
    have hnot : ¬ r ≤ i := fun h ↦ by omega
    simp [L, hnot]
  have hLdet : L.det = 1 := by
    refine (Matrix.det_of_isUpperTriangular htri).trans (Finset.prod_eq_one fun i _ ↦ ?_)
    change (if i.val ≤ i.val then (P i).coeff i.val else 0) = 1
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), ← hdeg i]
    exact (hmon i).leadingCoeff
  rw [← Matrix.det_transpose, hmul, Matrix.det_mul, Matrix.det_transpose, hLdet, mul_one]
where
  sum_fin_filter_eq_range (i : Fin m) (F : ℕ → K) :
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val ≤ i.val), F r.val =
        ∑ r ∈ Finset.range (i.val + 1), F r :=
    Finset.sum_nbij (fun r : Fin m ↦ r.val)
      (fun _ hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2))
      (fun _ _ _ _ ↦ Fin.ext)
      (fun r hr ↦ by
        have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact ⟨⟨r, lt_of_le_of_lt hr' i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Exact degree and nonzero leading coefficient of `polyWronskian Q` when `Q : Fin m → K[X]`
has pairwise distinct degrees with `m - 1 ≤ (Q j).natDegree`. -/
theorem natDegree_and_leadingCoeff_polyWronskian {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (Q : Fin m → K[X]) (hQ : ∀ j, Q j ≠ 0)
    (hmin : ∀ j, m - 1 ≤ (Q j).natDegree)
    (hinj : Function.Injective (fun j ↦ (Q j).natDegree)) :
    polyWronskian Q ≠ 0 ∧
      (polyWronskian Q).natDegree = (∑ j, (Q j).natDegree) - m * (m - 1) / 2 := by
  have hsum_i : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]
  have hle_sum : m * (m - 1) / 2 ≤ ∑ j : Fin m, (Q j).natDegree := by
    rw [← hsum_i]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · calc
        ∑ i : Fin m, i.val ≤ ∑ _ : Fin m, (m - 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt i.isLt
        _ ≤ ∑ j : Fin m, (Q j).natDegree :=
          Finset.sum_le_sum fun j _ ↦ hmin j
  set D : ℕ := (∑ j : Fin m, (Q j).natDegree) - m * (m - 1) / 2
  have hterm_deg : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, derivative^[i.val] (Q (σ i))).natDegree ≤ D ∧
      (∏ i : Fin m, derivative^[i.val] (Q (σ i))).coeff D =
        (∏ j : Fin m, (Q j).leadingCoeff) *
          ∏ i : Fin m, ((Nat.descFactorial (Q (σ i)).natDegree i.val : ℕ) : K) := by
    intro σ
    have hi_prop : ∀ i : Fin m,
        derivative^[i.val] (Q (σ i)) ≠ 0 ∧
        (derivative^[i.val] (Q (σ i))).natDegree = (Q (σ i)).natDegree - i.val ∧
        (derivative^[i.val] (Q (σ i))).leadingCoeff =
          (Q (σ i)).leadingCoeff * ((Nat.descFactorial (Q (σ i)).natDegree i.val : ℕ) : K) := by
      intro i
      have hle : i.val ≤ (Q (σ i)).natDegree := le_trans (Nat.le_pred_of_lt i.isLt) (hmin (σ i))
      obtain ⟨hd, hlc⟩ := natDegree_and_leadingCoeff_iterate_derivative (Q (σ i)) i.val hle
      have hne : derivative^[i.val] (Q (σ i)) ≠ 0 := by
        intro h0
        rw [h0, leadingCoeff_zero] at hlc
        have h1 : (Q (σ i)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hQ (σ i))
        have h2 : ((Nat.descFactorial (Q (σ i)).natDegree i.val : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hle))
        exact mul_ne_zero h1 h2 hlc.symm
      exact ⟨hne, hd, hlc⟩
    have hdeg_prod : (∏ i : Fin m, derivative^[i.val] (Q (σ i))).natDegree = D := by
      rw [natDegree_prod _ _ fun i _ ↦ (hi_prop i).1]
      have hsub_sum : ∑ i : Fin m, ((Q (σ i)).natDegree - i.val) = D := by
        have h1 : ∀ i : Fin m, i.val ≤ (Q (σ i)).natDegree := fun i ↦
          le_trans (Nat.le_pred_of_lt i.isLt) (hmin (σ i))
        have hsub_z : ((∑ i : Fin m, ((Q (σ i)).natDegree - i.val) : ℕ) : ℤ) = (D : ℤ) := by
          rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (h1 i)]
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ fun j : Fin m ↦ ((Q j).natDegree : ℤ),
            ← Nat.cast_sum (s := Finset.univ) (fun j : Fin m ↦ (Q j).natDegree),
            ← Nat.cast_sum (s := Finset.univ) (fun i : Fin m ↦ i.val), hsum_i,
            Nat.cast_sub hle_sum]
        exact Nat.cast_injective hsub_z
      exact Finset.sum_congr rfl (fun i _ ↦ (hi_prop i).2.1) |>.trans hsub_sum
    refine ⟨hdeg_prod.le, ?_⟩
    rw [← hdeg_prod, ← leadingCoeff, leadingCoeff_prod]
    simp_rw [(hi_prop _).2.2]
    rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _ (fun j ↦ (Q j).leadingCoeff) (fun _ ↦ rfl)]
  have hdet_eq : polyWronskian Q =
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, derivative^[i.val] (Q (σ i)) := by
    rw [polyWronskian_def, ← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, polyWronskianMatrix_def, Matrix.of_apply, Units.smul_def]
  have hdeg_le : (polyWronskian Q).natDegree ≤ D := by
    rw [hdet_eq]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    exact (natDegree_smul_le _ _).trans (hterm_deg σ).1
  have hcoeff_D : (polyWronskian Q).coeff D =
      (∏ j : Fin m, (Q j).leadingCoeff) *
        (Matrix.vandermonde (fun j : Fin m ↦ ((Q j).natDegree : K))).det := by
    rw [hdet_eq, ← Polynomial.lcoeff_apply (R := K) D, map_sum]
    simp_rw [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul, (hterm_deg _).2]
    have hvan : ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : K) *
          ((∏ j : Fin m, (Q j).leadingCoeff) *
            ∏ i : Fin m, ((Nat.descFactorial (Q (σ i)).natDegree i.val : ℕ) : K)) =
        (∏ j : Fin m, (Q j).leadingCoeff) *
          (Matrix.of fun i j : Fin m ↦
            ((Nat.descFactorial (Q j).natDegree i.val : ℕ) : K)).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
      ring
    rw [hvan]
    congr 1
    have hmat : (Matrix.of fun i j : Fin m ↦
        ((Nat.descFactorial (Q j).natDegree i.val : ℕ) : K)) =
        Matrix.of fun i j : Fin m ↦ (fallingPoly K i.val).eval ((Q j).natDegree : K) :=
      Matrix.ext fun i j ↦ (eval_fallingPoly_nat (K := K) (Q j).natDegree i.val).symm
    rw [hmat]
    exact det_eval_monic_eq_vandermonde (fun i : Fin m ↦ fallingPoly K i.val)
      (fun i ↦ (natDegree_fallingPoly i.val).1) (fun i ↦ (natDegree_fallingPoly i.val).2)
      (fun j ↦ ((Q j).natDegree : K))
  have hcoeff_ne : (polyWronskian Q).coeff D ≠ 0 := by
    rw [hcoeff_D, Matrix.det_vandermonde]
    refine mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ leadingCoeff_ne_zero.mpr (hQ j))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (hinj.ne hij.symm))
  have hne0 : polyWronskian Q ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  exact ⟨hne0, le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_ne)⟩

private lemma wronskian_tdptGround_pair (A B : ℝ) (R₁ R₂ : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 (π / 2))
    (hR₁ : ContDiffAt ℝ 2 R₁ (Real.cos (2 * x)))
    (hR₂ : ContDiffAt ℝ 2 R₂ (Real.cos (2 * x))) :
    ODE.analyticWronskian
        ![fun t ↦ tdptGround A B t * R₁ (Real.cos (2 * t)),
          fun t ↦ tdptGround A B t * R₂ (Real.cos (2 * t))] x =
      tdptGround A B x ^ 2 * (-2 * Real.sin (2 * x)) *
        (R₁ (Real.cos (2 * x)) * deriv R₂ (Real.cos (2 * x)) -
          deriv R₁ (Real.cos (2 * x)) * R₂ (Real.cos (2 * x))) := by
  let F : Fin 2 → ℝ → ℝ := ![R₁, R₂]
  have hfn : ![fun t ↦ tdptGround A B t * R₁ (Real.cos (2 * t)),
      fun t ↦ tdptGround A B t * R₂ (Real.cos (2 * t))] =
      fun j t ↦ tdptGround A B t * F j (Real.cos (2 * t)) := by
    ext j t
    fin_cases j <;> rfl
  rw [hfn]
  have hmul := ODE.analyticWronskian_mul_left (m := 2) (g := tdptGround A B)
    (f := fun j t ↦ F j (Real.cos (2 * t)))
    ((contDiffAt_tdptGround A B hx).of_le le_top)
    (fun j ↦ by
      fin_cases j
      · exact (hR₁.comp x ((contDiffAt_cos2 x).of_le le_top)).of_le (by norm_num)
      · exact (hR₂.comp x ((contDiffAt_cos2 x).of_le le_top)).of_le (by norm_num))
  have hcomp := ODE.analyticWronskian_comp (f := F) ((contDiffAt_cos2 x).of_le le_top)
    (fun j ↦ by
      fin_cases j
      · exact hR₁
      · exact hR₂)
  rw [hmul, hcomp, deriv_cos2, ODE.analyticWronskian_two]
  simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- General `L²((-1, 1), μ)` orthogonality theorem for rational Darboux–Crum Jacobi extensions:
if `D` is nonvanishing on `[-1, 1]` and `Q₁, Q₂` yield eigenfunctions of `schrodingerOp V_ext`
on `(0, π/2)` with distinct eigenvalues `E₁ ≠ E₂`, then `Q₁` and `Q₂` are orthogonal on `(-1, 1)`
with respect to `(1 - z)^{N - m} (1 + z)^{M - m} / D(z)^2`. -/
theorem orthogonality_on_Ioo_neg_one_one {N M m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    {D Q₁ Q₂ : ℝ[X]} (hD : ∀ z ∈ Icc (-1 : ℝ) 1, D.eval z ≠ 0)
    {V_ext : ℝ → ℝ} {c₁ c₂ E₁ E₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hE : E₁ ≠ E₂)
    (hode₁ : ∀ x ∈ Ioo 0 (π / 2),
      ODE.schrodingerOp V_ext
        (fun t ↦ c₁ * tdptGround (N - m) (M - m) t *
          (Q₁.eval (Real.cos (2 * t)) / D.eval (Real.cos (2 * t)))) x =
      E₁ * (c₁ * tdptGround (N - m) (M - m) x *
        (Q₁.eval (Real.cos (2 * x)) / D.eval (Real.cos (2 * x)))))
    (hode₂ : ∀ x ∈ Ioo 0 (π / 2),
      ODE.schrodingerOp V_ext
        (fun t ↦ c₂ * tdptGround (N - m) (M - m) t *
          (Q₂.eval (Real.cos (2 * t)) / D.eval (Real.cos (2 * t)))) x =
      E₂ * (c₂ * tdptGround (N - m) (M - m) x *
        (Q₂.eval (Real.cos (2 * x)) / D.eval (Real.cos (2 * x))))) :
    ∫ z in Ioo (-1 : ℝ) 1,
      ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2) *
        Q₁.eval z * Q₂.eval z = 0 := by
  let R₁ : ℝ → ℝ := fun z ↦ c₁ * (Q₁.eval z / D.eval z)
  let R₂ : ℝ → ℝ := fun z ↦ c₂ * (Q₂.eval z / D.eval z)
  let phi : ℝ → ℝ := tdptGround (N - m) (M - m)
  let ψ₁ : ℝ → ℝ := fun x ↦ phi x * R₁ (Real.cos (2 * x))
  let ψ₂ : ℝ → ℝ := fun x ↦ phi x * R₂ (Real.cos (2 * x))
  have hR_cd : ∀ (c : ℝ) (Q : ℝ[X]) (z : ℝ), z ∈ Icc (-1 : ℝ) 1 →
      ContDiffAt ℝ ⊤ (fun s ↦ c * (Q.eval s / D.eval s)) z := fun c Q z hz ↦
    contDiffAt_const.mul ((contDiffAt_poly_eval Q z).div (contDiffAt_poly_eval D z) (hD z hz))
  have hψ_cont : Continuous (fun x : ℝ ↦ ψ₁ x * ψ₂ x) := by
    have hNm : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
    have hMm : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
    have hphi_cont : Continuous phi :=
      ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).rpow_const
          fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).rpow_const
          fun _ ↦ Or.inr (by linarith))
    have hD_nz : ∀ x : ℝ, D.eval (Real.cos (2 * x)) ≠ 0 :=
      fun x ↦ hD _ (cos_two_mul_mem_Icc x)
    have hR1_cont : Continuous (fun x ↦ R₁ (Real.cos (2 * x))) :=
      continuous_const.mul ((Q₁.continuous.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div
        (D.continuous.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))) hD_nz)
    have hR2_cont : Continuous (fun x ↦ R₂ (Real.cos (2 * x))) :=
      continuous_const.mul ((Q₂.continuous.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div
        (D.continuous.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))) hD_nz)
    exact (hphi_cont.mul hR1_cont).mul (hphi_cont.mul hR2_cont)
  have hint_full : IntervalIntegrable (fun x ↦ ψ₁ x * ψ₂ x) volume 0 (π / 2) :=
    hψ_cont.intervalIntegrable 0 (π / 2)
  have hW_formula : ∀ x ∈ Ioo 0 (π / 2),
      ODE.analyticWronskian ![ψ₁, ψ₂] x =
        -2 * (1 - Real.cos (2 * x)) ^ (N - m + 1) * (1 + Real.cos (2 * x)) ^ (M - m + 1) *
          (c₁ * c₂ * (Q₁.eval (Real.cos (2 * x)) * Q₂.derivative.eval (Real.cos (2 * x)) -
            Q₁.derivative.eval (Real.cos (2 * x)) * Q₂.eval (Real.cos (2 * x))) /
            D.eval (Real.cos (2 * x)) ^ 2) := by
    intro x hx
    set z := Real.cos (2 * x)
    have hz_icc : z ∈ Icc (-1 : ℝ) 1 := cos_two_mul_mem_Icc x
    have hDz : D.eval z ≠ 0 := hD z hz_icc
    have hwr := wronskian_tdptGround_pair (N - m) (M - m) R₁ R₂ hx
      ((hR_cd c₁ Q₁ z hz_icc).of_le le_top) ((hR_cd c₂ Q₂ z hz_icc).of_le le_top)
    have hdR : ∀ (c : ℝ) (Q : ℝ[X]),
        deriv (fun s ↦ c * (Q.eval s / D.eval s)) z =
          c * ((Q.derivative.eval z * D.eval z - Q.eval z * D.derivative.eval z) /
            D.eval z ^ 2) := by
      intro c Q
      have hd := ((Q.hasDerivAt z).div (D.hasDerivAt z) hDz).const_mul c
      exact hd.deriv
    have hR_wr : R₁ z * deriv R₂ z - deriv R₁ z * R₂ z =
        c₁ * c₂ * (Q₁.eval z * Q₂.derivative.eval z - Q₁.derivative.eval z * Q₂.eval z) /
          D.eval z ^ 2 := by
      rw [hdR c₁ Q₁, hdR c₂ Q₂]
      dsimp only [R₁, R₂]
      field_simp [hDz]
      ring
    have h1 := one_sub_cos_two_mul_pos hx
    have h2 := one_add_cos_two_mul_pos hx
    have hs2 := sin_two_mul_pos_of_mem_Ioo hx
    have hsin2 : Real.sin (2 * x) =
        (1 - z) ^ (1 / 2 : ℝ) * (1 + z) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow h1.le h2.le,
        show (1 - z) * (1 + z) = Real.sin (2 * x) ^ 2 by
          have := Real.sin_sq_add_cos_sq (2 * x)
          dsimp only [z]
          linarith,
        ← Real.rpow_natCast (Real.sin (2 * x)) 2, ← Real.rpow_mul hs2.le]
      norm_num
    have hphi_sq : phi x ^ 2 =
        (1 - z) ^ (((N : ℝ) - (m : ℝ)) + 1 / 2) *
          (1 + z) ^ (((M : ℝ) - (m : ℝ)) + 1 / 2) := by
      rw [show phi x = tdptGround (N - m) (M - m) x from rfl, tdptGround_def, mul_pow,
        ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
      congr 2 <;> ring
    have hpre : phi x ^ 2 * (-2 * Real.sin (2 * x)) =
        -2 * (1 - z) ^ (N - m + 1) * (1 + z) ^ (M - m + 1) := by
      rw [hphi_sq, hsin2, ← Real.rpow_natCast (1 - z) (N - m + 1),
        ← Real.rpow_natCast (1 + z) (M - m + 1), Nat.cast_add, Nat.cast_sub hmN,
        Nat.cast_add, Nat.cast_sub hmM, Nat.cast_one]
      calc
        (1 - z) ^ (((N : ℝ) - (m : ℝ)) + 1 / 2) *
            (1 + z) ^ (((M : ℝ) - (m : ℝ)) + 1 / 2) *
            (-2 * ((1 - z) ^ (1 / 2 : ℝ) * (1 + z) ^ (1 / 2 : ℝ)))
          = -2 * (((1 - z) ^ (((N : ℝ) - (m : ℝ)) + 1 / 2) * (1 - z) ^ (1 / 2 : ℝ)) *
              ((1 + z) ^ (((M : ℝ) - (m : ℝ)) + 1 / 2) * (1 + z) ^ (1 / 2 : ℝ))) := by ring
        _ = -2 * (1 - z) ^ ((N : ℝ) - (m : ℝ) + 1) *
              (1 + z) ^ ((M : ℝ) - (m : ℝ) + 1) := by
            rw [← Real.rpow_add h1, ← Real.rpow_add h2,
              show (((N : ℝ) - (m : ℝ)) + 1 / 2) + 1 / 2 = (N : ℝ) - (m : ℝ) + 1 by ring,
              show (((M : ℝ) - (m : ℝ)) + 1 / 2) + 1 / 2 = (M : ℝ) - (m : ℝ) + 1 by ring]
            ring
    change ODE.analyticWronskian ![ψ₁, ψ₂] x = _
    rw [hwr, hpre, hR_wr]
  let G : ℝ → ℝ := fun z ↦
    c₁ * c₂ * (Q₁.eval z * Q₂.derivative.eval z - Q₁.derivative.eval z * Q₂.eval z) / D.eval z ^ 2
  have hG_cont : ContinuousOn G (Icc (-1 : ℝ) 1) :=
    (continuous_const.mul ((Q₁.continuous.mul Q₂.derivative.continuous).sub
      (Q₁.derivative.continuous.mul Q₂.continuous))).continuousOn.div
      (D.continuous.pow 2).continuousOn fun z hz ↦ pow_ne_zero 2 (hD z hz)
  obtain ⟨M_G, hM_G⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  have hW_bound : ∀ x ∈ Ioo 0 (π / 2),
      |ODE.analyticWronskian ![ψ₁, ψ₂] x| ≤
        2 * (1 - Real.cos (2 * x)) ^ (N - m + 1) * (1 + Real.cos (2 * x)) ^ (M - m + 1) * M_G := by
    intro x hx
    rw [hW_formula x hx, abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (pow_nonneg (one_sub_cos_two_mul_pos hx).le _),
      abs_of_nonneg (pow_nonneg (one_add_cos_two_mul_pos hx).le _)]
    have hMG : |G (Real.cos (2 * x))| ≤ M_G := by
      simpa [Real.norm_eq_abs] using hM_G (Real.cos (2 * x)) (cos_two_mul_mem_Icc x)
    exact mul_le_mul_of_nonneg_left hMG
      (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg (one_sub_cos_two_mul_pos hx).le _))
        (pow_nonneg (one_add_cos_two_mul_pos hx).le _))
  have hc2 : Continuous (fun x : ℝ ↦ Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hB_cont : Continuous (fun x : ℝ ↦
      2 * (1 - Real.cos (2 * x)) ^ (N - m + 1) * (1 + Real.cos (2 * x)) ^ (M - m + 1) * M_G) :=
    ((((continuous_const.sub hc2).pow _).const_mul 2).mul
      ((continuous_const.add hc2).pow _)).mul_const M_G
  have hW_lim_left : Tendsto (ODE.analyticWronskian ![ψ₁, ψ₂]) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim_B : Tendsto (fun x : ℝ ↦
        2 * (1 - Real.cos (2 * x)) ^ (N - m + 1) * (1 + Real.cos (2 * x)) ^ (M - m + 1) * M_G)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h0 : 2 * (1 - Real.cos (2 * (0 : ℝ))) ^ (N - m + 1) *
          (1 + Real.cos (2 * (0 : ℝ))) ^ (M - m + 1) * M_G = 0 := by
        simp [zero_pow (Nat.succ_ne_zero (N - m))]
      have ht := (hB_cont.continuousAt (x := 0)).tendsto
      rw [h0] at ht
      exact ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hlim_B.neg.mono_left nhdsWithin_le_nhds)
      (hlim_B.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with x hx
      linarith [(abs_le.mp (hW_bound x hx)).1]
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with x hx
      exact (abs_le.mp (hW_bound x hx)).2
  have hW_lim_right : Tendsto (ODE.analyticWronskian ![ψ₁, ψ₂]) (𝓝[<] (π / 2)) (𝓝 0) := by
    have hlim_B : Tendsto (fun x : ℝ ↦
        2 * (1 - Real.cos (2 * x)) ^ (N - m + 1) * (1 + Real.cos (2 * x)) ^ (M - m + 1) * M_G)
        (𝓝 (π / 2)) (𝓝 0) := by
      have h0 : 2 * (1 - Real.cos (2 * (π / 2))) ^ (N - m + 1) *
          (1 + Real.cos (2 * (π / 2))) ^ (M - m + 1) * M_G = 0 := by
        rw [show 2 * (π / 2) = π by ring, Real.cos_pi]
        simp [zero_pow (Nat.succ_ne_zero (M - m))]
      have ht := (hB_cont.continuousAt (x := π / 2)).tendsto
      rw [h0] at ht
      exact ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hlim_B.neg.mono_left nhdsWithin_le_nhds)
      (hlim_B.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with x hx
      linarith [(abs_le.mp (hW_bound x hx)).1]
    · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with x hx
      exact (abs_le.mp (hW_bound x hx)).2
  have hψ_cd : ∀ i : Fin 2, ∀ x ∈ Ioo 0 (π / 2), ContDiffAt ℝ 2 (![ψ₁, ψ₂] i) x := by
    intro i x hx
    have hz_icc : Real.cos (2 * x) ∈ Icc (-1 : ℝ) 1 := cos_two_mul_mem_Icc x
    fin_cases i
    · exact ((contDiffAt_tdptGround (N - m) (M - m) hx).mul
        ((hR_cd c₁ Q₁ _ hz_icc).comp x (contDiffAt_cos2 x))).of_le (by norm_num)
    · exact ((contDiffAt_tdptGround (N - m) (M - m) hx).mul
        ((hR_cd c₂ Q₂ _ hz_icc).comp x (contDiffAt_cos2 x))).of_le (by norm_num)
  have hψ₁_eq : ψ₁ = fun t ↦ c₁ * tdptGround (N - m) (M - m) t *
      (Q₁.eval (Real.cos (2 * t)) / D.eval (Real.cos (2 * t))) := by
    ext t
    dsimp only [ψ₁, phi, R₁]
    ring
  have hψ₂_eq : ψ₂ = fun t ↦ c₂ * tdptGround (N - m) (M - m) t *
      (Q₂.eval (Real.cos (2 * t)) / D.eval (Real.cos (2 * t))) := by
    ext t
    dsimp only [ψ₂, phi, R₂]
    ring
  have hW_deriv : ∀ x ∈ Ioo 0 (π / 2),
      HasDerivAt (ODE.analyticWronskian ![ψ₁, ψ₂]) ((E₁ - E₂) * (ψ₁ x * ψ₂ x)) x := by
    intro x hx
    have hd := ODE.hasDerivAt_analyticWronskian (f := ![ψ₁, ψ₂]) (x := x) fun j ↦ by
      simpa using hψ_cd j x hx
    refine hd.congr_deriv ?_
    have hdet2 : ((ODE.analyticWronskianMatrix ![ψ₁, ψ₂] x).updateRow (Fin.last 1)
        (fun j ↦ deriv^[2] (![ψ₁, ψ₂] j) x)).det =
        ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x := by
      simp [ODE.analyticWronskianMatrix_def, Matrix.det_fin_two]
      ring
    have ho1 : ODE.schrodingerOp V_ext ψ₁ x = E₁ * ψ₁ x := by
      rw [hψ₁_eq]
      exact hode₁ x hx
    have ho2 : ODE.schrodingerOp V_ext ψ₂ x = E₂ * ψ₂ x := by
      rw [hψ₂_eq]
      exact hode₂ x hx
    rw [ODE.schrodingerOp_def] at ho1 ho2
    have hcomb : ψ₁ x * (-deriv (deriv ψ₂) x + V_ext x * ψ₂ x) -
        ψ₂ x * (-deriv (deriv ψ₁) x + V_ext x * ψ₁ x) =
        ψ₁ x * (E₂ * ψ₂ x) - ψ₂ x * (E₁ * ψ₁ x) := by
      rw [ho1, ho2]
    rw [hdet2]
    linear_combination -hcomb
  have hint_eps : ∀ ε ∈ Ioo 0 (π / 4),
      (E₁ - E₂) * ∫ x in ε..(π / 2 - ε), ψ₁ x * ψ₂ x =
        ODE.analyticWronskian ![ψ₁, ψ₂] (π / 2 - ε) - ODE.analyticWronskian ![ψ₁, ψ₂] ε := by
    intro ε hε
    rw [Set.mem_Ioo] at hε
    have hsub : Icc ε (π / 2 - ε) ⊆ Ioo 0 (π / 2) := fun t ht ↦ by
      rw [Set.mem_Icc] at ht
      exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
    have hint_sub : IntervalIntegrable (fun x ↦ ψ₁ x * ψ₂ x) volume ε (π / 2 - ε) :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le (by linarith [hε.2]), Set.uIcc_of_le (by positivity)]
        exact Icc_subset_Icc hε.1.le (by linarith [hε.1]))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hW_deriv x (hsub (by rwa [Set.uIcc_of_le (by linarith [hε.2])] at hx)))
      (hint_sub.const_mul (E₁ - E₂))
    rwa [intervalIntegral.integral_const_mul] at hftc
  have htend_int : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(π / 2 - ε), ψ₁ x * ψ₂ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in (0 : ℝ)..(π / 2), ψ₁ x * ψ₂ x)) := by
    let F_int : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..y, ψ₁ x * ψ₂ x
    have hF_cont : Continuous F_int := by
      rw [continuous_iff_continuousAt]
      intro y
      have hd : HasDerivAt F_int (ψ₁ y * ψ₂ y) y :=
        intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 y)
          (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hψ_cont.continuousAt
      exact hd.continuousAt
    have heq_int : (fun ε : ℝ ↦ ∫ x in ε..(π / 2 - ε), ψ₁ x * ψ₂ x) =
        fun ε : ℝ ↦ F_int (π / 2 - ε) - F_int ε := by
      ext ε
      exact (intervalIntegral.integral_interval_sub_left
        (hψ_cont.intervalIntegrable 0 (π / 2 - ε))
        (hψ_cont.intervalIntegrable 0 ε)).symm
    rw [heq_int]
    have hsub_t : Tendsto (fun ε : ℝ ↦ π / 2 - ε) (𝓝[>] (0 : ℝ)) (𝓝 (π / 2)) := by
      have h : Tendsto (fun ε : ℝ ↦ π / 2 - ε) (𝓝 (0 : ℝ)) (𝓝 (π / 2 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hid_t : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      continuousAt_id.mono_left nhdsWithin_le_nhds
    have hlim := (hF_cont.continuousAt.tendsto.comp hsub_t).sub
      (hF_cont.continuousAt.tendsto.comp hid_t)
    simpa [F_int] using hlim
  have htend_rhs : Tendsto
      (fun ε : ℝ ↦ ODE.analyticWronskian ![ψ₁, ψ₂] (π / 2 - ε) -
        ODE.analyticWronskian ![ψ₁, ψ₂] ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ π / 2 - ε) (𝓝[>] (0 : ℝ)) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Tendsto (fun ε : ℝ ↦ π / 2 - ε) (𝓝 (0 : ℝ)) (𝓝 (π / 2 - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun ε hε ↦ sub_lt_self (π / 2) (mem_Ioi.mp hε)
    simpa using (hW_lim_right.comp h1).sub hW_lim_left
  have hint_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (E₁ - E₂) * ∫ x in ε..(π / 2 - ε), ψ₁ x * ψ₂ x =
        ODE.analyticWronskian ![ψ₁, ψ₂] (π / 2 - ε) - ODE.analyticWronskian ![ψ₁, ψ₂] ε :=
    eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 4)) fun ε hε ↦ hint_eps ε hε
  have hint_zero : ∫ x in (0 : ℝ)..(π / 2), ψ₁ x * ψ₂ x = 0 := by
    have huniq := tendsto_nhds_unique ((htend_int.const_mul (E₁ - E₂)).congr' hint_eq) htend_rhs
    exact (mul_eq_zero.mp huniq).resolve_left (sub_ne_zero.mpr hE)
  have hint_ioo : ∫ x in Ioo (0 : ℝ) (π / 2), ψ₁ x * ψ₂ x = 0 := by
    rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_zero
    exact hint_zero
  let g : ℝ → ℝ := fun x ↦ Real.cos (2 * x)
  let g' : ℝ → ℝ := fun x ↦ -2 * Real.sin (2 * x)
  have hg_inj : InjOn g (Ioo 0 (π / 2)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Set.mem_Ioo] at hx₁ hx₂
    have h2x1 : 2 * x₁ ∈ Icc 0 π := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have h2x2 : 2 * x₂ ∈ Icc 0 π := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    linarith [Real.injOn_cos h2x1 h2x2 heq]
  have hg_deriv : ∀ x ∈ Ioo 0 (π / 2), HasDerivWithinAt g (g' x) (Ioo 0 (π / 2)) x := by
    intro x _
    exact ((Real.hasDerivAt_cos (2 * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul 2)).congr_deriv (by ring) |>.hasDerivWithinAt
  have hg_img : g '' Ioo 0 (π / 2) = Ioo (-1 : ℝ) 1 := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact cos_two_mul_mem_Ioo hx
    · intro hz
      obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
      exact ⟨x, hx, rfl⟩
  let F : ℝ → ℝ := fun z ↦
    ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2) * Q₁.eval z * Q₂.eval z
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj F
  rw [hg_img] at hcov
  have hintegrand : EqOn (fun x ↦ |g' x| • F (g x))
      (fun x ↦ (2 / (c₁ * c₂)) * (ψ₁ x * ψ₂ x)) (Ioo 0 (π / 2)) := by
    intro x hx
    set z := Real.cos (2 * x)
    have h1 := one_sub_cos_two_mul_pos hx
    have h2 := one_add_cos_two_mul_pos hx
    have hs2 := sin_two_mul_pos_of_mem_Ioo hx
    have hsin_eq : Real.sin (2 * x) =
        (1 - z) ^ (1 / 2 : ℝ) * (1 + z) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow h1.le h2.le,
        show (1 - z) * (1 + z) = Real.sin (2 * x) ^ 2 by
          have := Real.sin_sq_add_cos_sq (2 * x)
          dsimp only [z]
          linarith,
        ← Real.rpow_natCast (Real.sin (2 * x)) 2, ← Real.rpow_mul hs2.le]
      norm_num
    have hphi_sq : phi x ^ 2 =
        (1 - z) ^ (((N : ℝ) - (m : ℝ)) + 1 / 2) *
          (1 + z) ^ (((M : ℝ) - (m : ℝ)) + 1 / 2) := by
      rw [show phi x = tdptGround (N - m) (M - m) x from rfl, tdptGround_def, mul_pow,
        ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
      congr 2 <;> ring
    have hpow : (1 - z) ^ (N - m) * (1 + z) ^ (M - m) * (2 * Real.sin (2 * x)) =
        2 * phi x ^ 2 := by
      rw [hsin_eq, hphi_sq, ← Real.rpow_natCast (1 - z) (N - m),
        ← Real.rpow_natCast (1 + z) (M - m), Nat.cast_sub hmN, Nat.cast_sub hmM]
      calc
        (1 - z) ^ ((N : ℝ) - (m : ℝ)) * (1 + z) ^ ((M : ℝ) - (m : ℝ)) *
            (2 * ((1 - z) ^ (1 / 2 : ℝ) * (1 + z) ^ (1 / 2 : ℝ)))
          = 2 * (((1 - z) ^ ((N : ℝ) - (m : ℝ)) * (1 - z) ^ (1 / 2 : ℝ)) *
              ((1 + z) ^ ((M : ℝ) - (m : ℝ)) * (1 + z) ^ (1 / 2 : ℝ))) := by ring
        _ = 2 * ((1 - z) ^ (((N : ℝ) - (m : ℝ)) + 1 / 2) *
              (1 + z) ^ (((M : ℝ) - (m : ℝ)) + 1 / 2)) := by
            rw [← Real.rpow_add h1, ← Real.rpow_add h2]
    have habs : |g' x| = 2 * Real.sin (2 * x) := by
      dsimp only [g']
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hs2]
    simp only [smul_eq_mul, habs, F, g, ψ₁, ψ₂, R₁, R₂]
    have hDz : D.eval z ≠ 0 := hD z (cos_two_mul_mem_Icc x)
    calc
      2 * Real.sin (2 * x) *
          (((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2) * Q₁.eval z * Q₂.eval z)
        = ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) * (2 * Real.sin (2 * x))) *
            (Q₁.eval z * Q₂.eval z / D.eval z ^ 2) := by ring
      _ = (2 * phi x ^ 2) * (Q₁.eval z * Q₂.eval z / D.eval z ^ 2) := by rw [hpow]
      _ = (2 / (c₁ * c₂)) * ((phi x * (c₁ * (Q₁.eval z / D.eval z))) *
            (phi x * (c₂ * (Q₂.eval z / D.eval z)))) := by
          field_simp [hc₁, hc₂, hDz]
  rw [hcov, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hintegrand,
    MeasureTheory.integral_const_mul, hint_ioo, mul_zero]

/-- Strict positivity of the `L²((-1, 1), μ)` norm squared and `MemLp` membership for any
polynomial `Q` not identically zero on `(-1, 1)`. -/
theorem normSq_pos_and_memLp_on_Ioo_neg_one_one {N M m : ℕ}
    {D : ℝ[X]} (hD : ∀ z ∈ Icc (-1 : ℝ) 1, D.eval z ≠ 0)
    (Q : ℝ[X]) (hQ_nz : ∃ z₀ ∈ Ioo (-1 : ℝ) 1, Q.eval z₀ ≠ 0) :
    let w : ℝ → ℝ := fun z ↦ (1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2
    let μ : Measure ℝ := Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
      (fun z ↦ ENNReal.ofReal (w z))
    0 < ∫ z in Ioo (-1 : ℝ) 1, w z * Q.eval z ^ 2 ∧
      MemLp (fun z ↦ Q.eval z) 2 μ := by
  intro w μ
  obtain ⟨z₀, hz₀, hQz₀⟩ := hQ_nz
  obtain ⟨hz₀_lo, hz₀_hi⟩ := Set.mem_Ioo.mp hz₀
  have hw_cont : ContinuousOn w (Icc (-1 : ℝ) 1) :=
    (((continuous_const.sub continuous_id).pow (N - m)).mul
      ((continuous_const.add continuous_id).pow (M - m))).continuousOn.div
      (D.continuous.pow 2).continuousOn fun z hz ↦ pow_ne_zero 2 (hD z hz)
  have hwQ_cont : ContinuousOn (fun z ↦ w z * Q.eval z ^ 2) (Icc (-1 : ℝ) 1) :=
    hw_cont.mul (Q.continuous.pow 2).continuousOn
  have hwQ_int : IntegrableOn (fun z ↦ w z * Q.eval z ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (hwQ_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hw_nonneg : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 ≤ w z := fun z hz ↦ by
    rw [Set.mem_Ioo] at hz
    dsimp only [w]
    have h1 : 0 ≤ 1 - z := by linarith
    have h2 : 0 ≤ 1 + z := by linarith
    positivity
  have hw_pos0 : 0 < w z₀ := by
    dsimp only [w]
    have h1 : 0 < 1 - z₀ := by linarith
    have h2 : 0 < 1 + z₀ := by linarith
    have hDz : D.eval z₀ ≠ 0 := hD z₀ (Ioo_subset_Icc_self hz₀)
    positivity
  have hpos_int : 0 < ∫ z in Ioo (-1 : ℝ) 1, w z * Q.eval z ^ 2 := by
    have hf_ae : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun z ↦ w z * Q.eval z ^ 2 :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
        mul_nonneg (hw_nonneg z hz) (sq_nonneg _)
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae hf_ae hwQ_int).2 ?_
    have hcont_at : ContinuousAt (fun z ↦ w z * Q.eval z ^ 2) z₀ :=
      ((hwQ_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hz₀))
    have hne_nhds : ∀ᶠ z in 𝓝 z₀, w z * Q.eval z ^ 2 ≠ 0 :=
      hcont_at.eventually_ne (mul_pos hw_pos0 (sq_pos_of_ne_zero hQz₀)).ne'
    obtain ⟨U, hU_sub, hU_open, hz₀U⟩ := mem_nhds_iff.mp hne_nhds
    have hV_open : IsOpen (U ∩ Ioo (-1 : ℝ) 1) := hU_open.inter isOpen_Ioo
    have hV_pos : 0 < volume (U ∩ Ioo (-1 : ℝ) 1) :=
      hV_open.measure_pos volume ⟨z₀, hz₀U, hz₀⟩
    rw [Measure.restrict_apply' measurableSet_Ioo]
    refine lt_of_lt_of_le hV_pos (measure_mono fun z hz ↦ ⟨hU_sub hz.1, hz.2⟩)
  refine ⟨hpos_int, ?_⟩
  have hw_int : IntegrableOn w (Ioo (-1 : ℝ) 1) volume :=
    (hw_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
  have hae_icc : ∀ᵐ z ∂μ, z ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    dsimp only [μ]
    change ((volume.restrict (Ioo (-1 : ℝ) 1)).withDensity fun z ↦ ENNReal.ofReal (w z))
      (Icc (-1 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have hsub : (Icc (-1 : ℝ) 1)ᶜ ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_Icc, Set.mem_Ioo, mem_empty_iff_false,
        iff_false]
      rintro ⟨hnot, hlo, hhi⟩
      exact hnot ⟨hlo.le, hhi.le⟩
    rw [hsub, measure_empty]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn Q.continuous.continuousOn
  refine MemLp.of_bound Q.continuous.aestronglyMeasurable C ?_
  filter_upwards [hae_icc] with z hz
  exact hC z hz

/-- `L²((-1, 1), μ)` inner-product orthogonality and strict `L²`-norm positivity for orthogonal
polynomials `Q₁, Q₂` with weight `w(z) = (1 - z)^{N - m}(1 + z)^{M - m} / D(z)^2`. -/
theorem l2_inner_eq_zero_and_norm_pos {N M m : ℕ} {D Q₁ Q₂ : ℝ[X]}
    (h1 : MemLp (fun z ↦ Q₁.eval z) 2
      (Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun z ↦ ENNReal.ofReal ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2))))
    (h2 : MemLp (fun z ↦ Q₂.eval z) 2
      (Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun z ↦ ENNReal.ofReal ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2))))
    (horth : ∫ z in Ioo (-1 : ℝ) 1,
      ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2) * Q₁.eval z * Q₂.eval z = 0)
    (hpos1 : 0 < ∫ z in Ioo (-1 : ℝ) 1,
      ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2) * Q₁.eval z ^ 2) :
    @inner ℝ _ _ (h1.toLp (fun z ↦ Q₁.eval z)) (h2.toLp (fun z ↦ Q₂.eval z)) = 0 ∧
      0 < ‖h1.toLp (fun z ↦ Q₁.eval z)‖ := by
  set w : ℝ → ℝ := fun z ↦ (1 - z) ^ (N - m) * (1 + z) ^ (M - m) / D.eval z ^ 2
  set μ : Measure ℝ := Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
    (fun z ↦ ENNReal.ofReal (w z))
  have hw_nonneg : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 ≤ w z := fun z hz ↦ by
    rw [Set.mem_Ioo] at hz
    dsimp only [w]
    have ha : 0 ≤ 1 - z := by linarith
    have hb : 0 ≤ 1 + z := by linarith
    positivity
  have hw_meas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (w z)) :=
    Measurable.ennreal_ofReal ((((measurable_const.sub measurable_id).pow_const _).mul
      ((measurable_const.add measurable_id).pow_const _)).div
      (D.continuous.measurable.pow_const 2))
  have hinner : @inner ℝ _ _ (h1.toLp (fun z ↦ Q₁.eval z)) (h2.toLp (fun z ↦ Q₂.eval z)) = 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae : ∀ᵐ z ∂μ,
        @inner ℝ ℝ _ ((h1.toLp (fun s ↦ Q₁.eval s)) z) ((h2.toLp (fun s ↦ Q₂.eval s)) z) =
          Q₁.eval z * Q₂.eval z := by
      filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with z hz1 hz2
      simp [hz1, hz2, mul_comm]
    rw [integral_congr_ae hae, integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nonneg z hz), ← mul_assoc]]
    exact horth
  have hnorm_sq : ‖h1.toLp (fun z ↦ Q₁.eval z)‖ ^ 2 =
      ∫ z in Ioo (-1 : ℝ) 1, w z * Q₁.eval z ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : ∀ᵐ z ∂μ,
        @inner ℝ ℝ _ ((h1.toLp (fun s ↦ Q₁.eval s)) z) ((h1.toLp (fun s ↦ Q₁.eval s)) z) =
          Q₁.eval z ^ 2 := by
      filter_upwards [h1.coeFn_toLp] with z hz1
      simp [hz1, sq]
    rw [integral_congr_ae hae, integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nonneg z hz)]
  refine ⟨hinner, ?_⟩
  by_contra! hle
  have h0 : ‖h1.toLp (fun z ↦ Q₁.eval z)‖ = 0 := le_antisymm hle (norm_nonneg _)
  rw [h0, zero_pow two_ne_zero] at hnorm_sq
  linarith

end Papers.arxiv_2410_05003
