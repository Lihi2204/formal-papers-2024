module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, "On a version of the Problem B
   of Mahler involving derivatives", arXiv:2401.01907, https://arxiv.org/abs/2401.01907, DOI:
   https://doi.org/10.46298/cm.12784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Papers.arxiv_2401_01907.Defs
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Topology.FilledHull
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.JordanCurve.Interval

/-!
# Complex-Analytic Tools: Transcendence, Rouché, Hurwitz, and Inverse Derivatives

This module establishes the complex-analytic infrastructure used throughout the formalization:

* Characterization of transcendental entire functions (`isTranscendentalOn_univ_iff`, matching
  `Complex.IsTranscendentalEntire`), restriction to nonempty open sets
  (`isTranscendentalOn_of_isTranscendentalEntire_open`), and standard examples (`exp`, `sin`,
  `cos`).
* Rouché's theorem on closed balls (`rouche_ball`) and on bounded closed Jordan domains bounded by
  simple closed piecewise-`C¹` curves (`rouche_jordanDomain`), and Hurwitz's theorem on closed
  balls (`hurwitz_ball`).
* Countable-set circle avoidance (`exists_radius_avoiding_countable`), root-multiplicity
  preservation (`rootMultiplicity_add_eq_of_pow_dvd`), and finsum order comparison
  (`finsum_ball_le_eq_imp_eq`).
* Algebraic closure of all iterated derivatives of a local holomorphic inverse at algebraic points
  (`iteratedDeriv_invFunOn_mem_algebraicComplex`).

## Main declarations

* `Papers.arxiv_2401_01907.isTranscendentalOn_univ_iff`
* `Papers.arxiv_2401_01907.isTranscendentalOn_of_isTranscendentalEntire_open`
* `Papers.arxiv_2401_01907.rouche_ball`
* `Papers.arxiv_2401_01907.rouche_jordanDomain`
* `Papers.arxiv_2401_01907.hurwitz_ball`
* `Papers.arxiv_2401_01907.exists_radius_avoiding_countable`
* `Papers.arxiv_2401_01907.rootMultiplicity_add_eq_of_pow_dvd`
* `Papers.arxiv_2401_01907.iteratedDeriv_invFunOn_mem_algebraicComplex`
-/

public section

namespace Papers.arxiv_2401_01907

open Bornology Complex Filter Metric Polynomial Set Topology
open scoped Topology

/-! ### Transcendental Functions over `ℂ(z)` -/

private lemma norm_poly_eval_lower_bound {A : ℂ[X]} (hA : A ≠ 0) :
    ∃ R > (0 : ℝ), ∃ c > (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ^ A.natDegree ≤ ‖A.eval z‖ := by
  by_cases hm : A.natDegree = 0
  · have hA_eq : A = C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm
    have hcoeff0 : A.coeff 0 ≠ 0 := by
      intro h0
      apply hA
      rw [hA_eq, h0, map_zero]
    refine ⟨1, one_pos, ‖A.coeff 0‖, norm_pos_iff.mpr hcoeff0, fun z _ ↦ ?_⟩
    have hpow0 : ‖z‖ ^ A.natDegree = 1 := by simp [hm]
    rw [hpow0, mul_one]
    nth_rw 2 [hA_eq]
    rw [eval_C]
  · set m := A.natDegree
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    set lc := A.leadingCoeff
    have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA
    have hlc_pos : 0 < ‖lc‖ := norm_pos_iff.mpr hlc
    set Q := A.eraseLead
    have hQ_deg : Q.natDegree ≤ m - 1 := by
      rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero A with hlt | h0
      · exact Nat.le_sub_one_of_lt hlt
      · simp [Q, h0]
    set R := max (1 : ℝ) (2 * Q.l1Norm / ‖lc‖)
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨R, hR_pos, ‖lc‖ / 2, half_pos hlc_pos, fun z hz ↦ ?_⟩
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hR2 : 2 * Q.l1Norm ≤ ‖lc‖ * ‖z‖ := by
      have hdiv := (le_max_right (1 : ℝ) (2 * Q.l1Norm / ‖lc‖)).trans hz
      rw [mul_comm ‖lc‖ ‖z‖]
      exact (div_le_iff₀ hlc_pos).mp hdiv
    have hQ_le : ‖Q.eval z‖ ≤ Q.l1Norm * ‖z‖ ^ (m - 1) := by
      calc
        ‖Q.eval z‖ ≤ Q.l1Norm * max 1 ‖z‖ ^ Q.natDegree := Q.norm_eval_le_l1Norm_mul z
        _ = Q.l1Norm * ‖z‖ ^ Q.natDegree := by rw [max_eq_right hz1]
        _ ≤ Q.l1Norm * ‖z‖ ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hQ_deg) Q.l1Norm_nonneg
    have hA_eq : A.eval z = lc * z ^ m + Q.eval z := by
      have hsum : Q + C lc * X ^ m = A := Polynomial.eraseLead_add_C_mul_X_pow A
      rw [← hsum, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_comm]
    have hpow_eq : ‖z‖ ^ m = ‖z‖ ^ (m - 1) * ‖z‖ := by
      have : m = (m - 1) + 1 := by omega
      nth_rw 1 [this]
      rw [pow_succ]
    have hsub : (‖lc‖ / 2) * ‖z‖ ^ m ≤ ‖lc * z ^ m‖ - ‖Q.eval z‖ := by
      rw [norm_mul, norm_pow, hpow_eq]
      nlinarith [pow_nonneg (norm_nonneg z) (m - 1)]
    have htri : ‖lc * z ^ m‖ ≤ ‖lc * z ^ m + Q.eval z‖ + ‖Q.eval z‖ := by
      simpa using norm_add_le (lc * z ^ m + Q.eval z) (-Q.eval z)
    rw [hA_eq]
    linarith

private lemma differentiable_eq_poly_of_mvPoly_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0)
    (heval : ∀ z : ℂ, MvPolynomial.eval ![z, f z] P = 0) :
    ∃ p : ℂ[X], f = p.eval := by
  let swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let Pswap : MvPolynomial (Fin 2) ℂ := MvPolynomial.rename swap01 P
  let P' : (ℂ[X])[X] :=
    (MvPolynomial.finSuccEquiv ℂ 1 Pswap).map (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingHom
  have hP'_ne : P' ≠ 0 := by
    intro h0
    apply hP
    have hmap_inj : Function.Injective (Polynomial.map
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingHom) :=
      Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective
    have h1 : MvPolynomial.finSuccEquiv ℂ 1 Pswap = 0 :=
      hmap_inj (by simpa [P'] using h0)
    have h2 : Pswap = 0 := (MvPolynomial.finSuccEquiv ℂ 1).injective (by simpa using h1)
    exact (MvPolynomial.rename_injective swap01 swap01.injective) (by simpa [Pswap] using h2)
  have hP'_eval : ∀ z : ℂ, (P'.map (Polynomial.evalRingHom z)).eval (f z) = 0 := by
    intro z
    have hcons : (Fin.cons (f z) (fun _ : Fin 1 ↦ z) : Fin 2 → ℂ) ∘ swap01 = ![z, f z] := by
      ext i
      fin_cases i <;> simp [swap01]
    have hmv : MvPolynomial.eval (Fin.cons (f z) (fun _ : Fin 1 ↦ z)) Pswap = 0 := by
      rw [MvPolynomial.eval_rename, hcons]
      exact heval z
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at hmv
    have hring : Polynomial.map (Polynomial.evalRingHom z) P' =
        Polynomial.map (MvPolynomial.eval fun _ : Fin 1 ↦ z)
          (MvPolynomial.finSuccEquiv ℂ 1 Pswap) := by
      dsimp only [P']
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun q ↦ MvPolynomial.eval₂_const_uniqueAlgEquiv
    rwa [hring]
  set d := P'.natDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · exfalso
    have hP'_eq := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hA0 : P'.coeff 0 ≠ 0 := by
      intro hc
      apply hP'_ne
      rw [hP'_eq, hc, map_zero]
    have hev0 : ∀ z : ℂ, (P'.coeff 0).eval z = 0 := fun z ↦ by
      have h := hP'_eval z
      rw [hP'_eq, Polynomial.map_C, Polynomial.eval_C] at h
      simpa using h
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (P'.coeff 0).roots.toFinset
    exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA0).mpr (hev0 z)))
  · set Ad := P'.leadingCoeff
    have hAd : Ad ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP'_ne
    obtain ⟨R, hR_pos, c, hc_pos, hAd_lb⟩ := norm_poly_eval_lower_bound hAd
    set N := (Finset.range d).sup fun k ↦ (P'.coeff k).natDegree
    set B := ∑ k ∈ Finset.range d, (P'.coeff k).l1Norm
    set R₀ := max R 1
    have hO : f =O[cobounded ℂ] (· ^ N) := by
      refine Asymptotics.IsBigO.of_bound (1 + B / c) ?_
      filter_upwards [eventually_cobounded_le_norm R₀] with z hz
      have hzR : R ≤ ‖z‖ := (le_max_left R 1).trans hz
      have hz1 : 1 ≤ ‖z‖ := (le_max_right R 1).trans hz
      have hAdz : c * ‖z‖ ^ Ad.natDegree ≤ ‖Ad.eval z‖ := hAd_lb z hzR
      have hAdz_pos : 0 < ‖Ad.eval z‖ := lt_of_lt_of_le (by positivity) hAdz
      have hAdz_ne : Ad.eval z ≠ 0 := norm_pos_iff.mp hAdz_pos
      have hfz_bound :
          ‖f z‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖) / ‖Ad.eval z‖ := by
        by_cases hw1 : ‖f z‖ ≤ 1
        · have hnonneg :
              0 ≤ (∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖) / ‖Ad.eval z‖ :=
            div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
          linarith
        · push Not at hw1
          have hsum_zero := hP'_eval z
          have hdeg_map : (P'.map (Polynomial.evalRingHom z)).natDegree = d := by
            refine le_antisymm Polynomial.natDegree_map_le ?_
            refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
            exact hAdz_ne
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map.le)] at hsum_zero
          rw [Finset.sum_range_succ] at hsum_zero
          have hlead : ((P'.map (Polynomial.evalRingHom z)).coeff d) * (f z) ^ d =
              -∑ k ∈ Finset.range d, (P'.map (Polynomial.evalRingHom z)).coeff k * (f z) ^ k :=
            eq_neg_of_add_eq_zero_right hsum_zero
          have hAd_eq : P'.coeff d = Ad := rfl
          have hlead' : Ad.eval z * (f z) ^ d =
              -∑ k ∈ Finset.range d, (P'.coeff k).eval z * (f z) ^ k := by
            rw [← hAd_eq]
            simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using hlead
          have hnorm_eq : ‖Ad.eval z‖ * ‖f z‖ ^ d ≤
              (∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖) * ‖f z‖ ^ (d - 1) := by
            calc
              ‖Ad.eval z‖ * ‖f z‖ ^ d = ‖Ad.eval z * (f z) ^ d‖ := by
                rw [norm_mul, norm_pow]
              _ = ‖∑ k ∈ Finset.range d, (P'.coeff k).eval z * (f z) ^ k‖ := by
                rw [hlead', norm_neg]
              _ ≤ ∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖ * ‖f z‖ ^ k := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [norm_mul, norm_pow]
              _ ≤ ∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖ * ‖f z‖ ^ (d - 1) := by
                refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact pow_le_pow_right₀ hw1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
              _ = (∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖) * ‖f z‖ ^ (d - 1) := by
                rw [← Finset.sum_mul]
          have hpow_succ : ‖f z‖ ^ d = ‖f z‖ * ‖f z‖ ^ (d - 1) := by
            have : d = (d - 1) + 1 := by omega
            nth_rw 1 [this]
            rw [pow_succ']
          rw [hpow_succ, ← mul_assoc] at hnorm_eq
          have hw_pos : 0 < ‖f z‖ ^ (d - 1) := pow_pos (one_pos.trans hw1) _
          have hmul_le : ‖Ad.eval z‖ * ‖f z‖ ≤ ∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖ :=
            le_of_mul_le_mul_right hnorm_eq hw_pos
          have hdiv_le : ‖f z‖ ≤ (∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖) / ‖Ad.eval z‖ :=
            (le_div_iff₀' hAdz_pos).mpr hmul_le
          linarith
      have hnum_le : ∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖ ≤ B * ‖z‖ ^ N := by
        calc
          ∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖ ≤
              ∑ k ∈ Finset.range d, (P'.coeff k).l1Norm * ‖z‖ ^ N := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hle1 := (P'.coeff k).norm_eval_le_l1Norm_mul z
            rw [max_eq_right hz1] at hle1
            have hk_deg : (P'.coeff k).natDegree ≤ N :=
              Finset.le_sup (f := fun j ↦ (P'.coeff j).natDegree) hk
            exact hle1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hk_deg)
              (P'.coeff k).l1Norm_nonneg)
          _ = B * ‖z‖ ^ N := by rw [← Finset.sum_mul]
      have hden_ge : c ≤ ‖Ad.eval z‖ := by
        have h1 : (1 : ℝ) ≤ ‖z‖ ^ Ad.natDegree := one_le_pow₀ hz1
        nlinarith [hAdz, hc_pos]
      have hzN1 : (1 : ℝ) ≤ ‖z‖ ^ N := one_le_pow₀ hz1
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Polynomial.l1Norm_nonneg _
      calc
        ‖f z‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖(P'.coeff k).eval z‖) / ‖Ad.eval z‖ := hfz_bound
        _ ≤ 1 + (B * ‖z‖ ^ N) / c :=
          add_le_add le_rfl (div_le_div₀ (by positivity) hnum_le hc_pos hden_ge)
        _ ≤ ‖z‖ ^ N + (B / c) * ‖z‖ ^ N := by
          have : (B * ‖z‖ ^ N) / c = (B / c) * ‖z‖ ^ N := by ring
          linarith
        _ = (1 + B / c) * ‖z ^ N‖ := by rw [norm_pow]; ring
    obtain ⟨p, _, hp⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow hO
    exact ⟨p, hp⟩

/-- An entire function `f : ℂ → ℂ` is transcendental over `ℂ(z)` (`IsTranscendentalOn univ f`)
if and only if it is not a polynomial function (`Complex.IsTranscendentalEntire f`). -/
theorem isTranscendentalOn_univ_iff {f : ℂ → ℂ} :
    IsTranscendentalOn univ f ↔ Complex.IsTranscendentalEntire f := by
  rw [isTranscendentalOn_iff, Complex.isTranscendentalEntire_iff]
  constructor
  · rintro ⟨han, hpoly⟩
    refine ⟨differentiableOn_univ.mp han.differentiableOn, fun p hp ↦ ?_⟩
    let P : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 1 - p.eval₂ MvPolynomial.C (MvPolynomial.X 0)
    have hcomp : ∀ z w : ℂ, (MvPolynomial.eval ![z, w]).comp MvPolynomial.C = RingHom.id ℂ := by
      intro z w
      ext c
      simp
    have hPeval : ∀ z w : ℂ, MvPolynomial.eval ![z, w] P = w - p.eval z := by
      intro z w
      simp only [P, map_sub, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Polynomial.hom_eval₂, hcomp z w, MvPolynomial.eval_X]
      simp only [Matrix.cons_val_zero]
      rfl
    have hP0 : P = 0 := hpoly P fun z _ ↦ by
      rw [hPeval, hp, sub_self]
    have hev1 : MvPolynomial.eval ![0, p.eval 0 + 1] P = 0 := by
      rw [hP0, map_zero]
    rw [hPeval] at hev1
    have : (1 : ℂ) = 0 := by linear_combination hev1
    exact one_ne_zero this
  · rintro ⟨hdiff, hnp⟩
    refine ⟨hdiff.differentiableOn.analyticOnNhd isOpen_univ, fun P heval ↦ ?_⟩
    by_contra hP
    obtain ⟨p, hp⟩ := differentiable_eq_poly_of_mvPoly_zero hdiff hP fun z ↦ heval z (mem_univ z)
    exact hnp p hp

/-- If `f` is transcendental entire, then `f` is transcendental over `ℂ(z)` on every nonempty
open domain `Ω ⊆ ℂ`. -/
theorem isTranscendentalOn_of_isTranscendentalEntire_open {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    IsTranscendentalOn Ω f := by
  have huniv := isTranscendentalOn_univ_iff.mpr hf
  rw [isTranscendentalOn_iff] at huniv ⊢
  refine ⟨hf.differentiable.differentiableOn.analyticOnNhd hΩ, fun P hP ↦ huniv.2 P fun z _ ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ MvPolynomial.eval ![w, f w] P
  have hg_an : AnalyticOnNhd ℂ g univ := by
    refine MvPolynomial.induction_on (motive := fun Q : MvPolynomial (Fin 2) ℂ ↦
        AnalyticOnNhd ℂ (fun w ↦ MvPolynomial.eval ![w, f w] Q) univ) P ?_ ?_ ?_
    · intro c
      simpa using analyticOnNhd_const
    · intro p q hp hq w hw
      simpa only [map_add] using (hp w hw).fun_add (hq w hw)
    · intro p i hp w hw
      have hi : AnalyticOnNhd ℂ (fun u ↦ MvPolynomial.eval ![u, f u] (MvPolynomial.X i)) univ := by
        fin_cases i
        · simpa using analyticOnNhd_id
        · simpa using hf.differentiable.differentiableOn.analyticOnNhd isOpen_univ
      simpa only [map_mul] using (hp w hw).fun_mul (hi w hw)
  obtain ⟨z₀, hz₀⟩ := hne
  have hev : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hΩ.mem_nhds hz₀] with w hw
    exact hP w hw
  exact hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z₀)
    hev (mem_univ z)

/-- The complex cosine `Complex.cos` is transcendental entire. -/
theorem isTranscendentalEntire_cos : Complex.IsTranscendentalEntire Complex.cos := by
  rw [Complex.isTranscendentalEntire_iff]
  refine ⟨Complex.differentiable_cos, fun p hp ↦ ?_⟩
  let q : ℂ[X] := p.comp (X - C ((Real.pi : ℂ) / 2))
  refine Complex.isTranscendentalEntire_sin.ne_polynomial_eval q ?_
  ext z
  have h := congrFun hp (z - (Real.pi : ℂ) / 2)
  rw [Complex.cos_sub_pi_div_two] at h
  simpa [q] using h

/-- The complex exponential `Complex.exp` is transcendental over `ℂ(z)` on `ℂ`. -/
theorem isTranscendentalOn_univ_exp : IsTranscendentalOn univ Complex.exp :=
  isTranscendentalOn_univ_iff.mpr Complex.isTranscendentalEntire_exp

/-- The complex sine `Complex.sin` is transcendental over `ℂ(z)` on `ℂ`. -/
theorem isTranscendentalOn_univ_sin : IsTranscendentalOn univ Complex.sin :=
  isTranscendentalOn_univ_iff.mpr Complex.isTranscendentalEntire_sin

/-- The complex cosine `Complex.cos` is transcendental over `ℂ(z)` on `ℂ`. -/
theorem isTranscendentalOn_univ_cos : IsTranscendentalOn univ Complex.cos :=
  isTranscendentalOn_univ_iff.mpr isTranscendentalEntire_cos

/-! ### Rouché's and Hurwitz's Theorems -/

/-- **Rouché's theorem on a closed ball**: if `f` and `g` are analytic on `closedBall c R` and
`‖f z - g z‖ < ‖f z‖` on `sphere c R`, then `f` and `g` have the same zero count (counted with
multiplicity) in `ball c R`. -/
theorem rouche_ball {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hs : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) = ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z :=
  TauCeti.rouche hf hg hs

/-- **Rouché's theorem on a bounded closed Jordan domain**: if `U ⊆ ℂ` is a domain, `f, g` are
analytic on `U`, `V ⊆ U` is bounded and closed with nonempty connected interior `V \ frontier V`
and boundary `frontier V` parametrized by a simple closed piecewise-`C¹` curve `γ` on `[a, b]`
(`a < b`), and `‖f z - g z‖ < ‖f z‖` on `frontier V`, then `f` and `g` have the same number of
zeros (counted with multiplicity) in `V` (and in `V \ frontier V`). -/
theorem rouche_jordanDomain {U V : Set ℂ} {f g : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hVU : V ⊆ U) (hVc : IsClosed V) (hVb : IsBounded V)
    (hV_dom : IsConnected (V \ frontier V))
    (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hbdry : γ '' Icc a b = frontier V)
    (hs : ∀ z ∈ frontier V, ‖f z - g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ V, analyticOrderNatAt f z) = ∑ᶠ z ∈ V, analyticOrderNatAt g z ∧
      (∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt f z) =
        ∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt g z := by
  have hac : AbsolutelyContinuousOnInterval γ a b := hγ.absolutelyContinuousOnInterval
  have hC_img : γ '' uIcc a b = frontier V := by rwa [uIcc_of_le hab.le]
  have hC : TauCeti.IsJordanCurve (frontier V) := by
    rw [← hbdry]
    exact TauCeti.isJordanCurve_image_Icc hab (uIcc_of_le hab.le ▸ hγ.continuousOn) hclosed hinj
  have hV_int_open : IsOpen (V \ frontier V) := by
    rw [hVc.frontier_eq, show V \ (V \ interior V) = interior V by
      ext z; constructor <;> intro hz <;> simp_all [interior_subset]]
    exact isOpen_interior
  have hV_eq_comp : ∀ x ∈ V \ frontier V,
      V \ frontier V = connectedComponentIn (frontier V)ᶜ x := by
    intro x hx
    refine Subset.antisymm (hV_dom.isPreconnected.subset_connectedComponentIn hx fun _ hz ↦ hz.2)
      ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hV_int_open
      ⟨x, mem_connectedComponentIn hx.2, hx⟩ fun z ⟨hz_cl, hz_comp⟩ ↦ ?_
    have hzV : z ∈ V := hVc.closure_subset (closure_mono sdiff_subset hz_cl)
    exact ⟨hzV, connectedComponentIn_subset _ _ hz_comp⟩
  obtain ⟨x₀, hx₀⟩ := hV_dom.nonempty
  have hV_int_eq : V \ frontier V = TauCeti.filledHull (frontier V) \ frontier V := by
    have hcomp := hV_eq_comp x₀ hx₀
    have hbd_comp : IsBounded (connectedComponentIn (frontier V)ᶜ x₀) :=
      hcomp ▸ hVb.subset sdiff_subset
    have hx₀_hull : x₀ ∈ TauCeti.filledHull (frontier V) \ frontier V :=
      ⟨TauCeti.mem_filledHull_iff.mpr hbd_comp, hx₀.2⟩
    rw [hcomp, ← hC.filledHull_sdiff_eq_connectedComponentIn hx₀_hull]
  have hV_eq_hull : V = TauCeti.filledHull (frontier V) := by
    have hsub : frontier V ⊆ V := by
      rw [hVc.frontier_eq]
      exact Set.sdiff_subset
    ext z
    by_cases hz : z ∈ frontier V
    · exact ⟨fun _ ↦ TauCeti.subset_filledHull hz, fun _ ↦ hsub hz⟩
    · have h1 : z ∈ V \ frontier V ↔ z ∈ TauCeti.filledHull (frontier V) \ frontier V := by
        rw [hV_int_eq]
      exact ⟨fun h ↦ (h1.mp ⟨h, hz⟩).1, fun h ↦ (h1.mpr ⟨h, hz⟩).1⟩
  have hV_compact : IsCompact V := Metric.isCompact_of_isClosed_isBounded hVc hVb
  have hf_ne_bdry : ∀ z ∈ frontier V, f z ≠ 0 := fun z hz h0 ↦ by
    have := hs z hz
    rw [h0, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  have hg_ne_bdry : ∀ z ∈ frontier V, g z ≠ 0 := fun z hz h0 ↦ by
    have := hs z hz
    rw [h0, sub_zero] at this
    exact lt_irrefl _ this
  obtain ⟨w₀, hw₀⟩ := hC.nonempty
  have hfr_sub : frontier V ⊆ V := by
    rw [hVc.frontier_eq]
    exact Set.sdiff_subset
  have hw₀U : w₀ ∈ U := hVU (hfr_sub hw₀)
  have hex_nbhd : ∀ z ∈ V, ∃ r > (0 : ℝ), closedBall z r ⊆ U := fun z hz ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds (hVU hz))
  choose rz hrz_pos hrz_sub using fun z (hz : z ∈ V) ↦ hex_nbhd z hz
  obtain ⟨t, ht_cov⟩ := hV_compact.elim_finite_subcover
    (fun z : ↥V ↦ ball z.1 (rz z.1 z.2)) (fun _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hrz_pos z hz)⟩
  let U' : Set ℂ := ⋃ z ∈ t, ball z.1 (rz z.1 z.2)
  let K : Set ℂ := ⋃ z ∈ t, closedBall z.1 (rz z.1 z.2)
  have hU'_open : IsOpen U' := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hVU' : V ⊆ U' := ht_cov.trans (iUnion₂_subset fun z hz ↦
    subset_biUnion_of_mem (u := fun w : ↥V ↦ ball w.1 (rz w.1 w.2)) hz)
  have hU'K : U' ⊆ K := iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hKU : K ⊆ U := iUnion₂_subset fun z _ ↦ hrz_sub z.1 z.2
  have hK_cpt : IsCompact K := t.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hfK : {z ∈ K | f z = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hf hUc hw₀U (hf_ne_bdry w₀ hw₀)
      hK_cpt hKU
  have hgK : {z ∈ K | g z = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hg hUc hw₀U (hg_ne_bdry w₀ hw₀)
      hK_cpt hKU
  classical
  let S : Finset ℂ := (hfK.toFinset ∪ hgK.toFinset)
  have hfS : ∀ z ∈ U', f z = 0 → z ∈ S := fun z hz hz0 ↦
    Finset.mem_union_left _ (hfK.mem_toFinset.mpr ⟨hU'K hz, hz0⟩)
  have hgS : ∀ z ∈ U', g z = 0 → z ∈ S := fun z hz hz0 ↦
    Finset.mem_union_right _ (hgK.mem_toFinset.mpr ⟨hU'K hz, hz0⟩)
  have hγU' : ∀ t ∈ uIcc a b, γ t ∈ U' := fun t ht ↦ by
    apply hVU'
    rw [hV_eq_hull]
    refine TauCeti.subset_filledHull ?_
    rw [← hbdry]
    exact ⟨t, uIcc_of_le hab.le ▸ ht, rfl⟩
  have hnull : TauCeti.Contour.IsNullHomologous γ a b U' := by
    rw [TauCeti.Contour.isNullHomologous_iff]
    intro w hw
    have hw_hull : w ∉ TauCeti.filledHull (γ '' uIcc a b) := by
      rw [hC_img, ← hV_eq_hull]
      exact fun h ↦ hw (hVU' h)
    exact hac.windingNumber_eq_zero_of_notMem_filledHull hclosed hw_hull
  have hrouche := TauCeti.rouche_nullHomologous hU'_open (hf.mono (hU'K.trans hKU))
    (hg.mono (hU'K.trans hKU)) hfS hgS hγ hγU' hclosed hnull fun t ht ↦ by
      apply hs
      rw [← hbdry]
      exact ⟨t, uIcc_of_le hab.le ▸ ht, rfl⟩
  set σ : ℂ := (TauCeti.Contour.jordanSign γ a b : ℂ)
  have hσ_ne : σ ≠ 0 := Int.cast_ne_zero.mpr (hac.jordanSign_ne_zero hab hclosed hinj)
  have hterm_eq : ∀ (h : ℂ → ℂ), AnalyticOnNhd ℂ h U →
      (∀ z ∈ U', h z = 0 → z ∈ S) → (∀ z ∈ frontier V, h z ≠ 0) →
      (∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt h z : ℂ)) =
        σ * ((∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt h z : ℕ) : ℂ) := by
    intro h hh hhS hh_ne
    have hsupp_in : (V \ frontier V) ∩ Function.support (fun z ↦ analyticOrderNatAt h z) ⊆
        (S : Set ℂ) := by
      rintro z ⟨hzV, hzs⟩
      have hhz : h z = 0 := by
        by_contra hne
        exact hzs (by
          simp [analyticOrderNatAt, (hh z (hVU hzV.1)).analyticOrderAt_eq_zero.2 hne])
      exact hhS z (hVU' hzV.1) hhz
    have hfsum : (∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt h z) =
        ∑ z ∈ S.filter (fun z ↦ z ∈ V \ frontier V), analyticOrderNatAt h z := by
      rw [finsum_mem_eq_sum_of_subset _]
      · rintro z ⟨hzV, hzs⟩
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hsupp_in ⟨hzV, hzs⟩), hzV⟩)
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_filter] at hz
        exact hz.2
    rw [hfsum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not S
      (fun z ↦ z ∈ V \ frontier V)]
    have hzero_out : ∑ z ∈ S.filter (fun z ↦ ¬ z ∈ V \ frontier V),
        TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt h z : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hz_not : z ∉ V \ frontier V := (Finset.mem_filter.mp hz).2
      by_cases hzb : z ∈ frontier V
      · have hord0 : analyticOrderNatAt h z = 0 := by
          simp [analyticOrderNatAt,
            (hh z (hVU (hfr_sub hzb))).analyticOrderAt_eq_zero.2 (hh_ne z hzb)]
        simp [hord0]
      · have hnot_hull : z ∉ TauCeti.filledHull (γ '' uIcc a b) := by
          rw [hC_img]
          intro hhull
          by_cases hzf : z ∈ frontier V
          · exact hzb hzf
          · exact hz_not (hV_int_eq ▸ ⟨hhull, hzf⟩)
        rw [hac.windingNumber_eq_zero_of_notMem_filledHull hclosed hnot_hull, zero_mul]
    rw [hzero_out, add_zero]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_in : z ∈ V \ frontier V := (Finset.mem_filter.mp hz).2
    have hz_hull : z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) := by
      rw [hC_img, ← hV_int_eq]
      exact hz_in
    rw [hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hz_hull]
  have h1 := hterm_eq f hf hfS hf_ne_bdry
  have h2 := hterm_eq g hg hgS hg_ne_bdry
  rw [h1, h2] at hrouche
  have hint_eq : (∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt g z := by
    exact_mod_cast mul_left_cancel₀ hσ_ne hrouche
  have hV_eq : ∀ (h : ℂ → ℂ), AnalyticOnNhd ℂ h U → (∀ z ∈ frontier V, h z ≠ 0) →
      (∑ᶠ z ∈ V, analyticOrderNatAt h z) = ∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt h z := by
    intro h hh hh_ne
    have hset : V ∩ Function.support (fun z ↦ analyticOrderNatAt h z) =
        (V \ frontier V) ∩ Function.support (fun z ↦ analyticOrderNatAt h z) := by
      ext z
      refine ⟨fun ⟨hzV, hzs⟩ ↦ ⟨⟨hzV, fun hzf ↦ hzs ?_⟩, hzs⟩, fun ⟨hzV, hzs⟩ ↦ ⟨hzV.1, hzs⟩⟩
      simp [analyticOrderNatAt, (hh z (hVU hzV)).analyticOrderAt_eq_zero.2 (hh_ne z hzf)]
    calc
      (∑ᶠ z ∈ V, analyticOrderNatAt h z)
          = ∑ᶠ z ∈ V ∩ Function.support (fun z ↦ analyticOrderNatAt h z),
              analyticOrderNatAt h z := (finsum_mem_inter_support _ _).symm
      _ = ∑ᶠ z ∈ (V \ frontier V) ∩ Function.support (fun z ↦ analyticOrderNatAt h z),
            analyticOrderNatAt h z := by rw [hset]
      _ = ∑ᶠ z ∈ V \ frontier V, analyticOrderNatAt h z := finsum_mem_inter_support _ _
  refine ⟨?_, hint_eq⟩
  rw [hV_eq f hf hf_ne_bdry, hV_eq g hg hg_ne_bdry, hint_eq]

/-- **Hurwitz's theorem on a closed ball**: if `G ⊆ ℂ` is open, `f_n` are analytic on `G` and
converge uniformly on compact subsets of `G` (equivalently, locally uniformly on `G`) to `f`,
`closedBall a R ⊆ G` (`0 < R`), and `f` has no zeros on `sphere a R`, then for all sufficiently
large `n`, `f` and `f_n` have the same number of zeros in `ball a R` counted with multiplicity. -/
theorem hurwitz_ball {G : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hG : IsOpen G) (hF : ∀ n : ℕ, AnalyticOnNhd ℂ (F n) G)
    (hconv : ∀ K ⊆ G, IsCompact K → TendstoUniformlyOn F f atTop K)
    (hsub : closedBall a R ⊆ G) (hne : ∀ z ∈ sphere a R, f z ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ᶠ z ∈ ball a R, analyticOrderNatAt (F n) z) = ∑ᶠ z ∈ ball a R, analyticOrderNatAt f z := by
  have hloc : TendstoLocallyUniformlyOn F f atTop G := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hG]
    exact fun K hKG hK ↦ hconv K hKG hK
  have hf_diff : DifferentiableOn ℂ f G :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (hF n).differentiableOn) hG
  have hf_an : AnalyticOnNhd ℂ f (closedBall a R) := (hf_diff.analyticOnNhd hG).mono hsub
  have hF_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) (closedBall a R) :=
    Eventually.of_forall fun n ↦ (hF n).mono hsub
  have hconv_sph : TendstoUniformlyOn F f atTop (sphere a R) :=
    hconv (sphere a R) (sphere_subset_closedBall.trans hsub) (isCompact_sphere a R)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hf_an hF_an hconv_sph hne)
  exact ⟨N, fun n hn ↦ hN n hn⟩

/-! ### Countable Circle Avoidance and Multiplicity Preservation -/

/-- Around any center `w : ℂ` and radius `δ > 0`, there is `β ∈ (0, δ)` such that `sphere w β`
is disjoint from a given countable set `S : Set ℂ`. -/
theorem exists_radius_avoiding_countable {S : Set ℂ} (hS : S.Countable) (w : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ β < δ ∧ Disjoint S (sphere w β) := by
  have himg : ((fun z : ℂ ↦ ‖z - w‖) '' S).Countable := hS.image _
  have hnot : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    intro h
    have hcard : Cardinal.mk (Set.Ioo (0 : ℝ) δ) = Cardinal.continuum :=
      Cardinal.mk_Ioo_real hδ
    have hle := h.le_aleph0
    rw [hcard] at hle
    exact Cardinal.aleph0_lt_continuum.not_ge hle
  have hdiff_ne : (Set.Ioo (0 : ℝ) δ \ ((fun z : ℂ ↦ ‖z - w‖) '' S)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hnot (himg.mono hemp)
  obtain ⟨β, hβ_mem, hβ_not⟩ := hdiff_ne
  refine ⟨β, hβ_mem.1, hβ_mem.2, Set.disjoint_left.mpr fun z hzS hzsph ↦ hβ_not ?_⟩
  exact ⟨z, hzS, mem_sphere_iff_norm.mp hzsph⟩

/-- For a nonzero polynomial `P : ℂ[X]`, `P.eval z = 0` iff its `analyticOrderNatAt` at `z` is
strictly positive. -/
theorem analyticOrderNatAt_eval_pos_iff {P : ℂ[X]} (hP : P ≠ 0) (z : ℂ) :
    0 < analyticOrderNatAt (fun w ↦ P.eval w) z ↔ P.eval z = 0 := by
  simp only [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hP z, ENat.toNat_natCast]
  rw [Nat.pos_iff_ne_zero, ne_eq, Polynomial.rootMultiplicity_eq_zero_iff]
  simp [hP, IsRoot.def]

/-- Adding a polynomial divisible by `(X - C a) ^ (P.rootMultiplicity a + 1)` preserves the root
multiplicity of `P ≠ 0` at `a`. -/
theorem rootMultiplicity_add_eq_of_pow_dvd {P Q : ℂ[X]} (hP : P ≠ 0) (a : ℂ)
    (hdvd : (X - C a) ^ (P.rootMultiplicity a + 1) ∣ Q) :
    (P + Q).rootMultiplicity a = P.rootMultiplicity a := by
  set m := P.rootMultiplicity a
  have hP_dvd : (X - C a) ^ m ∣ P := Polynomial.pow_rootMultiplicity_dvd P a
  have hQ_dvd : (X - C a) ^ m ∣ Q := (pow_dvd_pow (X - C a) (Nat.le_succ m)).trans hdvd
  have hPQ_dvd : (X - C a) ^ m ∣ P + Q := dvd_add hP_dvd hQ_dvd
  have hP_ndvd : ¬ (X - C a) ^ (m + 1) ∣ P := by
    intro h
    have hle := (Polynomial.le_rootMultiplicity_iff hP).mpr h
    omega
  have hPQ_ndvd : ¬ (X - C a) ^ (m + 1) ∣ P + Q := by
    intro h
    exact hP_ndvd ((dvd_add_left hdvd).mp h)
  have hPQ_ne : P + Q ≠ 0 := by
    intro h0
    apply hPQ_ndvd
    rw [h0]
    exact dvd_zero _
  exact Nat.le_antisymm
    (Nat.lt_succ_iff.mp (lt_of_not_ge fun hle ↦
      hPQ_ndvd ((Polynomial.le_rootMultiplicity_iff hPQ_ne).mp hle)))
    ((Polynomial.le_rootMultiplicity_iff hPQ_ne).mpr hPQ_dvd)

/-- Analytic-order counterpart of `rootMultiplicity_add_eq_of_pow_dvd`. -/
theorem analyticOrderNatAt_add_eq_of_pow_dvd {P Q : ℂ[X]} (hP : P ≠ 0) (a : ℂ)
    (hdvd : (X - C a) ^ (P.rootMultiplicity a + 1) ∣ Q) :
    analyticOrderNatAt (fun w ↦ (P + Q).eval w) a =
      analyticOrderNatAt (fun w ↦ P.eval w) a := by
  have hPQ_ne : P + Q ≠ 0 := by
    intro h0
    have hndvd : ¬ (X - C a) ^ (P.rootMultiplicity a + 1) ∣ P := fun h ↦ by
      have := (Polynomial.le_rootMultiplicity_iff hP).mpr h
      omega
    have heq : P = -Q := eq_neg_of_add_eq_zero_left h0
    exact hndvd (heq ▸ hdvd.neg_right)
  simp only [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hP a,
    Polynomial.analyticOrderAt_eval hPQ_ne a, ENat.toNat_natCast]
  exact rootMultiplicity_add_eq_of_pow_dvd hP a hdvd

/-- If two finitely supported `ℕ`-valued functions satisfy `u z ≤ v z` for all `z ∈ ball c r`
and have equal finite sums over `ball c r`, then they coincide pointwise on `ball c r`. -/
theorem finsum_ball_le_eq_imp_eq {u v : ℂ → ℕ} {c : ℂ} {r : ℝ}
    (hsupp_u : (ball c r ∩ Function.support u).Finite)
    (hsupp_v : (ball c r ∩ Function.support v).Finite)
    (hle : ∀ z ∈ ball c r, u z ≤ v z)
    (hsum : (∑ᶠ z ∈ ball c r, u z) = ∑ᶠ z ∈ ball c r, v z) :
    ∀ z ∈ ball c r, u z = v z := by
  classical
  let S : Finset ℂ := hsupp_u.toFinset ∪ hsupp_v.toFinset
  have hS_ball : ∀ z ∈ S, z ∈ ball c r := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with h | h
    · exact (hsupp_u.mem_toFinset.mp h).1
    · exact (hsupp_v.mem_toFinset.mp h).1
  have hsu : (∑ᶠ z ∈ ball c r, u z) = ∑ z ∈ S, u z := by
    refine finsum_mem_eq_sum_of_subset u (fun z hz ↦ ?_) (fun z hz ↦ hS_ball z hz)
    exact Finset.mem_union_left _ (hsupp_u.mem_toFinset.mpr hz)
  have hsv : (∑ᶠ z ∈ ball c r, v z) = ∑ z ∈ S, v z := by
    refine finsum_mem_eq_sum_of_subset v (fun z hz ↦ ?_) (fun z hz ↦ hS_ball z hz)
    exact Finset.mem_union_right _ (hsupp_v.mem_toFinset.mpr hz)
  rw [hsu, hsv] at hsum
  have heqS : ∀ z ∈ S, u z = v z := by
    have hsum0 : ∑ z ∈ S, (v z - u z) = 0 := by
      have hle' : ∀ z ∈ S, u z ≤ v z := fun z hz ↦ hle z (hS_ball z hz)
      rw [Finset.sum_tsub_distrib S hle']
      omega
    intro z hz
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hsum0 z hz
    have := hle z (hS_ball z hz)
    omega
  intro z hz
  by_cases hzS : z ∈ S
  · exact heqS z hzS
  · have hu0 : u z = 0 := by
      by_contra h
      exact hzS (Finset.mem_union_left _ (hsupp_u.mem_toFinset.mpr ⟨hz, h⟩))
    have hv0 : v z = 0 := by
      by_contra h
      exact hzS (Finset.mem_union_right _ (hsupp_v.mem_toFinset.mpr ⟨hz, h⟩))
    rw [hu0, hv0]

/-! ### Iterated Derivatives of a Local Holomorphic Inverse -/

private lemma hasDerivAt_mvPoly_eval_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (Q : MvPolynomial ℕ ℚ) :
    ∃ Q' : MvPolynomial ℕ ℚ, ∀ z ∈ U,
      HasDerivAt (fun u ↦ MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f u)
          (Q.map (algebraMap ℚ ℂ)))
        (MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f z) (Q'.map (algebraMap ℚ ℂ))) z := by
  have han : ∀ z ∈ U, ∀ k : ℕ, AnalyticAt ℂ (iteratedDeriv k f) z := by
    intro z hz k
    induction k generalizing z with
    | zero => simpa using hf.analyticAt (hU.mem_nhds hz)
    | succ k ih =>
      have hev : iteratedDeriv k f =ᶠ[𝓝 z] iteratedDeriv k f := EventuallyEq.rfl
      have hloc : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ (iteratedDeriv k f) w := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih w hw
      have hd := (ih z hz).deriv
      simpa only [iteratedDeriv_succ] using hd
  refine MvPolynomial.induction_on
    (motive := fun P : MvPolynomial ℕ ℚ ↦ ∃ P' : MvPolynomial ℕ ℚ, ∀ z ∈ U,
      HasDerivAt (fun u ↦ MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f u)
          (P.map (algebraMap ℚ ℂ)))
        (MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f z) (P'.map (algebraMap ℚ ℂ))) z)
    Q ?_ ?_ ?_
  · intro q
    refine ⟨0, fun z _ ↦ ?_⟩
    simpa using hasDerivAt_const z ((algebraMap ℚ ℂ q : ℂ))
  · rintro P₁ P₂ ⟨P₁', h₁⟩ ⟨P₂', h₂⟩
    refine ⟨P₁' + P₂', fun z hz ↦ ?_⟩
    simpa only [map_add] using (h₁ z hz).fun_add (h₂ z hz)
  · rintro P j ⟨P', hP'⟩
    refine ⟨P' * MvPolynomial.X j + P * MvPolynomial.X (j + 1), fun z hz ↦ ?_⟩
    have hXj : HasDerivAt (fun u ↦ iteratedDeriv (j + 1) f u) (iteratedDeriv (j + 2) f z) z := by
      have hd := (han z hz (j + 1)).differentiableAt.hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    have hmul := (hP' z hz).fun_mul hXj
    simpa [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X] using hmul

private lemma mvPoly_rat_eval_mem_algebraicComplex {φ : ℕ → ℂ}
    (hφ : ∀ j : ℕ, φ j ∈ algebraicComplex) (Q : MvPolynomial ℕ ℚ) :
    MvPolynomial.eval φ (Q.map (algebraMap ℚ ℂ)) ∈ algebraicComplex := by
  refine MvPolynomial.induction_on
    (motive := fun P : MvPolynomial ℕ ℚ ↦
      MvPolynomial.eval φ (P.map (algebraMap ℚ ℂ)) ∈ algebraicComplex)
    Q ?_ ?_ ?_
  · intro q
    simp
  · intro P₁ P₂ h₁ h₂
    simpa using add_mem_algebraicComplex h₁ h₂
  · intro P j hP
    simpa using mul_mem_algebraicComplex hP (hφ j)

private lemma iteratedDeriv_invFunOn_eq_mvPoly_div {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U)
    (hderiv : ∀ z ∈ U, deriv f z ≠ 0) :
    ∀ k ≥ 1, ∃ (Q : MvPolynomial ℕ ℚ) (m : ℕ), ∀ w ∈ f '' U,
      iteratedDeriv k (Function.invFunOn f U) w =
        MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
            (Q.map (algebraMap ℚ ℂ)) /
          (deriv f (Function.invFunOn f U w)) ^ m := by
  have hg_diff : DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) :=
    DifferentiableOn.invFunOn hf hU hinj
  have hV_open : IsOpen (f '' U) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
  have hg_deriv : ∀ w ∈ f '' U,
      HasDerivAt (Function.invFunOn f U) (deriv f (Function.invFunOn f U w))⁻¹ w := by
    rintro w ⟨z, hz, rfl⟩
    rw [hinj.leftInvOn_invFunOn hz]
    exact TauCeti.hasDerivAt_invFunOn hf hU hinj hz
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, 1, fun w hw ↦ ?_⟩
    simp only [iteratedDeriv_one, (hg_deriv w hw).deriv, map_one, pow_one, one_div]
  | succ k hk ih =>
    rcases ih with ⟨Q, m, hQ⟩
    obtain ⟨Q', hQ'⟩ := hasDerivAt_mvPoly_eval_iteratedDeriv hf hU Q
    let Qnext : MvPolynomial ℕ ℚ :=
      Q' * MvPolynomial.X 0 - (m : MvPolynomial ℕ ℚ) * Q * MvPolynomial.X 1
    refine ⟨Qnext, m + 2, fun w hw ↦ ?_⟩
    have hg_mem : Function.invFunOn f U w ∈ U := by
      rcases hw with ⟨z, hz, rfl⟩
      rwa [hinj.leftInvOn_invFunOn hz]
    have hg_d := hg_deriv w hw
    have hnum_d : HasDerivAt
        (fun u ↦ MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U u))
          (Q.map (algebraMap ℚ ℂ)))
        (MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
            (Q'.map (algebraMap ℚ ℂ)) *
          (deriv f (Function.invFunOn f U w))⁻¹) w :=
      (hQ' (Function.invFunOn f U w) hg_mem).comp w hg_d
    have hden_f : HasDerivAt (fun u ↦ deriv f (Function.invFunOn f U u))
        (iteratedDeriv 2 f (Function.invFunOn f U w) *
          (deriv f (Function.invFunOn f U w))⁻¹) w := by
      have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f (Function.invFunOn f U w))
          (Function.invFunOn f U w) := by
        have han : AnalyticAt ℂ f (Function.invFunOn f U w) := hf.analyticAt (hU.mem_nhds hg_mem)
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact han.deriv.differentiableAt.hasDerivAt
      exact hf2.comp w hg_d
    have hden_pow : HasDerivAt (fun u ↦ (deriv f (Function.invFunOn f U u)) ^ m)
        ((m : ℂ) * (deriv f (Function.invFunOn f U w)) ^ (m - 1) *
          (iteratedDeriv 2 f (Function.invFunOn f U w) *
            (deriv f (Function.invFunOn f U w))⁻¹)) w :=
      hden_f.pow m
    have hd_ne : deriv f (Function.invFunOn f U w) ≠ 0 := hderiv _ hg_mem
    have hden_ne : (deriv f (Function.invFunOn f U w)) ^ m ≠ 0 := pow_ne_zero m hd_ne
    have hq := hnum_d.div hden_pow hden_ne
    have hev_eq : iteratedDeriv k (Function.invFunOn f U) =ᶠ[𝓝 w]
        fun u ↦ MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U u))
            (Q.map (algebraMap ℚ ℂ)) /
          (deriv f (Function.invFunOn f U u)) ^ m := by
      filter_upwards [hV_open.mem_nhds hw] with u hu
      exact hQ u hu
    have hq_deriv : deriv
        (fun u ↦ MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U u))
            (Q.map (algebraMap ℚ ℂ)) /
          (deriv f (Function.invFunOn f U u)) ^ m) w =
        ((MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
            (Q'.map (algebraMap ℚ ℂ)) *
          (deriv f (Function.invFunOn f U w))⁻¹) *
          (deriv f (Function.invFunOn f U w)) ^ m -
        MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
            (Q.map (algebraMap ℚ ℂ)) *
          ((m : ℂ) * (deriv f (Function.invFunOn f U w)) ^ (m - 1) *
            (iteratedDeriv 2 f (Function.invFunOn f U w) *
              (deriv f (Function.invFunOn f U w))⁻¹))) /
          ((deriv f (Function.invFunOn f U w)) ^ m) ^ 2 :=
      hq.deriv
    rw [iteratedDeriv_succ, hev_eq.deriv_eq, hq_deriv]
    set d := deriv f (Function.invFunOn f U w)
    set N := MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
        (Q.map (algebraMap ℚ ℂ))
    set N' := MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
        (Q'.map (algebraMap ℚ ℂ))
    set d2 := iteratedDeriv 2 f (Function.invFunOn f U w)
    have hQnext_eval :
        MvPolynomial.eval (fun j ↦ iteratedDeriv (j + 1) f (Function.invFunOn f U w))
            (Qnext.map (algebraMap ℚ ℂ)) =
          N' * d - (m : ℂ) * N * d2 := by
      simp only [Qnext, map_sub, map_mul, map_natCast, MvPolynomial.map_X, MvPolynomial.eval_X,
        Nat.zero_add, Nat.reduceAdd, iteratedDeriv_one]
      rfl
    rw [hQnext_eval]
    rcases m with _ | m'
    · simp only [pow_zero, mul_one, zero_mul, sub_zero, Nat.cast_zero, zero_add]
      field_simp [hd_ne]
      ring
    · simp only [Nat.add_sub_cancel]
      field_simp [hd_ne]
      ring

/-- If `f` is holomorphic and injective on an open set `U` with nonvanishing derivative on `U`,
all derivatives of `f` send `U ∩ algebraicComplex` into `algebraicComplex`, and `w ∈ f '' U`
lies in `algebraicComplex` with `invFunOn f U w ∈ algebraicComplex`, then every iterated
derivative of `invFunOn f U` at `w` lies in `algebraicComplex`. -/
theorem iteratedDeriv_invFunOn_mem_algebraicComplex {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U)
    (hderiv : ∀ z ∈ U, deriv f z ≠ 0)
    (hf_alg : ∀ z ∈ U, ∀ j : ℕ, z ∈ algebraicComplex → iteratedDeriv j f z ∈ algebraicComplex)
    {w : ℂ} (hw : w ∈ f '' U) (hw_alg : Function.invFunOn f U w ∈ algebraicComplex) (k : ℕ) :
    iteratedDeriv k (Function.invFunOn f U) w ∈ algebraicComplex := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa only [iteratedDeriv_zero] using hw_alg
  · obtain ⟨Q, m, hQ⟩ := iteratedDeriv_invFunOn_eq_mvPoly_div hf hU hinj hderiv k hk
    rw [hQ w hw]
    have hg_mem : Function.invFunOn f U w ∈ U := by
      rcases hw with ⟨z, hz, rfl⟩
      rwa [hinj.leftInvOn_invFunOn hz]
    refine div_mem_algebraicComplex (mvPoly_rat_eval_mem_algebraicComplex ?_ Q) ?_
    · intro j
      exact hf_alg _ hg_mem (j + 1) hw_alg
    · refine pow_mem_algebraicComplex ?_ m
      simpa only [iteratedDeriv_one] using hf_alg _ hg_mem 1 hw_alg

end Papers.arxiv_2401_01907

