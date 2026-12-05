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
public import Papers.arxiv_2401_01907.AnalyticTools
public import Papers.arxiv_2401_01907.Defs
public import Papers.arxiv_2401_01907.LimitProperties
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.SetTheory.Cardinal.Basic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Contour.Curve.Circle.Basic

/-!
# Main Theorems of arXiv:2401.01907

This module collects the main theorems of Diego Alves, *"On a version of the problem B of Mahler
involving derivatives"* (`arXiv:2401.01907`), together with non-vacuity and joint-satisfiability
verifications for the analytic tools (`rouche_jordanDomain`, `hurwitz_ball`) established in
`AnalyticTools.lean`.

## Main declarations

* `Papers.arxiv_2401_01907.not_injective_of_isTranscendentalEntire`: no transcendental entire
  function is injective on `ℂ` (supporting the Problem B inverse-image remark).
* `Papers.arxiv_2401_01907.alves_theorem_aqf_eq`: uncountably many transcendental entire
  functions `f` with rational Taylor coefficients satisfy `f^(j)(ℚbar) = ℚbar` and
  `(f^(j))⁻¹(ℚbar) = ℚbar` for all `j : ℕ`.
* `Papers.arxiv_2401_01907.alves_theorem_aqf`: literal set-inclusion form of Alves's main
  theorem (`f^(j)(ℚbar) ⊆ ℚbar` and `(f^(j))⁻¹(ℚbar) ⊆ ℚbar` for all `j : ℕ`).
* `Papers.arxiv_2401_01907.alves_problem_B_derivatives`: affirmative existence answer to
  "Problem B involving derivatives".
* `Papers.arxiv_2401_01907.marques_moreira_theorem_1`: Theorem 1 of Marques and Moreira (2017)
  (`f(ℚbar) = f⁻¹(ℚbar) = ℚbar`).
* `Papers.arxiv_2401_01907.stackel_theorem_1902`: Stäckel's 1902 local inverse theorem around
  the origin (`f(z) = -z + ∑_{h=2}^∞ f_h z^h`).
* `Papers.arxiv_2401_01907.rouche_jordanDomain_nonvacuous` and
  `Papers.arxiv_2401_01907.hurwitz_ball_nonvacuous`: concrete intended-domain instantiations of
  the Rouché and Hurwitz theorems.

## Source correspondence

Corresponds to `cimart.tex` (`arXiv:2401.01907`):
* Section 1 (`cimart.tex:42`): `IsTranscendentalOn`, `isTranscendentalOn_univ_iff`,
  `isTranscendentalOn_univ_exp`, `isTranscendentalOn_univ_sin`, `isTranscendentalOn_univ_cos`.
* `questionD` (`cimart.tex:47-48`): `stackel_theorem_1902`.
* `questionB` (`cimart.tex:52-55`): `not_injective_of_isTranscendentalEntire`.
* Theorem (`cimart.tex:56-58`, Cf. Theorem 1 of Marques–Moreira 2017): `marques_moreira_theorem_1`.
* `questionBD` (`cimart.tex:60-63`): `alves_problem_B_derivatives`.
* Theorem `\label{aqf}` (`cimart.tex:70-72`): `alves_theorem_aqf` and `alves_theorem_aqf_eq`.
* `TR` (`cimart.tex:74-79`): `rouche_jordanDomain` and `rouche_ball`.
* `Teorema de H` (`cimart.tex:82-84`): `hurwitz_ball`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01907

open Complex Filter Metric Polynomial Set Topology
open scoped Topology

/-! ### Uncountability of Binary Choice Sequences -/

private lemma uncountable_nat_bool : Uncountable (ℕ → Bool) := by
  classical
  let e : (ℕ → Bool) ≃ Set ℕ :=
    { toFun := fun s ↦ {n | s n = true}
      invFun := fun S n ↦ decide (n ∈ S)
      left_inv := fun s ↦ funext fun n ↦ by
        cases h : s n <;> simp [h]
      right_inv := fun S ↦ by
        ext n
        simp }
  have hcard : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    rw [Cardinal.mk_congr e, Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor Cardinal.aleph0
  exact Cardinal.aleph0_lt_mk_iff.mp hcard

/-! ### Non-Injectivity of Transcendental Entire Functions -/

/-- No transcendental entire function `f : ℂ → ℂ` is globally injective (hence no such function
admits a global inverse function, explaining the inverse-image interpretation of Mahler's Problem
B). -/
theorem not_injective_of_isTranscendentalEntire {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) : ¬ Function.Injective f := by
  intro hinj
  have hopen : IsOpen (f '' ball (0 : ℂ) 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      hf.differentiable.differentiableOn hinj.injOn
  have hne : (f '' ball (0 : ℂ) 1).Nonempty :=
    ⟨f 0, 0, mem_ball_self zero_lt_one, rfl⟩
  obtain ⟨w, ⟨z₁, hz₁, hw₁⟩, ⟨z₂, hz₂, hw₂⟩⟩ :=
    (hf.dense_image_exterior 1).inter_open_nonempty (f '' ball (0 : ℂ) 1) hopen hne
  have heq : z₁ = z₂ := hinj (hw₁.trans hw₂.symm)
  rw [mem_ball_zero_iff] at hz₁
  rw [mem_ofPred_eq] at hz₂
  rw [heq] at hz₁
  linarith

/-! ### Main Theorem and Corollaries -/

/-- **Main Theorem (strong equality form)**: there are uncountably many transcendental entire
functions `f : ℂ → ℂ` with rational Taylor coefficients at `0` such that
`f^(j)(ℚbar) = ℚbar` and `(f^(j))⁻¹(ℚbar) = ℚbar` for every `j : ℕ`. -/
theorem alves_theorem_aqf_eq :
    Uncountable {f : ℂ → ℂ |
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        ∀ j : ℕ,
          iteratedDeriv j f '' algebraicComplex = algebraicComplex ∧
          iteratedDeriv j f ⁻¹' algebraicComplex = algebraicComplex} := by
  have : Uncountable (ℕ → Bool) := uncountable_nat_bool
  let φ : (ℕ → Bool) → {f : ℂ → ℂ |
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        ∀ j : ℕ,
          iteratedDeriv j f '' algebraicComplex = algebraicComplex ∧
          iteratedDeriv j f ⁻¹' algebraicComplex = algebraicComplex} :=
    fun s ↦ ⟨limitFun 0 s,
      limitFun_isTranscendentalEntire 0 s,
      limitFun_hasRationalCoeffs 0 s,
      fun j ↦ ⟨iteratedDeriv_limitFun_image_eq 0 s j,
        iteratedDeriv_limitFun_preimage_eq 0 s j⟩⟩
  refine Function.Injective.uncountable (f := φ) fun s₁ s₂ h ↦ ?_
  exact limitFun_injective 0 (congrArg Subtype.val h)

/-- **Main Theorem of Alves**: there are uncountably many transcendental entire functions
`f : ℂ → ℂ` with rational Taylor coefficients at `0` such that
`f^(j)(ℚbar) ⊆ ℚbar` and `(f^(j))⁻¹(ℚbar) ⊆ ℚbar` for every `j : ℕ`. -/
theorem alves_theorem_aqf :
    Uncountable {f : ℂ → ℂ |
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        ∀ j : ℕ,
          iteratedDeriv j f '' algebraicComplex ⊆ algebraicComplex ∧
          iteratedDeriv j f ⁻¹' algebraicComplex ⊆ algebraicComplex} := by
  have : Uncountable (ℕ → Bool) := uncountable_nat_bool
  let φ : (ℕ → Bool) → {f : ℂ → ℂ |
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        ∀ j : ℕ,
          iteratedDeriv j f '' algebraicComplex ⊆ algebraicComplex ∧
          iteratedDeriv j f ⁻¹' algebraicComplex ⊆ algebraicComplex} :=
    fun s ↦ ⟨limitFun 0 s,
      limitFun_isTranscendentalEntire 0 s,
      limitFun_hasRationalCoeffs 0 s,
      fun j ↦ ⟨(iteratedDeriv_limitFun_image_eq 0 s j).subset,
        (iteratedDeriv_limitFun_preimage_eq 0 s j).subset⟩⟩
  refine Function.Injective.uncountable (f := φ) fun s₁ s₂ h ↦ ?_
  exact limitFun_injective 0 (congrArg Subtype.val h)

/-- **Affirmative answer to Problem B involving derivatives**: there exists a transcendental entire
function `f : ℂ → ℂ` with rational Taylor coefficients at `0` such that
`f^(j)(ℚbar) ⊆ ℚbar` and `(f^(j))⁻¹(ℚbar) ⊆ ℚbar` for every `j : ℕ`. -/
theorem alves_problem_B_derivatives :
    ∃ f : ℂ → ℂ,
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        ∀ j : ℕ,
          iteratedDeriv j f '' algebraicComplex ⊆ algebraicComplex ∧
          iteratedDeriv j f ⁻¹' algebraicComplex ⊆ algebraicComplex :=
  ⟨limitFun 0 (fun _ ↦ false),
    limitFun_isTranscendentalEntire 0 (fun _ ↦ false),
    limitFun_hasRationalCoeffs 0 (fun _ ↦ false),
    fun j ↦ ⟨(iteratedDeriv_limitFun_image_eq 0 (fun _ ↦ false) j).subset,
      (iteratedDeriv_limitFun_preimage_eq 0 (fun _ ↦ false) j).subset⟩⟩

/-- **Theorem 1 of Marques and Moreira (2017)**: there are uncountably many transcendental entire
functions `f : ℂ → ℂ` with rational Taylor coefficients at `0` such that
`f(ℚbar) = f⁻¹(ℚbar) = ℚbar`. -/
theorem marques_moreira_theorem_1 :
    Uncountable {f : ℂ → ℂ |
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        f '' algebraicComplex = algebraicComplex ∧
        f ⁻¹' algebraicComplex = algebraicComplex} := by
  have : Uncountable (ℕ → Bool) := uncountable_nat_bool
  let φ : (ℕ → Bool) → {f : ℂ → ℂ |
      Complex.IsTranscendentalEntire f ∧ HasRationalCoeffs f ∧
        f '' algebraicComplex = algebraicComplex ∧
        f ⁻¹' algebraicComplex = algebraicComplex} :=
    fun s ↦ ⟨limitFun 0 s,
      limitFun_isTranscendentalEntire 0 s,
      limitFun_hasRationalCoeffs 0 s,
      by simpa only [iteratedDeriv_zero] using iteratedDeriv_limitFun_image_eq 0 s 0,
      by simpa only [iteratedDeriv_zero] using iteratedDeriv_limitFun_preimage_eq 0 s 0⟩
  refine Function.Injective.uncountable (f := φ) fun s₁ s₂ h ↦ ?_
  exact limitFun_injective 0 (congrArg Subtype.val h)

/-! ### Theorem of Stäckel (1902) -/

/-- **Theorem of Stäckel (1902)**: there exist an open connected neighborhood `Ω` of `0`, a
transcendental analytic function `f` on `Ω` with rational Taylor coefficients `c 0 = 0`,
`c 1 = -1` and power series `f(z) = -z + ∑_{h=2}^∞ c_h z^h` converging on `Ω` (in fact
everywhere), and an analytic local inverse `g` on `Ω` (`f (g z) = z` and `g (f z) = z`) such
that all iterated derivatives `iteratedDeriv k f` and `iteratedDeriv k g` map `Ω ∩ ℚbar` into
`ℚbar`. -/
theorem stackel_theorem_1902 :
    ∃ (Ω : Set ℂ) (f g : ℂ → ℂ) (c : ℕ → ℚ),
      IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : ℂ) ∈ Ω ∧
      IsTranscendentalOn Ω f ∧ HasRationalCoeffs f ∧
      c 0 = 0 ∧ c 1 = -1 ∧
      (∀ h : ℕ, (c h : ℂ) = iteratedDeriv h f 0 / (Nat.factorial h : ℂ)) ∧
      (∀ z ∈ Ω, HasSum (fun h : ℕ ↦ (c (h + 2) : ℂ) * z ^ (h + 2)) (f z + z)) ∧
      AnalyticOnNhd ℂ g Ω ∧
      (∀ z ∈ Ω, f (g z) = z) ∧ (∀ z ∈ Ω, g (f z) = z) ∧
      (∀ z ∈ Ω, z ∈ algebraicComplex → ∀ k : ℕ,
        iteratedDeriv k f z ∈ algebraicComplex ∧ iteratedDeriv k g z ∈ algebraicComplex) := by
  obtain ⟨Ω, f, g, hΩ_open, hΩ_conn, h0Ω, hf_trans, hf_rat, hf0, hf_d0, hg_an,
    hfg, hgf, halg⟩ := exists_stackel_local_inverse (fun _ ↦ false)
  have hrat := (hasRationalCoeffs_iff.mp hf_rat).2
  choose c hc using hrat
  have hc_eq : ∀ h : ℕ, (c h : ℂ) = iteratedDeriv h f 0 / (Nat.factorial h : ℂ) := fun h ↦ hc h
  have hc0 : c 0 = 0 := by
    apply Rat.cast_injective (α := ℂ)
    rw [hc_eq 0, iteratedDeriv_zero, hf0, Nat.factorial_zero, Nat.cast_one, div_one, Rat.cast_zero]
  have hc1 : c 1 = -1 := by
    apply Rat.cast_injective (α := ℂ)
    rw [hc_eq 1, iteratedDeriv_one, hf_d0, Nat.factorial_one, Nat.cast_one, div_one,
      Rat.cast_neg, Rat.cast_one]
  have hsum : ∀ z ∈ Ω, HasSum (fun h : ℕ ↦ (c (h + 2) : ℂ) * z ^ (h + 2)) (f z + z) := by
    intro z _
    have htaylor := Complex.hasSum_taylorSeries_of_entire
      (hasRationalCoeffs_iff.mp hf_rat).1 0 z
    have htaylor' : HasSum (fun h : ℕ ↦ (c h : ℂ) * z ^ h) (f z) := by
      refine htaylor.congr_fun fun h ↦ ?_
      simp only [sub_zero, smul_eq_mul, hc_eq h]
      ring
    have hsplit := (hasSum_nat_add_iff' 2 (f := fun h : ℕ ↦ (c h : ℂ) * z ^ h)).mpr htaylor'
    simpa [Finset.sum_range_succ, hc0, hc1, sub_neg_eq_add] using hsplit
  exact ⟨Ω, f, g, c, hΩ_open, hΩ_conn, h0Ω, hf_trans, hf_rat, hc0, hc1, hc_eq, hsum, hg_an,
    hfg, hgf, halg⟩

/-! ### Intended-Domain Non-Vacuity Checks -/

/-- Intended-domain joint satisfiability check for `rouche_jordanDomain` on the closed unit disc
with `f z = z^2` and `g z = z^2 + (1 / 2) * z`. -/
theorem rouche_jordanDomain_nonvacuous :
    (∑ᶠ z ∈ closedBall (0 : ℂ) 1, analyticOrderNatAt (fun z : ℂ ↦ z ^ 2) z) =
      ∑ᶠ z ∈ closedBall (0 : ℂ) 1,
        analyticOrderNatAt (fun z : ℂ ↦ z ^ 2 + (1 / 2 : ℂ) * z) z := by
  let γ : ℝ → ℂ := circleMap 0 1
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfr : frontier (closedBall (0 : ℂ) 1) = sphere (0 : ℂ) 1 :=
    frontier_closedBall (0 : ℂ) one_ne_zero
  have hV_dom : IsConnected (closedBall (0 : ℂ) 1 \ frontier (closedBall (0 : ℂ) 1)) := by
    rw [hfr, closedBall_sdiff_sphere]
    exact ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hinj : InjOn γ (Ico 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    have hexp : Complex.exp (↑s * Complex.I) = Complex.exp (↑t * Complex.I) := by
      simpa [γ, circleMap] using hst
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_re : (s : ℝ) = t + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        add_im, intCast_im, re_ofNat, mul_re, intCast_re, zero_mul, sub_zero] at him
      simpa [mul_comm, mul_assoc] using him
    have hs_mem := mem_Ico.mp hs
    have ht_mem := mem_Ico.mp ht
    have hlt1 : -((2 * Real.pi)) < (k : ℝ) * (2 * Real.pi) := by linarith
    have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have hk_gt : (-1 : ℝ) < k := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_int : k = 0 := by
      have hk1 : -1 < k := by exact_mod_cast hk_gt
      have hk2 : k < 1 := by exact_mod_cast hk_lt
      omega
    rw [hk_int, Int.cast_zero, zero_mul, add_zero] at hk_re
    exact hk_re
  have hbdry : γ '' Icc 0 (2 * Real.pi) = frontier (closedBall (0 : ℂ) 1) := by
    rw [hfr, ← uIcc_of_le hpi.le]
    simpa [γ, abs_one] using Complex.image_circleMap_uIcc (0 : ℂ) 1
  have hrouche := rouche_jordanDomain
    (U := univ) (V := closedBall (0 : ℂ) 1)
    (f := fun z : ℂ ↦ z ^ 2) (g := fun z : ℂ ↦ z ^ 2 + (1 / 2 : ℂ) * z)
    (γ := γ) (a := 0) (b := 2 * Real.pi)
    isOpen_univ isPreconnected_univ
    (analyticOnNhd_id.pow 2)
    ((analyticOnNhd_id.pow 2).add (analyticOnNhd_const.mul analyticOnNhd_id))
    (subset_univ _) isClosed_closedBall isBounded_closedBall hV_dom hpi
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap (0 : ℂ) 1).contDiffOn)
    (by simp [γ, circleMap, Complex.exp_two_pi_mul_I])
    hinj hbdry
    (fun z hz ↦ by
      have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hfr ▸ hz)
      have hdiff : z ^ 2 - (z ^ 2 + (1 / 2 : ℂ) * z) = -(1 / 2 : ℂ) * z := by ring
      rw [hdiff, norm_mul, norm_neg, norm_pow, hzn, one_pow, mul_one]
      norm_num)
  exact hrouche.1

/-- Intended-domain joint satisfiability check for `hurwitz_ball` on `ball (0 : ℂ) 1` with
`F n z = z - 1 / (n + 2)` converging locally uniformly to `f z = z`. -/
theorem hurwitz_ball_nonvacuous :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (fun z : ℂ ↦ z - 1 / ((n : ℂ) + 2)) z) =
        ∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt (fun z : ℂ ↦ z) z := by
  refine hurwitz_ball (G := univ)
    (F := fun (n : ℕ) (z : ℂ) ↦ z - 1 / ((n : ℂ) + 2)) (f := fun z : ℂ ↦ z)
    (a := 0) (R := 1)
    isOpen_univ
    (fun n ↦ analyticOnNhd_id.sub analyticOnNhd_const)
    ?_ (subset_univ _) ?_
  · intro K _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    rw [eventually_atTop]
    refine ⟨M, fun n hn z _ ↦ ?_⟩
    have hdist : dist z (z - 1 / ((n : ℂ) + 2)) = 1 / ((n : ℝ) + 2) := by
      rw [dist_eq_norm, sub_sub_cancel, norm_div, norm_one]
      have hnorm : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h := Complex.norm_natCast (n + 2)
        push_cast at h
        exact h
      rw [hnorm]
    rw [hdist]
    have hM_lt : 1 / ε < (n : ℝ) + 2 :=
      lt_of_lt_of_le hM (by exact_mod_cast Nat.le_add_right_of_le hn)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
      ((div_lt_iff₀ hε).mp hM_lt |>.trans_eq (mul_comm _ _))
  · intro z hz
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    intro h0
    rw [h0, norm_zero] at hzn
    norm_num at hzn

end Papers.arxiv_2401_01907
