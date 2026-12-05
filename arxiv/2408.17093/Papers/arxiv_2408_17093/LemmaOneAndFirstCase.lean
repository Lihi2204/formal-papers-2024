module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17093.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lemma 1, Critical-Point Reduction, and First Direct-Riesz Case for `arxiv:2408.17093`

Proves Lemma 1 (`hvF1F2Kernel_nonpos` and `hvF1F2Kernel_nonneg`), the endpoint bounds
`hvF_zero_nonneg` and `hvF_one_nonneg`, the derivative and critical-point reduction
`hvF_nonneg_of_hvF1_hvF2`, and the Section 2.1 monotonicity, convexity, and positivity analysis
for `hvF1` and `hvPhi1`.

## Main results

* `Papers.arxiv_2408_17093.hvF1F2Kernel_nonpos`,
  `Papers.arxiv_2408_17093.hvF1F2Kernel_nonneg`: sign of the shared kernel `hvF1F2Kernel`
  (Lemma 1).
* `Papers.arxiv_2408_17093.hvF_zero_nonneg`, `Papers.arxiv_2408_17093.hvF_one_nonneg`,
  `Papers.arxiv_2408_17093.hvF_nonneg_of_hvF1_hvF2`: endpoint bounds and critical-point
  reduction from `hvF` to `hvF1` and `hvF2`.
* `Papers.arxiv_2408_17093.hvF1_antitoneOn`,
  `Papers.arxiv_2408_17093.hvF1_half_nonneg_iff_hvPhi1_nonneg`,
  `Papers.arxiv_2408_17093.hvPhi1_strictConvexOn`, `Papers.arxiv_2408_17093.hvPhi1_nonneg`,
  `Papers.arxiv_2408_17093.hvF1_nonneg_of_mem_Ioc`: first direct-Riesz case (`r ∈ (0, 1/2]`).

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Section 2 (L172–188), Lemma 1 (L195–221), and Subsection 2.1
(L189–341), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Elementary Log, Power, and Trig Helpers -/

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_eight_eq : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_sixteen_eq : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_thirtytwo_eq : Real.log 32 = 5 * Real.log 2 := by
  rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma two_mul_log_sqrt_two_div_two : 2 * Real.log (Real.sqrt 2 / 2) = -Real.log 2 := by
  have hsq : (Real.sqrt 2 / 2) ^ (2 : ℕ) = (2 : ℝ)⁻¹ := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [show (2 : ℝ) * Real.log (Real.sqrt 2 / 2) =
    ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2 / 2) by norm_num, ← Real.log_pow, hsq, Real.log_inv]

private lemma sin_eq_cos_sub_half_pi (y : ℝ) : Real.sin y = Real.cos (y - Real.pi / 2) := by
  rw [← Real.cos_neg (y - Real.pi / 2), neg_sub, Real.cos_pi_div_two_sub]

private lemma four_rpow_eq_sq (s : ℝ) : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]

private lemma two_rpow_add_one (s : ℝ) : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by
  rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring

private lemma two_rpow_two_mul_add_one (s : ℝ) :
    (2 : ℝ) ^ (2 * s + 1) = 2 * ((2 : ℝ) ^ s) ^ 2 := by
  rw [Real.rpow_add zero_lt_two, Real.rpow_one,
    show (2 : ℝ) * s = s * (2 : ℕ) by ring, Real.rpow_mul zero_le_two, Real.rpow_natCast]; ring

/-! ### Lemma 1: Sign of `hvF1F2Kernel` -/

private lemma hvF1F2Kernel_sub_two (r p s : ℝ) :
    hvF1F2Kernel r p s =
      hvF1F2Kernel r 2 s + (p - 2) * (1 - r) * (r ^ s - 1) * (r ^ s - r) := by
  simp only [hvF1F2Kernel_apply]; ring

private lemma hvF1F2Kernel_zero {p s : ℝ} (hs : 1 < s) : hvF1F2Kernel 0 p s = 0 := by
  simp only [hvF1F2Kernel_apply]
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  ring

private lemma hvF1F2Kernel_coeff_nonneg {r s : ℝ} (hs : 1 ≤ s) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - r) * (r ^ s - 1) * (r ^ s - r) := by
  have hrsr : r ^ s ≤ r := by
    by_cases hr0 : r = 0
    · subst hr0; rw [Real.zero_rpow (by linarith)]
    · have hsub := Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne hr.1 (Ne.symm hr0)) hr.2 hs
      rwa [Real.rpow_one] at hsub
  rw [mul_assoc]
  exact mul_nonneg (sub_nonneg.mpr hr.2) (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (Real.rpow_le_one hr.1 hr.2 (le_trans zero_le_one hs)))
    (sub_nonpos.mpr hrsr))

private lemma hvF1F2Kernel_two_eq {r s : ℝ} (hr : 0 < r) :
    hvF1F2Kernel r 2 s =
      2 * r ^ 2 * ((r ^ (2 * s - 2) - 1) + (s - 1) * (r ^ (s - 2) - r ^ s)) := by
  simp only [hvF1F2Kernel_apply]
  have hA : r ^ (2 * s - 2) = r ^ (2 * s) / r ^ 2 := by
    rw [Real.rpow_sub hr, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hB : r ^ (s - 2) = r ^ s / r ^ 2 := by
    rw [Real.rpow_sub hr, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hC : r ^ (s - 1) = r ^ s / r := by rw [Real.rpow_sub hr, Real.rpow_one]
  have hD : r ^ (s + 1) = r ^ s * r := by rw [Real.rpow_add hr, Real.rpow_one]
  have hE : r ^ (2 * s) = (r ^ s) ^ 2 := by
    rw [show (2 : ℝ) * s = s * (2 : ℕ) by ring, Real.rpow_mul hr.le, Real.rpow_natCast]
  rw [hA, hB, hC, hD, hE]; field_simp [hr.ne']; ring

private def lemma1Chi (s r : ℝ) : ℝ := (r ^ (2 * s - 2) - 1) + (s - 1) * (r ^ (s - 2) - r ^ s)

private def lemma1Psi (s r : ℝ) : ℝ := 2 * r ^ s - s * r ^ 2 + s - 2

private lemma hasDerivAt_lemma1Psi (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (lemma1Psi s) (2 * s * (r ^ (s - 1) - r)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ s) (2 * (s * r ^ (s - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ s * x ^ 2) (s * ((2 : ℕ) * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul s
  refine (((h1.sub h2).add (hasDerivAt_const r (s - 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [lemma1Psi]; ring)).congr_deriv (by ring)

private lemma hasDerivAt_lemma1Chi (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (lemma1Chi s) ((s - 1) * r ^ (s - 3) * lemma1Psi s r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * s - 2) - 1)
      ((2 * s - 2) * r ^ (2 * s - 2 - 1)) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (s - 1) * (x ^ (s - 2) - x ^ s))
      ((s - 1) * ((s - 2) * r ^ (s - 2 - 1) - s * r ^ (s - 1))) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).sub
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))).const_mul (s - 1)
  refine (h1.add h2).congr_deriv ?_
  dsimp only [lemma1Psi]
  have ha : r ^ (2 * s - 2 - 1) = r ^ (s - 3) * r ^ s := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hb : r ^ (s - 1) = r ^ (s - 3) * r ^ 2 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; ring
  have hc : r ^ (s - 2 - 1) = r ^ (s - 3) := by congr 1; ring
  rw [ha, hb, hc]; ring

private lemma lemma1Chi_nonpos {s r : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) : lemma1Chi s r ≤ 0 := by
  have hpsi_anti : AntitoneOn (lemma1Psi s) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_lemma1Psi s hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_lemma1Psi s
        (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hasDerivAt_lemma1Psi s hxm.1).deriv]
    have hsub : x ^ (s - 1) ≤ x := by
      have h : x ^ (s - 1) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hxm.1 hxm.2 (by linarith [hs.1])
      rwa [Real.rpow_one] at h
    have hs0 : 0 ≤ s := by linarith [hs.1]
    nlinarith
  have hpsi_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ lemma1Psi s x := fun x hx ↦ by
    have h1 : lemma1Psi s 1 = 0 := by simp [lemma1Psi]
    rw [← h1]; exact hpsi_anti hx ⟨zero_lt_one, le_rfl⟩ hx.2
  have hchi_mono : MonotoneOn (lemma1Chi s) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_lemma1Chi s hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_lemma1Chi s
        (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hasDerivAt_lemma1Chi s hxm.1).deriv]
    exact mul_nonneg (mul_nonneg (by linarith [hs.1]) (Real.rpow_nonneg hxm.1.le _))
      (hpsi_nonneg x hxm)
  have hchi1 : lemma1Chi s 1 = 0 := by simp [lemma1Chi]
  rw [← hchi1]; exact hchi_mono hr ⟨zero_lt_one, le_rfl⟩ hr.2

private lemma lemma1Chi_nonneg {s r : ℝ} (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ lemma1Chi s r := by
  have hpsi_mono : MonotoneOn (lemma1Psi s) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_lemma1Psi s hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_lemma1Psi s
        (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hasDerivAt_lemma1Psi s hxm.1).deriv]
    have hsub : x ≤ x ^ (s - 1) := by
      have h : x ^ (1 : ℝ) ≤ x ^ (s - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hxm.1 hxm.2 (by linarith [hs.2])
      rwa [Real.rpow_one] at h
    have hs0 : 0 ≤ s := by linarith [hs.1]
    nlinarith
  have hpsi_nonpos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, lemma1Psi s x ≤ 0 := fun x hx ↦ by
    have h1 : lemma1Psi s 1 = 0 := by simp [lemma1Psi]
    rw [← h1]; exact hpsi_mono hx ⟨zero_lt_one, le_rfl⟩ hx.2
  have hchi_anti : AntitoneOn (lemma1Chi s) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_lemma1Chi s hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_lemma1Chi s
        (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hasDerivAt_lemma1Chi s hxm.1).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [hs.1]) (Real.rpow_nonneg hxm.1.le _)) (hpsi_nonpos x hxm)
  have hchi1 : lemma1Chi s 1 = 0 := by simp [lemma1Chi]
  rw [← hchi1]; exact hchi_anti hr ⟨zero_lt_one, le_rfl⟩ hr.2

/-- First sign inequality for `hvF1F2Kernel`: for `p ∈ [4/3, 2]`, `s ∈ [2, 4]`, and
`r ∈ [0, 1]`, `hvF1F2Kernel r p s ≤ 0`. -/
theorem hvF1F2Kernel_nonpos {r p s : ℝ} (hp : p ∈ Set.Icc (4 / 3 : ℝ) 2)
    (hs : s ∈ Set.Icc (2 : ℝ) 4) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    hvF1F2Kernel r p s ≤ 0 := by
  by_cases hr0 : r = 0
  · subst hr0; rw [hvF1F2Kernel_zero (by linarith [hs.1])]
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rw [hvF1F2Kernel_sub_two]
    have h2 : hvF1F2Kernel r 2 s ≤ 0 := by
      rw [hvF1F2Kernel_two_eq hrpos]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (lemma1Chi_nonpos hs ⟨hrpos, hr.2⟩)
    have hcoeff := hvF1F2Kernel_coeff_nonneg (s := s) (by linarith [hs.1]) hr
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.2) hcoeff]

/-- Second sign inequality for `hvF1F2Kernel`: for `p ∈ [2, 4]`, `s ∈ [4/3, 2]`, and
`r ∈ [0, 1]`, `0 ≤ hvF1F2Kernel r p s`. -/
theorem hvF1F2Kernel_nonneg {r p s : ℝ} (hp : p ∈ Set.Icc (2 : ℝ) 4)
    (hs : s ∈ Set.Icc (4 / 3 : ℝ) 2) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ hvF1F2Kernel r p s := by
  by_cases hr0 : r = 0
  · subst hr0; rw [hvF1F2Kernel_zero (by linarith [hs.1])]
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rw [hvF1F2Kernel_sub_two]
    have h2 : 0 ≤ hvF1F2Kernel r 2 s := by
      rw [hvF1F2Kernel_two_eq hrpos]
      exact mul_nonneg (by positivity) (lemma1Chi_nonneg hs ⟨hrpos, hr.2⟩)
    have hcoeff := hvF1F2Kernel_coeff_nonneg (s := s) (by linarith [hs.1]) hr
    linarith [mul_nonneg (sub_nonneg.mpr hp.1) hcoeff]

/-! ### Boundary Values and Critical-Point Reduction for `hvF` -/

private def hvZeroAux (x : ℝ) : ℝ :=
  Real.log (Real.cos x) + (2 * Real.log 2 / Real.pi) * x

private lemma hasDerivAt_hvZeroAux {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt hvZeroAux (-Real.tan x + 2 * Real.log 2 / Real.pi) x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cos u)) (-Real.tan x) x := by
    refine ((Real.hasDerivAt_cos x).log hcos.ne').congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos, neg_div]
  have h2 : HasDerivAt (fun u : ℝ ↦ (2 * Real.log 2 / Real.pi) * u)
      (2 * Real.log 2 / Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.log 2 / Real.pi)
  exact (h1.add h2).congr_deriv (by ring)

/-- Boundary inequality `F(0) ≥ 0` for `4 / 3 < p < 2` and `s = rieszConjExp p`. -/
theorem hvF_zero_nonneg {p s : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2) (hs : s = rieszConjExp p) :
    0 ≤ hvF 0 p s := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 < p := by linarith
  have hs_pos : 0 < s := by
    rw [hs]; have := rieszConjExp_mem_Ioo_two_four hp.1 hp.2; linarith
  have hps : p / s = p - 1 := by
    rw [hs]; exact div_rieszConjExp_eq_sub_one hp0.ne' hp1.ne'
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp1
  have hx_mem : Real.pi / (2 * p) ∈ Set.Ico (Real.pi / 4) (Real.pi / 2) :=
    ⟨(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos, hp.2]),
     (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos, hp1])⟩
  have hsub : ∀ u ∈ Set.Ico (Real.pi / 4) (Real.pi / 2),
      u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun u hu ↦
    ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
  have hanti : AntitoneOn hvZeroAux (Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun u hu ↦ (hasDerivAt_hvZeroAux (hsub u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hasDerivAt_hvZeroAux
        (hsub u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hum := interior_subset hu
    have hu' := hsub u hum
    rw [(hasDerivAt_hvZeroAux hu').deriv]
    have htan : 1 ≤ Real.tan u := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu' hum.1
    have hlog : 2 * Real.log 2 / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]; linarith [Real.log_two_lt_d9, Real.pi_gt_three]
    linarith
  have hgx : hvZeroAux (Real.pi / (2 * p)) ≤ hvZeroAux (Real.pi / 4) :=
    hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx_mem hx_mem.1
  have hg4 : hvZeroAux (Real.pi / 4) = 0 := by
    simp only [hvZeroAux, Real.cos_pi_div_four]
    have hpi : 2 * Real.log 2 / Real.pi * (Real.pi / 4) = Real.log 2 / 2 := by
      field_simp [Real.pi_ne_zero]; norm_num
    linarith [two_mul_log_sqrt_two_div_two]
  rw [hg4] at hgx
  have hlog_bound : p * Real.log (Real.cos (Real.pi / (2 * p))) + Real.log 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hgx hp0.le
    simp only [hvZeroAux, mul_zero] at hmul
    have hid : p * (2 * Real.log 2 / Real.pi * (Real.pi / (2 * p))) = Real.log 2 := by
      field_simp [Real.pi_ne_zero, hp0.ne']
    linarith
  have hexp : 2 * Real.cos (Real.pi / (2 * p)) ^ p ≤ 1 := by
    have h1 := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_zero, Real.exp_add, Real.exp_log zero_lt_two, mul_comm p _,
      ← Real.rpow_def_of_pos hcos_pos] at h1
    linarith
  simp only [hvF_apply, Real.zero_rpow hs_pos.ne', add_zero, mul_one,
    Real.one_rpow, Real.sqrt_zero, zero_div, Real.zero_rpow hp0.ne', zero_mul, sub_zero, hps]
  have hpow : ((1 : ℝ) / 2) ^ (p - 1) = 2 / (2 : ℝ) ^ p := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      show -(p - 1) = 1 - p by ring, Real.rpow_sub zero_lt_two, Real.rpow_one]
  rw [hpow]
  have hden : 0 < (2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two p) (Real.rpow_pos_of_pos hcos_pos p)
  rw [neg_add_eq_sub, sub_nonneg, div_le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two p) hden]
  nlinarith [Real.rpow_pos_of_pos zero_lt_two p]

private def hvOneLogCos (u : ℝ) : ℝ :=
  (Real.pi - 2 * u) * Real.log (Real.cos u)

private lemma hasDerivAt_hvOneLogCos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt hvOneLogCos (-2 * Real.log (Real.cos u) - (Real.pi - 2 * u) * Real.tan u) u := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi - 2 * x) (-2) u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_sub Real.pi
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cos x)) (-Real.tan u) u := by
    refine ((Real.hasDerivAt_cos u).log hcos.ne').congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos, neg_div]
  exact (h1.mul h2).congr_deriv (by ring)

private lemma hasDerivAt_hvOneLogCosDeriv {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt
      (fun x : ℝ ↦ -2 * Real.log (Real.cos x) - (Real.pi - 2 * x) * Real.tan x)
      ((2 * Real.sin (2 * u) - (Real.pi - 2 * u)) / Real.cos u ^ 2) u := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 * Real.log (Real.cos x)) (2 * Real.tan u) u := by
    refine (((Real.hasDerivAt_cos u).log hcos.ne').const_mul (-2)).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (Real.pi - 2 * x) * Real.tan x)
      (-2 * Real.tan u + (Real.pi - 2 * u) * (1 / Real.cos u ^ 2)) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ Real.pi - 2 * x) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_sub Real.pi
    exact ha.mul (Real.hasDerivAt_tan hcos.ne')
  refine (h1.sub h2).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp [hcos.ne']; ring

private lemma sin_antitone_Icc_pi_div_two_pi :
    AntitoneOn Real.sin (Set.Icc (Real.pi / 2) Real.pi) := by
  intro a ha b hb hab
  rw [sin_eq_cos_sub_half_pi a, sin_eq_cos_sub_half_pi b]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith [ha.1], by linarith [ha.2, Real.pi_pos]⟩
    ⟨by linarith [hb.1], by linarith [hb.2, Real.pi_pos]⟩ (sub_le_sub_right hab _)

private lemma hvOneLogCos_convexOn {a b : ℝ} (ha : Real.pi / 4 ≤ a) (hb : b ≤ 3 * Real.pi / 8)
    (hpos : ∀ u ∈ Set.Ioo a b, 0 ≤ 2 * Real.sin (2 * u) - (Real.pi - 2 * u)) :
    ConvexOn ℝ (Set.Icc a b) hvOneLogCos := by
  have hi : ∀ u ∈ interior (Set.Icc a b), u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := fun u hu ↦ by
    rw [interior_Icc] at hu
    exact ⟨by linarith [Real.pi_pos, hu.1], by linarith [Real.pi_pos, hu.2]⟩
  have hd2 : ∀ u ∈ interior (Set.Icc a b), HasDerivAt (deriv hvOneLogCos)
      ((2 * Real.sin (2 * u) - (Real.pi - 2 * u)) / Real.cos u ^ 2) u := fun u hu ↦ by
    refine (hasDerivAt_hvOneLogCosDeriv (hi u hu)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hi u hu)] with x hx
    exact (hasDerivAt_hvOneLogCos hx).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc a b)
    (fun u hu ↦ (hasDerivAt_hvOneLogCos ⟨by linarith [Real.pi_pos, hu.1],
      by linarith [Real.pi_pos, hu.2]⟩).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hasDerivAt_hvOneLogCos (hi u hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd2 u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  change 0 ≤ deriv (deriv hvOneLogCos) u
  rw [(hd2 u hu).deriv, interior_Icc] at *
  exact div_nonneg (hpos u hu) (sq_nonneg _)

private lemma convex_add_linear_le_max {a b c x : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) (hab : a < b) :
    f x + c * x ≤ max (f a + c * a) (f b + c * b) := by
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  have hcomb : (1 - t) * a + t * b = x := by
    dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hfx := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hfx
  have hcx : c * x = (1 - t) * (c * a) + t * (c * b) := by rw [← hcomb]; ring
  have ha_le : f a + c * a ≤ max (f a + c * a) (f b + c * b) := le_max_left _ _
  have hb_le : f b + c * b ≤ max (f a + c * a) (f b + c * b) := le_max_right _ _
  have hmax : (1 - t) * (f a + c * a) + t * (f b + c * b) ≤
      max (f a + c * a) (f b + c * b) := by nlinarith
  linarith

/-- Boundary inequality `F(1) ≥ 0` for `4 / 3 < p < 2` and `s = rieszConjExp p`. -/
theorem hvF_one_nonneg {p s : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2) (hs : s = rieszConjExp p) :
    0 ≤ hvF 1 p s := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 < p := by linarith
  have hs_ne : s ≠ 0 := by
    rw [hs]; have := rieszConjExp_mem_Ioo_two_four hp.1 hp.2; linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp1
  let x : ℝ := Real.pi / (2 * p)
  have hx_mem : x ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 8) :=
    ⟨(div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos, hp.2]),
     (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos, hp.1])⟩
  have hx_pos : 0 < x := by linarith [Real.pi_pos, hx_mem.1]
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos, hx_mem.2])
  have hcs_pos : 0 < Real.cos x + Real.sin x := add_pos hcos_pos hsin_pos
  have h_log_ineq : 2 * x * Real.log (Real.cos x + Real.sin x) + hvOneLogCos x ≤ 0 := by
    by_cases hxmid : x ≤ Real.pi / 3
    · have hconv : ConvexOn ℝ (Set.Icc (Real.pi / 4) (Real.pi / 3)) hvOneLogCos := by
        refine hvOneLogCos_convexOn le_rfl (by linarith [Real.pi_pos]) fun u hu ↦ ?_
        have hsin_ge : Real.sin (2 * (Real.pi / 3)) ≤ Real.sin (2 * u) :=
          sin_antitone_Icc_pi_div_two_pi
            ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hu.2])
        have hsin_val : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
          rw [sin_eq_cos_sub_half_pi,
            show 2 * (Real.pi / 3) - Real.pi / 2 = Real.pi / 2 - Real.pi / 3 by ring,
            Real.cos_pi_div_two_sub, Real.sin_pi_div_three]
        have hsqrt3 : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith [Real.pi_lt_d4, hu.1]
      have hcs_le : Real.cos x + Real.sin x ≤ Real.sqrt 2 := by
        have hsq : (Real.cos x + Real.sin x) ^ 2 ≤ 2 := by
          have h1 : (Real.cos x + Real.sin x) ^ 2 = 1 + Real.sin (2 * x) := by
            rw [Real.sin_two_mul]; nlinarith [Real.sin_sq_add_cos_sq x]
          linarith [Real.sin_le_one (2 * x)]
        simpa [Real.sqrt_sq hcs_pos.le] using Real.sqrt_le_sqrt hsq
      have hlog1 : 2 * x * Real.log (Real.cos x + Real.sin x) ≤ Real.log 2 * x := by
        have hlog_cs := Real.log_le_log hcs_pos hcs_le
        have hsqrt2 : 2 * Real.log (Real.sqrt 2) = Real.log 2 := by
          rw [show (2 : ℝ) * Real.log (Real.sqrt 2) =
            ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2) by norm_num,
            ← Real.log_pow, Real.sq_sqrt zero_le_two]
        nlinarith [hx_pos]
      have hmax := convex_add_linear_le_max hconv ⟨hx_mem.1.le, hxmid⟩
        (by linarith [Real.pi_pos]) (c := Real.log 2)
      have ha : hvOneLogCos (Real.pi / 4) + Real.log 2 * (Real.pi / 4) = 0 := by
        simp only [hvOneLogCos, Real.cos_pi_div_four]
        calc (Real.pi - 2 * (Real.pi / 4)) * Real.log (Real.sqrt 2 / 2) +
              Real.log 2 * (Real.pi / 4)
            = (Real.pi / 4) * (2 * Real.log (Real.sqrt 2 / 2) + Real.log 2) := by ring
          _ = 0 := by rw [two_mul_log_sqrt_two_div_two]; ring
      have hb : hvOneLogCos (Real.pi / 3) + Real.log 2 * (Real.pi / 3) = 0 := by
        simp only [hvOneLogCos, Real.cos_pi_div_three, one_div, Real.log_inv]; ring
      rw [ha, hb, max_self] at hmax; linarith
    · have hx_ge : Real.pi / 3 ≤ x := le_of_not_ge hxmid
      have hconv : ConvexOn ℝ (Set.Icc (Real.pi / 3) (3 * Real.pi / 8)) hvOneLogCos := by
        refine hvOneLogCos_convexOn (by linarith [Real.pi_pos]) le_rfl fun u hu ↦ ?_
        have hsin_ge : Real.sin (2 * (3 * Real.pi / 8)) ≤ Real.sin (2 * u) :=
          sin_antitone_Icc_pi_div_two_pi
            ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hu.2])
        have hsin_val : Real.sin (2 * (3 * Real.pi / 8)) = Real.sqrt 2 / 2 := by
          rw [sin_eq_cos_sub_half_pi,
            show 2 * (3 * Real.pi / 8) - Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
        have hsqrt2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith [Real.pi_lt_d4, hu.1]
      have hcs_anti : AntitoneOn (fun u : ℝ ↦ Real.cos u + Real.sin u)
          (Set.Icc (Real.pi / 4) (3 * Real.pi / 8)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun _ _ ↦
            (Real.continuous_cos.add Real.continuous_sin).continuousAt.continuousWithinAt)
          (fun _ _ ↦ (Real.differentiableAt_cos.add
            Real.differentiableAt_sin).differentiableWithinAt)
          fun u hu ↦ ?_
        have hum := interior_subset hu
        have hd : HasDerivAt (fun t : ℝ ↦ Real.cos t + Real.sin t)
            (-Real.sin u + Real.cos u) u := (Real.hasDerivAt_cos u).add (Real.hasDerivAt_sin u)
        rw [hd.deriv]
        have hcos_le : Real.cos u ≤ Real.sin u := by
          rw [← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [hum.2, Real.pi_pos], by linarith [hum.1, Real.pi_pos]⟩
            ⟨by linarith [hum.1, Real.pi_pos], by linarith [hum.2, Real.pi_pos]⟩
            (by linarith [hum.1])
        linarith
      have hcs_le : Real.cos x + Real.sin x ≤ (1 + Real.sqrt 3) / 2 := by
        have h := hcs_anti ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hx_mem.2.le⟩ hx_ge
        dsimp only at h
        rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at h; linarith
      let c : ℝ := 2 * Real.log ((1 + Real.sqrt 3) / 2)
      have hlog1 : 2 * x * Real.log (Real.cos x + Real.sin x) ≤ c * x := by
        have hlog_cs := Real.log_le_log hcs_pos hcs_le; dsimp [c]; nlinarith [hx_pos]
      have hmax := convex_add_linear_le_max hconv ⟨hx_ge, hx_mem.2.le⟩
        (by linarith [Real.pi_pos]) (c := c)
      have ha : hvOneLogCos (Real.pi / 3) + c * (Real.pi / 3) ≤ 0 := by
        simp only [hvOneLogCos, Real.cos_pi_div_three, c]
        have hprod : Real.log (1 / 2) + 2 * Real.log ((1 + Real.sqrt 3) / 2) =
            Real.log ((2 + Real.sqrt 3) / 4) := by
          rw [show (2 : ℝ) * Real.log ((1 + Real.sqrt 3) / 2) =
            ((2 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt 3) / 2) by norm_num, ← Real.log_pow,
            ← Real.log_mul (by norm_num) (by positivity)]
          congr 1; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [show (Real.pi - 2 * (Real.pi / 3)) * Real.log (1 / 2) +
            2 * Real.log ((1 + Real.sqrt 3) / 2) * (Real.pi / 3) =
            (Real.pi / 3) * (Real.log (1 / 2) + 2 * Real.log ((1 + Real.sqrt 3) / 2)) by ring,
          hprod]
        have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Real.log_nonpos (by positivity) (by linarith))
      have hb : hvOneLogCos (3 * Real.pi / 8) + c * (3 * Real.pi / 8) ≤ 0 := by
        simp only [hvOneLogCos, c]
        have hcos38 : Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
          rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
        rw [hcos38, Real.sin_pi_div_eight]
        have h2m_pos : 0 < 2 - Real.sqrt 2 := by
          have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
        have hcombine :
            (Real.pi - 2 * (3 * Real.pi / 8)) * Real.log (Real.sqrt (2 - Real.sqrt 2) / 2) +
              2 * Real.log ((1 + Real.sqrt 3) / 2) * (3 * Real.pi / 8) =
            (Real.pi / 8) * Real.log ((Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2 *
              ((1 + Real.sqrt 3) / 2) ^ 6) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast; ring
        have hsq2 : (Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2 = (2 - Real.sqrt 2) / 4 := by
          rw [div_pow, Real.sq_sqrt h2m_pos.le]; norm_num
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hpow6 : ((1 + Real.sqrt 3) / 2) ^ 6 = (26 + 15 * Real.sqrt 3) / 8 := by
          have h2 : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by nlinarith
          have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3]
          have h3 : (4 + 2 * Real.sqrt 3) ^ 3 = 8 * (26 + 15 * Real.sqrt 3) := by nlinarith
          calc ((1 + Real.sqrt 3) / 2) ^ 6 = ((1 + Real.sqrt 3) ^ 2) ^ 3 / 64 := by ring
            _ = (4 + 2 * Real.sqrt 3) ^ 3 / 64 := by rw [h2]
            _ = (26 + 15 * Real.sqrt 3) / 8 := by rw [h3]; ring
        rw [hcombine, hsq2, hpow6]
        have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hsqrt3_lt : Real.sqrt 3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hprod_lt : (2 - Real.sqrt 2) / 4 * ((26 + 15 * Real.sqrt 3) / 8) < 1 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Real.log_nonpos (by positivity) hprod_lt.le)
      have := max_le ha hb; linarith
  have h_prod_le : (Real.cos x + Real.sin x) * Real.cos x ^ (p - 1) ≤ 1 := by
    have hlog_le : Real.log ((Real.cos x + Real.sin x) * Real.cos x ^ (p - 1)) ≤ 0 := by
      rw [Real.log_mul hcs_pos.ne' (Real.rpow_pos_of_pos hcos_pos _).ne',
        Real.log_rpow hcos_pos]
      have hp_id : 2 * x * (p - 1) = Real.pi - 2 * x := by dsimp [x]; field_simp [hp0.ne']
      have hmul : 2 * x * (Real.log (Real.cos x + Real.sin x) + (p - 1) * Real.log (Real.cos x)) =
          2 * x * Real.log (Real.cos x + Real.sin x) + hvOneLogCos x := by
        simp only [hvOneLogCos]; linear_combination Real.log (Real.cos x) * hp_id
      have h2x_pos : 0 < 2 * x := by positivity
      nlinarith
    have h1 := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_zero, Real.exp_log (mul_pos hcs_pos (Real.rpow_pos_of_pos hcos_pos _))] at h1
  have h_tan_le : 1 + Real.tan x ≤ (Real.cos x ^ p)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, one_add_div hcos_pos.ne', inv_eq_one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hcos_pos p)]
    have hpow : Real.cos x ^ (p - 1) = Real.cos x ^ p / Real.cos x := by
      rw [Real.rpow_sub hcos_pos, Real.rpow_one]
    rw [hpow] at h_prod_le
    linarith [show (Real.cos x + Real.sin x) / Real.cos x * Real.cos x ^ p =
      (Real.cos x + Real.sin x) * (Real.cos x ^ p / Real.cos x) by ring]
  simp only [hvF_apply, Real.one_rpow, Real.sqrt_one]
  have hterm1 : ((1 + (1 : ℝ)) / (2 * (1 + 1) ^ s)) ^ (p / s) = 1 / (2 : ℝ) ^ p := by
    have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'
    have hbase : (1 + (1 : ℝ)) / (2 * (1 + 1) ^ s) = (2 : ℝ) ^ (-s) := by
      rw [one_add_one_eq_two, Real.rpow_neg zero_le_two]; field_simp [h2s_ne]
    rw [hbase, ← Real.rpow_mul zero_le_two,
      show -s * (p / s) = -p by field_simp [hs_ne], Real.rpow_neg zero_le_two, inv_eq_one_div]
  have hterm3 : ((1 : ℝ) / (1 + 1)) ^ p = 1 / (2 : ℝ) ^ p := by
    rw [show (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two, inv_eq_one_div]
  rw [hterm1, hterm3]
  have hcalc : -(1 / (2 : ℝ) ^ p) + 1 / (2 ^ p * Real.cos x ^ p) - 1 / (2 : ℝ) ^ p * Real.tan x =
      (1 / (2 : ℝ) ^ p) * ((Real.cos x ^ p)⁻¹ - (1 + Real.tan x)) := by
    field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne',
      (Real.rpow_pos_of_pos hcos_pos p).ne']
    ring
  change -(1 / (2 : ℝ) ^ p) + 1 / (2 ^ p * Real.cos x ^ p) - 1 / (2 : ℝ) ^ p * Real.tan x ≥ 0
  rw [hcalc]
  exact mul_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg zero_le_two p))
    (sub_nonneg.mpr h_tan_le)

/-- Derivative of `r ↦ hvF r p s` on `(0, 1)`. -/
theorem hasDerivAt_hvF (p : ℝ) {s : ℝ} (hs : s ≠ 0) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ hvF x p s)
      (p / 2 * r ^ (p / 2 - 1) * (1 - r) / (1 + r) ^ (p + 1) *
        ((1 - r ^ (s - 1)) / (1 - r) * ((1 + r ^ s) / 2) ^ (p / s - 1) / r ^ (p / 2 - 1) -
          Real.tan (Real.pi / (2 * p)))) r := by
  have hrpos : 0 < r := hr.1
  have hr1 : 0 < 1 + r := by linarith
  have h1r_ne : 1 - r ≠ 0 := by linarith [hr.2]
  have hpow_rs : 0 < (1 + r ^ s) / 2 := by positivity
  have h1a : HasDerivAt (fun x : ℝ ↦ ((1 + x ^ s) / 2) ^ (p / s))
      ((p / s) * ((1 + r ^ s) / 2) ^ (p / s - 1) * (s * r ^ (s - 1) / 2)) r := by
    have hin : HasDerivAt (fun x : ℝ ↦ (1 + x ^ s) / 2) (s * r ^ (s - 1) / 2) r :=
      (((Real.hasDerivAt_rpow_const (p := s) (Or.inl hrpos.ne')).const_add
        (1 : ℝ)).div_const 2).congr_deriv (by ring)
    refine ((Real.hasDerivAt_rpow_const (p := p / s) (Or.inl hpow_rs.ne')).comp r
      hin).congr_deriv ?_
    ring
  have h1b : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-p)) ((-p) * (1 + r) ^ (-p - 1)) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr1.ne')).comp r
      ((hasDerivAt_id r).const_add (1 : ℝ))).congr_deriv (by ring)
  have h3a : HasDerivAt (fun x : ℝ ↦ x ^ (p / 2)) ((p / 2) * r ^ (p / 2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
  have hcomb := ((h1a.mul h1b).neg.add
    (hasDerivAt_const r (1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)))).sub
    ((h3a.mul h1b).mul_const (Real.tan (Real.pi / (2 * p))))
  refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hrpos] with x hx
    have hxpos : 0 < x := hx
    have hx1 : 0 < 1 + x := by linarith
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, hvF_apply]
    have hA : ((1 + x ^ s) / (2 * (1 + x) ^ s)) ^ (p / s) =
        ((1 + x ^ s) / 2) ^ (p / s) * (1 + x) ^ (-p) := by
      rw [show (1 + x ^ s) / (2 * (1 + x) ^ s) = ((1 + x ^ s) / 2) * (1 + x) ^ (-s) by
        rw [Real.rpow_neg hx1.le]; ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hx1.le _), ← Real.rpow_mul hx1.le,
        show -s * (p / s) = -p by field_simp [hs]]
    have hB : (Real.sqrt x / (1 + x)) ^ p = x ^ (p / 2) * (1 + x) ^ (-p) := by
      rw [show Real.sqrt x / (1 + x) = Real.sqrt x * (1 + x) ^ (-1 : ℝ) by
        rw [Real.rpow_neg_one, div_eq_mul_inv],
        Real.mul_rpow (Real.sqrt_nonneg x) (Real.rpow_nonneg hx1.le _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hx1.le]
      congr 2 <;> ring
    rw [hA, hB]
  · have hpow1 : ((1 + r ^ s) / 2) ^ (p / s) =
        ((1 + r ^ s) / 2) ^ (p / s - 1) * ((1 + r ^ s) / 2) := by
      nth_rw 1 [show p / s = (p / s - 1) + 1 by ring]
      rw [Real.rpow_add hpow_rs, Real.rpow_one]
    have hpow2 : (1 + r) ^ (-p) = (1 + r) / (1 + r) ^ (p + 1) := by
      rw [Real.rpow_neg hr1.le, Real.rpow_add hr1, Real.rpow_one]; field_simp [hr1.ne']
    have hpow3 : (1 + r) ^ (-p - 1) = 1 / (1 + r) ^ (p + 1) := by
      rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hr1.le, one_div]
    have hpow4 : r ^ (p / 2) = r * r ^ (p / 2 - 1) := by
      nth_rw 1 [show p / 2 = 1 + (p / 2 - 1) by ring]
      rw [Real.rpow_add hrpos, Real.rpow_one]
    have hpow5 : r ^ s = r * r ^ (s - 1) := by
      nth_rw 1 [show s = 1 + (s - 1) by ring]
      rw [Real.rpow_add hrpos, Real.rpow_one]
    rw [hpow1, hpow2, hpow3, hpow4, hpow5]
    set E : ℝ := ((1 + r ^ s) / 2) ^ (p / s - 1)
    set R : ℝ := r ^ (p / 2 - 1)
    set D : ℝ := (1 + r) ^ (p + 1)
    have hE_ne : E ≠ 0 := (Real.rpow_pos_of_pos hpow_rs _).ne'
    have hR_ne : R ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
    have hD_ne : D ≠ 0 := (Real.rpow_pos_of_pos hr1 _).ne'
    field_simp [hs, hR_ne, hD_ne, h1r_ne, hr1.ne']
    ring

private lemma hvF_eq_split {p s r : ℝ} (hs : s ≠ 0) (hr : 0 < r) :
    hvF r p s = 1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
      (((1 + r ^ s) / 2) ^ (p / s - 1) * ((1 + r ^ s) / 2) +
        r * r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p))) /
        ((1 + r) ^ (p - 1) * (1 + r)) := by
  have hr1 : 0 < 1 + r := by linarith
  have hpowA : ((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s) =
      ((1 + r ^ s) / 2) ^ (p / s - 1) * ((1 + r ^ s) / 2) / (1 + r) ^ p := by
    rw [show (1 + r ^ s) / (2 * (1 + r) ^ s) = ((1 + r ^ s) / 2) / (1 + r) ^ s by ring,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hr1.le, mul_div_cancel₀ _ hs]
    nth_rw 1 [show p / s = (p / s - 1) + 1 by ring]
    rw [Real.rpow_add (by positivity : 0 < (1 + r ^ s) / 2), Real.rpow_one]
  have hpowB : (Real.sqrt r / (1 + r)) ^ p = r * r ^ (p / 2 - 1) / (1 + r) ^ p := by
    rw [Real.div_rpow (Real.sqrt_nonneg r) hr1.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    nth_rw 1 [show 1 / 2 * p = 1 + (p / 2 - 1) by ring]
    rw [Real.rpow_add hr, Real.rpow_one]
  have hpowC : (1 + r) ^ p = (1 + r) ^ (p - 1) * (1 + r) := by
    nth_rw 1 [show p = (p - 1) + 1 by ring]; rw [Real.rpow_add hr1, Real.rpow_one]
  simp only [hvF_apply]; rw [hpowA, hpowB, hpowC]; ring

/-- At an interior critical point `r ∈ (0, 1)`, `hvF r p s = hvF1 r p s`. -/
theorem hvF_eq_hvF1_of_deriv_eq_zero {p s r : ℝ} (hp : 1 < p) (hs : s = rieszConjExp p)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hderiv : deriv (fun x ↦ hvF x p s) r = 0) :
    hvF r p s = hvF1 r p s := by
  have hp0 : 0 < p := by linarith
  have hs_ne : s ≠ 0 := by
    rw [hs, rieszConjExp_apply]; exact div_ne_zero hp0.ne' (sub_ne_zero.mpr hp.ne')
  have hrpos : 0 < r := hr.1
  have hr1 : 0 < 1 + r := by linarith
  have h1r : 0 < 1 - r := by linarith [hr.2]
  rw [(hasDerivAt_hvF p hs_ne hr).deriv] at hderiv
  have hpref : 0 < p / 2 * r ^ (p / 2 - 1) * (1 - r) / (1 + r) ^ (p + 1) := by positivity
  have hcrit : (1 - r ^ (s - 1)) / (1 - r) * ((1 + r ^ s) / 2) ^ (p / s - 1) / r ^ (p / 2 - 1) =
      Real.tan (Real.pi / (2 * p)) := by
    rcases mul_eq_zero.mp hderiv with h0 | h0 <;> linarith
  rw [hvF_eq_split hs_ne hrpos, hvF1_apply, ← hcrit]
  have hpowD : r * r ^ (s - 1) = r ^ s := by
    nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hrpos]; congr 1; ring
  set E : ℝ := ((1 + r ^ s) / 2) ^ (p / s - 1)
  set R : ℝ := r ^ (p / 2 - 1)
  set B : ℝ := (1 + r) ^ (p - 1)
  have hR_ne : R ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
  have hB_ne : B ≠ 0 := (Real.rpow_pos_of_pos hr1 _).ne'
  rw [← hpowD]; field_simp [hR_ne, hB_ne, hr1.ne', h1r.ne']; ring

/-- At an interior critical point `r ∈ (0, 1)`, `hvF r p s = hvF2 r p s`. -/
theorem hvF_eq_hvF2_of_deriv_eq_zero {p s r : ℝ} (hp : 1 < p) (hs : s = rieszConjExp p)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hderiv : deriv (fun x ↦ hvF x p s) r = 0) :
    hvF r p s = hvF2 r p s := by
  have hp0 : 0 < p := by linarith
  have hs_gt1 : 1 < s := by rw [hs, rieszConjExp_apply, lt_div_iff₀ (by linarith)]; linarith
  have hs_ne : s ≠ 0 := by linarith
  have hrpos : 0 < r := hr.1
  have hr1 : 0 < 1 + r := by linarith
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h1rs_pos : 0 < 1 - r ^ (s - 1) := by
    have : r ^ (s - 1) < 1 := Real.rpow_lt_one hrpos.le hr.2 (by linarith); linarith
  rw [(hasDerivAt_hvF p hs_ne hr).deriv] at hderiv
  have hpref : 0 < p / 2 * r ^ (p / 2 - 1) * (1 - r) / (1 + r) ^ (p + 1) := by positivity
  have hcrit : ((1 + r ^ s) / 2) ^ (p / s - 1) =
      Real.tan (Real.pi / (2 * p)) * r ^ (p / 2 - 1) * (1 - r) / (1 - r ^ (s - 1)) := by
    have h0 : (1 - r ^ (s - 1)) / (1 - r) * ((1 + r ^ s) / 2) ^ (p / s - 1) / r ^ (p / 2 - 1) -
        Real.tan (Real.pi / (2 * p)) = 0 := by
      rcases mul_eq_zero.mp hderiv with h_abs | h_eq
      · linarith
      · exact h_eq
    have hrp2_ne : r ^ (p / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
    field_simp [h1r.ne', h1rs_pos.ne', hrp2_ne] at h0 ⊢; linarith
  rw [hvF_eq_split hs_ne hrpos, hvF2_apply, hcrit]
  have hpowD : r * r ^ (s - 1) = r ^ s := by
    nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hrpos]; congr 1; ring
  set R : ℝ := r ^ (p / 2 - 1)
  set B : ℝ := (1 + r) ^ (p - 1)
  have hB_ne : B ≠ 0 := (Real.rpow_pos_of_pos hr1 _).ne'
  rw [← hpowD]; field_simp [hB_ne, hr1.ne', h1rs_pos.ne']; ring

/-- Critical-point reduction on `[0, 1]`: for `4 / 3 < p < 2` and `s = rieszConjExp p`,
nonnegativity of `hvF1` on `(0, 1 / 2]` and `hvF2` on `[1 / 2, 1)` implies nonnegativity of
`hvF` on `[0, 1]`. -/
theorem hvF_nonneg_of_hvF1_hvF2 {p s : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2)
    (hs : s = rieszConjExp p)
    (h1 : ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ hvF1 r p s)
    (h2 : ∀ r ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ hvF2 r p s) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hvF r p s := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 ≤ p := by linarith
  have hs_pos : 0 ≤ s := by
    rw [hs]; have := rieszConjExp_mem_Ioo_two_four hp.1 hp.2; linarith
  have hcont : ContinuousOn (fun r ↦ hvF r p s) (Set.Icc 0 1) := by
    simp only [hvF_def]
    have hA : ContinuousOn (fun r : ℝ ↦ ((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s))
        (Set.Icc 0 1) := by
      refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (div_nonneg hp0 hs_pos))
      refine (continuousOn_const.add (continuous_id.continuousOn.rpow_const
        fun _ _ ↦ Or.inr hs_pos)).div ?_ fun x hx ↦ by
          have : 0 < 1 + x := by linarith [hx.1]
          positivity
      exact continuousOn_const.mul ((continuousOn_const.add continuous_id.continuousOn).rpow_const
        fun _ _ ↦ Or.inr hs_pos)
    have hB : ContinuousOn (fun r : ℝ ↦ (Real.sqrt r / (1 + r)) ^ p *
        Real.tan (Real.pi / (2 * p))) (Set.Icc 0 1) := by
      refine (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr hp0)).mul continuousOn_const
      exact Real.continuous_sqrt.continuousOn.div
        (continuousOn_const.add continuous_id.continuousOn) (fun x hx ↦ by linarith [hx.1])
    exact (hA.neg.add continuousOn_const).sub hB
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨(0 : ℝ), le_rfl, zero_le_one⟩) hcont
  intro r hr
  refine le_trans ?_ (hmin hr)
  dsimp only
  by_cases hr0 : r₀ = 0
  · subst hr0; exact hvF_zero_nonneg hp hs
  · by_cases hr1 : r₀ = 1
    · subst hr1; exact hvF_one_nonneg hp hs
    · have hr_open : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hr₀.1 (Ne.symm hr0), lt_of_le_of_ne hr₀.2 hr1⟩
      have hderiv : deriv (fun x ↦ hvF x p s) r₀ = 0 :=
        (hmin.isLocalMin (Icc_mem_nhds hr_open.1 hr_open.2)).deriv_eq_zero
      by_cases hhalf : r₀ ≤ 1 / 2
      · rw [show hvF r₀ p s = hvF1 r₀ p s from
          hvF_eq_hvF1_of_deriv_eq_zero hp1 hs hr_open hderiv]
        exact h1 r₀ ⟨hr_open.1, hhalf⟩
      · rw [show hvF r₀ p s = hvF2 r₀ p s from
          hvF_eq_hvF2_of_deriv_eq_zero hp1 hs hr_open hderiv]
        exact h2 r₀ ⟨le_of_not_ge hhalf, hr_open.2⟩

/-! ### Section 2.1: Monotonicity of `hvF1` and Convexity/Positivity of `hvPhi1` -/

/-- Derivative of `r ↦ hvF1 r p s` on `(0, 1)`. -/
theorem hasDerivAt_hvF1 (p : ℝ) {s : ℝ} (hs : s ≠ 0) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ hvF1 x p s)
      ((r ^ s + 1) ^ (p / s - 2) * hvF1F2Kernel r p s /
        (2 ^ (p / s) * (r - 1) ^ 2 * r * (r + 1) ^ p)) r := by
  have hrpos : 0 < r := hr.1
  have hr1 : 0 < 1 + r := by linarith
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h1rs_pos : 0 < 1 + r ^ s := by positivity
  have hA : HasDerivAt (fun x : ℝ ↦ (1 + x ^ s) ^ (p / s - 1))
      ((p / s - 1) * (1 + r ^ s) ^ (p / s - 2) * (s * r ^ (s - 1))) r := by
    have hin : HasDerivAt (fun x : ℝ ↦ 1 + x ^ s) (s * r ^ (s - 1)) r :=
      (Real.hasDerivAt_rpow_const (p := s) (Or.inl hrpos.ne')).const_add (1 : ℝ)
    refine ((Real.hasDerivAt_rpow_const (Or.inl h1rs_pos.ne')).comp r hin).congr_deriv ?_
    rw [show p / s - 1 - 1 = p / s - 2 by ring]
  have hB : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (1 - p)) ((1 - p) * (1 + r) ^ (-p)) r := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hr1.ne')).comp r
      ((hasDerivAt_id r).const_add (1 : ℝ))).congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]; ring
  have hAB : HasDerivAt (fun x : ℝ ↦ (1 + x ^ s) ^ (p / s - 1) * (1 + x) ^ (1 - p))
      ((p / s - 1) * (1 + r ^ s) ^ (p / s - 2) * (s * r ^ (s - 1)) * (1 + r) ^ (1 - p) +
        (1 + r ^ s) ^ (p / s - 1) * ((1 - p) * (1 + r) ^ (-p))) r := hA.mul hB
  have hE : HasDerivAt (fun x : ℝ ↦ (1 - x ^ s) / (1 - x))
      ((-s * r ^ (s - 1) * (1 - r) + (1 - r ^ s)) / (1 - r) ^ 2) r := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x ^ s) (-s * r ^ (s - 1)) r :=
      ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hrpos.ne')).const_sub 1).congr_deriv (by ring)
    exact (hnum.div ((hasDerivAt_id r).const_sub (1 : ℝ)) h1r.ne').congr_deriv
      (by simp only [id_eq]; ring)
  have hABE : HasDerivAt
      (fun x : ℝ ↦ (1 + x ^ s) ^ (p / s - 1) * (1 + x) ^ (1 - p) * ((1 - x ^ s) / (1 - x)))
      (((p / s - 1) * (1 + r ^ s) ^ (p / s - 2) * (s * r ^ (s - 1)) * (1 + r) ^ (1 - p) +
          (1 + r ^ s) ^ (p / s - 1) * ((1 - p) * (1 + r) ^ (-p))) * ((1 - r ^ s) / (1 - r)) +
        (1 + r ^ s) ^ (p / s - 1) * (1 + r) ^ (1 - p) *
          ((-s * r ^ (s - 1) * (1 - r) + (1 - r ^ s)) / (1 - r) ^ 2)) r := hAB.mul hE
  have hcomb := (hasDerivAt_const r (1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p))).sub
    (hABE.const_mul ((2 : ℝ) ^ (-(p / s))))
  refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hxrs : 0 < 1 + x ^ s := by positivity [hx.1]
    have hx1m : 1 - x ≠ 0 := by linarith [hx.2]
    simp only [Pi.sub_apply, hvF1_apply]
    have hpowA : ((1 + x ^ s) / 2) ^ (p / s - 1) =
        (1 + x ^ s) ^ (p / s - 1) * (2 : ℝ) ^ (-(p / s - 1)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hxrs.le (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    have hpowB : ((1 + x) ^ (p - 1))⁻¹ = (1 + x) ^ (1 - p) := by
      rw [← Real.rpow_neg hx1.le, show -(p - 1) = 1 - p by ring]
    have hpow2 : (2 : ℝ) ^ (-(p / s - 1)) * 2⁻¹ = (2 : ℝ) ^ (-(p / s)) := by
      rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add zero_lt_two]; congr 1; ring
    have hterm : ((1 + x ^ s) / 2) ^ (p / s - 1) / (1 + x) ^ (p - 1) *
        ((1 - x ^ s) / (2 * (1 - x))) =
        (2 : ℝ) ^ (-(p / s)) * ((1 + x ^ s) ^ (p / s - 1) *
          (1 + x) ^ (1 - p) * ((1 - x ^ s) / (1 - x))) := by
      rw [hpowA, div_eq_mul_inv ((1 + x ^ s) ^ (p / s - 1) * _), hpowB, ← hpow2]
      field_simp [hx1m]
    rw [hterm]
  · simp only [hvF1F2Kernel_apply]
    have hpow1 : (1 + r ^ s) ^ (p / s - 1) = (1 + r ^ s) ^ (p / s - 2) * (1 + r ^ s) := by
      nth_rw 1 [show p / s - 1 = (p / s - 2) + 1 by ring]
      rw [Real.rpow_add h1rs_pos, Real.rpow_one]
    have hpow2 : (1 + r) ^ (1 - p) = (1 + r) / (1 + r) ^ p := by
      rw [Real.rpow_sub hr1, Real.rpow_one]
    have hpow3 : (1 + r) ^ (-p) = 1 / (1 + r) ^ p := by rw [Real.rpow_neg hr1.le, one_div]
    have hpow4 : (2 : ℝ) ^ (-(p / s)) = 1 / (2 : ℝ) ^ (p / s) := by
      rw [Real.rpow_neg zero_le_two, one_div]
    have hsm1 : r ^ (s - 1) = r ^ s / r := by rw [Real.rpow_sub hrpos, Real.rpow_one]
    have hsp1 : r ^ (s + 1) = r ^ s * r := by rw [Real.rpow_add hrpos, Real.rpow_one]
    have h2s : r ^ (2 * s) = (r ^ s) ^ 2 := by
      rw [show (2 : ℝ) * s = s * (2 : ℕ) by ring, Real.rpow_mul hrpos.le, Real.rpow_natCast]
    rw [hpow1, hpow2, hpow3, hpow4, hsm1, hsp1, h2s, add_comm (r ^ s) 1, add_comm r 1]
    have hQ_ne : (1 + r) ^ p ≠ 0 := (Real.rpow_pos_of_pos hr1 _).ne'
    have hR2_ne : (2 : ℝ) ^ (p / s) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have hr1m_ne : r - 1 ≠ 0 := by linarith [hr.2]
    field_simp [hs, hQ_ne, hR2_ne, h1r.ne', hr1m_ne, hrpos.ne']; ring

/-- On `(0, 1 / 2]`, `hvF1 r p s` is antitone for `p ∈ (4 / 3, 2)` and `s = rieszConjExp p`. -/
theorem hvF1_antitoneOn {p s : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2) (hs : s = rieszConjExp p) :
    AntitoneOn (fun r ↦ hvF1 r p s) (Set.Ioc (0 : ℝ) (1 / 2)) := by
  have hs_mem := rieszConjExp_mem_Ioo_two_four hp.1 hp.2
  rw [← hs] at hs_mem
  have hs_ne : s ≠ 0 := by linarith
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2)) ?_ (fun r hr ↦ ?_) fun r hr ↦ ?_
  · intro r hr
    have hrpos : 0 < r := hr.1
    have hr1 : 0 < 1 + r := by linarith
    have hrs : 0 < (1 + r ^ s) / 2 := by positivity
    simp only [hvF1_def]
    have hpow1 : ContinuousAt (fun x : ℝ ↦ ((1 + x ^ s) / 2) ^ (p / s - 1)) r :=
      (((continuousAt_const.add (continuousAt_id.rpow continuousAt_const
        (Or.inl hrpos.ne'))).div_const 2).rpow continuousAt_const
        (Or.inl (by simp only [Pi.add_apply, id_eq]; exact hrs.ne')))
    have hpow2 : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (p - 1)) r :=
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by simp only [Pi.add_apply, id_eq]; linarith))
    have hfrac : ContinuousAt (fun x : ℝ ↦ (1 - x ^ s) / (2 * (1 - x))) r :=
      (continuousAt_const.sub (continuousAt_id.rpow continuousAt_const (Or.inl hrpos.ne'))).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by linarith [hr.2])
    exact (continuousAt_const.sub ((hpow1.div hpow2
      (Real.rpow_pos_of_pos hr1 _).ne').mul hfrac)).continuousWithinAt
  · have hrm := interior_subset hr
    exact (hasDerivAt_hvF1 p hs_ne
      ⟨hrm.1, by linarith [hrm.2]⟩).differentiableAt.differentiableWithinAt
  · have hrm := interior_subset hr
    have hrpos : 0 < r := hrm.1
    have hr1 : 0 < r + 1 := by linarith
    rw [(hasDerivAt_hvF1 p hs_ne ⟨hrpos, by linarith [hrm.2]⟩).deriv]
    have hk := hvF1F2Kernel_nonpos ⟨hp.1.le, hp.2.le⟩ ⟨hs_mem.1.le, hs_mem.2.le⟩
      ⟨hrpos.le, by linarith [hrm.2]⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) hk) (by positivity)

/-- Equivalence of `hvF1 (1 / 2) p s ≥ 0` with `hvPhi1 s ≥ 0` when `s = rieszConjExp p`. -/
theorem hvF1_half_nonneg_iff_hvPhi1_nonneg {p s : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2)
    (hs : s = rieszConjExp p) :
    0 ≤ hvF1 (1 / 2) p s ↔ 0 ≤ hvPhi1 s := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hs_mem := rieszConjExp_mem_Ioo_two_four hp.1 hp.2
  rw [← hs] at hs_mem
  have hs_pos : 0 < s := by linarith [hs_mem.1]
  have hs1 : 0 < s - 1 := by linarith [hs_mem.1]
  have hps_inv : p = s / (s - 1) := by
    have hinv := rieszConjExp_involutive hp1.ne'
    rw [← hs, rieszConjExp_apply] at hinv; exact hinv.symm
  have hsp_rel : (s - 1) * (p - 1) = 1 := by rw [hs]; exact rieszConjExp_sub_one_mul hp1.ne'
  have hps_div : p / s = p - 1 := by
    rw [hs]; exact div_rieszConjExp_eq_sub_one (by linarith) hp1.ne'
  have hcos_eq : Real.cos (Real.pi / (2 * p)) = Real.sin (Real.pi / (2 * s)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hps_inv]
    field_simp [hs1.ne', hs_pos.ne']
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs_pos
  have h2s_pos : 0 < (2 : ℝ) ^ s := by positivity
  have h2sm1_pos : 0 < (2 : ℝ) ^ s - 1 := by linarith
  have h2sp1_pos : 0 < (2 : ℝ) ^ s + 1 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hs_mem.1])
  let A : ℝ := 1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)
  let B : ℝ := ((1 + (1 / 2 : ℝ) ^ s) / 2) ^ (p / s - 1) / (1 + 1 / 2 : ℝ) ^ (p - 1) *
    ((1 - (1 / 2 : ℝ) ^ s) / (2 * (1 - 1 / 2 : ℝ)))
  have hA_pos : 0 < A := by dsimp [A]; rw [hcos_eq]; positivity
  have hB_pos : 0 < B := by
    dsimp [B]
    have : (1 / 2 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs_pos
    have h1m : 0 < 1 - (1 / 2 : ℝ) ^ s := by linarith
    positivity
  have hF1 : hvF1 (1 / 2) p s = A - B := by simp only [hvF1_apply]; rfl
  have hlog_eq : (s - 1) * (Real.log A - Real.log B) = hvPhi1 s := by
    have hlogA : Real.log A = -p * Real.log (2 * Real.sin (Real.pi / (2 * s))) := by
      dsimp [A]; rw [hcos_eq, one_div, Real.log_inv,
        ← Real.mul_rpow zero_le_two hsin_pos.le, Real.log_rpow (by positivity)]; ring
    have h1p_half : (1 + (1 / 2 : ℝ) ^ s) / 2 = (2 ^ s + 1) / 2 ^ (s + 1) := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one]
      field_simp [h2s_pos.ne']
    have h1m_half : (1 - (1 / 2 : ℝ) ^ s) / (2 * (1 - 1 / 2 : ℝ)) = (2 ^ s - 1) / 2 ^ s := by
      rw [show (2 : ℝ) * (1 - 1 / 2 : ℝ) = 1 by norm_num, div_one, one_div,
        Real.inv_rpow zero_le_two]
      field_simp [h2s_pos.ne']
    have hlogB : Real.log B =
        (p - 2) * (Real.log (2 ^ s + 1) - (s + 1) * Real.log 2) -
          (p - 1) * (Real.log 3 - Real.log 2) + (Real.log (2 ^ s - 1) - s * Real.log 2) := by
      dsimp [B]
      rw [hps_div, show p - 1 - 1 = p - 2 by ring, h1p_half, h1m_half,
        show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by positivity) (by positivity),
        Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two]
    have hsp_p : (s - 1) * p = s := by nlinarith
    have hsp_2 : (s - 1) * (p - 2) = 2 - s := by nlinarith
    rw [hlogA, hlogB, hvPhi1_apply, log_six_eq]
    linear_combination (-(Real.log (2 * Real.sin (Real.pi / (2 * s))) * hsp_p) -
      (Real.log (2 ^ s + 1) - (s + 1) * Real.log 2) * hsp_2 +
      (Real.log 3 - Real.log 2) * hsp_rel)
  rw [hF1, sub_nonneg, ← Real.log_le_log_iff hB_pos hA_pos, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_left hs1, hlog_eq]

private def hvPhi1Deriv (s : ℝ) : ℝ :=
  -Real.log (2 ^ s - 1) - (s - 1) * (2 ^ s * Real.log 2) / (2 ^ s - 1) +
    (Real.log (2 ^ s + 1) + (s - 2) * (2 ^ s * Real.log 2) / (2 ^ s + 1)) -
    (Real.log (2 * Real.sin (Real.pi / (2 * s))) -
      Real.pi / (2 * s) * (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))))

private lemma hasDerivAt_two_rpow (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) (2 ^ s * Real.log 2) s := by
  have h := ((hasDerivAt_id s).const_mul (Real.log 2)).exp
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  · simp [Real.rpow_def_of_pos zero_lt_two, mul_comm]

private lemma hasDerivAt_pi_div_two_mul {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.pi / (2 * x)) (-Real.pi / (2 * s ^ 2)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  exact ((hasDerivAt_const s Real.pi).div h1 (mul_ne_zero two_ne_zero hs)).congr_deriv (by ring)

private lemma hasDerivAt_hvPhi1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi1 (hvPhi1Deriv s) s := by
  have hs_pos : 0 < s := by linarith
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs_pos
  have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have h2sp1 : (2 : ℝ) ^ s + 1 ≠ 0 := by linarith
  have hpi_mem : Real.pi / (2 * s) ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_mem.1 (by linarith [Real.pi_pos, hpi_mem.2])
  have h2_deriv := hasDerivAt_two_rpow s
  have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (2 ^ x - 1))
      (2 ^ s * Real.log 2 / (2 ^ s - 1)) s := (h2_deriv.sub_const 1).log h2sm1
  have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 ^ x + 1))
      (2 ^ s * Real.log 2 / (2 ^ s + 1)) s := (h2_deriv.add_const 1).log h2sp1
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
      (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s (hasDerivAt_pi_div_two_mul hs_pos.ne')
  have hlog3 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.sin (Real.pi / (2 * x))))
      ((-Real.pi / (2 * s ^ 2)) *
        (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))) s :=
    ((hsin_d.const_mul 2).log (by positivity)).congr_deriv (by ring)
  have ht1 := ((hasDerivAt_id s).sub_const 1).neg.mul hlog1
  have ht2 := ((hasDerivAt_id s).sub_const 2).mul hlog2
  have ht3 := (hasDerivAt_id s).mul hlog3
  have hcomb := ((ht1.add ht2).sub ht3).add (hasDerivAt_const s (Real.log 6))
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq, hvPhi1_apply]
  · simp only [hvPhi1Deriv, Pi.neg_apply, id_eq]
    field_simp [hs_pos.ne', h2sm1, h2sp1, hsin_pos.ne']; ring

private lemma hasDerivAt_hvPhi1Deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt hvPhi1Deriv ((hvOmega1 s + hvOmega2 s) / ((2 ^ s + 1) * s)) s := by
  have hs_pos : 0 < s := by linarith
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs_pos
  have h2sm1 : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
  have h2sp1 : (2 : ℝ) ^ s + 1 ≠ 0 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * s)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have h2_deriv := hasDerivAt_two_rpow s
  have hpi_deriv := hasDerivAt_pi_div_two_mul hs_pos.ne'
  have hsin_d : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / (2 * x)))
      (Real.cos (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi / (2 * s))).comp s hpi_deriv
  have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi / (2 * x)))
      (-Real.sin (Real.pi / (2 * s)) * (-Real.pi / (2 * s ^ 2))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi / (2 * s))).comp s hpi_deriv
  have hlog1 : HasDerivAt (fun x : ℝ ↦ -Real.log (2 ^ x - 1))
      (-(2 ^ s * Real.log 2 / (2 ^ s - 1))) s := ((h2_deriv.sub_const 1).log h2sm1).neg
  have hfrac1 : HasDerivAt (fun x : ℝ ↦ (x - 1) * (2 ^ x * Real.log 2) / (2 ^ x - 1))
      (((2 ^ s * Real.log 2 + (s - 1) * (2 ^ s * Real.log 2 * Real.log 2)) * (2 ^ s - 1) -
        (s - 1) * (2 ^ s * Real.log 2) * (2 ^ s * Real.log 2)) / (2 ^ s - 1) ^ 2) s := by
    refine ((((hasDerivAt_id s).sub_const 1).mul (h2_deriv.mul_const (Real.log 2))).div
      (h2_deriv.sub_const 1) h2sm1).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]; ring
  have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 ^ x + 1))
      (2 ^ s * Real.log 2 / (2 ^ s + 1)) s := (h2_deriv.add_const 1).log h2sp1
  have hfrac2 : HasDerivAt (fun x : ℝ ↦ (x - 2) * (2 ^ x * Real.log 2) / (2 ^ x + 1))
      (((2 ^ s * Real.log 2 + (s - 2) * (2 ^ s * Real.log 2 * Real.log 2)) * (2 ^ s + 1) -
        (s - 2) * (2 ^ s * Real.log 2) * (2 ^ s * Real.log 2)) / (2 ^ s + 1) ^ 2) s := by
    refine ((((hasDerivAt_id s).sub_const 2).mul (h2_deriv.mul_const (Real.log 2))).div
      (h2_deriv.add_const 1) h2sp1).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]; ring
  have htrig_term : HasDerivAt
      (fun x : ℝ ↦ Real.log (2 * Real.sin (Real.pi / (2 * x))) -
        Real.pi / (2 * x) * (Real.cos (Real.pi / (2 * x)) / Real.sin (Real.pi / (2 * x))))
      (-(Real.pi ^ 2 / (4 * s ^ 3 * Real.sin (Real.pi / (2 * s)) ^ 2))) s := by
    have hlog3 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.sin (Real.pi / (2 * x))))
        ((-Real.pi / (2 * s ^ 2)) *
          (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s)))) s :=
      ((hsin_d.const_mul 2).log (by positivity)).congr_deriv (by ring)
    have hcot := hpi_deriv.mul (hcos_d.div hsin_d hsin_pos.ne')
    refine (hlog3.sub hcot).congr_deriv ?_
    dsimp only [Pi.div_apply]
    rw [← mul_assoc, ← sq, show Real.cos (Real.pi / (2 * s)) ^ 2 =
        1 - Real.sin (Real.pi / (2 * s)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * s))]]
    field_simp [hs_pos.ne', hsin_pos.ne']; ring
  have hcomb := ((hlog1.sub hfrac1).add (hlog2.add hfrac2)).sub htrig_term
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, hvPhi1Deriv]
  · simp only [hvOmega1_apply, hvOmega2_apply]
    have h4sp1 : (4 : ℝ) ^ (s + 1) = 4 * ((2 : ℝ) ^ s) ^ 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, four_rpow_eq_sq]; ring
    rw [h4sp1, four_rpow_eq_sq, two_rpow_add_one, two_rpow_two_mul_add_one,
      log_four_eq, log_eight_eq]
    set t : ℝ := (2 : ℝ) ^ s
    have ht2_m1 : t ^ 2 - 1 ≠ 0 := by nlinarith [h2s_gt1]
    field_simp [hs_pos.ne', h2sm1, h2sp1, ht2_m1, hsin_pos.ne']; ring

/-- Second derivative of `hvPhi1` for `1 < s`. -/
theorem hasDerivAt_deriv_hvPhi1 {s : ℝ} (hs : 1 < s) :
    HasDerivAt (deriv hvPhi1) ((hvOmega1 s + hvOmega2 s) / ((2 ^ s + 1) * s)) s := by
  refine (hasDerivAt_hvPhi1Deriv hs).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
  exact (hasDerivAt_hvPhi1 hx).deriv

private lemma hvOmega1_div_ge {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) :
    Real.pi ^ 2 / (16 * (2 - Real.sqrt 2)) ≤ hvOmega1 s / (2 ^ s + 1) := by
  have hk_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.sin u - u * Real.cos u := by
    have hk_mono : MonotoneOn (fun u : ℝ ↦ Real.sin u - u * Real.cos u)
        (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun _ _ ↦ (Real.continuous_sin.sub
          (continuous_id.mul Real.continuous_cos)).continuousAt.continuousWithinAt)
        (fun _ _ ↦ (Real.differentiableAt_sin.sub
          (differentiableAt_id.mul Real.differentiableAt_cos)).differentiableWithinAt)
        fun u hu ↦ ?_
      have hum := interior_subset hu
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (u * Real.sin u) u :=
        ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u))).congr_deriv
          (by simp only [id_eq]; ring)
      rw [hd.deriv]
      exact mul_nonneg hum.1
        (Real.sin_nonneg_of_nonneg_of_le_pi hum.1 (by linarith [hum.2, Real.pi_pos]))
    intro u hu
    rw [← show Real.sin 0 - 0 * Real.cos 0 = 0 by simp]
    exact hk_mono ⟨le_rfl, by positivity⟩ hu hu.1
  have hu_mono : MonotoneOn (fun u : ℝ ↦ u / Real.sin u) (Set.Ioc 0 (Real.pi / 2)) := by
    have hsin_ne : ∀ u ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), Real.sin u ≠ 0 := fun u hu ↦
      (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun u hu ↦ (continuousAt_id.div Real.continuous_sin.continuousAt
        (hsin_ne u hu)).continuousWithinAt)
      (fun u hu ↦ (differentiableAt_id.div Real.differentiableAt_sin
        (hsin_ne u (interior_subset hu))).differentiableWithinAt)
      fun u hu ↦ ?_
    have hum := interior_subset hu
    have hd : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
        ((1 * Real.sin u - u * Real.cos u) / Real.sin u ^ 2) u :=
      (hasDerivAt_id u).div (Real.hasDerivAt_sin u) (hsin_ne u hum)
    rw [hd.deriv]
    simpa only [one_mul] using div_nonneg (hk_nonneg u ⟨hum.1.le, hum.2⟩) (sq_nonneg _)
  have hs_pos : 0 < s := by linarith [hs.1]
  have hpi8 : Real.pi / 8 ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpis : Real.pi / (2 * s) ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos, hs.1]⟩
  have hle : Real.pi / 8 ≤ Real.pi / (2 * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos, hs.2]
  have hratio := hu_mono hpi8 hpis hle
  have hnonneg : 0 ≤ (Real.pi / 8) / Real.sin (Real.pi / 8) :=
    div_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]))
  have hsq : ((Real.pi / 8) / Real.sin (Real.pi / 8)) ^ 2 ≤
      ((Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) ^ 2 := by nlinarith
  have hlhs : ((Real.pi / 8) / Real.sin (Real.pi / 8)) ^ 2 =
      Real.pi ^ 2 / (16 * (2 - Real.sqrt 2)) := by
    have h2m : 0 < 2 - Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    rw [Real.sin_pi_div_eight, div_pow, div_pow, div_pow, Real.sq_sqrt h2m.le]
    field_simp [h2m.ne']; ring
  have hrhs : ((Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) ^ 2 =
      hvOmega1 s / (2 ^ s + 1) := by
    simp only [hvOmega1_apply]
    have h2sp1_ne : (2 : ℝ) ^ s + 1 ≠ 0 := by positivity
    have hsin_ne : Real.sin (Real.pi / (2 * s)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos, hpis.2])).ne'
    field_simp [h2sp1_ne, hsin_ne, hs_pos.ne']; ring
  linarith

private def phi1Factor1 (t : ℝ) : ℝ := t * Real.log t / (t ^ 2 - 1)

private def phi1Factor2 (t : ℝ) : ℝ :=
  -(2 * (t ^ 2 + 1) * Real.log t + t * (Real.log 4 - t * (4 + Real.log 8)) +
    4 - Real.log 8) / (t ^ 2 - 1)

private def phi1AuxPsi (t : ℝ) : ℝ :=
  -2 * t ^ 4 + t ^ 3 * Real.log 4 - 4 * t ^ 2 * Real.log 8 +
    8 * t ^ 2 * Real.log t + t * Real.log 4 + 2

private lemma hvOmega2_div_eq_neg_mul {s : ℝ} (hs : 1 < s) :
    hvOmega2 s / (2 ^ s + 1) = -(phi1Factor1 (2 ^ s) * phi1Factor2 (2 ^ s)) := by
  simp only [hvOmega2_apply, phi1Factor1, phi1Factor2]
  have h2sp1_ne : (2 : ℝ) ^ s + 1 ≠ 0 := by positivity
  have h4sp1 : (4 : ℝ) ^ (s + 1) = 4 * ((2 : ℝ) ^ s) ^ 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, four_rpow_eq_sq]; ring
  have ht2m1 : ((2 : ℝ) ^ s) ^ 2 - 1 ≠ 0 := by
    have : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two (by linarith); nlinarith
  rw [h4sp1, four_rpow_eq_sq, two_rpow_add_one, two_rpow_two_mul_add_one,
    log_four_eq, log_eight_eq, Real.log_rpow zero_lt_two s]
  set t : ℝ := (2 : ℝ) ^ s
  field_simp [h2sp1_ne, ht2m1]; ring

private lemma phi1Factor1_antitoneOn : AntitoneOn phi1Factor1 (Set.Icc (4 : ℝ) 16) := by
  have hd : ∀ t ∈ Set.Icc (4 : ℝ) 16, HasDerivAt phi1Factor1
      ((t ^ 2 * (1 - Real.log t) - 1 - Real.log t) / (t ^ 2 - 1) ^ 2) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
      refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).congr_deriv ?_
      simp only [id_eq]; field_simp [ht0]
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 1)
    exact (hnum.div hden (by nlinarith [ht.1])).congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htm := interior_subset ht
  rw [(hd t htm).deriv]
  have hlog4 : 1 < Real.log 4 := by rw [log_four_eq]; linarith [Real.log_two_gt_d9]
  have hlogt : 1 < Real.log t := lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) htm.1)
  have hsq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

private lemma phi1AuxPsi_nonpos {t : ℝ} (ht : t ∈ Set.Icc (4 : ℝ) 16) :
    phi1AuxPsi t ≤ 0 := by
  let psi' : ℝ → ℝ := fun x ↦ -8 * x ^ 3 + 3 * x ^ 2 * Real.log 4 -
    8 * x * Real.log 8 + 16 * x * Real.log x + 8 * x + Real.log 4
  let psi'' : ℝ → ℝ := fun x ↦
    -24 * x ^ 2 + 6 * x * Real.log 4 + 16 * Real.log x + 24 - 8 * Real.log 8
  have hd1 : ∀ x ∈ Set.Icc (4 : ℝ) 16, HasDerivAt phi1AuxPsi (psi' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 := (((hasDerivAt_pow 4 x).const_mul (-2)).add
      ((hasDerivAt_pow 3 x).mul_const (Real.log 4))).sub
      ((hasDerivAt_pow 2 x).const_mul 4 |>.mul_const (Real.log 8))
    have h2 := (((hasDerivAt_pow 2 x).const_mul 8).mul (Real.hasDerivAt_log hx0)).add
      (((hasDerivAt_id x).mul_const (Real.log 4)).add_const 2)
    refine ((h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, phi1AuxPsi]; ring
    · dsimp [psi']; field_simp [hx0]; ring
  have hd2 : ∀ x ∈ Set.Icc (4 : ℝ) 16, HasDerivAt psi' (psi'' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have ha := ((hasDerivAt_pow 3 x).const_mul (-8)).add
      (((hasDerivAt_pow 2 x).const_mul 3).mul_const (Real.log 4))
    have hb := (ha.sub (((hasDerivAt_id x).const_mul 8).mul_const (Real.log 8))).add
      (((hasDerivAt_id x).const_mul 16).mul (Real.hasDerivAt_log hx0))
    refine ((hb.add ((hasDerivAt_id x).const_mul 8)).add_const (Real.log 4)).congr_deriv ?_
    dsimp [psi'']; field_simp [hx0]; ring
  have hpsi'_anti : AntitoneOn psi' (Set.Icc 4 16) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hd2 x hxm).deriv]; dsimp [psi'']
    have hlogx : Real.log x ≤ 4 * Real.log 2 :=
      (Real.log_le_log (by linarith [hxm.1]) hxm.2).trans_eq log_sixteen_eq
    have hsq : 16 ≤ x ^ 2 := by nlinarith [hxm.1]
    rw [log_four_eq, log_eight_eq]; nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, hxm.2]
  have hpsi'_4 : psi' 4 ≤ 0 := by
    dsimp [psi']; rw [log_four_eq, log_eight_eq]; linarith [Real.log_two_lt_d9]
  have hpsi_anti : AntitoneOn phi1AuxPsi (Set.Icc 4 16) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hxm := interior_subset hx
    rw [(hd1 x hxm).deriv]
    exact le_trans (hpsi'_anti ⟨le_rfl, by norm_num⟩ hxm hxm.1) hpsi'_4
  have hpsi4 : phi1AuxPsi 4 ≤ 0 := by
    simp only [phi1AuxPsi]; rw [log_four_eq, log_eight_eq]; linarith [Real.log_two_lt_d9]
  exact le_trans (hpsi_anti ⟨le_rfl, by norm_num⟩ ht ht.1) hpsi4

private lemma phi1Factor2_antitoneOn : AntitoneOn phi1Factor2 (Set.Icc (4 : ℝ) 16) := by
  have hd : ∀ t ∈ Set.Icc (4 : ℝ) 16,
      HasDerivAt phi1Factor2 (phi1AuxPsi t / (t * (t ^ 2 - 1) ^ 2)) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2m1 : t ^ 2 - 1 ≠ 0 := by nlinarith [ht.1]
    have hnum : HasDerivAt
        (fun x : ℝ ↦ -(2 * (x ^ 2 + 1) * Real.log x + x * (Real.log 4 - x * (4 + Real.log 8)) +
          4 - Real.log 8))
        (-(4 * t * Real.log t + 2 * (t ^ 2 + 1) / t +
          Real.log 4 - 2 * t * (4 + Real.log 8))) t := by
      have ha := ((((hasDerivAt_pow 2 t).add_const 1).const_mul 2).mul
        (Real.hasDerivAt_log ht0)).add ((hasDerivAt_id t).mul ((hasDerivAt_id t).mul_const
        (4 + Real.log 8) |>.const_sub (Real.log 4)))
      refine ((ha.add_const 4).sub_const (Real.log 8)).neg.congr_deriv ?_
      simp only [id_eq]; field_simp [ht0]; ring
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 1)
    refine ((hnum.div hden ht2m1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [phi1Factor2])).congr_deriv ?_
    simp only [phi1AuxPsi]; field_simp [ht0, ht2m1]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have htm := interior_subset ht
  rw [(hd t htm).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (phi1AuxPsi_nonpos htm)
    (mul_nonneg (by linarith [htm.1]) (sq_nonneg _))

private lemma hvOmega2_div_ge {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) :
    8 / 45 * Real.log 2 * (Real.log 32 - 12) ≤ hvOmega2 s / (2 ^ s + 1) := by
  rw [hvOmega2_div_eq_neg_mul (by linarith [hs.1])]
  have ht_mem : (2 : ℝ) ^ s ∈ Set.Icc (4 : ℝ) 16 :=
    ⟨(by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)) ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hs.1,
     (by norm_num : (16 : ℝ) = 2 ^ (4 : ℝ)) ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hs.2⟩
  have hf1_le := phi1Factor1_antitoneOn ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
  have hf2_le := phi1Factor2_antitoneOn ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
  have hf1_nonneg : 0 ≤ phi1Factor1 (2 ^ s) := by
    simp only [phi1Factor1]
    exact div_nonneg (mul_nonneg (by linarith [ht_mem.1])
      (Real.log_nonneg (by linarith [ht_mem.1]))) (by nlinarith [ht_mem.1])
  have hf2_nonneg : 0 ≤ phi1Factor2 (2 ^ s) := by
    have hv16 : 0 ≤ phi1Factor2 16 := by
      simp only [phi1Factor2]; rw [log_four_eq, log_eight_eq, log_sixteen_eq]
      linarith [Real.log_two_lt_d9]
    exact le_trans hv16 (phi1Factor2_antitoneOn ht_mem ⟨by norm_num, le_rfl⟩ ht_mem.2)
  have hprod := mul_le_mul hf1_le hf2_le hf2_nonneg (le_trans hf1_nonneg hf1_le)
  have hval4 : -(phi1Factor1 4 * phi1Factor2 4) = 8 / 45 * Real.log 2 * (Real.log 32 - 12) := by
    simp only [phi1Factor1, phi1Factor2]; rw [log_four_eq, log_eight_eq, log_thirtytwo_eq]; ring
  linarith

private lemma hvPhi1_deriv2_const_pos :
    0 < Real.pi ^ 2 / (16 * (2 - Real.sqrt 2)) + 8 / 45 * Real.log 2 * (Real.log 32 - 12) := by
  have hsqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < 16 * (2 - Real.sqrt 2) := by linarith
  have hA : 8 / 45 * Real.log 2 * (12 - 5 * Real.log 2) < 1.052 := by
    have hsq := sq_nonneg (Real.log 2 - (0.6931471803 : ℝ))
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hC : 9.869 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hnum : 0 < Real.pi ^ 2 +
      8 / 45 * Real.log 2 * (Real.log 32 - 12) * (16 * (2 - Real.sqrt 2)) := by
    rw [log_thirtytwo_eq]; nlinarith
  rw [show Real.pi ^ 2 / (16 * (2 - Real.sqrt 2)) + 8 / 45 * Real.log 2 * (Real.log 32 - 12) =
    (Real.pi ^ 2 + 8 / 45 * Real.log 2 * (Real.log 32 - 12) * (16 * (2 - Real.sqrt 2))) /
      (16 * (2 - Real.sqrt 2)) by field_simp [hden_pos.ne']]
  exact div_pos hnum hden_pos

private lemma hvPhi1_deriv2_pos_of_mem {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) :
    0 < deriv (deriv hvPhi1) s := by
  rw [(hasDerivAt_deriv_hvPhi1 (by linarith [hs.1])).deriv]
  have h2sp1_ne : (2 : ℝ) ^ s + 1 ≠ 0 := by positivity
  rw [show (hvOmega1 s + hvOmega2 s) / ((2 ^ s + 1) * s) =
    (hvOmega1 s / (2 ^ s + 1) + hvOmega2 s / (2 ^ s + 1)) / s by
    field_simp [h2sp1_ne, (by linarith [hs.1] : s ≠ 0)]]
  exact div_pos (by linarith [hvOmega1_div_ge hs, hvOmega2_div_ge hs, hvPhi1_deriv2_const_pos])
    (by linarith [hs.1])

/-- Strict convexity of `hvPhi1` on `[2, 4]`. -/
theorem hvPhi1_strictConvexOn : StrictConvexOn ℝ (Set.Icc (2 : ℝ) 4) hvPhi1 :=
  strictConvexOn_of_deriv2_pos (convex_Icc 2 4)
    (fun s hs ↦ (hasDerivAt_hvPhi1 (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun _ hs ↦ hvPhi1_deriv2_pos_of_mem (interior_subset hs))

/-- Boundary value `hvPhi1 2 = 0`. -/
theorem hvPhi1_two_eq_zero : hvPhi1 2 = 0 := by
  simp only [hvPhi1_apply]
  have hsin : Real.sin (Real.pi / (2 * 2)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hlog2 : 2 * Real.log (2 * (Real.sqrt 2 / 2)) = Real.log 2 := by
    rw [show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring,
      show (2 : ℝ) * Real.log (Real.sqrt 2) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2) by norm_num,
      ← Real.log_pow, Real.sq_sqrt zero_le_two]
  rw [hsin, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith [log_six_eq]

/-- Positive slope at `s = 2`: `0 < deriv hvPhi1 2`. -/
theorem hvPhi1_deriv_two_pos : 0 < deriv hvPhi1 2 := by
  rw [(hasDerivAt_hvPhi1 (by norm_num : (1 : ℝ) < 2)).deriv]; simp only [hvPhi1Deriv]
  have hsin : Real.sin (Real.pi / (2 * 2)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hcos : Real.cos (Real.pi / (2 * 2)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hlog2 : Real.log (2 * (Real.sqrt 2 / 2)) = Real.log 2 / 2 := by
    rw [show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring, Real.sqrt_eq_rpow,
      Real.log_rpow zero_lt_two]; ring
  rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, hsin, hcos, hlog2]
  have hval : -Real.log (4 - 1) - (2 - 1) * (4 * Real.log 2) / (4 - 1) +
      (Real.log (4 + 1) + (2 - 2) * (4 * Real.log 2) / (4 + 1)) -
      (Real.log 2 / 2 - Real.pi / (2 * 2) * ((Real.sqrt 2 / 2) / (Real.sqrt 2 / 2))) =
      Real.pi / 4 - 11 / 6 * Real.log 2 - Real.log 3 + Real.log 5 := by
    rw [div_self (by positivity : Real.sqrt 2 / 2 ≠ 0)]; norm_num; ring
  rw [hval]
  linarith [Real.pi_gt_d4, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

/-- Positivity of `hvPhi1` on `[2, 4]`. -/
theorem hvPhi1_nonneg {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 4) : 0 ≤ hvPhi1 s := by
  have hd_mono : MonotoneOn (deriv hvPhi1) (Set.Icc 2 4) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 2 4)
      (fun x hx ↦ (hasDerivAt_deriv_hvPhi1 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_deriv_hvPhi1
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      (fun _ hx ↦ (hvPhi1_deriv2_pos_of_mem (interior_subset hx)).le)
  have hf_mono : MonotoneOn hvPhi1 (Set.Icc 2 4) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 2 4)
      (fun x hx ↦ (hasDerivAt_hvPhi1 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_hvPhi1
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ le_trans hvPhi1_deriv_two_pos.le
        (hd_mono ⟨le_rfl, by norm_num⟩ (interior_subset hx) (interior_subset hx).1))
  rw [← hvPhi1_two_eq_zero]
  exact hf_mono ⟨le_rfl, by norm_num⟩ hs hs.1

/-- Nonnegativity of `hvF1 r p (rieszConjExp p)` for `4 / 3 < p < 2` and `r ∈ (0, 1 / 2]`. -/
theorem hvF1_nonneg_of_mem_Ioc {p r : ℝ} (hp : p ∈ Set.Ioo (4 / 3 : ℝ) 2)
    (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 2)) : 0 ≤ hvF1 r p (rieszConjExp p) := by
  have hs_mem := rieszConjExp_mem_Ioo_two_four hp.1 hp.2
  exact le_trans ((hvF1_half_nonneg_iff_hvPhi1_nonneg hp rfl).mpr
    (hvPhi1_nonneg ⟨hs_mem.1.le, hs_mem.2.le⟩))
    (hvF1_antitoneOn hp rfl hr ⟨by norm_num, le_rfl⟩ hr.2)

end Papers.arxiv_2408_17093

end
