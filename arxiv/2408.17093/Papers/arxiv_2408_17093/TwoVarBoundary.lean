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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_17093.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Boundary and Angular Estimates for `arxiv:2408.17093`

Establishes the symmetry, boundary, continuity, angular monotonicity, and `t = π / p` curve
estimates for `hvPhi r t p (rieszConjExp p)` on `[0, 1] × [-π, π]` used in the two-variable polar
reduction.

## Main results

* `Papers.arxiv_2408_17093.hvPhi_neg_right`: even symmetry `hvPhi r (-t) p s = hvPhi r t p s`.
* `Papers.arxiv_2408_17093.hvPhi_zero_left`: boundary evaluation `hvPhi 0 t p s = hvF 0 p s`.
* `Papers.arxiv_2408_17093.hvPhi_continuousOn_rect`: continuity of `hvPhi` on the compact
  rectangle `[0, 1] × [0, π / p]`.
* `Papers.arxiv_2408_17093.hvPhi_ge_pi_div_p_of_lt_two`,
  `Papers.arxiv_2408_17093.hvPhi_le_pi_div_p_of_gt_two`: angular monotonicity on `[π / p, π]`.
* `Papers.arxiv_2408_17093.hvPhi_one_ge_pi_div_p_of_lt_two`,
  `Papers.arxiv_2408_17093.hvPhi_one_le_pi_div_p_of_gt_two`: angular monotonicity along `r = 1`.
* `Papers.arxiv_2408_17093.hvPhi_pi_div_p_nonneg_of_lt_two`,
  `Papers.arxiv_2408_17093.hvPhi_pi_div_p_nonpos_of_gt_two`: sign estimates on the curve
  `t = π / p`.

## Source correspondence

Formalizes the boundary, angular derivative, and `t = π / p` estimates from
`[Melentijevic_2022, §4.1]` and `[melentijevic-reverse-2025, §4]` cited in `arXiv:2408.17093`,
Section 2 (L163–167) and Section 3 (L575–579), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Symmetry, Boundary at `r = 0`, and Elementary Identities -/

/-- The two-variable kernel `hvPhi` is even in the angular variable `t`. -/
theorem hvPhi_neg_right (r t p s : ℝ) : hvPhi r (-t) p s = hvPhi r t p s := by
  simp only [hvPhi_apply, Real.cos_neg, neg_mul, neg_div]

/-- At `r = 0`, `hvPhi 0 t p s` is independent of `t` and equals `hvF 0 p s`. -/
theorem hvPhi_zero_left {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (t : ℝ) :
    hvPhi 0 t p s = hvF 0 p s := by
  have hp2 : p / 2 ≠ 0 := by positivity
  have h0 : hvPhi 0 t p s = hvPhi 0 0 p s := by
    simp only [hvPhi_apply, Real.zero_rpow hs.ne', Real.zero_rpow hp2,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, zero_mul, sub_zero]
  rw [h0, hvPhi_zero_eq_rpow_mul_hvF le_rfl hs.ne']
  simp

/-- Positivity of the denominator constant `2 ^ p * cos (π / (2p)) ^ p` for `1 < p`. -/
theorem hvPhi_const_pos {p : ℝ} (hp : 1 < p) :
    0 < 2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two p)
    (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) p)

private lemma quad_eq_sq_add_four_mul_cos_sq (r t : ℝ) :
    1 + r ^ 2 + 2 * r * Real.cos t = (1 - r) ^ 2 + 4 * r * Real.cos (t / 2) ^ 2 := by
  have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (t / 2)
  rw [hcos]
  ring

private lemma cos_half_pos_of_mem_Ico {t : ℝ} (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    0 < Real.cos (t / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

/-- Positivity of the quadratic polar factor `1 + r ^ 2 + 2 * r * cos t` for `r > 0` and
`0 ≤ t < π`. -/
theorem quad_pos_of_mem_Ico {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos t := by
  rw [quad_eq_sq_add_four_mul_cos_sq]
  have hc : 0 < Real.cos (t / 2) := cos_half_pos_of_mem_Ico ht0 htpi
  positivity

/-- Continuity of `(r, t) ↦ hvPhi r t p s` on the compact rectangle `[0, 1] × [0, π / p]`. -/
theorem hvPhi_continuousOn_rect {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    ContinuousOn (fun x : ℝ × ℝ ↦ hvPhi x.1 x.2 p s)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 (Real.pi / p)) := by
  simp only [hvPhi_def]
  have h1 : ContinuousOn (fun x : ℝ × ℝ ↦ ((1 + x.1 ^ s) / 2) ^ (p / s))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 (Real.pi / p)) := by
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (div_nonneg hp hs))
    refine (((continuousOn_const.add
      (continuous_fst.continuousOn.rpow_const fun _ _ ↦ Or.inr hs))).div_const 2)
  have h2 : ContinuousOn
      (fun x : ℝ × ℝ ↦ (1 + x.1 ^ 2 + 2 * x.1 * Real.cos x.2) ^ (p / 2) /
        (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 (Real.pi / p)) := by
    refine ContinuousOn.div_const
      (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity))) _
    exact (continuous_const.add (continuous_fst.pow 2) |>.add
      ((continuous_const.mul continuous_fst).mul
        (Real.continuous_cos.comp continuous_snd))).continuousOn
  have h3 : ContinuousOn
      (fun x : ℝ × ℝ ↦ x.1 ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * Real.cos (x.2 * p / 2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 (Real.pi / p)) := by
    refine ((continuous_fst.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)).mul
      continuousOn_const).mul ?_
    exact (Real.continuous_cos.comp
      ((continuous_snd.mul continuous_const).div_const 2)).continuousOn
  exact (h1.neg.add h2).sub h3

private lemma hvPhi_continuous_right (r p s : ℝ) (hp : 0 ≤ p) :
    Continuous (fun t ↦ hvPhi r t p s) := by
  simp only [hvPhi_def]
  refine (continuous_const.add (Continuous.div_const
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      fun _ ↦ Or.inr (by positivity)) _)).sub ?_
  exact continuous_const.mul (Real.continuous_cos.comp
    ((continuous_id.mul continuous_const).div_const 2))

/-! ### Angular Derivative Sign Analysis via `g₁`, `h₀`, and `q` -/

private def g1Aux (p t : ℝ) : ℝ :=
  Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2) -
    Real.cos (t / 2) ^ (p - 1) * Real.sin (t / 2) / Real.cos (Real.pi / (2 * p)) ^ p

private def h0Aux (p t : ℝ) : ℝ :=
  (2 - p) * Real.sin (t * p / 2) + p * Real.sin (t * (p / 2 - 1))

private def qAux (p t : ℝ) : ℝ :=
  Real.sin (t / 2) * Real.cos (t / 2) ^ (p - 1) / Real.sin (t * p / 2)

private lemma h0Aux_zero (p : ℝ) : h0Aux p 0 = 0 := by
  simp [h0Aux]

private lemma cos_add_sub_cos_sub (a b : ℝ) :
    Real.cos (a + b) - Real.cos (a - b) = -2 * Real.sin a * Real.sin b := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private lemma hasDerivAt_h0Aux (p t : ℝ) :
    HasDerivAt (h0Aux p) (-p * (2 - p) * Real.sin (t * (p - 1) / 2) * Real.sin (t / 2)) t := by
  have hd1 : HasDerivAt (fun x ↦ (2 - p) * Real.sin (x * p / 2))
      ((2 - p) * (Real.cos (t * p / 2) * (1 * p / 2))) t :=
    (((hasDerivAt_id' t).mul_const p).div_const 2).sin.const_mul (2 - p)
  have hd2 : HasDerivAt (fun x ↦ p * Real.sin (x * (p / 2 - 1)))
      (p * (Real.cos (t * (p / 2 - 1)) * (1 * (p / 2 - 1)))) t :=
    ((hasDerivAt_id' t).mul_const (p / 2 - 1)).sin.const_mul p
  have hd : HasDerivAt (h0Aux p)
      ((2 - p) * (Real.cos (t * p / 2) * (1 * p / 2)) +
        p * (Real.cos (t * (p / 2 - 1)) * (1 * (p / 2 - 1)))) t :=
    hd1.fun_add hd2
  convert hd using 1
  have hdiff : Real.cos (t * p / 2) - Real.cos (t * (p / 2 - 1)) =
      -2 * Real.sin (t * (p - 1) / 2) * Real.sin (t / 2) := by
    have ha : t * (p - 1) / 2 + t / 2 = t * p / 2 := by ring
    have hb : t * (p - 1) / 2 - t / 2 = t * (p / 2 - 1) := by ring
    rw [← ha, ← hb, cos_add_sub_cos_sub]
  calc
    -p * (2 - p) * Real.sin (t * (p - 1) / 2) * Real.sin (t / 2)
        = (p * (2 - p) / 2) * (-2 * Real.sin (t * (p - 1) / 2) * Real.sin (t / 2)) := by ring
    _ = (p * (2 - p) / 2) * (Real.cos (t * p / 2) - Real.cos (t * (p / 2 - 1))) := by
        rw [← hdiff]
    _ = (2 - p) * (Real.cos (t * p / 2) * (1 * p / 2)) +
          p * (Real.cos (t * (p / 2 - 1)) * (1 * (p / 2 - 1))) := by ring

private lemma h0Aux_nonpos {p t : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) : h0Aux p t ≤ 0 := by
  have hanti : AntitoneOn (h0Aux p) (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi) ?_ ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_id.mul continuous_const).div_const 2))).add
        (continuous_const.mul (Real.continuous_sin.comp
        (continuous_id.mul continuous_const)))).continuousOn
    · intro x _
      exact (hasDerivAt_h0Aux p x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_h0Aux p x).deriv]
      have hx1 : 0 ≤ x * (p - 1) / 2 :=
        div_nonneg (mul_nonneg hx.1.le (by linarith)) zero_le_two
      have hx2 : x * (p - 1) / 2 ≤ Real.pi := by nlinarith [hx.2, Real.pi_pos]
      have hs1 : 0 ≤ Real.sin (x * (p - 1) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hx1 hx2
      have hs2 : 0 ≤ Real.sin (x / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
      have hc : -p * (2 - p) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hs1) hs2
  calc
    h0Aux p t ≤ h0Aux p 0 := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, htpi⟩ ht0
    _ = 0 := h0Aux_zero p

private lemma h0Aux_nonneg {p t : ℝ} (hp1 : 2 < p)
    (ht0 : 0 ≤ t) (htpi : t ≤ 2 * Real.pi / p) : 0 ≤ h0Aux p t := by
  have hmono : MonotoneOn (h0Aux p) (Set.Icc 0 (2 * Real.pi / p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * Real.pi / p)) ?_ ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_id.mul continuous_const).div_const 2))).add
        (continuous_const.mul (Real.continuous_sin.comp
        (continuous_id.mul continuous_const)))).continuousOn
    · intro x _
      exact (hasDerivAt_h0Aux p x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_h0Aux p x).deriv]
      have hxp : x * p < 2 * Real.pi := (lt_div_iff₀ (by linarith)).mp hx.2
      have hx1 : 0 ≤ x * (p - 1) / 2 :=
        div_nonneg (mul_nonneg hx.1.le (by linarith)) zero_le_two
      have hx2 : x * (p - 1) / 2 ≤ Real.pi := by
        have hxle : x * (p - 1) ≤ x * p := mul_le_mul_of_nonneg_left (by linarith) hx.1.le
        linarith
      have hs1 : 0 ≤ Real.sin (x * (p - 1) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hx1 hx2
      have hs2 : 0 ≤ Real.sin (x / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by nlinarith [hx.1, Real.pi_pos])
      have hc : 0 ≤ -p * (2 - p) := by nlinarith
      exact mul_nonneg (mul_nonneg hc hs1) hs2
  calc
    0 = h0Aux p 0 := (h0Aux_zero p).symm
    _ ≤ h0Aux p t := hmono ⟨le_rfl, div_nonneg (by positivity) (by linarith)⟩ ⟨ht0, htpi⟩ ht0

private lemma hasDerivAt_qAux {p t : ℝ} (hc : 0 < Real.cos (t / 2))
    (hs : Real.sin (t * p / 2) ≠ 0) :
    HasDerivAt (qAux p)
      (Real.cos (t / 2) ^ (p - 2) * h0Aux p t / (4 * Real.sin (t * p / 2) ^ 2)) t := by
  have hd_sin : HasDerivAt (fun x ↦ Real.sin (x / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id' t).div_const 2).sin
  have hd_cos : HasDerivAt (fun x ↦ Real.cos (x / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
    by convert ((hasDerivAt_id' t).div_const 2).cos using 1
  have hd_pow : HasDerivAt (fun x ↦ Real.cos (x / 2) ^ (p - 1))
      ((-Real.sin (t / 2) * (1 / 2)) * (p - 1) * Real.cos (t / 2) ^ (p - 1 - 1)) t :=
    hd_cos.rpow_const (Or.inl hc.ne')
  have hd_num := hd_sin.fun_mul hd_pow
  have hd_den : HasDerivAt (fun x ↦ Real.sin (x * p / 2))
      (Real.cos (t * p / 2) * (1 * p / 2)) t :=
    (((hasDerivAt_id' t).mul_const p).div_const 2).sin
  have hquot : HasDerivAt (qAux p) _ t := hd_num.fun_div hd_den hs
  convert hquot using 1
  have hpow1 : Real.cos (t / 2) ^ (p - 1) = Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2) := by
    calc
      Real.cos (t / 2) ^ (p - 1) = Real.cos (t / 2) ^ (p - 2 + 1) := by ring_nf
      _ = Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2) ^ (1 : ℝ) := Real.rpow_add hc (p - 2) 1
      _ = Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2) := by rw [Real.rpow_one]
  have hpow2 : Real.cos (t / 2) ^ (p - 1 - 1) = Real.cos (t / 2) ^ (p - 2) := by ring_nf
  have hsin_sq : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have htrig2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (t / 2)
  have htrig3 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simpa [two_mul] using Real.sin_two_mul (t / 2)
  have htrig4 : Real.sin (t * (p / 2 - 1)) =
      Real.sin (t * p / 2) * Real.cos t - Real.cos (t * p / 2) * Real.sin t := by
    have heq : t * (p / 2 - 1) = t * p / 2 - t := by ring
    rw [heq, Real.sin_sub]
  rw [hpow1, hpow2]
  simp only [h0Aux]
  rw [htrig4, htrig2, htrig3]
  field_simp [hs]
  rw [hsin_sq]
  ring

private lemma g1Aux_eq_factor_mul_qAux_sub {p t : ℝ} (hp : 1 < p)
    (hs : Real.sin (t * p / 2) ≠ 0) :
    g1Aux p t = (Real.sin (t * p / 2) / Real.cos (Real.pi / (2 * p)) ^ p) *
      (qAux p (Real.pi / p) - qAux p t) := by
  have hp0 : p ≠ 0 := by linarith
  have hcos : Real.cos (Real.pi / (2 * p)) ≠ 0 := (cos_pi_div_two_mul_pos hp).ne'
  have hsin_pi : (Real.pi / p) * p / 2 = Real.pi / 2 := by field_simp [hp0]
  have hhalf : (Real.pi / p) / 2 = Real.pi / (2 * p) := by ring
  have hpow : Real.cos (Real.pi / (2 * p)) ^ p =
      Real.cos (Real.pi / (2 * p)) ^ (p - 1) * Real.cos (Real.pi / (2 * p)) := by
    calc
      Real.cos (Real.pi / (2 * p)) ^ p = Real.cos (Real.pi / (2 * p)) ^ (p - 1 + 1) := by ring_nf
      _ = Real.cos (Real.pi / (2 * p)) ^ (p - 1) * Real.cos (Real.pi / (2 * p)) ^ (1 : ℝ) :=
          Real.rpow_add (cos_pi_div_two_mul_pos hp) (p - 1) 1
      _ = Real.cos (Real.pi / (2 * p)) ^ (p - 1) * Real.cos (Real.pi / (2 * p)) := by
          rw [Real.rpow_one]
  simp only [g1Aux, qAux, hsin_pi, hhalf, Real.sin_pi_div_two, div_one]
  rw [Real.tan_eq_sin_div_cos, hpow]
  have hpow_ne : Real.cos (Real.pi / (2 * p)) ^ (p - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) _).ne'
  have hs' : Real.sin (p * t / 2) ≠ 0 := by simpa [mul_comm t p] using hs
  field_simp [hcos, hpow_ne, hs, hs']

private lemma g1Aux_sign_of_lt_two {p t : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (ht0 : 0 < t) (htpi : t < Real.pi) :
    (t ≤ Real.pi / p → g1Aux p t ≤ 0) ∧ (Real.pi / p ≤ t → 0 ≤ g1Aux p t) := by
  have hp : 1 < p := by linarith
  have hcs : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      0 < Real.cos (x / 2) ∧ 0 < Real.sin (x * p / 2) := by
    intro x hx
    refine ⟨cos_half_pos_of_mem_Ico hx.1.le hx.2, Real.sin_pos_of_pos_of_lt_pi ?_ ?_⟩
    · exact div_pos (mul_pos hx.1 (by linarith)) zero_lt_two
    · nlinarith [hx.2, Real.pi_pos]
  have hanti : AntitoneOn (qAux p) (Set.Ioo 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 Real.pi) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hc, hs⟩ := hcs x hx
      exact (hasDerivAt_qAux hc hs.ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      obtain ⟨hc, hs⟩ := hcs x hx
      exact (hasDerivAt_qAux hc hs.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      obtain ⟨hc, hs⟩ := hcs x hx
      rw [(hasDerivAt_qAux hc hs.ne').deriv]
      have hh0 : h0Aux p x ≤ 0 := h0Aux_nonpos hp1 hp2 hx.1.le hx.2.le
      have hpow : 0 ≤ Real.cos (x / 2) ^ (p - 2) := (Real.rpow_pos_of_pos hc _).le
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpow hh0) (by positivity)
  have hpi_mem : Real.pi / p ∈ Set.Ioo 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by linarith), div_lt_self Real.pi_pos hp⟩
  have hsin_t : 0 < Real.sin (t * p / 2) := (hcs t ⟨ht0, htpi⟩).2
  have hfac : 0 < Real.sin (t * p / 2) / Real.cos (Real.pi / (2 * p)) ^ p :=
    div_pos hsin_t (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) _)
  rw [g1Aux_eq_factor_mul_qAux_sub hp hsin_t.ne']
  constructor
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos hfac.le
      (sub_nonpos.mpr (hanti ⟨ht0, htpi⟩ hpi_mem hle))
  · intro hge
    exact mul_nonneg hfac.le (sub_nonneg.mpr (hanti hpi_mem ⟨ht0, htpi⟩ hge))

private lemma g1Aux_sign_of_gt_two {p t : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (ht0 : 0 < t) (htpi : t < Real.pi) :
    (t ≤ Real.pi / p → 0 ≤ g1Aux p t) ∧ (Real.pi / p ≤ t → g1Aux p t ≤ 0) := by
  have hp : 1 < p := by linarith
  have hpi2 : 2 * Real.pi / p < Real.pi := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hcs : ∀ x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi / p),
      0 < Real.cos (x / 2) ∧ 0 < Real.sin (x * p / 2) := by
    intro x hx
    refine ⟨cos_half_pos_of_mem_Ico hx.1.le (hx.2.trans hpi2), Real.sin_pos_of_pos_of_lt_pi ?_ ?_⟩
    · exact div_pos (mul_pos hx.1 (by linarith)) zero_lt_two
    · have hxp : x * p < 2 * Real.pi := (lt_div_iff₀ (by linarith)).mp hx.2
      linarith
  have hmono : MonotoneOn (qAux p) (Set.Ioo 0 (2 * Real.pi / p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (2 * Real.pi / p)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hc, hs⟩ := hcs x hx
      exact (hasDerivAt_qAux hc hs.ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      obtain ⟨hc, hs⟩ := hcs x hx
      exact (hasDerivAt_qAux hc hs.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      obtain ⟨hc, hs⟩ := hcs x hx
      rw [(hasDerivAt_qAux hc hs.ne').deriv]
      have hh0 : 0 ≤ h0Aux p x := h0Aux_nonneg hp1 hx.1.le hx.2.le
      have hpow : 0 ≤ Real.cos (x / 2) ^ (p - 2) := (Real.rpow_pos_of_pos hc _).le
      exact div_nonneg (mul_nonneg hpow hh0) (by positivity)
  have hpi_mem : Real.pi / p ∈ Set.Ioo 0 (2 * Real.pi / p) :=
    ⟨div_pos Real.pi_pos (by linarith),
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by linarith)⟩
  constructor
  · intro hle
    have ht_lt : t < 2 * Real.pi / p := lt_of_le_of_lt hle hpi_mem.2
    have hsin_t : 0 < Real.sin (t * p / 2) := (hcs t ⟨ht0, ht_lt⟩).2
    have hfac : 0 < Real.sin (t * p / 2) / Real.cos (Real.pi / (2 * p)) ^ p :=
      div_pos hsin_t (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) _)
    rw [g1Aux_eq_factor_mul_qAux_sub hp hsin_t.ne']
    exact mul_nonneg hfac.le (sub_nonneg.mpr (hmono ⟨ht0, ht_lt⟩ hpi_mem hle))
  · intro hge
    by_cases ht_lt : t < 2 * Real.pi / p
    · have hsin_t : 0 < Real.sin (t * p / 2) := (hcs t ⟨ht0, ht_lt⟩).2
      have hfac : 0 < Real.sin (t * p / 2) / Real.cos (Real.pi / (2 * p)) ^ p :=
        div_pos hsin_t (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) _)
      rw [g1Aux_eq_factor_mul_qAux_sub hp hsin_t.ne']
      exact mul_nonpos_of_nonneg_of_nonpos hfac.le
        (sub_nonpos.mpr (hmono hpi_mem ⟨ht0, ht_lt⟩ hge))
    · push Not at ht_lt
      have htp1 : Real.pi ≤ t * p / 2 := by
        have := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mp ht_lt
        linarith
      have htp2 : t * p / 2 ≤ 2 * Real.pi := by nlinarith [htpi, Real.pi_pos]
      have hsin_tp : Real.sin (t * p / 2) ≤ 0 := by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t * p / 2 - Real.pi)
          (by linarith)
        simpa [Real.sin_sub_pi] using h
      have hcos_half : 0 ≤ Real.cos (t / 2) := (cos_half_pos_of_mem_Ico ht0.le htpi).le
      have hsin_half : 0 ≤ Real.sin (t / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have ht1 : Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (tan_pi_div_two_mul_pos hp).le hsin_tp
      have ht2 : 0 ≤ Real.cos (t / 2) ^ (p - 1) * Real.sin (t / 2) /
          Real.cos (Real.pi / (2 * p)) ^ p :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg hcos_half _) hsin_half)
          (Real.rpow_nonneg (cos_pi_div_two_mul_pos hp).le _)
      simp only [g1Aux]
      linarith

/-! ### Angular Monotonicity on `[π/p, π]` and Edge `r = 1` -/

/-- Derivative of `t ↦ hvPhi r t p s` with respect to the angular variable `t`. -/
theorem hasDerivAt_hvPhi_right {r t p s : ℝ} (hr : 0 < r)
    (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    HasDerivAt (fun x ↦ hvPhi r x p s)
      ((p * r ^ (p / 2) / 2) *
        (((1 + r ^ 2 + 2 * r * Real.cos t) / r) ^ (p / 2 - 1) *
          (-2 * Real.sin t / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
          Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2))) t := by
  have hQ : 0 < 1 + r ^ 2 + 2 * r * Real.cos t := quad_pos_of_mem_Ico hr ht0 htpi
  have hd_Q : HasDerivAt (fun x ↦ 1 + r ^ 2 + 2 * r * Real.cos x) (-2 * r * Real.sin t) t := by
    convert (((Real.hasDerivAt_cos t).const_mul (2 * r)).const_add (1 + r ^ 2)) using 1
    ring
  have hd_Qp : HasDerivAt (fun x ↦ (1 + r ^ 2 + 2 * r * Real.cos x) ^ (p / 2))
      ((-2 * r * Real.sin t) * (p / 2) *
        (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1)) t :=
    hd_Q.rpow_const (Or.inl hQ.ne')
  have hd_t2 := hd_Qp.div_const (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)
  have hd_t3 : HasDerivAt
      (fun x ↦ r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * Real.cos (x * p / 2))
      (r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * (-Real.sin (t * p / 2) * (1 * p / 2))) t :=
    (((hasDerivAt_id' t).mul_const p).div_const 2).cos.const_mul
      (r ^ (p / 2) * Real.tan (Real.pi / (2 * p)))
  have hd_all : HasDerivAt (fun x ↦ hvPhi r x p s)
      (0 + ((-2 * r * Real.sin t) * (p / 2) *
        (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1)) /
        (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) *
          (-Real.sin (t * p / 2) * (1 * p / 2))) t := by
    simp only [hvPhi_apply]
    exact ((hasDerivAt_const t (-(((1 + r ^ s) / 2) ^ (p / s)))).fun_add hd_t2).fun_sub hd_t3
  convert hd_all using 1
  have hQ_div : ((1 + r ^ 2 + 2 * r * Real.cos t) / r) ^ (p / 2 - 1) =
      (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) / r ^ (p / 2 - 1) :=
    Real.div_rpow hQ.le hr.le (p / 2 - 1)
  have hr_pow : r ^ (p / 2) / r ^ (p / 2 - 1) = r := by
    have h1 : r ^ (p / 2) = r ^ (p / 2 - 1) * r := by
      calc
        r ^ (p / 2) = r ^ (p / 2 - 1 + 1) := by ring_nf
        _ = r ^ (p / 2 - 1) * r ^ (1 : ℝ) := Real.rpow_add hr (p / 2 - 1) 1
        _ = r ^ (p / 2 - 1) * r := by rw [Real.rpow_one]
    rw [h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr _).ne']
  rw [hQ_div]
  calc
    (p * r ^ (p / 2) / 2) *
        ((1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) / r ^ (p / 2 - 1) *
          (-2 * Real.sin t / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
          Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2))
        = (p / 2) * (r ^ (p / 2) / r ^ (p / 2 - 1)) *
            (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) *
            (-2 * Real.sin t / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
          (p * r ^ (p / 2) / 2) * Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2) := by
            ring
    _ = 0 + ((-2 * r * Real.sin t) * (p / 2) *
          (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1)) /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
          r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) *
            (-Real.sin (t * p / 2) * (1 * p / 2)) := by
            rw [hr_pow]; ring

private lemma cos_half_term_eq_g1Aux {t p : ℝ} (hp : 1 < p) (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    ((2 * Real.cos (t / 2)) ^ 2) ^ (p / 2 - 1) *
        (-2 * Real.sin t / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
      Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2) = g1Aux p t := by
  have hc : 0 < Real.cos (t / 2) := cos_half_pos_of_mem_Ico ht0 htpi
  have h2c : 0 < 2 * Real.cos (t / 2) := by positivity
  have hsq : ((2 * Real.cos (t / 2)) ^ 2) ^ (p / 2 - 1) = (2 * Real.cos (t / 2)) ^ (p - 2) := by
    rw [← Real.rpow_natCast (2 * Real.cos (t / 2)) 2, ← Real.rpow_mul h2c.le]
    congr 1; ring
  have hmul : (2 * Real.cos (t / 2)) ^ (p - 2) = 2 ^ (p - 2) * Real.cos (t / 2) ^ (p - 2) :=
    Real.mul_rpow zero_le_two hc.le
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simpa [two_mul] using Real.sin_two_mul (t / 2)
  have h2p : (2 : ℝ) ^ (p - 2) * 4 = 2 ^ p := by
    calc
      (2 : ℝ) ^ (p - 2) * 4 = (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (p - 2 + 2) := (Real.rpow_add zero_lt_two _ _).symm
      _ = 2 ^ p := by ring_nf
  have hcp : Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2) = Real.cos (t / 2) ^ (p - 1) := by
    calc
      Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2)
          = Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Real.cos (t / 2) ^ (p - 2 + 1) := (Real.rpow_add hc _ _).symm
      _ = Real.cos (t / 2) ^ (p - 1) := by ring_nf
  have h2ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
  have hcne : Real.cos (Real.pi / (2 * p)) ^ p ≠ 0 :=
    (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) p).ne'
  rw [hsq, hmul, hsin]
  simp only [g1Aux]
  calc
    2 ^ (p - 2) * Real.cos (t / 2) ^ (p - 2) *
        (-2 * (2 * Real.sin (t / 2) * Real.cos (t / 2)) /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
        Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2)
        = -((2 ^ (p - 2) * 4) * (Real.cos (t / 2) ^ (p - 2) * Real.cos (t / 2)) *
            Real.sin (t / 2)) / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) +
          Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2) := by ring
    _ = Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2) -
          Real.cos (t / 2) ^ (p - 1) * Real.sin (t / 2) / Real.cos (Real.pi / (2 * p)) ^ p := by
        rw [h2p, hcp]
        field_simp [h2ne, hcne]
        ring

private lemma quad_div_r_ge_four_cos_sq {r t : ℝ} (hr : 0 < r) :
    (2 * Real.cos (t / 2)) ^ 2 ≤ (1 + r ^ 2 + 2 * r * Real.cos t) / r := by
  rw [quad_eq_sq_add_four_mul_cos_sq, le_div_iff₀ hr]
  nlinarith [sq_nonneg (1 - r)]

/-- For `4 / 3 < p < 2` and `r > 0`, `hvPhi r t p s` is minimized on `[π / p, π]` at
`t = π / p`. -/
theorem hvPhi_ge_pi_div_p_of_lt_two {r t p s : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hr : 0 < r) (ht1 : Real.pi / p ≤ t) (ht2 : t ≤ Real.pi) :
    hvPhi r (Real.pi / p) p s ≤ hvPhi r t p s := by
  have hp : 1 < p := by linarith
  have hpi_le : Real.pi / p ≤ Real.pi := div_le_self Real.pi_pos.le hp.le
  have hmono : MonotoneOn (fun x ↦ hvPhi r x p s) (Set.Icc (Real.pi / p) Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.pi / p) Real.pi)
      (hvPhi_continuous_right r p s (by linarith)).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_trans (div_nonneg Real.pi_pos.le (by linarith)) hx.1.le
      exact (hasDerivAt_hvPhi_right hr hx0 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_le_of_lt (div_nonneg Real.pi_pos.le (by linarith)) hx.1
      rw [(hasDerivAt_hvPhi_right hr hx0.le hx.2).deriv]
      have hhc : 0 < (2 * Real.cos (x / 2)) ^ 2 :=
        sq_pos_of_pos (mul_pos zero_lt_two (cos_half_pos_of_mem_Ico hx0.le hx.2))
      have hrpow : ((1 + r ^ 2 + 2 * r * Real.cos x) / r) ^ (p / 2 - 1) ≤
          ((2 * Real.cos (x / 2)) ^ 2) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos hhc (quad_div_r_ge_four_cos_sq hr) (by linarith)
      have hsin_nonneg : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hx.2.le
      have hneg : -2 * Real.sin x / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (hvPhi_const_pos hp).le
      have hmul := mul_le_mul_of_nonpos_right hrpow hneg
      have hg1 : 0 ≤ g1Aux p x := (g1Aux_sign_of_lt_two hp1 hp2 hx0 hx.2).2 hx.1.le
      rw [← cos_half_term_eq_g1Aux hp hx0.le hx.2] at hg1
      have hbrack : 0 ≤ ((1 + r ^ 2 + 2 * r * Real.cos x) / r) ^ (p / 2 - 1) *
          (-2 * Real.sin x / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
          Real.tan (Real.pi / (2 * p)) * Real.sin (x * p / 2) := by linarith
      exact mul_nonneg (by positivity) hbrack
  exact hmono ⟨le_rfl, hpi_le⟩ ⟨ht1, ht2⟩ ht1

/-- For `2 < p < 4` and `r > 0`, `hvPhi r t p s` is maximized on `[π / p, π]` at
`t = π / p`. -/
theorem hvPhi_le_pi_div_p_of_gt_two {r t p s : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hr : 0 < r) (ht1 : Real.pi / p ≤ t) (ht2 : t ≤ Real.pi) :
    hvPhi r t p s ≤ hvPhi r (Real.pi / p) p s := by
  have hp : 1 < p := by linarith
  have hpi_le : Real.pi / p ≤ Real.pi := div_le_self Real.pi_pos.le hp.le
  have hanti : AntitoneOn (fun x ↦ hvPhi r x p s) (Set.Icc (Real.pi / p) Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (Real.pi / p) Real.pi)
      (hvPhi_continuous_right r p s (by linarith)).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_trans (div_nonneg Real.pi_pos.le (by linarith)) hx.1.le
      exact (hasDerivAt_hvPhi_right hr hx0 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_le_of_lt (div_nonneg Real.pi_pos.le (by linarith)) hx.1
      rw [(hasDerivAt_hvPhi_right hr hx0.le hx.2).deriv]
      have hhc : 0 ≤ (2 * Real.cos (x / 2)) ^ 2 := sq_nonneg _
      have hrpow : ((2 * Real.cos (x / 2)) ^ 2) ^ (p / 2 - 1) ≤
          ((1 + r ^ 2 + 2 * r * Real.cos x) / r) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow hhc (quad_div_r_ge_four_cos_sq hr) (by linarith)
      have hsin_nonneg : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le hx.2.le
      have hneg : -2 * Real.sin x / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (hvPhi_const_pos hp).le
      have hmul := mul_le_mul_of_nonpos_right hrpow hneg
      have hg1 : g1Aux p x ≤ 0 := (g1Aux_sign_of_gt_two hp1 hp2 hx0 hx.2).2 hx.1.le
      rw [← cos_half_term_eq_g1Aux hp hx0.le hx.2] at hg1
      have hbrack : ((1 + r ^ 2 + 2 * r * Real.cos x) / r) ^ (p / 2 - 1) *
          (-2 * Real.sin x / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
          Real.tan (Real.pi / (2 * p)) * Real.sin (x * p / 2) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbrack
  exact hanti ⟨le_rfl, hpi_le⟩ ⟨ht1, ht2⟩ ht1

private lemma hasDerivAt_hvPhi_one {t p s : ℝ} (hp : 1 < p) (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    HasDerivAt (fun x ↦ hvPhi 1 x p s) ((p / 2) * g1Aux p t) t := by
  have h := hasDerivAt_hvPhi_right (p := p) (s := s) zero_lt_one ht0 htpi
  have hQ : (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos t) / 1 = (2 * Real.cos (t / 2)) ^ 2 := by
    rw [div_one, quad_eq_sq_add_four_mul_cos_sq]
    ring
  convert h using 1
  rw [hQ, Real.one_rpow, mul_one, cos_half_term_eq_g1Aux hp ht0 htpi]

/-- For `4 / 3 < p < 2`, `hvPhi 1 t p s` is minimized on `[0, π / p]` at `t = π / p`. -/
theorem hvPhi_one_ge_pi_div_p_of_lt_two {t p s : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (ht1 : 0 ≤ t) (ht2 : t ≤ Real.pi / p) :
    hvPhi 1 (Real.pi / p) p s ≤ hvPhi 1 t p s := by
  have hp : 1 < p := by linarith
  have hpi_lt : Real.pi / p < Real.pi := div_lt_self Real.pi_pos hp
  have hanti : AntitoneOn (fun x ↦ hvPhi 1 x p s) (Set.Icc 0 (Real.pi / p)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / p))
      (hvPhi_continuous_right 1 p s (by linarith)).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_hvPhi_one hp hx.1.le
        (hx.2.trans hpi_lt)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_hvPhi_one hp hx.1.le (hx.2.trans hpi_lt)).deriv]
      have hg1 : g1Aux p x ≤ 0 :=
        (g1Aux_sign_of_lt_two hp1 hp2 hx.1 (hx.2.trans hpi_lt)).1 hx.2.le
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hg1
  exact hanti ⟨ht1, ht2⟩ ⟨div_nonneg Real.pi_pos.le (by linarith), le_rfl⟩ ht2

/-- For `2 < p < 4`, `hvPhi 1 t p s` is maximized on `[0, π / p]` at `t = π / p`. -/
theorem hvPhi_one_le_pi_div_p_of_gt_two {t p s : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (ht1 : 0 ≤ t) (ht2 : t ≤ Real.pi / p) :
    hvPhi 1 t p s ≤ hvPhi 1 (Real.pi / p) p s := by
  have hp : 1 < p := by linarith
  have hpi_lt : Real.pi / p < Real.pi := div_lt_self Real.pi_pos hp
  have hmono : MonotoneOn (fun x ↦ hvPhi 1 x p s) (Set.Icc 0 (Real.pi / p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / p))
      (hvPhi_continuous_right 1 p s (by linarith)).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_hvPhi_one hp hx.1.le
        (hx.2.trans hpi_lt)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_hvPhi_one hp hx.1.le (hx.2.trans hpi_lt)).deriv]
      have hg1 : 0 ≤ g1Aux p x :=
        (g1Aux_sign_of_gt_two hp1 hp2 hx.1 (hx.2.trans hpi_lt)).1 hx.2.le
      exact mul_nonneg (by linarith) hg1
  exact hmono ⟨ht1, ht2⟩ ⟨div_nonneg Real.pi_pos.le (by linarith), le_rfl⟩ ht2

/-! ### Boundary Curve `t = π / p` for `r ∈ [0, 1]` -/

private def c1Aux (p : ℝ) : ℝ := (1 + Real.cos (Real.pi / p))⁻¹

private def diffAux (p s r : ℝ) : ℝ :=
  (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) / (2 * (1 + Real.cos (Real.pi / p))) -
    ((1 + r ^ s) / 2) ^ (2 / s)

private def psiAux (s r : ℝ) : ℝ :=
  r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (2 / s - 1)

private def diffDerivAux (p s r : ℝ) : ℝ :=
  c1Aux p * r + c1Aux p * Real.cos (Real.pi / p) - psiAux s r

private def psiDerivAux (s r : ℝ) : ℝ :=
  (r ^ (s - 2) / 2) * ((1 + r ^ s) / 2) ^ (2 / s - 2) * (s - 1 + r ^ s)

private lemma one_add_cos_pi_div_p_pos {p : ℝ} (hp : 1 < p) :
    0 < 1 + Real.cos (Real.pi / p) := by
  have hcos : 1 + Real.cos (Real.pi / p) = 2 * Real.cos (Real.pi / (2 * p)) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi / (2 * p))
    have heq : 2 * (Real.pi / (2 * p)) = Real.pi / p := by ring
    rw [heq] at h
    linarith
  rw [hcos]
  have hc := cos_pi_div_two_mul_pos hp
  positivity

private lemma diffAux_one (p s : ℝ) (hp : 1 < p) : diffAux p s 1 = 0 := by
  have hden : 1 + Real.cos (Real.pi / p) ≠ 0 := (one_add_cos_pi_div_p_pos hp).ne'
  simp only [diffAux, one_pow, Real.one_rpow]
  rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.one_rpow]
  field_simp [hden]
  ring

private lemma diffDerivAux_one {p : ℝ} (s : ℝ) (hp : 1 < p) : diffDerivAux p s 1 = 0 := by
  have hden : 1 + Real.cos (Real.pi / p) ≠ 0 := (one_add_cos_pi_div_p_pos hp).ne'
  simp only [diffDerivAux, c1Aux, psiAux, Real.one_rpow, mul_one]
  rw [show ((1 + (1 : ℝ)) / 2) ^ (2 / s - 1) = 1 by norm_num]
  field_simp [hden]
  ring

private lemma psiDerivAux_one (s : ℝ) : psiDerivAux s 1 = s / 2 := by
  simp only [psiDerivAux, Real.one_rpow]
  norm_num
  ring

private lemma hasDerivAt_one_add_rpow_div_two {s r q : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x ^ s) / 2) ^ q)
      (q * ((1 + r ^ s) / 2) ^ (q - 1) * (s * r ^ (s - 1) / 2)) r := by
  have hbase : 0 < (1 + r ^ s) / 2 := by positivity
  have hdr : HasDerivAt (fun x : ℝ ↦ x ^ s) (1 * s * r ^ (s - 1)) r :=
    (hasDerivAt_id' r).rpow_const (Or.inl hr.ne')
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (1 + x ^ s) / 2) (s * r ^ (s - 1) / 2) r := by
    convert (hdr.const_add 1).div_const 2 using 1
    ring
  convert hd_pow.rpow_const (Or.inl hbase.ne') using 1
  ring

private lemma hasDerivAt_diffAux {p s r : ℝ} (hp : 1 < p) (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (diffAux p s) (diffDerivAux p s r) r := by
  have hden : 1 + Real.cos (Real.pi / p) ≠ 0 := (one_add_cos_pi_div_p_pos hp).ne'
  have hd1 : HasDerivAt
      (fun x ↦ (1 + x ^ 2 + 2 * x * Real.cos (Real.pi / p)) /
        (2 * (1 + Real.cos (Real.pi / p))))
      (c1Aux p * r + c1Aux p * Real.cos (Real.pi / p)) r := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * r ^ (2 - 1 : ℕ)) r :=
      hasDerivAt_pow 2 r
    have hpoly : HasDerivAt (fun x ↦ 1 + x ^ 2 + 2 * x * Real.cos (Real.pi / p))
        (2 * r + 2 * Real.cos (Real.pi / p)) r := by
      have hm : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.cos (Real.pi / p))
          (2 * 1 * Real.cos (Real.pi / p)) r :=
        ((hasDerivAt_id' r).const_mul 2).mul_const (Real.cos (Real.pi / p))
      convert (hsq.const_add 1).fun_add hm using 1
      norm_num
    convert hpoly.div_const (2 * (1 + Real.cos (Real.pi / p))) using 1
    simp only [c1Aux]
    field_simp [hden]
  have hd2 := hasDerivAt_one_add_rpow_div_two (s := s) (q := 2 / s) hr
  change HasDerivAt (fun x ↦ diffAux p s x) (diffDerivAux p s r) r
  simp only [diffAux]
  convert hd1.fun_sub hd2 using 1
  simp only [diffDerivAux, psiAux]
  field_simp [hs.ne']

private lemma hasDerivAt_psiAux {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (psiAux s) (psiDerivAux s r) r := by
  have hbase : 0 < (1 + r ^ s) / 2 := by positivity
  have hd_r : HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) (1 * (s - 1) * r ^ (s - 1 - 1)) r :=
    (hasDerivAt_id' r).rpow_const (Or.inl hr.ne')
  have hd_b := hasDerivAt_one_add_rpow_div_two (s := s) (q := 2 / s - 1) hr
  change HasDerivAt (fun x ↦ psiAux s x) (psiDerivAux s r) r
  simp only [psiAux]
  convert hd_r.fun_mul hd_b using 1
  have hr1 : r ^ (s - 1 - 1) = r ^ (s - 2) := by ring_nf
  have hr2 : r ^ (s - 1) * r ^ (s - 1) = r ^ (s - 2) * r ^ s := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; ring
  have hb1 : ((1 + r ^ s) / 2) ^ (2 / s - 1) =
      ((1 + r ^ s) / 2) ^ (2 / s - 2) * ((1 + r ^ s) / 2) := by
    calc
      ((1 + r ^ s) / 2) ^ (2 / s - 1)
          = ((1 + r ^ s) / 2) ^ (2 / s - 2 + 1) := by ring_nf
      _ = ((1 + r ^ s) / 2) ^ (2 / s - 2) * ((1 + r ^ s) / 2) ^ (1 : ℝ) :=
          Real.rpow_add hbase (2 / s - 2) 1
      _ = ((1 + r ^ s) / 2) ^ (2 / s - 2) * ((1 + r ^ s) / 2) := by rw [Real.rpow_one]
  have hb2 : ((1 + r ^ s) / 2) ^ (2 / s - 1 - 1) = ((1 + r ^ s) / 2) ^ (2 / s - 2) := by ring_nf
  simp only [psiDerivAux]
  rw [hr1, hb1, hb2]
  calc
    (r ^ (s - 2) / 2) * ((1 + r ^ s) / 2) ^ (2 / s - 2) * (s - 1 + r ^ s)
        = (s - 1) * r ^ (s - 2) * (((1 + r ^ s) / 2) ^ (2 / s - 2) * ((1 + r ^ s) / 2)) +
          (2 / s - 1) * (r ^ (s - 2) * r ^ s) *
            ((1 + r ^ s) / 2) ^ (2 / s - 2) * (s / 2) := by
            field_simp [hs.ne']; ring
    _ = (s - 1) * r ^ (s - 2) * (((1 + r ^ s) / 2) ^ (2 / s - 2) * ((1 + r ^ s) / 2)) +
          (r ^ (s - 1) * r ^ (s - 1)) *
            ((2 / s - 1) * ((1 + r ^ s) / 2) ^ (2 / s - 2) * (s / 2)) := by
            rw [hr2]; ring
    _ = 1 * (s - 1) * r ^ (s - 2) * (((1 + r ^ s) / 2) ^ (2 / s - 2) * ((1 + r ^ s) / 2)) +
          r ^ (s - 1) *
            ((2 / s - 1) * ((1 + r ^ s) / 2) ^ (2 / s - 2) * (s * r ^ (s - 1) / 2)) := by ring

private lemma hasDerivAt_psiDerivAux {s r : ℝ} (hs : 1 < s) (hr : 0 < r) :
    HasDerivAt (psiDerivAux s)
      (psiDerivAux s r * ((s - 2) * (s - 1) * (1 - r ^ s) /
        (r * (1 + r ^ s) * (s - 1 + r ^ s)))) r := by
  have hbase : 0 < (1 + r ^ s) / 2 := by positivity
  have hlin : 0 < s - 1 + r ^ s := by linarith [Real.rpow_pos_of_pos hr s]
  have hd_A : HasDerivAt (fun x : ℝ ↦ x ^ (s - 2) / 2)
      (1 * (s - 2) * r ^ (s - 2 - 1) / 2) r :=
    ((hasDerivAt_id' r).rpow_const (Or.inl hr.ne')).div_const 2
  have hd_B := hasDerivAt_one_add_rpow_div_two (s := s) (q := 2 / s - 2) hr
  have hd_C : HasDerivAt (fun x ↦ s - 1 + x ^ s) (1 * s * r ^ (s - 1)) r :=
    ((hasDerivAt_id' r).rpow_const (Or.inl hr.ne')).const_add (s - 1)
  change HasDerivAt (fun x ↦ psiDerivAux s x) _ r
  simp only [psiDerivAux]
  convert (hd_A.fun_mul hd_B).fun_mul hd_C using 1
  have hr_sub : r ^ (s - 2 - 1) = r ^ (s - 2) / r := by
    rw [show s - 2 - 1 = (s - 2) - 1 by ring, Real.rpow_sub hr, Real.rpow_one]
  have hr_mul : r ^ (s - 1) * r = r ^ s := by
    calc
      r ^ (s - 1) * r = r ^ (s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (s - 1 + 1) := (Real.rpow_add hr _ _).symm
      _ = r ^ s := by ring_nf
  have hr_s1 : r ^ (s - 1) = r ^ s / r := by
    rw [← hr_mul, mul_div_cancel_right₀ _ hr.ne']
  have hb_sub : ((1 + r ^ s) / 2) ^ (2 / s - 2 - 1) =
      ((1 + r ^ s) / 2) ^ (2 / s - 2) / ((1 + r ^ s) / 2) := by
    rw [show 2 / s - 2 - 1 = (2 / s - 2) - 1 by ring, Real.rpow_sub hbase, Real.rpow_one]
  rw [hr_sub, hr_s1, hb_sub]
  have hs0 : s ≠ 0 := by linarith
  have h1r : 1 + r ^ s ≠ 0 := by positivity
  field_simp [hs0, hr.ne', h1r, hlin.ne']
  ring

private lemma trigLineAux_strictMonoOn :
    StrictMonoOn (fun u ↦ 1 - 2 * u / Real.pi - Real.cos u)
      (Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (Real.pi / 4) (3 * Real.pi / 4)) ?_ ?_
  · exact ((continuous_const.sub ((continuous_const.mul continuous_id).div_const Real.pi)).sub
      Real.continuous_cos).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have h1 : HasDerivAt (fun x ↦ 1 - 2 * x / Real.pi) (-2 / Real.pi) u := by
      convert (((hasDerivAt_id' u).const_mul (2 : ℝ)).div_const Real.pi).const_sub (1 : ℝ) using 1
      ring
    have hd : HasDerivAt (fun x ↦ 1 - 2 * x / Real.pi - Real.cos x)
        (Real.sin u - 2 / Real.pi) u := by
      convert h1.fun_sub (Real.hasDerivAt_cos u) using 1
      ring
    rw [hd.deriv]
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin u := by
      rw [← Real.sin_pi_div_four]
      rcases le_total u (Real.pi / 2) with hle | hge
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hle hu.1.le
      · rw [← Real.sin_pi_sub u]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith) (by linarith [hu.2])
    have hsqrt : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcmp : 2 / Real.pi < Real.sqrt 2 / 2 := by
      rw [div_lt_div_iff₀ Real.pi_pos zero_lt_two]
      nlinarith
    linarith

private lemma c1Aux_gt_half_s_of_lt_two {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2) :
    rieszConjExp p / 2 < c1Aux p := by
  have hu1 : Real.pi / 2 < Real.pi / p :=
    div_lt_div_of_pos_left Real.pi_pos (by linarith) hp2
  have hu2 : Real.pi / p < 3 * Real.pi / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hf_half : (1 - 2 * (Real.pi / 2) / Real.pi - Real.cos (Real.pi / 2)) = 0 := by
    rw [Real.cos_pi_div_two]
    field_simp [Real.pi_pos.ne']
    ring
  have hf_pos : 0 < 1 - 2 * (Real.pi / p) / Real.pi - Real.cos (Real.pi / p) := by
    rw [← hf_half]
    exact trigLineAux_strictMonoOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hu2.le⟩ hu1
  have hcos_lt : 1 + Real.cos (Real.pi / p) < 2 / rieszConjExp p := by
    have hdiv : 2 * (Real.pi / p) / Real.pi = 2 / p := by
      field_simp [Real.pi_pos.ne']
    rw [hdiv] at hf_pos
    simp only [rieszConjExp_apply]
    have hp1_pos : 0 < p - 1 := by linarith
    have hp0 : p ≠ 0 := by linarith
    have heq : 2 / (p / (p - 1)) = 2 - 2 / p := by field_simp [hp0, hp1_pos.ne']
    linarith
  have hs_pos : 0 < rieszConjExp p := by
    simp only [rieszConjExp_apply]
    exact div_pos (by linarith) (by linarith)
  have h1c : 0 < 1 + Real.cos (Real.pi / p) := one_add_cos_pi_div_p_pos (by linarith)
  simp only [c1Aux, inv_eq_one_div]
  rw [div_lt_div_iff₀ zero_lt_two h1c]
  have hmul := (lt_div_iff₀ hs_pos).mp hcos_lt
  linarith

private lemma c1Aux_lt_half_s_of_gt_two {p : ℝ} (hp1 : 2 < p) (hp2 : p < 4) :
    c1Aux p < rieszConjExp p / 2 := by
  have hu1 : Real.pi / 4 < Real.pi / p := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [Real.pi_pos]
  have hu2 : Real.pi / p < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two hp1
  have hf_half : (1 - 2 * (Real.pi / 2) / Real.pi - Real.cos (Real.pi / 2)) = 0 := by
    rw [Real.cos_pi_div_two]
    field_simp [Real.pi_pos.ne']
    ring
  have hf_neg : 1 - 2 * (Real.pi / p) / Real.pi - Real.cos (Real.pi / p) < 0 := by
    rw [← hf_half]
    exact trigLineAux_strictMonoOn
      ⟨hu1.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu2
  have hcos_gt : 2 / rieszConjExp p < 1 + Real.cos (Real.pi / p) := by
    have hdiv : 2 * (Real.pi / p) / Real.pi = 2 / p := by
      field_simp [Real.pi_pos.ne']
    rw [hdiv] at hf_neg
    simp only [rieszConjExp_apply]
    have hp1_pos : 0 < p - 1 := by linarith
    have hp0 : p ≠ 0 := by linarith
    have heq : 2 / (p / (p - 1)) = 2 - 2 / p := by field_simp [hp0, hp1_pos.ne']
    linarith
  have hs_pos : 0 < rieszConjExp p := by
    simp only [rieszConjExp_apply]
    exact div_pos (by linarith) (by linarith)
  have h1c : 0 < 1 + Real.cos (Real.pi / p) := one_add_cos_pi_div_p_pos (by linarith)
  simp only [c1Aux, inv_eq_one_div]
  rw [div_lt_div_iff₀ h1c zero_lt_two]
  have hmul := (div_lt_iff₀ hs_pos).mp hcos_gt
  linarith

private lemma hasDerivAt_diffDerivAux {p s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (diffDerivAux p s) (c1Aux p - psiDerivAux s r) r := by
  have hd1 : HasDerivAt (fun y ↦ c1Aux p * y + c1Aux p * Real.cos (Real.pi / p)) (c1Aux p) r := by
    convert (((hasDerivAt_id' r).const_mul (c1Aux p)).add_const
      (c1Aux p * Real.cos (Real.pi / p))) using 1
    ring
  exact hd1.fun_sub (hasDerivAt_psiAux hs hr)

private lemma diffAux_continuousOn {p s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (diffAux p s) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦
      (1 + x ^ 2 + 2 * x * Real.cos (Real.pi / p)) / (2 * (1 + Real.cos (Real.pi / p))))
      (Set.Icc 0 1) :=
    ((continuous_const.add (continuous_id.pow 2) |>.add
      (continuous_const.mul continuous_id |>.mul continuous_const)).div_const _).continuousOn
  have h2 : ContinuousOn (fun x : ℝ ↦ ((1 + x ^ s) / 2) ^ (2 / s)) (Set.Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (div_nonneg zero_le_two hs))
    exact (continuousOn_const.add
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs)).div_const 2
  exact h1.sub h2

private lemma psiDerivAux_pos {s x : ℝ} (hs : 1 < s) (hx : 0 < x) : 0 < psiDerivAux s x := by
  simp only [psiDerivAux]
  have hxpow : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have hx2 : 0 < x ^ (s - 2) / 2 := div_pos (Real.rpow_pos_of_pos hx _) zero_lt_two
  have hxb : 0 < ((1 + x ^ s) / 2) ^ (2 / s - 2) := Real.rpow_pos_of_pos (by positivity) _
  have hxl : 0 < s - 1 + x ^ s := by linarith
  positivity

private lemma hvPhi_pi_div_p_eq {p s r : ℝ} (hp : 1 < p) (hs : 0 < s) (hr : 0 ≤ r) :
    hvPhi r (Real.pi / p) p s =
      ((1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) /
        (2 * (1 + Real.cos (Real.pi / p)))) ^ (p / 2) -
      (((1 + r ^ s) / 2) ^ (2 / s)) ^ (p / 2) := by
  have hp0 : p ≠ 0 := by linarith
  have htp : (Real.pi / p) * p / 2 = Real.pi / 2 := by field_simp [hp0]
  have hc_pos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp
  have h1c_pos : 0 < 2 * (1 + Real.cos (Real.pi / p)) :=
    mul_pos zero_lt_two (one_add_cos_pi_div_p_pos hp)
  have hden_eq : 2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p =
      (2 * (1 + Real.cos (Real.pi / p))) ^ (p / 2) := by
    have hcos : 2 * (1 + Real.cos (Real.pi / p)) = (2 * Real.cos (Real.pi / (2 * p))) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi / (2 * p))
      have heq : 2 * (Real.pi / (2 * p)) = Real.pi / p := by ring
      rw [heq] at h
      linarith
    rw [hcos, ← Real.rpow_natCast (2 * Real.cos (Real.pi / (2 * p))) 2,
      ← Real.rpow_mul (by positivity), ← Real.mul_rpow zero_le_two hc_pos.le]
    congr 1
    ring
  have hQ_nonneg : 0 ≤ 1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p) := by
    rw [quad_eq_sq_add_four_mul_cos_sq]
    positivity
  have hpow_lhs : (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ (p / 2) /
      (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) =
      ((1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) /
        (2 * (1 + Real.cos (Real.pi / p)))) ^ (p / 2) := by
    rw [hden_eq, Real.div_rpow hQ_nonneg h1c_pos.le]
  have hpow_rhs : (((1 + r ^ s) / 2) ^ (2 / s)) ^ (p / 2) = ((1 + r ^ s) / 2) ^ (p / s) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hs.ne']
  simp only [hvPhi_apply, htp, Real.cos_pi_div_two, mul_zero, sub_zero, hpow_lhs, hpow_rhs]
  ring

private lemma mem_interior_Ioc_to_Ioo {x : ℝ} (hx : x ∈ interior (Set.Ioc (0 : ℝ) 1)) :
    x ∈ Set.Ioo (0 : ℝ) 1 :=
  interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx

/-- For `4 / 3 < p < 2`, `hvPhi r (π / p) p (rieszConjExp p)` is nonnegative on `[0, 1]`. -/
theorem hvPhi_pi_div_p_nonneg_of_lt_two {p r : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hvPhi r (Real.pi / p) p (rieszConjExp p) := by
  have hr0 : 0 ≤ r := hr.1
  set s := rieszConjExp p
  have hp : 1 < p := by linarith
  have hs2 : 2 < s ∧ s < 4 := rieszConjExp_mem_Ioo_two_four hp1 hp2
  have hs_pos : 0 < s := by linarith
  have hc1 : s / 2 < c1Aux p := c1Aux_gt_half_s_of_lt_two hp1 hp2
  have hpsi_mono : MonotoneOn (psiDerivAux s) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_psiDerivAux (by linarith) hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_psiDerivAux (by linarith)
        (mem_interior_Ioc_to_Ioo hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := mem_interior_Ioc_to_Ioo hx
    rw [(hasDerivAt_psiDerivAux (by linarith) hx'.1).deriv]
    have hxs : x ^ s ≤ 1 := Real.rpow_le_one hx'.1.le hx'.2.le hs_pos.le
    have hfac : 0 ≤ (s - 2) * (s - 1) * (1 - x ^ s) /
        (x * (1 + x ^ s) * (s - 1 + x ^ s)) := by
      have h1 : 0 ≤ (s - 2) * (s - 1) * (1 - x ^ s) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h2 : 0 < x * (1 + x ^ s) * (s - 1 + x ^ s) := by
        have := Real.rpow_pos_of_pos hx'.1 s
        exact mul_pos (mul_pos hx'.1 (by positivity)) (by linarith)
      exact div_nonneg h1 h2.le
    exact mul_nonneg (psiDerivAux_pos (by linarith) hx'.1).le hfac
  have hderiv_mono : MonotoneOn (diffDerivAux p s) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_diffDerivAux hs_pos hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_diffDerivAux hs_pos
        (mem_interior_Ioc_to_Ioo hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := mem_interior_Ioc_to_Ioo hx
    rw [(hasDerivAt_diffDerivAux hs_pos hx'.1).deriv]
    have hle : psiDerivAux s x ≤ psiDerivAux s 1 :=
      hpsi_mono ⟨hx'.1, hx'.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx'.2.le
    rw [psiDerivAux_one] at hle
    linarith
  have hdiff_anti : AntitoneOn (diffAux p s) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (diffAux_continuousOn hs_pos.le) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_diffAux hp hs_pos hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_diffAux hp hs_pos hx.1).deriv]
      have hle : diffDerivAux p s x ≤ diffDerivAux p s 1 :=
        hderiv_mono ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2.le
      rw [diffDerivAux_one s hp] at hle
      exact hle
  have hdiff_nonneg : 0 ≤ diffAux p s r := by
    have h := hdiff_anti hr ⟨zero_le_one, le_rfl⟩ hr.2
    rwa [diffAux_one p s hp] at h
  rw [hvPhi_pi_div_p_eq hp hs_pos hr0]
  have hbase : (((1 + r ^ s) / 2) ^ (2 / s)) ^ (p / 2) ≤
      ((1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) /
        (2 * (1 + Real.cos (Real.pi / p)))) ^ (p / 2) := by
    refine Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ?_ (by positivity)
    simpa [diffAux] using hdiff_nonneg
  linarith

/-- For `2 < p < 4`, `hvPhi r (π / p) p (rieszConjExp p)` is nonpositive on `[0, 1]`. -/
theorem hvPhi_pi_div_p_nonpos_of_gt_two {p r : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : hvPhi r (Real.pi / p) p (rieszConjExp p) ≤ 0 := by
  have hr0 : 0 ≤ r := hr.1
  set s := rieszConjExp p
  have hp : 1 < p := by linarith
  have hs2 : 4 / 3 < s ∧ s < 2 := rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2
  have hs_pos : 0 < s := by linarith
  have hc1 : c1Aux p < s / 2 := c1Aux_lt_half_s_of_gt_two hp1 hp2
  have hpsi_anti : AntitoneOn (psiDerivAux s) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_psiDerivAux (by linarith) hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_psiDerivAux (by linarith)
        (mem_interior_Ioc_to_Ioo hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := mem_interior_Ioc_to_Ioo hx
    rw [(hasDerivAt_psiDerivAux (by linarith) hx'.1).deriv]
    have hxs : x ^ s ≤ 1 := Real.rpow_le_one hx'.1.le hx'.2.le hs_pos.le
    have hfac : (s - 2) * (s - 1) * (1 - x ^ s) /
        (x * (1 + x ^ s) * (s - 1 + x ^ s)) ≤ 0 := by
      have h1 : (s - 2) * (s - 1) * (1 - x ^ s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
      have h2 : 0 < x * (1 + x ^ s) * (s - 1 + x ^ s) := by
        have := Real.rpow_pos_of_pos hx'.1 s
        exact mul_pos (mul_pos hx'.1 (by positivity)) (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg h1 h2.le
    exact mul_nonpos_of_nonneg_of_nonpos (psiDerivAux_pos (by linarith) hx'.1).le hfac
  have hderiv_anti : AntitoneOn (diffDerivAux p s) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (hasDerivAt_diffDerivAux hs_pos hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_diffDerivAux hs_pos
        (mem_interior_Ioc_to_Ioo hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := mem_interior_Ioc_to_Ioo hx
    rw [(hasDerivAt_diffDerivAux hs_pos hx'.1).deriv]
    have hge : psiDerivAux s 1 ≤ psiDerivAux s x :=
      hpsi_anti ⟨hx'.1, hx'.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx'.2.le
    rw [psiDerivAux_one] at hge
    linarith
  have hdiff_mono : MonotoneOn (diffAux p s) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (diffAux_continuousOn hs_pos.le) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_diffAux hp hs_pos hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_diffAux hp hs_pos hx.1).deriv]
      have hge : diffDerivAux p s 1 ≤ diffDerivAux p s x :=
        hderiv_anti ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2.le
      rw [diffDerivAux_one s hp] at hge
      exact hge
  have hdiff_nonpos : diffAux p s r ≤ 0 := by
    have h := hdiff_mono hr ⟨zero_le_one, le_rfl⟩ hr.2
    rwa [diffAux_one p s hp] at h
  rw [hvPhi_pi_div_p_eq hp hs_pos hr0]
  have hQ_nonneg : 0 ≤ (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) /
      (2 * (1 + Real.cos (Real.pi / p))) := by
    have h1c := mul_pos zero_lt_two (one_add_cos_pi_div_p_pos hp)
    have hQ : 0 ≤ 1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p) := by
      rw [quad_eq_sq_add_four_mul_cos_sq]
      positivity
    exact div_nonneg hQ h1c.le
  have hbase : ((1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) /
        (2 * (1 + Real.cos (Real.pi / p)))) ^ (p / 2) ≤
      (((1 + r ^ s) / 2) ^ (2 / s)) ^ (p / 2) := by
    refine Real.rpow_le_rpow hQ_nonneg ?_ (by positivity)
    simpa [diffAux] using hdiff_nonpos
  linarith

end Papers.arxiv_2408_17093

end
