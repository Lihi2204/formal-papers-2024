module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.Domains

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.JordanCurve.Interval

/-!
# `D`-Star-Shapedness of Model Tricomi Domains and `tricomiDomain4` (`arXiv:2411.03970v1`)

Proves explicit open-set and closure characterizations of `tricomiDomain4` (`Ω₄`) and establishes
`D`-star-shapedness (`MixedTypePDE.IsDStarShaped`) for `tricomiDomain4` and the concrete
polynomial model domains `modelTricomiDomain1`, `modelTricomiDomain2`, and `modelTricomiDomain3`
from `arXiv:2411.03970v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti
open scoped Topology

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma rpow_div_cancel {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a ^ (b / c)) ^ (c / b) = a := by
  rw [← Real.rpow_mul ha, show (b / c) * (c / b) = 1 by field_simp [hb, hc], Real.rpow_one]

private lemma rpow_inv_nat_cancel {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    (q ^ ((1 : ℝ) / ((m : ℝ) + 2))) ^ (m + 2) = q := by
  rw [← Real.rpow_natCast _ (m + 2)]
  simpa using rpow_div_cancel hq one_ne_zero (by positivity : ((m : ℝ) + 2) ≠ 0)

private lemma eq_filledHull_sdiff_of_hlens {a b : ℝ} (hab : a < b) {fLo fHi : ℝ → ℝ}
    (hfLo : Continuous fLo) (hfHi : Continuous fHi) (hfa : fLo a = fHi a) (hfb : fLo b = fHi b)
    (hstrict : ∀ y ∈ Ioo a b, fLo y < fHi y) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 3))
    (hclosed : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3)) (himg : γ '' uIcc 0 3 =
      {z : ℂ | a ≤ z.im ∧ z.im ≤ b ∧ (z.re = fLo z.im ∨ z.re = fHi z.im)}) :
    filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3) =
      {z : ℂ | a < z.im ∧ z.im < b ∧ fLo z.im < z.re ∧ z.re < fHi z.im} ∧
    closure (filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3)) =
      {z : ℂ | a ≤ z.im ∧ z.im ≤ b ∧ fLo z.im ≤ z.re ∧ z.re ≤ fHi z.im} := by
  let U : Set ℂ := {z : ℂ | a < z.im ∧ z.im < b ∧ fLo z.im < z.re ∧ z.re < fHi z.im}
  let K : Set ℂ := {z : ℂ | a ≤ z.im ∧ z.im ≤ b ∧ fLo z.im ≤ z.re ∧ z.re ≤ fHi z.im}
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt (hfLo.comp Complex.continuous_im) Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re (hfHi.comp Complex.continuous_im))))
  have hKc : IsClosed K := (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter
      ((isClosed_le (hfLo.comp Complex.continuous_im) Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re (hfHi.comp Complex.continuous_im))))
  have hUb : Bornology.IsBounded U := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image hfLo).isBounded.exists_norm_le
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image hfHi).isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max M₁ M₂ + max |a| |b|, fun z hz ↦ ?_⟩
    have him : z.im ∈ Icc a b := ⟨hz.1.le, hz.2.1.le⟩
    have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hM₁ (fLo z.im) ⟨z.im, him, rfl⟩)
    have h2 := abs_le.mp (by simpa [Real.norm_eq_abs] using hM₂ (fHi z.im) ⟨z.im, him, rfl⟩)
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (abs_le.mpr
      ⟨by linarith [h1.1, le_max_left M₁ M₂, hz.2.2.1],
       by linarith [h2.2, le_max_right M₁ M₂, hz.2.2.2]⟩)
      (abs_le.mpr ⟨by linarith [le_max_left (|a|) (|b|), neg_le_abs a, hz.1],
        by linarith [le_max_right (|a|) (|b|), le_abs_self b, hz.2.1]⟩))
  have hcl : closure U = K := by
    refine Subset.antisymm (hKc.closure_subset_iff.mpr fun z hz ↦
        ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩) fun z hz ↦ ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    have hne : NeBot (𝓝[Ioo a b] z.im) :=
      mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hab.ne).symm ▸ ⟨hz.1, hz.2.1⟩)
    have h1 : ∀ᶠ y in 𝓝[Ioo a b] z.im, y ∈ Metric.ball z.im (ε / 3) :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Metric.ball_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ y in 𝓝[Ioo a b] z.im, fLo y ∈ Iio (z.re + ε / 3) :=
      (hfLo.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by linarith [hz.2.2.1]))
    have h3 : ∀ᶠ y in 𝓝[Ioo a b] z.im, fHi y ∈ Ioi (z.re - ε / 3) :=
      (hfHi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by linarith [hz.2.2.2]))
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := (eventually_mem_nhdsWithin.and (h1.and (h2.and h3))).exists
    let lo := max (fLo y) (z.re - ε / 3); let hi := min (fHi y) (z.re + ε / 3)
    have hlt : lo < hi := max_lt_iff.mpr ⟨lt_min (hstrict y hy) hy2, lt_min hy3 (by linarith)⟩
    let x := (lo + hi) / 2
    refine ⟨⟨x, y⟩, ⟨hy.1, hy.2, (le_max_left _ (z.re - ε / 3)).trans_lt (by dsimp [x]; linarith),
      (by dsimp [x]; linarith : x < hi).trans_le (min_le_left _ (z.re + ε / 3))⟩, ?_⟩
    rw [dist_eq_norm]; refine (Complex.norm_le_abs_re_add_abs_im (z - ⟨x, y⟩)).trans_lt ?_
    have hre : |(z - ⟨x, y⟩).re| < ε / 3 := by
      rw [sub_re]; exact abs_lt.mpr
        ⟨by have := min_le_right (fHi y) (z.re + ε / 3); dsimp [x, hi]; linarith,
         by have := le_max_right (fLo y) (z.re - ε / 3); dsimp [x, lo]; linarith⟩
    have him : |(z - ⟨x, y⟩).im| < ε / 3 := by
      rw [sub_im, ← Real.dist_eq, dist_comm]; exact Metric.mem_ball.mp hy1
    linarith
  have hfr : frontier U = γ '' uIcc 0 3 := by
    rw [hUo.frontier_eq, hcl, himg]; ext z; constructor
    · rintro ⟨hzK, hnot⟩; refine ⟨hzK.1, hzK.2.1, ?_⟩
      rcases hzK.1.eq_or_lt with h1 | h1; · left; linarith [hfa, hzK.2.2.1, hzK.2.2.2, h1 ▸ hfa]
      rcases hzK.2.1.eq_or_lt with h2 | h2; · left; linarith [hfb, hzK.2.2.1, hzK.2.2.2, h2 ▸ hfb]
      rcases le_or_gt z.re (fLo z.im) with _ | hgt
      · left; linarith [hzK.2.2.1]
      · right; linarith [not_lt.mp fun h ↦ hnot ⟨h1, h2, hgt, h⟩, hzK.2.2.2]
    · rintro ⟨ha, hb, hside⟩
      have hle : fLo z.im ≤ fHi z.im := by
        rcases ha.eq_or_lt with h1 | h1; · rw [← h1, hfa]
        rcases hb.eq_or_lt with h2 | h2; · rw [h2, hfb]
        exact (hstrict z.im ⟨h1, h2⟩).le
      refine ⟨⟨ha, hb, by rcases hside with h | h <;> linarith,
          by rcases hside with h | h <;> linarith⟩,
        fun hzU ↦ by rcases hside with h | h <;> linarith [hzU.2.2.1, hzU.2.2.2]⟩
  have hJ : IsJordanCurve (frontier U) := by
    rw [hfr, uIcc_of_le (by norm_num)]; exact isJordanCurve_image_Icc (by norm_num) hγ hclosed hinj
  have heq := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hUo hUb
  rw [hfr] at heq; exact ⟨heq.symm, by rw [← heq, hcl]⟩

private noncomputable def rightCurve3 (m₁ m₂ : ℕ) (y₀ y : ℝ) : ℝ :=
  (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2) * min ((-y) ^ (((m₁ : ℝ) + 2) / 2))
    ((-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) - (-y) ^ (((m₁ : ℝ) + 2) / 2))) ^ ((2 : ℝ) / ((m₂ : ℝ) + 2))

private lemma continuous_rightCurve3 (m₁ m₂ : ℕ) (y₀ : ℝ) : Continuous (rightCurve3 m₁ m₂ y₀) :=
  let hr : Continuous (fun y : ℝ ↦ (-y) ^ (((m₁ : ℝ) + 2) / 2)) :=
    continuous_neg.rpow_const fun _ ↦ Or.inr (by positivity)
  ((continuous_const.mul (hr.min (continuous_const.sub hr))).rpow_const
    fun _ ↦ Or.inr (by positivity))

private lemma r3_base_nonneg {m₁ m₂ : ℕ} {y₀ y : ℝ} (hy : y ∈ Icc (2 * y₀) 0) :
    0 ≤ ((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2) * min ((-y) ^ (((m₁ : ℝ) + 2) / 2))
      ((-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) - (-y) ^ (((m₁ : ℝ) + 2) / 2)) :=
  mul_nonneg (by positivity) (le_min (Real.rpow_nonneg (by linarith [hy.2]) _) (sub_nonneg.mpr
    (Real.rpow_le_rpow (by linarith [hy.2]) (by linarith [hy.1]) (by positivity))))

private lemma rightCurve3_endpoints {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) :
    rightCurve3 m₁ m₂ y₀ (2 * y₀) = 0 ∧ rightCurve3 m₁ m₂ y₀ 0 = 0 := by
  have hpos : 0 ≤ (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := Real.rpow_nonneg (by linarith) _
  exact ⟨by rw [rightCurve3, show -(2 * y₀) = -2 * y₀ by ring, sub_self, min_eq_right hpos,
      mul_zero, Real.zero_rpow (by positivity)],
    by rw [rightCurve3, neg_zero, Real.zero_rpow (by positivity), sub_zero, min_eq_left hpos,
      mul_zero, Real.zero_rpow (by positivity)]⟩

private lemma rightCurve3_pos_of_mem_Ioo {m₁ m₂ : ℕ} {y₀ y : ℝ} (hy : y ∈ Ioo (2 * y₀) 0) :
    0 < rightCurve3 m₁ m₂ y₀ y :=
  Real.rpow_pos_of_pos (mul_pos (by positivity) (lt_min (Real.rpow_pos_of_pos
    (by linarith [hy.2]) _) (sub_pos.mpr (Real.rpow_lt_rpow (by linarith [hy.2])
      (by linarith [hy.1]) (by positivity))))) _

private lemma r3_coeff_mul (m₁ m₂ : ℕ) :
    (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) = 1 := by
  field_simp [(by positivity : (m₁ : ℝ) + 2 ≠ 0), (by positivity : (m₂ : ℝ) + 2 ≠ 0)]

private lemma rightCurve3_le_iff {m₁ m₂ : ℕ} {y₀ y x : ℝ} (hy : y ∈ Icc (2 * y₀) 0) (hx : 0 ≤ x) :
    x ≤ rightCurve3 m₁ m₂ y₀ y ↔
      ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * x ^ (((m₂ : ℝ) + 2) / 2) ≤
        (-y) ^ (((m₁ : ℝ) + 2) / 2) ∧
      (-y) ^ (((m₁ : ℝ) + 2) / 2) + ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) *
          x ^ (((m₂ : ℝ) + 2) / 2) ≤ (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
  have hnn : 0 ≤ rightCurve3 m₁ m₂ y₀ y := Real.rpow_nonneg (r3_base_nonneg hy) _
  rw [← Real.rpow_le_rpow_iff hx hnn (by positivity : (0 : ℝ) < ((m₂ : ℝ) + 2) / 2), rightCurve3,
    rpow_div_cancel (r3_base_nonneg hy) (by positivity) (by positivity), ← mul_le_mul_iff_right₀
    (by positivity : (0 : ℝ) < ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)), ← mul_assoc, r3_coeff_mul,
    one_mul, le_min_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩⟩

private lemma rightCurve3_lt_iff {m₁ m₂ : ℕ} {y₀ y x : ℝ} (hy : y ∈ Ioo (2 * y₀) 0) (hx : 0 ≤ x) :
    x < rightCurve3 m₁ m₂ y₀ y ↔
      ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * x ^ (((m₂ : ℝ) + 2) / 2) <
        (-y) ^ (((m₁ : ℝ) + 2) / 2) ∧
      (-y) ^ (((m₁ : ℝ) + 2) / 2) + ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) *
          x ^ (((m₂ : ℝ) + 2) / 2) < (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
  rw [← Real.rpow_lt_rpow_iff hx (rightCurve3_pos_of_mem_Ioo hy).le
      (by positivity : (0 : ℝ) < ((m₂ : ℝ) + 2) / 2), rightCurve3, rpow_div_cancel (r3_base_nonneg
      ⟨hy.1.le, hy.2.le⟩) (by positivity) (by positivity), ← mul_lt_mul_iff_right₀
      (by positivity : (0 : ℝ) < ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)), ← mul_assoc, r3_coeff_mul,
    one_mul, lt_min_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩⟩

private lemma rightCurve3_eq_of_mem {m₁ m₂ : ℕ} {y₀ : ℝ} {z : ℂ} (hx : 0 ≤ z.re)
    (heq : ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * z.re ^ (((m₂ : ℝ) + 2) / 2) =
      min ((-z.im) ^ (((m₁ : ℝ) + 2) / 2))
        ((-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) - (-z.im) ^ (((m₁ : ℝ) + 2) / 2))) :
    z.re = rightCurve3 m₁ m₂ y₀ z.im := by
  rw [rightCurve3, ← heq, ← mul_assoc, mul_comm (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)),
    r3_coeff_mul, one_mul, rpow_div_cancel hx (by positivity) (by positivity)]

private lemma rightCurve3_union_eq (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    paramAC3 m₁ m₂ y₀ '' Icc 0 1 ∪ paramBC3 m₁ m₂ y₀ '' Icc 0 1 =
      {z : ℂ | 2 * y₀ ≤ z.im ∧ z.im ≤ 0 ∧ z.re = rightCurve3 m₁ m₂ y₀ z.im} := by
  have hm1 : (m₁ : ℝ) + 2 ≠ 0 := by positivity
  have hm2 : (m₂ : ℝ) + 2 ≠ 0 := by positivity
  have hy2_pos : 0 < -2 * y₀ := by linarith
  have hxc_pow : (vertexC3X m₁ m₂ y₀) ^ (((m₂ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) * (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
    rw [vertexC3X_def, rpow_div_cancel (by positivity) (by positivity) (by positivity)]
  have hhalf : ∀ x : ℝ, 0 ≤ x → x ≤ vertexC3X m₁ m₂ y₀ → ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) *
      x ^ (((m₂ : ℝ) + 2) / 2) ≤ (1 / 2 : ℝ) * (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := fun x h0 h1 ↦
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h1 (by positivity)) (by positivity)).trans_eq
      (by rw [hxc_pow]; field_simp [hm1, hm2])
  have hAC : ∀ s ∈ Icc (0 : ℝ) 1, 2 * y₀ ≤ (paramAC3 m₁ m₂ y₀ s).im ∧
      (paramAC3 m₁ m₂ y₀ s).im ≤ 0 ∧
      (paramAC3 m₁ m₂ y₀ s).re = rightCurve3 m₁ m₂ y₀ (paramAC3 m₁ m₂ y₀ s).im := fun s hs ↦ by
    rcases arcAC3_def m₁ m₂ y₀ ▸ paramAC3_mem_arcAC3 (m₁ := m₁) (m₂ := m₂) hy₀ hs.1 hs.2 with
      ⟨hx0, hx1, him0, heqn⟩
    have hs1 : (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / ((m₁ : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one (by linarith [pow_le_one₀ hs.1 hs.2 (n := m₂ + 2)])
        (by linarith [pow_nonneg hs.1 (m₂ + 2)]) (by positivity)
    have hmul : ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * (paramAC3 m₁ m₂ y₀ s).re ^ (((m₂ : ℝ) + 2) / 2) =
        (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) - (-(paramAC3 m₁ m₂ y₀ s).im) ^ (((m₁ : ℝ) + 2) / 2) := by
      have := congrArg (((m₁ : ℝ) + 2) / 2 * ·) heqn; field_simp [hm1, hm2] at this ⊢; linarith
    exact ⟨by simp only [paramAC3_apply]; nlinarith, him0,
      rightCurve3_eq_of_mem hx0 (by rw [hmul, min_eq_right (by linarith [hhalf _ hx0 hx1])])⟩
  have hBC : ∀ t ∈ Icc (0 : ℝ) 1, 2 * y₀ ≤ (paramBC3 m₁ m₂ y₀ t).im ∧
      (paramBC3 m₁ m₂ y₀ t).im ≤ 0 ∧
      (paramBC3 m₁ m₂ y₀ t).re = rightCurve3 m₁ m₂ y₀ (paramBC3 m₁ m₂ y₀ t).im := fun t ht ↦ by
    rcases arcBC3_def m₁ m₂ y₀ ▸ paramBC3_mem_arcBC3 (m₁ := m₁) (m₂ := m₂) hy₀ ht.1 ht.2 with
      ⟨hx0, hx1, him0, heqn⟩
    have hmul : ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * (paramBC3 m₁ m₂ y₀ t).re ^ (((m₂ : ℝ) + 2) / 2) =
        (-(paramBC3 m₁ m₂ y₀ t).im) ^ (((m₁ : ℝ) + 2) / 2) := by
      have := congrArg (((m₁ : ℝ) + 2) / 2 * ·) heqn; field_simp [hm1, hm2] at this ⊢; linarith
    have hle := hmul ▸ hhalf _ hx0 hx1
    have hlt1 : (-(paramBC3 m₁ m₂ y₀ t).im) ^ (((m₁ : ℝ) + 2) / 2) ≤
        (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
      linarith [Real.rpow_nonneg hy2_pos.le (((m₁ : ℝ) + 2) / 2)]
    rw [Real.rpow_le_rpow_iff (by linarith) hy2_pos.le (by positivity)] at hlt1
    exact ⟨by linarith, him0, rightCurve3_eq_of_mem hx0 (by rw [hmul, min_eq_left (by linarith)])⟩
  have hyc_hi : vertexC3Y m₁ y₀ < 0 := vertexC3Y_neg hy₀
  ext z; constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩); exacts [hAC s hs, hBC t ht]
  · rintro ⟨hy1, hy2, hre⟩
    rcases le_or_gt z.im (vertexC3Y m₁ y₀) with hle | hgt
    · have hle_div : (1 / 2 : ℝ) ^ ((2 : ℝ) / ((m₁ : ℝ) + 2)) ≤ (-z.im) / (-2 * y₀) := by
        rw [vertexC3Y_def] at hle; exact (le_div_iff₀ hy2_pos).mpr (by linarith)
      have hlo' : (1 / 2 : ℝ) ≤ ((-z.im) / (-2 * y₀)) ^ (((m₁ : ℝ) + 2) / 2) := by
        have hr := Real.rpow_le_rpow (by positivity) hle_div
          (by positivity : (0 : ℝ) ≤ ((m₁ : ℝ) + 2) / 2)
        rwa [rpow_div_cancel (by norm_num) (by norm_num) (by positivity)] at hr
      let u := 2 * (1 - (-z.im / (-2 * y₀)) ^ (((m₁ : ℝ) + 2) / 2))
      have hpow_le : (-z.im / (-2 * y₀)) ^ (((m₁ : ℝ) + 2) / 2) ≤ 1 := Real.rpow_le_one
        (div_nonneg (by linarith) hy2_pos.le) ((div_le_one hy2_pos).mpr (by linarith))
        (by positivity)
      have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      let s := u ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))
      have hs : s ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.rpow_nonneg hu.1 _, Real.rpow_le_one hu.1 hu.2 (by positivity)⟩
      have him_eq : (paramAC3 m₁ m₂ y₀ s).im = z.im := by
        simp only [paramAC3_apply]; dsimp [s]; rw [rpow_inv_nat_cancel hu.1 m₂]
        rw [show 1 - 1 / 2 * u = (-z.im / (-2 * y₀)) ^ (((m₁ : ℝ) + 2) / 2) by dsimp [u]; ring,
          rpow_div_cancel (div_nonneg (by linarith) hy2_pos.le) hm1 (by norm_num : (2 : ℝ) ≠ 0)]
        field_simp [hy2_pos.ne', hy₀.ne]
      exact Or.inl ⟨s, hs, Complex.ext (by rw [(hAC s hs).2.2, him_eq, hre]) him_eq⟩
    · let q := z.im / vertexC3Y m₁ y₀
      have hq : q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg_of_nonpos hy2 hyc_hi.le, (div_le_iff_of_neg hyc_hi).mpr (by linarith)⟩
      let t := 1 - q ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Real.rpow_le_one hq.1 hq.2 (by positivity)),
        by linarith [Real.rpow_nonneg hq.1 ((1 : ℝ) / ((m₂ : ℝ) + 2))]⟩
      have him_eq : (paramBC3 m₁ m₂ y₀ t).im = z.im := by
        simp only [paramBC3_apply, show 1 - t = q ^ ((1 : ℝ) / ((m₂ : ℝ) + 2)) by dsimp [t]; ring,
          rpow_inv_nat_cancel hq.1 m₂, q]; field_simp [hyc_hi.ne]
      exact Or.inr ⟨t, ht, Complex.ext (by rw [(hBC t ht).2.2, him_eq, hre]) him_eq⟩

private lemma piecewise3_image_eq {g₁ g₂ g₃ : ℝ → ℂ} (h12 : g₁ 1 = g₂ 0) (h23 : g₂ 1 = g₃ 0) :
    (fun t ↦ if t ≤ 1 then g₁ t else if t ≤ 2 then g₂ (t - 1) else g₃ (t - 2)) '' uIcc 0 3 =
      g₁ '' Icc 0 1 ∪ (g₂ '' Icc 0 1 ∪ g₃ '' Icc 0 1) := by
  rw [uIcc_of_le (by norm_num)]; ext z; constructor
  · rintro ⟨t, ht, rfl⟩; dsimp only; split_ifs with ht1 ht2
    · exact Or.inl ⟨t, ⟨ht.1, ht1⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨t - 1, ⟨by linarith, by linarith⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨t - 2, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩)
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩,
        by dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]⟩
    · rcases hs.1.eq_or_lt with rfl | _
      · exact ⟨1, by norm_num, by dsimp only; rw [ite_eq_left_iff.mpr (by norm_num), h12]⟩
      · exact ⟨s + 1, ⟨by linarith, by linarith [hs.2]⟩, by dsimp only; rw [ite_eq_right_iff.mpr
          (fun _ ↦ by linarith), ite_eq_left_iff.mpr (fun _ ↦ by linarith [hs.2]),
          add_sub_cancel_right]⟩
    · rcases ht.1.eq_or_lt with rfl | _
      · exact ⟨2, by norm_num, by dsimp only; rw [ite_eq_right_iff.mpr (by norm_num),
          ite_eq_left_iff.mpr (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, h23]⟩
      · exact ⟨t + 2, ⟨by linarith, by linarith [ht.2]⟩, by dsimp only; rw [ite_eq_right_iff.mpr
          (fun _ ↦ by linarith), ite_eq_right_iff.mpr (fun _ ↦ by linarith),
          add_sub_cancel_right]⟩

private lemma rightCurve3_flow {m₁ m₂ : ℕ} {y₀ t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz1 : 2 * y₀ ≤ z.im) (hz2 : z.im ≤ 0) (hz3 : z.re ≤ rightCurve3 m₁ m₂ y₀ z.im) :
    let w := nonhomogeneousFlow (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) t z
    2 * y₀ ≤ w.im ∧ w.im ≤ 0 ∧ w.re ≤ rightCurve3 m₁ m₂ y₀ w.im := by
  let α : ℝ := m₁ + 2; let β : ℝ := m₂ + 2; let w := nonhomogeneousFlow α β t z
  have heα_pos := Real.exp_pos (-α * t); have heβ_pos := Real.exp_pos (-β * t)
  have heβ_le : Real.exp (-β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp [β]; linarith) ht)
  have hw_im_lo : 2 * y₀ ≤ w.im := by dsimp [w]; rw [nonhomogeneousFlow_im]; nlinarith
  have hw_im_hi : w.im ≤ 0 := by dsimp [w]; rw [nonhomogeneousFlow_im]; nlinarith
  refine ⟨hw_im_lo, hw_im_hi, ?_⟩
  by_cases hre : w.re ≤ 0
  · exact hre.trans (Real.rpow_nonneg (r3_base_nonneg ⟨hw_im_lo, hw_im_hi⟩) _)
  · push Not at hre
    have hz_pos : 0 < z.re := (mul_pos_iff_of_pos_left heα_pos).mp (by simpa [w] using hre)
    obtain ⟨hzc1, hzc2⟩ := (rightCurve3_le_iff ⟨hz1, hz2⟩ hz_pos.le).mp hz3
    let σ := Real.exp (-α * β / 2 * t)
    have hσ_le : σ ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ α * β / 2 * t by positivity])
    have hw_im_pow : (-w.im) ^ (((m₁ : ℝ) + 2) / 2) = σ * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) := by
      dsimp [w]; rw [nonhomogeneousFlow_im, show -(Real.exp (-β * t) * z.im) =
        Real.exp (-β * t) * (-z.im) by ring, Real.mul_rpow heβ_pos.le (by linarith),
        ← Real.exp_mul]; congr 1; dsimp [σ, α, β]; ring_nf
    have hw_re_pow : w.re ^ (((m₂ : ℝ) + 2) / 2) = σ * z.re ^ (((m₂ : ℝ) + 2) / 2) := by
      dsimp [w]; rw [nonhomogeneousFlow_re, Real.mul_rpow heα_pos.le hz_pos.le, ← Real.exp_mul]
      congr 1; dsimp [σ, α, β]; ring_nf
    refine (rightCurve3_le_iff ⟨hw_im_lo, hw_im_hi⟩ hre.le).mpr ⟨?_, ?_⟩
    · rw [hw_im_pow, hw_re_pow]; nlinarith [Real.exp_pos (-α * β / 2 * t)]
    · rw [hw_im_pow, hw_re_pow]
      have hsum_nn : 0 ≤ (-z.im) ^ (((m₁ : ℝ) + 2) / 2) + ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) *
          z.re ^ (((m₂ : ℝ) + 2) / 2) := add_nonneg (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg hz_pos.le _))
      nlinarith [mul_le_mul hσ_le hzc2 hsum_nn (by positivity : (0 : ℝ) ≤ 1)]

private lemma tricomiDomain3_domain_and_closure_of_left {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0)
    (D : TricomiDomain3 m₁ m₂ y₀) {fLo : ℝ → ℝ} (hfLo : Continuous fLo) (hfa : fLo (2 * y₀) = 0)
    (hfb : fLo 0 = 0) (hstrict : ∀ y ∈ Ioo (2 * y₀) 0, fLo y < rightCurve3 m₁ m₂ y₀ y)
    (hL : D.leftArc '' Icc 0 1 = {z : ℂ | 2 * y₀ ≤ z.im ∧ z.im ≤ 0 ∧ z.re = fLo z.im}) :
    D.domain =
      {z : ℂ | 2 * y₀ < z.im ∧ z.im < 0 ∧ fLo z.im < z.re ∧ z.re < rightCurve3 m₁ m₂ y₀ z.im} ∧
    closure D.domain = {z : ℂ | 2 * y₀ ≤ z.im ∧ z.im ≤ 0 ∧ fLo z.im ≤ z.re ∧
        z.re ≤ rightCurve3 m₁ m₂ y₀ z.im} := by
  have himg : D.boundaryLoop '' uIcc 0 3 = {z : ℂ | 2 * y₀ ≤ z.im ∧ z.im ≤ 0 ∧
      (z.re = fLo z.im ∨ z.re = rightCurve3 m₁ m₂ y₀ z.im)} := by
    rw [show D.boundaryLoop = _ from funext D.boundaryLoop_def, piecewise3_image_eq (by
        rw [D.leftArc_one, paramAC3_zero]) (by rw [paramAC3_one, paramBC3_zero]),
      hL, rightCurve3_union_eq m₁ m₂ hy₀]
    ext z; simp only [mem_union, mem_ofPred_eq]; tauto
  have hcont : ContinuousOn D.boundaryLoop (Icc 0 3) := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸
    D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval.continuousOn
  have hend := rightCurve3_endpoints (m₁ := m₁) (m₂ := m₂) hy₀; rw [D.domain_def]
  exact eq_filledHull_sdiff_of_hlens (by linarith) hfLo (continuous_rightCurve3 m₁ m₂ y₀)
    (hfa.trans hend.1.symm) (hfb.trans hend.2.symm) hstrict hcont
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hy₀) himg

private lemma tricomiDomain4_domain_and_closure (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (tricomiDomain4 m₁ m₂ hy₀).domain =
      {z : ℂ | 2 * y₀ < z.im ∧ z.im < 0 ∧ 0 < z.re ∧ z.re < rightCurve3 m₁ m₂ y₀ z.im} ∧
    closure (tricomiDomain4 m₁ m₂ hy₀).domain =
      {z : ℂ | 2 * y₀ ≤ z.im ∧ z.im ≤ 0 ∧ 0 ≤ z.re ∧ z.re ≤ rightCurve3 m₁ m₂ y₀ z.im} :=
  tricomiDomain3_domain_and_closure_of_left hy₀ (tricomiDomain4 m₁ m₂ hy₀) continuous_const
    rfl rfl (fun _ hy ↦ rightCurve3_pos_of_mem_Ioo hy) (by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩; rw [tricomiDomain4_leftArc]
        exact ⟨by simp; nlinarith [ht.1, ht.2], by simp; nlinarith [ht.1, ht.2], by simp⟩
      · rintro ⟨hy1, hy2, hre⟩
        refine ⟨z.im / (2 * y₀), ⟨div_nonneg_of_nonpos hy2 (by linarith),
          (div_le_iff_of_neg (by linarith)).mpr (by linarith)⟩, Complex.ext ?_ ?_⟩
        · rw [tricomiDomain4_leftArc]; exact hre.symm
        · rw [tricomiDomain4_leftArc]; dsimp; field_simp [hy₀.ne])

/-- Explicit open-set characterization of `(tricomiDomain4 m₁ m₂ hy₀).domain`. -/
theorem tricomiDomain4_domain_eq (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (tricomiDomain4 m₁ m₂ hy₀).domain = {z : ℂ | 2 * y₀ < z.im ∧ z.im < 0 ∧ 0 < z.re ∧
      ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * z.re ^ (((m₂ : ℝ) + 2) / 2) <
        (-z.im) ^ (((m₁ : ℝ) + 2) / 2) ∧
      (-z.im) ^ (((m₁ : ℝ) + 2) / 2) + ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) *
          z.re ^ (((m₂ : ℝ) + 2) / 2) < (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2)} := by
  rw [(tricomiDomain4_domain_and_closure m₁ m₂ hy₀).1]; ext z; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      let h := (rightCurve3_lt_iff ⟨h1, h2⟩ h3.le).mp h4; ⟨h1, h2, h3, h.1, h.2⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, (rightCurve3_lt_iff ⟨h1, h2⟩ h3.le).mpr ⟨h4, h5⟩⟩⟩

/-- Membership iff characterization of `(tricomiDomain4 m₁ m₂ hy₀).domain`. -/
theorem mem_tricomiDomain4_domain_iff (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) (z : ℂ) :
    z ∈ (tricomiDomain4 m₁ m₂ hy₀).domain ↔ 2 * y₀ < z.im ∧ z.im < 0 ∧ 0 < z.re ∧
      ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * z.re ^ (((m₂ : ℝ) + 2) / 2) <
        (-z.im) ^ (((m₁ : ℝ) + 2) / 2) ∧
      (-z.im) ^ (((m₁ : ℝ) + 2) / 2) + ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) *
          z.re ^ (((m₂ : ℝ) + 2) / 2) < (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
  rw [tricomiDomain4_domain_eq]; rfl

/-- Horizontal segment convexity from `σ₃ ⊂ {x = 0}` into `(tricomiDomain4 m₁ m₂ hy₀).domain`. -/
theorem tricomiDomain4_horizontal_mem {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) {z : ℂ}
    (hz : z ∈ (tricomiDomain4 m₁ m₂ hy₀).domain) {s : ℝ} (hs : s ∈ Ioo 0 z.re) :
    (⟨s, z.im⟩ : ℂ) ∈ (tricomiDomain4 m₁ m₂ hy₀).domain := by
  rw [mem_tricomiDomain4_domain_iff] at hz ⊢; rcases hz with ⟨h1, h2, _, h4, h5⟩
  have hmul : ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * s ^ (((m₂ : ℝ) + 2) / 2) <
      ((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2) * z.re ^ (((m₂ : ℝ) + 2) / 2) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs.1.le hs.2 (by positivity)) (by positivity)
  exact ⟨h1, h2, hs.1, hmul.trans h4, by linarith⟩

/-- The characteristic triangle `tricomiDomain4 m₁ m₂ hy₀` is `D`-star-shaped with exponents
`(m₁ + 2, m₂ + 2)`. -/
theorem tricomiDomain4_isDStarShaped (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) (tricomiDomain4 m₁ m₂ hy₀).domain := by
  rw [isDStarShaped_iff, (tricomiDomain4_domain_and_closure m₁ m₂ hy₀).2]
  intro z hz t ht; obtain ⟨hw1, hw2, hw3⟩ := rightCurve3_flow ht hz.1 hz.2.1 hz.2.2.2
  exact ⟨hw1, hw2, by rw [nonhomogeneousFlow_re]; exact mul_nonneg (Real.exp_pos _).le hz.2.2.1,
    hw3⟩

private noncomputable def leftCurve3 (m₁ m₂ : ℕ) (y₀ y : ℝ) : ℝ :=
  -(1 - (max 0 (y / (2 * y₀))) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))) *
    ((max 0 (y / (2 * y₀))) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))) ^ (m₁ + 2)

private lemma continuous_leftCurve3 (m₁ m₂ : ℕ) (y₀ : ℝ) : Continuous (leftCurve3 m₁ m₂ y₀) :=
  let hu : Continuous (fun y : ℝ ↦ (max 0 (y / (2 * y₀))) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))) :=
    (continuous_const.max (continuous_id.div_const _)).rpow_const fun _ ↦ Or.inr (by positivity)
  (continuous_const.sub hu).neg.mul (hu.pow _)

/-- The concrete polynomial witness `modelTricomiDomain3 m₁ m₂ hy₀` is `D`-star-shaped with
exponents `(m₁ + 2, m₂ + 2)`. -/
theorem modelTricomiDomain3_isDStarShaped (m₁ m₂ : ℕ) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) (modelTricomiDomain3 m₁ m₂ hy₀).domain := by
  have hm2 : (m₂ : ℝ) + 2 ≠ 0 := by positivity
  have hpair := tricomiDomain3_domain_and_closure_of_left hy₀ (modelTricomiDomain3 m₁ m₂ hy₀)
    (continuous_leftCurve3 m₁ m₂ y₀)
    (by simp [leftCurve3, div_self (by linarith : (2 : ℝ) * y₀ ≠ 0)])
    (by rw [leftCurve3, zero_div, max_self, Real.zero_rpow (by positivity)]; simp)
    (fun y hy ↦ by
      have hq : y / (2 * y₀) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos_of_neg_of_neg hy.2 (by linarith),
        (div_lt_iff_of_neg (by linarith)).mpr (by linarith [hy.1])⟩
      let u := (y / (2 * y₀)) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))
      have hL_neg : leftCurve3 m₁ m₂ y₀ y < 0 := by
        rw [leftCurve3, max_eq_right hq.1.le]
        have hp : 0 < (1 - u) * u ^ (m₁ + 2) :=
          mul_pos (sub_pos.mpr (Real.rpow_lt_one hq.1.le hq.2 (by positivity)))
            (pow_pos (Real.rpow_pos_of_pos hq.1 ((1 : ℝ) / ((m₂ : ℝ) + 2))) (m₁ + 2))
        linarith
      exact hL_neg.trans (rightCurve3_pos_of_mem_Ioo hy))
    (by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩; rw [modelTricomiDomain3_leftArc]
        have hup :
            (max 0 (2 * y₀ * t ^ (m₂ + 2) / (2 * y₀))) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2)) = t := by
          rw [mul_div_cancel_left₀ _ (by linarith : (2 : ℝ) * y₀ ≠ 0),
            max_eq_right (pow_nonneg ht.1 _), ← Real.rpow_natCast t (m₂ + 2)]
          simpa using rpow_div_cancel ht.1 hm2 one_ne_zero
        refine ⟨by dsimp; nlinarith [pow_le_one₀ ht.1 ht.2 (n := m₂ + 2)],
          by dsimp; nlinarith [pow_nonneg ht.1 (m₂ + 2)], by dsimp; rw [leftCurve3, hup]⟩
      · rintro ⟨hy1, hy2, hre⟩
        have hq : z.im / (2 * y₀) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg_of_nonpos hy2 (by linarith),
          (div_le_iff_of_neg (by linarith)).mpr (by linarith)⟩
        refine ⟨(z.im / (2 * y₀)) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2)), ⟨Real.rpow_nonneg hq.1 _,
          Real.rpow_le_one hq.1 hq.2 (by positivity)⟩, Complex.ext ?_ ?_⟩
        · rw [modelTricomiDomain3_leftArc]; dsimp; rw [hre, leftCurve3, max_eq_right hq.1]
        · rw [modelTricomiDomain3_leftArc]; dsimp; rw [rpow_inv_nat_cancel hq.1 m₂]
          field_simp [hy₀.ne])
  rw [isDStarShaped_iff, hpair.2]; intro z hz t ht
  obtain ⟨hw1, hw2, hw3⟩ := rightCurve3_flow ht hz.1 hz.2.1 hz.2.2.2; refine ⟨hw1, hw2, ?_, hw3⟩
  let w := nonhomogeneousFlow (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) t z; let ρ := Real.exp (-t)
  have hρ_pos := Real.exp_pos (-t); have hρ_le : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1 : Real.exp (-((m₁ : ℝ) + 2) * t) = ρ ^ (m₁ + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Real.exp (-((m₂ : ℝ) + 2) * t) = ρ ^ (m₂ + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq : 0 ≤ z.im / (2 * y₀) := div_nonneg_of_nonpos hz.2.1 (by linarith)
  let u := (z.im / (2 * y₀)) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2))
  have hu_nn : 0 ≤ u := Real.rpow_nonneg hq _
  have hwu : (max 0 (w.im / (2 * y₀))) ^ ((1 : ℝ) / ((m₂ : ℝ) + 2)) = ρ * u := by
    rw [show w.im / (2 * y₀) = ρ ^ (m₂ + 2) * (z.im / (2 * y₀)) by
        dsimp [w]; rw [nonhomogeneousFlow_im, he2]; ring,
      max_eq_right (mul_nonneg (pow_nonneg hρ_pos.le _) hq),
      Real.mul_rpow (pow_nonneg hρ_pos.le _) hq, ← Real.rpow_natCast ρ (m₂ + 2)]
    congr 1; simpa using rpow_div_cancel hρ_pos.le hm2 one_ne_zero
  have h1u : 1 - u ≤ 1 - ρ * u := by nlinarith
  have hL_le : leftCurve3 m₁ m₂ y₀ w.im ≤ ρ ^ (m₁ + 2) * leftCurve3 m₁ m₂ y₀ z.im := by
    rw [leftCurve3, leftCurve3, hwu, max_eq_right hq, mul_pow]
    change -(1 - ρ * u) * (ρ ^ (m₁ + 2) * u ^ (m₁ + 2)) ≤ ρ ^ (m₁ + 2) * (-(1 - u) * u ^ (m₁ + 2))
    rw [show -(1 - ρ * u) * (ρ ^ (m₁ + 2) * u ^ (m₁ + 2)) =
      ρ ^ (m₁ + 2) * (-(1 - ρ * u) * u ^ (m₁ + 2)) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hu_nn (m₁ + 2)])
      (pow_nonneg hρ_pos.le _)
  rw [show w.re = ρ ^ (m₁ + 2) * z.re by dsimp [w]; rw [nonhomogeneousFlow_re, he1]]
  exact hL_le.trans (mul_le_mul_of_nonneg_left hz.2.2.1 (pow_nonneg hρ_pos.le _))

private noncomputable def rotSwapLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨z.im, -z.re⟩; invFun z := ⟨-z.im, z.re⟩
  left_inv _ := by apply Complex.ext <;> simp
  right_inv _ := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp [add_comm]
  map_smul' _ _ := by apply Complex.ext <;> simp [Complex.real_smul]
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z)).mp <| by
    change ‖(⟨z.im, -z.re⟩ : ℂ)‖ ^ 2 = ‖z‖ ^ 2
    simp only [complex_norm_sq_eq]; ring

private noncomputable def reflectReLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨-z.re, z.im⟩; invFun z := ⟨-z.re, z.im⟩
  left_inv _ := by apply Complex.ext <;> simp
  right_inv _ := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp [add_comm]
  map_smul' _ _ := by apply Complex.ext <;> simp [Complex.real_smul]
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z)).mp <| by
    change ‖(⟨-z.re, z.im⟩ : ℂ)‖ ^ 2 = ‖z‖ ^ 2
    simp only [complex_norm_sq_eq]; ring

private lemma isDStarShaped_of_linearIsometryEquiv {α β α' β' : ℝ} (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    {C C' : Set ℂ} (hC : IsJordanCurve C) (heC : e '' C = C')
    (hstar : IsDStarShaped α β (filledHull C \ C))
    (hcomm : ∀ z t, e (nonhomogeneousFlow α β t z) = nonhomogeneousFlow α' β' t (e z)) :
    IsDStarShaped α' β' (filledHull C' \ C') := by
  let U := filledHull C \ C; let U' := e.toHomeomorph '' U
  have hUb' : Bornology.IsBounded U' := by
    obtain ⟨R, hR⟩ :=
      ((isBounded_filledHull.mpr hC.isCompact.isBounded).subset sdiff_subset).exists_norm_le
    exact isBounded_iff_forall_norm_le.mpr
      ⟨R, by rintro _ ⟨z, hz, rfl⟩; simpa [e.norm_map] using hR z hz⟩
  have hfr' : frontier U' = C' := by
    rw [show U' = e.toHomeomorph '' U from rfl, ← e.toHomeomorph.image_frontier U,
      hC.frontier_filledHull_sdiff]; exact heC
  have hJC' : IsJordanCurve (frontier U') :=
    hfr' ▸ heC ▸ hC.image e.continuous.continuousOn e.injective.injOn
  have hU'_eq : filledHull C' \ C' = U' := by
    rw [← hfr']; exact (hJC'.eq_filledHull_sdiff_of_isOpen_of_isBounded
      (e.toHomeomorph.isOpenMap U hC.isClosed.isOpen_filledHull_sdiff) hUb').symm
  rw [isDStarShaped_iff, hU'_eq, ← e.toHomeomorph.image_closure U]; rintro _ ⟨z, hz, rfl⟩ t ht
  exact ⟨nonhomogeneousFlow α β t z, (isDStarShaped_iff _ _ _).mp hstar z hz t ht, hcomm z t⟩

private lemma isJordanCurve_of_piecewiseC1 {γ : ℝ → ℂ} (hpw : IsPiecewiseC1On γ 0 3)
    (h03 : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3)) : IsJordanCurve (γ '' uIcc 0 3) := by
  rw [uIcc_of_le (by norm_num)]; exact isJordanCurve_image_Icc (by norm_num)
    (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ hpw.absolutelyContinuousOnInterval.continuousOn)
    h03 hinj

/-- The concrete polynomial witness `modelTricomiDomain1 m₁ m₂ hx₀` is `D`-star-shaped with
exponents `(m₁ + 2, m₂ + 2)`. -/
theorem modelTricomiDomain1_isDStarShaped (m₁ m₂ : ℕ) {x₀ : ℝ} (hx₀ : x₀ < 0) :
    IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) (modelTricomiDomain1 m₁ m₂ hx₀).domain := by
  let D₁ := modelTricomiDomain1 m₁ m₂ hx₀; let D₃ := modelTricomiDomain3 m₂ m₁ hx₀
  have hC := isJordanCurve_of_piecewiseC1 D₃.boundaryLoop_isPiecewiseC1On
    (by rw [D₃.boundaryLoop_zero, D₃.boundaryLoop_three]) (D₃.boundaryLoop_injOn hx₀)
  have hveX : -vertexC3X m₂ m₁ x₀ = vertexC1Y m₁ m₂ x₀ := by rw [vertexC3X_def, vertexC1Y_def]
  have hveY : vertexC3Y m₂ x₀ = vertexC1X m₂ x₀ := by rw [vertexC3Y_def, vertexC1X_def]
  have heC :
      (rotSwapLIE : ℂ → ℂ) '' (D₃.boundaryLoop '' uIcc 0 3) = D₁.boundaryLoop '' uIcc 0 3 := by
    rw [show D₃.boundaryLoop = _ from funext D₃.boundaryLoop_def, show D₁.boundaryLoop = _ from
        funext D₁.boundaryLoop_def, piecewise3_image_eq (by rw [D₃.leftArc_one, paramAC3_zero])
        (by rw [paramAC3_one, paramBC3_zero]), piecewise3_image_eq (by rw [D₁.upperArc_one,
        paramAC1_zero]) (by rw [paramAC1_one, paramBC1_zero]), image_union, image_union,
      ← image_comp, ← image_comp, ← image_comp]
    congr 1
    · exact image_congr fun t _ ↦ by rw [Function.comp_apply, modelTricomiDomain3_leftArc,
        modelTricomiDomain1_upperArc]; exact Complex.ext rfl (by dsimp [rotSwapLIE]; ring)
    · congr 1
      · exact image_congr fun s _ ↦ by
          apply Complex.ext
          · simp [rotSwapLIE, paramAC3_apply, paramAC1_apply]
          · simp only [Function.comp_apply, paramAC3_apply, paramAC1_apply]
            dsimp [rotSwapLIE]; rw [← hveX]; ring
      · exact image_congr fun t _ ↦ by
          apply Complex.ext
          · simp [rotSwapLIE, paramBC3_apply, paramBC1_apply, hveY]
          · simp only [Function.comp_apply, paramBC3_apply, paramBC1_apply]
            dsimp [rotSwapLIE]; rw [← hveX]; ring
  rw [D₁.domain_def]; refine isDStarShaped_of_linearIsometryEquiv rotSwapLIE hC heC
    (by rw [← D₃.domain_def]; exact modelTricomiDomain3_isDStarShaped m₂ m₁ hx₀)
    fun z t ↦ by apply Complex.ext <;> simp [rotSwapLIE]

/-- The concrete polynomial witness `modelTricomiDomain2 m₁ m₂ hx₀` is `D`-star-shaped with
exponents `(m₁ + 2, m₂ + 2)`. -/
theorem modelTricomiDomain2_isDStarShaped (m₁ m₂ : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) (modelTricomiDomain2 m₁ m₂ hx₀).domain := by
  have hx₀' : -x₀ < 0 := neg_lt_zero.mpr hx₀
  let D₂ := modelTricomiDomain2 m₁ m₂ hx₀; let D₁ := modelTricomiDomain1 m₁ m₂ hx₀'
  have hC := isJordanCurve_of_piecewiseC1 D₁.boundaryLoop_isPiecewiseC1On
    (by rw [D₁.boundaryLoop_zero, D₁.boundaryLoop_three]) (D₁.boundaryLoop_injOn hx₀')
  have hveX : -vertexC1X m₂ (-x₀) = vertexC2X m₂ x₀ := by rw [vertexC1X_def, vertexC2X_def]; ring
  have hveY : vertexC1Y m₁ m₂ (-x₀) = vertexC2Y m₁ m₂ x₀ := by
    rw [vertexC1Y_def, vertexC2Y_def]; ring_nf
  have hIcc : (fun t : ℝ ↦ 1 - t) '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext s; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun hs ↦ ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩⟩
  have himg_rev : ∀ {f g : ℝ → ℂ}, (∀ t, reflectReLIE (f (1 - t)) = g t) →
      (reflectReLIE : ℂ → ℂ) '' (f '' Icc 0 1) = g '' Icc 0 1 := fun {f g} hfg ↦ by
    conv_lhs => rw [← hIcc, image_image, image_image]; exact image_congr fun t _ ↦ hfg t
  have heC :
      (reflectReLIE : ℂ → ℂ) '' (D₁.boundaryLoop '' uIcc 0 3) = D₂.boundaryLoop '' uIcc 0 3 := by
    rw [show D₁.boundaryLoop = _ from funext D₁.boundaryLoop_def, show D₂.boundaryLoop = _ from
        funext D₂.boundaryLoop_def, piecewise3_image_eq (by rw [D₁.upperArc_one, paramAC1_zero])
        (by rw [paramAC1_one, paramBC1_zero]), piecewise3_image_eq (by rw [D₂.upperArc_one,
        paramBC2_zero]) (by rw [paramBC2_one, paramAC2_zero]), image_union, image_union,
      union_comm (⇑reflectReLIE '' (paramAC1 m₁ m₂ (-x₀) '' Icc 0 1))]
    congr 1
    · exact himg_rev fun t ↦ by
        rw [modelTricomiDomain1_upperArc, modelTricomiDomain2_upperArc]
        apply Complex.ext <;> simp [reflectReLIE]
    · congr 1
      · exact himg_rev fun t ↦ by
          apply Complex.ext
          · simp only [paramBC1_apply, sub_sub_cancel, paramBC2_apply]; dsimp [reflectReLIE]
            rw [← hveX]; ring
          · simp [reflectReLIE, paramBC1_apply, paramBC2_apply, hveY]
      · exact himg_rev fun t ↦ by
          apply Complex.ext <;> simp [reflectReLIE, paramAC1_apply, paramAC2_apply, hveY]
  rw [D₂.domain_def]; refine isDStarShaped_of_linearIsometryEquiv reflectReLIE hC heC
    (by rw [← D₁.domain_def]; exact modelTricomiDomain1_isDStarShaped m₁ m₂ hx₀')
    fun z t ↦ by apply Complex.ext <;> simp [reflectReLIE]

end Papers.arxiv_2411_03970
