module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.SamplingInfApprox

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Necessary Beurling Density Conditions in `F_{\infty,\nu}^\alpha` (Lemma 4 and Theorem 4)

Formalization of Lemma 4 (`\label{lemma2}`, downward `\alpha`-openness, `L844`–`L856`) and Theorem 4
(`\label{SampInf}`, sharp lower Beurling density `D^-(Z) \ge \alpha/\pi`, `L635`–`L638`,
`L858`–`L983`) of `arXiv:2412.21094v2`.

## Formalization notes

See `README.md#formalization-notes` and `SamplingNecessity.lean` (`not_lemma4_add_epsilon`,
`not_theorem4_strict_gt`).
-/

public noncomputable section

open Complex MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate lp

namespace Papers.arxiv_2412_21094

private abbrev rExp := Real.exp
private abbrev cExp := Complex.exp
private abbrev fMode (α ν : ℝ) (j : ℤ) (z : ℂ) : ℂ :=
  cExp (((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * ((j : ℂ) + (ν : ℂ)) * z)
private abbrev wgt (α : ℝ) (z : ℂ) : ℝ := rExp (-(α / 2) * ‖z‖ ^ 2)

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - rExp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

private lemma norm_ofReal_nn {c : ℝ} (hc : 0 ≤ c) : ‖(c : ℂ)‖ = c := by
  rw [Complex.norm_real, Real.norm_of_nonneg hc]

private lemma exp_wt_sq (α a r : ℝ) : (a * rExp (-(α / 2) * r)) ^ 2 = a ^ 2 * rExp (-α * r) := by
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring

private lemma c_sq_norm_re_im (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp [sq]

/-! ### 3. Lemma 4 (`\label{lemma2}`, downward openness `L844`–`L856`) -/

private def fockThetaMultiplier (ε : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, ((rExp (-(π ^ 2 / ε) * (n : ℝ) ^ 2) : ℝ) : ℂ) * fMode ε 0 n z

private lemma memCylinderFockInf_fockThetaMultiplier {ε : ℝ} (hε : 0 < ε) :
    MemCylinderFockInf ε 0 (fockThetaMultiplier ε) ∧
      cylinderFockInfNorm ε (fockThetaMultiplier ε) ≤ 2 + 2 / (1 - rExp (-(π ^ 2 / ε))) := by
  let c : ℝ := π ^ 2 / ε; have hc : 0 < c := by positivity
  let C_θ : ℝ := 2 + 2 / (1 - rExp (-c))
  have h1m := one_sub_exp_neg_pos hc; have hC_pos : 0 < C_θ := by positivity
  have hcoeff : ∀ k : ℤ, ‖((rExp (-c * (k : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      rExp (-π ^ 2 * ((k : ℝ) + 0) ^ 2 / ε) := fun k ↦ by
    rw [norm_ofReal_nn (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (by dsimp [c]; ring_nf; rfl)
  have hfac : ∀ z : ℂ, fockThetaMultiplier ε z = cExp (((ε / 2 : ℝ) : ℂ) * z ^ 2) *
      ∑' n : ℤ, ((rExp (-c * (n : ℝ) ^ 2) : ℝ) : ℂ) * cExp (2 * π * I * (n : ℂ) * z) := fun z ↦ by
    dsimp [fockThetaMultiplier, fMode, c, cExp]; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]; simp only [add_zero]
  have hdiff : Differentiable ℂ (fockThetaMultiplier ε) := fun w ↦ by
    let R : ℝ := ‖w‖ + 1; let C₀ : ℝ := rExp ((2 * π * R) ^ 2 / (2 * c))
    have hu : Summable (fun n : ℤ ↦ C₀ * rExp (-(c / 2) * ((n : ℝ) + 0) ^ 2)) :=
      (summable_exp_neg_mul_sq_shift (half_pos hc) 0).mul_left C₀
    have hb := differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℤ) (ζ : ℂ) ↦ ((rExp (-c * (n : ℝ) ^ 2) : ℝ) : ℂ) *
        cExp (2 * π * I * (n : ℂ) * ζ)) (U := Metric.ball 0 R)
      hu (fun _ ↦ by fun_prop) Metric.isOpen_ball fun n ζ hζ ↦ by
        dsimp only [rExp, cExp]
        exact (fockMode_term_norm_le hε zero_le_one (ν := 0) (fun k ↦ (hcoeff k).trans_eq
          (one_mul _).symm) n (mem_ball_zero_iff.mp hζ).le).trans_eq (by simp [C₀, c, rExp])
    have hw_mem : w ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]
    rw [funext hfac]; exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦
      cExp (((ε / 2 : ℝ) : ℂ) * z ^ 2)).differentiableAt.mul
        ((hb w hw_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hw_mem))
  have hqp : IsCylinderQuasiPeriodic ε 0 (fockThetaMultiplier ε) := fun z k ↦ by
    dsimp [fockThetaMultiplier]; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have h1 := (memCylinderFockInf_fockMode hε ((rExp (-c * (n : ℝ) ^ 2) : ℝ) : ℂ) n (ν := 0)).2.1
      z k
    dsimp only [c, fMode, cExp, rExp] at h1 ⊢; simpa using h1
  have hpt : ∀ z : ℂ, ‖fockThetaMultiplier ε z‖ * wgt ε z ≤ C_θ := fun z ↦ by
    let term : ℤ → ℂ := fun n ↦ ((rExp (-c * (n : ℝ) ^ 2) : ℝ) : ℂ) * fMode ε 0 n z
    have hterm_le : ∀ n : ℤ, ‖term n‖ * wgt ε z ≤ rExp (-c * ((n : ℝ) + (ε / π) * z.im) ^ 2) :=
      fun n ↦ by
        simpa [term, c, fMode, wgt, rExp, cExp] using
          fockMode_weighted_le_exp_exact hε (ν := 0) hcoeff n z
    have hsum_t : Summable term := summable_fockMode_of_le hε hcoeff z
    have hsum_n := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      (summable_exp_neg_mul_sq_shift hc _)
    calc ‖fockThetaMultiplier ε z‖ * wgt ε z
        ≤ (∑' n : ℤ, ‖term n‖) * wgt ε z :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsum_t.norm) (Real.exp_pos _).le
      _ = ∑' n : ℤ, ‖term n‖ * wgt ε z := (hsum_t.norm.tsum_mul_right _).symm
      _ ≤ ∑' n : ℤ, rExp (-c * ((n : ℝ) + (ε / π) * z.im) ^ 2) :=
          hsum_n.tsum_le_tsum hterm_le (summable_exp_neg_mul_sq_shift hc _)
      _ ≤ C_θ := tsum_exp_neg_mul_sq_shift_le hc _
  refine ⟨⟨hdiff, hqp, ⟨C_θ, by rintro _ ⟨z, _, rfl⟩; exact hpt z⟩⟩, ?_⟩
  rw [cylinderFockInfNorm_def]; refine Real.sSup_le ?_ hC_pos.le; rintro _ ⟨z, _, rfl⟩; exact hpt z

private lemma fockThetaMultiplier_cos_nonneg_lb {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {z : ℂ}
    (hcos : 0 ≤ Real.cos (2 * π * z.re)) :
    (1 / 2) * rExp (-π ^ 2 / (4 * ε)) ≤ ‖fockThetaMultiplier ε z‖ * wgt ε z := by
  classical
  let m : ℤ := -⌊(ε / π) * z.im + 1 / 2⌋; let yt : ℝ := z.im + (π / ε) * (m : ℝ)
  have hyt_bd : |yt| ≤ π / (2 * ε) := by
    have hfl1 := Int.floor_le ((ε / π) * z.im + 1 / 2)
    have hfl2 := Int.lt_floor_add_one ((ε / π) * z.im + 1 / 2)
    have h1 : |(ε / π) * z.im + (m : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> simp only [m, Int.cast_neg] <;> linarith
    rw [show yt = (π / ε) * ((ε / π) * z.im + (m : ℝ)) by dsimp [yt]; field_simp [hε.ne',
      Real.pi_pos.ne'], abs_mul, abs_of_pos (div_pos Real.pi_pos hε)]
    exact (mul_le_mul_of_nonneg_left h1 (div_nonneg Real.pi_pos.le hε.le)).trans_eq (by ring)
  let pref : ℂ := ((rExp (-(π ^ 2 / ε) * (m : ℝ) ^ 2) : ℝ) : ℂ) * fMode ε 0 m z
  let term : ℤ → ℂ := fun n ↦ ((rExp (-(π ^ 2 / ε) * (n : ℝ) ^ 2) : ℝ) : ℂ) *
    cExp (2 * π * I * (n : ℂ) * ((z.re : ℂ) + (yt : ℂ) * I))
  have hshift_eq : fockThetaMultiplier ε z = pref * ∑' n : ℤ, term n := by
    dsimp [fockThetaMultiplier]; rw [← (Equiv.addRight m).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.coe_addRight, Int.cast_add, fMode, add_zero, ofReal_zero, pref, term,
      cExp, rExp]
    rw [ofReal_exp, ofReal_exp, ofReal_exp, ← Complex.exp_add, mul_mul_mul_comm,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast
    have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
    have hzy : (z.re : ℂ) + (yt : ℂ) * I = z + ((π / ε : ℝ) : ℂ) * (m : ℂ) * I := by
      apply Complex.ext <;> simp [yt]
    rw [hzy]; simp only [ofReal_div]
    field_simp [hεc]; ring_nf; rw [Complex.I_sq]; ring
  have hpref_lb : rExp (-π ^ 2 / (4 * ε)) ≤ ‖pref‖ * wgt ε z := by
    have heq : ‖pref‖ * wgt ε z = rExp (-ε * yt ^ 2) := by
      dsimp [pref, fMode, rExp, cExp]; rw [norm_mul, norm_ofReal_nn (Real.exp_pos _).le,
        Complex.norm_exp, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have hre := fockMode_re_add_weight ε 0 m z
      simp only [ofReal_zero, add_zero] at hre ⊢; rw [hre]; congr 1
      dsimp [yt]; field_simp [hε.ne']; ring
    rw [heq]; refine Real.exp_le_exp.mpr ?_
    have hsq := mul_le_mul_of_nonneg_left ((sq_abs yt).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
      hyt_bd 2) hε.le
    have hdiv : ε * (π / (2 * ε)) ^ 2 = π ^ 2 / (4 * ε) := by field_simp [hε.ne']; ring
    rw [neg_div]; linarith
  let n₁ : ℤ := if 0 ≤ yt then -1 else 1; let fs : Finset ℤ := {0, n₁}
  have hmain_lb : 1 ≤ ‖term 0 + term n₁‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, show term 0 = 1 by simp [term], one_re]; dsimp [term]
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hexp_split : cExp (2 * π * I * (n₁ : ℂ) * ((z.re : ℂ) + (yt : ℂ) * I)) =
        ((rExp (-2 * π * (n₁ : ℝ) * yt) : ℝ) : ℂ) *
          cExp (((2 * π * (n₁ : ℝ) * z.re : ℝ) : ℂ) * I) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast
      linear_combination (2 * (π : ℂ) * (n₁ : ℂ) * (yt : ℂ)) * Complex.I_sq
    rw [hexp_split, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re,
      show Real.cos (2 * π * (n₁ : ℝ) * z.re) = Real.cos (2 * π * z.re) by
        dsimp [n₁]; split_ifs <;> simp [Real.cos_neg]]
    linarith [mul_nonneg (Real.exp_pos (-(π ^ 2 / ε) * (n₁ : ℝ) ^ 2)).le
      (mul_nonneg (Real.exp_pos (-2 * π * (n₁ : ℝ) * yt)).le hcos)]
  have hpi2 : 4 ≤ π ^ 2 / ε :=
    (by nlinarith [Real.two_le_pi] : (4 : ℝ) ≤ π ^ 2).trans (le_div_self (by positivity) hε hε1)
  have hterm_norm : ∀ n : ℤ, ‖term n‖ = rExp (-(π ^ 2 / ε) * (n : ℝ) ^ 2 - 2 * π * (n : ℝ) * yt) :=
    fun n ↦ by dsimp [term]; rw [norm_mul, norm_ofReal_nn (Real.exp_pos _).le, Complex.norm_exp,
      ← Real.exp_add]; congr 1; simp [mul_re, mul_im]; ring
  have hquad_pos : ∀ n : ℤ, n ∉ fs →
      4 * ((|n| : ℤ) : ℝ) ≤ (π ^ 2 / ε) * (n : ℝ) ^ 2 + 2 * π * (n : ℝ) * yt := fun n hn ↦ by
    simp only [fs, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases hsame : (0 ≤ yt ∧ 1 ≤ n) ∨ (yt < 0 ∧ n ≤ -1)
    · have hprod_nn : 0 ≤ 2 * π * (n : ℝ) * yt := by
        rcases hsame with ⟨hyt, _⟩ | ⟨hyt, hn1⟩
        · positivity
        · exact mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr (by omega)))
            hyt.le
      have h1 : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ |n| by rcases abs_cases n <;> omega)
      have hsq : ((|n| : ℤ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs (n : ℝ), ← Int.cast_abs]; nlinarith
      nlinarith [mul_le_mul hpi2 hsq (by positivity) (by positivity)]
    · have habs_ge2 : 2 ≤ |n| := by
        rw [not_or, not_and_or, not_and_or] at hsame
        rcases le_or_gt 0 yt with hyt | hyt
        · have : n₁ = -1 := by simp [n₁, hyt]
          rcases hsame.1 with h | h <;> [exact absurd hyt h; rcases abs_cases n <;> omega]
        · have : n₁ = 1 := by simp [n₁, not_le.mpr hyt]
          rcases hsame.2 with h | h <;> [exact absurd hyt h; rcases abs_cases n <;> omega]
      have habs_r : (2 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast habs_ge2
      have hsq_ge : 2 * ((|n| : ℤ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs (n : ℝ), ← Int.cast_abs]; nlinarith
      have h1b : |2 * π * (n : ℝ) * yt| ≤ (π ^ 2 / ε) * ((|n| : ℤ) : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, ← Int.cast_abs]
        exact (mul_le_mul_of_nonneg_left hyt_bd (by positivity)).trans_eq (by field_simp [hε.ne'])
      nlinarith [(abs_le.mp h1b).1,
        mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ π ^ 2 / ε)]
  have hsum_term : Summable term :=
    Summable.of_norm_bounded ((summable_exp_neg_mul_sq_shift
      (div_pos (sq_pos_of_pos Real.pi_pos) hε) ((ε / π) * yt)).mul_left
        (rExp (ε * yt ^ 2))) fun n ↦ by
      rw [hterm_norm, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : -(π ^ 2 / ε) * ((n : ℝ) + (ε / π) * yt) ^ 2 + ε * yt ^ 2 =
          -(π ^ 2 / ε) * (n : ℝ) ^ 2 - 2 * π * (n : ℝ) * yt := by
        field_simp [hε.ne', Real.pi_pos.ne']; ring
      linarith
  have htail_le : ∑' n : {n : ℤ | n ∉ fs}, ‖term n.1‖ ≤ 1 / 2 := by
    refine ((hsum_term.norm.subtype _).tsum_le_of_sum_le fun S ↦ ?_).trans (by
      have he4 : rExp (-4) ≤ 1 / 5 := by
        dsimp only [rExp]; rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
      have h4lt : rExp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hinv : (1 - rExp (-4))⁻¹ ≤ 5 / 4 := by
        rw [inv_le_comm₀ (sub_pos.mpr h4lt) (by norm_num)]; linarith
      calc rExp (-4) * (2 / (1 - rExp (-4))) = 2 * (rExp (-4) * (1 - rExp (-4))⁻¹) := by ring
        _ ≤ 2 * ((1 / 5) * (5 / 4)) := mul_le_mul_of_nonneg_left
            (mul_le_mul he4 hinv (inv_nonneg.mpr (sub_pos.mpr h4lt).le) (by norm_num)) zero_le_two
        _ = 1 / 2 := by norm_num)
    have hsinj := sum_int_abs_gt_exp_le (by norm_num : (0 : ℝ) < 4) 0 (S.image Subtype.val)
      fun q hq ↦ by
        obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hq
        simp only [fs, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        dsimp only at *; rcases abs_cases k <;> omega
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hsinj
    refine (Finset.sum_le_sum (g := fun k ↦ rExp (-4) * rExp (-4 * (((|k.1| - 0 - 1 : ℤ) : ℝ))))
      fun k _ ↦ ?_).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsinj (Real.exp_pos _).le)
    dsimp only [Function.comp_apply]
    rw [hterm_norm k.1, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 := hquad_pos k.1 k.2
    have h0 : (0 : ℤ) < |k.1| := by
      have hk := k.2; simp only [fs, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hk
      rcases abs_cases k.1 <;> omega
    rw [show ((|k.1| - 0 - 1 : ℤ) : ℝ) = ((|k.1| : ℤ) : ℝ) - 1 by push_cast; ring]
    linarith
  have htot_lb : 1 / 2 ≤ ‖∑' n : ℤ, term n‖ := by
    have htri := norm_sub_norm_le (∑ n ∈ fs, term n) (-(∑' n : {n : ℤ | n ∉ fs}, term n.1))
    have hsum_split := hsum_term.sum_add_tsum_compl (s := fs)
    change ∑ n ∈ fs, term n + ∑' n : {n : ℤ | n ∉ fs}, term n.1 = ∑' n : ℤ, term n at hsum_split
    rw [sub_neg_eq_add, hsum_split, norm_neg,
      Finset.sum_pair (by simp only [n₁]; split_ifs <;> norm_num)] at htri
    linarith [(norm_tsum_le_tsum_norm (hsum_term.norm.subtype _)).trans htail_le]
  rw [hshift_eq, norm_mul, mul_right_comm]
  exact (mul_le_mul hpref_lb htot_lb (by positivity) (by positivity)).trans_eq' (mul_comm _ _)

/-- **Lemma 4 (`\label{lemma2}`, downward openness, `L844`–`L856`)**: if `Z` is a sampling set
for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`, then `Z` remains a sampling set
for `\mathcal{F}_{\infty,\nu}^{\alpha - \varepsilon}(\mathbb{C}/\mathbb{Z})` for all sufficiently
small `\varepsilon > 0`. -/
theorem IsCylinderFockInfSamplingSet.exists_sub_epsilon {α ν : ℝ} (hα : 0 < α) {Z : Set ℂ}
    (hZ : IsCylinderFockInfSamplingSet α ν Z) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → 0 < α - ε → IsCylinderFockInfSamplingSet (α - ε) ν Z := by
  have hZ_sub : Z ⊆ cylinderStrip := ((isCylinderFockInfSamplingSet_def α ν Z).mp hZ).1
  let w_α : ℂ := ((ν * π / α : ℝ) : ℂ) * I
  obtain ⟨_, M, hM, hSamp0⟩ := (isCylinderFockInfSamplingSet_def _ _ _).mp
    ((isCylinderFockInfSamplingSet_nuZero_iff hα hZ_sub).mp hZ)
  refine ⟨min α 1, lt_min hα zero_lt_one, fun ε hε_pos hε_lt hα₁ ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_right α 1); let α₁ : ℝ := α - ε
  obtain ⟨hΘ₀_mem, hΘ₀_norm⟩ := memCylinderFockInf_fockThetaMultiplier hε_pos
  let Θ₀ : ℂ → ℂ := fockThetaMultiplier ε; let Θ₁ : ℂ → ℂ := cylinderWeylRaw ε (1 / 2 : ℂ) Θ₀
  have hΘ₁_raw := memCylinderFockInf_cylinderWeylRaw hΘ₀_mem (1 / 2 : ℂ)
  have hΘ₁_mem : MemCylinderFockInf ε 0 Θ₁ := by convert hΘ₁_raw.1 using 2; simp
  let C_θ : ℝ := 2 + 2 / (1 - rExp (-(π ^ 2 / ε)))
  have hc_θ := one_sub_exp_neg_pos (div_pos (sq_pos_of_pos Real.pi_pos) hε_pos)
  have hC_θ : 0 < C_θ := by dsimp [C_θ]; positivity
  let c_lo : ℝ := (1 / 2) * rExp (-π ^ 2 / (4 * ε)); have hc_lo : 0 < c_lo := by positivity
  let μ : ℝ := -ν * (ε / α₁); let w_μ : ℂ := ((-μ * π / α : ℝ) : ℂ) * I
  let S₀ : Set ℂ := Papers.arxiv_2412_21094.reduceStripShift w_α Z
  let Z_μ : Set ℂ := Papers.arxiv_2412_21094.reduceStripShift w_μ S₀
  have hZμ_eq : Z_μ = Papers.arxiv_2412_21094.reduceStripShift
      (((ν * π / α₁ : ℝ) : ℂ) * I) Z := by
    dsimp [Z_μ, S₀]; rw [reduceStripShift_reduceStripShift]; congr 1
    dsimp [w_α, w_μ, μ, α₁]; rw [← add_mul, ← ofReal_add]; congr 2
    field_simp [hα.ne', hα₁.ne']; ring
  have hZμ_img : Z_μ = (fun z : ℂ ↦ z + w_μ) '' S₀ :=
    reduceStripShift_eq_image_add (reduceStripShift_subset_cylinderStrip w_α Z) (by simp [w_μ])
  let w_θ : ℂ := (((α₁ / ε : ℝ) * w_μ.im : ℝ) : ℂ) * I
  rw [isCylinderFockInfSamplingSet_nuZero_iff hα₁ hZ_sub, ← hZμ_eq]
  refine (isCylinderFockInfSamplingSet_def _ _ _).mpr
    ⟨reduceStripShift_subset_cylinderStrip _ _, (M * C_θ) / c_lo, by positivity, fun F hF ↦ ?_⟩
  let F₁ : ℂ → ℂ := cylinderWeylRaw α₁ (-w_μ) F
  have hF₁_mem := (memCylinderFockInf_cylinderWeylRaw hF (-w_μ)).1
  have hpt_eq : ∀ (Θ : ℂ → ℂ) (z : ℂ),
      ‖F₁ z * cylinderWeylRaw ε w_θ Θ z‖ * wgt α z =
        (‖F (z + w_μ)‖ * wgt α₁ (z + w_μ)) * (‖Θ (z - w_θ)‖ * wgt ε (z - w_θ)) := fun Θ z ↦ by
    dsimp only [wgt, rExp]
    rw [norm_mul, show -(α / 2) * ‖z‖ ^ 2 = -(α₁ / 2) * ‖z‖ ^ 2 + -(ε / 2) * ‖z‖ ^ 2 by
      dsimp [α₁]; ring, Real.exp_add]
    have h1 : ‖F₁ z‖ * rExp (-(α₁ / 2) * ‖z‖ ^ 2) =
        ‖F (z + w_μ)‖ * rExp (-(α₁ / 2) * ‖z + w_μ‖ ^ 2) := by
      simpa [F₁, sub_neg_eq_add] using norm_cylinderWeylRaw_mul_exp α₁ (-w_μ) F z
    have h2 : ‖cylinderWeylRaw ε w_θ Θ z‖ * rExp (-(ε / 2) * ‖z‖ ^ 2) =
        ‖Θ (z - w_θ)‖ * rExp (-(ε / 2) * ‖z - w_θ‖ ^ 2) := norm_cylinderWeylRaw_mul_exp ε w_θ Θ z
    calc (‖F₁ z‖ * ‖cylinderWeylRaw ε w_θ Θ z‖) *
          (rExp (-(α₁ / 2) * ‖z‖ ^ 2) * rExp (-(ε / 2) * ‖z‖ ^ 2))
        = (‖F₁ z‖ * rExp (-(α₁ / 2) * ‖z‖ ^ 2)) *
            (‖cylinderWeylRaw ε w_θ Θ z‖ * rExp (-(ε / 2) * ‖z‖ ^ 2)) := by ring
      _ = _ := by rw [h1, h2]
  have hmul_mem : ∀ (Θ : ℂ → ℂ), MemCylinderFockInf ε 0 Θ → cylinderFockInfNorm ε Θ ≤ C_θ →
      MemCylinderFockInf α 0 (fun z ↦ F₁ z * cylinderWeylRaw ε w_θ Θ z) ∧
        cylinderSampleInfNorm α S₀ (fun z ↦ F₁ z * cylinderWeylRaw ε w_θ Θ z) ≤
          C_θ * cylinderSampleInfNorm α₁ Z_μ F := fun Θ hΘ hΘ_bd ↦ by
    have hΘw_raw := memCylinderFockInf_cylinderWeylRaw hΘ w_θ
    have hqp : IsCylinderQuasiPeriodic α 0 (fun z ↦ F₁ z * cylinderWeylRaw ε w_θ Θ z) :=
      fun z k ↦ by
        dsimp only [F₁]; rw [hF₁_mem.2.1 z k, hΘw_raw.1.2.1 z k, mul_mul_mul_comm,
          ← Complex.exp_add]
        congr 1; refine congrArg cExp ?_; simp only [neg_im, w_θ, mul_im, ofReal_re, ofReal_im,
          I_re, I_im, mul_one, mul_zero, add_zero, α₁]; push_cast; field_simp [hε_pos.ne',
          Real.pi_pos.ne']; ring
    have hG_mem : MemCylinderFockInf α 0 (fun z ↦ F₁ z * cylinderWeylRaw ε w_θ Θ z) :=
      ⟨hF₁_mem.1.mul hΘw_raw.1.1, hqp, ⟨cylinderFockInfNorm α₁ F * C_θ, by
        rintro _ ⟨z, _, rfl⟩; dsimp only; rw [hpt_eq]
        exact mul_le_mul (hF.norm_mul_exp_le _) ((hΘ.norm_mul_exp_le _).trans hΘ_bd)
          (by positivity) (cylinderFockInfNorm_nonneg _ _)⟩⟩
    refine ⟨hG_mem, ?_⟩
    by_cases hne : S₀.Nonempty
    · rw [cylinderSampleInfNorm_def]
      refine Real.sSup_le ?_ (mul_nonneg hC_θ.le (cylinderSampleInfNorm_nonneg _ _ _))
      rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hpt_eq, mul_comm C_θ]
      exact mul_le_mul
        (norm_mul_exp_le_cylinderSampleInfNorm (reduceStripShift_subset_cylinderStrip _ _) hF
          (by change z + w_μ ∈ Z_μ; rw [hZμ_img]; exact ⟨z, hz, rfl⟩))
        ((hΘ.norm_mul_exp_le _).trans hΘ_bd) (by positivity) (cylinderSampleInfNorm_nonneg _ _ _)
    · rw [not_nonempty_iff_eq_empty] at hne
      simp only [cylinderSampleInfNorm_def, hne, Set.image_empty, Real.sSup_empty]
      exact mul_nonneg hC_θ.le (cylinderSampleInfNorm_nonneg _ _ _)
  obtain ⟨hG₀_mem, hG₀_samp⟩ := hmul_mem Θ₀ hΘ₀_mem hΘ₀_norm
  obtain ⟨hG₁_mem, hG₁_samp⟩ := hmul_mem Θ₁ hΘ₁_mem (hΘ₁_raw.2.trans_le hΘ₀_norm)
  rw [cylinderFockInfNorm_def]
  refine Real.sSup_le ?_ (mul_nonneg (by positivity) (cylinderSampleInfNorm_nonneg _ _ _))
  rintro _ ⟨z₀, _, rfl⟩; let z : ℂ := z₀ - w_μ; have hzw : z + w_μ = z₀ := sub_add_cancel z₀ w_μ
  have hpt_bd : ∀ (Θ : ℂ → ℂ), MemCylinderFockInf α 0 (fun w ↦ F₁ w * cylinderWeylRaw ε w_θ Θ w) →
      cylinderSampleInfNorm α S₀ (fun w ↦ F₁ w * cylinderWeylRaw ε w_θ Θ w) ≤
        C_θ * cylinderSampleInfNorm α₁ Z_μ F →
      (‖F z₀‖ * wgt α₁ z₀) * (‖Θ (z - w_θ)‖ * wgt ε (z - w_θ)) ≤
        M * (C_θ * cylinderSampleInfNorm α₁ Z_μ F) := fun Θ hG_m hG_s ↦ by
    have h1 := (hG_m.norm_mul_exp_le z).trans
      ((hSamp0 _ hG_m).trans (mul_le_mul_of_nonneg_left hG_s hM.le))
    rw [hpt_eq, hzw] at h1; exact h1
  have hprod_le : (‖F z₀‖ * wgt α₁ z₀) * c_lo ≤ M * (C_θ * cylinderSampleInfNorm α₁ Z_μ F) := by
    by_cases hcos : 0 ≤ Real.cos (2 * π * (z - w_θ).re)
    · exact (mul_le_mul_of_nonneg_left (fockThetaMultiplier_cos_nonneg_lb hε_pos hε1 hcos)
        (by positivity)).trans (hpt_bd Θ₀ hG₀_mem hG₀_samp)
    · push Not at hcos
      have hcos' : 0 ≤ Real.cos (2 * π * ((z - w_θ) - (1 / 2 : ℂ)).re) := by
        rw [show 2 * π * ((z - w_θ) - (1 / 2 : ℂ)).re = 2 * π * (z - w_θ).re - π by simp; ring,
          Real.cos_sub_pi]; linarith
      have hθ1 : c_lo ≤ ‖Θ₁ (z - w_θ)‖ * wgt ε (z - w_θ) := by
        rw [norm_cylinderWeylRaw_mul_exp]; exact fockThetaMultiplier_cos_nonneg_lb hε_pos hε1 hcos'
      exact (mul_le_mul_of_nonneg_left hθ1 (by positivity)).trans (hpt_bd Θ₁ hG₁_mem hG₁_samp)
  dsimp only; rw [div_mul_eq_mul_div, le_div_iff₀ hc_lo]; exact hprod_le.trans_eq (by ring)

/-! ### 4. Theorem 4 (`\label{SampInf}`): Necessary Beurling Density in `F_{\infty,\nu}^\alpha` -/

private lemma fockShiftMode_norm_mul_exp {α' : ℝ} (hα' : 0 < α') (κ : ℝ) (k : ℤ) (z : ℂ) :
    ‖(rExp (-(π ^ 2 / α') * ((k : ℝ) + κ) ^ 2) : ℝ) *
        cExp (((α' / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (((k : ℝ) + κ : ℝ) : ℂ) * z)‖ * wgt α' z =
      rExp (-α' * (z.im + (π / α') * ((k : ℝ) + κ)) ^ 2) := by
  have hre : (((α' / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (((k : ℝ) + κ : ℝ) : ℂ) * z).re +
      -(α' / 2) * ‖z‖ ^ 2 = -2 * π * ((k : ℝ) + κ) * z.im - α' * z.im ^ 2 := by
    simpa only [intCast_re, intCast_im, ofReal_add, ofReal_intCast] using
      fockMode_re_add_weight α' κ k z
  rw [norm_mul, norm_ofReal_nn (Real.exp_pos _).le, Complex.norm_exp, mul_assoc, ← Real.exp_add,
    hre, ← Real.exp_add]
  congr 1; field_simp [hα'.ne']; ring

private lemma memCylinderFockInf_fockShiftMode_sum {α' κ : ℝ} (hα' : 0 < α') {J : Finset ℤ}
    (a : J → ℂ) :
    let ψ : ℤ → ℂ → ℂ := fun k z ↦ ((rExp (-(π ^ 2 / α') * ((k : ℝ) + κ) ^ 2) : ℝ) : ℂ) *
        cExp (((α' / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (((k : ℝ) + κ : ℝ) : ℂ) * z)
    (∀ k : ℤ, MemCylinderFockInf α' κ (ψ k)) ∧
      MemCylinderFockInf α' κ (fun z ↦ ∑ k : J, a k * ψ k.1 z) := by
  intro ψ
  have hψ : ∀ k : ℤ, MemCylinderFockInf α' κ (ψ k) := fun k ↦ by
    convert memCylinderFockInf_fockMode hα' ((rExp (-(π ^ 2 / α') * ((k : ℝ) + κ) ^ 2) : ℝ) : ℂ)
      k (ν := κ) using 2
    dsimp [ψ, fMode]; push_cast; ring
  refine ⟨hψ, Differentiable.fun_sum fun k _ ↦ (hψ k.1).1.const_mul _, fun z m ↦ ?_,
    ⟨∑ k : J, ‖a k‖ * cylinderFockInfNorm α' (ψ k.1), by
      rintro _ ⟨z, _, rfl⟩
      refine ((mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq
        (Finset.sum_mul Finset.univ _ _)).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hψ k.1).norm_mul_exp_le z) (norm_nonneg _)⟩⟩
  dsimp only; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(hψ k.1).2.1 z m]; ring

private lemma fockShiftMode_L2_lower_bound {α' κ r δ_gap : ℝ} (hα' : 0 < α') (hr : 4 ≤ r)
    (_hδ_pos : 0 < δ_gap) (hr_gap : 4 * (π / α' + 1) ≤ δ_gap * r) {J : Finset ℤ} {a : J → ℂ}
    (ha_sq : ∑ k : J, ‖a k‖ ^ 2 = 1)
    (hy_bd : ∀ k : J, |-(π / α') * ((k.1 : ℝ) + κ)| ≤ r / 2 - δ_gap * r) :
    let ψ : ℤ → ℂ → ℂ := fun k z ↦ ((rExp (-(π ^ 2 / α') * ((k : ℝ) + κ) ^ 2) : ℝ) : ℂ) *
        cExp (((α' / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (((k : ℝ) + κ : ℝ) : ℂ) * z)
    2 * rExp (-2 * α') ≤ (cylinderFockInfNorm α' (fun z ↦ ∑ k : J, a k * ψ k.1 z)) ^ 2 * r := by
  intro ψ
  let G : ℂ → ℂ := fun z ↦ ∑ k : J, a k * ψ k.1 z
  have hG_mem : MemCylinderFockInf α' κ G := (memCylinderFockInf_fockShiftMode_sum hα' a).2
  let box : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Icc (-r / 2) (r / 2)
  let f_box : ℝ × ℝ → ℝ := fun p ↦
    ‖G ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 * rExp (-α' * ‖(p.1 : ℂ) + (p.2 : ℂ) * I‖ ^ 2)
  have hint_box : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ × ℝ → E),
      Continuous g → IntegrableOn g box := fun g hg ↦
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Subset.rfl)
  have hlin_c : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
    (continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hub : (∫ p in box, f_box p) ≤ (cylinderFockInfNorm α' G) ^ 2 * r := by
    have hpt : ∀ p ∈ box, f_box p ≤ (cylinderFockInfNorm α' G) ^ 2 := fun ⟨x, y⟩ _ ↦ by
      rw [show f_box (x, y) = (‖G ((x : ℂ) + (y : ℂ) * I)‖ * wgt α' ((x : ℂ) + (y : ℂ) * I)) ^ 2
        by dsimp [f_box, wgt]; rw [exp_wt_sq]]
      exact pow_le_pow_left₀ (by positivity) (hG_mem.norm_mul_exp_le _) 2
    have hvol : volume.real box = r := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
        sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, one_mul,
        ENNReal.toReal_ofReal (by linarith)]; ring
    have hf_cont : Continuous f_box := ((hG_mem.1.continuous.comp hlin_c).norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (hlin_c.norm.pow 2)))
    calc (∫ p in box, f_box p) ≤ ∫ _ in box, (cylinderFockInfNorm α' G) ^ 2 :=
          setIntegral_mono_on (hint_box f_box hf_cont)
            (integrableOn_const (hs := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
              exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
            (measurableSet_Ico.prod measurableSet_Icc) hpt
      _ = (cylinderFockInfNorm α' G) ^ 2 * r := by
          simp [MeasureTheory.integral_const, hvol, mul_comm]
  let y_k : ℤ → ℝ := fun k ↦ -(π / α') * ((k : ℝ) + κ)
  have hy_int_lb : ∀ k : J, 2 * rExp (-2 * α') ≤
      ∫ y in Icc (-r / 2) (r / 2), rExp (-2 * α' * (y - y_k k.1) ^ 2) := fun k ↦ by
    let subI : Set ℝ := Icc (y_k k.1 - 1) (y_k k.1 + 1)
    have hsub : subI ⊆ Icc (-r / 2) (r / 2) := fun y hy ↦ by
      have hyb := abs_le.mp (hy_bd k); have : (1 : ℝ) ≤ δ_gap * r := by
        nlinarith [div_pos Real.pi_pos hα']
      exact ⟨by linarith [hy.1, hyb.1], by linarith [hy.2, hyb.2]⟩
    have hint_sub : IntegrableOn (fun y ↦ rExp (-2 * α' * (y - y_k k.1) ^ 2))
        (Icc (-r / 2) (r / 2)) := Continuous.integrableOn_Icc (by fun_prop)
    have hvol_sub : volume.real subI = 2 := by
      dsimp [subI]; rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; ring
    calc 2 * rExp (-2 * α') = ∫ _ in subI, rExp (-2 * α') := by simp [hvol_sub]
      _ ≤ ∫ y in subI, rExp (-2 * α' * (y - y_k k.1) ^ 2) :=
          setIntegral_mono_on (integrableOn_const (hs := by
              dsimp [subI]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            (hint_sub.mono_set hsub) measurableSet_Icc fun y hy ↦ Real.exp_le_exp.mpr
              (by nlinarith [hα', (by nlinarith [hy.1, hy.2] : (y - y_k k.1) ^ 2 ≤ 1)])
      _ ≤ ∫ y in Icc (-r / 2) (r / 2), rExp (-2 * α' * (y - y_k k.1) ^ 2) :=
          setIntegral_mono_set hint_sub (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (Eventually.of_forall hsub)
  let g_c : J → ℝ × ℝ → ℂ := fun k p ↦ a k * ψ k.1 ((p.1 : ℂ) + (p.2 : ℂ) * I) *
    ((wgt α' ((p.1 : ℂ) + (p.2 : ℂ) * I) : ℝ) : ℂ)
  have hf_re : ∀ p : ℝ × ℝ, f_box p = (∑ k : J, ∑ m : J, conj (g_c k p) * g_c m p).re := fun p ↦ by
    have hsum_eq : (∑ k : J, g_c k p) =
        G ((p.1 : ℂ) + (p.2 : ℂ) * I) * ((wgt α' ((p.1 : ℂ) + (p.2 : ℂ) * I) : ℝ) : ℂ) := by
      dsimp [G, g_c]; rw [Finset.sum_mul]
    have hnorm_sq : ‖∑ k : J, g_c k p‖ ^ 2 = (∑ k : J, ∑ m : J, conj (g_c k p) * g_c m p).re := by
      have hcm : ((normSq (∑ k : J, g_c k p) : ℝ) : ℂ) =
          starRingEnd ℂ (∑ k : J, g_c k p) * (∑ k : J, g_c k p) := by
        apply Complex.ext <;> simp [normSq_apply]; ring
      rw [Complex.sq_norm, ← ofReal_re (normSq _), hcm]
      congr 1; simp only [map_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [← hnorm_sq, hsum_eq, norm_mul, norm_ofReal_nn (Real.exp_pos _).le]
    dsimp only [f_box, wgt, rExp]
    exact (exp_wt_sq α' (‖G ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) (‖(p.1 : ℂ) + (p.2 : ℂ) * I‖ ^ 2)).symm
  have hpair_int : ∀ k m : J, (∫ p in box, conj (g_c k p) * g_c m p) =
      if k = m then ((‖a k‖ ^ 2 * ∫ y in Icc (-r / 2) (r / 2),
        rExp (-2 * α' * (y - y_k k.1) ^ 2) : ℝ) : ℂ) else 0 := fun k m ↦ by
    have hint_km : IntegrableOn (fun p ↦ conj (g_c k p) * g_c m p) box :=
      hint_box _ (by dsimp [g_c, ψ]; fun_prop)
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]
      have hint_km' : IntegrableOn (fun p ↦ conj (g_c k p) * g_c k p)
          (Ico (0 : ℝ) 1 ×ˢ Icc (-r / 2) (r / 2)) (volume.prod volume) :=
        Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_km
      change (∫ p in Ico (0 : ℝ) 1 ×ˢ Icc (-r / 2) (r / 2), conj (g_c k p) * g_c k p) = _
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_km']
      have hinner : ∀ x : ℝ, (∫ y in Icc (-r / 2) (r / 2), conj (g_c k (x, y)) * g_c k (x, y)) =
          ((‖a k‖ ^ 2 * ∫ y in Icc (-r / 2) (r / 2),
            rExp (-2 * α' * (y - y_k k.1) ^ 2) : ℝ) : ℂ) := fun x ↦ by
        have hpt : ∀ y : ℝ, conj (g_c k (x, y)) * g_c k (x, y) =
            ((‖a k‖ ^ 2 * rExp (-2 * α' * (y - y_k k.1) ^ 2) : ℝ) : ℂ) := fun y ↦ by
          rw [conj_mul', ← ofReal_pow]; congr 1; dsimp [g_c]
          rw [norm_mul, norm_mul, norm_ofReal_nn (Real.exp_pos _).le, mul_pow, mul_pow, mul_assoc]
          congr 1
          have h1 := congrArg (fun t ↦ t ^ 2)
            (fockShiftMode_norm_mul_exp hα' κ k.1 ((x : ℂ) + (y : ℂ) * I))
          dsimp only [wgt, rExp, cExp] at h1 ⊢
          rw [exp_wt_sq, ← Real.exp_nat_mul] at h1
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
            add_zero, zero_add, Nat.cast_ofNat] at h1
          dsimp only [ψ, cExp]
          calc _ = ‖(rExp (-(π ^ 2 / α') * ((k.1 : ℝ) + κ) ^ 2) : ℝ) * cExp (((α' / 2 : ℝ) : ℂ) *
                ((x : ℂ) + (y : ℂ) * I) ^ 2 + 2 * π * I * (((k.1 : ℝ) + κ : ℝ) : ℂ) *
                ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 * rExp (-α' * ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2) := by
                dsimp only [rExp, cExp]; rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
            _ = _ := by dsimp only [rExp, cExp]; exact h1.trans (by dsimp [y_k]; congr 1; ring)
        simp_rw [hpt, ofReal_mul]; rw [integral_const_mul]; congr 1; exact integral_ofReal
      simp_rw [hinner]
      rw [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico]
      norm_num
    · simp only [hkm, ↓reduceIte]
      have hint_swap : IntegrableOn (fun p : ℝ × ℝ ↦ conj (g_c k p.swap) * g_c m p.swap)
          (Icc (-r / 2) (r / 2) ×ˢ Ico (0 : ℝ) 1) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact ((by dsimp [g_c, ψ]; fun_prop : Continuous fun p : ℝ × ℝ ↦
          conj (g_c k p.swap) * g_c m p.swap).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Subset.rfl Ico_subset_Icc_self)
      change (∫ p in Ico (0 : ℝ) 1 ×ˢ Icc (-r / 2) (r / 2), conj (g_c k p) * g_c m p) = 0
      rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_swap (μ := volume) (ν := volume)
        (Ico (0 : ℝ) 1) (Icc (-r / 2) (r / 2)) (fun p : ℝ × ℝ ↦ conj (g_c k p) * g_c m p),
        MeasureTheory.setIntegral_prod _ hint_swap]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
      have hne : ((m.1 : ℂ) - (k.1 : ℂ)) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (fun h ↦ hkm (Subtype.ext h.symm))
      have hc0 : (2 * π * I * ((m.1 - k.1 : ℤ) : ℂ)) ≠ 0 := by
        push_cast; simp [Real.pi_ne_zero, I_ne_zero, hne]
      have hpt : ∀ x : ℝ, conj (g_c k (x, y)) * g_c m (x, y) =
          (conj (g_c k (0, y)) * g_c m (0, y)) *
          cExp ((2 * π * I * ((m.1 - k.1 : ℤ) : ℂ)) * (x : ℂ)) := fun x ↦ by
        dsimp [g_c, ψ, wgt, rExp, cExp]
        simp only [map_mul, conj_ofReal, ← exp_conj, zero_add]
        have hconj_e : ∀ w : ℝ, starRingEnd ℂ (((α' / 2 : ℝ) : ℂ) * ((w : ℂ) + (y : ℂ) * I) ^ 2 +
            2 * π * I * (((k.1 : ℝ) + κ : ℝ) : ℂ) * ((w : ℂ) + (y : ℂ) * I)) =
            ((α' / 2 : ℝ) : ℂ) * ((w : ℂ) - (y : ℂ) * I) ^ 2 -
              2 * π * I * (((k.1 : ℝ) + κ : ℝ) : ℂ) * ((w : ℂ) - (y : ℂ) * I) := fun w ↦ by
          simp only [map_add, map_mul, map_pow, conj_ofReal, conj_I, map_ofNat]; ring
        have hconj_e0 : starRingEnd ℂ (((α' / 2 : ℝ) : ℂ) * ((y : ℂ) * I) ^ 2 +
            2 * π * I * (((k.1 : ℝ) + κ : ℝ) : ℂ) * ((y : ℂ) * I)) =
            ((α' / 2 : ℝ) : ℂ) * (-(y : ℂ) * I) ^ 2 -
              2 * π * I * (((k.1 : ℝ) + κ : ℝ) : ℂ) * (-(y : ℂ) * I) := by
          simpa [ofReal_zero] using hconj_e 0
        rw [c_sq_norm_re_im x y, show ‖(y : ℂ) * I‖ ^ 2 = y ^ 2 by simp,
          hconj_e x, hconj_e0]
        simp only [ofReal_exp, ← Complex.exp_add, mul_assoc]
        have hmul_comb : ∀ c1 c2 e1 e2 e3 e4 : ℂ,
            c1 * (cExp e1 * (c2 * cExp e2)) = c1 * (cExp e3 * (c2 * cExp e4)) ↔
              c1 * c2 * cExp (e1 + e2) = c1 * c2 * cExp (e3 + e4) := fun c1 c2 e1 e2 e3 e4 ↦ by
          dsimp only [cExp]; rw [Complex.exp_add, Complex.exp_add]; ring_nf
        rw [hmul_comb]; congr 1
        dsimp only [cExp]; congr 1; push_cast; ring_nf
      change (∫ x in Ico (0 : ℝ) 1, conj (g_c k (x, y)) * g_c m (x, y)) = 0
      rw [setIntegral_congr_fun measurableSet_Ico fun x _ ↦ hpt x, integral_const_mul,
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_exp_mul_complex hc0]
      have hexp : Complex.exp ((2 * π * I * ((m.1 - k.1 : ℤ) : ℂ)) * (1 : ℝ)) = 1 := by
        simpa [mul_comm] using exp_int_mul_two_pi_mul_I (m.1 - k.1)
      rw [hexp, ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]
  have hint_sum : ∀ (s : Finset J) (φ : J → ℝ × ℝ → ℂ), (∀ i ∈ s, IntegrableOn (φ i) box) →
      (∫ p in box, ∑ i ∈ s, φ i p) = ∑ i ∈ s, ∫ p in box, φ i p := fun s φ hφ ↦
    integral_finsetSum s fun i hi ↦ hφ i hi
  have hlb : 2 * rExp (-2 * α') ≤ ∫ p in box, f_box p := by
    have hbox_eq : (∫ p in box, f_box p) =
        reCLM (∫ p in box, ∑ k : J, ∑ m : J, conj (g_c k p) * g_c m p) := by
      rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Icc) fun p _ ↦ hf_re p,
        ← reCLM.integral_comp_comm (hint_box _ (by dsimp [g_c, ψ]; fun_prop))]; rfl
    rw [hbox_eq, hint_sum _ _ fun k _ ↦ hint_box _ (by dsimp [g_c, ψ]; fun_prop)]
    have hswap_int : (∑ k : J, ∫ p in box, ∑ m : J, conj (g_c k p) * g_c m p) =
        ∑ k : J, ∑ m : J, ∫ p in box, conj (g_c k p) * g_c m p :=
      Finset.sum_congr rfl fun k _ ↦ hint_sum _ _ fun m _ ↦ hint_box _ (by dsimp [g_c, ψ]; fun_prop)
    rw [hswap_int]; simp_rw [hpair_int]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, reCLM_apply, map_sum, ofReal_re]
    calc 2 * rExp (-2 * α') = ∑ k : J, ‖a k‖ ^ 2 * (2 * rExp (-2 * α')) := by
          rw [← Finset.sum_mul, ha_sq, one_mul]
      _ ≤ ∑ k : J, ‖a k‖ ^ 2 * ∫ y in Icc (-r / 2) (r / 2), rExp (-2 * α' * (y - y_k k.1) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy_int_lb k) (sq_nonneg _)
  exact hlb.trans hub

private lemma beurling_vanishing_contradiction {α' M β r : ℝ} (hα' : 0 < α') (_hM : 0 < M)
    (hβ_nn : 0 ≤ β) (hβ_lt : β < α' / π) {Z₂ : Set ℂ} (hZ₂_bdd : HasBoundedStripCounts Z₂)
    (hZ₂_samp : ∀ G : ℂ → ℂ, MemCylinderFockInf α' 0 G →
      cylinderFockInfNorm α' G ≤ M * cylinderSampleInfNorm α' Z₂ G)
    (w : ℂ) (hr : 4 ≤ r) (hr_gap : 4 * (π / α' + 1) ≤ ((1 - (π / α') * β) / 4) * r)
    (hr_exp : M ^ 2 * (β * r + 3) * r * rExp (-2 * α' * (((1 - (π / α') * β) / 4) * r) ^ 2) <
      2 * rExp (-2 * α'))
    (hcount : ((Z₂ ∩ stripRect w r).ncard : ℝ) < β * r) : False := by
  classical
  have hZ₂_sub : Z₂ ⊆ cylinderStrip := ((hasBoundedStripCounts_def Z₂).mp hZ₂_bdd).1
  let u : ℂ := ((w.im : ℝ) : ℂ) * I
  let Z_u : Set ℂ := Papers.arxiv_2412_21094.reduceStripShift (-u) Z₂
  have hZu_eq : Z_u = (fun z : ℂ ↦ z - u) '' Z₂ :=
    reduceStripShift_eq_image_sub hZ₂_sub (by simp [u])
  have hZu_sub : Z_u ⊆ cylinderStrip := reduceStripShift_subset_cylinderStrip (-u) Z₂
  have hZu_fin : (Z_u ∩ stripRect 0 r).Finite := by
    rw [hZu_eq]
    refine (hZ₂_bdd.finite_inter_stripRect w r).image (fun z ↦ z - u) |>.subset fun ζ hζ ↦ ?_
    obtain ⟨⟨z, hz, rfl⟩, hrect⟩ := hζ
    rw [mem_stripRect_iff] at hrect; obtain ⟨_, hlo, hhi⟩ := hrect
    refine ⟨z, ⟨hz, mem_stripRect_iff.mpr ⟨hZ₂_sub hz, ?_, ?_⟩⟩, rfl⟩ <;>
      · simp only [u, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
          add_zero, zero_im] at hlo hhi ⊢; linarith
  let S : Finset ℂ := hZu_fin.toFinset
  have hS_card_lt : (S.card : ℝ) < β * r := by
    have hnc : S.card = (Z₂ ∩ stripRect w r).ncard := by
      rw [← Set.ncard_eq_toFinset_card _ hZu_fin,
        ncard_reduceStripShift_inter_stripRect hZ₂_sub (-u) 0 r]
      congr 1; ext z; simp only [mem_inter_iff, mem_stripRect_iff, sub_neg_eq_add, zero_add]
      simp [u]
    rwa [hnc]
  let N : ℕ := S.card; let J : Finset ℤ := Finset.Icc (-(N / 2 : ℤ)) ((N / 2 : ℤ) + 1)
  have hJ_card_gt : N < J.card := by dsimp [J]; rw [Int.card_Icc]; omega
  have hJ_card_le : (J.card : ℝ) ≤ β * r + 3 := by
    have h1 : J.card ≤ N + 3 := by dsimp [J]; rw [Int.card_Icc]; omega
    exact_mod_cast (by linarith [show (J.card : ℝ) ≤ (N : ℝ) + 3 by exact_mod_cast h1])
  let κ : ℝ := Int.fract ((α' / π) * u.im)
  let ψ : ℤ → ℂ → ℂ := fun k z ↦ ((rExp (-(π ^ 2 / α') * ((k : ℝ) + κ) ^ 2) : ℝ) : ℂ) *
      cExp (((α' / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (((k : ℝ) + κ : ℝ) : ℂ) * z)
  let T : (J → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun a s ↦ ∑ k : J, a k * ψ k.1 s.1
      map_add' := fun a b ↦ funext fun s ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ funext fun s ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_pi, Fintype.card_coe] at h1
    have h2 : Module.finrank ℂ (LinearMap.range T) ≤ N := by
      simpa [Module.finrank_pi, Fintype.card_coe] using Submodule.finrank_le (LinearMap.range T)
    omega
  have : Nontrivial (LinearMap.ker T) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨a₀, ha₀_ker⟩, ha₀_ne⟩ := exists_ne (0 : LinearMap.ker T)
  have hsum_a₀_pos : 0 < ∑ k : J, ‖a₀ k‖ ^ 2 := by
    by_contra hle; push Not at hle
    exact ha₀_ne (Subtype.ext (funext fun k ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (f := fun j : J ↦ ‖a₀ j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ k)).trans hle) (sq_nonneg _)))))
  let s_norm : ℝ := Real.sqrt (∑ k : J, ‖a₀ k‖ ^ 2)
  have hs_norm : 0 < s_norm := Real.sqrt_pos.mpr hsum_a₀_pos
  let a : J → ℂ := fun k ↦ ((s_norm⁻¹ : ℝ) : ℂ) * a₀ k
  have ha_sq : ∑ k : J, ‖a k‖ ^ 2 = 1 := by
    simp only [a, norm_mul, norm_ofReal_nn (inv_pos.mpr hs_norm).le, mul_pow,
      ← Finset.mul_sum, inv_pow]
    change (Real.sqrt (∑ k : J, ‖a₀ k‖ ^ 2) ^ 2)⁻¹ * ∑ k : J, ‖a₀ k‖ ^ 2 = 1
    rw [Real.sq_sqrt hsum_a₀_pos.le]; exact inv_mul_cancel₀ hsum_a₀_pos.ne'
  let G : ℂ → ℂ := fun z ↦ ∑ k : J, a k * ψ k.1 z
  have hG_van : ∀ z ∈ S, G z = 0 := fun z hz ↦ by
    have h0 := congrFun (LinearMap.mem_ker.mp ha₀_ker) ⟨z, hz⟩
    change ∑ k : J, a₀ k * ψ k.1 z = 0 at h0; change ∑ k : J, a k * ψ k.1 z = 0
    simp only [a, mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  have hG_mem : MemCylinderFockInf α' κ G := (memCylinderFockInf_fockShiftMode_sum hα' a).2
  let δ_gap : ℝ := (1 - (π / α') * β) / 4
  have hδ_gap : 0 < δ_gap := by
    have h1 : (π / α') * β < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hα']
      exact (mul_lt_mul_of_pos_left hβ_lt Real.pi_pos).trans_eq (mul_div_cancel₀ _ Real.pi_pos.ne')
    dsimp [δ_gap]; linarith
  let y_k : ℤ → ℝ := fun k ↦ -(π / α') * ((k : ℝ) + κ)
  have hy_bd : ∀ k : J, |y_k k.1| ≤ r / 2 - δ_gap * r := fun k ↦ by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp k.2
    have hdiv2 : ((N / 2 : ℤ) : ℝ) ≤ (N : ℝ) / 2 := by
      have h0 : (((N / 2 : ℤ) * 2 : ℤ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Int.ediv_mul_le (N : ℤ) (by norm_num : (2 : ℤ) ≠ 0)
      push_cast at h0; linarith
    have h1 : -((N : ℝ) / 2 + 1) ≤ (k.1 : ℝ) := by
      have h0 : (-(N / 2 : ℤ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk1
      linarith
    have h2 : (k.1 : ℝ) ≤ (N : ℝ) / 2 + 1 := by
      have h0 : (k.1 : ℝ) ≤ ((N / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hk2
      linarith
    have hk_abs : |(k.1 : ℝ) + κ| ≤ (β * r) / 2 + 2 := by
      have := Int.fract_nonneg ((α' / π) * u.im); have := (Int.fract_lt_one ((α' / π) * u.im)).le
      dsimp [κ]; rw [abs_le]; constructor <;> linarith
    have hy_eq : |y_k k.1| = (π / α') * |(k.1 : ℝ) + κ| := by
      dsimp [y_k]; rw [abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos hα')]
    have hmul := mul_le_mul_of_nonneg_left hk_abs (div_nonneg Real.pi_pos.le hα'.le)
    have hδ_eq : (π / α') * ((β * r) / 2) = r / 2 - 2 * (δ_gap * r) := by dsimp [δ_gap]; ring
    nlinarith [div_pos Real.pi_pos hα']
  have hG_norm_lb : 2 * rExp (-2 * α') ≤ (cylinderFockInfNorm α' G) ^ 2 * r :=
    fockShiftMode_L2_lower_bound hα' hr hδ_gap hr_gap ha_sq hy_bd
  have hG_samp_sq : (cylinderSampleInfNorm α' Z_u G) ^ 2 ≤
      (β * r + 3) * rExp (-2 * α' * (δ_gap * r) ^ 2) := by
    have hsamp_le : cylinderSampleInfNorm α' Z_u G ≤
        Real.sqrt (β * r + 3) * rExp (-α' * (δ_gap * r) ^ 2) := by
      rw [cylinderSampleInfNorm_def]; refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨ζ, hζ, rfl⟩
      by_cases hζS : ζ ∈ S
      · dsimp only; rw [hG_van ζ hζS]; simp only [norm_zero, zero_mul]; positivity
      · have hζ_out : r / 2 < |ζ.im| := by
          by_contra hle; push Not at hle; have h1 := abs_le.mp hle
          exact hζS (hZu_fin.mem_toFinset.mpr ⟨hζ, mem_stripRect_iff.mpr
            ⟨hZu_sub hζ, by simp [zero_im]; linarith [h1.1], by simp [zero_im]; linarith [h1.2]⟩⟩)
        have hterm_le : ∀ k : J, ‖ψ k.1 ζ‖ * wgt α' ζ ≤ rExp (-α' * (δ_gap * r) ^ 2) := fun k ↦ by
          dsimp [ψ]; rw [fockShiftMode_norm_mul_exp hα']
          refine Real.exp_le_exp.mpr ?_; have hyk := hy_bd k
          have hdiff : δ_gap * r ≤ |ζ.im - y_k k.1| := by
            have := abs_sub_abs_le_abs_sub ζ.im (y_k k.1); linarith
          have hsq : (δ_gap * r) ^ 2 ≤ (ζ.im - y_k k.1) ^ 2 :=
            (sq_abs (ζ.im - y_k k.1)).symm ▸ pow_le_pow_left₀ (by positivity) hdiff 2
          nlinarith
        have hsum_a_le : ∑ k : J, ‖a k‖ ≤ Real.sqrt (β * r + 3) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J)
            (fun _ ↦ (1 : ℝ)) (fun k : J ↦ ‖a k‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul, mul_one, ha_sq] at hcs
          exact ((Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm.trans_le
            (Real.sqrt_le_sqrt hcs)).trans (Real.sqrt_le_sqrt hJ_card_le)
        calc ‖G ζ‖ * wgt α' ζ ≤ ∑ k : J, ‖a k‖ * (‖ψ k.1 ζ‖ * wgt α' ζ) := by
              dsimp only [G]
              refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [norm_mul, mul_assoc]
          _ ≤ (∑ k : J, ‖a k‖) * rExp (-α' * (δ_gap * r) ^ 2) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hterm_le k) (norm_nonneg _)
          _ ≤ Real.sqrt (β * r + 3) * rExp (-α' * (δ_gap * r) ^ 2) :=
              mul_le_mul_of_nonneg_right hsum_a_le (Real.exp_pos _).le
    have hsq := pow_le_pow_left₀ (cylinderSampleInfNorm_nonneg α' Z_u G) hsamp_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul] at hsq
    refine hsq.trans_eq ?_; congr 2; ring
  let H : ℂ → ℂ := cylinderWeylRaw α' u G
  have hH_mem : MemCylinderFockInf α' 0 H := by
    have h1 := (memCylinderFockInf_cylinderWeylRaw hG_mem u).1
    have hnu : κ - (α' / π) * u.im = (0 : ℝ) + ((-⌊(α' / π) * u.im⌋ : ℤ) : ℝ) := by
      change (α' / π) * u.im - (⌊(α' / π) * u.im⌋ : ℝ) - _ = _; push_cast; ring
    rwa [hnu, memCylinderFockInf_add_int_nu] at h1
  have hH_samp_eq : cylinderSampleInfNorm α' Z₂ H = cylinderSampleInfNorm α' Z_u G := by
    have hG_eq : G = cylinderWeylRaw α' (-u) H := funext fun z ↦ by
      have h1 := cylinderWeylRaw_cancel_right α' (-u) G z; rw [neg_neg] at h1; exact h1.symm
    rw [hG_eq]
    exact (cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hH_mem.2.1 (-u) Z₂).symm
  have hSampH := hZ₂_samp H hH_mem
  rw [(memCylinderFockInf_cylinderWeylRaw hG_mem u).2, hH_samp_eq] at hSampH
  have hSampSq : (cylinderFockInfNorm α' G) ^ 2 ≤
      M ^ 2 * ((β * r + 3) * rExp (-2 * α' * (δ_gap * r) ^ 2)) :=
    (pow_le_pow_left₀ (cylinderFockInfNorm_nonneg α' G) hSampH 2).trans_eq (mul_pow _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left hG_samp_sq (sq_nonneg M))
  linarith [show (M ^ 2 * ((β * r + 3) * rExp (-2 * α' * (δ_gap * r) ^ 2))) * r =
    M ^ 2 * (β * r + 3) * r * rExp (-2 * α' * (δ_gap * r) ^ 2) by ring,
    mul_le_mul_of_nonneg_right hSampSq (by linarith : 0 ≤ r)]

/-- Auxiliary contradiction: a sampling set for `F_{\infty,0}^\alpha` with bounded strip counts
cannot have lower Beurling density strictly below `\alpha/\pi`. -/
theorem not_lowerBeurlingDensity_lt_of_sampling_zero {α' : ℝ} (hα' : 0 < α') {Z₂ : Set ℂ}
    (hZ₂_bdd : HasBoundedStripCounts Z₂) (hZ₂_samp0 : IsCylinderFockInfSamplingSet α' 0 Z₂) :
    ¬ cylinderLowerBeurlingDensity Z₂ < α' / π := by
  intro hlt
  obtain ⟨_, M, hM, hZ₂_samp⟩ := (isCylinderFockInfSamplingSet_def α' 0 Z₂).mp hZ₂_samp0
  let β : ℝ := (max 0 (cylinderLowerBeurlingDensity Z₂) + α' / π) / 2
  have hβ_nn : 0 ≤ β := by
    have := le_max_left 0 (cylinderLowerBeurlingDensity Z₂); dsimp [β]; positivity
  have hβ_lt : β < α' / π := by have := max_lt (div_pos hα' Real.pi_pos) hlt; dsimp [β]; linarith
  have hlim_lt : cylinderLowerBeurlingDensity Z₂ < β := by
    have := le_max_right (0 : ℝ) (cylinderLowerBeurlingDensity Z₂); dsimp [β]; linarith
  let δ_gap : ℝ := (1 - (π / α') * β) / 4
  have hδ_gap : 0 < δ_gap := by
    have h1 : (π / α') * β < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hα']
      exact (mul_lt_mul_of_pos_left hβ_lt Real.pi_pos).trans_eq (mul_div_cancel₀ _ Real.pi_pos.ne')
    dsimp [δ_gap]; linarith
  let c_e : ℝ := 2 * α' * δ_gap ^ 2; have hc_e : 0 < c_e := by positivity
  let R_big : ℝ := max 4 (max (4 * (π / α' + 1) / δ_gap)
    (M ^ 2 * (β + 3) * 6 / (c_e ^ 3 * (2 * rExp (-2 * α'))) + 1))
  obtain ⟨C_u, hC_u, hratio_u⟩ := hZ₂_bdd.exists_ratio_bound_on_Ici_one
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun r : ℝ ↦ (cylinderMinRectCount Z₂ r : ℝ) / r) := by
    refine ⟨C_u, fun a ha ↦ ?_⟩; rw [Filter.eventually_map] at ha
    obtain ⟨r, hr1, hra⟩ := ((eventually_ge_atTop (1 : ℝ)).and ha).exists
    have h0 : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
    have hmin_le := cylinderMinRectCount_le_ncard Z₂ r h0
    have hmax_le := ncard_le_cylinderMaxRectCount hZ₂_bdd (by linarith : 0 < r) h0
    have hrat : (cylinderMinRectCount Z₂ r : ℝ) / r ≤ (cylinderMaxRectCount Z₂ r : ℝ) / r :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmin_le.trans hmax_le) (by linarith)
    exact hra.trans (hrat.trans (hratio_u r hr1))
  have hfreq : ∃ᶠ r : ℝ in atTop, (cylinderMinRectCount Z₂ r : ℝ) / r < β := by
    rw [cylinderLowerBeurlingDensity_def] at hlim_lt
    exact frequently_lt_of_liminf_lt (hu := hcob) hlim_lt
  obtain ⟨r, hr_lt, hr_big⟩ := (hfreq.and_eventually (eventually_ge_atTop R_big)).exists
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr_big; have hr_pos : 0 < r := by linarith
  have hr_gap : 4 * (π / α' + 1) ≤ δ_gap * r :=
    ((div_le_iff₀ hδ_gap).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hr_big)).trans_eq
      (mul_comm r δ_gap)
  have hcount_lt : (cylinderMinRectCount Z₂ r : ℝ) < β * r := (div_lt_iff₀ hr_pos).mp hr_lt
  obtain ⟨w, hw_eq⟩ := Nat.sInf_mem (⟨_, ⟨⟨0, mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩⟩,
    rfl⟩⟩ : (Set.range fun w : cylinderStrip ↦ (Z₂ ∩ stripRect w.1 r).ncard).Nonempty)
  have hr_exp :
      M ^ 2 * (β * r + 3) * r * rExp (-2 * α' * (δ_gap * r) ^ 2) < 2 * rExp (-2 * α') := by
    have hpoly : (2 * α' * (δ_gap * r) ^ 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        rExp (2 * α' * (δ_gap * r) ^ 2) :=
      (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * α' * (δ_gap * r) ^ 2) 4).trans' (by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity))
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num,
      show (2 * α' * (δ_gap * r) ^ 2) ^ 3 = c_e ^ 3 * r ^ 6 by dsimp [c_e]; ring] at hpoly
    have hexp_inv : rExp (-2 * α' * (δ_gap * r) ^ 2) ≤ 6 / (c_e ^ 3 * r ^ 6) := by
      rw [show rExp (-2 * α' * (δ_gap * r) ^ 2) = (rExp (2 * α' * (δ_gap * r) ^ 2))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring, div_eq_mul_inv]
      exact (inv_anti₀ (by positivity) hpoly).trans_eq (inv_div _ _)
    have hR3 : M ^ 2 * (β + 3) * 6 / (c_e ^ 3 * (2 * rExp (-2 * α'))) < r := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hr_big; linarith
    have hc_den : 0 < c_e ^ 3 * (2 * rExp (-2 * α')) := by positivity
    calc M ^ 2 * (β * r + 3) * r * rExp (-2 * α' * (δ_gap * r) ^ 2)
        ≤ M ^ 2 * ((β + 3) * r) * r * (6 / (c_e ^ 3 * r ^ 6)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg M)) hr_pos.le) hexp_inv
            (Real.exp_pos _).le (by positivity)
      _ = (M ^ 2 * (β + 3) * 6 / c_e ^ 3) / r ^ 4 := by field_simp [hc_e.ne', hr_pos.ne']
      _ ≤ (M ^ 2 * (β + 3) * 6 / c_e ^ 3) / r := div_le_div_of_nonneg_left (by positivity) hr_pos
          (by simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ r) (by norm_num) : r ^ 1 ≤ r ^ 4))
      _ < 2 * rExp (-2 * α') := by
          rw [div_lt_iff₀ hr_pos, div_lt_iff₀ (pow_pos hc_e 3)]
          have h2 := (div_lt_iff₀ hc_den).mp hR3; nlinarith
  have hle_min : (Z₂ ∩ stripRect w.1 r).ncard ≤ cylinderMinRectCount Z₂ r := by
    dsimp only at hw_eq; rw [le_cylinderMinRectCount_iff]; intro u hu; rw [hw_eq]
    exact Nat.sInf_le ⟨⟨u, hu⟩, rfl⟩
  exact beurling_vanishing_contradiction hα' hM hβ_nn hβ_lt hZ₂_bdd hZ₂_samp w.1 hr4
    hr_gap hr_exp ((Nat.cast_le.mpr hle_min).trans_lt hcount_lt)

/-- **Theorem 4 (`\label{SampInf}`, separated subset extraction, `L635`–`L638`, `L858`–`L983`)**:
every sampling set `Z` for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` contains a
uniformly separated subset `Z' \subseteq Z` with lower Beurling density `D^-(Z') \ge \alpha/\pi`. -/
theorem IsCylinderFockInfSamplingSet.exists_separated_lowerBeurlingDensity_ge
    {α ν : ℝ} (hα : 0 < α) {Z : Set ℂ} (hZ : IsCylinderFockInfSamplingSet α ν Z) :
    ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ α / Real.pi ≤ cylinderLowerBeurlingDensity Z' := by
  obtain ⟨Z', hZ'_sub, hZ'_sep, hZ'_samp⟩ := hZ.exists_isCylinderSeparated_subset hα
  have hZ'_strip : Z' ⊆ cylinderStrip := ((isCylinderFockInfSamplingSet_def α ν Z').mp hZ'_samp).1
  refine ⟨Z', hZ'_sub, hZ'_sep, ?_⟩
  by_contra hlt; push Not at hlt
  let w₀ : ℂ := ((ν * π / α : ℝ) : ℂ) * I
  let Z₂ : Set ℂ := Papers.arxiv_2412_21094.reduceStripShift w₀ Z'
  have hZ₂_samp0 : IsCylinderFockInfSamplingSet α 0 Z₂ :=
    (isCylinderFockInfSamplingSet_nuZero_iff hα hZ'_strip).mp hZ'_samp
  have hZ₂_dens := cylinderLowerBeurlingDensity_reduceStripShift hZ'_strip w₀
  have hZ₂_bdd := hZ'_sep.hasBoundedStripCounts.reduceStripShift hZ'_strip w₀
  exact not_lowerBeurlingDensity_lt_of_sampling_zero hα hZ₂_bdd hZ₂_samp0 (by linarith)

/-- **Theorem 4 (`\label{SampInf}`, lower bound, `L635`–`L638`, `L858`–`L983`)**:
every sampling set `Z` for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` with
bounded strip counts satisfies `D^-(Z) \ge \alpha/\pi`. -/
theorem IsCylinderFockInfSamplingSet.lowerBeurlingDensity_ge
    {α ν : ℝ} (hα : 0 < α) {Z : Set ℂ} (hZ : IsCylinderFockInfSamplingSet α ν Z)
    (hZ_bdd : HasBoundedStripCounts Z) :
    α / Real.pi ≤ cylinderLowerBeurlingDensity Z := by
  obtain ⟨Z', hZ'_sub, _, hZ'_ge⟩ := hZ.exists_separated_lowerBeurlingDensity_ge hα
  exact hZ'_ge.trans (cylinderLowerBeurlingDensity_mono hZ'_sub hZ_bdd)


end Papers.arxiv_2412_21094
