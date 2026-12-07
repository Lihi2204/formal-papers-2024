module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iván Jiménez and Dragan Vukotić, "Non-normable spaces of analytic functions",
arXiv:2407.21212 (v2), https://arxiv.org/abs/2407.21212v2. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2407_21212.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bergman Space Counterexample for $1 / 2 \le p < 1$

Formalizes the first Bergman counterexample family in Section 3.2 of Iván Jiménez and Dragan
Vukotić, *Non-normable spaces of analytic
functions* (`arXiv:2407.21212v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* For `1 / 2 ≤ p < 1` and `ε ≤ 1` with `(1 - p) / p ≤ ε < 2 * (1 - p) / p`, the functions
  `f(z) = (1 + z) ^ (2 - ε) / (1 - z) ^ (2 + ε)` and `g(z) = -f(-z)` belong to
  `Complex.DiskBergmanSpace p` and satisfy `f.quasiNorm + g.quasiNorm < (f + g).quasiNorm`,
  proved via the squaring area change-of-variables identity and the sharp
  power-function threshold.
* Admissibility of the parameter `ε` for every `1 / 2 ≤ p < 1`, together with the characterization
  that `ε = 1` is forced uniquely if and only if `p = 1 / 2`.

## Main declarations

* `Papers.arxiv_2407_21212.differentiableOn_bergmanLargeF`,
  `Papers.arxiv_2407_21212.memLp_bergmanLargeF`,
  `Papers.arxiv_2407_21212.bergmanLargeF`, `Papers.arxiv_2407_21212.bergmanLargeG`,
  `Papers.arxiv_2407_21212.quasiNorm_bergmanLargeG_eq`:
  construction of the pair `(f, g)` in `Complex.DiskBergmanSpace p` and reflection symmetry of its
  quasi-norm.
* `Papers.arxiv_2407_21212.one_sub_sq_cpow_of_mem_ball`,
  `Papers.arxiv_2407_21212.bergmanLargeF_add_bergmanLargeG_apply_of_mem`,
  `Papers.arxiv_2407_21212.two_rpow_mul_bergmanLargeF_quasiNorm_rpow`,
  `Papers.arxiv_2407_21212.bergmanLargeF_add_bergmanLargeG_quasiNorm_rpow_gt`:
  principal-branch algebraic simplification `(f + g)(z) = 8 z (1 + z^2) / (1 - z^2)^{2 + ε}` and
  strict area-integral comparison `(f + g).quasiNorm ^ p > 2 ^ p * f.quasiNorm ^ p`.
* `Papers.arxiv_2407_21212.mul_two_add_lt_two`,
  `Papers.arxiv_2407_21212.bergman_large_p_triangle_inequality_fails`,
  `Papers.arxiv_2407_21212.exists_epsilon_bergman_large_p`,
  `Papers.arxiv_2407_21212.unique_epsilon_bergman_large_p_iff`:
  strict failure of the triangle inequality for `1 / 2 ≤ p < 1` ( in
  Section 3.2) and admissibility properties of `ε`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.21212v2`, Section 3.2,
):
*  (Section 3.2):
  `Papers.arxiv_2407_21212.bergmanLargeF`, `Papers.arxiv_2407_21212.bergmanLargeG`,
  `Papers.arxiv_2407_21212.bergmanLargeF_add_bergmanLargeG_apply_of_mem`,
  `Papers.arxiv_2407_21212.two_rpow_mul_bergmanLargeF_quasiNorm_rpow`,
  `Papers.arxiv_2407_21212.bergmanLargeF_add_bergmanLargeG_quasiNorm_rpow_gt`,
  `Papers.arxiv_2407_21212.mul_two_add_lt_two`,
  `Papers.arxiv_2407_21212.bergman_large_p_triangle_inequality_fails`,
  `Papers.arxiv_2407_21212.exists_epsilon_bergman_large_p`,
  `Papers.arxiv_2407_21212.unique_epsilon_bergman_large_p_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2407_21212

/-! ### Helper Bounds on the Open Unit Disc -/

private lemma one_add_re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (1 + z).re := by
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [add_re, one_re]
  linarith [(abs_lt.mp (hre.trans_lt hz1)).1]

private lemma one_sub_re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (1 - z).re := by
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]
  linarith [(abs_lt.mp (hre.trans_lt hz1)).2]

private lemma one_add_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ∈ slitPlane :=
  Or.inl (one_add_re_pos hz)

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ∈ slitPlane :=
  Or.inl (one_sub_re_pos hz)

private lemma one_add_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 :=
  slitPlane_ne_zero (one_add_mem_slitPlane hz)

private lemma one_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 :=
  slitPlane_ne_zero (one_sub_mem_slitPlane hz)

private lemma sq_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow]
  nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]

private lemma norm_one_add_le_two {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖1 + z‖ ≤ 2 := by
  calc
    ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
    _ ≤ 1 + 1 := by simp [(mem_ball_zero_iff.mp hz).le]
    _ = 2 := by norm_num

/-! ### Section 3.2 (First Family): Range $1 / 2 \le p < 1$ -/

section LargeP

/-- Holomorphicity of `z ↦ (1 + z) ^ (2 - ε) / (1 - z) ^ (2 + ε)` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_bergmanLargeF (ε : ℝ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 + z) ^ ((2 - ε : ℝ) : ℂ) / (1 - z) ^ ((2 + ε : ℝ) : ℂ))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) ^ ((2 - ε : ℝ) : ℂ)) z :=
    ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).cpow_const
      (one_add_mem_slitPlane hz)
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ ((2 + ε : ℝ) : ℂ)) z :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
      (one_sub_mem_slitPlane hz)
  have hden_ne : (1 - z) ^ ((2 + ε : ℝ) : ℂ) ≠ 0 :=
    mt (Complex.cpow_eq_zero_iff _ _).mp fun h ↦ one_sub_ne_zero hz h.1
  exact (hnum.div hden hden_ne).differentiableWithinAt

/-- `L^p(diskAreaMeasure)` membership of `z ↦ (1 + z) ^ (2 - ε) / (1 - z) ^ (2 + ε)` when
`0 < p`, `ε ≤ 2`, and `p * (2 + ε) < 2`. -/
theorem memLp_bergmanLargeF {p : ℝ} (hp0 : 0 < p) {ε : ℝ} (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) :
    MemLp (fun z : ℂ ↦ (1 + z) ^ ((2 - ε : ℝ) : ℂ) / (1 - z) ^ ((2 + ε : ℝ) : ℂ))
      (ENNReal.ofReal p) diskAreaMeasure := by
  have hbase : MemLp (fun z : ℂ ↦ (1 - z) ^ (-((2 + ε : ℝ) : ℂ)))
      (ENNReal.ofReal p) diskAreaMeasure :=
    ((memLp_one_sub_neg_real_iff hp0).mpr hpε).2
  have haesm : AEStronglyMeasurable
      (fun z : ℂ ↦ (1 + z) ^ ((2 - ε : ℝ) : ℂ) / (1 - z) ^ ((2 + ε : ℝ) : ℂ))
      diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_bergmanLargeF ε).continuousOn
  refine hbase.of_le_mul (c := 2 ^ (2 - ε)) haesm ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  have hnum_le : ‖(1 + z) ^ ((2 - ε : ℝ) : ℂ)‖ ≤ 2 ^ (2 - ε) := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_one_add_le_two hz) (by linarith [hε_le])
  rw [norm_div, div_eq_mul_inv, ← norm_inv, ← Complex.cpow_neg]
  exact mul_le_mul_of_nonneg_right hnum_le (norm_nonneg _)

/-- The first counterexample function `f(z) = (1 + z) ^ (2 - ε) / (1 - z) ^ (2 + ε)` in
`Complex.DiskBergmanSpace p` when `0 < p`, `ε ≤ 2`, and `p * (2 + ε) < 2`. -/
def bergmanLargeF (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2) (hpε : p * (2 + ε) < 2) :
    DiskBergmanSpace p :=
  DiskBergmanSpace.mkOfDifferentiableOn p
    (fun z : ℂ ↦ (1 + z) ^ ((2 - ε : ℝ) : ℂ) / (1 - z) ^ ((2 + ε : ℝ) : ℂ))
    (differentiableOn_bergmanLargeF ε) (memLp_bergmanLargeF hp0 hε_le hpε)

/-- Definitional expansion of `bergmanLargeF`. -/
theorem bergmanLargeF_def (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) :
    bergmanLargeF p hp0 ε hε_le hpε =
      DiskBergmanSpace.mkOfDifferentiableOn p
        (fun z : ℂ ↦ (1 + z) ^ ((2 - ε : ℝ) : ℂ) / (1 - z) ^ ((2 + ε : ℝ) : ℂ))
        (differentiableOn_bergmanLargeF ε) (memLp_bergmanLargeF hp0 hε_le hpε) := by
  rfl

@[simp]
theorem bergmanLargeF_apply_of_mem (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanLargeF p hp0 ε hε_le hpε z =
      (1 + z) ^ ((2 - ε : ℝ) : ℂ) / (1 - z) ^ ((2 + ε : ℝ) : ℂ) := by
  rw [bergmanLargeF_def, DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `bergmanLargeF` vanishes. -/
theorem bergmanLargeF_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanLargeF p hp0 ε hε_le hpε z = 0 := by
  rw [bergmanLargeF_def, DiskBergmanSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz]

/-- The companion counterexample function `g(z) = -f(-z) = -(1 - z) ^ (2 - ε) / (1 + z) ^ (2 + ε)`
in `Complex.DiskBergmanSpace p`. -/
def bergmanLargeG (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2) (hpε : p * (2 + ε) < 2) :
    DiskBergmanSpace p :=
  -(compNegBergman p (bergmanLargeF p hp0 ε hε_le hpε))

/-- Definitional expansion of `bergmanLargeG`. -/
theorem bergmanLargeG_def (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) :
    bergmanLargeG p hp0 ε hε_le hpε =
      -(compNegBergman p (bergmanLargeF p hp0 ε hε_le hpε)) := by
  rfl

@[simp]
theorem bergmanLargeG_apply_of_mem (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanLargeG p hp0 ε hε_le hpε z =
      -((1 - z) ^ ((2 - ε : ℝ) : ℂ) / (1 + z) ^ ((2 + ε : ℝ) : ℂ)) := by
  have hneg : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_neg] using hz
  rw [bergmanLargeG_def, DiskBergmanSpace.neg_apply, compNegBergman_apply_of_mem _ _ hz,
    bergmanLargeF_apply_of_mem _ _ _ _ _ hneg, ← sub_eq_add_neg, sub_neg_eq_add]

/-- Outside `Metric.ball (0 : ℂ) 1`, `bergmanLargeG` vanishes. -/
theorem bergmanLargeG_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanLargeG p hp0 ε hε_le hpε z = 0 :=
  (bergmanLargeG p hp0 ε hε_le hpε).apply_of_notMem hz

/-- The Bergman quasi-norm of `bergmanLargeG` coincides with that of `bergmanLargeF`. -/
@[simp]
theorem quasiNorm_bergmanLargeG_eq (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) :
    (bergmanLargeG p hp0 ε hε_le hpε).quasiNorm =
      (bergmanLargeF p hp0 ε hε_le hpε).quasiNorm := by
  rw [bergmanLargeG_def, DiskBergmanSpace.quasiNorm_neg, quasiNorm_compNeg_bergman]

/-- Principal-branch product rule on `Metric.ball (0 : ℂ) 1`: for every `s : ℂ`,
`(1 - z ^ 2) ^ s = (1 + z) ^ s * (1 - z) ^ s`. -/
theorem one_sub_sq_cpow_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : ℂ) :
    (1 - z ^ 2) ^ s = (1 + z) ^ s * (1 - z) ^ s := by
  have h1p_ne : 1 + z ≠ 0 := one_add_ne_zero hz
  have h1m_ne : 1 - z ≠ 0 := one_sub_ne_zero hz
  have h1p_arg : |Complex.arg (1 + z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_add_re_pos hz))
  have h1m_arg : |Complex.arg (1 - z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hz))
  have hIoc : Complex.arg (1 + z) + Complex.arg (1 - z) ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1l, h1u⟩ := abs_lt.mp h1p_arg
    obtain ⟨h2l, h2u⟩ := abs_lt.mp h1m_arg
    exact ⟨by linarith, by linarith⟩
  have hlog : Complex.log ((1 + z) * (1 - z)) = Complex.log (1 + z) + Complex.log (1 - z) :=
    Complex.log_mul h1p_ne h1m_ne hIoc
  have hfac : (1 : ℂ) - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [hfac, Complex.cpow_def_of_ne_zero (mul_ne_zero h1p_ne h1m_ne),
    Complex.cpow_def_of_ne_zero h1p_ne, Complex.cpow_def_of_ne_zero h1m_ne,
    hlog, add_mul, Complex.exp_add]

/-- On `Metric.ball (0 : ℂ) 1`, `(bergmanLargeF + bergmanLargeG) z` simplifies to
`8 * z * (1 + z ^ 2) / (1 - z ^ 2) ^ ((2 + ε : ℝ) : ℂ)`. -/
theorem bergmanLargeF_add_bergmanLargeG_apply_of_mem (p : ℝ) (hp0 : 0 < p) (ε : ℝ)
    (hε_le : ε ≤ 2) (hpε : p * (2 + ε) < 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (bergmanLargeF p hp0 ε hε_le hpε + bergmanLargeG p hp0 ε hε_le hpε) z =
      8 * z * (1 + z ^ 2) / (1 - z ^ 2) ^ ((2 + ε : ℝ) : ℂ) := by
  have h1p_ne : 1 + z ≠ 0 := one_add_ne_zero hz
  have h1m_ne : 1 - z ≠ 0 := one_sub_ne_zero hz
  have ha_ne : (1 + z) ^ ((2 + ε : ℝ) : ℂ) ≠ 0 :=
    mt (Complex.cpow_eq_zero_iff _ _).mp fun h ↦ h1p_ne h.1
  have hb_ne : (1 - z) ^ ((2 + ε : ℝ) : ℂ) ≠ 0 :=
    mt (Complex.cpow_eq_zero_iff _ _).mp fun h ↦ h1m_ne h.1
  rw [DiskBergmanSpace.add_apply, bergmanLargeF_apply_of_mem _ _ _ _ _ hz,
    bergmanLargeG_apply_of_mem _ _ _ _ _ hz, ← sub_eq_add_neg, div_sub_div _ _ hb_ne ha_ne]
  have hpows_p :
      (1 + z) ^ ((2 - ε : ℝ) : ℂ) * (1 + z) ^ ((2 + ε : ℝ) : ℂ) = (1 + z) ^ 4 := by
    rw [← Complex.cpow_add _ _ h1p_ne, show ((2 - ε : ℝ) : ℂ) + ((2 + ε : ℝ) : ℂ) = ((4 : ℕ) : ℂ)
      by push_cast; ring, Complex.cpow_natCast]
  have hpows_m :
      (1 - z) ^ ((2 + ε : ℝ) : ℂ) * (1 - z) ^ ((2 - ε : ℝ) : ℂ) = (1 - z) ^ 4 := by
    rw [mul_comm, ← Complex.cpow_add _ _ h1m_ne,
      show ((2 - ε : ℝ) : ℂ) + ((2 + ε : ℝ) : ℂ) = ((4 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  rw [hpows_p, hpows_m, mul_comm ((1 - z) ^ ((2 + ε : ℝ) : ℂ)),
    ← one_sub_sq_cpow_of_mem_ball hz ((2 + ε : ℝ) : ℂ)]
  congr 1
  ring

/-- Squaring area change-of-variables representation for
`2 ^ p * (bergmanLargeF ...).quasiNorm ^ p`. -/
theorem two_rpow_mul_bergmanLargeF_quasiNorm_rpow (p : ℝ) (hp0 : 0 < p) (ε : ℝ) (hε_le : ε ≤ 2)
    (hpε : p * (2 + ε) < 2) :
    2 ^ p * (bergmanLargeF p hp0 ε hε_le hpε).quasiNorm ^ p =
      2 ^ (p + 1) *
        ∫ z : ℂ, ‖z‖ ^ 2 * ‖1 + z ^ 2‖ ^ ((2 - ε) * p) / ‖1 - z ^ 2‖ ^ ((2 + ε) * p)
          ∂diskAreaMeasure := by
  let f := bergmanLargeF p hp0 ε hε_le hpε
  rw [DiskBergmanSpace.quasiNorm_rpow_eq_integral hp0 f,
    bergman_integral_eq_two_mul_integral_comp_sq hp0 f]
  have hcongr :
      ∫ z : ℂ, ‖f (z ^ 2)‖ ^ p * ‖z‖ ^ 2 ∂diskAreaMeasure =
        ∫ z : ℂ, ‖z‖ ^ 2 * ‖1 + z ^ 2‖ ^ ((2 - ε) * p) / ‖1 - z ^ 2‖ ^ ((2 + ε) * p)
          ∂diskAreaMeasure := by
    refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := sq_mem_ball hz
    change ‖bergmanLargeF p hp0 ε hε_le hpε (z ^ 2)‖ ^ p * ‖z‖ ^ 2 = _
    rw [bergmanLargeF_apply_of_mem _ _ _ _ _ hz2, norm_div, Complex.norm_cpow_real,
      Complex.norm_cpow_real, Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    ring
  have h2p : (2 : ℝ) ^ p * 2 = 2 ^ (p + 1) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  rw [hcongr, ← mul_assoc, h2p]

/-- Strict area-integral comparison `(bergmanLargeF + bergmanLargeG).quasiNorm ^ p >
2 ^ p * bergmanLargeF.quasiNorm ^ p` for `0 < p < 1`, `ε ≤ 1`, `(1 - p) / p ≤ ε`, and
`p * (2 + ε) < 2`. -/
theorem bergmanLargeF_add_bergmanLargeG_quasiNorm_rpow_gt {p : ℝ} (hp0 : 0 < p) (hp_hi : p < 1)
    {ε : ℝ} (hε_le : ε ≤ 1) (hε_lo : (1 - p) / p ≤ ε) (hpε : p * (2 + ε) < 2) :
    2 ^ p * (bergmanLargeF p hp0 ε (hε_le.trans one_le_two) hpε).quasiNorm ^ p <
      (bergmanLargeF p hp0 ε (hε_le.trans one_le_two) hpε +
        bergmanLargeG p hp0 ε (hε_le.trans one_le_two) hpε).quasiNorm ^ p := by
  let f := bergmanLargeF p hp0 ε (hε_le.trans one_le_two) hpε
  let g := bergmanLargeG p hp0 ε (hε_le.trans one_le_two) hpε
  let H₁ : ℂ → ℝ := fun z ↦ ‖(f + g) z‖ ^ p
  let H₂ : ℂ → ℝ := fun z ↦ 2 ^ (p + 1) * (‖f (z ^ 2)‖ ^ p * ‖z‖ ^ 2)
  have hH₁ : Integrable H₁ diskAreaMeasure := DiskBergmanSpace.integrable_norm_rpow_pos hp0 (f + g)
  have hH₂ : Integrable H₂ diskAreaMeasure :=
    (DiskBergmanSpace.integrable_comp_sq_mul_norm_sq hp0 f).const_mul (2 ^ (p + 1))
  have hdiff_eq :
      (f + g).quasiNorm ^ p - 2 ^ p * f.quasiNorm ^ p =
        ∫ z : ℂ, (H₁ z - H₂ z) ∂diskAreaMeasure := by
    have hlhs : (f + g).quasiNorm ^ p = ∫ z : ℂ, H₁ z ∂diskAreaMeasure :=
      DiskBergmanSpace.quasiNorm_rpow_eq_integral hp0 (f + g)
    have hrhs : 2 ^ p * f.quasiNorm ^ p = ∫ z : ℂ, H₂ z ∂diskAreaMeasure := by
      have h2p : (2 : ℝ) ^ p * 2 = 2 ^ (p + 1) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
      rw [DiskBergmanSpace.quasiNorm_rpow_eq_integral hp0 f,
        bergman_integral_eq_two_mul_integral_comp_sq hp0 f, ← mul_assoc, h2p,
        ← integral_const_mul]
    rw [hlhs, hrhs, integral_sub hH₁ hH₂]
  have hpt_pos : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 0 < H₁ z - H₂ z := by
    intro z hz hz0
    have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := sq_mem_ball hz
    have hA_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hA_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hB_pos : 0 < ‖1 + z ^ 2‖ := norm_pos_iff.mpr (one_add_ne_zero hz2)
    have hB_le : ‖1 + z ^ 2‖ ≤ 2 := norm_one_add_le_two hz2
    have hC_pos : 0 < ‖1 - z ^ 2‖ := norm_pos_iff.mpr (one_sub_ne_zero hz2)
    have hH₁_eq : H₁ z = 2 ^ (p + 1) * 2 ^ (2 * p - 1) * ‖z‖ ^ p * ‖1 + z ^ 2‖ ^ p /
        ‖1 - z ^ 2‖ ^ ((2 + ε) * p) := by
      have h8 : (8 : ℝ) ^ p = 2 ^ (p + 1) * 2 ^ (2 * p - 1) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1; ring
      dsimp only [H₁, f, g]
      rw [bergmanLargeF_add_bergmanLargeG_apply_of_mem _ _ _ _ _ hz, norm_div, norm_mul, norm_mul,
        show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num, Complex.norm_cpow_real,
        Real.div_rpow (by positivity) (Real.rpow_nonneg hC_pos.le _),
        Real.mul_rpow (by positivity) hB_pos.le, Real.mul_rpow (by positivity) hA_pos.le,
        h8, ← Real.rpow_mul hC_pos.le]
    have hH₂_eq : H₂ z = 2 ^ (p + 1) * ‖z‖ ^ p * ‖1 + z ^ 2‖ ^ p /
        ‖1 - z ^ 2‖ ^ ((2 + ε) * p) * (‖z‖ ^ (2 - p) * ‖1 + z ^ 2‖ ^ ((1 - ε) * p)) := by
      dsimp only [H₂, f]
      rw [bergmanLargeF_apply_of_mem _ _ _ _ _ hz2, norm_div, Complex.norm_cpow_real,
        Complex.norm_cpow_real, Real.div_rpow (Real.rpow_nonneg hB_pos.le _)
          (Real.rpow_nonneg hC_pos.le _),
        ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hC_pos.le]
      have hAp : ‖z‖ ^ p * ‖z‖ ^ (2 - p) = ‖z‖ ^ 2 := by
        rw [← Real.rpow_add hA_pos, add_sub_cancel, Real.rpow_two]
      have hBp : ‖1 + z ^ 2‖ ^ p * ‖1 + z ^ 2‖ ^ ((1 - ε) * p) =
          ‖1 + z ^ 2‖ ^ ((2 - ε) * p) := by
        rw [← Real.rpow_add hB_pos]
        congr 1; ring
      calc
        2 ^ (p + 1) * (‖1 + z ^ 2‖ ^ ((2 - ε) * p) / ‖1 - z ^ 2‖ ^ ((2 + ε) * p) * ‖z‖ ^ 2)
            = 2 ^ (p + 1) * ((‖1 + z ^ 2‖ ^ p * ‖1 + z ^ 2‖ ^ ((1 - ε) * p)) /
                ‖1 - z ^ 2‖ ^ ((2 + ε) * p) * (‖z‖ ^ p * ‖z‖ ^ (2 - p))) := by
              rw [hAp, hBp]
        _ = 2 ^ (p + 1) * ‖z‖ ^ p * ‖1 + z ^ 2‖ ^ p / ‖1 - z ^ 2‖ ^ ((2 + ε) * p) *
              (‖z‖ ^ (2 - p) * ‖1 + z ^ 2‖ ^ ((1 - ε) * p)) := by ring
    rw [hH₁_eq, hH₂_eq, show 2 ^ (p + 1) * 2 ^ (2 * p - 1) * ‖z‖ ^ p * ‖1 + z ^ 2‖ ^ p /
        ‖1 - z ^ 2‖ ^ ((2 + ε) * p) =
        2 ^ (p + 1) * ‖z‖ ^ p * ‖1 + z ^ 2‖ ^ p / ‖1 - z ^ 2‖ ^ ((2 + ε) * p) *
          2 ^ (2 * p - 1) by ring,
      ← mul_sub]
    have hpref : 0 < 2 ^ (p + 1) * ‖z‖ ^ p * ‖1 + z ^ 2‖ ^ p / ‖1 - z ^ 2‖ ^ ((2 + ε) * p) := by
      positivity
    have h2p_pos : 0 < 2 - p := by linarith [hp_hi]
    have hA_rpow_lt : ‖z‖ ^ (2 - p) < 1 := Real.rpow_lt_one hA_pos.le hA_lt h2p_pos
    have h1εp_nn : 0 ≤ (1 - ε) * p := mul_nonneg (by linarith [hε_le]) hp0.le
    have hB_rpow_pos : 0 < ‖1 + z ^ 2‖ ^ ((1 - ε) * p) := Real.rpow_pos_of_pos hB_pos _
    have hB_rpow_le : ‖1 + z ^ 2‖ ^ ((1 - ε) * p) ≤ 2 ^ ((1 - ε) * p) :=
      Real.rpow_le_rpow hB_pos.le hB_le h1εp_nn
    have hexp_le : (1 - ε) * p ≤ 2 * p - 1 := by
      have h1p : 1 - p ≤ ε * p := (div_le_iff₀ hp0).mp hε_lo
      linarith
    have h2_rpow_le : (2 : ℝ) ^ ((1 - ε) * p) ≤ 2 ^ (2 * p - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hterm : ‖z‖ ^ (2 - p) * ‖1 + z ^ 2‖ ^ ((1 - ε) * p) < 2 ^ (2 * p - 1) := by
      calc
        ‖z‖ ^ (2 - p) * ‖1 + z ^ 2‖ ^ ((1 - ε) * p)
            < 1 * ‖1 + z ^ 2‖ ^ ((1 - ε) * p) :=
              mul_lt_mul_of_pos_right hA_rpow_lt hB_rpow_pos
        _ = ‖1 + z ^ 2‖ ^ ((1 - ε) * p) := one_mul _
        _ ≤ 2 ^ ((1 - ε) * p) := hB_rpow_le
        _ ≤ 2 ^ (2 * p - 1) := h2_rpow_le
    exact mul_pos hpref (sub_pos.mpr hterm)
  have hnonneg_ae : 0 ≤ᵐ[diskAreaMeasure] fun z ↦ H₁ z - H₂ z := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    change 0 ≤ H₁ z - H₂ z
    by_cases hz0 : z = 0
    · subst hz0
      have h10 : H₁ 0 = 0 := by
        dsimp only [H₁, f, g]
        rw [bergmanLargeF_add_bergmanLargeG_apply_of_mem _ _ _ _ _ hz]
        simp [Real.zero_rpow hp0.ne']
      have h20 : H₂ 0 = 0 := by simp [H₂]
      rw [h10, h20, sub_self]
    · exact (hpt_pos z hz hz0).le
  have hball_sub : ball (1 / 2 : ℂ) (1 / 4) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    have hw_dist : ‖w - 1 / 2‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hw
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [mem_ball_zero_iff]
    calc
      ‖w‖ = ‖(w - 1 / 2) + 1 / 2‖ := by ring_nf
      _ ≤ ‖w - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  have hsub : ball (1 / 2 : ℂ) (1 / 4) ⊆ Function.support (fun z ↦ H₁ z - H₂ z) := by
    intro w hw
    have hw_dist : ‖w - 1 / 2‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hw
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hw_dist
      linarith
    exact ne_of_gt (hpt_pos w (hball_sub hw) hw_ne)
  have hmeas_pos : 0 < diskAreaMeasure (Function.support (fun z ↦ H₁ z - H₂ z)) := by
    have hball_pos : 0 < diskAreaMeasure (ball (1 / 2 : ℂ) (1 / 4)) := by
      rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply' isOpen_ball.measurableSet, inter_eq_left.mpr hball_sub]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
        (measure_ball_pos (volume : Measure ℂ) (1 / 2 : ℂ) (by norm_num)).ne'
    exact lt_of_lt_of_le hball_pos (measure_mono hsub)
  have hint_pos : 0 < ∫ z : ℂ, (H₁ z - H₂ z) ∂diskAreaMeasure :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg_ae (hH₁.sub hH₂)).mpr hmeas_pos
  linarith [hdiff_eq]

/-- For `0 < p` and `ε < 2 * (1 - p) / p`, the exponent condition `p * (2 + ε) < 2` holds. -/
theorem mul_two_add_lt_two {p ε : ℝ} (hp0 : 0 < p) (hε_lt : ε < 2 * (1 - p) / p) :
    p * (2 + ε) < 2 := by
  rw [mul_add, mul_comm p ε]
  linarith [(lt_div_iff₀ hp0).mp hε_lt]

/-- For `1 / 2 ≤ p < 1` and `ε ≤ 1` with `(1 - p) / p ≤ ε < 2 * (1 - p) / p`, the functions
`f(z) = (1 + z) ^ (2 - ε) / (1 - z) ^ (2 + ε)` and `g(z) = -f(-z)` in
`Complex.DiskBergmanSpace p` violate the triangle inequality:
`f.quasiNorm + g.quasiNorm < (f + g).quasiNorm`. -/
theorem bergman_large_p_triangle_inequality_fails {p ε : ℝ}
    (hp_lo : 1 / 2 ≤ p) (hp_hi : p < 1) (hε_le : ε ≤ 1)
    (hε_lo : (1 - p) / p ≤ ε) (hε_lt : ε < 2 * (1 - p) / p) :
    (bergmanLargeF p (one_half_pos.trans_le hp_lo) ε (hε_le.trans one_le_two)
        (mul_two_add_lt_two (one_half_pos.trans_le hp_lo) hε_lt)).quasiNorm +
      (bergmanLargeG p (one_half_pos.trans_le hp_lo) ε (hε_le.trans one_le_two)
        (mul_two_add_lt_two (one_half_pos.trans_le hp_lo) hε_lt)).quasiNorm <
    (bergmanLargeF p (one_half_pos.trans_le hp_lo) ε (hε_le.trans one_le_two)
        (mul_two_add_lt_two (one_half_pos.trans_le hp_lo) hε_lt) +
      bergmanLargeG p (one_half_pos.trans_le hp_lo) ε (hε_le.trans one_le_two)
        (mul_two_add_lt_two (one_half_pos.trans_le hp_lo) hε_lt)).quasiNorm := by
  have hp0 : 0 < p := one_half_pos.trans_le hp_lo
  have hε2 : ε ≤ 2 := hε_le.trans one_le_two
  have hpε : p * (2 + ε) < 2 := mul_two_add_lt_two hp0 hε_lt
  let f := bergmanLargeF p hp0 ε hε2 hpε
  let g := bergmanLargeG p hp0 ε hε2 hpε
  have hrpow := bergmanLargeF_add_bergmanLargeG_quasiNorm_rpow_gt hp0 hp_hi hε_le hε_lo hpε
  have hg_eq : g.quasiNorm = f.quasiNorm := quasiNorm_bergmanLargeG_eq p hp0 ε hε2 hpε
  have hsum_rpow : (f.quasiNorm + g.quasiNorm) ^ p < (f + g).quasiNorm ^ p := by
    rw [hg_eq, ← two_mul, Real.mul_rpow zero_le_two (DiskBergmanSpace.quasiNorm_nonneg f)]
    exact hrpow
  exact (Real.rpow_lt_rpow_iff (add_nonneg (DiskBergmanSpace.quasiNorm_nonneg f)
    (DiskBergmanSpace.quasiNorm_nonneg g)) (DiskBergmanSpace.quasiNorm_nonneg (f + g)) hp0).mp
    hsum_rpow

/-- For every `1 / 2 ≤ p < 1`, there exists `ε : ℝ` satisfying `ε ≤ 1` and
`(1 - p) / p ≤ ε < 2 * (1 - p) / p`. -/
theorem exists_epsilon_bergman_large_p {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p < 1) :
    ∃ ε : ℝ, ε ≤ 1 ∧ (1 - p) / p ≤ ε ∧ ε < 2 * (1 - p) / p := by
  have hp0 : 0 < p := by linarith
  refine ⟨(1 - p) / p, (div_le_one hp0).mpr (by linarith), le_rfl, ?_⟩
  rw [mul_div_assoc]
  exact lt_two_mul_self (div_pos (by linarith) hp0)

/-- Among exponents `1 / 2 ≤ p < 1`, the admissibility conditions `ε ≤ 1` and
`(1 - p) / p ≤ ε < 2 * (1 - p) / p` force `ε = 1` uniquely if and only if `p = 1 / 2`; for
`1 / 2 < p < 1`, `(1 - p) / p < min 1 (2 * (1 - p) / p)` yields a nondegenerate interval of
admissible parameters `ε`. -/
theorem unique_epsilon_bergman_large_p_iff {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p < 1) :
    (∀ ε : ℝ, ε ≤ 1 ∧ (1 - p) / p ≤ ε ∧ ε < 2 * (1 - p) / p → ε = 1) ↔ p = 1 / 2 := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro hall
    have hε0 : (1 - p) / p = 1 :=
      hall ((1 - p) / p) ⟨(div_le_one hp0).mpr (by linarith), le_rfl, by
        rw [mul_div_assoc]
        exact lt_two_mul_self (div_pos (by linarith) hp0)⟩
    have h1p := (div_eq_iff hp0.ne').mp hε0
    linarith
  · rintro rfl ε ⟨hε_le, hε_lo, _⟩
    norm_num at hε_lo
    linarith

end LargeP

end Papers.arxiv_2407_21212
